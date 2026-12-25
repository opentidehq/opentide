//! The frames of the stdio stream that name a request wrongly (#2880).
//!
//! `rmcp`'s transport answers a line that is JSON but not a request (params
//! that are not an object, a wrong `jsonrpc` version, a `method` that is not a
//! string...) with `{"jsonrpc":"2.0","error":{"code":-32600,"message":"Invalid request"}}`:
//! no `id` member at all. JSON-RPC 2.0 section 5 makes the member REQUIRED:
//! the request's id, or `null` when it could not be read. The transport drops
//! the id of the line it refuses, and which line a reply answers cannot be told
//! from outside it, so the two sides of the stream are wrapped:
//!
//! - [`Refuse`] reads the client's lines before `rmcp` does. A line with a `method`
//!   that `rmcp` would refuse (it is not a [`ClientJsonRpcMessage`]) and an id it can
//!   read (a string or an integer) is answered here, with `-32600` and that id, and is
//!   not passed on. Every other line goes through as it was: one with no id to read
//!   (a notification of an invalid shape too) is still refused by `rmcp`, and
//!   answered with `"id": null` by [`Frames`].
//! - [`Frames`] is the writer of the frames. Each line is passed on as it was, but
//!   an error with no `id` (and no `method`), which is never a frame of the
//!   server's own (a handler's error carries its id), gets `"id":null`.
//!
//! Both write through one task that owns the stream, a whole frame at a time, so an
//! answer given here is never cut into a frame of `rmcp`'s. The task is fed through
//! a bounded queue: a client that never reads what the server writes stops the
//! server's writes (and, through them, its reads) instead of filling memory. An
//! answer given here goes out when `Refuse` reads the line, which can be before
//! `rmcp` has answered an earlier line of the same read: JSON-RPC does not order
//! responses, and each carries the id of its request.
//!
//! The task outlives the session's transport: `rmcp` closes its transport by
//! dropping the writer, never by shutting it down, and the frames still queued
//! (the answer to the last request, when the client's input ended right after
//! it) are written after that. [`Drain::finish`] waits for them; a server that
//! returned without it could end the process before they were written (#2974).
//!
//! A line is held until its newline, as `rmcp` holds it, up to the 16 MiB `rmcp`
//! allows; a longer line is passed on unread, for `rmcp` to discard.

use std::future::Future;
use std::io;
use std::pin::Pin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::task::{Context, Poll, ready};
use std::time::Duration;

use rmcp::model::ClientJsonRpcMessage;
use serde_json::{Value, json};
use tokio::io::{AsyncRead, AsyncWrite, AsyncWriteExt, ReadBuf};
use tokio::sync::mpsc::{Receiver, channel};
use tokio::task::JoinHandle;
use tokio_util::sync::PollSender;

/// Frames waiting for the stream: a client that does not read stops the server
/// writing when this many are queued.
const QUEUE: usize = 64;

/// The longest line `rmcp` reads (`DEFAULT_MAX_LINE_LENGTH`); one longer is not parsed here.
const MAX_LINE: usize = 16 * 1024 * 1024;

/// What the task that owns the stream is told.
enum Message {
    /// A whole frame, newline included.
    Frame(Vec<u8>),
    /// Nothing more is written: shut the stream.
    Close,
}

/// The task that writes the frames to `inner`, in the order they were sent.
fn spawn_writer<W>(
    mut inner: W,
    mut frames: Receiver<Message>,
    pending: Arc<AtomicUsize>,
) -> JoinHandle<io::Result<()>>
where
    W: AsyncWrite + Send + Unpin + 'static,
{
    tokio::spawn(async move {
        while let Some(Message::Frame(frame)) = frames.recv().await {
            inner.write_all(&frame).await?;
            inner.flush().await?;
            pending.fetch_sub(1, Ordering::SeqCst);
        }
        inner.shutdown().await
    })
}

/// The task that writes the frames, shared by [`Frames`] (its shutdown waits
/// for it) and [`Drain`].
type Task = Arc<Mutex<Option<JoinHandle<io::Result<()>>>>>;

/// The writer of the frames and the reader of the client's lines, in front of
/// `inner` (the stream) and `input`, and the handle that waits for the writer.
pub fn pair<W, R>(inner: W, input: R) -> (Frames, Refuse<R>, Drain)
where
    W: AsyncWrite + Send + Unpin + 'static,
{
    let (sender, receiver) = channel(QUEUE);
    let pending = Arc::new(AtomicUsize::new(0));
    let task: Task = Arc::new(Mutex::new(Some(spawn_writer(
        inner,
        receiver,
        Arc::clone(&pending),
    ))));
    (
        Frames {
            sender: PollSender::new(sender.clone()),
            pending: Arc::clone(&pending),
            partial: Vec::new(),
            task: Arc::clone(&task),
            closed: false,
        },
        Refuse::new(input, PollSender::new(sender), Arc::clone(&pending)),
        Drain { task, pending },
    )
}

/// Waits until every frame given to [`Frames`] and [`Refuse`] has been written.
pub struct Drain {
    task: Task,
    /// Frames queued and not yet written.
    pending: Arc<AtomicUsize>,
}

/// How long [`Drain::finish`] waits for a client that does not read: as long as
/// `rmcp` waits for the handlers' answers at the end of the input.
const DRAIN: Duration = Duration::from_secs(5);

impl Drain {
    /// Returns once the writer has written what was queued and shut the
    /// stream, or after [`DRAIN`] when the client does not read what is left
    /// (the writer is then stopped, and the frames it did not write are lost: a
    /// client that stopped reading cannot be waited for, or the process would
    /// never end). Call it after the [`Frames`] and the [`Refuse`] are dropped
    /// (the queue is then closed, and the writer ends when it is empty); one
    /// whose shutdown already finished the task has nothing left to wait for.
    ///
    /// # Errors
    ///
    /// The stream refused a frame or its shutdown, or the wait timed out.
    pub async fn finish(self) -> io::Result<()> {
        self.finish_within(DRAIN).await
    }

    async fn finish_within(self, limit: Duration) -> io::Result<()> {
        let task = self
            .task
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
        let Some(mut task) = task else {
            return Ok(());
        };
        match tokio::time::timeout(limit, &mut task).await {
            Ok(outcome) => outcome.unwrap_or_else(|error| Err(io::Error::other(error))),
            Err(_elapsed) => {
                task.abort();
                let unwritten = self.pending.load(Ordering::SeqCst);
                Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    format!("the client did not read the last frames: {unwritten} not written"),
                ))
            }
        }
    }
}

/// The writer of the frames: an error with no id gets a null one.
pub struct Frames {
    sender: PollSender<Message>,
    pending: Arc<AtomicUsize>,
    /// Bytes of a line that is not complete yet.
    partial: Vec<u8>,
    task: Task,
    closed: bool,
}

/// `line` (no newline) as it goes out: with `"id":null` when it is an error
/// answer with no `id` member, and as it was otherwise.
fn fixed(line: &[u8]) -> Vec<u8> {
    // The transport writes the key as it is (never escaped), so a frame without
    // those bytes is not an error answer: a large result is not parsed for nothing.
    if !line.windows(7).any(|window| window == b"\"error\"") {
        return line.to_vec();
    }
    let Ok(Value::Object(mut message)) = serde_json::from_slice::<Value>(line) else {
        return line.to_vec();
    };
    let answer = message.contains_key("error") && !message.contains_key("method");
    if !answer || message.contains_key("id") {
        return line.to_vec();
    }
    message.insert("id".to_owned(), Value::Null);
    serde_json::to_vec(&Value::Object(message)).unwrap_or_else(|_| line.to_vec())
}

fn broken<T>(_: T) -> io::Error {
    io::Error::from(io::ErrorKind::BrokenPipe)
}

impl AsyncWrite for Frames {
    fn poll_write(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        let this = &mut *self;
        // One line at a time: a write that ends in one waits for room in the queue,
        // and nothing of it is taken before there is.
        let Some(end) = buf.iter().position(|byte| *byte == b'\n') else {
            this.partial.extend_from_slice(buf);
            return Poll::Ready(Ok(buf.len()));
        };
        ready!(this.sender.poll_reserve(cx)).map_err(broken)?;
        this.partial.extend_from_slice(&buf[..end]);
        let line = std::mem::take(&mut this.partial);
        let mut frame = fixed(&line);
        frame.push(b'\n');
        this.pending.fetch_add(1, Ordering::SeqCst);
        this.sender
            .send_item(Message::Frame(frame))
            .map_err(broken)?;
        Poll::Ready(Ok(end + 1))
    }

    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        // The task flushes after each frame; one it could not write is the
        // shutdown's error, and a later write's.
        Poll::Ready(Ok(()))
    }

    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        let this = &mut *self;
        if !this.closed {
            // A last frame without its newline goes out as it is, then the close.
            // A task that is gone has nothing to be told: its error is read below.
            if !this.partial.is_empty() {
                match this.sender.poll_reserve(cx) {
                    Poll::Pending => return Poll::Pending,
                    Poll::Ready(Ok(())) => {
                        let line = std::mem::take(&mut this.partial);
                        this.pending.fetch_add(1, Ordering::SeqCst);
                        let _gone = this.sender.send_item(Message::Frame(fixed(&line)));
                    }
                    Poll::Ready(Err(_)) => this.partial.clear(),
                }
            }
            match this.sender.poll_reserve(cx) {
                Poll::Pending => return Poll::Pending,
                Poll::Ready(Ok(())) => {
                    let _gone = this.sender.send_item(Message::Close);
                }
                Poll::Ready(Err(_)) => {}
            }
            this.closed = true;
        }
        let mut slot = this.task.lock().unwrap_or_else(PoisonError::into_inner);
        let Some(task) = slot.as_mut() else {
            return Poll::Ready(Ok(()));
        };
        let outcome = match Pin::new(task).poll(cx) {
            Poll::Pending => return Poll::Pending,
            Poll::Ready(outcome) => outcome,
        };
        *slot = None;
        Poll::Ready(outcome.unwrap_or_else(|error| Err(io::Error::other(error))))
    }
}

/// The id of the request `line` is, when `rmcp` would refuse it and the id is one
/// it could have answered: a string or an integer. A response of the client's
/// (no `method`, a `result` or an `error`) is never answered; a line that is
/// neither a request nor a response is an invalid request, answered by its id.
fn refused_id(line: &[u8]) -> Option<Value> {
    if line.iter().all(u8::is_ascii_whitespace)
        || serde_json::from_slice::<ClientJsonRpcMessage>(line).is_ok()
    {
        return None;
    }
    let Ok(Value::Object(message)) = serde_json::from_slice::<Value>(line) else {
        return None;
    };
    // A response of the client's (a `result` or an `error`, and no `method`) is
    // never answered, a malformed one included.
    if !message.contains_key("method")
        && (message.contains_key("result") || message.contains_key("error"))
    {
        return None;
    }
    let id = message.get("id")?;
    (id.is_string() || id.is_i64() || id.is_u64()).then(|| id.clone())
}

/// The client's stream, in front of `inner`: a line `rmcp` would refuse and
/// whose id can be read is answered here and not passed on.
pub struct Refuse<R> {
    inner: R,
    replies: PollSender<Message>,
    pending: Arc<AtomicUsize>,
    /// What was read and not yet looked at, from `at` on.
    chunk: Vec<u8>,
    at: usize,
    /// Bytes of a line that is not complete yet.
    partial: Vec<u8>,
    /// The rest of a line longer than [`MAX_LINE`] goes on unread.
    oversized: bool,
    /// What the line being finished is, when it waits for room to be answered.
    decided: Option<Value>,
    /// Bytes to hand `rmcp`, from `taken` on.
    ready: Vec<u8>,
    taken: usize,
    eof: bool,
}

impl<R> Refuse<R> {
    fn new(inner: R, replies: PollSender<Message>, pending: Arc<AtomicUsize>) -> Self {
        Self {
            inner,
            replies,
            pending,
            chunk: Vec::new(),
            at: 0,
            partial: Vec::new(),
            oversized: false,
            decided: None,
            ready: Vec::new(),
            taken: 0,
            eof: false,
        }
    }

    /// Finishes the line held in `partial` (`newline` ends it): answered here, or
    /// passed on. Pending while the answer waits for room in the queue.
    fn finish(&mut self, cx: &mut Context<'_>, newline: &[u8]) -> Poll<()> {
        let id = self.decided.take().or_else(|| refused_id(&self.partial));
        match id {
            Some(id) => {
                if self.replies.poll_reserve(cx).is_pending() {
                    self.decided = Some(id);
                    return Poll::Pending;
                }
                let mut frame = serde_json::to_vec(&json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "error": {"code": -32600, "message": "Invalid request"},
                }))
                .unwrap_or_default();
                frame.push(b'\n');
                // A stream that is gone has no one to answer.
                self.pending.fetch_add(1, Ordering::SeqCst);
                let _gone = self.replies.send_item(Message::Frame(frame));
                self.partial.clear();
            }
            None => {
                let line = std::mem::take(&mut self.partial);
                self.ready.extend(line);
                self.ready.extend(newline);
            }
        }
        Poll::Ready(())
    }
}

impl<R: AsyncRead + Unpin> AsyncRead for Refuse<R> {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        let this = &mut *self;
        loop {
            if this.taken < this.ready.len() {
                let count = buf.remaining().min(this.ready.len() - this.taken);
                buf.put_slice(&this.ready[this.taken..this.taken + count]);
                this.taken += count;
                if this.taken == this.ready.len() {
                    this.ready.clear();
                    this.taken = 0;
                }
                return Poll::Ready(Ok(()));
            }
            if this.at < this.chunk.len() {
                let byte = this.chunk[this.at];
                if byte == b'\n' {
                    if this.oversized {
                        this.oversized = false;
                        this.ready.push(b'\n');
                    } else if this.finish(cx, b"\n").is_pending() {
                        return Poll::Pending;
                    }
                } else if this.oversized {
                    this.ready.push(byte);
                } else if this.partial.len() >= MAX_LINE {
                    // Too long for `rmcp` too: it discards the line; so it goes on unread.
                    this.oversized = true;
                    let line = std::mem::take(&mut this.partial);
                    this.ready.extend(line);
                    this.ready.push(byte);
                } else {
                    this.partial.push(byte);
                }
                this.at += 1;
                continue;
            }
            if this.eof {
                // A last line without its newline is read as it is.
                if !this.oversized && (!this.partial.is_empty() || this.decided.is_some()) {
                    if this.finish(cx, b"").is_pending() {
                        return Poll::Pending;
                    }
                    continue;
                }
                return Poll::Ready(Ok(()));
            }
            this.chunk.resize(4096, 0);
            let mut read = ReadBuf::new(&mut this.chunk);
            match Pin::new(&mut this.inner).poll_read(cx, &mut read) {
                Poll::Pending => {
                    this.chunk.clear();
                    this.at = 0;
                    return Poll::Pending;
                }
                Poll::Ready(Err(error)) => {
                    this.chunk.clear();
                    this.at = 0;
                    return Poll::Ready(Err(error));
                }
                Poll::Ready(Ok(())) => {}
            }
            let filled = read.filled().len();
            this.chunk.truncate(filled);
            this.at = 0;
            this.eof = filled == 0;
        }
    }
}

#[cfg(test)]
mod tests {
    use tokio::io::{AsyncReadExt, AsyncWriteExt};

    use super::*;

    const HEADLESS: &str =
        r#"{"jsonrpc":"2.0","error":{"code":-32600,"message":"Invalid request"}}"#;

    /// What `Frames` writes for `writes`, each a separate write.
    async fn through(writes: &[&[u8]], capacity: usize) -> String {
        let (inner, mut peer) = tokio::io::duplex(capacity);
        let reader = tokio::spawn(async move {
            let mut bytes = Vec::new();
            peer.read_to_end(&mut bytes).await.map(|_| bytes)
        });
        let (mut frames, _input, _drain) = pair(inner, tokio::io::empty());
        for write in writes {
            frames.write_all(write).await.unwrap();
        }
        frames.shutdown().await.unwrap();
        String::from_utf8(reader.await.unwrap().unwrap()).unwrap()
    }

    /// `rmcp` closes the transport by dropping the writer, with no shutdown:
    /// what was queued is still written, and `Drain::finish` waits for it.
    #[tokio::test]
    async fn drain_waits_for_the_frames_of_a_writer_that_was_dropped() {
        let (inner, mut peer) = tokio::io::duplex(8);
        let (mut frames, input, drain) = pair(inner, tokio::io::empty());
        let frame = b"{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}\n";
        for _ in 0..3 {
            frames.write_all(frame).await.unwrap();
        }
        drop((frames, input));
        // A reader that starts late: the 8-byte pipe holds the task back.
        let reader = tokio::spawn(async move {
            tokio::time::sleep(std::time::Duration::from_millis(100)).await;
            let mut bytes = Vec::new();
            peer.read_to_end(&mut bytes).await.map(|_| bytes)
        });
        drain.finish().await.unwrap();
        let out = String::from_utf8(reader.await.unwrap().unwrap()).unwrap();
        assert_eq!(out, String::from_utf8(frame.repeat(3)).unwrap());
    }

    #[tokio::test]
    async fn drain_gives_up_on_a_client_that_does_not_read() {
        // Nothing reads the other end of a 1-byte pipe: the task blocks on the first frame.
        let (inner, _unread) = tokio::io::duplex(1);
        let (mut frames, input, drain) = pair(inner, tokio::io::empty());
        frames
            .write_all(b"{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}\n")
            .await
            .unwrap();
        drop((frames, input));
        let outcome = drain.finish_within(Duration::from_millis(100)).await;
        let error = outcome.unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::TimedOut);
        // The one frame the task was stuck on is counted as not written.
        assert!(error.to_string().ends_with("1 not written"), "{error}");
    }

    #[tokio::test]
    async fn drain_after_a_shutdown_has_nothing_to_wait_for() {
        let (inner, _peer) = tokio::io::duplex(4096);
        let (mut frames, _input, drain) = pair(inner, tokio::io::empty());
        frames.shutdown().await.unwrap();
        drain.finish().await.unwrap();
    }

    #[tokio::test]
    async fn an_error_with_no_id_gets_a_null_one() {
        let out = through(&[HEADLESS.as_bytes(), b"\n"], 4096).await;
        let message: Value = serde_json::from_str(out.trim_end()).unwrap();
        assert_eq!(message["id"], Value::Null);
        assert!(message.as_object().unwrap().contains_key("id"));
        assert_eq!(message["error"]["code"], -32600);
        assert!(out.ends_with('\n'));
    }

    #[tokio::test]
    async fn every_other_frame_goes_out_as_it_was() {
        let frames = [
            r#"{"jsonrpc":"2.0","id":1,"result":{"a":1}}"#,
            r#"{"jsonrpc":"2.0","id":"x","error":{"code":-32602,"message":"m"}}"#,
            r#"{"jsonrpc":"2.0","id":null,"error":{"code":-32600,"message":"m"}}"#,
            r#"{"jsonrpc":"2.0","method":"notifications/message","params":{}}"#,
            r#"{"jsonrpc":"2.0","id":7,"method":"ping"}"#,
            "not json at all",
        ];
        let text = format!("{}\n", frames.join("\n"));
        assert_eq!(through(&[text.as_bytes()], 4096).await, text);
    }

    #[tokio::test]
    async fn a_frame_split_over_writes_and_a_small_pipe_are_one_frame() {
        let line = format!("{HEADLESS}\n");
        let (a, b) = line.as_bytes().split_at(17);
        let out = through(
            &[a, b, b"{\"jsonrpc\":\"2.0\",\"id\":3,\"result\":{}}\n"],
            8,
        )
        .await;
        let lines: Vec<Value> = out
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!(lines.len(), 2);
        assert_eq!(lines[0]["id"], Value::Null);
        assert_eq!(lines[1]["id"], 3);
    }

    #[tokio::test]
    async fn a_last_frame_without_its_newline_is_fixed_too() {
        let out = through(&[HEADLESS.as_bytes()], 4096).await;
        let message: Value = serde_json::from_str(&out).unwrap();
        assert_eq!(message["id"], Value::Null);
    }

    #[tokio::test]
    async fn error_bytes_inside_a_string_of_a_frame_change_nothing() {
        // A result whose text holds a whole error frame, quotes escaped.
        let inner = HEADLESS.replace('"', "\\\"");
        let frame = format!(r#"{{"jsonrpc":"2.0","id":9,"result":{{"text":"{inner}"}}}}"#);
        let out = through(&[frame.as_bytes(), b"\n"], 4096).await;
        assert_eq!(out, format!("{frame}\n"));
        let message: Value = serde_json::from_str(out.trim_end()).unwrap();
        assert_eq!(message["id"], 9);
    }

    /// A pipe that refuses every write.
    struct Refusing;

    impl AsyncWrite for Refusing {
        fn poll_write(
            self: Pin<&mut Self>,
            _: &mut Context<'_>,
            _: &[u8],
        ) -> Poll<io::Result<usize>> {
            Poll::Ready(Err(io::Error::new(io::ErrorKind::BrokenPipe, "closed")))
        }
        fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
            Poll::Ready(Ok(()))
        }
        fn poll_shutdown(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
            Poll::Ready(Ok(()))
        }
    }

    #[tokio::test]
    async fn a_pipe_that_refuses_the_frames_is_an_error_of_the_shutdown() {
        let (mut frames, _input, _drain) = pair(Refusing, tokio::io::empty());
        frames
            .write_all(b"{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}\n")
            .await
            .unwrap();
        let outcome = frames.shutdown().await;
        assert_eq!(outcome.unwrap_err().kind(), io::ErrorKind::BrokenPipe);
    }

    fn pair_over<R>(writer: tokio::io::DuplexStream, input: R) -> (Frames, Refuse<R>) {
        let (frames, refuse, _drain) = pair(writer, input);
        (frames, refuse)
    }

    /// What `Refuse` hands on and what it answered, for `input` in chunks of
    /// `chunk` bytes.
    async fn refused(input: &str, chunk: usize) -> (String, Vec<Value>) {
        let (inner, mut peer) = tokio::io::duplex(1 << 16);
        let (writer, mut answers) = tokio::io::duplex(1 << 16);
        let (frames, mut reader) = pair_over(writer, inner);
        let bytes = input.as_bytes().to_vec();
        let feeding = tokio::spawn(async move {
            for part in bytes.chunks(chunk) {
                peer.write_all(part).await.unwrap();
            }
            peer.shutdown().await.unwrap();
        });
        let mut passed = String::new();
        reader.read_to_string(&mut passed).await.unwrap();
        feeding.await.unwrap();
        drop(reader);
        let mut frames = frames;
        frames.shutdown().await.unwrap();
        let mut text = String::new();
        answers.read_to_string(&mut text).await.unwrap();
        let answers = text
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        (passed, answers)
    }

    const VALID: &str = r#"{"jsonrpc":"2.0","id":1,"method":"ping"}"#;
    const NOTIFICATION: &str = r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#;
    /// `params` that is not an object: rmcp refuses the line.
    const INVALID_WITH_ID: &str = r#"{"jsonrpc":"2.0","id":7,"method":"ping","params":5}"#;

    #[tokio::test]
    async fn an_invalid_request_with_an_id_is_answered_with_that_id_and_not_passed_on() {
        let (passed, answers) = refused(&format!("{INVALID_WITH_ID}\n"), 4096).await;
        assert_eq!(passed, "");
        assert_eq!(answers.len(), 1);
        assert_eq!(answers[0]["id"], 7);
        assert_eq!(answers[0]["error"]["code"], -32600);
        assert_eq!(answers[0]["jsonrpc"], "2.0");
    }

    #[tokio::test]
    async fn a_string_id_is_echoed_as_the_string() {
        let line = r#"{"jsonrpc":"2.0","id":"abc","method":"ping","params":[]}"#;
        let (passed, answers) = refused(&format!("{line}\n"), 4096).await;
        assert_eq!(passed, "");
        assert_eq!(answers[0]["id"], "abc");
    }

    #[tokio::test]
    async fn an_invalid_request_with_no_readable_id_goes_on_to_rmcp() {
        for line in [
            r#"{"jsonrpc":"2.0","method":"ping","params":5}"#,
            r#"{"jsonrpc":"2.0","id":1.5,"method":"ping","params":5}"#,
            r#"{"jsonrpc":"2.0","id":{},"method":"ping","params":5}"#,
            r#"{"jsonrpc":"2.0","id":null,"method":"ping","params":5}"#,
            "not json",
            "[1,2]",
        ] {
            let (passed, answers) = refused(&format!("{line}\n"), 4096).await;
            assert_eq!(passed, format!("{line}\n"), "{line}");
            assert!(answers.is_empty(), "{line}");
        }
    }

    #[tokio::test]
    async fn a_valid_request_and_a_valid_notification_are_passed_on_as_they_were() {
        let input = format!("{VALID}\n{NOTIFICATION}\n\n");
        let (passed, answers) = refused(&input, 4096).await;
        assert_eq!(passed, input);
        assert!(answers.is_empty());
    }

    #[tokio::test]
    async fn an_interleaved_session_keeps_each_line_with_its_own_answer() {
        let invalid_two = r#"{"jsonrpc":"2.0","id":"two","method":"tools/list","params":1}"#;
        let input = format!("{VALID}\n{INVALID_WITH_ID}\n{NOTIFICATION}\n{invalid_two}\n{VALID}\n");
        for chunk in [1, 7, 4096] {
            let (passed, answers) = refused(&input, chunk).await;
            assert_eq!(passed, format!("{VALID}\n{NOTIFICATION}\n{VALID}\n"));
            let ids: Vec<&Value> = answers.iter().map(|a| &a["id"]).collect();
            assert_eq!(ids, [&json!(7), &json!("two")], "chunk {chunk}");
        }
    }

    #[tokio::test]
    async fn a_last_invalid_request_without_its_newline_is_answered_too() {
        let (passed, answers) = refused(INVALID_WITH_ID, 4096).await;
        assert_eq!(passed, "");
        assert_eq!(answers[0]["id"], 7);
    }

    #[tokio::test]
    async fn a_response_that_is_malformed_is_not_answered() {
        // No `method`: a response of the client's, which is never answered.
        let line = r#"{"jsonrpc":"2.0","id":3,"error":"x"}"#;
        let (passed, answers) = refused(&format!("{line}\n"), 4096).await;
        assert_eq!(passed, format!("{line}\n"));
        assert!(answers.is_empty());
    }

    #[tokio::test]
    async fn a_line_longer_than_rmcp_reads_is_passed_on_unread() {
        // `rmcp` discards it; it is not held (or answered) here.
        let long = format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"ping","params":5,"pad":"{}"}}"#,
            "x".repeat(MAX_LINE + 10)
        );
        let input = format!("{long}\n{INVALID_WITH_ID}\n");
        let (passed, answers) = refused(&input, 1 << 16).await;
        assert_eq!(passed, format!("{long}\n"));
        assert_eq!(answers.len(), 1);
        assert_eq!(answers[0]["id"], 7);
    }

    #[tokio::test]
    async fn a_line_far_below_the_limit_is_still_answered_when_refused() {
        // 2 MiB: well over a few KiB or a MiB, well under what `rmcp` reads.
        let long = format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"ping","params":5,"pad":"{}"}}"#,
            "x".repeat(2 * 1024 * 1024)
        );
        let (passed, answers) = refused(&format!("{long}\n"), 1 << 16).await;
        assert_eq!(passed, "");
        assert_eq!(answers.len(), 1);
        assert_eq!(answers[0]["id"], 5);
    }

    /// What `Frames` writes for the one `line`.
    async fn written(line: &str) -> String {
        through(&[line.as_bytes(), b"\n"], 4096).await
    }

    #[tokio::test]
    async fn an_error_answer_with_no_id_is_written_with_a_null_id() {
        let out = written(r#"{"jsonrpc":"2.0","error":{"code":-1,"message":"m"}}"#).await;
        let value: Value = serde_json::from_str(out.trim_end()).unwrap();
        assert_eq!(value["id"], Value::Null);
        assert!(value.as_object().unwrap().contains_key("id"));
    }

    #[tokio::test]
    async fn a_frame_that_is_not_an_error_answer_is_written_as_it_was() {
        for line in [
            // The key is not written out, so the frame is not looked into.
            r#"{"jsonrpc":"2.0","\u0065rror":{"code":-1,"message":"m"}}"#,
            // A request that carries an `error` member is not an answer.
            r#"{"jsonrpc":"2.0","method":"m","error":{"code":-1}}"#,
            // `error` only deeper down.
            r#"{"jsonrpc":"2.0","result":{"error":1}}"#,
            // Already has an id.
            r#"{"jsonrpc":"2.0","id":3,"error":{"code":-1}}"#,
        ] {
            assert_eq!(written(line).await, format!("{line}\n"), "{line}");
        }
    }

    #[tokio::test]
    async fn a_client_that_does_not_read_stops_the_writes_instead_of_filling_memory() {
        // Nothing reads the other end of a 1-byte pipe: the task blocks on the
        // first frame, and the queue (QUEUE frames) then holds the writer back.
        let (writer, _unread) = tokio::io::duplex(1);
        let (mut frames, _input, _drain) = pair(writer, tokio::io::empty());
        let frame = b"{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}\n";
        let mut written = 0;
        let blocked = tokio::time::timeout(std::time::Duration::from_millis(300), async {
            for _ in 0..(QUEUE * 4) {
                frames.write_all(frame).await.unwrap();
                written += 1;
            }
        })
        .await;
        assert!(blocked.is_err(), "{written} frames were all taken");
        assert!(written <= QUEUE + 2, "{written} frames were taken");
    }

    #[tokio::test]
    async fn a_line_with_neither_method_nor_result_is_an_invalid_request_with_its_id() {
        let line = r#"{"jsonrpc":"2.0","id":3}"#;
        let (passed, answers) = refused(&format!("{line}\n"), 4096).await;
        assert_eq!(passed, "");
        assert_eq!(answers.len(), 1);
        assert_eq!(answers[0]["id"], 3);
        assert_eq!(answers[0]["error"]["code"], -32600);
    }

    #[tokio::test]
    async fn a_malformed_response_with_a_result_is_not_answered_either() {
        for line in [
            r#"{"jsonrpc":"2.0","id":3,"result":"x"}"#,
            r#"{"jsonrpc":"2.0","id":3,"error":5}"#,
        ] {
            let (_passed, answers) = refused(&format!("{line}\n"), 4096).await;
            assert!(answers.is_empty(), "{line}");
        }
    }

    #[tokio::test]
    async fn an_id_that_is_negative_or_past_i64_is_echoed_as_it_is() {
        for id in ["-3", "18446744073709551615"] {
            let line = format!(r#"{{"jsonrpc":"2.0","id":{id},"method":"ping","params":5}}"#);
            let (passed, answers) = refused(&format!("{line}\n"), 4096).await;
            assert_eq!(passed, "", "{id}");
            assert_eq!(answers.len(), 1, "{id}");
            assert_eq!(answers[0]["id"].to_string(), id);
        }
        // An id that is neither a string nor an integer cannot be answered.
        let line = r#"{"jsonrpc":"2.0","id":1.5,"method":"ping","params":5}"#;
        let (_passed, answers) = refused(&format!("{line}\n"), 4096).await;
        assert!(answers.is_empty());
    }

    /// Fills the queue of `frames` behind a pipe nobody reads: the writer
    /// holds one frame and the queue the rest, so the next one has no room.
    async fn fill(frames: &mut Frames) -> String {
        let frame = "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}\n";
        for _ in 0..=QUEUE {
            frames.write_all(frame.as_bytes()).await.unwrap();
        }
        frame.repeat(QUEUE + 1)
    }

    /// One poll of the shutdown, with no one to wake.
    fn poll_shutdown(frames: &mut Frames) -> Poll<io::Result<()>> {
        Pin::new(frames).poll_shutdown(&mut Context::from_waker(std::task::Waker::noop()))
    }

    /// A shutdown waits for room for what is left (the last frame, then the
    /// close) instead of losing it, and a second one finds nothing to do.
    #[tokio::test]
    async fn a_shutdown_of_a_full_queue_waits_and_loses_nothing() {
        for last in ["", "{\"jsonrpc\":\"2.0\",\"id\":2,\"result\":{}}"] {
            let (writer, mut peer) = tokio::io::duplex(1);
            let (mut frames, _input, _drain) = pair(writer, tokio::io::empty());
            let queued = fill(&mut frames).await;
            frames.write_all(last.as_bytes()).await.unwrap();
            assert!(poll_shutdown(&mut frames).is_pending(), "{last:?}");
            let reader = tokio::spawn(async move {
                let mut text = String::new();
                peer.read_to_string(&mut text).await.map(|_| text)
            });
            frames.shutdown().await.unwrap();
            assert_eq!(reader.await.unwrap().unwrap(), queued + last);
            frames.shutdown().await.unwrap();
        }
    }

    /// Once the writer has failed, a write is a broken pipe, and a shutdown
    /// with a line still unfinished says why the writer failed.
    #[tokio::test]
    async fn a_writer_that_failed_refuses_later_writes_and_reports_why_at_shutdown() {
        let (mut frames, _input, _drain) = pair(Refusing, tokio::io::empty());
        let frame = b"{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}\n";
        frames.write_all(frame).await.unwrap();
        frames.write_all(b"unfinished").await.unwrap();
        // Lets the writer task take the frame and end.
        tokio::task::yield_now().await;
        let write = frames.write_all(frame).await.unwrap_err();
        assert_eq!(write.kind(), io::ErrorKind::BrokenPipe);
        let shutdown = frames.shutdown().await.unwrap_err();
        assert_eq!(shutdown.to_string(), "closed");
    }

    /// An answer to an invalid request waits for room in the queue like any
    /// frame, whether the request ends in a newline or the input ends with it.
    #[tokio::test]
    async fn a_refusal_waits_for_room_and_is_then_written() {
        for request in [format!("{INVALID_WITH_ID}\n"), INVALID_WITH_ID.to_owned()] {
            let (writer, mut peer) = tokio::io::duplex(1);
            let (mut frames, mut input, _drain) =
                pair(writer, io::Cursor::new(request.clone().into_bytes()));
            let queued = fill(&mut frames).await;
            let mut passed = String::new();
            let mut context = Context::from_waker(std::task::Waker::noop());
            let mut bytes = [0; 64];
            let mut read = ReadBuf::new(&mut bytes);
            assert!(
                Pin::new(&mut input)
                    .poll_read(&mut context, &mut read)
                    .is_pending(),
                "{request:?}"
            );
            let reader = tokio::spawn(async move {
                let mut text = String::new();
                peer.read_to_string(&mut text).await.map(|_| text)
            });
            input.read_to_string(&mut passed).await.unwrap();
            drop(input);
            frames.shutdown().await.unwrap();
            assert_eq!(passed, "", "{request:?}");
            let written = reader.await.unwrap().unwrap();
            let answer = written.strip_prefix(&queued).unwrap();
            let answer: Value = serde_json::from_str(answer).unwrap();
            assert_eq!(answer["id"], 7, "{request:?}");
            assert_eq!(answer["error"]["code"], -32600, "{request:?}");
        }
    }

    /// The client's stream, failing.
    struct Unreadable;

    impl AsyncRead for Unreadable {
        fn poll_read(
            self: Pin<&mut Self>,
            _: &mut Context<'_>,
            _: &mut ReadBuf<'_>,
        ) -> Poll<io::Result<()>> {
            Poll::Ready(Err(io::Error::other("stdin went away")))
        }
    }

    #[tokio::test]
    async fn a_stream_that_cannot_be_read_is_the_readers_error() {
        let (writer, _peer) = tokio::io::duplex(64);
        let (_frames, mut input, _drain) = pair(writer, Unreadable);
        let error = input.read_to_end(&mut Vec::new()).await.unwrap_err();
        assert_eq!(error.to_string(), "stdin went away");
    }

    #[test]
    fn a_line_that_only_looks_like_an_error_answer_is_left_as_it_is() {
        for line in [&br#"["error"]"#[..], br#"{"error""#] {
            assert_eq!(fixed(line), line);
        }
    }
}
