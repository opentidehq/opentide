//! The frames of the stdio stream that name a request wrongly (#2880).
//!
//! `rmcp`'s transport answers a line that is JSON but not a request (params
//! that are not an object, a wrong `jsonrpc` version, no `method`...) with
//! `{"jsonrpc":"2.0","error":{"code":-32600,"message":"Invalid request"}}`:
//! no `id` member at all. JSON-RPC 2.0 section 5 makes the member REQUIRED:
//! the request's id, or `null` when it could not be read. The transport drops
//! the id of the line it refuses, and which line a reply answers cannot be told
//! from outside it, so the two sides of the stream are wrapped:
//!
//! - [`Refuse`] reads the client's lines before `rmcp` does. A line `rmcp` would
//!   refuse (it is not a [`ClientJsonRpcMessage`]) that carries an id it can read (a
//!   string or an integer) is answered here, with `-32600` and that id, and is not
//!   passed on. Every other line goes through as it was.
//! - [`Frames`] is the writer of the frames. Each line is passed on as it was, but
//!   an error with no `id` (and no `method`), which is never a frame of the
//!   server's own (a handler's error carries its id), gets `"id":null`: the
//!   answer to a line with no id to read.
//!
//! Both write through one task that owns the stream, a whole frame at a time, so
//! an answer given here is never cut into a frame of `rmcp`'s, and the answers
//! keep the order of the lines they answer.

use std::future::Future;
use std::io;
use std::pin::Pin;
use std::task::{Context, Poll};

use rmcp::model::ClientJsonRpcMessage;
use serde_json::{Value, json};
use tokio::io::{AsyncRead, AsyncWrite, AsyncWriteExt, ReadBuf};
use tokio::sync::mpsc::{UnboundedReceiver, UnboundedSender, unbounded_channel};
use tokio::task::JoinHandle;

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
    mut frames: UnboundedReceiver<Message>,
) -> JoinHandle<io::Result<()>>
where
    W: AsyncWrite + Send + Unpin + 'static,
{
    tokio::spawn(async move {
        while let Some(Message::Frame(frame)) = frames.recv().await {
            inner.write_all(&frame).await?;
            inner.flush().await?;
        }
        inner.shutdown().await
    })
}

/// The writer of the frames and the way to answer a line of the client's, in
/// front of `inner`.
pub fn pair<W>(inner: W) -> (Frames, Replies)
where
    W: AsyncWrite + Send + Unpin + 'static,
{
    let (sender, receiver) = unbounded_channel();
    let task = spawn_writer(inner, receiver);
    (
        Frames {
            sender: sender.clone(),
            partial: Vec::new(),
            task: Some(task),
            closed: false,
        },
        Replies { sender },
    )
}

/// The writer of the frames: an error with no id gets a null one.
pub struct Frames {
    sender: UnboundedSender<Message>,
    /// Bytes of a line that is not complete yet.
    partial: Vec<u8>,
    task: Option<JoinHandle<io::Result<()>>>,
    closed: bool,
}

/// The way [`Refuse`] writes an answer.
#[derive(Clone)]
pub struct Replies {
    sender: UnboundedSender<Message>,
}

impl Replies {
    /// The `-32600` answer to the request `id` names; a stream that is gone has
    /// no one to answer.
    fn invalid_request(&self, id: &Value) {
        let mut frame = serde_json::to_vec(&json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": {"code": -32600, "message": "Invalid request"},
        }))
        .unwrap_or_default();
        frame.push(b'\n');
        let _gone = self.sender.send(Message::Frame(frame));
    }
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

impl Frames {
    fn send(&self, line: &[u8]) -> io::Result<()> {
        let mut frame = fixed(line);
        frame.push(b'\n');
        self.sender
            .send(Message::Frame(frame))
            .map_err(|_| io::Error::from(io::ErrorKind::BrokenPipe))
    }
}

impl AsyncWrite for Frames {
    fn poll_write(
        mut self: Pin<&mut Self>,
        _: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        let this = &mut *self;
        for byte in buf {
            if *byte == b'\n' {
                let line = std::mem::take(&mut this.partial);
                this.send(&line)?;
            } else {
                this.partial.push(*byte);
            }
        }
        Poll::Ready(Ok(buf.len()))
    }

    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        // The task flushes after each frame; one it could not write is the
        // shutdown's error, and a later write's.
        Poll::Ready(Ok(()))
    }

    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        let this = &mut *self;
        if !this.closed {
            this.closed = true;
            // A last frame without its newline goes out as it is.
            if !this.partial.is_empty() {
                let line = std::mem::take(&mut this.partial);
                let _gone = this.send(&line);
            }
            let _gone = this.sender.send(Message::Close);
        }
        let Some(task) = this.task.as_mut() else {
            return Poll::Ready(Ok(()));
        };
        let outcome = match Pin::new(task).poll(cx) {
            Poll::Pending => return Poll::Pending,
            Poll::Ready(outcome) => outcome,
        };
        this.task = None;
        Poll::Ready(outcome.unwrap_or_else(|error| Err(io::Error::other(error))))
    }
}

/// The id of the request `line` is, when `rmcp` would refuse it and the id is one
/// it could have answered: a string or an integer.
fn refused_id(line: &[u8]) -> Option<Value> {
    if line.iter().all(u8::is_ascii_whitespace)
        || serde_json::from_slice::<ClientJsonRpcMessage>(line).is_ok()
    {
        return None;
    }
    let Ok(Value::Object(message)) = serde_json::from_slice::<Value>(line) else {
        return None;
    };
    let id = message.get("id")?;
    (id.is_string() || id.is_i64() || id.is_u64()).then(|| id.clone())
}

/// The client's stream, in front of `inner`: a line `rmcp` would refuse and
/// whose id can be read is answered here and not passed on.
pub struct Refuse<R> {
    inner: R,
    replies: Replies,
    /// Bytes of a line that is not complete yet.
    partial: Vec<u8>,
    /// Bytes to hand `rmcp`, from `taken` on.
    ready: Vec<u8>,
    taken: usize,
    eof: bool,
}

impl<R> Refuse<R> {
    /// `inner`, its refused lines answered through `replies`.
    pub fn new(inner: R, replies: Replies) -> Self {
        Self {
            inner,
            replies,
            partial: Vec::new(),
            ready: Vec::new(),
            taken: 0,
            eof: false,
        }
    }

    /// Passes `line` on (with its `newline`), or answers it.
    fn line(&mut self, newline: &[u8]) {
        let line = std::mem::take(&mut self.partial);
        match refused_id(&line) {
            Some(id) => self.replies.invalid_request(&id),
            None => {
                self.ready.extend(line);
                self.ready.extend(newline);
            }
        }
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
            if this.eof {
                return Poll::Ready(Ok(()));
            }
            let mut chunk = [0_u8; 4096];
            let mut read = ReadBuf::new(&mut chunk);
            match Pin::new(&mut this.inner).poll_read(cx, &mut read) {
                Poll::Pending => return Poll::Pending,
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Ready(Ok(())) => {}
            }
            if read.filled().is_empty() {
                // A last line without its newline is read as it is.
                this.eof = true;
                this.line(b"");
                continue;
            }
            for byte in read.filled() {
                if *byte == b'\n' {
                    this.line(b"\n");
                } else {
                    this.partial.push(*byte);
                }
            }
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
        let (mut frames, _replies) = pair(inner);
        for write in writes {
            frames.write_all(write).await.unwrap();
        }
        frames.shutdown().await.unwrap();
        String::from_utf8(reader.await.unwrap().unwrap()).unwrap()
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
        let (mut frames, _replies) = pair(Refusing);
        frames
            .write_all(b"{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}\n")
            .await
            .unwrap();
        let outcome = frames.shutdown().await;
        assert_eq!(outcome.unwrap_err().kind(), io::ErrorKind::BrokenPipe);
    }

    /// What `Refuse` hands on and what it answered, for `input` in chunks of
    /// `chunk` bytes.
    async fn refused(input: &str, chunk: usize) -> (String, Vec<Value>) {
        let (inner, mut peer) = tokio::io::duplex(1 << 16);
        let (writer, mut answers) = tokio::io::duplex(1 << 16);
        let (frames, replies) = pair(writer);
        let mut reader = Refuse::new(inner, replies);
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
}
