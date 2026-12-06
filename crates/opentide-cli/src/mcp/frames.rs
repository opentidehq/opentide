//! The frames the server writes: an error answer that names no request gets the
//! `id` JSON-RPC 2.0 requires (#2880).
//!
//! `rmcp`'s transport answers a line that is JSON but not a request (params
//! that are not an object, a wrong `jsonrpc` version, no `method`...) with
//! `{"jsonrpc":"2.0","error":{"code":-32600,"message":"Invalid request"}}`:
//! no `id` member at all. JSON-RPC 2.0 section 5 makes the member REQUIRED:
//! the request's id, or `null` when it could not be read. The transport drops
//! the id of the line it refuses, and which line a reply answers cannot be told
//! from outside it, so this writes `null`: the member is there, and a client
//! that takes it for the answer to nothing in particular is right.
//!
//! [`NullId`] wraps the stream the frames go to. A frame is a line; each line
//! is passed on as it was, but an error with no `id` (and no `method`), which
//! is never a frame of the server's own (a handler's error carries its id),
//! gets `"id":null`.

use std::io;
use std::pin::Pin;
use std::task::{Context, Poll, ready};

use serde_json::Value;
use tokio::io::AsyncWrite;

/// The writer of the frames, in front of `inner`.
pub struct NullId<W> {
    inner: W,
    /// Bytes of a line that is not complete yet.
    partial: Vec<u8>,
    /// Bytes ready for `inner` that it has not taken yet.
    pending: Vec<u8>,
}

impl<W> NullId<W> {
    /// Frames to `inner`, an error with no id given a null one.
    pub fn new(inner: W) -> Self {
        Self {
            inner,
            partial: Vec::new(),
            pending: Vec::new(),
        }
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

impl<W: AsyncWrite + Unpin> NullId<W> {
    /// Hands `inner` what is pending, as much as it takes.
    fn drain(&mut self, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        while !self.pending.is_empty() {
            let written = ready!(Pin::new(&mut self.inner).poll_write(cx, &self.pending))?;
            if written == 0 {
                return Poll::Ready(Err(io::ErrorKind::WriteZero.into()));
            }
            self.pending.drain(..written);
        }
        Poll::Ready(Ok(()))
    }
}

impl<W: AsyncWrite + Unpin> AsyncWrite for NullId<W> {
    fn poll_write(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        let this = &mut *self;
        // What an earlier write left is the inner writer's before more is taken.
        ready!(this.drain(cx))?;
        for byte in buf {
            if *byte == b'\n' {
                let line = std::mem::take(&mut this.partial);
                this.pending.extend(fixed(&line));
                this.pending.push(b'\n');
            } else {
                this.partial.push(*byte);
            }
        }
        // Taken whole: what the inner writer has not yet taken is drained by the
        // next write or flush; an error it gives now is this write's.
        if let Poll::Ready(Err(error)) = this.drain(cx) {
            return Poll::Ready(Err(error));
        }
        Poll::Ready(Ok(buf.len()))
    }

    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        let this = &mut *self;
        ready!(this.drain(cx))?;
        Pin::new(&mut this.inner).poll_flush(cx)
    }

    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        let this = &mut *self;
        // A last frame without its newline goes out as it is.
        if !this.partial.is_empty() {
            let line = std::mem::take(&mut this.partial);
            this.pending.extend(fixed(&line));
        }
        ready!(this.drain(cx))?;
        Pin::new(&mut this.inner).poll_shutdown(cx)
    }
}

#[cfg(test)]
mod tests {
    use tokio::io::{AsyncReadExt, AsyncWriteExt};

    use super::*;

    const HEADLESS: &str =
        r#"{"jsonrpc":"2.0","error":{"code":-32600,"message":"Invalid request"}}"#;

    /// What `NullId` writes for `writes`, each a separate write.
    async fn through(writes: &[&[u8]], capacity: usize) -> String {
        let (inner, mut peer) = tokio::io::duplex(capacity);
        let reader = tokio::spawn(async move {
            let mut bytes = Vec::new();
            peer.read_to_end(&mut bytes).await.map(|_| bytes)
        });
        let mut frames = NullId::new(inner);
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
    async fn a_write_the_pipe_refuses_is_an_error_of_that_write() {
        let mut frames = NullId::new(Refusing);
        let outcome = frames
            .write_all(b"{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}\n")
            .await;
        assert_eq!(outcome.unwrap_err().kind(), io::ErrorKind::BrokenPipe);
    }
}
