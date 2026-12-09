//! The language server host: LSP messages (#182, #185 P2.8) and the header
//! reader (#843).

use arbitrary::Unstructured;

use crate::Target;
use crate::input::rest;

mod sessions;
use sessions::{Init, Mode};

/// The LSP host's targets.
pub const TARGETS: &[Target] = &[
    // Format 2: the input starts with the draw of how the client
    // initializes (`Init::draw`), four bytes of zeros for the plainest.
    Target {
        name: "protocol",
        format: 2,
        run: protocol,
    },
    Target {
        name: "framing",
        format: 2,
        run: framing,
    },
    Target {
        name: "session",
        format: 1,
        run: session_batch,
    },
    Target {
        name: "message_session",
        format: 1,
        run: message_session,
    },
];

fn protocol(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let init = Init::draw(u)?;
    session_with(&init, rest(u));
    Ok(())
}

/// The bytes as a client's raw stream, after a correctly framed `initialize`
/// the draw describes when its first byte asks for one.
fn framing(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let first = u.arbitrary::<bool>()?;
    let init = Init::draw(u)?;
    let mut input = Vec::new();
    if first {
        let body = init
            .initialize(0, None, std::path::Path::new("/"))
            .to_string();
        input.extend(format!("Content-Length: {}\r\n\r\n{body}", body.len()).as_bytes());
    }
    input.extend(rest(u));
    unframed(&input);
    Ok(())
}

/// A drawn session as one batch through `serve` (see [`sessions`]).
fn session_batch(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    sessions::session(u, Mode::Batch)
}

/// The same session one message at a time through `MessageSession::handle`.
fn message_session(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    sessions::session(u, Mode::Stepwise)
}

/// Run a session of LSP messages against the host: each `\0`-separated
/// chunk of `data` is one message body, framed with its length, after an
/// `initialize` and before `shutdown` and `exit`. A handler that panics is
/// a failure even though the host would answer `-32603`: libFuzzer's panic
/// hook aborts first, and a replay, which has no such hook, looks for the
/// answer.
pub fn session(data: &[u8]) {
    session_with(&Init::default(), data);
}

fn session_with(init: &Init, data: &[u8]) {
    let (_, output) = run_session_with(init, data);
    no_internal_error(&output);
}

/// [`session`]'s run: what `serve` returned and everything it wrote.
pub fn run_session(data: &[u8]) -> (std::io::Result<()>, Vec<u8>) {
    run_session_with(&Init::default(), data)
}

fn run_session_with(init: &Init, data: &[u8]) -> (std::io::Result<()>, Vec<u8>) {
    let mut input = Vec::new();
    let mut frame = |body: &[u8]| {
        input.extend(format!("Content-Length: {}\r\n\r\n", body.len()).as_bytes());
        input.extend(body);
    };
    frame(
        init.initialize(0, None, std::path::Path::new("/"))
            .to_string()
            .as_bytes(),
    );
    frame(br#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#);
    for body in data.split(|b| *b == 0) {
        if !body.is_empty() {
            frame(body);
        }
    }
    frame(br#"{"jsonrpc":"2.0","id":999999,"method":"shutdown"}"#);
    frame(br#"{"jsonrpc":"2.0","method":"exit"}"#);
    let mut output = Vec::new();
    let result = opentide_lsp::serve(std::io::Cursor::new(input), &mut output);
    (result, output)
}

/// A handler that panicked was answered `-32603`: no input may cause one.
fn no_internal_error(output: &[u8]) {
    let text = String::from_utf8_lossy(output);
    assert!(
        !text.contains("\"code\":-32603"),
        "a handler failed: {text}"
    );
}

/// The bytes a client sends, unframed: `data` is the whole input stream of
/// a session, headers included. `session` frames every body correctly; this
/// one reaches the header reader (`Content-Length`, `Content-Type`, line
/// endings, short and oversized bodies). A panic, or a read that does not
/// end, is the failure; an error return (a broken header ends the session)
/// is not.
pub fn unframed(data: &[u8]) {
    let mut output = Vec::new();
    let _ = opentide_lsp::serve(std::io::Cursor::new(data), &mut output);
    no_internal_error(&output);
}

#[cfg(test)]
mod tests {
    use std::panic::catch_unwind;

    use serde_json::json;

    use super::*;

    /// A `didOpen` of a KQL document with `text`, as a message body.
    fn open(text: &str) -> String {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": "file:///w/t.kql", "languageId": "kql", "version": 1, "text": text}}})
        .to_string()
    }

    /// A request for the hover of a document that is not open, as a body.
    fn hover(id: u64) -> String {
        json!({"jsonrpc": "2.0", "id": id, "method": "textDocument/hover", "params": {
            "textDocument": {"uri": "file:///w/none.kql"},
            "position": {"line": 0, "character": 0}}})
        .to_string()
    }

    fn parses() -> u64 {
        opentide_kql::inspect::parse_count()
    }

    /// An answer that is an internal error is refused, any other is not.
    #[test]
    fn an_internal_error_is_a_failure() {
        no_internal_error(br#"{"jsonrpc":"2.0","id":1,"result":null}"#);
        no_internal_error(br#"{"jsonrpc":"2.0","id":1,"error":{"code":-32601,"message":"x"}}"#);
        let refused = catch_unwind(|| {
            no_internal_error(br#"{"jsonrpc":"2.0","id":1,"error":{"code":-32603,"message":"x"}}"#);
        });
        assert!(refused.is_err(), "-32603 is a handler that failed");
    }

    /// Each `\0`-separated chunk is one message, framed, between `initialized`
    /// and `shutdown`; an empty chunk is no message.
    #[test]
    fn a_session_frames_each_chunk_as_a_message_and_skips_the_empty_ones() {
        let data = format!("{}\0\0{}\0", hover(5), hover(6));
        let (result, output) = run_session(data.as_bytes());
        assert!(result.is_ok(), "{result:?}");
        let text = String::from_utf8_lossy(&output).into_owned();
        for id in [5, 6, 999_999] {
            assert!(
                text.contains(&format!("\"id\":{id}")),
                "no answer to {id}: {text}"
            );
        }
        // The `initialize`, the two hovers and the `shutdown`: four answers,
        // and no `parse error` of an empty body or of a body cut in pieces.
        assert_eq!(text.matches("Content-Length").count(), 4, "{text}");
        assert!(!text.contains("-32700"), "{text}");
    }

    /// A session of one chunk or none ends cleanly.
    #[test]
    fn a_session_of_no_message_answers_the_initialize_and_the_shutdown() {
        let (result, output) = run_session(b"");
        assert!(result.is_ok(), "{result:?}");
        let text = String::from_utf8_lossy(&output).into_owned();
        assert_eq!(text.matches("Content-Length").count(), 2, "{text}");
    }

    /// `session` runs the server on the messages: a document it is told of is
    /// analyzed on this thread.
    #[test]
    fn a_session_runs_the_server_on_its_messages() {
        let before = parses();
        session(open("T | take 11").as_bytes());
        assert!(parses() > before, "the server did not read the document");
    }

    /// The `protocol` target draws the client, then runs the rest as a session.
    #[test]
    fn the_protocol_target_runs_the_rest_of_its_input_as_a_session() {
        let mut input = vec![0u8; 4];
        input.extend(open("T | take 12").as_bytes());
        let before = parses();
        protocol(&mut Unstructured::new(&input)).expect("a draw");
        assert!(parses() > before, "the server did not read the document");
    }

    /// The `framing` target sends a correct `initialize` first when its first
    /// byte asks, then the rest of its input as the raw stream.
    #[test]
    fn the_framing_target_sends_the_rest_of_its_input_as_the_stream() {
        let stream = |text: &str| {
            let mut input = vec![1u8, 0, 0, 0, 0];
            for body in [
                r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#.to_string(),
                open(text),
            ] {
                input.extend(format!("Content-Length: {}\r\n\r\n{body}", body.len()).as_bytes());
            }
            input
        };
        let before = parses();
        framing(&mut Unstructured::new(&stream("T | take 13"))).expect("a draw");
        assert!(parses() > before, "the server did not read the stream");
    }

    /// `unframed` hands the bytes to the header reader and the server.
    #[test]
    fn an_unframed_stream_is_read_by_the_server() {
        let init = Init::default()
            .initialize(0, None, std::path::Path::new("/"))
            .to_string();
        let mut data = Vec::new();
        for body in [
            init,
            r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#.to_string(),
            open("T | take 14"),
        ] {
            data.extend(format!("Content-Length: {}\r\n\r\n{body}", body.len()).as_bytes());
        }
        let before = parses();
        unframed(&data);
        assert!(parses() > before, "the server did not read the stream");
        // A broken header ends the session; it is no failure.
        unframed(b"Content-Length: nope\r\n\r\n{}");
    }
}
