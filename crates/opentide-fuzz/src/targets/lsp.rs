//! The language server host: LSP messages (#182, #185 P2.8) and the header
//! reader (#843).

use arbitrary::Unstructured;

use crate::Target;
use crate::input::rest;

mod sessions;
pub use sessions::strict;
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
