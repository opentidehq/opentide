//! The wasm32-unknown-unknown build: `highlight()`, `legend()`, and the
//! language server itself ([`LanguageServer`]) for a browser worker. Do not
//! mix WASI in this artifact.
//!
//! Build it with `scripts/engine/build-wasm.sh`. The engine is pure Rust (ADR
//! 0012), so the module needs no C toolchain and no libc, and imports nothing
//! but wasm-bindgen's glue.

// Linked for its `js` feature only (Cargo.toml): the clock the engine reads.
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
use jiff as _;
use opentide::analysis::{self, LanguageId};
use wasm_bindgen::prelude::*;

/// The semantic token legend: the HighlightSpec capture names, in the order
/// the token types' indices refer to.
#[wasm_bindgen]
pub fn legend() -> js_sys::Array {
    let arr = js_sys::Array::new();
    for name in legend_names() {
        arr.push(&JsValue::from_str(&name));
    }
    arr
}

/// [`legend`]'s names, without the JavaScript array: js-sys runs only on
/// wasm32, so the logic stays here, where native tests reach it.
fn legend_names() -> Vec<String> {
    analysis::legend()
}

/// Highlight `language_id` source bytes. Usable without a full language client.
#[wasm_bindgen]
pub fn highlight(language_id: &str, bytes: &[u8]) -> Result<JsValue, JsValue> {
    let json = highlight_json(language_id, bytes).map_err(|e| JsValue::from_str(&e))?;
    js_sys::JSON::parse(&json).map_err(|e| JsValue::from_str(&format!("{e:?}")))
}

/// [`highlight`]'s result as JSON text, or its error message: the part
/// native tests reach (js-sys runs only on wasm32).
fn highlight_json(language_id: &str, bytes: &[u8]) -> Result<String, String> {
    highlight_json_within(language_id, bytes, u64::MAX)
}

/// [`highlight_json`] with a lower text bound `limit`, which a test passes to
/// try the edge without a 4 GiB array (#2713); `highlight` passes `u64::MAX`,
/// so the facade's check is the one that decides.
fn highlight_json_within(language_id: &str, bytes: &[u8], limit: u64) -> Result<String, String> {
    let language =
        LanguageId::parse(language_id).ok_or_else(|| format!("unknown language {language_id}"))?;
    // Before the bytes are read: the engine's offsets are `u32` (#2713).
    refuse_oversize(bytes.len(), limit)?;
    let text = std::str::from_utf8(bytes).map_err(|e| e.to_string())?;
    let result = analysis::try_highlight(language, text).map_err(|e| e.to_string())?;
    serde_json::to_string(&result).map_err(|e| e.to_string())
}

/// The error message for a text of `len` bytes at or past the text bound
/// (4 GiB less one byte) or `limit`, `Ok` below both: the length is the
/// decision, so a test tries the edge without a 4 GiB array.
fn refuse_oversize(len: usize, limit: u64) -> Result<(), String> {
    opentide::analysis::check_text_len(len as u64).map_err(|e| e.to_string())?;
    if (len as u64) >= limit {
        return Err(opentide::analysis::TextTooLarge { len: len as u64 }.to_string());
    }
    Ok(())
}

/// The engine's version: the crate version every `opentide-*` crate shares.
#[wasm_bindgen]
pub fn version() -> String {
    opentide::lsp::VERSION.to_string()
}

/// The opentide language server (`opentide-lsp`), one JSON-RPC message at a
/// time: a worker hands [`LanguageServer::handle`] each message its client
/// posts and posts back what it returns (`serveLanguageServer` in
/// `@opentide/lsp-worker`). It is the server `--stdio` runs, with no stdio
/// and no filesystem: the client supplies the workspace on `initialize`
/// (`initializationOptions.workspace`, see `opentide::lsp::MessageSession`).
#[wasm_bindgen]
pub struct LanguageServer {
    session: opentide::lsp::MessageSession,
}

#[wasm_bindgen]
impl LanguageServer {
    /// A server before `initialize`, which is the first message it expects.
    #[wasm_bindgen(constructor)]
    #[expect(
        clippy::new_without_default,
        reason = "JavaScript constructs it with `new LanguageServer()`; Default means nothing there"
    )]
    pub fn new() -> LanguageServer {
        LanguageServer {
            session: opentide::lsp::MessageSession::new(),
        }
    }

    /// One JSON-RPC message in, as JSON text without a `Content-Length`
    /// header; the messages the server sends back out, in order, each as JSON
    /// text.
    pub fn handle(&mut self, message: &str) -> Vec<String> {
        self.session.handle(message)
    }

    /// Whether the client has sent `exit`: the session handles nothing more.
    #[wasm_bindgen(getter)]
    pub fn closed(&self) -> bool {
        self.session.is_closed()
    }
}

#[cfg(test)]
mod tests {
    use super::LanguageServer;
    use opentide::analysis::{LanguageId, highlight};
    use serde_json::{Value, json};

    #[test]
    fn the_legend_is_the_highlight_spec_legend() {
        let names = super::legend_names();
        assert!(names.iter().any(|name| name == "keyword"), "{names:?}");
        assert_eq!(names, highlight(LanguageId::Kql, "").legend);
    }

    #[test]
    fn highlight_json_is_the_analysis_result_or_an_error_message() {
        let json: Value =
            serde_json::from_str(&super::highlight_json("kql", b"SecurityEvent | take 1").unwrap())
                .unwrap();
        assert_eq!(
            json,
            serde_json::to_value(highlight(LanguageId::Kql, "SecurityEvent | take 1")).unwrap()
        );
        assert_eq!(
            super::highlight_json("cobol", b"x").unwrap_err(),
            "unknown language cobol"
        );
        assert!(
            super::highlight_json("kql", &[0xff])
                .unwrap_err()
                .contains("utf-8"),
        );
    }

    #[test]
    fn a_text_at_four_gib_is_an_error_before_it_is_read() {
        assert!(super::refuse_oversize(u32::MAX as usize - 1, u64::MAX).is_ok());
        let error = super::refuse_oversize(u32::MAX as usize, u64::MAX).unwrap_err();
        assert!(error.contains("too large"), "{error}");
        assert!(error.contains("4294967295"), "{error}");
    }

    #[test]
    fn highlight_json_refuses_bytes_at_the_limit_before_decoding_them() {
        let text = b"T | take";
        assert!(super::highlight_json_within("kql", text, 9).is_ok());
        let error = super::highlight_json_within("kql", text, 8).unwrap_err();
        assert!(error.contains("too large"), "{error}");
        // Refused before the bytes are read as UTF-8.
        let error = super::highlight_json_within("kql", &[0xff; 8], 8).unwrap_err();
        assert!(error.contains("too large"), "{error}");
    }

    #[test]
    fn highlight_kql_and_spl() {
        let k = highlight(LanguageId::Kql, "SecurityEvent | take 1");
        assert!(k.tokens.iter().any(|t| t.capture == "keyword"));
        let s = highlight(LanguageId::Spl, "index=main | stats count by host");
        assert!(s.tokens.iter().any(|t| t.capture == "operator.pipe"));
    }

    fn send(server: &mut LanguageServer, message: Value) -> Vec<Value> {
        server
            .handle(&message.to_string())
            .iter()
            .map(|text| serde_json::from_str(text).unwrap())
            .collect()
    }

    /// The export drives the stdio server's own session: the same handshake,
    /// diagnostics and shutdown, with no stdio.
    #[test]
    fn the_language_server_answers_one_message_at_a_time() {
        let mut server = LanguageServer::new();
        let init = send(
            &mut server,
            json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": { "processId": null, "rootUri": null, "capabilities": {} } }),
        );
        assert_eq!(init[0]["result"]["serverInfo"]["name"], "opentide-lsp");
        assert_eq!(
            init[0]["result"]["serverInfo"]["version"],
            super::version().as_str()
        );
        let published = send(
            &mut server,
            json!({ "jsonrpc": "2.0", "method": "textDocument/didOpen",
                "params": { "textDocument": { "uri": "untitled:q.esql", "languageId": "esql", "version": 1,
                    "text": "FROM logs-* | WEHRE x == 1" } } }),
        );
        let codes: Vec<&str> = published[0]["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|d| d["code"].as_str())
            .collect();
        assert!(codes.contains(&"esql_unknown_command"), "{codes:?}");
        send(
            &mut server,
            json!({ "jsonrpc": "2.0", "id": 2, "method": "shutdown" }),
        );
        assert!(!server.closed());
        send(&mut server, json!({ "jsonrpc": "2.0", "method": "exit" }));
        assert!(server.closed());
    }
}
