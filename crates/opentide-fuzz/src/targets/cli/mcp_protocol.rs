//! `mcp_protocol` and `mcp_framing`: the JSON-RPC layer of `opentide mcp start`
//! (#2835), on `Server::run` over two in-memory pipes, the way the command
//! serves stdio.
//!
//! `mcp_protocol` is a client that takes turns: it says `initialize` and waits
//! for the answer, sends `initialized`, then each message of the input as one
//! line (drawn requests and notifications, or `\0`-separated bodies), and
//! after each request waits for its response before it sends the next. So no
//! timer is needed, and none is used: the session ends when the client closes
//! its end, and what is checked is what the server wrote:
//!
//! - every line is one JSON-RPC 2.0 message, and nothing else is on the stream;
//! - a response has the id of a request that was sent, and each request that
//!   asked for one got exactly one (a request nothing answers fails the wait,
//!   which is bounded: that is a hang, not a model of time);
//! - a notification is answered by nothing;
//! - no answer is the internal error (`-32603`), and none holds the credential
//!   the server was given.
//!
//! `mcp_framing` hands the bytes as the client's raw stream to the same
//! server and checks the framing of what comes back (the first two points,
//! and no internal error), without taking turns.

use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use arbitrary::Unstructured;
use serde_json::{Value, json};
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use tokio::sync::Notify;

use super::mcp::{arguments, corpus_server, string, uri};
use crate::input::rest;
use crate::oracles;

/// The longest the client waits for an answer: a bound that says the server
/// hung, never a model of anything.
const HANG: Duration = Duration::from_secs(60);

/// The credential in the server's environment: in no line it writes.
const CREDENTIAL: &str = "mcp-protocol-S3cretT0ken";

/// The protocol versions an `initialize` may name, and some that are not.
const VERSIONS: &[&str] = &[
    "2025-06-18",
    "2025-03-26",
    "2024-11-05",
    "2099-01-01",
    "",
    "1",
];

/// The most messages an input holds.
const MAX_MESSAGES: usize = 12;

/// The first byte picks how the messages come: even, drawn; odd, the rest of
/// the input as `\0`-separated bodies, one line each.
pub fn protocol(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let mode = u.arbitrary::<u8>()?;
    let version = (*u.choose(VERSIONS)?).to_owned();
    let mut lines: Vec<Vec<u8>> = Vec::new();
    if mode & 1 == 1 {
        lines = script_lines(rest(u));
    } else {
        let mut ids = Ids::default();
        for _ in 0..u.int_in_range(1..=MAX_MESSAGES)? {
            lines.push(message(u, &mut ids)?.into_bytes());
        }
    }
    session(&version, &lines);
    Ok(())
}

/// The rest of the input as lines: `\0`-separated bodies, at most
/// [`MAX_MESSAGES`], each on one line (a line break in one is a space).
fn script_lines(data: &[u8]) -> Vec<Vec<u8>> {
    data.split(|b| *b == 0)
        .take(MAX_MESSAGES)
        .map(|body| {
            body.iter()
                .map(|b| if *b == b'\n' { b' ' } else { *b })
                .collect()
        })
        .collect()
}

/// The bytes as the client's raw stream, to the end of input.
pub fn framing(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let data = rest(u).to_vec();
    // The client of this target does not wait for an answer before it writes the next
    // line, so a request id it repeats is in flight twice.
    let repeated = repeated_ids(&data);
    let Some((_scratch, server)) = corpus_server(CREDENTIAL) else {
        return Ok(());
    };
    let output = Arc::new(Mutex::new(Vec::<u8>::new()));
    let (client_write, server_read) = tokio::io::duplex(1 << 16);
    let (server_write, mut client_read) = tokio::io::duplex(1 << 16);
    let sink = Arc::clone(&output);
    let outcome = opentide_connectors::runtime::block_on(async move {
        let serving = tokio::spawn(server.run(server_read, server_write));
        let collecting = tokio::spawn(async move {
            let mut bytes = Vec::new();
            let _read = tokio::io::AsyncReadExt::read_to_end(&mut client_read, &mut bytes).await;
            if let Ok(mut out) = sink.lock() {
                *out = bytes;
            }
        });
        let mut client_write = client_write;
        let _written = client_write.write_all(&data).await;
        let _closed = client_write.shutdown().await;
        drop(client_write);
        let stopped = tokio::time::timeout(HANG, serving).await;
        let _collected = tokio::time::timeout(HANG, collecting).await;
        stopped.is_ok()
    });
    assert_eq!(
        outcome,
        Ok(true),
        "the server did not stop at the end of input"
    );
    let bytes = output.lock().map(|out| out.clone()).unwrap_or_default();
    let text = String::from_utf8_lossy(&bytes).into_owned();
    for line in text.lines() {
        check_line_with(line, &repeated);
    }
    oracles::no_secret(&[CREDENTIAL], &text);
    Ok(())
}

/// The ids of requests drawn so far: new ones count up, and an old one comes
/// back now and then.
#[derive(Default)]
struct Ids {
    next: i64,
    used: Vec<Value>,
}

impl Ids {
    fn draw(&mut self, u: &mut Unstructured<'_>) -> arbitrary::Result<Value> {
        let id = if !self.used.is_empty() && u.ratio(1, 12)? {
            let at = u.int_in_range(0..=self.used.len() - 1)?;
            self.used.get(at).cloned().unwrap_or(Value::Null)
        } else {
            self.next += 1;
            if u.ratio(1, 6)? {
                json!(format!("id-{}", self.next))
            } else {
                json!(self.next + 100)
            }
        };
        self.used.push(id.clone());
        Ok(id)
    }
}

/// One message of a session: a request (a response is waited for), a
/// notification, or text that is neither.
fn message(u: &mut Unstructured<'_>, ids: &mut Ids) -> arbitrary::Result<String> {
    let params = |u: &mut Unstructured<'_>, params: Value| -> arbitrary::Result<Value> {
        // One in sixteen has params of a shape no method takes.
        Ok(if u.ratio(1, 16)? {
            (*u.choose(&[Value::Null, json!([]), json!(7), json!("text")])?).clone()
        } else {
            params
        })
    };
    let mut request =
        |u: &mut Unstructured<'_>, method: &str, body: Value| -> arbitrary::Result<String> {
            let id = ids.draw(u)?;
            let body = params(u, body)?;
            Ok(json!({"jsonrpc": "2.0", "id": id, "method": method, "params": body}).to_string())
        };
    Ok(match u.int_in_range(0..=13)? {
        0 => request(u, "tools/list", json!({}))?,
        1 => request(u, "resources/list", json!({}))?,
        2 => request(u, "resources/templates/list", json!({}))?,
        3 => {
            let target = uri(u)?;
            request(u, "resources/read", json!({"uri": target}))?
        }
        4..=6 => {
            let name = string(u)?;
            let args = arguments(u, 0)?;
            request(u, "tools/call", json!({"name": name, "arguments": args}))?
        }
        7 => request(u, "ping", json!({}))?,
        8 => request(u, "prompts/list", json!({}))?,
        9 => {
            let method = string(u)?;
            request(u, &method, json!({}))?
        }
        10 => {
            // A cancel for a request that was, or was not, made.
            let target = if u.arbitrary()? { json!(ids.next + 100) } else { json!(u.int_in_range(0..=9)?) };
            json!({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": target}}).to_string()
        }
        11 => json!({"jsonrpc": "2.0", "method": (*u.choose(&["notifications/initialized", "notifications/roots/list_changed", "notifications/unknown"])?)}).to_string(),
        12 => {
            let level = *u.choose(&["debug", "info", "nope"])?;
            request(u, "logging/setLevel", json!({"level": level}))?
        }
        _ => {
            let len = u.int_in_range(0..=48)?;
            let bytes = u.bytes(len)?;
            String::from_utf8_lossy(bytes).replace('\n', " ")
        }
    })
}

/// Whether `line` is one the server answers by its id: a JSON object with a
/// non-null `id` that is not a response of the client's (no `method` and a
/// `result` or an `error`). With a string `method` any such id counts, as the
/// request it is; a line that is not a request (a `method` that is not a string,
/// or none) is answered by its id too, when the id can be read (an invalid
/// request is answered `-32600` with it, #2880). The id, as the JSON it is
/// written in.
fn request_id(line: &[u8]) -> Option<Value> {
    let message: Value = serde_json::from_slice(line).ok()?;
    let object = message.as_object()?;
    let id = object.get("id")?;
    if id.is_null() {
        return None;
    }
    let method = object.get("method");
    if method.is_none() && (object.contains_key("result") || object.contains_key("error")) {
        return None;
    }
    (method.is_some_and(Value::is_string) || readable_id(id)).then(|| id.clone())
}

/// The ids that more than one request of `data` (lines, as the server reads them) carries.
///
/// MCP forbids reusing a request id within a session, and a client that sends the same
/// one while the first is unanswered leaves the server's transport (`rmcp`) with one
/// entry for two requests: it ends the live one with the answer of the other, and the
/// handler that was ended answers "Request cancelled" under that id (#3012). What the
/// server writes for such an id says nothing about the server.
fn repeated_ids(data: &[u8]) -> Vec<Value> {
    let mut seen: Vec<Value> = Vec::new();
    let mut repeated: Vec<Value> = Vec::new();
    for id in data.split(|byte| *byte == b'\n').filter_map(request_id) {
        if seen.contains(&id) {
            if !repeated.contains(&id) {
                repeated.push(id);
            }
        } else {
            seen.push(id);
        }
    }
    repeated
}

/// One line the server wrote: one JSON-RPC 2.0 message of a shape the
/// protocol has, and not the internal error.
fn check_line(line: &str) {
    check_line_with(line, &[]);
}

/// [`check_line`] for a stream in which the ids `ambiguous` were used by more than one
/// request ([`repeated_ids`]): an error under one of them may be an internal one.
fn check_line_with(line: &str, ambiguous: &[Value]) {
    let parsed: Result<Value, _> = serde_json::from_str(line);
    let Ok(Value::Object(message)) = parsed else {
        panic!("not a JSON object on the server's stream: {line:?}");
    };
    assert_eq!(message.get("jsonrpc"), Some(&json!("2.0")), "{line}");
    let has = |key: &str| message.contains_key(key);
    assert!(
        has("method") || has("result") || has("error"),
        "not a request, a notification or a response: {line}"
    );
    if let Some(error) = message.get("error")
        && !message.get("id").is_some_and(|id| ambiguous.contains(id))
    {
        assert_ne!(error["code"], -32603, "an internal error: {line}");
    }
    // A response names the request it answers (JSON-RPC 2.0 section 5), with an
    // `id` member in every case. With no request to name (an unreadable message)
    // the id is null, and the answer is an error: -32600 or -32700. A `result`,
    // or any other error, with no request to name is an answer to something
    // that asked for none.
    if has("result") || has("error") {
        assert!(has("id"), "a response with no `id` member: {line}");
        if message["id"].is_null() {
            let code = message["error"]["code"].as_i64();
            assert!(
                matches!(code, Some(-32600 | -32700)),
                "a response with no request to name that is not an unreadable-message error: {line}"
            );
        }
    }
}

/// What the server has written, shared with the task that reads it.
#[derive(Default)]
struct Written {
    lines: Mutex<Vec<String>>,
    wake: Notify,
}

impl Written {
    /// How many responses are an error `-32600` that names no request: what
    /// the transport answers a line that is JSON but not a request.
    fn headless(&self) -> usize {
        let lines = self.lines.lock().map(|l| l.clone()).unwrap_or_default();
        lines
            .iter()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .filter(|m| {
                m.get("id").is_none_or(Value::is_null)
                    && m.get("method").is_none()
                    && m["error"]["code"] == -32600
            })
            .count()
    }

    /// How many responses (no `method`) carry `id`.
    fn responses_to(&self, id: &Value) -> usize {
        let lines = self.lines.lock().map(|l| l.clone()).unwrap_or_default();
        lines
            .iter()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .filter(|message| message.get("method").is_none() && message.get("id") == Some(id))
            .count()
    }
}

/// Waits until the server has written `expected` responses with `id` (false), or,
/// when `forgivable`, an error `-32600` that names no request after the `base` before
/// the request was written (true). A request whose id can be read is answered by
/// that id, a valid one or not: an error that names nothing is not an answer to it,
/// and one that arrives late for an earlier line is waited through. Only a
/// request whose id cannot be read is `forgivable`.
async fn wait_for(
    written: &Written,
    id: &Value,
    expected: usize,
    base: usize,
    forgivable: bool,
) -> bool {
    let mut base = base;
    loop {
        let woken = written.wake.notified();
        tokio::pin!(woken);
        woken.as_mut().enable();
        if written.responses_to(id) >= expected {
            return false;
        }
        let unnamed = written.headless();
        if unnamed > base {
            if forgivable {
                return true;
            }
            base = unnamed;
        }
        woken.await;
    }
}

/// Whether `line` is a notification as the protocol defines one: a JSON-RPC 2.0
/// object with a string `method`, no `id` and `params` that are absent, null or an
/// object. The server answers it with nothing, so it is no line a response that
/// names no request could answer.
fn notification(line: &[u8]) -> bool {
    let Ok(Value::Object(message)) = serde_json::from_slice::<Value>(line) else {
        return false;
    };
    message.get("jsonrpc") == Some(&json!("2.0"))
        && message.get("method").is_some_and(Value::is_string)
        && !message.contains_key("id")
        && message
            .get("params")
            .is_none_or(|params| params.is_null() || params.is_object())
}

/// Whether `id` is one the server can echo: a string or an integer. A request
/// that carries one is answered with it, whatever else is wrong with the line
/// (an invalid request is answered `-32600` with that id, #2880); an id of any
/// other kind (a fraction, an object, a boolean) cannot be read, and the
/// answer to that line names nothing (`id: null`).
fn readable_id(id: &Value) -> bool {
    id.is_string() || id.is_i64() || id.is_u64()
}

/// Runs a session: `initialize` with `version`, `initialized`, then each of
/// `lines`, taking turns, then closes the input; checks what was written.
fn session(version: &str, lines: &[Vec<u8>]) -> usize {
    let Some((_scratch, server)) = corpus_server(CREDENTIAL) else {
        return 0;
    };
    let initialize = json!({
        "jsonrpc": "2.0",
        "id": 0,
        "method": "initialize",
        "params": {
            "protocolVersion": version,
            "capabilities": {},
            "clientInfo": {"name": "fuzz", "version": "0"},
        },
    })
    .to_string();
    let written = Arc::new(Written::default());
    let reader_side = Arc::clone(&written);
    let turns = Arc::clone(&written);
    let lines = lines.to_vec();
    // Lines of the input that are no request: each may be answered by one error
    // that names nothing.
    // Only an unreadable line may be answered with a response that names no request:
    // not a request, and not a notification as the protocol defines one.
    let others = unreadable_lines(&lines);
    let outcome = opentide_connectors::runtime::block_on(async move {
        let written = turns;
        let (mut client_write, server_read) = tokio::io::duplex(1 << 16);
        let (server_write, client_read) = tokio::io::duplex(1 << 16);
        let serving = tokio::spawn(server.run(server_read, server_write));
        let collecting = tokio::spawn(async move {
            let mut reader = BufReader::new(client_read).lines();
            while let Ok(Some(line)) = reader.next_line().await {
                if let Ok(mut all) = reader_side.lines.lock() {
                    all.push(line);
                }
                reader_side.wake.notify_waiters();
            }
        });
        let mut sent: HashMap<String, usize> = HashMap::new();
        let mut hung = None;
        let mut sent_lines: Vec<String> = Vec::new();
        let mut forgiven: HashMap<String, usize> = HashMap::new();
        let mut all: Vec<Vec<u8>> = vec![initialize.into_bytes()];
        all.push(br#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#.to_vec());
        all.extend(lines);
        for line in all {
            // Counted before the line is written: the server may answer at once.
            let base = written.headless();
            sent_lines.push(String::from_utf8_lossy(&line).into_owned());
            let mut framed = line.clone();
            framed.push(b'\n');
            if client_write.write_all(&framed).await.is_err() {
                break;
            }
            let Some(id) = request_id(&line) else {
                continue;
            };
            let expected = {
                let count = sent.entry(id.to_string()).or_default();
                *count += 1;
                // A request whose answer came with no id (a tolerated fault)
                // is not one a later request with the same id waits behind.
                count.saturating_sub(forgiven.get(&id.to_string()).copied().unwrap_or(0))
            };
            // Wait for the response: woken by each line the server writes. The
            // server may answer with the known response that has no id (#2880)
            // instead of one that carries the request's id: then the client
            // stops waiting for the id's answer, and says so (`forgiven`).
            match tokio::time::timeout(
                HANG,
                wait_for(&written, &id, expected, base, !readable_id(&id)),
            )
            .await
            {
                Err(_) => {
                    hung = Some(String::from_utf8_lossy(&line).into_owned());
                    break;
                }
                Ok(true) => {
                    *forgiven.entry(id.to_string()).or_default() += 1;
                }
                Ok(false) => {}
            }
        }
        let _closed = client_write.shutdown().await;
        drop(client_write);
        let stopped = tokio::time::timeout(HANG, serving).await;
        let _collected = tokio::time::timeout(HANG, collecting).await;
        (hung, stopped.is_ok(), sent, forgiven, sent_lines)
    });
    let Ok((hung, ended, sent, forgiven, sent_lines)) = outcome else {
        panic!("the runtime refused the session");
    };
    let lines = written.lines.lock().map(|l| l.clone()).unwrap_or_default();
    for line in &lines {
        check_line(line);
    }
    if let Some(request) = hung {
        panic!(
            "no response to {request}: the client sent {sent_lines:#?} and the server wrote {lines:#?}"
        );
    }
    assert!(ended, "the server did not stop at the end of input");
    exactly_once(&sent, &lines, others, &forgiven);
    oracles::no_secret(&[CREDENTIAL], &lines.join("\n"));
    lines.len()
}

/// How many of `lines` are no request and no notification: the lines that
/// may each be answered by one error that names no request.
fn unreadable_lines(lines: &[Vec<u8>]) -> usize {
    lines
        .iter()
        .filter(|l| request_id(l).is_none() && !notification(l))
        .count()
}

/// What the server wrote answers what was sent, and nothing else: each id got
/// at most as many responses as requests carried it, and all of them but the
/// `forgiven` ones (requests whose answer was the known response with no id,
/// #2880); and a response that names no request (null or no id) is one error
/// answering a line that is no request, or a forgiven request, and no more.
/// So an answer to a notification is a fault, and a dropped answer is not
/// hidden by an unrelated line.
fn exactly_once(
    sent: &HashMap<String, usize>,
    lines: &[String],
    others: usize,
    forgiven: &HashMap<String, usize>,
) {
    let mut seen: HashMap<String, usize> = HashMap::new();
    let mut unnamed = 0;
    for line in lines {
        let Ok(Value::Object(message)) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        if message.contains_key("method") {
            continue;
        }
        match message.get("id").filter(|id| !id.is_null()) {
            Some(id) => *seen.entry(id.to_string()).or_default() += 1,
            None => unnamed += 1,
        }
    }
    for (id, count) in &seen {
        let asked = sent.get(id).copied().unwrap_or(0);
        assert!(
            *count <= asked,
            "id {id} was answered {count} times, asked {asked}: {lines:#?}"
        );
    }
    for (id, asked) in sent {
        let owed = asked.saturating_sub(forgiven.get(id).copied().unwrap_or(0));
        assert!(
            seen.get(id).copied().unwrap_or(0) >= owed,
            "id {id} was not answered: {lines:#?}"
        );
    }
    let allowed = others + forgiven.values().sum::<usize>();
    assert!(
        unnamed <= allowed,
        "{unnamed} responses name no request, at most {allowed} lines could have had one: {lines:#?}"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(messages: &[Value]) -> Vec<Vec<u8>> {
        messages
            .iter()
            .map(|m| m.to_string().into_bytes())
            .collect()
    }

    #[test]
    fn a_plain_session_is_answered_once_per_request() {
        session(
            "2025-06-18",
            &lines(&[
                json!({"jsonrpc":"2.0","id":1,"method":"tools/list","params":{}}),
                json!({"jsonrpc":"2.0","id":2,"method":"resources/list","params":{}}),
                json!({"jsonrpc":"2.0","id":3,"method":"ping"}),
                json!({"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":1}}),
            ]),
        );
    }

    #[test]
    fn a_line_that_is_not_json_or_a_batch_gets_no_wait() {
        assert!(request_id(b"not json").is_none());
        assert!(request_id(b"[{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}]").is_none());
        assert!(request_id(br#"{"jsonrpc":"2.0","id":null,"method":"ping"}"#).is_none());
        assert!(request_id(br#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#).is_none());
        assert_eq!(
            request_id(br#"{"jsonrpc":"2.0","id":"a","method":"ping"}"#),
            Some(json!("a"))
        );
    }

    fn one(id: i64) -> String {
        json!({"jsonrpc":"2.0","id":id,"result":{}}).to_string()
    }

    fn asked(ids: &[(&str, usize)]) -> HashMap<String, usize> {
        ids.iter().map(|(id, n)| ((*id).to_owned(), *n)).collect()
    }

    /// What the transport answers a line that is JSON but not a request, once
    /// the frames' writer has given it its `id`.
    const HEADLESS: &str =
        r#"{"jsonrpc":"2.0","id":null,"error":{"code":-32600,"message":"Invalid request"}}"#;

    #[test]
    fn the_checks_see_a_lost_a_doubled_and_an_unknown_answer() {
        let sent = asked(&[("0", 1), ("1", 1)]);
        let none = HashMap::new();
        // Fine: initialize (id 0) and the request (id 1), one answer each.
        exactly_once(&sent, &[one(0), one(1)], 0, &none);
        for bad in [
            vec![one(0)],
            vec![one(0), one(1), one(1)],
            vec![one(0), one(1), one(7)],
        ] {
            let sent = sent.clone();
            let none = none.clone();
            let outcome = std::panic::catch_unwind(move || exactly_once(&sent, &bad, 0, &none));
            assert!(outcome.is_err());
        }
    }

    /// A response that names no request is an error answering a line that is
    /// no request (or a request the known fault answered), and the count holds:
    /// a reply to a notification, and a headless line next to a dropped answer,
    /// both fail.
    #[test]
    fn a_reply_to_a_notification_and_a_masked_drop_are_seen() {
        let sent = asked(&[("0", 1), ("1", 1)]);
        let none = HashMap::new();
        let null_error = |code: i64| {
            json!({"jsonrpc":"2.0","id":null,"error":{"code":code,"message":"x"}}).to_string()
        };
        // One unreadable line, one error that names nothing: fine.
        exactly_once(&sent, &[one(0), one(1), null_error(-32700)], 1, &none);
        exactly_once(&sent, &[one(0), one(1), HEADLESS.to_owned()], 1, &none);
        // No unreadable line: the same error answers a notification.
        for extra in [null_error(-32700), HEADLESS.to_owned()] {
            let (sent, none) = (sent.clone(), none.clone());
            let lines = vec![one(0), one(1), extra];
            let outcome = std::panic::catch_unwind(move || exactly_once(&sent, &lines, 0, &none));
            assert!(outcome.is_err(), "an answer to a notification passed");
        }
        // A dropped answer is not hidden by a headless line that nothing explains.
        let (sent2, none2) = (sent.clone(), none.clone());
        let lines = vec![one(0), HEADLESS.to_owned()];
        let outcome = std::panic::catch_unwind(move || exactly_once(&sent2, &lines, 0, &none2));
        assert!(outcome.is_err(), "a dropped answer was hidden");
        // It is, when the client saw that request answered that way.
        let forgiven = asked(&[("1", 1)]);
        exactly_once(&sent, &[one(0), HEADLESS.to_owned()], 0, &forgiven);
    }

    /// #3012: the input sends three requests with the id 3 without waiting, and `rmcp`
    /// answers one of them "Request cancelled" under that id. The id is ambiguous; an
    /// internal error under an id one request carries is still a fault.
    #[test]
    fn an_internal_error_under_a_repeated_id_is_not_a_fault_of_the_server() {
        let data = br#"{"jsonrpc":"2.0","id":0,"method":"initialize"}
{"jsonrpc":"2.0","id":3,"method":"rst"}
not json
{"jsonrpc":"2.0","id":3,"method":"resources/read","params":{}}
{"jsonrpc":"2.0","id":4,"method":"ping"}
{"jsonrpc":"2.0","method":"notifications/initialized"}
{"jsonrpc":"2.0","id":3,"result":{}}
{"jsonrpc":"2.0","id":3,"method":"ad"}
"#;
        assert_eq!(repeated_ids(data), [json!(3)]);
        let cancelled = |id: u32| {
            format!(
                r#"{{"jsonrpc":"2.0","id":{id},"error":{{"code":-32603,"message":"Request cancelled"}}}}"#
            )
        };
        check_line_with(&cancelled(3), &repeated_ids(data));
        for line in [cancelled(3), cancelled(4)] {
            let outcome = std::panic::catch_unwind(|| check_line_with(&line, &[]));
            assert!(outcome.is_err(), "{line} passed");
        }
        let outcome =
            std::panic::catch_unwind(|| check_line_with(&cancelled(4), &repeated_ids(data)));
        assert!(
            outcome.is_err(),
            "an id one request carries is not ambiguous"
        );
    }

    /// A response has an `id` member, and one that names no request is an error
    /// that answers an unreadable line (`-32600`, `-32700`).
    #[test]
    fn a_response_needs_an_id_member_and_a_nameless_one_is_an_unreadable_error() {
        check_line(HEADLESS);
        check_line(r#"{"jsonrpc":"2.0","id":null,"error":{"code":-32700,"message":"x"}}"#);
        check_line(r#"{"jsonrpc":"2.0","id":1,"result":{}}"#);
        for bad in [
            // No `id` member at all (what the transport wrote, #2880).
            r#"{"jsonrpc":"2.0","error":{"code":-32600,"message":"Invalid request"}}"#,
            r#"{"jsonrpc":"2.0","id":null,"result":{}}"#,
            r#"{"jsonrpc":"2.0","result":{}}"#,
            r#"{"jsonrpc":"2.0","error":{"code":-32601,"message":"x"}}"#,
            r#"{"jsonrpc":"2.0","id":null,"error":{"code":-32601,"message":"x"}}"#,
            r#"{"jsonrpc":"2.0","id":null,"error":{"message":"x"}}"#,
            r#"{"jsonrpc":"2.0","id":1,"error":{"code":-32603,"message":"x"}}"#,
            "plain text",
        ] {
            let outcome = std::panic::catch_unwind(|| check_line(bad));
            assert!(outcome.is_err(), "{bad} passed");
        }
        // What the client counts for its wait: an error -32600 that names nothing.
        let written = Written::default();
        if let Ok(mut lines) = written.lines.lock() {
            lines.push(HEADLESS.to_owned());
            lines.push(r#"{"jsonrpc":"2.0","error":{"code":-32600,"message":"x"}}"#.to_owned());
            lines.push(r#"{"jsonrpc":"2.0","result":{}}"#.to_owned());
            lines.push(
                r#"{"jsonrpc":"2.0","id":null,"error":{"code":-32700,"message":"x"}}"#.to_owned(),
            );
            lines.push(
                r#"{"jsonrpc":"2.0","id":4,"error":{"code":-32600,"message":"x"}}"#.to_owned(),
            );
        }
        assert_eq!(written.headless(), 2);
    }

    /// A request whose id is a string or an integer is answered with it; an id
    /// of another kind cannot be echoed.
    #[test]
    fn only_a_string_or_an_integer_id_is_one_the_server_echoes() {
        for good in [json!(1), json!("a"), json!(0), json!(-4), json!(u64::MAX)] {
            assert!(readable_id(&good), "{good}");
        }
        for bad in [json!(1.5), json!({}), json!([1]), json!(true), json!(null)] {
            assert!(!readable_id(&bad), "{bad}");
        }
    }

    /// A notification as the protocol defines one is told from a line the server
    /// may refuse.
    #[test]
    fn a_notification_is_told_from_an_unreadable_line() {
        for good in [
            br#"{"jsonrpc":"2.0","method":"notifications/cancelled"}"#.as_slice(),
            br#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":1}}"#,
            br#"{"jsonrpc":"2.0","method":"notifications/x","params":null}"#,
        ] {
            assert!(notification(good), "{}", String::from_utf8_lossy(good));
        }
        for bad in [
            br#"{"jsonrpc":"2.0","method":"notifications/x","params":5}"#.as_slice(),
            br#"{"jsonrpc":"1.0","method":"notifications/x"}"#,
            br#"{"method":"notifications/x"}"#,
            br#"{"jsonrpc":"2.0","method":7}"#,
            br#"{"jsonrpc":"2.0","id":1,"method":"ping"}"#,
            br#"{"jsonrpc":"2.0","id":null,"method":"ping"}"#,
            b"not json",
            b"[]",
        ] {
            assert!(!notification(bad), "{}", String::from_utf8_lossy(bad));
        }
    }

    /// The allowance is the unreadable lines alone: an error with a null id that
    /// answers a drawn `notifications/cancelled` is a fault (#2893).
    #[test]
    fn an_error_answering_a_valid_notification_fails() {
        let sent = asked(&[("0", 1)]);
        let none = HashMap::new();
        let input: Vec<Vec<u8>> = vec![
            br#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":9}}"#
                .to_vec(),
            br#"{"jsonrpc":"2.0","method":"notifications/cancelled"}"#.to_vec(),
        ];
        let others = input
            .iter()
            .filter(|l| request_id(l).is_none() && !notification(l))
            .count();
        assert_eq!(others, 0);
        let null_error = json!({"jsonrpc":"2.0","id":null,"error":{"code":-32600,"message":"x"}});
        let lines = vec![one(0), null_error.to_string()];
        let outcome = std::panic::catch_unwind(move || exactly_once(&sent, &lines, others, &none));
        assert!(outcome.is_err(), "a reply to a notification passed");
        // The same line is allowed for a line that is not a notification.
        let sent = asked(&[("0", 1)]);
        let unreadable = br#"{"jsonrpc":"2.0","method":"notifications/x","params":5}"#;
        assert!(request_id(unreadable).is_none() && !notification(unreadable));
        exactly_once(&sent, &[one(0), null_error.to_string()], 1, &HashMap::new());
    }

    /// A line the server answers by its id is a request for the client's count,
    /// whatever else is wrong with it; a response of the client's, and a line
    /// whose id cannot be read and that is no request, are not (#2963).
    #[test]
    fn a_line_with_a_readable_id_is_one_the_server_answers_by_it() {
        for answered in [
            br#"{"jsonrpc":"2.0","id":5,"method":7}"#.as_slice(),
            br#"{"jsonrpc":"2.0","id":5}"#,
            br#"{"jsonrpc":"2.0","id":"a","method":null}"#,
            br#"{"jsonrpc":"2.0","id":5,"method":"ping","params":5}"#,
            br#"{"jsonrpc":"2.0","id":1.5,"method":"ping"}"#,
        ] {
            assert!(
                request_id(answered).is_some(),
                "{}",
                String::from_utf8_lossy(answered)
            );
        }
        for not in [
            br#"{"jsonrpc":"2.0","id":5,"result":{}}"#.as_slice(),
            br#"{"jsonrpc":"2.0","id":5,"error":{"code":1,"message":"m"}}"#,
            br#"{"jsonrpc":"2.0","id":null,"method":"ping"}"#,
            br#"{"jsonrpc":"2.0","method":"ping"}"#,
            // No method and an id that cannot be read: answered with null.
            br#"{"jsonrpc":"2.0","id":1.5}"#,
            br#"{"jsonrpc":"2.0","id":{}}"#,
            b"not json",
        ] {
            assert!(
                request_id(not).is_none(),
                "{}",
                String::from_utf8_lossy(not)
            );
        }
    }

    /// The two lines a review found the target fail on: a request with a `method`
    /// that is not a string, and one with no `method`, are answered with their id.
    #[test]
    fn a_non_string_method_and_a_missing_one_are_answered_by_their_id() {
        for line in [
            br#"{"jsonrpc":"2.0","id":5,"method":7}"#.as_slice(),
            br#"{"jsonrpc":"2.0","id":5}"#,
        ] {
            session("2025-06-18", &[line.to_vec()]);
        }
    }

    /// Bytes a seed draws from.
    fn bytes_of(seed: u32) -> Vec<u8> {
        let mut state = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..400)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state.to_le_bytes()[1]
            })
            .collect()
    }

    #[test]
    fn every_kind_of_message_is_drawn() {
        let mut methods = std::collections::BTreeSet::new();
        let mut text = 0;
        for seed in 0..600 {
            let bytes = bytes_of(seed);
            let mut u = Unstructured::new(&bytes);
            let mut ids = Ids::default();
            let Ok(line) = message(&mut u, &mut ids) else {
                continue;
            };
            assert!(!line.contains('\n'), "{line:?}");
            match serde_json::from_str::<Value>(&line) {
                Ok(message) => {
                    if let Some(method) = message["method"].as_str() {
                        methods.insert(method.to_owned());
                    }
                }
                Err(_) => text += 1,
            }
        }
        for method in [
            "tools/list",
            "resources/list",
            "resources/templates/list",
            "resources/read",
            "tools/call",
            "ping",
            "prompts/list",
            "logging/setLevel",
            "notifications/cancelled",
            "notifications/initialized",
        ] {
            assert!(
                methods.contains(method),
                "{method} never drawn: {methods:?}"
            );
        }
        assert!(text > 0, "no line of plain text was drawn");
        // A request with a method of its own: one that is no method of the
        // protocol (arm 9 of the draw).
        assert!(
            methods.iter().any(|m| !m.starts_with("notifications/")
                && ![
                    "tools/list",
                    "resources/list",
                    "resources/templates/list",
                    "resources/read",
                    "tools/call",
                    "ping",
                    "prompts/list",
                    "logging/setLevel",
                ]
                .contains(&m.as_str())),
            "no request with a method of its own: {methods:?}"
        );
    }

    #[test]
    fn a_request_has_a_fresh_id_or_one_that_was_used() {
        let mut ids = Ids::default();
        let bytes = bytes_of(7);
        let mut u = Unstructured::new(&bytes);
        let mut drawn = Vec::new();
        for _ in 0..40 {
            let Ok(id) = ids.draw(&mut u) else { break };
            drawn.push(id);
        }
        assert!(drawn.len() >= 20);
        assert_eq!(ids.used, drawn);
        let fresh: std::collections::BTreeSet<String> =
            drawn.iter().map(ToString::to_string).collect();
        assert!(
            fresh.len() < drawn.len(),
            "an old id never came back: {drawn:?}"
        );
        assert!(ids.next >= 1);
        // An id that comes back is one that was drawn: never an id past the
        // end of the list, which would be none (`null`).
        for seed in 0..60 {
            let mut ids = Ids::default();
            let bytes = bytes_of(seed);
            let mut u = Unstructured::new(&bytes);
            for _ in 0..60 {
                let Ok(id) = ids.draw(&mut u) else { break };
                assert!(id.is_string() || id.is_i64(), "{id:?}");
            }
        }
    }

    #[test]
    fn a_script_is_nul_separated_bodies_of_one_line_each() {
        assert_eq!(script_lines(b""), [Vec::<u8>::new()]);
        assert_eq!(
            script_lines(b"a\nb\0c\0\0d"),
            [&b"a b"[..], b"c", b"", b"d"]
        );
        let many = vec![b'x'; 40]
            .into_iter()
            .flat_map(|b| [b, 0])
            .collect::<Vec<u8>>();
        assert_eq!(script_lines(&many).len(), MAX_MESSAGES);
        assert_eq!(script_lines(b"\r\t\n")[0], b"\r\t ");
    }

    #[test]
    fn the_protocol_target_reads_a_script_to_the_end_and_a_draw_only_as_far_as_it_needs() {
        // Odd: the rest of the input is the script.
        let mut bytes = vec![1_u8, 0];
        bytes.extend_from_slice(br#"{"jsonrpc":"2.0","id":1,"method":"ping"}"#);
        let mut u = Unstructured::new(&bytes);
        assert!(protocol(&mut u).is_ok());
        assert_eq!(u.len(), 0, "a script was not read to the end");
        // Even: the messages are drawn, and the tail of the input stays.
        let mut bytes = vec![0_u8];
        bytes.extend_from_slice(&bytes_of(5));
        let mut u = Unstructured::new(&bytes);
        assert!(protocol(&mut u).is_ok());
        assert!(!u.is_empty(), "drawn messages took the whole input");
        assert!(u.len() < bytes.len() - 1, "nothing was drawn");
    }

    #[test]
    fn the_framing_target_takes_the_whole_input_as_the_clients_stream() {
        let mut u = Unstructured::new(b"{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"ping\"}\n");
        assert!(framing(&mut u).is_ok());
        assert_eq!(u.len(), 0);
    }

    fn written_of(lines: &[&str]) -> Written {
        let written = Written::default();
        if let Ok(mut held) = written.lines.lock() {
            held.extend(lines.iter().map(|l| (*l).to_owned()));
        }
        written
    }

    #[test]
    fn an_error_that_names_no_request_is_headless_and_nothing_else_is() {
        let written = written_of(&[
            HEADLESS,
            r#"{"jsonrpc":"2.0","error":{"code":-32600,"message":"x"}}"#,
            r#"{"jsonrpc":"2.0","id":1,"error":{"code":-32600,"message":"x"}}"#,
            r#"{"jsonrpc":"2.0","id":null,"error":{"code":-32700,"message":"x"}}"#,
            r#"{"jsonrpc":"2.0","id":null,"method":"x","error":{"code":-32600}}"#,
            r#"{"jsonrpc":"2.0","id":null,"result":{}}"#,
            "not json",
        ]);
        assert_eq!(written.headless(), 2);
        assert_eq!(written_of(&[]).headless(), 0);
    }

    #[test]
    fn a_wait_ends_on_the_responses_it_expects_or_on_an_error_it_may_forgive() {
        let run = |lines: &[&str], id: Value, expected, base, forgivable| {
            let written = std::sync::Arc::new(written_of(lines));
            opentide_connectors::runtime::block_on(async move {
                tokio::time::timeout(
                    std::time::Duration::from_millis(300),
                    wait_for(&written, &id, expected, base, forgivable),
                )
                .await
            })
            .ok()
            .and_then(Result::ok)
        };
        let answer = r#"{"jsonrpc":"2.0","id":1,"result":{}}"#;
        // The answers are there: no forgiveness used.
        assert_eq!(run(&[answer], json!(1), 1, 0, false), Some(false));
        assert_eq!(run(&[answer], json!(1), 1, 0, true), Some(false));
        // An error naming nothing, after the base, is forgiven when it may be.
        assert_eq!(run(&[HEADLESS], json!(1), 1, 0, true), Some(true));
        // Not past the base: it is no news, and the wait goes on (and times out).
        assert_eq!(run(&[HEADLESS], json!(1), 1, 1, true), None);
        // When it may not be forgiven the wait goes on too.
        assert_eq!(run(&[HEADLESS], json!(1), 1, 0, false), None);
        // Two answers are waited for when two are expected.
        assert_eq!(run(&[answer], json!(1), 2, 0, false), None);
        assert_eq!(run(&[answer, answer], json!(1), 2, 0, false), Some(false));
        // Another id's answer is none of ours.
        assert_eq!(run(&[answer], json!(2), 1, 0, false), None);
    }

    #[test]
    fn a_line_that_is_no_request_and_no_notification_is_unreadable() {
        let all: Vec<Vec<u8>> = vec![
            br#"{"jsonrpc":"2.0","id":1,"method":"ping"}"#.to_vec(),
            br#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#.to_vec(),
            b"not json".to_vec(),
            br#"{"jsonrpc":"2.0","id":null}"#.to_vec(),
            br#"[1]"#.to_vec(),
        ];
        assert_eq!(unreadable_lines(&all), 3);
        assert_eq!(unreadable_lines(&all[..2]), 0);
        assert_eq!(unreadable_lines(&[]), 0);
    }

    #[test]
    fn a_session_returns_the_lines_the_server_wrote() {
        let written = session(
            "2025-06-18",
            &lines(&[json!({"jsonrpc":"2.0","id":1,"method":"ping"})]),
        );
        // The answer to `initialize` and the answer to the ping.
        assert_eq!(written, 2);
        assert_eq!(session("2025-06-18", &[]), 1);
    }

    #[test]
    fn a_request_whose_id_cannot_be_read_is_answered_by_an_error_that_names_nothing() {
        // An object is no id the server echoes: it answers `-32600` with a
        // null id, which the client takes as the answer and goes on.
        let written = session(
            "2025-06-18",
            &lines(&[
                json!({"jsonrpc":"2.0","id":{"a":1},"method":"ping"}),
                json!({"jsonrpc":"2.0","id":[1],"method":"ping"}),
                json!({"jsonrpc":"2.0","id":2,"method":"ping"}),
            ]),
        );
        // `initialize`, two nameless errors and the ping's answer.
        assert_eq!(written, 4);
    }
}
