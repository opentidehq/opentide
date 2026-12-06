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
use serde_json::{Map, Value, json};
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use tokio::sync::Notify;

use super::mcp::{arguments, corpus_server, string, uri};
use crate::input::rest;
use crate::{known, oracles};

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
        for body in rest(u).split(|b| *b == 0).take(MAX_MESSAGES) {
            lines.push(
                body.iter()
                    .map(|b| if *b == b'\n' { b' ' } else { *b })
                    .collect(),
            );
        }
    } else {
        let mut ids = Ids::default();
        for _ in 0..u.int_in_range(1..=MAX_MESSAGES)? {
            lines.push(message(u, &mut ids)?.into_bytes());
        }
    }
    session(&version, &lines);
    Ok(())
}

/// The bytes as the client's raw stream, to the end of input.
pub fn framing(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let data = rest(u).to_vec();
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
        check_line(line);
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

/// Whether `line` is a request that asks for a response: a JSON object with a
/// `method` and an `id` that is not null. The id, as the JSON it is written in.
fn request_id(line: &[u8]) -> Option<Value> {
    let message: Value = serde_json::from_slice(line).ok()?;
    let object = message.as_object()?;
    object.get("method")?.as_str()?;
    let id = object.get("id")?;
    (!id.is_null()).then(|| id.clone())
}

/// One line the server wrote: one JSON-RPC 2.0 message of a shape the
/// protocol has, and not the internal error.
fn check_line(line: &str) {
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
    if let Some(error) = message.get("error") {
        assert_ne!(error["code"], -32603, "an internal error: {line}");
    }
    // A response names the request it answers: its id, or null when there is
    // none to name (JSON-RPC 2.0 section 5).
    if (has("result") || has("error")) && !has("id") {
        known::fail(
            "mcp_response_without_id",
            &format!("mcp_response_without_id: a response with no `id` member: {line}"),
        );
    }
}

/// What the server has written, shared with the task that reads it.
#[derive(Default)]
struct Written {
    lines: Mutex<Vec<String>>,
    wake: Notify,
}

impl Written {
    /// How many responses (a `result` or an `error`) have no `id` member.
    fn headless(&self) -> usize {
        let lines = self.lines.lock().map(|l| l.clone()).unwrap_or_default();
        lines
            .iter()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .filter(|m| {
                (m.get("result").is_some() || m.get("error").is_some()) && m.get("id").is_none()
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

/// Waits until the server has written `expected` responses with `id` (false), or a
/// response with no id after the `base` before the request was written (true).
async fn wait_for(written: &Written, id: &Value, expected: usize, base: usize) -> bool {
    loop {
        let woken = written.wake.notified();
        tokio::pin!(woken);
        woken.as_mut().enable();
        if written.responses_to(id) >= expected {
            return false;
        }
        if written.headless() > base {
            return true;
        }
        woken.await;
    }
}

/// Runs a session: `initialize` with `version`, `initialized`, then each of
/// `lines`, taking turns, then closes the input; checks what was written.
fn session(version: &str, lines: &[Vec<u8>]) {
    let Some((_scratch, server)) = corpus_server(CREDENTIAL) else {
        return;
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
        let mut unnamed = false;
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
            // Wait for the response: woken by each line the server writes. A
            // response with no id is the server's answer to a request it could
            // not name (a fault the oracle reports): the client does not wait
            // on for one that carries the id.
            match tokio::time::timeout(HANG, wait_for(&written, &id, expected, base)).await {
                Err(_) => {
                    hung = Some(String::from_utf8_lossy(&line).into_owned());
                    break;
                }
                Ok(true) => {
                    unnamed = true;
                    *forgiven.entry(id.to_string()).or_default() += 1;
                }
                Ok(false) => {}
            }
        }
        let _closed = client_write.shutdown().await;
        drop(client_write);
        let stopped = tokio::time::timeout(HANG, serving).await;
        let _collected = tokio::time::timeout(HANG, collecting).await;
        (hung, stopped.is_ok(), sent, unnamed, sent_lines)
    });
    let Ok((hung, ended, sent, unnamed, sent_lines)) = outcome else {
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
    exactly_once(&sent, &lines, unnamed);
    oracles::no_secret(&[CREDENTIAL], &lines.join("\n"));
}

/// Each request that was sent got as many responses as it was sent times, and
/// nothing answered an id no request had.
fn exactly_once(sent: &HashMap<String, usize>, lines: &[String], unnamed: bool) {
    let mut seen: HashMap<String, usize> = HashMap::new();
    for line in lines {
        let Ok(Value::Object(message)) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        if message.contains_key("method") {
            continue;
        }
        let Some(id) = message.get("id").filter(|id| !id.is_null()) else {
            continue;
        };
        *seen.entry(id.to_string()).or_default() += 1;
    }
    for (id, count) in &seen {
        let asked = sent.get(id).copied().unwrap_or(0);
        // After a tolerated response with no id, a request may have had that one
        // for its answer: no id is answered more often than it was asked.
        let ok = if unnamed {
            *count <= asked
        } else {
            *count == asked
        };
        assert!(
            ok,
            "id {id} was answered {count} times, asked {asked}: {lines:#?}"
        );
    }
    // A request answered by a response with no id (a tolerated fault) is
    // not answered by its own: the count of the others is all that is held.
    if unnamed {
        return;
    }
    for (id, asked) in sent {
        assert!(
            seen.get(id).copied().unwrap_or(0) >= *asked,
            "id {id} was not answered: {lines:#?}"
        );
    }
}

/// The messages of the examples a unit test reads: kept small and plain.
#[allow(dead_code, reason = "named for the unit tests below")]
type Message = Map<String, Value>;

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

    #[test]
    fn the_checks_see_a_lost_a_doubled_and_a_malformed_answer() {
        let one = |id: i64| json!({"jsonrpc":"2.0","id":id,"result":{}}).to_string();
        let sent: HashMap<String, usize> =
            HashMap::from([("0".to_owned(), 1), ("1".to_owned(), 1)]);
        // Fine: initialize (id 0) and the request (id 1), one answer each.
        exactly_once(&sent, &[one(0), one(1)], false);
        let lost = std::panic::catch_unwind(|| exactly_once(&sent, &[one(0)], false));
        assert!(lost.is_err());
        let doubled =
            std::panic::catch_unwind(|| exactly_once(&sent, &[one(0), one(1), one(1)], false));
        assert!(doubled.is_err());
        let strange =
            std::panic::catch_unwind(|| exactly_once(&sent, &[one(0), one(1), one(7)], false));
        assert!(strange.is_err());
        assert!(std::panic::catch_unwind(|| check_line("plain text")).is_err());
        assert!(
            std::panic::catch_unwind(|| check_line(
                r#"{"jsonrpc":"2.0","id":1,"error":{"code":-32603,"message":"x"}}"#
            ))
            .is_err()
        );
        assert!(std::panic::catch_unwind(|| check_line(r#"{"id":1,"result":{}}"#)).is_err());
    }
}
