//! `serve` with a client that answers `opentide/fetch`: a runner that really
//! makes tenant requests, so the server asks the client for them, and a client
//! that answers each as it draws.
//!
//! [`FetchRuns`] is a [`Runner`] whose run sends `GET`s to a tenant through
//! `opentide_connectors::http::HttpClient`: the factory `initialize`'s
//! `capabilities.fetch` installs makes each of them an `opentide/fetch` to the
//! client. The client is a thread that reads what the server writes and, for
//! each request, does what the input drew: a good answer, an error of each kind,
//! a malformed answer, the same answer twice, an answer to a request not
//! made yet, an answer held back until the next request has been answered
//! (out of order), a cancel of the run, or none (it leaves: the input
//! closes, and every request waiting fails). The server's own grace for a
//! reply that never comes is five seconds, so a reply that is missing is the
//! client leaving or cancelling, never a wait.

use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use arbitrary::Unstructured;
use opentide_cli::serve::{EventSink, Job, Plan, RunOutcome, RunRequest, Runner, Server, Writer};
use opentide_connectors::ConnectorError;
use opentide_connectors::env::Environment;
use opentide_connectors::http::{HttpClient, HttpSettings};
use opentide_connectors::tenant::TenantLabel;
use opentide_connectors::transport::Method;
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

/// The most a client waits for the server to write: past it the session hung.
const HANG: Duration = Duration::from_secs(30);

/// What the client does to the request with one id.
#[derive(Clone, Debug)]
pub enum Action {
    /// A result with a status, headers and a body.
    Good(String),
    /// An error object of a kind.
    Error(String),
    /// A reply that is not a reply (both members, neither, wrong types).
    Malformed(String),
    /// The reply, sent twice.
    Duplicate(String),
    /// A reply to the id of the request after this one, before it is made,
    /// and then the good answer.
    Early,
    /// Held until the next request has been answered (out of order).
    Hold(String),
    /// `$/cancelRequest` for the run.
    Cancel,
    /// The client leaves: input closes, requests waiting fail.
    Leave,
}

/// The runner: what each run asks the client for.
#[derive(Debug)]
pub struct FetchRuns {
    /// The tenant label (platform, tenant) and the URLs it sends `GET` to.
    pub label: (String, String),
    /// The URLs.
    pub urls: Vec<String>,
}

impl Runner for FetchRuns {
    fn plan(&self, request: &RunRequest) -> Plan {
        Plan {
            words: request.argv.iter().take(1).cloned().collect(),
            refused: None,
            keep: false,
            rust: None,
        }
    }

    fn run(&self, request: &RunRequest, plan: &Plan, job: &Arc<Job>, _: EventSink) -> RunOutcome {
        // `initialize` runs `commands` for its digest: that one fetches nothing.
        if request.argv.first().map(String::as_str) != Some("fetch") {
            job.finish();
            return opentide_cli::serve::runner::document(&plan.words, "{\"ok\": true}", 0);
        }
        let label = TenantLabel::new(self.label.0.clone(), self.label.1.clone());
        let urls = self.urls.clone();
        let watched = Arc::clone(job);
        let work = async move {
            let cancel = CancellationToken::new();
            let stop = cancel.clone();
            let job_watch = tokio::spawn(async move {
                while !watched.cancelled() {
                    tokio::time::sleep(Duration::from_millis(5)).await;
                }
                stop.cancel();
            });
            let mut results = Vec::new();
            let settings = HttpSettings::default();
            match HttpClient::new(&label, &settings, &Environment::default(), None) {
                Err(error) => results.push(json!({"setup": error.to_string()})),
                Ok(client) => {
                    for url in &urls {
                        let sent = match client.request(Method::GET, url).build() {
                            Ok(request) => client.send(request, &cancel).await,
                            Err(error) => {
                                results.push(json!({"url": url, "build": error.to_string()}));
                                continue;
                            }
                        };
                        results.push(match sent {
                            Ok(response) => {
                                json!({"url": url, "status": response.status().as_u16()})
                            }
                            Err(ConnectorError::Cancelled) => {
                                json!({"url": url, "cancelled": true})
                            }
                            Err(error) => json!({"url": url, "error": error.to_string()}),
                        });
                    }
                }
            }
            job_watch.abort();
            results
        };
        let results = opentide_connectors::runtime::block_on(work)
            .unwrap_or_else(|error| vec![json!({"runtime": error.to_string()})]);
        job.finish();
        let text = json!({"ok": true, "results": results}).to_string();
        opentide_cli::serve::runner::document(&plan.words, &text, 0)
    }

    fn interrupt(&self) {}

    fn invalidate(&self, _: &[String]) {}
}

const LABELS: &[(&str, &str)] = &[
    ("elastic", "lab"),
    ("sentinel", "prod"),
    ("splunk", ""),
    ("", ""),
    ("no such platform", "tenant with spaces"),
];

const URLS: &[&str] = &[
    "https://lab.invalid/_query",
    "https://lab.invalid/a?b=c&token=hunter2hunter2",
    "http://127.0.0.1:1/",
    "https://lab.invalid:8443/x/y/z",
    "not a url",
    "",
    "https://user:pw@lab.invalid/",
];

const STATUSES: &[&str] = &[
    "200",
    "204",
    "301",
    "401",
    "404",
    "429",
    "500",
    "0",
    "-1",
    "99999999999",
    "\"200\"",
    "null",
];
const HEADERS: &[&str] = &[
    "[]",
    "[[\"content-type\",\"application/json\"]]",
    "[[\"set-cookie\",\"a=b\"],[\"set-cookie\",\"c=d\"]]",
    "[[\"bad name\",\"v\"]]",
    "[[\"x\"]]",
    "{}",
    "null",
];
const BODIES: &[&str] = &[
    "\"\"",
    "\"e30=\"",
    "\"eyJ2YWx1ZSI6W119\"",
    "\"not base64!\"",
    "\"/////w==\"",
    "null",
    "7",
];
const KINDS: &[&str] = &[
    "timeout",
    "connect",
    "tls",
    "cancelled",
    "dns",
    "proxy",
    "other",
    "",
];

fn good(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    let status = *u.choose(STATUSES)?;
    let headers = *u.choose(HEADERS)?;
    let body = *u.choose(BODIES)?;
    Ok(format!(
        "\"result\":{{\"status\":{status},\"headers\":{headers},\"body\":{body}}}"
    ))
}

fn action(u: &mut Unstructured<'_>) -> arbitrary::Result<Action> {
    Ok(match u.int_in_range(0..=9)? {
        0..=2 => Action::Good(good(u)?),
        3 | 4 => {
            let kind = *u.choose(KINDS)?;
            Action::Error(format!(
                "\"error\":{{\"code\":-32000,\"message\":\"the client failed\",\"data\":{{\"kind\":\"{kind}\"}}}}"
            ))
        }
        5 => Action::Malformed(match u.int_in_range(0..=3)? {
            0 => "\"result\":null,\"error\":null".to_owned(),
            1 => format!("{},\"error\":{{}}", good(u)?),
            2 => "\"result\":7".to_owned(),
            _ => "\"error\":\"text\"".to_owned(),
        }),
        6 => Action::Duplicate(good(u)?),
        7 => {
            if u.arbitrary::<bool>()? {
                Action::Early
            } else {
                Action::Hold(good(u)?)
            }
        }
        8 => Action::Cancel,
        _ => Action::Leave,
    })
}

/// A session of `runs` runs of the fetching runner, and the client's
/// actions for the requests, in the order the server makes them; `tail` is
/// more lines the client sends first, as the bytes of the input.
pub fn session(u: &mut Unstructured<'_>, tail: &[u8]) -> arbitrary::Result<()> {
    let runs = u.int_in_range(1..=3)?;
    let (platform, tenant) = *u.choose(LABELS)?;
    let mut urls = Vec::new();
    for _ in 0..u.int_in_range(1..=3)? {
        urls.push((*u.choose(URLS)?).to_owned());
    }
    let mut actions = Vec::new();
    for _ in 0..u.int_in_range(0..=8)? {
        actions.push(action(u)?);
    }
    drive(runs, platform, tenant, urls, actions, tail);
    Ok(())
}

fn drive(
    runs: i64,
    platform: &str,
    tenant: &str,
    urls: Vec<String>,
    actions: Vec<Action>,
    tail: &[u8],
) -> Vec<String> {
    let (sender, receiver) = channel::<String>();
    let write: Writer = Box::new(move |line: &str| {
        let _gone = sender.send(line.to_owned());
        Ok(())
    });
    let runner = FetchRuns {
        label: (platform.to_owned(), tenant.to_owned()),
        urls,
    };
    let server = Server::new(write, Arc::new(runner), "0.0.0");
    server.receive(
        b"{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{\"fetch\":true}}}",
    );
    for index in 0..runs {
        let line = format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":\"run\",\"params\":{{\"argv\":[\"fetch\"]}}}}",
            index + 2
        );
        server.receive(line.as_bytes());
    }
    for line in tail.split(|b| *b == b'\n') {
        server.receive(line);
    }
    let written = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        let server = &server;
        let written = &written;
        scope.spawn(move || client(server, &receiver, &actions, runs, written));
        assert!(server.serve(&|| false), "the session did not end");
    });
    let written = written
        .lock()
        .map(|lines| lines.clone())
        .unwrap_or_default();
    for line in &written {
        crate::targets::cli::check_line(line);
    }
    written
}

/// The client's side: answers each `opentide/fetch` as `actions` say, until
/// every run has answered or it leaves; then closes the input.
fn client(
    server: &Server,
    lines: &Receiver<String>,
    actions: &[Action],
    runs: i64,
    written: &Mutex<Vec<String>>,
) {
    let mut seen = 0_usize;
    let mut answered = 0;
    let mut held: Vec<String> = Vec::new();
    let reply = |id: &str, member: &str| {
        server.receive(format!("{{\"jsonrpc\":\"2.0\",\"id\":\"{id}\",{member}}}").as_bytes());
    };
    let mut idle = Duration::ZERO;
    let mut outstanding = false;
    loop {
        // A held reply is sent once the server has written nothing for a
        // moment: the run waits for it, so nothing else comes.
        let wait = if held.is_empty() && !outstanding {
            HANG
        } else {
            Duration::from_millis(300)
        };
        let line = match lines.recv_timeout(wait) {
            Ok(line) => {
                idle = Duration::ZERO;
                line
            }
            Err(RecvTimeoutError::Timeout) if !held.is_empty() => {
                while let Some(held_reply) = held.pop() {
                    if let Some((held_id, member)) = held_reply.split_once('\0') {
                        reply(held_id, member);
                    }
                }
                continue;
            }
            // A request nothing answers (a reply the server could not read
            // as one): the client gives up, as a client that has waited does.
            Err(RecvTimeoutError::Timeout) if outstanding => {
                server.close_input();
                break;
            }
            Err(RecvTimeoutError::Timeout) => {
                idle += wait;
                // Close the input first: the server would wait on for ever.
                server.close_input();
                panic!("the session hung: nothing written for {idle:?}");
            }
            Err(RecvTimeoutError::Disconnected) => break,
        };
        if let Ok(mut all) = written.lock() {
            all.push(line.clone());
        }
        let Ok(message) = serde_json::from_str::<Value>(&line) else {
            continue;
        };
        if message["method"] == "opentide/fetch" {
            let id = message["id"].as_str().unwrap_or_default().to_owned();
            check_request(&message);
            outstanding = true;
            let action = actions.get(seen).cloned().unwrap_or(Action::Leave);
            seen += 1;
            match action {
                Action::Good(member) | Action::Error(member) | Action::Malformed(member) => {
                    reply(&id, &member);
                }
                Action::Duplicate(member) => {
                    reply(&id, &member);
                    reply(&id, &member);
                }
                Action::Early => {
                    // The id of the next request, before it exists.
                    let next = id.trim_start_matches('h').parse::<u64>().unwrap_or(0) + 1;
                    reply(&format!("h{next}"), "\"result\":{\"status\":200}");
                    reply(&id, "\"result\":{\"status\":200}");
                }
                Action::Hold(member) => held.push(format!("{id}\0{member}")),
                Action::Cancel => {
                    server.receive(
                        b"{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{\"id\":2}}",
                    );
                }
                Action::Leave => {
                    server.close_input();
                    break;
                }
            }
            // A held reply goes after the answer to a later request.
            if !matches!(actions.get(seen - 1), Some(Action::Hold(_)))
                && let Some(held_reply) = held.pop()
                && let Some((held_id, member)) = held_reply.split_once('\0')
            {
                reply(held_id, member);
            }
        } else if message["id"].as_i64().is_some_and(|id| id >= 2)
            && message.get("method").is_none()
        {
            answered += 1;
            outstanding = false;
            if answered >= runs {
                server.close_input();
                break;
            }
        }
    }
    // Whatever else the server writes while it ends is read too.
    while let Ok(line) = lines.recv_timeout(Duration::from_millis(200)) {
        if let Ok(mut all) = written.lock() {
            all.push(line);
        }
    }
}

/// What the server asks of a client: a request with a string id and the
/// params the protocol names.
fn check_request(message: &Value) {
    let params = &message["params"];
    assert!(message["id"].is_string(), "{message}");
    assert!(params["url"].is_string(), "{message}");
    assert!(params["method"].is_string(), "{message}");
    assert!(params["headers"].is_array(), "{message}");
    assert!(params["tls"]["verify"].is_boolean(), "{message}");
    assert!(
        params["body"].is_null() || params["body"].is_string(),
        "{message}"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOOD: &str = "\"result\":{\"status\":200,\"headers\":[],\"body\":\"e30=\"}";

    fn run(actions: Vec<Action>, urls: usize) -> String {
        let urls = vec!["https://lab.invalid/_query".to_owned(); urls];
        drive(1, "elastic", "lab", urls, actions, b"").join("\n")
    }

    #[test]
    fn a_good_reply_is_the_answer_the_run_reads() {
        let out = run(vec![Action::Good(GOOD.to_owned())], 1);
        assert!(out.contains("opentide/fetch"), "{out}");
        assert!(
            out.contains("\\\"status\\\":200") || out.contains("\"status\":200"),
            "{out}"
        );
    }

    #[test]
    fn a_client_that_leaves_fails_the_waiting_request() {
        let out = run(vec![Action::Leave], 1);
        assert!(out.contains("opentide/fetch"), "{out}");
        assert!(!out.contains("\"status\":200"), "{out}");
    }

    #[test]
    fn a_doubled_a_held_and_an_early_reply_end_the_session() {
        for actions in [
            vec![
                Action::Duplicate(GOOD.to_owned()),
                Action::Good(GOOD.to_owned()),
            ],
            vec![Action::Hold(GOOD.to_owned()), Action::Good(GOOD.to_owned())],
            vec![Action::Early, Action::Cancel],
            vec![Action::Malformed(
                "\"result\":null,\"error\":null".to_owned(),
            )],
            vec![Action::Cancel],
        ] {
            let out = run(actions, 2);
            assert!(out.contains("opentide/fetch"), "{out}");
        }
    }
}
