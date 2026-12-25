//! `serve` with a client that answers `opentide/fetch`: a runner that really
//! makes tenant requests, so the server asks the client for them, and a client
//! that answers each as it draws.
//!
//! [`FetchRuns`] is a [`Runner`] whose `fetch` run sends `GET`s to a tenant
//! through `opentide_connectors::http::HttpClient`: the factory
//! `initialize`'s `capabilities.fetch` installs makes each of them an
//! `opentide/fetch` to the client. The client is a thread that reads what the
//! server writes and, for each request, does what the input drew
//! ([`Action`]): a good answer, an error of each kind, a malformed answer
//! and then the good one, the same answer twice, an answer to a request not
//! made yet, a second answer to one already answered, a cancel of the run (or
//! of another), or leaving (the input closes: every request waiting fails).
//!
//! Nothing here waits for a time to pass. Every action either answers the
//! request, withdraws the run, or leaves, so the session ends by what the
//! server writes: the client closes the input once every run has answered
//! and reads until the session has ended, which the thread that serves says
//! with an end marker. The server's own limit for a reply that never comes
//! (5 s of grace over its 2x120 s defaults) is a timeout this target does not
//! replay. What is checked at the end: each `run` got exactly one response with
//! its id, `initialize` got one, none was answered twice, and no run's result
//! holds a credential of its URL.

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

use crate::oracles;

/// The longest the client waits for the server to write while a run is
/// unanswered: a bound that says the session hung, never a model of anything.
const HANG: Duration = Duration::from_secs(60);

/// What the thread that serves sends the client when `serve` has returned.
const END: &str = "\0end of session";

/// The id of `initialize`; the runs follow at +1, +2... (far from the ids a
/// client's own lines draw).
const FIRST_ID: i64 = 1_000_001;

/// The credentials the URLs of [`URLS`] hold: no run's result may.
const URL_SECRETS: &[&str] = &["hunter2hunter2", "s3cr3tpassw0rd"];

/// What the client does to the request with one id.
#[derive(Clone, Debug)]
pub enum Action {
    /// A result with a status, headers and a body.
    Good(String),
    /// An error object of a kind.
    Error(String),
    /// A reply that is not a reply (both members, neither, wrong types), and
    /// then the good answer.
    MalformedThenGood(String, String),
    /// The reply, sent twice.
    Duplicate(String),
    /// A reply to the id of the request after this one, which is not made
    /// yet, and then the reply.
    Early(String),
    /// The reply, and then a second answer to an earlier request.
    Stale(String),
    /// `$/cancelRequest` for the run the request belongs to.
    CancelRun,
    /// `$/cancelRequest` for another run (by index), and then the reply.
    CancelOther(usize, String),
    /// The client leaves: input closes, requests waiting fail.
    Leave,
}

/// The runner: what each `fetch` run asks the client for.
#[derive(Debug)]
pub struct FetchRuns {
    /// The tenant label (platform, tenant).
    pub label: (String, String),
    /// The URLs a run sends `GET` to.
    pub urls: Vec<String>,
    /// The token of the run in progress, for `interrupt`.
    token: Mutex<Option<CancellationToken>>,
}

impl FetchRuns {
    /// A runner of `label` that sends to `urls`.
    pub fn new(label: (String, String), urls: Vec<String>) -> Self {
        Self {
            label,
            urls,
            token: Mutex::new(None),
        }
    }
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
        // The token is stored before the job is looked at: a cancel that came
        // first is seen here, one that comes later reaches `interrupt`.
        let cancel = CancellationToken::new();
        if let Ok(mut slot) = self.token.lock() {
            *slot = Some(cancel.clone());
        }
        if job.cancelled() {
            cancel.cancel();
        }
        let sending = cancel.clone();
        let work = async move {
            let mut results = Vec::new();
            let settings = HttpSettings::default();
            match HttpClient::new(&label, &settings, &Environment::default(), None) {
                Err(error) => results.push(json!({"setup": error.to_string()})),
                Ok(client) => {
                    // A result names a request by its place, never by its URL: the
                    // credentials of the URL are what the product must keep out
                    // of what it writes, and the runner is not the product.
                    for (index, url) in urls.iter().enumerate() {
                        let sent = match client.request(Method::GET, url).build() {
                            Ok(request) => client.send(request, &sending).await,
                            Err(error) => {
                                results.push(json!({"request": index, "build": error.to_string()}));
                                continue;
                            }
                        };
                        results.push(match sent {
                            Ok(response) => {
                                json!({"request": index, "status": response.status().as_u16()})
                            }
                            Err(ConnectorError::Cancelled) => {
                                json!({"request": index, "cancelled": true})
                            }
                            Err(error) => json!({"request": index, "error": error.to_string()}),
                        });
                    }
                }
            }
            results
        };
        let results = opentide_connectors::runtime::block_on(work)
            .unwrap_or_else(|error| vec![json!({"runtime": error.to_string()})]);
        if let Ok(mut slot) = self.token.lock() {
            *slot = None;
        }
        job.finish();
        let text = json!({"ok": true, "results": results}).to_string();
        opentide_cli::serve::runner::document(&plan.words, &text, 0)
    }

    fn interrupt(&self) {
        if let Ok(slot) = self.token.lock()
            && let Some(token) = slot.as_ref()
        {
            token.cancel();
        }
    }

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
    "https://user:s3cr3tpassw0rd@lab.invalid/",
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
        5 => Action::MalformedThenGood(
            match u.int_in_range(0..=3)? {
                0 => "\"result\":null,\"error\":null".to_owned(),
                1 => format!("{},\"error\":{{}}", good(u)?),
                2 => "\"result\":7".to_owned(),
                _ => "\"error\":\"text\"".to_owned(),
            },
            good(u)?,
        ),
        6 => Action::Duplicate(good(u)?),
        7 => {
            if u.arbitrary::<bool>()? {
                Action::Early(good(u)?)
            } else {
                Action::Stale(good(u)?)
            }
        }
        8 => {
            if u.arbitrary::<bool>()? {
                Action::CancelRun
            } else {
                Action::CancelOther(u.int_in_range(0..=2)?, good(u)?)
            }
        }
        _ => Action::Leave,
    })
}

/// A session of runs of the fetching runner, and the client's actions for the
/// requests, in the order the server makes them (a request past the actions
/// gets a good answer); `tail` is more lines the client sends first, as the
/// bytes of the input.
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

/// Serves the session and returns every line the server wrote.
pub fn drive(
    runs: i64,
    platform: &str,
    tenant: &str,
    urls: Vec<String>,
    actions: Vec<Action>,
    tail: &[u8],
) -> Vec<String> {
    let (sender, receiver) = channel::<String>();
    let wake = sender.clone();
    let write: Writer = Box::new(move |line: &str| {
        let _gone = sender.send(line.to_owned());
        Ok(())
    });
    // `initialize` installs the client's transport for the whole process.
    crate::global::assert_alone();
    let runner = FetchRuns::new((platform.to_owned(), tenant.to_owned()), urls);
    let server = Server::new(write, Arc::new(runner), "0.0.0");
    server.receive(
        format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{FIRST_ID},\"method\":\"initialize\",\"params\":{{\"capabilities\":{{\"fetch\":true}}}}}}"
        )
        .as_bytes(),
    );
    for index in 1..=runs {
        let line = format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":\"run\",\"params\":{{\"argv\":[\"fetch\"]}}}}",
            FIRST_ID + index
        );
        server.receive(line.as_bytes());
    }
    for line in tail.split(|b| *b == b'\n') {
        server.receive(line);
    }
    let written = std::thread::scope(|scope| {
        let server = &server;
        let client = scope.spawn(move || client(server, &receiver, &actions, runs));
        let finished = server.serve(&|| false);
        // The session is over: wake the client, which has read everything
        // the server wrote.
        let _gone = wake.send(END.to_owned());
        let written = client.join();
        assert!(finished, "the session did not end");
        written.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    });
    for line in &written {
        crate::targets::cli::check_line(line);
    }
    exactly_once(runs, &written, tail.is_empty());
    written
}

/// What the server wrote, as messages.
fn messages(written: &[String]) -> Vec<Value> {
    written
        .iter()
        .filter_map(|line| serde_json::from_str(line).ok())
        .collect()
}

/// Each of the client's requests got exactly one response with its id (a run
/// that was cancelled, interrupted or refused still answers), nothing was
/// answered twice, and no run's result holds a credential of its URL. With
/// no lines of the input's own, nothing else answers with a null id.
fn exactly_once(runs: i64, written: &[String], plain: bool) {
    let responses: Vec<Value> = messages(written)
        .into_iter()
        .filter(|message| message.get("method").is_none())
        .collect();
    for id in FIRST_ID..=FIRST_ID + runs {
        let count = responses.iter().filter(|r| r["id"] == id).count();
        assert_eq!(
            count,
            1,
            "request {id} got {count} responses, not one: {}",
            written.join("\n")
        );
    }
    if plain {
        let strays = responses.iter().filter(|r| r["id"].is_null()).count();
        assert_eq!(strays, 0, "an answer with no id: {}", written.join("\n"));
    }
    for response in responses
        .iter()
        .filter(|r| r["id"].as_i64() > Some(FIRST_ID))
    {
        oracles::no_secret(URL_SECRETS, &response.to_string());
    }
}

/// The client's side: answers each `opentide/fetch` as `actions` say, closes
/// the input once every run has answered (or at once on [`Action::Leave`]),
/// and reads until the end marker. Returns every line the server wrote.
fn client(server: &Server, lines: &Receiver<String>, actions: &[Action], runs: i64) -> Vec<String> {
    let mut written = Vec::new();
    let mut seen = 0_usize;
    let mut answered = 0;
    let mut closed = false;
    let reply = |id: &str, member: &str| {
        server.receive(format!("{{\"jsonrpc\":\"2.0\",\"id\":\"{id}\",{member}}}").as_bytes());
    };
    let cancel = |run: i64| {
        server.receive(
            format!(
                "{{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{{\"id\":{run}}}}}"
            )
            .as_bytes(),
        );
    };
    loop {
        let line = match lines.recv_timeout(HANG) {
            Ok(line) if line == END => break,
            Ok(line) => line,
            Err(RecvTimeoutError::Timeout) => {
                // Close the input first: the server would wait on for ever.
                server.close_input();
                panic!("the session hung: nothing written for {HANG:?}");
            }
            Err(RecvTimeoutError::Disconnected) => break,
        };
        written.push(line.clone());
        let Ok(message) = serde_json::from_str::<Value>(&line) else {
            continue;
        };
        if message["method"] == "opentide/fetch" {
            let id = message["id"].as_str().unwrap_or_default().to_owned();
            check_request(&message);
            let number = id.trim_start_matches('h').parse::<u64>().unwrap_or(1);
            let run = run_of(&message);
            let action = actions.get(seen).cloned();
            seen += 1;
            let ok = "\"result\":{\"status\":200,\"headers\":[],\"body\":\"e30=\"}";
            match action.unwrap_or_else(|| Action::Good(ok.to_owned())) {
                Action::Good(member) | Action::Error(member) => reply(&id, &member),
                Action::MalformedThenGood(bad, member) => {
                    reply(&id, &bad);
                    reply(&id, &member);
                }
                Action::Duplicate(member) => {
                    reply(&id, &member);
                    reply(&id, &member);
                }
                Action::Early(member) => {
                    reply(&format!("h{}", number + 1), &member);
                    reply(&id, &member);
                }
                Action::Stale(member) => {
                    reply(&id, &member);
                    reply(&format!("h{}", number.saturating_sub(1).max(1)), &member);
                }
                Action::CancelRun => cancel(run),
                Action::CancelOther(index, member) => {
                    cancel(FIRST_ID + 1 + i64::try_from(index).unwrap_or(0) % runs);
                    reply(&id, &member);
                }
                Action::Leave => {
                    closed = true;
                    server.close_input();
                }
            }
        } else if message["id"].as_i64().is_some_and(|id| id > FIRST_ID) {
            answered += 1;
            if answered >= runs && !closed {
                closed = true;
                server.close_input();
            }
        }
    }
    written
}

/// The run a fetch request belongs to: its `params.run`, or the first run when it names none.
fn run_of(message: &Value) -> i64 {
    message["params"]["run"]
        .as_str()
        .and_then(|run| run.parse::<i64>().ok())
        .unwrap_or(FIRST_ID + 1)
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

    fn run(actions: Vec<Action>, urls: usize, runs: i64) -> Vec<Value> {
        let _held = crate::global::hold("serve");
        let urls = vec!["https://lab.invalid/_query".to_owned(); urls];
        messages(&drive(runs, "elastic", "lab", urls, actions, b""))
    }

    /// The document of the run with `id` (the first run is `FIRST_ID + 1`).
    fn results(messages: &[Value], run: i64) -> Vec<Value> {
        let response = messages
            .iter()
            .find(|m| m["id"] == FIRST_ID + run && m.get("method").is_none())
            .cloned()
            .unwrap_or(Value::Null);
        response["result"]["document"]["results"]
            .as_array()
            .cloned()
            .unwrap_or_default()
    }

    #[test]
    fn a_good_reply_is_the_answer_the_run_reads() {
        let out = run(vec![Action::Good(GOOD.to_owned())], 1, 1);
        assert!(out.iter().any(|m| m["method"] == "opentide/fetch"));
        assert_eq!(results(&out, 1)[0]["status"], 200, "{out:?}");
    }

    #[test]
    fn an_error_reply_is_the_failure_the_run_reads() {
        let error =
            "\"error\":{\"code\":-32000,\"message\":\"nope\",\"data\":{\"kind\":\"timeout\"}}";
        let out = run(vec![Action::Error(error.to_owned())], 1, 1);
        let results = results(&out, 1);
        assert!(results[0]["error"].is_string(), "{out:?}");
        assert!(results[0].get("status").is_none(), "{out:?}");
    }

    #[test]
    fn a_client_that_leaves_fails_the_waiting_request() {
        let out = run(vec![Action::Leave], 1, 1);
        // Closing the input cancels the run and fails the waiting request:
        // the run reads it as cancelled or as the client having gone.
        let results = results(&out, 1);
        assert!(results[0].get("status").is_none(), "{out:?}");
        assert!(
            results[0]["cancelled"] == true
                || results[0]["error"]
                    .as_str()
                    .is_some_and(|e| e.contains("has gone")),
            "{out:?}"
        );
    }

    #[test]
    fn a_malformed_then_a_good_reply_is_the_good_one() {
        let bad = "\"result\":null,\"error\":null".to_owned();
        let out = run(vec![Action::MalformedThenGood(bad, GOOD.to_owned())], 1, 1);
        assert_eq!(results(&out, 1)[0]["status"], 200, "{out:?}");
    }

    #[test]
    fn a_doubled_an_early_and_a_stale_reply_change_nothing() {
        for actions in [
            vec![
                Action::Duplicate(GOOD.to_owned()),
                Action::Good(GOOD.to_owned()),
            ],
            vec![
                Action::Early(GOOD.to_owned()),
                Action::Good(GOOD.to_owned()),
            ],
            vec![
                Action::Good(GOOD.to_owned()),
                Action::Stale(GOOD.to_owned()),
            ],
        ] {
            let out = run(actions, 2, 1);
            let results = results(&out, 1);
            assert_eq!(results.len(), 2, "{out:?}");
            assert!(results.iter().all(|r| r["status"] == 200), "{out:?}");
        }
    }

    #[test]
    fn a_cancel_ends_the_run_it_names_and_each_run_answers_once() {
        let out = run(vec![Action::CancelRun], 2, 2);
        assert_eq!(results(&out, 1)[0]["cancelled"], true, "{out:?}");
        // The second run is not cancelled: it gets the default good answers.
        assert_eq!(results(&out, 2)[0]["status"], 200, "{out:?}");
        // Another run cancelled before it starts answers 130 and never runs.
        let out = run(vec![Action::CancelOther(1, GOOD.to_owned())], 1, 2);
        assert!(
            out.iter()
                .any(|m| m["id"] == FIRST_ID + 2 && m["result"]["exit_code"] == 130),
            "{out:?}"
        );
    }

    #[test]
    fn the_end_of_session_check_sees_a_lost_and_a_doubled_response() {
        let lost: Vec<String> = vec![format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{FIRST_ID},\"result\":{{}}}}"
        )];
        assert!(std::panic::catch_unwind(|| exactly_once(1, &lost, true)).is_err());
        let one = |id: i64| format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":{{}}}}");
        let doubled = vec![one(FIRST_ID), one(FIRST_ID + 1), one(FIRST_ID + 1)];
        assert!(std::panic::catch_unwind(|| exactly_once(1, &doubled, true)).is_err());
        let fine = vec![one(FIRST_ID), one(FIRST_ID + 1)];
        exactly_once(1, &fine, true);
    }

    #[test]
    fn a_credential_of_a_url_in_a_result_is_seen() {
        let line = format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{{\"e\":\"https://x/?token=hunter2hunter2\"}}}}",
            FIRST_ID + 1
        );
        let written = vec![
            format!("{{\"jsonrpc\":\"2.0\",\"id\":{FIRST_ID},\"result\":{{}}}}"),
            line,
        ];
        assert!(std::panic::catch_unwind(|| exactly_once(1, &written, true)).is_err());
    }

    #[test]
    fn a_request_belongs_to_the_run_it_names_or_else_the_first() {
        let named = json!({"params": {"run": "1000003"}});
        assert_eq!(run_of(&named), 1_000_003);
        assert_eq!(run_of(&json!({"params": {}})), FIRST_ID + 1);
        assert_eq!(run_of(&json!({"params": {"run": "x"}})), FIRST_ID + 1);
        assert_eq!(run_of(&json!({"params": {"run": 4}})), FIRST_ID + 1);
    }

    /// The client's draw: the first byte picks the action, the rest its parts.
    #[test]
    fn the_first_byte_picks_the_action() {
        let drawn = |bytes: &[u8]| action(&mut Unstructured::new(bytes)).expect("an action");
        for byte in [0u8, 1, 2] {
            assert!(matches!(drawn(&[byte]), Action::Good(_)), "{byte}");
        }
        for byte in [3u8, 4] {
            let Action::Error(member) = drawn(&[byte]) else {
                panic!("{byte} is not an error");
            };
            assert!(member.contains("\"error\""), "{member}");
        }
        assert!(matches!(drawn(&[5]), Action::MalformedThenGood(..)));
        assert!(matches!(drawn(&[6]), Action::Duplicate(_)));
        assert!(matches!(drawn(&[7, 1]), Action::Early(_)));
        assert!(matches!(drawn(&[7, 0]), Action::Stale(_)));
        assert!(matches!(drawn(&[8, 1]), Action::CancelRun));
        assert!(matches!(drawn(&[8, 0]), Action::CancelOther(..)));
        assert!(matches!(drawn(&[9]), Action::Leave));
    }

    /// Only a run's result is searched for the URL's credentials, not `initialize`'s.
    #[test]
    fn the_answer_to_initialize_is_not_searched_for_a_credential() {
        let one = |id: i64, body: &str| {
            format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":{{\"e\":\"{body}\"}}}}")
        };
        let written = vec![
            one(FIRST_ID, "token=hunter2hunter2"),
            one(FIRST_ID + 1, "fine"),
        ];
        exactly_once(1, &written, true);
    }
}
