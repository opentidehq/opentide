//! A fake wire for the connectors (#2779): a [`TransportFactory`] whose every
//! request is answered from a script the input drew, and the bodies it
//! answers with.
//!
//! The script is drawn whole before the connector runs, so the transport is a
//! plain function of the input: a status, headers (`Retry-After`, a content
//! type), a body (one of the platform's recorded answers from
//! `tests/cassettes/`, mutated as JSON) or a failure of the wire. When the
//! script runs out, every further request is a `404`; a request count over
//! [`BUDGET`] is a panic, since no listing is that long and a connector that
//! asks for more is not stopping.

use std::collections::VecDeque;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;

use arbitrary::Unstructured;
use opentide_connectors::transport::{
    HeaderMap, HeaderName, HeaderValue, Request, Response, StatusCode, Transport, TransportFactory,
    TransportFailure, TransportSpec,
};
use opentide_connectors::{connector::BoxFuture, transport::SetupError};
use serde_json::Value;
use tokio_util::sync::CancellationToken;

/// The access token the sign-in endpoints mint: planted, so a leak of it is
/// found like a setup credential (it carries characters a form, a URL and JSON
/// each write another way).
pub const ACCESS_TOKEN: &str = "fz-access-a+b/c=d&e\"f\\g0123456789";

/// The most requests one run may make.
pub const BUDGET: usize = 6000;

/// The recorded answers (`answers`, `platform id -> [[status, body]]`), the
/// request bodies of a deploy (`requests`) and queries (`queries`): the cassettes of
/// `tests/cassettes/<platform>/` and, for the four platforms with none
/// (Bitdefender, Datadog, Exabeam, Google SecOps), the fixtures' bodies and
/// answers written from their clients' response types.
const BODIES: &str = include_str!("bodies.json");

/// The recorded `(status, body)` answers of *platform*.
pub fn pool(platform: &str) -> Vec<(u16, String)> {
    let all: Value = serde_json::from_str(BODIES).unwrap_or_default();
    all.get("answers")
        .and_then(|answers| answers.get(platform))
        .and_then(Value::as_array)
        .map(|rows| {
            rows.iter()
                .filter_map(|row| {
                    let status = u16::try_from(row.get(0)?.as_u64()?).ok()?;
                    Some((status, row.get(1)?.as_str()?.to_owned()))
                })
                .collect()
        })
        .unwrap_or_default()
}

/// The recorded request bodies of *platform* (what a deploy sends), and the
/// queries its tests run.
pub fn texts(section: &str, platform: &str) -> Vec<String> {
    let all: Value = serde_json::from_str(BODIES).unwrap_or_default();
    all.get(section)
        .and_then(|section| section.get(platform))
        .and_then(Value::as_array)
        .map(|rows| {
            rows.iter()
                .filter_map(|row| row.as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default()
}

/// One answer of the script.
#[derive(Clone, Debug)]
pub struct Reply {
    /// What the wire does.
    pub outcome: Outcome,
    /// Echo the request's headers and body in the body (an API that says back
    /// what it was sent: the credential must not come out of an error).
    pub echo: bool,
}

/// What one request meets.
#[derive(Clone, Debug)]
pub enum Outcome {
    /// An answer.
    Answer {
        /// Its status.
        status: u16,
        /// Its headers.
        headers: Vec<(String, String)>,
        /// Its body.
        body: Vec<u8>,
        /// Its body cannot be read.
        unreadable: bool,
    },
    /// The wire fails.
    Failure(TransportFailure),
}

/// How the script answers.
#[derive(Clone, Debug)]
pub enum Mode {
    /// The script's replies in order.
    Script(VecDeque<Reply>),
    /// A listing served in honest pages (`page=k` in the query).
    Paged(Paged),
}

/// A listing of `ids` in pages of `size`, each page naming the next by the
/// URL of the request with `page=k`; the `link` says how the last-but-one
/// link is spoilt.
#[derive(Clone, Debug)]
pub struct Paged {
    /// The items' ids.
    pub ids: Vec<String>,
    /// Items per page.
    pub size: usize,
    /// How the pages are asked for and linked.
    pub style: Style,
    /// A spoilt link (the `Links` style's).
    pub link: Link,
}

/// How a client pages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Style {
    /// ARM's and Graph's: each page names the next by URL, under the key the
    /// listing's items are under (`value`) and the key of the link.
    Links(&'static str, &'static str),
    /// Datadog's Logs Search: `POST` with `page.cursor`, answered with
    /// `meta.page.after`.
    Cursor,
    /// Carbon Black Cloud's process search: a job, its progress, then
    /// `results?start=&rows=`.
    Offset,
}

/// What the link after the second page is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Link {
    /// The next page.
    Honest,
    /// The first page again.
    Back,
    /// Another host's.
    Foreign,
}

/// What a run needs of the script afterwards.
#[derive(Debug, Default)]
pub struct Seen {
    /// How many requests were made.
    pub requests: usize,
    /// The query strings of the URLs requested.
    pub queries: Vec<String>,
    /// The hosts that were sent a request.
    pub hosts: Vec<String>,
}

/// The script and what it saw, shared with the transports it made.
#[derive(Clone, Debug)]
pub struct Wire {
    state: Arc<Mutex<State>>,
}

#[derive(Debug)]
struct State {
    mode: Mode,
    seen: Seen,
    /// The sign-in endpoints answer a good token.
    sign_in: bool,
    /// ...and say back the request they were sent.
    sign_in_echo: bool,
}

impl Wire {
    /// A wire that answers by *mode*; *sign_in* answers a token request with a
    /// token.
    pub fn new(mode: Mode, sign_in: bool, sign_in_echo: bool) -> Self {
        Self {
            state: Arc::new(Mutex::new(State {
                mode,
                seen: Seen::default(),
                sign_in,
                sign_in_echo,
            })),
        }
    }

    /// What the run sent.
    pub fn seen(&self) -> Seen {
        let state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        Seen {
            requests: state.seen.requests,
            queries: state.seen.queries.clone(),
            hosts: state.seen.hosts.clone(),
        }
    }
}

impl TransportFactory for Wire {
    fn make(&self, _spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, SetupError> {
        Ok(Arc::new(self.clone()))
    }
}

impl Transport for Wire {
    fn execute<'a>(
        &'a self,
        request: Request,
        cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        Box::pin(async move {
            if cancel.is_cancelled() {
                return Err(TransportFailure::Cancelled);
            }
            self.answer(&request)
        })
    }
}

impl Wire {
    fn answer(&self, request: &Request) -> Result<Response, TransportFailure> {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        state.seen.requests += 1;
        assert!(
            state.seen.requests <= BUDGET,
            "the connector made {BUDGET} requests and is still asking: paging does not end"
        );
        let url = request.url().clone();
        if let Some(query) = url.query() {
            state.seen.queries.push(query.to_owned());
        }
        if let Some(host) = url.host_str() {
            state.seen.hosts.push(host.to_owned());
        }
        let lower = url.path().to_ascii_lowercase();
        let signing_in = lower.contains("token") || lower.contains("oauth");
        if signing_in && state.sign_in {
            let mut document = serde_json::json!({
                "access_token": ACCESS_TOKEN,
                "token_type": "Bearer",
                "expires_in": 3600,
            });
            if state.sign_in_echo {
                document["received"] = Value::String(said(request));
            }
            return Ok(response(
                200,
                &[("content-type".into(), "application/json".into())],
                document.to_string().into_bytes(),
                &url,
                false,
            ));
        }
        let sign_in = state.sign_in;
        match &mut state.mode {
            Mode::Paged(paged) if !(signing_in && sign_in) => Ok(page(paged, request)),
            Mode::Paged(_) => Ok(response(404, &[], b"{}".to_vec(), &url, false)),
            Mode::Script(replies) => {
                let reply = replies.pop_front();
                match reply {
                    None => Ok(response(404, &[], b"{}".to_vec(), &url, false)),
                    Some(Reply {
                        outcome: Outcome::Failure(failure),
                        ..
                    }) => Err(failure),
                    Some(Reply {
                        outcome:
                            Outcome::Answer {
                                status,
                                headers,
                                mut body,
                                unreadable,
                            },
                        echo,
                    }) => {
                        if echo {
                            body = said(request).into_bytes();
                        }
                        Ok(response(status, &headers, body, &url, unreadable))
                    }
                }
            }
        }
    }
}

/// What a request says: its headers and body, as an API that tells its caller
/// what it was sent would.
fn said(request: &Request) -> String {
    let mut said = String::new();
    for (name, value) in request.headers() {
        said.push_str(name.as_str());
        said.push_str(": ");
        said.push_str(&String::from_utf8_lossy(value.as_bytes()));
        said.push('\n');
    }
    said.push_str(&String::from_utf8_lossy(request.body().unwrap_or(b"")));
    said
}

fn response(
    status: u16,
    headers: &[(String, String)],
    body: Vec<u8>,
    url: &url::Url,
    unreadable: bool,
) -> Response {
    let mut map = HeaderMap::new();
    for (name, value) in headers {
        if let (Ok(name), Ok(value)) = (
            HeaderName::from_bytes(name.as_bytes()),
            HeaderValue::from_str(value),
        ) {
            map.append(name, value);
        }
    }
    let body = if unreadable {
        Err(TransportFailure::Answer {
            reason: "the answer could not be read".into(),
        })
    } else {
        Ok(body)
    };
    Response::new(
        StatusCode::from_u16(status).unwrap_or(StatusCode::INTERNAL_SERVER_ERROR),
        map,
        url.clone(),
        (Duration::from_millis(3), Duration::from_millis(2)),
        body,
    )
}

/// The page a request asks for, in the style of the client that asks.
fn page(paged: &Paged, request: &Request) -> Response {
    let url = request.url();
    let (status, body) = match paged.style {
        Style::Links(items, next) => (200, links_page(paged, url, (items, next))),
        Style::Cursor => (200, cursor_page(paged, request)),
        Style::Offset => offset_page(paged, request),
    };
    response(
        status,
        &[("content-type".into(), "application/json".into())],
        body,
        url,
        false,
    )
}

fn item(id: &str) -> Value {
    serde_json::json!({
        "id": id, "name": id, "process_guid": id,
        "properties": {"displayName": id},
        "attributes": {"timestamp": "2026-01-01T00:00:00Z", "message": id, "attributes": {"a": 1}},
    })
}

/// Datadog's page: the events after the request's cursor (`c<k>`).
fn cursor_page(paged: &Paged, request: &Request) -> Vec<u8> {
    let asked: usize = request
        .body()
        .and_then(|body| serde_json::from_slice::<Value>(body).ok())
        .and_then(|body| {
            body.pointer("/page/cursor")?
                .as_str()?
                .strip_prefix('c')?
                .parse()
                .ok()
        })
        .unwrap_or(0);
    let size = paged.size.max(1);
    let from = asked.saturating_mul(size).min(paged.ids.len());
    let to = from.saturating_add(size).min(paged.ids.len());
    let data: Vec<Value> = paged
        .ids
        .get(from..to)
        .unwrap_or_default()
        .iter()
        .map(|id| item(id))
        .collect();
    let mut document = serde_json::json!({"data": data, "meta": {"page": {}}});
    if to < paged.ids.len() {
        document["meta"]["page"]["after"] = Value::String(format!("c{}", asked + 1));
    }
    document.to_string().into_bytes()
}

/// Carbon Black Cloud's calls of a process search: the validation, the job,
/// the job's progress (`rows=0`) and the pages (`start`, at most `size` rows).
fn offset_page(paged: &Paged, request: &Request) -> (u16, Vec<u8>) {
    let url = request.url();
    let path = url.path();
    let total = paged.ids.len();
    let json = |value: Value| (200, value.to_string().into_bytes());
    if path.ends_with("search_validation") {
        return json(serde_json::json!({"valid": true, "value_search_query": true}));
    }
    if path.ends_with("search_jobs") {
        return json(serde_json::json!({"job_id": "fuzz-job"}));
    }
    let ask = |name: &str| -> usize {
        url.query_pairs()
            .find(|(key, _)| key == name)
            .and_then(|(_, value)| value.parse().ok())
            .unwrap_or(0)
    };
    let (start, rows) = (ask("start"), ask("rows"));
    let from = start.min(total);
    let to = if rows == 0 {
        from
    } else {
        from.saturating_add(rows.min(paged.size.max(1))).min(total)
    };
    let results: Vec<Value> = paged
        .ids
        .get(from..to)
        .unwrap_or_default()
        .iter()
        .map(|id| item(id))
        .collect();
    json(serde_json::json!({
        "num_found": total, "num_available": total, "contacted": 1, "completed": 1,
        "approximate_unaggregated": total, "num_aggregated": total, "results": results,
    }))
}

/// ARM's and Graph's page: the items of page `page=k`, and a link to the next.
fn links_page(paged: &Paged, url: &url::Url, keys: (&str, &str)) -> Vec<u8> {
    let asked: usize = url
        .query_pairs()
        .find(|(key, _)| key == "page")
        .and_then(|(_, value)| value.parse().ok())
        .unwrap_or(0);
    let size = paged.size.max(1);
    let from = asked.saturating_mul(size).min(paged.ids.len());
    let to = from.saturating_add(size).min(paged.ids.len());
    let items: Vec<Value> = paged
        .ids
        .get(from..to)
        .unwrap_or_default()
        .iter()
        .map(|id| item(id))
        .collect();
    let mut document = serde_json::Map::new();
    document.insert(keys.0.to_owned(), Value::Array(items));
    if to < paged.ids.len() {
        let mut next = url.clone();
        let link = match (paged.link, asked) {
            (Link::Back, 1) => {
                next.set_query(None);
                next.to_string()
            }
            (Link::Foreign, 1) => "https://elsewhere.invalid/next?page=2".to_owned(),
            _ => {
                let kept: Vec<(String, String)> = next
                    .query_pairs()
                    .filter(|(key, _)| key != "page")
                    .map(|(key, value)| (key.into_owned(), value.into_owned()))
                    .collect();
                next.set_query(None);
                {
                    let mut pairs = next.query_pairs_mut();
                    for (key, value) in &kept {
                        pairs.append_pair(key, value);
                    }
                    pairs.append_pair("page", &(asked + 1).to_string());
                }
                next.to_string()
            }
        };
        document.insert(keys.1.to_owned(), Value::String(link));
    }
    Value::Object(document).to_string().into_bytes()
}

/// The statuses a tenant answers with, the common ones first.
const STATUSES: &[u16] = &[
    200, 200, 200, 200, 201, 202, 204, 400, 401, 403, 404, 404, 409, 422, 429, 429, 500, 502, 503,
    504, 408, 301, 302, 304, 100, 599,
];

/// `Retry-After` and other headers a tenant sends.
fn headers(u: &mut Unstructured<'_>) -> arbitrary::Result<Vec<(String, String)>> {
    let mut out = Vec::new();
    match u.int_in_range(0..=6u8)? {
        0 => out.push((
            "retry-after".into(),
            u.int_in_range(0..=300u32)?.to_string(),
        )),
        1 => out.push(("retry-after".into(), "Wed, 21 Oct 2037 07:28:00 GMT".into())),
        2 => out.push(("retry-after".into(), "soon".into())),
        3 => out.push(("retry-after".into(), "-5".into())),
        _ => {}
    }
    match u.int_in_range(0..=5u8)? {
        0 => out.push(("content-type".into(), "text/html".into())),
        1 => out.push((
            "content-type".into(),
            "application/json; charset=utf-8".into(),
        )),
        2 => out.push(("content-type".into(), "text/plain".into())),
        3 => out.push(("content-type".into(), "application/x-ndjson".into())),
        _ => out.push(("content-type".into(), "application/json".into())),
    }
    if u.ratio(1, 8)? {
        out.push((
            "link".into(),
            "<https://tenant.invalid/next?page=2>; rel=\"next\"".into(),
        ));
    }
    Ok(out)
}

/// The next recorded answer after *at*, as a reply; a recorded run's answers
/// follow one another, so this goes further into a deploy or a query than
/// answers drawn one by one do.
pub fn recorded(
    u: &mut Unstructured<'_>,
    pool: &[(u16, String)],
    at: usize,
) -> arbitrary::Result<Reply> {
    let (status, text) = pool
        .get(at % pool.len().max(1))
        .cloned()
        .unwrap_or((200, "{}".into()));
    let body = if u.ratio(1, 3)? {
        mutate(u, &text)?
    } else {
        text.into_bytes()
    };
    Ok(Reply {
        outcome: Outcome::Answer {
            status,
            headers: vec![("content-type".into(), "application/json".into())],
            body,
            unreadable: false,
        },
        echo: u.ratio(1, 6)?,
    })
}

/// Draws one reply for *platform*'s tenant from its recorded answers.
pub fn reply(u: &mut Unstructured<'_>, pool: &[(u16, String)]) -> arbitrary::Result<Reply> {
    if u.ratio(1, 20)? {
        let failure = match u.int_in_range(0..=5u8)? {
            0 => TransportFailure::Connect {
                reason: "connection refused".into(),
            },
            1 => TransportFailure::Timeout,
            2 => TransportFailure::Deadline {
                after: Duration::from_secs(u.int_in_range(1..=600u64)?),
            },
            3 => TransportFailure::CertificateRefused {
                reason: "certificate expired".into(),
            },
            4 => TransportFailure::Unreachable {
                reason: "connection reset".into(),
            },
            _ => TransportFailure::Answer {
                reason: "body too large".into(),
            },
        };
        return Ok(Reply {
            outcome: Outcome::Failure(failure),
            echo: false,
        });
    }
    let (mut status, text) = if !pool.is_empty() && u.ratio(7, 8)? {
        let at = u.int_in_range(0..=pool.len() - 1)?;
        pool.get(at).cloned().unwrap_or((200, "{}".into()))
    } else {
        (*u.choose(STATUSES)?, "{}".to_owned())
    };
    if u.ratio(1, 10)? {
        status = *u.choose(STATUSES)?;
    }
    let body = mutate(u, &text)?;
    Ok(Reply {
        outcome: Outcome::Answer {
            status,
            headers: headers(u)?,
            body,
            unreadable: u.ratio(1, 40)?,
        },
        echo: u.ratio(1, 4)?,
    })
}

/// *text* with up to three changes: as JSON a value replaced, a key dropped,
/// an element repeated, the document wrapped, a paging key set; as bytes cut
/// or flipped.
pub fn mutate(u: &mut Unstructured<'_>, text: &str) -> arbitrary::Result<Vec<u8>> {
    let Ok(mut value) = serde_json::from_str::<Value>(text) else {
        return Ok(text.as_bytes().to_vec());
    };
    for _ in 0..u.int_in_range(0..=3u8)? {
        let count = nodes(&mut value);
        let mut target = u.int_in_range(0..=count.saturating_sub(1))?;
        match u.int_in_range(0..=6u8)? {
            0 | 1 => {
                if let Some(node) = nth(&mut value, &mut target) {
                    *node = leaf(u)?;
                }
            }
            2 => {
                if let Some(Value::Object(map)) = nth(&mut value, &mut target) {
                    let keys: Vec<String> = map.keys().cloned().collect();
                    if !keys.is_empty() {
                        let key = u.choose(&keys)?;
                        map.remove(key);
                    }
                }
            }
            3 => {
                if let Some(Value::Array(items)) = nth(&mut value, &mut target)
                    && let Some(first) = items.first().cloned()
                {
                    items.push(first);
                }
            }
            4 => value = Value::Array(vec![value]),
            5 => {
                let key = *u.choose(&[
                    "nextLink",
                    "@odata.nextLink",
                    "next",
                    "next_page",
                    "nextPageToken",
                    "next_page_token",
                    "cursor",
                    "after",
                    "offset",
                    "total",
                    "moreDataAvailable",
                ])?;
                let link = match u.int_in_range(0..=4u8)? {
                    0 => Value::String("https://tenant.invalid/api?page=2".into()),
                    1 => Value::String("https://elsewhere.invalid/api".into()),
                    2 => Value::String(String::new()),
                    3 => Value::Bool(true),
                    _ => leaf(u)?,
                };
                if let Value::Object(map) = &mut value {
                    map.insert(key.to_owned(), link);
                } else {
                    value = serde_json::json!({ key: link, "value": value });
                }
            }
            _ => {}
        }
    }
    let mut bytes = value.to_string().into_bytes();
    match u.int_in_range(0..=15u8)? {
        0 => bytes.truncate(u.int_in_range(0..=bytes.len())?),
        1 if !bytes.is_empty() => {
            let at = u.int_in_range(0..=bytes.len() - 1)?;
            if let Some(byte) = bytes.get_mut(at) {
                *byte ^= 1 << u.int_in_range(0..=7u8)?;
            }
        }
        _ => {}
    }
    Ok(bytes)
}

/// A JSON leaf of any type.
fn leaf(u: &mut Unstructured<'_>) -> arbitrary::Result<Value> {
    Ok(match u.int_in_range(0..=11u8)? {
        0 => Value::Null,
        1 => Value::Bool(true),
        2 => Value::Bool(false),
        3 => Value::from(0),
        4 => Value::from(-1),
        5 => Value::from(u64::MAX),
        6 => serde_json::Number::from_f64(1e300).map_or(Value::Null, Value::Number),
        7 => Value::String(String::new()),
        8 => Value::String("x".repeat(u.int_in_range(1..=2000usize)?)),
        9 => Value::Array(Vec::new()),
        10 => Value::Object(serde_json::Map::new()),
        _ => Value::String("🙂 ünï \u{0} ' \" \\ ?a=b&c#d".into()),
    })
}

/// How many nodes (values) *value* holds.
fn nodes(value: &mut Value) -> usize {
    1 + match value {
        Value::Array(items) => items.iter_mut().map(nodes).sum(),
        Value::Object(map) => map.values_mut().map(nodes).sum(),
        _ => 0,
    }
}

/// The *n*th node of *value* in document order.
fn nth<'v>(value: &'v mut Value, n: &mut usize) -> Option<&'v mut Value> {
    if *n == 0 {
        return Some(value);
    }
    *n -= 1;
    match value {
        Value::Array(items) => items.iter_mut().find_map(|item| nth(item, n)),
        Value::Object(map) => map.values_mut().find_map(|item| nth(item, n)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_platform_has_recorded_answers() {
        for platform in opentide_schema::platforms::PlatformId::ALL {
            assert!(
                !pool(platform.as_str()).is_empty(),
                "{platform}: no answers in bodies.json"
            );
        }
    }

    #[test]
    fn mutation_changes_a_document_and_keeps_bytes() {
        let mut u = Unstructured::new(&[7; 64]);
        let bytes = mutate(&mut u, r#"{"a":[1,2],"b":{"c":"d"}}"#).expect("bytes");
        assert!(!bytes.is_empty());
        let mut u = Unstructured::new(&[]);
        assert_eq!(mutate(&mut u, "not json").expect("text"), b"not json");
    }

    #[test]
    fn nodes_are_counted_and_found_in_document_order() {
        let mut value = serde_json::json!({"a": [1, 2], "b": 3});
        assert_eq!(nodes(&mut value), 5);
        let mut n = 2;
        assert_eq!(nth(&mut value, &mut n), Some(&mut Value::from(1)));
    }

    #[test]
    fn a_paged_listing_serves_its_ids_in_pages() {
        let paged = Paged {
            ids: (0..5).map(|n| format!("i{n}")).collect(),
            size: 2,
            style: Style::Links("value", "nextLink"),
            link: Link::Honest,
        };
        let url = url::Url::parse("https://tenant.invalid/rules?api-version=1").expect("url");
        let body: Value =
            serde_json::from_slice(&links_page(&paged, &url, ("value", "nextLink"))).expect("json");
        assert_eq!(body["value"].as_array().map(Vec::len), Some(2));
        assert!(
            body["nextLink"]
                .as_str()
                .is_some_and(|l| l.contains("page=1"))
        );
    }
}
