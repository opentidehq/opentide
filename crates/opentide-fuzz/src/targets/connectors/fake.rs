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
    /// SentinelOne's STAR rules: `GET` with `cursor=<k>` after the first
    /// page, answered with `data` and `pagination.nextCursor`.
    StarCursor,
    /// CrowdStrike's correlation rules: the ids at `offset=` (as many as
    /// `limit=` asks for, Falcon's own page size, whatever `size` says) with
    /// `meta.pagination.total`, then each batch read by `ids=`.
    FalconOffset,
    /// Datadog's rules: the page `page[number]=` (from 0) of `page[size]=`
    /// rules, whatever `size` says, with `meta.page.total_count`.
    DatadogRules,
    /// Graylog's event definitions: the page `page=` (from 1) of `per_page=`
    /// definitions, whatever `size` says, with `pagination.total`; any other
    /// path is a definition the server does not have.
    GraylogDefinitions,
    /// GravityZone's `getCustomRulesList`: a JSON-RPC call with
    /// `params.page` (from 1), answered with `pagesCount` and `total`.
    GravityZoneRules,
    /// HarfangLab's YARA files: Django REST Framework's `count`, `next`
    /// (`page=<k>`, from 1) and `results`.
    HarfangLabFiles,
}

/// What the link after the second page is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Link {
    /// The next page.
    Honest,
    /// The first page again (a cursor style: the second page's cursor
    /// again).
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
                sign_in_status(&url),
                &[("content-type".into(), "application/json".into())],
                document.to_string().into_bytes(),
                &url,
                false,
            ));
        }
        match &mut state.mode {
            Mode::Paged(paged) => Ok(page(paged, request)),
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

/// The status a token endpoint answers a sign-in with: Falcon's `201
/// Created`, everyone else's `200`.
fn sign_in_status(url: &url::Url) -> u16 {
    if url
        .host_str()
        .is_some_and(|host| host.ends_with(".crowdstrike.com"))
    {
        201
    } else {
        200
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
        Style::StarCursor => (200, star_page(paged, request.url())),
        Style::FalconOffset => (200, falcon_page(paged, request.url())),
        Style::DatadogRules => (200, datadog_rules_page(paged, url)),
        Style::GraylogDefinitions => graylog_page(paged, url),
        Style::GravityZoneRules => (200, gravityzone_page(paged, request)),
        Style::HarfangLabFiles => (200, harfanglab_page(paged, url)),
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

/// SentinelOne's page of STAR rules: the rules after the request's cursor
/// (`c<k>`, none on the first page), each in the scope the fixture's tenant
/// writes into (`siteId` 77), and the next page's cursor, `null` on the last.
/// A [`Link::Back`] names the second page's cursor again on the second page.
fn star_page(paged: &Paged, url: &url::Url) -> Vec<u8> {
    let asked: usize = url
        .query_pairs()
        .find(|(key, _)| key == "cursor")
        .and_then(|(_, value)| value.strip_prefix('c')?.parse().ok())
        .unwrap_or(0);
    let size = paged.size.max(1);
    let from = asked.saturating_mul(size).min(paged.ids.len());
    let to = from.saturating_add(size).min(paged.ids.len());
    let data: Vec<Value> = paged
        .ids
        .get(from..to)
        .unwrap_or_default()
        .iter()
        .map(|id| serde_json::json!({"id": id, "siteId": "77", "description": id}))
        .collect();
    let next = if to < paged.ids.len() {
        let page = if paged.link == Link::Back && asked == 1 {
            asked
        } else {
            asked + 1
        };
        Value::String(format!("c{page}"))
    } else {
        Value::Null
    };
    serde_json::json!({"data": data, "pagination": {"nextCursor": next}})
        .to_string()
        .into_bytes()
}

/// CrowdStrike's answers to a listing of correlation rules: a page of ids
/// (`queries/…?limit=&offset=`, with the total), or the rules a read names
/// (`entities/…?ids=`), each carrying its id as its description.
fn falcon_page(paged: &Paged, url: &url::Url) -> Vec<u8> {
    if url.path().contains("/entities/") {
        let resources: Vec<Value> = url
            .query_pairs()
            .filter(|(key, _)| key == "ids")
            .filter(|(_, id)| paged.ids.iter().any(|known| known == id))
            .map(|(_, id)| serde_json::json!({"rule_id": id, "description": id}))
            .collect();
        return serde_json::json!({"resources": resources})
            .to_string()
            .into_bytes();
    }
    let ask = |name: &str| -> usize {
        url.query_pairs()
            .find(|(key, _)| key == name)
            .and_then(|(_, value)| value.parse().ok())
            .unwrap_or(0)
    };
    let total = paged.ids.len();
    let from = ask("offset").min(total);
    let to = from.saturating_add(ask("limit")).min(total);
    let ids = paged.ids.get(from..to).unwrap_or_default();
    serde_json::json!({"resources": ids, "meta": {"pagination": {"total": total}}})
        .to_string()
        .into_bytes()
}

/// The number under *key* in the query of *url*, or *otherwise*.
fn asked(url: &url::Url, key: &str, otherwise: usize) -> usize {
    url.query_pairs()
        .find(|(name, _)| name == key)
        .and_then(|(_, value)| value.parse().ok())
        .unwrap_or(otherwise)
}

/// The ids of page *number* (from 0) of *size* ids.
fn slice(paged: &Paged, number: usize, size: usize) -> &[String] {
    let from = number.saturating_mul(size).min(paged.ids.len());
    let to = from.saturating_add(size).min(paged.ids.len());
    paged.ids.get(from..to).unwrap_or_default()
}

/// Datadog's page of rules: each a custom one with its id, and the total.
fn datadog_rules_page(paged: &Paged, url: &url::Url) -> Vec<u8> {
    let ids = slice(
        paged,
        asked(url, "page[number]", 0),
        asked(url, "page[size]", 10),
    );
    let data: Vec<Value> = ids
        .iter()
        .map(|id| serde_json::json!({"id": id, "isDefault": false, "tags": [id]}))
        .collect();
    serde_json::json!({
        "data": data, "meta": {"page": {"total_count": paged.ids.len()}},
    })
    .to_string()
    .into_bytes()
}

/// Graylog's page of event definitions, or its answer for a definition it
/// does not have (what shows that the token reads every one).
fn graylog_page(paged: &Paged, url: &url::Url) -> (u16, Vec<u8>) {
    let last = url.path().rsplit('/').next().unwrap_or_default();
    if last != "paginated" {
        let message = format!("Event definition <{last}> doesn't exist");
        let body = serde_json::json!({"type": "ApiError", "message": message});
        return (404, body.to_string().into_bytes());
    }
    let ids = slice(
        paged,
        asked(url, "page", 1).saturating_sub(1),
        asked(url, "per_page", 15),
    );
    let elements: Vec<Value> = ids
        .iter()
        .map(|id| serde_json::json!({"id": id, "description": id}))
        .collect();
    // The `total` at the top is 0 on Graylog 6.3.5, whatever it holds.
    let body = serde_json::json!({
        "total": 0, "elements": elements, "pagination": {"total": paged.ids.len()},
    });
    (200, body.to_string().into_bytes())
}

/// GravityZone's answer to `getCustomRulesList`.
fn gravityzone_page(paged: &Paged, request: &Request) -> Vec<u8> {
    let call: Value = request
        .body()
        .and_then(|body| serde_json::from_slice(body).ok())
        .unwrap_or(Value::Null);
    let page = call
        .pointer("/params/page")
        .and_then(Value::as_u64)
        .and_then(|page| usize::try_from(page).ok())
        .unwrap_or(1);
    let size = paged.size.max(1);
    let items: Vec<Value> = slice(paged, page.saturating_sub(1), size)
        .iter()
        .map(|id| serde_json::json!({"id": id, "name": id}))
        .collect();
    serde_json::json!({
        "jsonrpc": "2.0",
        "id": call.get("id"),
        "result": {
            "total": paged.ids.len(), "page": page, "perPage": size,
            "pagesCount": paged.ids.len().div_ceil(size), "items": items,
        },
    })
    .to_string()
    .into_bytes()
}

/// HarfangLab's page of YARA files, naming the next by URL.
fn harfanglab_page(paged: &Paged, url: &url::Url) -> Vec<u8> {
    let page = asked(url, "page", 1).max(1);
    let size = paged.size.max(1);
    let results: Vec<Value> = slice(paged, page - 1, size)
        .iter()
        .map(|id| serde_json::json!({"id": id, "content": "", "source_id": null}))
        .collect();
    let next = (page.saturating_mul(size) < paged.ids.len()).then(|| {
        let mut next = url.clone();
        next.set_query(Some(&format!("page={}", page + 1)));
        next.to_string()
    });
    serde_json::json!({"count": paged.ids.len(), "next": next, "results": results})
        .to_string()
        .into_bytes()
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

    fn get(url: &str) -> Request {
        Request::new(
            opentide_connectors::transport::Method::GET,
            url::Url::parse(url).expect("url"),
        )
    }

    fn json_bytes(bytes: &[u8]) -> Value {
        serde_json::from_slice(bytes).expect("json")
    }

    #[test]
    fn the_recorded_answers_are_the_files_rows() {
        let all: Value = serde_json::from_str(BODIES).expect("bodies.json");
        for platform in opentide_schema::platforms::PlatformId::ALL {
            let rows = all["answers"][platform.as_str()].as_array().expect("rows");
            let expected: Vec<(u16, String)> = rows
                .iter()
                .map(|row| {
                    (
                        u16::try_from(row[0].as_u64().expect("status")).expect("u16"),
                        row[1].as_str().expect("body").to_owned(),
                    )
                })
                .collect();
            assert_eq!(pool(platform.as_str()), expected, "{platform}");
        }
        assert!(pool("no-such-platform").is_empty());
    }

    #[test]
    fn the_recorded_texts_are_the_files_rows() {
        let all: Value = serde_json::from_str(BODIES).expect("bodies.json");
        let mut some = 0;
        for section in ["requests", "queries"] {
            for platform in opentide_schema::platforms::PlatformId::ALL {
                let expected: Vec<String> = all[section][platform.as_str()]
                    .as_array()
                    .expect("rows")
                    .iter()
                    .map(|row| row.as_str().expect("text").to_owned())
                    .collect();
                some += expected.len();
                assert_eq!(texts(section, platform.as_str()), expected, "{platform}");
            }
        }
        assert!(some > 2, "the file holds texts");
        assert!(texts("requests", "no-such-platform").is_empty());
        assert!(texts("no-such-section", "sentinel").is_empty());
    }

    #[test]
    fn the_wire_reports_what_it_was_asked() {
        let wire = Wire::new(Mode::Script(VecDeque::new()), false, false);
        wire.answer(&get("https://one.invalid/a?x=1")).expect("a");
        wire.answer(&get("https://two.invalid/b")).expect("b");
        let seen = wire.seen();
        assert_eq!(seen.requests, 2);
        assert_eq!(seen.queries, ["x=1"]);
        assert_eq!(seen.hosts, ["one.invalid", "two.invalid"]);
    }

    #[test]
    fn a_token_or_oauth_path_is_signed_in_when_the_wire_signs_in() {
        let wire = Wire::new(Mode::Script(VecDeque::new()), true, false);
        for path in ["api/token", "oauth2/authorize"] {
            let answer = wire
                .answer(&get(&format!("https://t.invalid/{path}")))
                .expect(path);
            assert_eq!(answer.status(), StatusCode::OK, "{path}");
            assert_eq!(answer.headers()["content-type"], "application/json");
        }
        let other = wire.answer(&get("https://t.invalid/api/rules")).expect("r");
        assert_eq!(other.status(), StatusCode::NOT_FOUND);
        let closed = Wire::new(Mode::Script(VecDeque::new()), false, false);
        let token = closed.answer(&get("https://t.invalid/token")).expect("t");
        assert_eq!(token.status(), StatusCode::NOT_FOUND);
    }

    #[test]
    fn a_paged_wire_pages_even_a_token_path_when_it_does_not_sign_in() {
        let paged = Paged {
            ids: vec!["i0".into()],
            size: 1,
            style: Style::Links("value", "nextLink"),
            link: Link::Honest,
        };
        let wire = Wire::new(Mode::Paged(paged), false, false);
        let answer = wire.answer(&get("https://t.invalid/token")).expect("page");
        assert_eq!(answer.status(), StatusCode::OK);
    }

    #[test]
    fn what_a_request_says_is_its_headers_and_body() {
        let mut request = get("https://t.invalid/x");
        request
            .headers_mut()
            .insert("x-a", HeaderValue::from_static("b"));
        assert_eq!(said(&request), "x-a: b\n");
        request.set_body(Some(b"body".to_vec()));
        assert_eq!(said(&request), "x-a: b\nbody");
    }

    fn cursor_paged() -> Paged {
        Paged {
            ids: vec!["i0".into(), "i1".into(), "i2".into()],
            size: 2,
            style: Style::Cursor,
            link: Link::Honest,
        }
    }

    fn cursor_request(cursor: &str) -> Request {
        let mut request = get("https://t.invalid/logs");
        request.set_body(Some(
            serde_json::json!({"page": {"cursor": cursor}})
                .to_string()
                .into_bytes(),
        ));
        request
    }

    #[test]
    fn the_last_cursor_page_names_no_next_page() {
        let paged = cursor_paged();
        let first = json_bytes(&cursor_page(&paged, &cursor_request("c0")));
        assert_eq!(first["data"].as_array().map(Vec::len), Some(2));
        assert_eq!(first["meta"]["page"]["after"], "c1");
        let last = json_bytes(&cursor_page(&paged, &cursor_request("c1")));
        assert_eq!(last["data"].as_array().map(Vec::len), Some(1));
        assert!(last["meta"]["page"].get("after").is_none(), "{last}");
    }

    #[test]
    fn star_pages_name_the_next_cursor_and_a_spoilt_one_comes_back() {
        let mut paged = Paged {
            ids: (0..5).map(|n| format!("item-{n:03}")).collect(),
            size: 2,
            style: Style::StarCursor,
            link: Link::Honest,
        };
        let page = |paged: &Paged, url: &str| {
            json_bytes(&star_page(paged, &url::Url::parse(url).expect("url")))
        };
        let first = page(&paged, "https://s1.invalid/rules?siteIds=77&limit=100");
        assert_eq!(
            first["data"],
            serde_json::json!([
                {"id": "item-000", "siteId": "77", "description": "item-000"},
                {"id": "item-001", "siteId": "77", "description": "item-001"},
            ])
        );
        assert_eq!(first["pagination"]["nextCursor"], "c1");
        let second = page(&paged, "https://s1.invalid/rules?cursor=c1");
        assert_eq!(second["data"][0]["id"], "item-002");
        assert_eq!(second["pagination"]["nextCursor"], "c2");
        let last = page(&paged, "https://s1.invalid/rules?cursor=c2");
        assert_eq!(last["data"].as_array().map(Vec::len), Some(1));
        assert_eq!(last["pagination"]["nextCursor"], Value::Null);
        paged.link = Link::Back;
        let back = page(&paged, "https://s1.invalid/rules?cursor=c1");
        assert_eq!(back["pagination"]["nextCursor"], "c1");
        let first = page(&paged, "https://s1.invalid/rules");
        assert_eq!(first["pagination"]["nextCursor"], "c1");
    }

    #[test]
    fn falcons_token_endpoint_signs_in_with_created_and_the_others_with_ok() {
        let url = |text: &str| url::Url::parse(text).expect("url");
        assert_eq!(
            sign_in_status(&url("https://api.eu-1.crowdstrike.com/oauth2/token")),
            201
        );
        assert_eq!(
            sign_in_status(&url(
                "https://login.microsoftonline.com/t/oauth2/v2.0/token"
            )),
            200
        );
        assert_eq!(
            sign_in_status(&url("https://crowdstrike.com.invalid/oauth2/token")),
            200
        );
    }

    #[test]
    fn a_page_by_number_holds_the_rules_asked_for_and_the_total() {
        let paged = |style| Paged {
            ids: (0..5).map(|n| format!("item-{n:03}")).collect(),
            size: 2,
            style,
            link: Link::Honest,
        };
        let url = |text: &str| url::Url::parse(text).expect("url");

        let datadog = json_bytes(&datadog_rules_page(
            &paged(Style::DatadogRules),
            &url("https://api.invalid/rules?page%5Bsize%5D=3&page%5Bnumber%5D=1"),
        ));
        assert_eq!(datadog["data"].as_array().map(Vec::len), Some(2));
        assert_eq!(datadog["data"][0]["id"], "item-003");
        assert_eq!(datadog["meta"]["page"]["total_count"], 5);

        let graylog = |text: &str| {
            let (status, body) = graylog_page(&paged(Style::GraylogDefinitions), &url(text));
            (status, json_bytes(&body))
        };
        let (status, page) = graylog("https://g.invalid/definitions/paginated?page=2&per_page=3");
        assert_eq!(
            (status, &page["elements"][0]["id"]),
            (200, &"item-003".into())
        );
        assert_eq!(page["elements"].as_array().map(Vec::len), Some(2));
        assert_eq!(page["pagination"]["total"], 5);
        let (status, missing) = graylog("https://g.invalid/definitions/0a");
        assert_eq!(
            (status, &missing["message"]),
            (404, &"Event definition <0a> doesn't exist".into())
        );

        let files =
            |text: &str| json_bytes(&harfanglab_page(&paged(Style::HarfangLabFiles), &url(text)));
        let first = files("https://hl.invalid/yara/");
        assert_eq!(first["results"][0]["id"], "item-000");
        assert_eq!(first["next"], "https://hl.invalid/yara/?page=2");
        let last = files("https://hl.invalid/yara/?page=3");
        assert_eq!(last["results"].as_array().map(Vec::len), Some(1));
        assert_eq!((&last["next"], &last["count"]), (&Value::Null, &5.into()));
    }

    #[test]
    fn falcon_pages_hold_the_ids_asked_for_and_reads_the_rules_named() {
        let paged = Paged {
            ids: (0..5).map(|n| format!("item-{n:03}")).collect(),
            size: 1,
            style: Style::FalconOffset,
            link: Link::Honest,
        };
        let page =
            |url: &str| json_bytes(&falcon_page(&paged, &url::Url::parse(url).expect("url")));
        assert_eq!(
            page("https://api.invalid/correlation-rules/queries/rules/v1?limit=2&offset=3"),
            serde_json::json!({
                "resources": ["item-003", "item-004"],
                "meta": {"pagination": {"total": 5}},
            })
        );
        assert_eq!(
            page("https://api.invalid/correlation-rules/queries/rules/v1?limit=2&offset=9"),
            serde_json::json!({"resources": [], "meta": {"pagination": {"total": 5}}})
        );
        assert_eq!(
            page("https://api.invalid/correlation-rules/entities/rules/v1?ids=item-001&ids=gone"),
            serde_json::json!({"resources": [{"rule_id": "item-001", "description": "item-001"}]})
        );
    }

    #[test]
    fn a_spoilt_link_comes_after_the_second_page() {
        let mut paged = Paged {
            ids: (0..5).map(|n| format!("i{n}")).collect(),
            size: 2,
            style: Style::Links("value", "nextLink"),
            link: Link::Back,
        };
        let url = url::Url::parse("https://t.invalid/rules?page=1&k=v").expect("url");
        let link = |paged: &Paged| {
            let body = links_page(paged, &url, ("value", "nextLink"));
            json_bytes(&body)["nextLink"]
                .as_str()
                .expect("link")
                .to_owned()
        };
        assert_eq!(link(&paged), "https://t.invalid/rules");
        paged.link = Link::Foreign;
        assert_eq!(link(&paged), "https://elsewhere.invalid/next?page=2");
        paged.link = Link::Honest;
        assert_eq!(link(&paged), "https://t.invalid/rules?k=v&page=2");
    }

    /// `headers`' draws: the `Retry-After` pick (then its number's two bytes),
    /// the content type's pick, the `Link` ratio.
    fn drawn_headers(retry: u8, content: u8, link: bool) -> Vec<(String, String)> {
        let mut bytes = vec![retry];
        if retry == 0 {
            bytes.extend([0, 7]);
        }
        bytes.push(content);
        bytes.push(u8::from(!link));
        headers(&mut Unstructured::new(&bytes)).expect("headers")
    }

    #[test]
    fn each_retry_after_and_content_type_is_drawn() {
        let retry = [
            Some("7"),
            Some("Wed, 21 Oct 2037 07:28:00 GMT"),
            Some("soon"),
            Some("-5"),
            None,
        ];
        let content = [
            "text/html",
            "application/json; charset=utf-8",
            "text/plain",
            "application/x-ndjson",
            "application/json",
        ];
        for (r, retry) in retry.iter().enumerate() {
            for (c, content) in content.iter().enumerate() {
                let mut expected = Vec::new();
                if let Some(retry) = retry {
                    expected.push(("retry-after".to_owned(), (*retry).to_owned()));
                }
                expected.push(("content-type".to_owned(), (*content).to_owned()));
                let r = u8::try_from(r).expect("u8");
                let c = u8::try_from(c).expect("u8");
                assert_eq!(drawn_headers(r, c, false), expected, "{r} {c}");
            }
        }
        let linked = drawn_headers(4, 4, true);
        assert_eq!(linked.len(), 2);
        assert_eq!(linked[1].0, "link");
    }

    fn status_of(reply: &Reply) -> u16 {
        match &reply.outcome {
            Outcome::Answer { status, .. } => *status,
            Outcome::Failure(failure) => panic!("a failure: {failure:?}"),
        }
    }

    #[test]
    fn a_recorded_answer_wraps_around_the_pool() {
        let pool = vec![
            (201, "{}".to_owned()),
            (202, "{}".to_owned()),
            (203, "{}".to_owned()),
        ];
        for (at, status) in [(0, 201), (1, 202), (2, 203), (3, 201), (4, 202)] {
            let reply = recorded(&mut Unstructured::new(&[1; 8]), &pool, at).expect("reply");
            assert_eq!(status_of(&reply), status, "at {at}");
        }
        let none = recorded(&mut Unstructured::new(&[1; 8]), &[], 3).expect("reply");
        assert_eq!(status_of(&none), 200);
    }

    fn failure(kind: u8) -> TransportFailure {
        // No ratio spent on a status; the kind; the deadline's two bytes.
        let bytes = [0, kind, 0, 5, 1, 1, 1, 1];
        match reply(&mut Unstructured::new(&bytes), &[])
            .expect("reply")
            .outcome
        {
            Outcome::Failure(failure) => failure,
            Outcome::Answer { .. } => panic!("an answer"),
        }
    }

    #[test]
    fn each_failure_of_the_wire_is_drawn() {
        assert_eq!(
            failure(0),
            TransportFailure::Connect {
                reason: "connection refused".into()
            }
        );
        assert_eq!(failure(1), TransportFailure::Timeout);
        assert_eq!(
            failure(2),
            TransportFailure::Deadline {
                after: Duration::from_secs(6)
            }
        );
        assert_eq!(
            failure(3),
            TransportFailure::CertificateRefused {
                reason: "certificate expired".into()
            }
        );
        assert_eq!(
            failure(4),
            TransportFailure::Unreachable {
                reason: "connection reset".into()
            }
        );
        assert_eq!(
            failure(5),
            TransportFailure::Answer {
                reason: "body too large".into()
            }
        );
    }

    #[test]
    fn a_reply_is_drawn_from_the_recorded_answers_when_there_are_some() {
        let pool = vec![(298, "{}".to_owned()), (299, "{}".to_owned())];
        // No failure; the pool (7 in 8); its second answer (3 % 2); no new
        // status; no change to the body; no headers to speak of; not
        // unreadable; no echo.
        let bytes = [1, 0, 3, 1, 0, 15, 6, 5, 1, 1, 1, 1];
        let reply = reply(&mut Unstructured::new(&bytes), &pool).expect("reply");
        assert_eq!(status_of(&reply), 299);
    }

    #[test]
    fn a_reply_with_no_recorded_answers_takes_a_status_from_the_list() {
        let bytes = [1, 0, 1, 1, 0, 15, 6, 5, 1, 1, 1, 1];
        let reply = reply(&mut Unstructured::new(&bytes), &[]).expect("reply");
        assert!(STATUSES.contains(&status_of(&reply)));
    }

    /// `mutate`'s draws: the number of changes; then for each, the target
    /// node, the change; the end's pick.
    fn mutated(bytes: &[u8], text: &str) -> Vec<u8> {
        mutate(&mut Unstructured::new(bytes), text).expect("mutate")
    }

    #[test]
    fn a_value_is_replaced_by_a_leaf() {
        for change in [0, 1] {
            let bytes = mutated(&[1, 1, change, 0, 15], r#"{"a":1}"#);
            assert_eq!(json_bytes(&bytes), serde_json::json!({"a": null}));
        }
    }

    #[test]
    fn a_key_is_dropped_from_an_object() {
        let bytes = mutated(&[1, 0, 2, 15], r#"{"a":1}"#);
        assert_eq!(json_bytes(&bytes), serde_json::json!({}));
    }

    #[test]
    fn an_empty_object_has_no_key_to_drop() {
        let bytes = mutated(&[1, 2, 15], "{}");
        assert_eq!(bytes, b"{}");
    }

    #[test]
    fn an_array_repeats_its_first_element() {
        let bytes = mutated(&[1, 0, 3, 15], "[1,2]");
        assert_eq!(json_bytes(&bytes), serde_json::json!([1, 2, 1]));
    }

    #[test]
    fn a_document_is_wrapped_in_an_array() {
        let bytes = mutated(&[1, 0, 4, 15], r#"{"a":1}"#);
        assert_eq!(json_bytes(&bytes), serde_json::json!([{"a": 1}]));
    }

    #[test]
    fn a_paging_key_is_set_to_each_kind_of_link() {
        let links = [
            (0, serde_json::json!("https://tenant.invalid/api?page=2")),
            (1, serde_json::json!("https://elsewhere.invalid/api")),
            (2, serde_json::json!("")),
            (3, serde_json::json!(true)),
            (4, serde_json::json!(null)),
        ];
        for (kind, link) in links {
            // One change: the paging key, the first of them, the link, and
            // for the last kind a leaf (null); then the end's pick.
            let leaf = if kind == 4 { vec![0] } else { Vec::new() };
            let mut draws = vec![1, 0, 5, 0, kind];
            draws.extend(leaf);
            draws.extend([15, 15]);
            let bytes = mutated(&draws, r#"{"a":1}"#);
            let mut expected = serde_json::json!({"a": 1});
            expected["nextLink"] = link;
            assert_eq!(json_bytes(&bytes), expected, "kind {kind}");
        }
        let bytes = mutated(&[1, 0, 5, 0, 3, 15], "[1]");
        assert_eq!(
            json_bytes(&bytes),
            serde_json::json!({"nextLink": true, "value": [1]})
        );
    }

    #[test]
    fn the_end_of_a_document_may_be_cut() {
        assert_eq!(mutated(&[0, 0, 1], "{}"), b"{");
    }

    #[test]
    fn the_end_of_a_document_may_have_a_bit_flipped() {
        // The 4th bit of the byte at 0 (the pick 2 wraps to it): `{` is `s`.
        assert_eq!(mutated(&[0, 1, 2, 3], "{}"), b"s}");
    }

    #[test]
    fn a_leaf_is_each_kind_of_value() {
        let expected = [
            (vec![0], Value::Null),
            (vec![1], Value::Bool(true)),
            (vec![2], Value::Bool(false)),
            (vec![3], Value::from(0)),
            (vec![4], Value::from(-1)),
            (vec![5], Value::from(u64::MAX)),
            (
                vec![6],
                Value::Number(serde_json::Number::from_f64(1e300).expect("number")),
            ),
            (vec![7], Value::String(String::new())),
            (vec![8, 0, 3], Value::String("xxxx".into())),
            (vec![9], Value::Array(Vec::new())),
            (vec![10], Value::Object(serde_json::Map::new())),
            (
                vec![11],
                Value::String("🙂 ünï \u{0} ' \" \\ ?a=b&c#d".into()),
            ),
        ];
        for (bytes, value) in expected {
            let drawn = leaf(&mut Unstructured::new(&bytes)).expect("leaf");
            assert_eq!(drawn, value, "{bytes:?}");
        }
    }

    #[test]
    fn an_item_carries_its_id_under_every_key_a_client_reads() {
        assert_eq!(
            item("i7"),
            serde_json::json!({
                "id": "i7", "name": "i7", "process_guid": "i7",
                "properties": {"displayName": "i7"},
                "attributes": {"timestamp": "2026-01-01T00:00:00Z", "message": "i7", "attributes": {"a": 1}},
            })
        );
    }

    #[test]
    fn the_last_links_page_names_no_next_page() {
        let paged = Paged {
            ids: (0..3).map(|n| format!("i{n}")).collect(),
            size: 2,
            style: Style::Links("value", "nextLink"),
            link: Link::Honest,
        };
        let url = url::Url::parse("https://t.invalid/rules?page=1").expect("url");
        let body = json_bytes(&links_page(&paged, &url, ("value", "nextLink")));
        assert_eq!(body["value"].as_array().map(Vec::len), Some(1));
        assert!(body.get("nextLink").is_none(), "{body}");
    }

    fn offset(paged: &Paged, url: &str) -> (u16, Value) {
        let (status, body) = offset_page(paged, &get(url));
        (status, json_bytes(&body))
    }

    #[test]
    fn a_process_search_answers_its_validation_job_progress_and_pages() {
        let paged = Paged {
            ids: (0..5).map(|n| format!("i{n}")).collect(),
            size: 2,
            style: Style::Offset,
            link: Link::Honest,
        };
        let (status, valid) = offset(&paged, "https://t.invalid/api/search_validation");
        assert_eq!(status, 200);
        assert_eq!(
            valid,
            serde_json::json!({"valid": true, "value_search_query": true})
        );
        let (_, job) = offset(&paged, "https://t.invalid/api/search_jobs");
        assert_eq!(job, serde_json::json!({"job_id": "fuzz-job"}));
        let ids = |url: &str| -> Vec<String> {
            let (status, body) = offset(&paged, url);
            assert_eq!(status, 200);
            body["results"]
                .as_array()
                .expect("results")
                .iter()
                .map(|row| row["id"].as_str().expect("id").to_owned())
                .collect()
        };
        assert_eq!(
            ids("https://t.invalid/api/results?start=0&rows=10"),
            ["i0", "i1"]
        );
        assert_eq!(
            ids("https://t.invalid/api/results?start=2&rows=2"),
            ["i2", "i3"]
        );
        assert_eq!(ids("https://t.invalid/api/results?start=4&rows=2"), ["i4"]);
        // A progress call asks for no rows; so does a call with no query.
        assert!(ids("https://t.invalid/api/results?start=2&rows=0").is_empty());
        assert_eq!(ids("https://t.invalid/api/results?rows=1"), ["i0"]);
        let (_, progress) = offset(&paged, "https://t.invalid/api/results?rows=0");
        assert_eq!(progress["num_found"], 5);
        assert_eq!(progress["completed"], 1);
    }
}
