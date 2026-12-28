//! SentinelOne's backtester (`specs/backtest.md`, Platforms; RFC 0023 section
//! 5.6 and A.7; issue #3659): an **estimate**. STAR rules are real-time and the
//! console's "Simulate" has no API that was found (RFC question 11, not used),
//! so a backtest reads the rows of each sub-query over the window with
//! Deep Visibility's PowerQuery, and the correlation and the cool-off are
//! applied client-side (05b). A backtest never creates, changes or removes a
//! rule, and writes nothing else: the only requests are the PowerQuery start and
//! its polls.
//!
//! The engine checks PowerQuery but does not classify it (06b), so nothing is
//! classified here: the plan is always an estimate, and `rows` and `source_events` are
//! the only requests (`bins` and `native` are refused with fixed text).
//! `would_deactivate` is not reported (the 2,000,000-entity guardrail is
//! unverified).
//!
//! # What a request sends
//!
//! A query is a job of two calls on the tenant's console (`setup.url`): start
//! (`POST` on the PowerQuery path) with
//!
//! ```text
//! {"query": "<rule text>\n| columns event.time, <column>, ...",
//!  "fromDate": "<from>", "toDate": "<to>", "limit": <rows left to the cap + 1>,
//!  "accountIds": ["<account>"], "siteIds": ["<site>"]}
//! ```
//!
//! then a poll (`GET` on the ping path with the query id) until the job is
//! `FINISHED`. The window is the job's own dates, never spliced into the text.
//! The `columns` stage names the event's time and the alert model's columns (the
//! entity of a correlation among them) when every name is a plain field name
//! (letters, digits, `_` and `.`); otherwise it is not added and the rows are
//! read whole, each cell by its column's name. The time column is `event.time`,
//! in epoch milliseconds or as ISO 8601 (both are read; **unverified** against a
//! recorded answer).
//!
//! A span longer than the request's `chunk_hint` (else [`MAX_SPAN`]) is cut at
//! multiples of the chunk, one job each. The dates of a job are inclusive at
//! the console, so **each chunk's rows are clamped to its half-open window**
//! `[from, to)` here: a row at `to` is the next chunk's, never counted twice.
//!
//! # Completeness
//!
//! A cap is exact where this side imposes it: a job asks for the rows left to
//! [`MAX_ROWS`] and one more, and more rows than are left, counted before the
//! clamp to the window, is `truncated`. [`MAX_ROWS`] is also the console's own
//! cap, which a request cannot exceed, so it is found by the vendor's count: when
//! the answer states one (`data.matchCount`, **unverified**) more matches than
//! rows read is `truncated` and equal is complete, even at [`MAX_ROWS`]; with
//! none, a chunk that holds [`MAX_ROWS`] rows is `truncated`. A count answer
//! (`source_events`) is not judged by `matchCount`. A job `TIMED_OUT` or that outlives
//! [`MAX_JOB`], a request that outlives [`REQUEST_TIMEOUT`] and a `504` are
//! `truncated` and **never sent again**. A job `CANCELLED` is `partial`. A job
//! `FAILED` is a query the tenant will not run ([`ConnectorError::Refused`]). The
//! kind of an answer is read from its status and its `data.status`, never from
//! the words of a message. A row with no readable time is refused, never
//! dropped.
//!
//! The rule's own `| limit N` is the rule's semantics and caps what it matches,
//! so the result reflects it. The `time_relative_query` note (a text that reads
//! the clock) cannot be derived here: the engine's PowerQuery analysis does not say it,
//! and the result is an estimate whatever the text says.
//!
//! # Orphaned jobs
//!
//! A job the run stops waiting for (it outlived [`MAX_JOB`], or its start was cut
//! by a timeout or a `504`, so its id is not known) is **abandoned**, not
//! stopped: no call that cancels a query is used (none is known to be a read
//! with no effect on the tenant's policy), so it runs on to the console's own
//! end and may hold one of the tenant's query slots. It is why a cut start is
//! never sent again.
//!
//! # Retention
//!
//! Deep Visibility keeps [`DEFAULT_RETENTION`] (14 days) by default and up to 365
//! days a tenant configures; the console's setting is not read (no API that was
//! found), so 14 days is the retention reported, which can only shorten a
//! window, never read data that is not there.
//!
//! # Data presence
//!
//! `source_events` runs the request's count query, which counts the rule's own
//! source scope (its data source and event types as deploy sends them), and sums
//! the count column read by name ([`COUNT_COLUMNS`]), never another column. A
//! request with no count query is refused (fixed text): the platform cannot say,
//! and never says zero.
//!
//! # Pace
//!
//! [`Pace`], process-wide per tenant ([`shared_pace`]): [`CONCURRENCY`] jobs at a
//! time (a slot is held from the start of a job to its end) and
//! [`PACED_REQUESTS`] requests, polls included, a [`PACE_WINDOW`]; both are
//! conservative and **unverified** (no limit was found). The retries are this
//! file's own loop on the pacer and never the transport's: a `429` is sent again
//! after its `Retry-After` (the job was not started), a `408`, `502` or `503` is
//! sent again for a poll and never for a start (it may have started a job), where
//! it is [`ConnectorError::Inconclusive`]. The polls wait on the pace's clock.
//!
//! # What a failure says
//!
//! The error class and the HTTP status with fixed text, never the vendor's words
//! (which can quote the query or the token): drift's rule (`docs/cli/drift.md`,
//! "What a report prints"). A `401` or `403` is the token's, the tenant's
//! failure ([`ConnectorError::Authentication`]), never a refused query; unset
//! credentials are a setup error before anything is sent.
//!
//! # Least privilege
//!
//! An API token that can run Deep Visibility queries on the account and site of
//! the tenant (the role `opentide query` already needs), and nothing over rules,
//! threats or agents.
//!
//! Read-only: `FORBIDDEN` lists what this file must never name and
//! `tests/backtest_read_only.rs` holds it to that.

use std::sync::{Arc, LazyLock};
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_compile::backtest::Clock;
use opentide_compile::json::Object;

use super::extent::{Extent, Parts};
use super::kql::{cell_text, chunk_length, chunks};
pub use super::slots::Pace;
use super::slots::{SharedPaces, key_of};
use super::{
    Backtester, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Observation, Rows,
    RowsRequest, SourceEvents, SourceRequest,
};
use crate::answer::Answer;
use crate::connector::{BoxFuture, TenantContext, TimeWindow, utc_z};
use crate::error::ConnectorError;
use crate::retry::Attempt;
use crate::sentinel_one::{
    FIRST_POLL_DELAY, MAX_POLL_DELAY, PING_PATH, PLATFORM, QUERY_PATH, Setup, setup,
};
use crate::tenant::TenantLabel;

/// What this file's code must not contain: the names of the platform's write
/// endpoints, by endpoint and not by verb (a query is a `POST`). Read by
/// `tests/backtest_read_only.rs`; the strings inside this constant are not
/// checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // STAR rules (cloud detection): create, update, delete, and the alerts they raise.
    "cloud-detection",
    "RULES_PATH",
    "create_update_rule",
    "disable_rule",
    "delete_rule",
    // Threats and what is done to them or to agents.
    "api/v2.1/threats",
    "agents/actions",
    // Exclusions, restrictions and the firewall: tenant policy.
    "api/v2.1/exclusions",
    "api/v2.1/restrictions",
    "firewall-control",
];

/// Rows one answer holds at most: Deep Visibility's PowerQuery cap
/// (**unverified**; the vendor's own count, when given, is what finds a lower one).
pub const MAX_ROWS: u64 = 20_000;
/// [`MAX_ROWS`] as a length.
const MAX_LEN: usize = 20_000;
/// The longest span one query covers: the longest retention a tenant configures.
pub const MAX_SPAN: Duration = Duration::from_hours(24 * 365);
/// How long Deep Visibility keeps its data by default.
pub const DEFAULT_RETENTION: Duration = Duration::from_hours(24 * 14);
/// Jobs in flight at once for a tenant (**unverified**).
pub const CONCURRENCY: u32 = 2;
/// Requests in one [`PACE_WINDOW`] (**unverified**).
pub const PACED_REQUESTS: usize = 60;
/// The window [`PACED_REQUESTS`] are counted in.
pub const PACE_WINDOW: Duration = Duration::from_secs(60);
/// The longest a job is waited for: ten minutes, as the other backtesters'.
pub const MAX_JOB: Duration = Duration::from_secs(600);
/// How long the client waits for one exchange (a start or a poll, which answer
/// at once): [`Limits::request_timeout`], which the executor builds the tenant's
/// transport with ([`backtest_connection`](crate::backtest_connection)). No
/// request sets a timeout of its own: it could not lengthen the transport's
/// per-read limit.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(150);
/// The event's own time, as PowerQuery names it.
pub const EVENT_TIME: &str = "event.time";
/// The columns a count query may name its count, in order of preference.
pub const COUNT_COLUMNS: [&str; 2] = ["opentide_count", "count"];

/// The pace of the vendor's limits ([`PACED_REQUESTS`] in [`PACE_WINDOW`],
/// [`CONCURRENCY`] at once).
pub fn pace() -> Pace {
    Pace::new(PACED_REQUESTS, PACE_WINDOW, CONCURRENCY as usize)
}

/// The pace of one tenant, shared by every backtest of the process.
pub fn shared_pace(tenant: &TenantLabel) -> Arc<Pace> {
    static PACES: LazyLock<SharedPaces> = LazyLock::new(SharedPaces::default);
    PACES.of(tenant, pace)
}

/// The SentinelOne backtester: sends PowerQuery jobs to the tenant's console.
#[derive(Debug)]
pub struct SentinelOneBacktest {
    /// A pace of this backtester's own (a test's); `None` is the tenant's
    /// process-wide one ([`shared_pace`]).
    pace: Option<Arc<Pace>>,
}

impl Default for SentinelOneBacktest {
    fn default() -> Self {
        Self::new()
    }
}

impl SentinelOneBacktest {
    /// A backtester on each tenant's shared pace.
    pub const fn new() -> Self {
        Self { pace: None }
    }

    /// The same backtester on `pace` of its own.
    #[must_use]
    pub fn paced(mut self, pace: Pace) -> Self {
        self.pace = Some(Arc::new(pace));
        self
    }

    fn pace_of(&self, tenant: &TenantLabel) -> Arc<Pace> {
        self.pace.clone().unwrap_or_else(|| shared_pace(tenant))
    }

    // unproved(pending #5281)
    async fn read_rows(
        &self,
        cx: TenantContext<'_>,
        request: &RowsRequest,
    ) -> Result<Rows, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        if request.clock != Clock::Event {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                None,
                format!("SentinelOne is read on the event's own time only, on {tenant}"),
                None,
            ));
        }
        let text = request.text.trim();
        if text.is_empty() {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                None,
                format!("the backtest has no PowerQuery to send on {tenant}"),
                None,
            ));
        }
        let query = staged(text, &request.columns);
        let chunk = chunk_length(request.chunk_hint, Duration::ZERO, MAX_SPAN);
        let mut observations = Vec::new();
        let parts = chunks(request.span, chunk);
        let mut read = Parts::new(parts.len());
        for part in parts {
            // The rows the cap leaves, and one more to tell the cap from less.
            let left = MAX_LEN - observations.len();
            let done = self.job(cx, &query, part, left + 1).await?;
            // The cap is judged on the rows the answer held, before the clamp:
            // a row at the window's end is dropped below but fills the limit.
            let capped = done.rows.len() > left || done.capped();
            read.add(done.extent.and(Extent::of(false, capped)));
            let time = done.column(EVENT_TIME);
            let group: Vec<Option<usize>> =
                request.columns.iter().map(|c| done.column(c)).collect();
            for row in &done.rows {
                let at = time
                    .and_then(|index| row.get(index))
                    .and_then(event_time)
                    .ok_or_else(|| unreadable(&tenant))?;
                // The console's dates are inclusive: a row belongs to the
                // chunk that holds it, `[from, to)`.
                if at < part.start || at >= part.end {
                    continue;
                }
                observations.push(
                    Observation::new(at).with_group(
                        group
                            .iter()
                            .map(|index| cell_text(index.and_then(|index| row.get(index)))),
                    ),
                );
            }
            // More rows than `left` were answered, so the part above is cut.
            if observations.len() > MAX_LEN {
                observations.truncate(MAX_LEN);
                break;
            }
        }
        let extent = read.extent();
        Ok(Rows {
            observations,
            truncated: extent.truncated(),
            partial: extent.partial(),
            // The API documents no run time.
            run_time: None,
        })
    }

    /// One job over `span` asking for at most `limit` rows, to its end.
    async fn job(
        &self,
        cx: TenantContext<'_>,
        text: &str,
        span: TimeWindow,
        limit: usize,
    ) -> Result<Done, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let setup = setup(cx)?;
        let pace = self.pace_of(&cx.tenant.label);
        let _slot = tokio::select! {
            slot = pace.slots.acquire() => slot.map_err(|_| ConnectorError::Cancelled)?,
            () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
        };
        let started = pace.pacer.clock().now();
        let body = start_body(&setup, text, span, limit);
        let bytes = serde_json::to_vec(&body).map_err(|_| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: tenant.clone(),
            message: "the backtest's request cannot be written".into(),
        })?;
        let start = Call {
            url: format!("{}{QUERY_PATH}", setup.url),
            body: Some(bytes),
            poll: false,
        };
        let mut delay = FIRST_POLL_DELAY;
        let mut answered = self.exchange(cx, &pace, &setup, &start).await?;
        loop {
            let data = match answered {
                Exchanged::Cut => return Ok(Done::cut()),
                Exchanged::Answer(data) => data,
            };
            match data.status.as_str() {
                "FINISHED" => return Ok(Done::of(data)),
                "FAILED" | "FAILED_CLIENT" => {
                    return Err(ConnectorError::refused(
                        PLATFORM,
                        &tenant,
                        None,
                        format!("SentinelOne could not run the backtest's PowerQuery on {tenant}"),
                        None,
                    ));
                }
                "TIMED_OUT" => return Ok(Done::cut()),
                "CANCELLED" => {
                    let mut done = Done::of(data);
                    done.extent = done.extent.and(Extent::of(true, false));
                    return Ok(done);
                }
                _ => {}
            }
            let Some(id) = data.query_id else {
                return Err(ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    None,
                    format!("SentinelOne returned no query id for the backtest on {tenant}"),
                    None,
                ));
            };
            if pace.pacer.clock().now().saturating_sub(started) >= MAX_JOB {
                return Ok(Done::cut());
            }
            pace.pacer.clock().sleep(delay, cx.cancel).await?;
            delay = (delay * 2).min(MAX_POLL_DELAY);
            let poll = Call {
                url: format!(
                    "{}{PING_PATH}?{}",
                    setup.url,
                    url::form_urlencoded::Serializer::new(String::new())
                        .extend_pairs([("queryId", id.as_str())])
                        .finish()
                ),
                body: None,
                poll: true,
            };
            answered = self.exchange(cx, &pace, &setup, &poll).await?;
        }
    }

    /// One call, with its resends under the pacer, read.
    async fn exchange(
        &self,
        cx: TenantContext<'_>,
        pace: &Pace,
        setup: &Setup,
        call: &Call,
    ) -> Result<Exchanged, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let last = std::sync::atomic::AtomicU16::new(0);
        // The transport's own resend would not pass the pacer and would send a
        // start twice: the loop is ours.
        let sent = cx
            .tenant
            .http
            .retry
            .wait_out(pace.pacer.clock(), cx.cancel, || async {
                match self.send_once(cx, pace, setup, call).await? {
                    Sent::Done(done) => Ok::<_, ConnectorError>(Attempt::Done(done)),
                    Sent::Limited(status, retry_after) => {
                        last.store(status, std::sync::atomic::Ordering::Relaxed);
                        Ok(Attempt::RateLimited(retry_after))
                    }
                }
            })
            .await?;
        let answer = match sent {
            Some(Fetched::Answer(answer)) => answer,
            Some(Fetched::Cut) => return Ok(Exchanged::Cut),
            None => {
                return Err(failure(
                    last.load(std::sync::atomic::Ordering::Relaxed),
                    &tenant,
                ));
            }
        };
        answer
            .json()
            .as_ref()
            .and_then(parse)
            .map(Exchanged::Answer)
            .ok_or_else(|| {
                ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    Some(answer.status),
                    format!(
                        "SentinelOne answered the backtest's PowerQuery on {tenant} with no result"
                    ),
                    None,
                )
            })
    }

    /// One send: a place in the window, the request, and what the status makes
    /// of it.
    async fn send_once(
        &self,
        cx: TenantContext<'_>,
        pace: &Pace,
        setup: &Setup,
        call: &Call,
    ) -> Result<Sent, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        pace.pacer.wait(key_of(&tenant), cx.cancel).await?;
        let mut builder = cx
            .http
            .request(
                if call.poll {
                    crate::transport::Method::GET
                } else {
                    crate::transport::Method::POST
                },
                &call.url,
            )
            .header("Accept", "application/json")
            .secret_header(
                "Authorization",
                format!("ApiToken {}", setup.token.expose()),
            )
            .header("Content-Type", "application/json");
        if let Some(body) = &call.body {
            builder = builder.body(body.clone());
        }
        let mut request = builder.build().map_err(|error| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: tenant.clone(),
            message: error.describe(),
        })?;
        // Never the transport's own resend: it would not pass the pacer.
        request.set_idempotent(false);
        let credentials = crate::answer::Credentials::of(&request);
        let started = std::time::Instant::now();
        let response = match cx.http.send(request, cx.cancel).await {
            Ok(response) => response,
            Err(ConnectorError::Timeout { .. }) => return Ok(Sent::Done(Fetched::Cut)),
            Err(error) => return Err(error),
        };
        let header = |name: &str| {
            response
                .headers()
                .get(name)
                .and_then(|value| value.to_str().ok())
                .map(str::to_owned)
        };
        let (retry_after, content_type) = (header("retry-after"), header("content-type"));
        let status = response.status().as_u16();
        let body = match cx.http.bytes(response, cx.cancel).await {
            Ok(body) => body,
            Err(ConnectorError::Timeout { .. }) => return Ok(Sent::Done(Fetched::Cut)),
            Err(error) => return Err(error),
        };
        match status {
            200 => Ok(Sent::Done(Fetched::Answer(Answer::new(
                status,
                content_type,
                body,
                started.elapsed(),
                &credentials,
            )))),
            // The token, never the query.
            401 | 403 => Err(ConnectorError::authentication(
                PLATFORM,
                &tenant,
                Some(status),
                format!("SentinelOne refused the API token on {tenant} (HTTP {status})"),
            )),
            // The server's own limit: nothing more will come.
            504 => Ok(Sent::Done(Fetched::Cut)),
            429 => Ok(Sent::Limited(status, retry_after)),
            // A poll may be asked again; a start may have started a job.
            408 | 502 | 503 if call.poll => Ok(Sent::Limited(status, retry_after)),
            status => Err(failure(status, &tenant)),
        }
    }
}

/// One call to the console.
struct Call {
    url: String,
    body: Option<Vec<u8>>,
    /// A poll (`GET`), not a start.
    poll: bool,
}

/// What one call came to: an answer, or the server's own limit.
enum Fetched {
    Answer(Answer),
    Cut,
}

/// What one send came to.
enum Sent {
    Done(Fetched),
    /// Refused for a rate or a gateway: the status and its `Retry-After`.
    Limited(u16, Option<String>),
}

/// A call, read.
enum Exchanged {
    Answer(Data),
    Cut,
}

/// A job's end: its columns and rows, and whether they are a lower bound.
struct Done {
    columns: Vec<String>,
    rows: Vec<Vec<Json>>,
    extent: Extent,
    /// The matches the console says there are, when it does.
    total: Option<u64>,
}

impl Done {
    /// The end of a job the server's limit cut: no rows, a lower bound.
    fn cut() -> Self {
        Self {
            columns: Vec::new(),
            rows: Vec::new(),
            extent: Extent::cut(),
            total: None,
        }
    }

    /// The end of a finished job. Whether its rows hit a cap is the caller's to
    /// judge ([`Done::capped`]): only an answer of rows can be capped.
    fn of(data: Data) -> Self {
        Self {
            columns: data.columns,
            rows: data.rows,
            extent: Extent::whole(),
            total: data.total,
        }
    }

    /// Whether the rows of a finished job are the console's cap, not all the
    /// matches. When the answer states the matches (`data.matchCount`,
    /// **unverified**), more than the rows read is a cap, and equal to them is
    /// not, even at [`MAX_ROWS`]; with no count to compare, a job that holds
    /// [`MAX_ROWS`] rows may have stopped there, so it is a cap.
    fn capped(&self) -> bool {
        let held = u64::try_from(self.rows.len()).unwrap_or(u64::MAX);
        match self.total {
            Some(total) => total > held,
            None => held >= MAX_ROWS,
        }
    }

    /// The position of the column `name`.
    fn column(&self, name: &str) -> Option<usize> {
        self.columns.iter().position(|column| column == name)
    }
}

/// A PowerQuery answer's `data`.
#[derive(Debug, Default, PartialEq)]
struct Data {
    /// `data.status`, upper-cased.
    status: String,
    query_id: Option<String>,
    columns: Vec<String>,
    rows: Vec<Vec<Json>>,
    /// The matches the vendor says there are (`data.matchCount`), if it does.
    total: Option<u64>,
}

/// What a PowerQuery answer holds; `None` when there is no `data` object, or a
/// row of it is not a list of cells (a row never goes missing silently).
fn parse(answer: &Json) -> Option<Data> {
    let data = answer
        .get("data")
        .filter(|data| matches!(data, Json::Object(_)))?;
    let status = data
        .get("status")
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_uppercase();
    let query_id = data
        .get("queryId")
        .filter(|id| id.is_filled())
        .map(Json::to_text)
        .filter(|id| !id.is_empty());
    let columns = match data.get("columns") {
        Some(Json::Array(columns)) => columns
            .iter()
            .map(|column| {
                column
                    .get("name")
                    .or_else(|| column.get("title"))
                    .and_then(Json::as_str)
                    .map_or_else(|| Json::to_text(column), str::to_owned)
            })
            .collect(),
        _ => Vec::new(),
    };
    let rows = match data.get("data") {
        Some(Json::Array(rows)) => rows
            .iter()
            .map(|row| match row {
                Json::Array(cells) => Some(cells.clone()),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?,
        _ => Vec::new(),
    };
    let total = data.get("matchCount").and_then(Json::as_u64);
    Some(Data {
        status,
        query_id,
        columns,
        rows,
        total,
    })
}

/// A field name PowerQuery reads bare: letters, digits, `_` and `.`.
fn plain(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
}

/// The rule's `text` with the stage that names the event's time and the alert
/// model's columns, when every name is plain; else the text as it is.
///
/// The text is edited as text, whatever the engine's parser makes of it (06b: the
/// plan is always an estimate); the one edit is a stage appended
/// after everything the rule says. So a rule that ends in its own `| columns` or
/// `| group` hides `event.time` and every row is refused (never counted wrong),
/// and a `| limit N` of the rule's own is the rule's semantics: it caps its
/// matches, and the result reflects it.
fn staged(text: &str, columns: &[String]) -> String {
    if !columns.iter().all(|column| plain(column)) {
        return text.to_owned();
    }
    let mut stage = format!("{text}\n| columns {EVENT_TIME}");
    for column in columns {
        if column != EVENT_TIME {
            stage.push_str(", ");
            stage.push_str(column);
        }
    }
    stage
}

/// The start of a job: the query, the window, the row limit and the scope.
fn start_body(setup: &Setup, text: &str, span: TimeWindow, limit: usize) -> Json {
    let mut body = Object::new();
    body.insert("query".into(), Json::Str(text.to_owned()));
    body.insert("fromDate".into(), Json::Str(utc_z(span.start)));
    body.insert("toDate".into(), Json::Str(utc_z(span.end)));
    body.insert(
        "limit".into(),
        Json::Int(i64::try_from(limit).unwrap_or(i64::MAX)),
    );
    body.insert(
        "accountIds".into(),
        Json::Array(vec![Json::Str(setup.account_id.clone())]),
    );
    if let Some(site) = &setup.site_id {
        body.insert("siteIds".into(), Json::Array(vec![Json::Str(site.clone())]));
    }
    Json::Object(body)
}

/// An event's time: epoch milliseconds, or ISO 8601.
fn event_time(cell: &Json) -> Option<Timestamp> {
    match cell {
        Json::Str(text) => text.parse().ok().or_else(|| {
            text.bytes()
                .all(|byte| byte.is_ascii_digit())
                .then(|| text.parse::<i64>().ok())
                .flatten()
                .and_then(|ms| Timestamp::from_millisecond(ms).ok())
        }),
        number => number
            .as_i64()
            .and_then(|ms| Timestamp::from_millisecond(ms).ok()),
    }
}

/// What a call that did not answer `200` and was not handled says: the class and
/// the status, fixed text. A 5xx, a 408 or a 429 still there after the resends
/// says nothing about the query; any other status is a refusal of it.
fn failure(status: u16, tenant: &str) -> ConnectorError {
    if crate::error::is_inconclusive(status) {
        ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("SentinelOne answered HTTP {status} to the backtest's PowerQuery on {tenant}"),
            None,
        )
    } else {
        ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("SentinelOne refused the backtest's PowerQuery with HTTP {status} on {tenant}"),
            None,
        )
    }
}

/// What a row without a readable time, or an answer without a readable count,
/// says.
fn unreadable(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!(
            "SentinelOne answered the backtest's PowerQuery on {tenant} with a row that cannot be read"
        ),
        None,
    )
}

impl Backtester for SentinelOneBacktest {
    fn limits(&self) -> Limits {
        Limits {
            max_span: MAX_SPAN,
            max_rows: MAX_ROWS,
            native_chunk: None,
            concurrency: CONCURRENCY,
            per_minute: u32::try_from(PACED_REQUESTS).ok(),
            request_timeout: REQUEST_TIMEOUT,
        }
    }

    fn retention<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _now: Timestamp,
        _sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(async { Ok(Some(DEFAULT_RETENTION)) })
    }

    fn rows<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a RowsRequest,
    ) -> BoxFuture<'a, Result<Rows, ConnectorError>> {
        Box::pin(self.read_rows(cx, request))
    }

    fn bins<'a>(
        &'a self,
        cx: TenantContext<'a>,
        _request: &'a BinsRequest,
    ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
        let tenant = cx.tenant.label.tenant.clone();
        Box::pin(async move {
            Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                None,
                format!("SentinelOne is estimated from rows, never counted in bins, on {tenant}"),
                None,
            ))
        })
    }

    fn source_events<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a SourceRequest,
    ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.clone();
            let text = request.filter.count_query.trim();
            if text.is_empty() {
                // Cannot say, and never zero.
                return Err(ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    None,
                    format!("the backtest has no count of the rule's sources to send on {tenant}"),
                    None,
                ));
            }
            let mut events = 0_u64;
            let parts = chunks(request.span, MAX_SPAN);
            let mut read = Parts::new(parts.len());
            for part in parts {
                let done = self.job(cx, text, part, MAX_LEN + 1).await?;
                // A job cut or cancelled, or a cap, counts what it read.
                read.add(done.extent);
                if done.extent.truncated() && done.rows.is_empty() {
                    continue;
                }
                let column = COUNT_COLUMNS
                    .iter()
                    .find_map(|name| done.column(name))
                    .ok_or_else(|| unreadable(&tenant))?;
                for row in &done.rows {
                    let count = row
                        .get(column)
                        .and_then(Json::as_u64)
                        .ok_or_else(|| unreadable(&tenant))?;
                    events = events.saturating_add(count);
                }
            }
            Ok(SourceEvents {
                events,
                partial: read.extent().lower_bound(),
            })
        })
    }

    fn native<'a>(
        &'a self,
        cx: TenantContext<'a>,
        _request: &'a NativeRequest,
    ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
        let tenant = cx.tenant.label.tenant.clone();
        Box::pin(async move {
            Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                None,
                format!("SentinelOne has no native backtest to run on {tenant}"),
                None,
            ))
        })
    }
}

/// The one backtester of the platform: it holds no tenant, only a pace of its
/// own where a test sets one, so a `static` serves every connector.
pub static BACKTEST: SentinelOneBacktest = SentinelOneBacktest::new();
