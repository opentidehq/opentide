//! Microsoft Sentinel's backtester (`specs/backtest.md`, Platforms; RFC 0023
//! section 5.3 and A.1; issue #3649): Log Analytics queries over the replayed
//! span, never a rule read or written.
//!
//! One query over the whole span for a row-wise rule (the rows, or the count
//! per bin of `every`), one per run for an aggregating rule (the executor sends
//! each run's span as a request of its own), and the count of the source's
//! events for data presence. The rule's text is the one deploy sends the tenant
//! (`RuleQuery::text_for`, the planner's concern); this file only wraps it.
//!
//! # What a request sends
//!
//! The query text, then the clock and the span:
//!
//! ```text
//! <rule text>
//! | extend opentide_at = TimeGenerated
//! | where opentide_at >= datetime(<from>) and opentide_at < datetime(<to>)
//! | project opentide_at, ['<column>'], ...      // the alert model's columns
//! ```
//!
//! and, for bins, `| summarize opentide_count = count() by opentide_bin =
//! bin(opentide_at, <every>), ['<column>'], ...` in place of the `project`.
//! Names are always bracket-quoted. A span longer than the request's
//! `chunk_hint` (else [`MAX_SPAN`]) is sent as several queries cut at
//! multiples of the chunk (a multiple of `every` for bins, so no bin is
//! split), and their answers are joined.
//!
//! **Ingest clock** (Sentinel NRT rules, `ingestion_time()`). The column and
//! the filter go right after the rule's source, before its operators, because
//! `ingestion_time()` is the record's own and an operator that rebuilds the
//! row (`project`, `summarize`) does not keep it: after one, every row would
//! be dropped with no error. A rule that then drops `opentide_at` itself is
//! refused by the tenant (a `400`), which is an error, not a silent zero.
//!
//! The place is read off the syntax tree (`opentide_kql::inspect::syntax_tree`):
//! the end of the source of the rule's last query statement. A text that does
//! not parse, or holds no query, is refused (fixed text) and nothing is sent:
//! no insertion point is guessed.
//!
//! # Lower bounds the notes carry
//!
//! The API's own time filter is on `TimeGenerated`, so an ingest-time span is
//! sent [`INGEST_LAG`] (a day) earlier; an NRT event ingested more than that
//! after its own time is not seen, and the count of such a rule is a lower
//! bound by that much (`specs/backtest.md`, the built-in 5 minute delay and
//! NRT's 2 minutes are **(unverified)**, issue 04a). The planner puts that in
//! the result's notes.
//!
//! # Completeness
//!
//! An answer of [`MAX_ROWS`] records is `truncated` (the API's cap: a query
//! that reaches it cannot be told from one that was cut). So is a query the
//! server's own limit cut: a `504`, the request's own timeout, or a partial
//! answer whose `error.code` or one of its `error.details[].code` names a
//! timeout or a response too large (the codes are **unverified** against a
//! recorded answer). Any `error` beside the tables is `partial`
//! (`LogsQueryPartialResult`). Rows read before the cut are kept, and the
//! chunks after are still read. [`Backtester::retention`] of a partial or cut
//! answer is `None`, never a shorter age that would clip the span.
//!
//! A request waits on the server up to [`MAX_WAIT`] (`Prefer: wait`) and is
//! given up after [`REQUEST_MARGIN`] more, so the tenant's shorter read
//! timeout never cuts a long query.
//!
//! # Pace
//!
//! [`Pace`]: five queries at a time and 200 requests in 30 seconds, per
//! tenant, below the vendor's limits and shared with production. Every send
//! takes a slot (waiting on it ends with the run's cancellation) and a place
//! in the window: a resend after a `429`, a `502`, a `503`, a `408` (the
//! connector's retry policy for the tenant, `Retry-After` honoured) and the
//! one after a `401` and a new token included. A `504` is not sent again: a
//! ten-minute query would run again. One still failing is
//! [`ConnectorError::Inconclusive`].
//!
//! # What a failure says
//!
//! The error class and the HTTP status with fixed text, never the vendor's
//! message (which can quote the query or a credential): drift's rule
//! (`docs/cli/drift.md`, "What a report prints").
//!
//! # Not used
//!
//! The analytics-rule API of the workspace, the portal's results simulation
//! (RFC question 10) and the asynchronous (`respond-async`) query: a query
//! waits on the server at most [`MAX_WAIT`] (`Prefer: wait`), the API's own
//! bound.
//!
//! Read-only: `FORBIDDEN` lists what this file must never name and
//! `tests/backtest_read_only.rs` holds it to that.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU16, Ordering};
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_compile::json::Object;
use opentide_core::LanguageId;
use serde::Deserialize;

use super::extent::{Extent, Parts};
use super::kql::{self, Table, api_span, cell_time, chunks, open};
use super::slots::key_of;
use super::{
    Backtester, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceRequest,
};
use crate::answer::Answer;
use crate::connector::{BoxFuture, TenantContext, TimeWindow};
use crate::entra;
use crate::error::ConnectorError;
use crate::retry::Attempt;
use crate::run_time::{self, Total};
use crate::segment::seg;
use crate::sentinel::{CREDENTIALS, LOGS_ENDPOINT, LOGS_SCOPE, PLATFORM, serialize_iso};
use crate::token::TokenCache;

/// What this file's code must not contain: the names of the platform's write
/// endpoints. Read by `tests/backtest_read_only.rs`; the strings inside this
/// constant are not checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // ARM `alertRules`: a backtest sends the rule's query text itself and never reads or writes the rule.
    "alertRules",
    // The management plane's provider: rules, incidents, bookmarks, everything under it.
    "Microsoft.SecurityInsights",
    // Incident and bookmark writes.
    "incidents",
    "bookmarks",
    // Azure Resource Manager itself: no write path, no token for it.
    "management.azure.com",
    "ARM_ENDPOINT",
    "ARM_SCOPE",
    "ALERT_RULES_API_VERSION",
];

/// Records one answer holds at most (the Log Analytics API's cap).
pub const MAX_ROWS: u64 = 500_000;
/// [`MAX_ROWS`] as a length.
const MAX_LEN: usize = 500_000;
/// The longest a query is held on the server (`Prefer: wait`), which is also
/// the API's own limit.
pub const MAX_WAIT: Duration = Duration::from_secs(600);
/// The longest span one query covers when the request suggests no chunk.
pub const MAX_SPAN: Duration = Duration::from_hours(24 * 30);
/// Queries in flight at once, below the vendor's 5 per user.
pub const CONCURRENCY: u32 = 5;
/// Requests in one [`PACE_WINDOW`], the vendor's 200.
pub const PACED_REQUESTS: usize = 200;
/// The window the vendor's 200 requests are counted in.
pub const PACE_WINDOW: Duration = Duration::from_secs(30);
pub use super::kql::INGEST_LAG;
/// How much longer than the server's wait the client waits for an answer
/// (`Prefer: wait` is the server's bound): [`MAX_WAIT`] and this is
/// [`Limits::request_timeout`], which the executor builds the tenant's
/// transport with ([`backtest_connection`](crate::backtest_connection)). No
/// request sets a timeout of its own: it could not lengthen the transport's
/// per-read limit, and a long query would be cut there.
pub const REQUEST_MARGIN: Duration = Duration::from_secs(30);
/// How far back the oldest record is looked for: the longest interactive
/// retention of a workspace (two years).
pub const RETENTION_LOOKBACK: Duration = Duration::from_hours(24 * 730);

/// The event clock's column.
const EVENT_COLUMN: &str = "TimeGenerated";

/// Which timestamp a span is on: the table's `TimeGenerated`, or when the
/// platform ingested the record (near-real-time rules).
pub use opentide_compile::backtest::Clock;

/// The addresses a backtest sends to: the vendor's, or a stand-in's in tests.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Endpoints {
    /// Entra ID's authority, the token's issuer.
    pub login: String,
    /// The Log Analytics API's base, up to and including `/v1`.
    pub logs: String,
}

impl Default for Endpoints {
    fn default() -> Self {
        Self {
            login: entra::LOGIN_ENDPOINT.to_owned(),
            logs: LOGS_ENDPOINT.to_owned(),
        }
    }
}

pub use super::slots::Pace;

/// The pace of the vendor's limits ([`PACED_REQUESTS`] in [`PACE_WINDOW`],
/// [`CONCURRENCY`] at once).
pub fn pace() -> Pace {
    Pace::new(PACED_REQUESTS, PACE_WINDOW, CONCURRENCY as usize)
}

/// The Sentinel backtester: sends to the tenant's Log Analytics workspace.
#[derive(Debug)]
pub struct SentinelBacktest {
    tokens: Arc<TokenCache>,
    endpoints: Endpoints,
    pace: Pace,
}

impl Default for SentinelBacktest {
    fn default() -> Self {
        Self {
            tokens: Arc::default(),
            endpoints: Endpoints::default(),
            pace: pace(),
        }
    }
}

impl SentinelBacktest {
    /// A backtester whose tokens are kept in `tokens`, at the vendor's
    /// addresses and pace.
    pub fn new(tokens: Arc<TokenCache>) -> Self {
        Self {
            tokens,
            ..Self::default()
        }
    }

    /// The same backtester sending to `endpoints` (a stand-in tenant).
    #[must_use]
    pub fn at(mut self, endpoints: Endpoints) -> Self {
        self.endpoints = endpoints;
        self
    }

    /// The same backtester on `pace`.
    #[must_use]
    pub fn paced(mut self, pace: Pace) -> Self {
        self.pace = pace;
        self
    }

    // unproved(pending #5281)
    async fn read_rows(
        &self,
        cx: TenantContext<'_>,
        request: &RowsRequest,
    ) -> Result<Rows, ConnectorError> {
        let clock = request.clock;
        let chunk = chunk_length(request.chunk_hint, Duration::ZERO);
        let tenant = cx.tenant.label.tenant.clone();
        let joined = self
            .table(cx, clock, request.span, chunk, |part| {
                rows_text(request, clock, part)
            })
            .await?;
        Ok(Rows {
            observations: joined
                .table
                .observations(&request.columns)
                .map_err(|_| unreadable(&tenant))?,
            truncated: joined.extent.truncated(),
            partial: joined.extent.partial(),
            run_time: joined.run_time.get(),
        })
    }

    // unproved(pending #5281)
    async fn read_bins(
        &self,
        cx: TenantContext<'_>,
        request: &BinsRequest,
    ) -> Result<Bins, ConnectorError> {
        let clock = request.clock;
        let chunk = chunk_length(request.chunk_hint, request.bin);
        let tenant = cx.tenant.label.tenant.clone();
        let joined = self
            .table(cx, clock, request.span, chunk, |part| {
                bins_text(request, clock, part)
            })
            .await?;
        Ok(Bins {
            bins: joined
                .table
                .bins(&request.columns)
                .map_err(|_| unreadable(&tenant))?,
            truncated: joined.extent.truncated(),
            partial: joined.extent.partial(),
            run_time: joined.run_time.get(),
        })
    }

    /// One query on the tenant's workspace over `span`, answered.
    async fn query(
        &self,
        cx: TenantContext<'_>,
        text: &str,
        span: Option<TimeWindow>,
    ) -> Result<Reply, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        for key in [CREDENTIALS.tenant_id, CREDENTIALS.client_id] {
            cx.tenant.secret(key)?;
        }
        entra::source(cx, CREDENTIALS)?;
        let workspace = cx.tenant.secret("workspace_id")?.expose().to_owned();
        let mut body = Object::new();
        body.insert("query".into(), Json::Str(text.to_owned()));
        if let Some(span) = span {
            body.insert(
                "timespan".into(),
                Json::Str(format!(
                    "{}/{}",
                    serialize_iso(span.start),
                    serialize_iso(span.end)
                )),
            );
        }
        body.insert("workspaces".into(), Json::Null);
        let bytes = serde_json::to_vec(&Json::Object(body)).map_err(|_| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: tenant.clone(),
            message: "the backtest's request cannot be written".into(),
        })?;
        let url = format!(
            "{}/workspaces/{}/query",
            self.endpoints.logs.trim_end_matches('/'),
            seg(&cx.tenant.label, &workspace)?
        );
        let refreshed = AtomicBool::new(false);
        let last = AtomicU16::new(0);
        // The connector's own retry would send a 504 again (a ten-minute
        // query, again) and would not pass the pacer: the loop is ours, and
        // each send takes a slot and a place in the window.
        let fetched = cx
            .tenant
            .http
            .retry
            .wait_out(self.pace.pacer.clock(), cx.cancel, || async {
                loop {
                    match self.send_once(cx, &url, &bytes).await? {
                        Sent::Done(fetched) => return Ok(Attempt::Done(fetched)),
                        Sent::Limited(status, retry_after) => {
                            last.store(status, Ordering::Relaxed);
                            return Ok(Attempt::RateLimited(retry_after));
                        }
                        // One new token and one resend, through the pacer.
                        Sent::Unauthorized if !refreshed.swap(true, Ordering::Relaxed) => {
                            self.tokens.forget(&cx.tenant.label, LOGS_SCOPE);
                        }
                        Sent::Unauthorized => {
                            return Err(ConnectorError::Authentication {
                                platform: PLATFORM.into(),
                                tenant: tenant.clone(),
                                message: format!(
                                    "Log Analytics refused the token for {tenant} with HTTP 401"
                                ),
                                detail: None,
                                status: Some(401),
                            });
                        }
                    }
                }
            })
            .await?;
        let answer = match fetched {
            Some(Fetched::Answer(answer)) => answer,
            Some(Fetched::Cut) => return Ok(Reply::cut_short()),
            None => return Err(failure(last.load(Ordering::Relaxed), &tenant)),
        };
        if answer.status != 200 {
            return Err(failure(answer.status, &tenant));
        }
        let Some(reply) = answer.read::<Reply>() else {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                Some(answer.status),
                format!("Log Analytics answered the backtest's query on {tenant} with no result"),
                None,
            ));
        };
        Ok(reply)
    }

    /// One send of the query: a slot and a place in the window, the token, the
    /// request, and what the status makes of it.
    // unproved(pending #5281)
    async fn send_once(
        &self,
        cx: TenantContext<'_>,
        url: &str,
        bytes: &[u8],
    ) -> Result<Sent, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let wait = MAX_WAIT.as_secs();
        let _slot = tokio::select! {
            slot = self.pace.slots.acquire() => slot.map_err(|_| ConnectorError::Cancelled)?,
            () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
        };
        self.pace.pacer.wait(key_of(&tenant), cx.cancel).await?;
        let token = self
            .tokens
            .token(&cx.tenant.label, LOGS_SCOPE, || {
                entra::sign_in_at(cx, &self.endpoints.login, CREDENTIALS, LOGS_SCOPE)
            })
            .await
            // Entra's own words (its error and description) never reach a
            // result: the class, with fixed text.
            .map_err(|error| match error {
                ConnectorError::Authentication { status, .. } => ConnectorError::authentication(
                    PLATFORM,
                    &tenant,
                    status,
                    format!("Entra ID refused the backtest's credentials for {tenant}"),
                ),
                other => other,
            })?;
        let request = cx
            .http
            .request(crate::transport::Method::POST, url)
            .header("Accept", "application/json")
            .secret_header("Authorization", format!("Bearer {}", token.expose()))
            .header("Content-Type", "application/json")
            // The statistics hold how long the query ran.
            .header("Prefer", format!("wait={wait}, include-statistics=true"))
            .body(bytes.to_vec())
            .build()
            .map_err(|error| ConnectorError::Setup {
                platform: PLATFORM.into(),
                tenant: tenant.clone(),
                message: error.describe(),
            })?;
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
        Ok(match status {
            401 => Sent::Unauthorized,
            // The server's own limit: the rows so far are all there will be.
            504 => Sent::Done(Fetched::Cut),
            408 | 429 | 502 | 503 => Sent::Limited(status, retry_after),
            _ => Sent::Done(Fetched::Answer(Answer::new(
                status,
                content_type,
                body,
                started.elapsed(),
                &credentials,
            ))),
        })
    }

    /// The first table of the answer to each chunk of `span`, joined: the
    /// query of a chunk is `build(chunk)`. Stops once [`MAX_ROWS`] are held.
    // unproved(pending #5281)
    async fn table(
        &self,
        cx: TenantContext<'_>,
        clock: Clock,
        span: TimeWindow,
        chunk: Duration,
        build: impl Fn(TimeWindow) -> Option<String>,
    ) -> Result<Joined, ConnectorError> {
        let mut table = Table::default();
        let parts = chunks(span, chunk);
        let mut read = Parts::new(parts.len());
        let mut run_time = Total::new();
        for part in parts {
            let text = build(part).ok_or_else(|| unplaceable(&cx.tenant.label.tenant))?;
            let reply = self.query(cx, &text, Some(api_span(clock, part))).await?;
            let extent = reply.extent();
            run_time.add(run_time::sentinel(reply.statistics.as_ref()));
            let mut answered = reply.into_table();
            if table.columns.is_empty() {
                table.columns = std::mem::take(&mut answered.columns);
            }
            table.rows.append(&mut answered.rows);
            if table.rows.len() >= MAX_LEN {
                table.rows.truncate(MAX_LEN);
                read.add(extent.and(Extent::cut()));
                break;
            }
            read.add(extent);
        }
        Ok(Joined {
            table,
            extent: read.extent(),
            run_time,
        })
    }
}

/// The first tables of a span's chunks, joined, and whether the rows are a
/// lower bound.
struct Joined {
    table: Table,
    extent: Extent,
    run_time: Total,
}

/// What one query came to: an answer, or the server's own limit (a `504`, or
/// the request's timeout), which cuts the chunk short.
enum Fetched {
    Answer(Answer),
    Cut,
}

/// What one send of a query came to.
enum Sent {
    /// An answer, or the server's limit.
    Done(Fetched),
    /// Refused for a rate or a gateway: the status and its `Retry-After`.
    Limited(u16, Option<String>),
    /// The token was refused.
    Unauthorized,
}

/// What a query that did not answer `200` says: the class and the status,
/// fixed text. A `401` or a `403` is a refused credential (the identity cannot
/// read the workspace), as the other platforms read it; any other refusal is
/// a query Log Analytics will not run.
fn failure(status: u16, tenant: &str) -> ConnectorError {
    if matches!(status, 401 | 403) {
        ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(status),
            format!("Log Analytics refused the credentials for {tenant} with HTTP {status}"),
        )
    } else if crate::error::is_inconclusive(status) {
        ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Log Analytics answered HTTP {status} to the backtest's query on {tenant}"),
            None,
        )
    } else {
        ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("Log Analytics refused the backtest's query with HTTP {status} on {tenant}"),
            None,
        )
    }
}

/// What a rule whose query the ingest clock cannot be placed in says: it does
/// not parse, or holds no query.
fn unplaceable(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!(
            "the backtest cannot place the ingestion-time filter in the rule's query on {tenant}: it does not parse or holds no query"
        ),
        None,
    )
}

/// The row query for `request`'s text on `clock` over `span`; `None` when
/// the ingest clock cannot be placed in the text.
pub fn rows_text(request: &RowsRequest, clock: Clock, span: TimeWindow) -> Option<String> {
    kql::rows_text(request, EVENT_COLUMN, clock, span)
}

/// The count query for `request`'s text on `clock` over `span`; `None` as
/// [`rows_text`].
pub fn bins_text(request: &BinsRequest, clock: Clock, span: TimeWindow) -> Option<String> {
    kql::bins_text(request, EVENT_COLUMN, clock, span)
}

/// The length of one chunk of a request: its hint, else [`MAX_SPAN`], rounded
/// down to a multiple of `unit` (one bin; zero for none) and never below it.
pub fn chunk_length(hint: Option<Duration>, unit: Duration) -> Duration {
    kql::chunk_length(hint, unit, MAX_SPAN)
}

/// What Log Analytics answers a query with a `200`.
#[derive(Default, Deserialize)]
struct Reply {
    /// Set when the result is partial.
    #[serde(default)]
    error: Option<Json>,
    #[serde(default)]
    tables: Vec<Json>,
    #[serde(default)]
    statistics: Option<Json>,
    /// The server's own limit cut the query (a `504`, or the request's
    /// timeout): no table at all, and the count is a lower bound.
    #[serde(skip)]
    gateway_cut: bool,
}

/// The codes of a partial answer's `error`: its own, those of `details` and of
/// `innererror`, lower-cased.
fn error_codes(error: &Json) -> Vec<String> {
    let mut codes = Vec::new();
    let mut take = |value: Option<&Json>| {
        if let Some(code) = value.and_then(Json::as_str) {
            codes.push(code.to_lowercase());
        }
    };
    take(error.get("code"));
    take(error.get("innererror").and_then(|inner| inner.get("code")));
    if let Some(Json::Array(details)) = error.get("details") {
        for detail in details {
            take(detail.get("code"));
        }
    }
    codes
}

/// Whether a code of a partial answer says a limit cut the rows (the query's
/// time, or the response's size).
fn limits_rows(code: &str) -> bool {
    code.contains("timeout") || code.contains("responsesize")
}

impl Reply {
    /// The answer of a query the server's limit cut before it answered.
    fn cut_short() -> Self {
        Self {
            gateway_cut: true,
            ..Self::default()
        }
    }

    /// `partial` when the answer carries an `error` beside its tables;
    /// `truncated` when the rows are a lower bound by a limit: the query's time
    /// ran out, or the response was too large (`error.code` or one of
    /// `error.details[].code`).
    fn extent(&self) -> Extent {
        let error = self.error.as_ref().filter(|error| !error.is_null());
        Extent::of(
            !crate::completeness::error_beside_rows(error).is_complete(),
            self.gateway_cut
                || error.is_some_and(|error| error_codes(error).iter().any(|c| limits_rows(c))),
        )
    }

    fn into_table(self) -> Table {
        let Some(table) = self.tables.into_iter().next() else {
            return Table::default();
        };
        let columns = match table.get("columns") {
            Some(Json::Array(columns)) => columns
                .iter()
                .map(|column| {
                    column
                        .get("name")
                        .and_then(Json::as_str)
                        .unwrap_or_default()
                        .to_owned()
                })
                .collect(),
            _ => Vec::new(),
        };
        let rows = match table.get("rows") {
            Some(Json::Array(rows)) => rows
                .iter()
                .filter_map(|row| match row {
                    Json::Array(cells) => Some(cells.clone()),
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        };
        Table { columns, rows }
    }
}

/// What a row without a readable time says.
fn unreadable(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!(
            "Log Analytics answered the backtest's query on {tenant} with a row that has no readable time"
        ),
        None,
    )
}

/// The span the oldest record is looked for in: [`RETENTION_LOOKBACK`] up to
/// `now`.
pub fn retention_span(now: Timestamp) -> TimeWindow {
    TimeWindow {
        start: now
            .checked_sub(jiff::SignedDuration::try_from(RETENTION_LOOKBACK).unwrap_or_default())
            .unwrap_or(now),
        end: now,
    }
}

/// The age of the oldest record, `now - oldest`, never negative.
pub fn age(oldest: Timestamp, now: Timestamp) -> Duration {
    Duration::try_from(now.duration_since(oldest)).unwrap_or_default()
}

/// The query for the oldest record of the workspace.
const OLDEST: &str =
    "union withsource=opentide_table *\n| summarize opentide_oldest = min(TimeGenerated)";

impl Backtester for SentinelBacktest {
    fn limits(&self) -> Limits {
        Limits {
            max_span: MAX_SPAN,
            max_rows: MAX_ROWS,
            native_chunk: None,
            concurrency: CONCURRENCY,
            per_minute: u32::try_from(PACED_REQUESTS as u64 * 60 / PACE_WINDOW.as_secs()).ok(),
            request_timeout: MAX_WAIT + REQUEST_MARGIN,
        }
    }

    fn retention<'a>(
        &'a self,
        cx: TenantContext<'a>,
        now: Timestamp,
        _sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(async move {
            let reply = self.query(cx, OLDEST, Some(retention_span(now))).await?;
            // A partial or cut answer holds the oldest record of the tables
            // that finished: a shorter retention, and a silent clip. It is
            // "cannot say" instead.
            if reply.extent().lower_bound() {
                return Ok(None);
            }
            let table = reply.into_table();
            let tenant = &cx.tenant.label.tenant;
            let Some(row) = table.rows.first() else {
                return Ok(None);
            };
            let cell = table
                .column("opentide_oldest")
                .and_then(|index| row.get(index));
            match cell {
                None | Some(Json::Null) => Ok(None),
                Some(_) => cell_time(cell)
                    .map(|oldest| Some(age(oldest, now)))
                    .ok_or_else(|| unreadable(tenant)),
            }
        })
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
        request: &'a BinsRequest,
    ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
        Box::pin(self.read_bins(cx, request))
    }

    fn source_events<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a SourceRequest,
    ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.clone();
            if request.language != LanguageId::Kql || request.filter.count_query.trim().is_empty() {
                return Err(ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    None,
                    format!("the backtest has no KQL count query for the sources on {tenant}"),
                    None,
                ));
            }
            let text = open(&request.filter.count_query);
            let reply = self.query(cx, text, Some(request.span)).await?;
            if reply.gateway_cut {
                return Ok(SourceEvents {
                    events: 0,
                    partial: true,
                });
            }
            let partial = reply.extent().lower_bound();
            let table = reply.into_table();
            let events = kql::count_of(&table).map_err(|_| unreadable(&tenant))?;
            Ok(SourceEvents { events, partial })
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
                format!("Sentinel has no native backtest to run on {tenant}"),
                None,
            ))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    #[test]
    fn the_age_is_never_negative() {
        let now = at("2026-12-13T00:00:00Z");
        assert_eq!(
            age(at("2026-12-12T00:00:00Z"), now),
            Duration::from_hours(24)
        );
        assert_eq!(age(now, now), Duration::ZERO);
        assert_eq!(age(at("2026-12-14T00:00:00Z"), now), Duration::ZERO);
    }

    fn reply(error: Option<&str>) -> Reply {
        Reply {
            error: error.map(|text| serde_json::from_str(text).unwrap()),
            tables: Vec::new(),
            statistics: None,
            gateway_cut: false,
        }
    }

    #[test]
    fn an_error_beside_the_tables_is_partial_and_only_a_limit_code_truncates() {
        let none = reply(None).extent();
        assert!(!none.partial() && !none.truncated());
        let null = reply(Some("null")).extent();
        assert!(!null.partial() && !null.truncated());
        // the words of the message mean nothing: only the codes do
        let part = reply(Some(
            r#"{"code":"PartialError","message":"timeout exceeded timed out","details":[{"code":"EngineError"}]}"#,
        ))
        .extent();
        assert!(part.partial() && !part.truncated());
        for text in [
            r#"{"code":"QueryExecutionTimeoutError"}"#,
            r#"{"code":"PartialError","details":[{"code":"EngineError"},{"code":"TimeoutError"}]}"#,
            r#"{"code":"PartialError","details":[{"code":"ResponseSizeError"}]}"#,
            r#"{"code":"PartialError","innererror":{"code":"RESPONSESIZEERROR"}}"#,
        ] {
            let cut = reply(Some(text)).extent();
            assert!(cut.partial() && cut.truncated(), "{text}");
        }
    }

    #[test]
    fn a_query_the_server_cut_has_no_tables_and_is_truncated_not_partial() {
        let cut = Reply::cut_short().extent();
        assert!(cut.truncated() && !cut.partial());
        assert!(Reply::cut_short().into_table().rows.is_empty());
    }

    #[test]
    fn only_the_first_table_is_read_and_a_row_that_is_not_a_list_is_not_a_row() {
        let answer: Reply = serde_json::from_str(
            r#"{"tables":[
                {"columns":[{"name":"a"},{"name":"b"}],"rows":[[1,2],"x",[3,4]]},
                {"columns":[{"name":"z"}],"rows":[[9]]}
            ]}"#,
        )
        .unwrap();
        let table = answer.into_table();
        assert_eq!(table.columns, ["a", "b"]);
        assert_eq!(
            table.rows,
            [
                vec![Json::Int(1), Json::Int(2)],
                vec![Json::Int(3), Json::Int(4)]
            ]
        );
        assert_eq!(table.column("b"), Some(1));
        assert_eq!(table.column("z"), None);
        let none: Reply = serde_json::from_str("{}").unwrap();
        assert!(none.into_table().rows.is_empty());
    }

    #[test]
    fn a_failure_is_the_class_and_status_with_fixed_text() {
        assert_eq!(
            failure(429, "soc").to_string(),
            "Log Analytics answered HTTP 429 to the backtest's query on soc"
        );
        assert!(matches!(
            failure(408, "soc"),
            ConnectorError::Inconclusive { status: 408, .. }
        ));
        assert!(matches!(
            failure(599, "soc"),
            ConnectorError::Inconclusive { status: 599, .. }
        ));
        assert!(matches!(
            failure(404, "soc"),
            ConnectorError::Refused { .. }
        ));
        assert!(matches!(
            failure(400, "soc"),
            ConnectorError::Refused { .. }
        ));
        assert!(matches!(
            failure(499, "soc"),
            ConnectorError::Refused { .. }
        ));
        assert_eq!(
            failure(404, "soc").to_string(),
            "Log Analytics refused the backtest's query with HTTP 404 on soc"
        );
    }

    #[test]
    fn a_401_and_a_403_are_a_refused_credential_with_fixed_text() {
        for status in [401_u16, 403] {
            let error = failure(status, "soc");
            assert!(
                matches!(error, ConnectorError::Authentication { .. }),
                "{status}: {error:?}"
            );
            assert_eq!(
                error.to_string(),
                format!("Log Analytics refused the credentials for soc with HTTP {status}")
            );
        }
        // the statuses beside them are not
        for status in [400_u16, 402, 404, 405, 499] {
            assert!(
                matches!(failure(status, "soc"), ConnectorError::Refused { .. }),
                "{status}"
            );
        }
        for status in [408_u16, 429, 500, 502, 503, 504] {
            assert!(
                matches!(failure(status, "soc"), ConnectorError::Inconclusive { .. }),
                "{status}"
            );
        }
    }

    #[test]
    fn the_retention_is_looked_for_in_two_years_up_to_now() {
        let now = at("2026-12-13T00:00:00Z");
        let span = retention_span(now);
        assert_eq!(span.end, now);
        assert_eq!(span.start, at("2024-12-13T00:00:00Z"));
    }
}
