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

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash as _, Hasher as _};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU16, Ordering};
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_compile::json::Object;
use opentide_core::LanguageId;
use serde::Deserialize;
use tokio::sync::Semaphore;

use super::{
    Backtester, Bin, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceRequest,
};
use crate::answer::Answer;
use crate::connector::{BoxFuture, TenantContext, TimeWindow};
use crate::entra;
use crate::error::ConnectorError;
use crate::pace::Pacer;
use crate::retry::Attempt;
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
/// How far before a span an event's own time may lie for it to have been
/// ingested inside it: the API's time filter is on `TimeGenerated`, so an
/// ingest-time span reads that much earlier. An event ingested later than
/// this after its own time is missing: a lower bound the planner notes (see
/// the module docs).
pub const INGEST_LAG: Duration = Duration::from_hours(24);
/// How much longer than the server's wait a request is held before it is
/// given up (`Prefer: wait` is the server's bound, the request's own timeout
/// is the client's, and must be the longer or the tenant's 120 s read timeout
/// cuts a long query).
pub const REQUEST_MARGIN: Duration = Duration::from_secs(30);
/// How far back the oldest record is looked for: the longest interactive
/// retention of a workspace (two years).
pub const RETENTION_LOOKBACK: Duration = Duration::from_hours(24 * 730);
/// The columns a count query may name its count: ours, then KQL's own
/// (`summarize count()` and `| count`).
const COUNT_COLUMNS: [&str; 3] = [COUNT, "count_", "Count"];

/// The column the row's time is read into.
const AT: &str = "opentide_at";
/// The column a bin's start is read into.
const BIN: &str = "opentide_bin";
/// The column a bin's count is read into.
const COUNT: &str = "opentide_count";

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

/// How fast a backtest may query: queries in flight, and requests per window.
#[derive(Debug)]
pub struct Pace {
    pacer: Pacer,
    slots: Semaphore,
}

impl Default for Pace {
    fn default() -> Self {
        Self::new(PACED_REQUESTS, PACE_WINDOW, CONCURRENCY as usize)
    }
}

impl Pace {
    /// `requests` per `window` and `slots` at once, on the system clock.
    pub fn new(requests: usize, window: Duration, slots: usize) -> Self {
        Self::on(Pacer::new(requests, window), slots)
    }

    /// `slots` at once and the requests of `pacer`.
    pub fn on(pacer: Pacer, slots: usize) -> Self {
        Self {
            pacer,
            slots: Semaphore::new(slots),
        }
    }
}

/// The Sentinel backtester: sends to the tenant's Log Analytics workspace.
#[derive(Debug)]
pub struct SentinelBacktest {
    tokens: Arc<TokenCache>,
    endpoints: Endpoints,
    pace: Pace,
    timeout: Duration,
}

impl Default for SentinelBacktest {
    fn default() -> Self {
        Self {
            tokens: Arc::default(),
            endpoints: Endpoints::default(),
            pace: Pace::default(),
            timeout: MAX_WAIT + REQUEST_MARGIN,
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

    /// The same backtester giving up on a request after `timeout`: by default
    /// the server's wait ([`MAX_WAIT`]) and [`REQUEST_MARGIN`].
    #[must_use]
    pub fn timeout(mut self, timeout: Duration) -> Self {
        self.timeout = timeout;
        self
    }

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
            observations: joined.observations(&tenant, &request.columns)?,
            truncated: joined.truncated,
            partial: joined.partial,
        })
    }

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
            bins: joined.bins(&tenant, &request.columns)?,
            truncated: joined.truncated,
            partial: joined.partial,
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
                format!("Log Analytics answered the backtest's query on {tenant} with no result"),
                None,
            ));
        };
        Ok(reply)
    }

    /// One send of the query: a slot and a place in the window, the token, the
    /// request, and what the status makes of it.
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
                ConnectorError::Authentication { .. } => ConnectorError::authentication(
                    PLATFORM,
                    &tenant,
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
            .header("Prefer", format!("wait={wait}"))
            .body(bytes.to_vec())
            .timeout(self.timeout)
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
    async fn table(
        &self,
        cx: TenantContext<'_>,
        clock: Clock,
        span: TimeWindow,
        chunk: Duration,
        build: impl Fn(TimeWindow) -> Option<String>,
    ) -> Result<Table, ConnectorError> {
        let mut joined = Table::default();
        for part in chunks(span, chunk) {
            let text = build(part).ok_or_else(|| unplaceable(&cx.tenant.label.tenant))?;
            let reply = self.query(cx, &text, Some(api_span(clock, part))).await?;
            let cut = reply.cut();
            let mut table = reply.into_table();
            joined.partial |= cut.partial;
            joined.truncated |= cut.truncated;
            if joined.columns.is_empty() {
                joined.columns = std::mem::take(&mut table.columns);
            }
            joined.rows.append(&mut table.rows);
            if joined.rows.len() >= MAX_LEN {
                joined.rows.truncate(MAX_LEN);
                joined.truncated = true;
                break;
            }
        }
        Ok(joined)
    }
}

/// The pacer's key for a tenant: a digest, so the pacer holds no name.
fn key_of(tenant: &str) -> u64 {
    let mut hasher = DefaultHasher::new();
    tenant.hash(&mut hasher);
    hasher.finish()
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
            format!("Log Analytics refused the backtest's query with HTTP {status} on {tenant}"),
            None,
        )
    }
}

/// A name as KQL reads it: always `['...']` with `\` and `'` escaped, so that
/// a keyword (`by`, `on`, `type`) or a name in any script is as safe as any
/// other. The column in the answer is named by the plain name.
pub fn ident(name: &str) -> String {
    let escaped = name.replace('\\', "\\\\").replace('\'', "\\'");
    format!("['{escaped}']")
}

/// A duration as a KQL timespan: whole seconds as `<n>s`, else milliseconds.
pub fn timespan(length: Duration) -> String {
    if length.subsec_millis() == 0 && length.subsec_nanos() == 0 {
        format!("{}s", length.as_secs())
    } else {
        format!("{}ms", length.as_millis())
    }
}

/// The rule's `text` without its trailing space and semicolons, ready for a
/// pipe.
fn open(text: &str) -> &str {
    text.trim().trim_end_matches(';').trim_end()
}

/// The clock's expression.
fn clock_expr(clock: Clock) -> &'static str {
    match clock {
        Clock::Event => "TimeGenerated",
        Clock::Ingest => "ingestion_time()",
    }
}

/// Where the source of the rule's query ends, read off the syntax tree of
/// `text` (`opentide_kql::inspect::syntax_tree`): the end of the source of the
/// last query statement, so the first top-level `|` of that statement follows
/// it. `None` when the text does not parse or holds no query: no insertion
/// point is guessed.
fn source_end(text: &str) -> Option<usize> {
    let root = opentide_kql::inspect::syntax_tree(text)?;
    let query = root
        .children()
        .filter(|node| node.kind() == opentide_kql::SyntaxKind::QUERY)
        .last()?;
    let expression = query
        .children()
        .find(|node| node.kind() == opentide_kql::SyntaxKind::TABULAR_EXPRESSION)?;
    let source = expression
        .children()
        .find(|node| node.kind() == opentide_kql::SyntaxKind::TABULAR_SOURCE)?;
    Some(usize::from(source.text_range().end()))
}

/// `text` read on `clock` over `span`: every record whose time is in
/// `[span.start, span.end)`, as `opentide_at`.
///
/// On the event clock the column is added after the rule's own operators. On
/// the ingest clock it is added right after the rule's source, before any of
/// them: `ingestion_time()` is the record's, which an operator that rebuilds
/// the row (`project`, `summarize`) does not keep, so after one it would drop
/// every row with no error. A rule that then projects `opentide_at` away is
/// refused by the tenant, loudly.
fn read(text: &str, clock: Clock, span: TimeWindow) -> Option<String> {
    let text = open(text);
    let filter = format!(
        "| extend {AT} = {}\n| where {AT} >= datetime({}) and {AT} < datetime({})",
        clock_expr(clock),
        serialize_iso(span.start),
        serialize_iso(span.end),
    );
    match clock {
        Clock::Event => Some(format!("{text}\n{filter}")),
        Clock::Ingest => {
            let (head, tail) = text.split_at_checked(source_end(text)?)?;
            let (head, tail) = (head.trim_end(), tail.trim());
            Some(if tail.is_empty() {
                format!("{head}\n{filter}")
            } else {
                format!("{head}\n{filter}\n{tail}")
            })
        }
    }
}

/// What a rule whose query the ingest clock cannot be placed in says: it does
/// not parse, or holds no query.
fn unplaceable(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        format!(
            "the backtest cannot place the ingestion-time filter in the rule's query on {tenant}: it does not parse or holds no query"
        ),
        None,
    )
}

/// The row query for `request`'s text on `clock` over `span`; `None` when
/// the ingest clock cannot be placed in the text.
pub fn rows_text(request: &RowsRequest, clock: Clock, span: TimeWindow) -> Option<String> {
    let mut text = read(&request.text, clock, span)?;
    text.push_str(&format!("\n| project {AT}"));
    for column in &request.columns {
        text.push_str(", ");
        text.push_str(&ident(column));
    }
    Some(text)
}

/// The count query for `request`'s text on `clock` over `span`; `None` as
/// [`rows_text`].
pub fn bins_text(request: &BinsRequest, clock: Clock, span: TimeWindow) -> Option<String> {
    let mut text = read(&request.text, clock, span)?;
    text.push_str(&format!(
        "\n| summarize {COUNT} = count() by {BIN} = bin({AT}, {})",
        timespan(request.bin)
    ));
    for column in &request.columns {
        text.push_str(", ");
        text.push_str(&ident(column));
    }
    Some(text)
}

/// The span a query for `span` on `clock` sends as the API's `timespan`: the
/// span, and for an ingest clock [`INGEST_LAG`] before it.
fn api_span(clock: Clock, span: TimeWindow) -> TimeWindow {
    match clock {
        Clock::Event => span,
        Clock::Ingest => TimeWindow {
            start: span
                .start
                .checked_sub(jiff::SignedDuration::try_from(INGEST_LAG).unwrap_or_default())
                .unwrap_or(span.start),
            end: span.end,
        },
    }
}

/// `span` cut at the multiples of `length` since the epoch: the parts, in
/// order, each inside it. A `length` of zero is one part; a span that is empty
/// is one part too (the query answers nothing).
pub fn chunks(span: TimeWindow, length: Duration) -> Vec<TimeWindow> {
    let step = i128::from(i64::try_from(length.as_secs()).unwrap_or(i64::MAX)) * 1_000_000_000;
    let start = span.start.as_nanosecond();
    let end = span.end.as_nanosecond();
    if step == 0 || end <= start {
        return vec![span];
    }
    let mut parts = Vec::new();
    let mut from = start;
    while from < end {
        let next = (from.div_euclid(step) + 1) * step;
        let to = next.min(end);
        let (Ok(a), Ok(b)) = (
            Timestamp::from_nanosecond(from),
            Timestamp::from_nanosecond(to),
        ) else {
            break;
        };
        parts.push(TimeWindow { start: a, end: b });
        from = to;
    }
    parts
}

/// The length of one chunk of a request: its hint, else [`MAX_SPAN`], rounded
/// down to a multiple of `unit` (one bin; zero for none) and never below it.
pub fn chunk_length(hint: Option<Duration>, unit: Duration) -> Duration {
    let length = hint.unwrap_or(MAX_SPAN).min(MAX_SPAN);
    let unit_secs = unit.as_secs();
    if unit_secs == 0 {
        return length;
    }
    let whole = length.as_secs() / unit_secs * unit_secs;
    Duration::from_secs(whole.max(unit_secs))
}

/// What Log Analytics answers a query with a `200`.
#[derive(Default, Deserialize)]
struct Reply {
    /// Set when the result is partial.
    #[serde(default)]
    error: Option<Json>,
    #[serde(default)]
    tables: Vec<Json>,
    /// The server's own limit cut the query (a `504`, or the request's
    /// timeout): no table at all, and the count is a lower bound.
    #[serde(skip)]
    gateway_cut: bool,
}

/// Whether and why an answer is cut short.
struct Cut {
    /// The answer carries an `error` beside its tables.
    partial: bool,
    /// The rows are a lower bound by a limit: the query's time ran out, or the
    /// response was too large (`error.code` or one of `error.details[].code`).
    truncated: bool,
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

/// The first table's columns and rows.
#[derive(Default)]
struct Table {
    columns: Vec<String>,
    rows: Vec<Vec<Json>>,
    truncated: bool,
    partial: bool,
}

impl Reply {
    /// The answer of a query the server's limit cut before it answered.
    fn cut_short() -> Self {
        Self {
            gateway_cut: true,
            ..Self::default()
        }
    }

    fn cut(&self) -> Cut {
        let error = self.error.as_ref().filter(|error| !error.is_null());
        Cut {
            partial: error.is_some(),
            truncated: self.gateway_cut
                || error.is_some_and(|error| error_codes(error).iter().any(|c| limits_rows(c))),
        }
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
        Table {
            columns,
            rows,
            ..Table::default()
        }
    }
}

impl Table {
    /// The position of the column `name`.
    fn column(&self, name: &str) -> Option<usize> {
        self.columns.iter().position(|column| column == name)
    }
}

/// A cell as text: a string as it is, `null` as nothing, any other value as
/// JSON.
fn cell_text(cell: Option<&Json>) -> String {
    match cell {
        None | Some(Json::Null) => String::new(),
        Some(Json::Str(text)) => text.clone(),
        Some(other) => Json::to_text(other),
    }
}

/// A cell as an instant.
fn cell_time(cell: Option<&Json>) -> Option<Timestamp> {
    cell?.as_str()?.parse().ok()
}

/// What a row without a readable time says.
fn unreadable(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        format!(
            "Log Analytics answered the backtest's query on {tenant} with a row that has no readable time"
        ),
        None,
    )
}

impl Table {
    fn observations(
        &self,
        tenant: &str,
        columns: &[String],
    ) -> Result<Vec<super::Observation>, ConnectorError> {
        let at = self.column(AT);
        let group: Vec<Option<usize>> = columns.iter().map(|name| self.column(name)).collect();
        self.rows
            .iter()
            .map(|row| {
                let when = cell_time(at.and_then(|index| row.get(index)))
                    .ok_or_else(|| unreadable(tenant))?;
                Ok(super::Observation::new(when).with_group(
                    group
                        .iter()
                        .map(|index| cell_text(index.and_then(|index| row.get(index)))),
                ))
            })
            .collect()
    }

    fn bins(&self, tenant: &str, columns: &[String]) -> Result<Vec<Bin>, ConnectorError> {
        let start = self.column(BIN);
        let count = self.column(COUNT);
        let group: Vec<Option<usize>> = columns.iter().map(|name| self.column(name)).collect();
        self.rows
            .iter()
            .map(|row| {
                let at = cell_time(start.and_then(|index| row.get(index)))
                    .ok_or_else(|| unreadable(tenant))?;
                let count = count
                    .and_then(|index| row.get(index))
                    .and_then(Json::as_u64)
                    .ok_or_else(|| unreadable(tenant))?;
                Ok(Bin {
                    start: at,
                    count,
                    group: group
                        .iter()
                        .map(|index| cell_text(index.and_then(|index| row.get(index))))
                        .collect(),
                })
            })
            .collect()
    }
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

/// The events of a count answer: the sum of its count column, one number or
/// one per source. The column is [`COUNT`], else KQL's own (`count_`,
/// `Count`), else the only column there is; a group column of integers is
/// never added in. An answer with no such column, or a cell that is not a
/// count, is refused.
fn events_of(table: &Table, tenant: &str) -> Result<u64, ConnectorError> {
    let column = COUNT_COLUMNS
        .iter()
        .find_map(|name| table.column(name))
        .or_else(|| (table.columns.len() == 1).then_some(0))
        .ok_or_else(|| unreadable(tenant))?;
    table.rows.iter().try_fold(0_u64, |sum, row| {
        let count = row
            .get(column)
            .and_then(Json::as_u64)
            .ok_or_else(|| unreadable(tenant))?;
        Ok(sum.saturating_add(count))
    })
}

impl Backtester for SentinelBacktest {
    fn limits(&self) -> Limits {
        Limits {
            max_span: MAX_SPAN,
            max_rows: MAX_ROWS,
            native_chunk: None,
            concurrency: CONCURRENCY,
            per_minute: u32::try_from(PACED_REQUESTS as u64 * 60 / PACE_WINDOW.as_secs()).ok(),
        }
    }

    fn retention<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(async move {
            let now = Timestamp::now();
            let reply = self.query(cx, OLDEST, Some(retention_span(now))).await?;
            // A partial or cut answer holds the oldest record of the tables
            // that finished: a shorter retention, and a silent clip. It is
            // "cannot say" instead.
            let cut = reply.cut();
            if cut.partial || cut.truncated {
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
            let partial = reply.cut().partial;
            let table = reply.into_table();
            let events = events_of(&table, &tenant)?;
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

    fn window(from: &str, to: &str) -> TimeWindow {
        TimeWindow {
            start: at(from),
            end: at(to),
        }
    }

    #[test]
    fn a_name_is_always_bracket_quoted() {
        assert_eq!(ident("Account"), "['Account']");
        assert_eq!(ident("by"), "['by']");
        assert_eq!(ident("type"), "['type']");
        assert_eq!(ident("on"), "['on']");
        assert_eq!(ident(""), "['']");
        assert_eq!(ident("Événements"), "['Événements']");
        assert_eq!(ident("it's"), "['it\\'s']");
        assert_eq!(ident("a\\b"), "['a\\\\b']");
    }

    #[test]
    fn a_timespan_is_whole_seconds_or_milliseconds() {
        assert_eq!(timespan(Duration::from_secs(300)), "300s");
        assert_eq!(timespan(Duration::from_secs(1)), "1s");
        assert_eq!(timespan(Duration::from_millis(1500)), "1500ms");
        assert_eq!(timespan(Duration::from_nanos(1_000_000_001)), "1000ms");
    }

    #[test]
    fn a_span_is_cut_at_multiples_of_the_chunk() {
        let day = Duration::from_hours(24);
        let parts = chunks(window("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z"), day);
        assert_eq!(
            parts,
            [
                window("2026-12-01T10:00:00Z", "2026-12-02T00:00:00Z"),
                window("2026-12-02T00:00:00Z", "2026-12-03T00:00:00Z"),
                window("2026-12-03T00:00:00Z", "2026-12-03T10:00:00Z"),
            ]
        );
    }

    #[test]
    fn a_span_that_ends_on_an_edge_has_no_empty_part() {
        let day = Duration::from_hours(24);
        assert_eq!(
            chunks(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"), day),
            [window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z")]
        );
        // one second over an edge is a part of one second
        assert_eq!(
            chunks(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:01Z"), day),
            [
                window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
                window("2026-12-02T00:00:00Z", "2026-12-02T00:00:01Z"),
            ]
        );
    }

    #[test]
    fn a_zero_chunk_or_an_empty_span_is_one_part() {
        let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
        assert_eq!(chunks(span, Duration::ZERO), [span]);
        let empty = window("2026-12-01T10:00:00Z", "2026-12-01T10:00:00Z");
        assert_eq!(chunks(empty, Duration::from_hours(1)), [empty]);
        let backwards = window("2026-12-01T11:00:00Z", "2026-12-01T10:00:00Z");
        assert_eq!(chunks(backwards, Duration::from_hours(1)), [backwards]);
    }

    #[test]
    fn a_chunk_is_a_whole_number_of_bins_and_at_least_one() {
        let bin = Duration::from_mins(5);
        assert_eq!(
            chunk_length(Some(Duration::from_mins(7)), bin),
            Duration::from_mins(5)
        );
        assert_eq!(
            chunk_length(Some(Duration::from_mins(10)), bin),
            Duration::from_mins(10)
        );
        assert_eq!(
            chunk_length(Some(Duration::from_mins(4)), bin),
            Duration::from_mins(5)
        );
        assert_eq!(
            chunk_length(Some(Duration::from_mins(7)), Duration::ZERO),
            Duration::from_mins(7)
        );
        assert_eq!(chunk_length(None, Duration::ZERO), MAX_SPAN);
        assert_eq!(
            chunk_length(Some(Duration::from_hours(24 * 90)), Duration::ZERO),
            MAX_SPAN
        );
        assert_eq!(
            chunk_length(None, Duration::from_hours(7)),
            Duration::from_hours(24 * 30 / 7 * 7)
        );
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

    #[test]
    fn an_ingest_clock_reads_a_day_earlier_and_an_event_clock_the_span() {
        let span = window("2026-12-01T10:00:00Z", "2026-12-01T10:01:00Z");
        assert_eq!(api_span(Clock::Event, span), span);
        assert_eq!(
            api_span(Clock::Ingest, span),
            window("2026-11-30T10:00:00Z", "2026-12-01T10:01:00Z")
        );
    }

    #[test]
    fn the_pacer_key_is_a_stable_digest_of_the_tenant() {
        assert_eq!(key_of("soc"), key_of("soc"));
        assert_ne!(key_of("soc"), key_of("soc-2"));
    }

    fn counted(columns: &[&str], rows: Vec<Vec<Json>>) -> Table {
        Table {
            columns: columns.iter().map(|name| (*name).to_owned()).collect(),
            rows,
            ..Table::default()
        }
    }

    #[test]
    fn a_count_is_the_count_column_by_name_never_an_integer_group_column() {
        // `EventID` is an integer too: only `count_` is summed
        let t = counted(
            &["EventID", "count_"],
            vec![
                vec![Json::Int(4625), Json::Int(7)],
                vec![Json::Int(4624), Json::Int(3)],
            ],
        );
        assert_eq!(events_of(&t, "soc").unwrap(), 10);
        // our alias wins over KQL's
        let both = counted(
            &["count_", "opentide_count"],
            vec![vec![Json::Int(100), Json::Int(2)]],
        );
        assert_eq!(events_of(&both, "soc").unwrap(), 2);
        let capital = counted(&["Count"], vec![vec![Json::Int(5)]]);
        assert_eq!(events_of(&capital, "soc").unwrap(), 5);
    }

    #[test]
    fn the_only_column_is_the_count_whatever_it_is_called() {
        let t = counted(&["Events"], vec![vec![Json::Int(2)], vec![Json::UInt(3)]]);
        assert_eq!(events_of(&t, "soc").unwrap(), 5);
        assert_eq!(
            events_of(&counted(&["Events"], Vec::new()), "soc").unwrap(),
            0
        );
    }

    #[test]
    fn a_count_that_cannot_be_read_is_refused_not_guessed() {
        // two columns, none of them a count column
        let two = counted(&["a", "b"], vec![vec![Json::Int(1), Json::Int(2)]]);
        assert!(events_of(&two, "soc").is_err());
        // no column at all
        assert!(events_of(&counted(&[], Vec::new()), "soc").is_err());
        // a count that is a string, a float, negative or missing
        for cell in [
            Json::Str("7".into()),
            Json::Float(9.5),
            Json::Int(-4),
            Json::Null,
        ] {
            let t = counted(&["count_"], vec![vec![cell.clone()]]);
            assert!(events_of(&t, "soc").is_err(), "{cell:?}");
        }
        let short = counted(&["a", "count_"], vec![vec![Json::Int(1)]]);
        assert!(events_of(&short, "soc").is_err());
    }

    #[test]
    fn a_count_saturates_instead_of_wrapping() {
        let t = counted(
            &["count_"],
            vec![vec![Json::UInt(u64::MAX)], vec![Json::Int(1)]],
        );
        assert_eq!(events_of(&t, "soc").unwrap(), u64::MAX);
    }

    #[test]
    fn a_cell_is_text_null_is_empty_and_a_number_is_json() {
        assert_eq!(cell_text(None), "");
        assert_eq!(cell_text(Some(&Json::Null)), "");
        assert_eq!(cell_text(Some(&Json::Str("é".into()))), "é");
        assert_eq!(cell_text(Some(&Json::Int(42))), "42");
        assert_eq!(cell_text(Some(&Json::Bool(true))), "true");
    }

    #[test]
    fn a_time_cell_is_an_instant_or_nothing() {
        assert_eq!(
            cell_time(Some(&Json::Str("2026-12-01T10:00:00Z".into()))),
            Some(at("2026-12-01T10:00:00Z"))
        );
        assert_eq!(cell_time(Some(&Json::Str("yesterday".into()))), None);
        assert_eq!(cell_time(Some(&Json::Int(5))), None);
        assert_eq!(cell_time(None), None);
    }

    fn reply(error: Option<&str>) -> Reply {
        Reply {
            error: error.map(|text| serde_json::from_str(text).unwrap()),
            tables: Vec::new(),
            gateway_cut: false,
        }
    }

    #[test]
    fn an_error_beside_the_tables_is_partial_and_only_a_limit_code_truncates() {
        let none = reply(None).cut();
        assert!(!none.partial && !none.truncated);
        let null = reply(Some("null")).cut();
        assert!(!null.partial && !null.truncated);
        // the words of the message mean nothing: only the codes do
        let part = reply(Some(
            r#"{"code":"PartialError","message":"timeout exceeded timed out","details":[{"code":"EngineError"}]}"#,
        ))
        .cut();
        assert!(part.partial && !part.truncated);
        for text in [
            r#"{"code":"QueryExecutionTimeoutError"}"#,
            r#"{"code":"PartialError","details":[{"code":"EngineError"},{"code":"TimeoutError"}]}"#,
            r#"{"code":"PartialError","details":[{"code":"ResponseSizeError"}]}"#,
            r#"{"code":"PartialError","innererror":{"code":"RESPONSESIZEERROR"}}"#,
        ] {
            let cut = reply(Some(text)).cut();
            assert!(cut.partial && cut.truncated, "{text}");
        }
    }

    #[test]
    fn a_query_the_server_cut_has_no_tables_and_is_truncated_not_partial() {
        let cut = Reply::cut_short().cut();
        assert!(cut.truncated && !cut.partial);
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
    fn observations_and_bins_read_by_column_name_not_position() {
        let t = Table {
            columns: vec!["b".into(), AT.into(), "a".into(), BIN.into(), COUNT.into()],
            rows: vec![vec![
                Json::Str("B".into()),
                Json::Str("2026-12-01T10:00:00Z".into()),
                Json::Str("A".into()),
                Json::Str("2026-12-01T10:05:00Z".into()),
                Json::Int(3),
            ]],
            ..Table::default()
        };
        let group = ["a".to_owned(), "b".to_owned(), "missing".to_owned()];
        let observed = t.observations("soc", &group).unwrap();
        assert_eq!(observed.len(), 1);
        assert_eq!(observed[0].at, at("2026-12-01T10:00:00Z"));
        assert_eq!(observed[0].group, ["A", "B", ""]);
        let binned = t.bins("soc", &group).unwrap();
        assert_eq!(binned[0].start, at("2026-12-01T10:05:00Z"));
        assert_eq!(binned[0].count, 3);
        assert_eq!(binned[0].group, ["A", "B", ""]);
    }

    #[test]
    fn a_bin_without_a_count_is_refused() {
        let t = Table {
            columns: vec![BIN.into(), COUNT.into()],
            rows: vec![vec![
                Json::Str("2026-12-01T10:05:00Z".into()),
                Json::Str("3".into()),
            ]],
            ..Table::default()
        };
        assert!(t.bins("soc", &[]).is_err());
    }

    /// The text of `text` up to the end of its source, or `None`.
    fn source_of(text: &str) -> Option<String> {
        source_end(text).map(|end| text.split_at(end).0.to_owned())
    }

    #[test]
    fn the_source_ends_where_the_tree_says_it_does() {
        assert_eq!(source_of("T | where x").as_deref(), Some("T"));
        assert_eq!(source_of("T").as_deref(), Some("T"));
        assert_eq!(
            source_of("union A, B | where x").as_deref(),
            Some("union A, B")
        );
        // multi-byte text before the pipe is cut on a boundary
        assert_eq!(
            source_of("['Événements'] | where x").as_deref(),
            Some("['Événements']")
        );
    }

    #[test]
    fn what_a_hand_written_scanner_could_misread_the_tree_reads_right() {
        // a pipe in a verbatim string, with a doubled quote
        assert_eq!(
            source_of("print @'a|b' | take 1").as_deref(),
            Some("print @'a|b'")
        );
        assert_eq!(
            source_of("print @'a''|b' | take 1").as_deref(),
            Some("print @'a''|b'")
        );
        // a `//` inside a string is not a comment
        assert_eq!(
            source_of("print 'http://x|y' | take 1").as_deref(),
            Some("print 'http://x|y'")
        );
        // a `let` with a pipe before the last statement
        assert_eq!(
            source_of("let x = A | take 1;\nlet y = B | take 2;\nT | where x").as_deref(),
            Some("let x = A | take 1;\nlet y = B | take 2;\nT")
        );
        // a union with a parenthesised leg that has its own pipe
        assert_eq!(
            source_of("union A, (B | where x) | take 1").as_deref(),
            Some("union A, (B | where x)")
        );
        // a materialize
        assert_eq!(
            source_of("materialize(T | where x) | take 1").as_deref(),
            Some("materialize(T | where x)")
        );
        // a comment with a pipe, before the pipe of the operators
        assert!(
            source_of("T // a | b\n| where x")
                .is_some_and(|source| source.starts_with('T') && !source.contains("where"))
        );
        // a pipe inside brackets, in an operator's string
        assert_eq!(
            source_of("T | where Bag[\"a|b\"] == 1").as_deref(),
            Some("T")
        );
    }

    #[test]
    fn a_text_that_does_not_parse_or_holds_no_query_has_no_source() {
        for text in [
            "",
            "   ",
            "// only a comment",
            "let x = 1;",
            "T | where (",
            "T | | where x",
            "| where x",
        ] {
            assert_eq!(source_end(text), None, "{text:?}");
        }
    }

    #[test]
    fn the_ingest_clock_is_not_placed_in_a_text_it_cannot_read() {
        let span = window("2026-12-01T10:00:00Z", "2026-12-01T10:01:00Z");
        assert_eq!(read("T | where (", Clock::Ingest, span), None);
        assert_eq!(read("", Clock::Ingest, span), None);
        // the event clock appends and needs no tree: it is the tenant's to refuse
        assert!(read("T | where (", Clock::Event, span).is_some());
    }

    #[test]
    fn an_ingest_clock_filters_right_after_the_source_before_a_projection() {
        let span = window("2026-12-01T10:00:00Z", "2026-12-01T10:01:00Z");
        assert_eq!(
            read("T | project A, B | where A == 1;", Clock::Ingest, span).unwrap(),
            "T\n| extend opentide_at = ingestion_time()\n\
             | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:01:00.000Z)\n\
             | project A, B | where A == 1"
        );
        // no operator at all: the filter ends the query
        assert_eq!(
            read("T", Clock::Ingest, span).unwrap(),
            "T\n| extend opentide_at = ingestion_time()\n\
             | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:01:00.000Z)"
        );
        // the event clock is added after the rule's own operators
        assert_eq!(
            read("T | project A", Clock::Event, span).unwrap(),
            "T | project A\n| extend opentide_at = TimeGenerated\n\
             | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:01:00.000Z)"
        );
    }

    #[test]
    fn the_retention_is_looked_for_in_two_years_up_to_now() {
        let now = at("2026-12-13T00:00:00Z");
        let span = retention_span(now);
        assert_eq!(span.end, now);
        assert_eq!(span.start, at("2024-12-13T00:00:00Z"));
    }
}
