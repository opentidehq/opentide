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
//! | extend opentide_at = TimeGenerated        // NRT rules: ingestion_time()
//! | where opentide_at >= datetime(<from>) and opentide_at < datetime(<to>)
//! | project opentide_at, <the alert model's columns>
//! ```
//!
//! and, for bins, `| summarize opentide_count = count() by opentide_bin =
//! bin(opentide_at, <every>), <columns>` in place of the `project`. A span
//! longer than the request's `chunk_hint` (else [`MAX_SPAN`]) is sent as
//! several queries cut at multiples of the chunk (a multiple of `every` for
//! bins, so no bin is split), and their answers are joined.
//!
//! # Completeness
//!
//! An answer of [`MAX_ROWS`] records is `truncated` (the API's cap: a query
//! that reaches it cannot be told from one that was cut), and so is a partial
//! answer whose `error` says the query's time ran out. Any `error` beside the
//! tables is `partial` (`LogsQueryPartialResult`). Rows read before the cut are
//! kept.
//!
//! # Pace
//!
//! [`Pace`]: five queries at a time and 200 requests in 30 seconds, per
//! tenant, below the vendor's limits and shared with production. A `429` or a
//! gateway error is sent again by the connector's retry (`Retry-After`
//! honoured); one that is still failing is [`ConnectorError::Inconclusive`].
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
//! `tests/backtest_read_only.rs` holds it to that; `tests/backtest_sentinel.rs`
//! holds it to the longer list of the issue (the rest of the management plane).

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash as _, Hasher as _};
use std::sync::Arc;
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
use crate::connector::{BoxFuture, TenantContext, TimeWindow};
use crate::entra;
use crate::error::ConnectorError;
use crate::pace::Pacer;
use crate::segment::seg;
use crate::sentinel::{CREDENTIALS, LOGS_ENDPOINT, LOGS_SCOPE, PLATFORM, serialize_iso};
use crate::token::TokenCache;

/// What this file's code must not contain: the names of the platform's write
/// endpoints. Read by `tests/backtest_read_only.rs`; the strings inside this
/// constant are not checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // ARM `alertRules`: a backtest sends the rule's query text itself and never reads or writes the rule.
    "alertRules",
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
/// ingested inside it: the table's time filter is on `TimeGenerated`, so an
/// ingest-time span reads that much earlier.
pub const INGEST_LAG: Duration = Duration::from_hours(1);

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
#[derive(Debug, Default)]
pub struct SentinelBacktest {
    tokens: Arc<TokenCache>,
    endpoints: Endpoints,
    pace: Pace,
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

    /// [`Backtester::rows`] on `clock`: an NRT rule is read on
    /// [`Clock::Ingest`].
    ///
    /// # Errors
    ///
    /// The tenant's failure, as [`Backtester::rows`].
    pub async fn rows_on(
        &self,
        cx: TenantContext<'_>,
        clock: Clock,
        request: &RowsRequest,
    ) -> Result<Rows, ConnectorError> {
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

    /// [`Backtester::bins`] on `clock`.
    ///
    /// # Errors
    ///
    /// The tenant's failure, as [`Backtester::bins`].
    pub async fn bins_on(
        &self,
        cx: TenantContext<'_>,
        clock: Clock,
        request: &BinsRequest,
    ) -> Result<Bins, ConnectorError> {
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
        let wait = MAX_WAIT.as_secs();
        let _slot = self
            .pace
            .slots
            .acquire()
            .await
            .map_err(|_| ConnectorError::Cancelled)?;
        self.pace.pacer.wait(key_of(&tenant), cx.cancel).await?;
        let answer = self
            .tokens
            .send(
                cx,
                LOGS_SCOPE,
                || entra::sign_in_at(cx, &self.endpoints.login, CREDENTIALS, LOGS_SCOPE),
                |token| {
                    cx.http
                        .request(crate::transport::Method::POST, &url)
                        .header("Accept", "application/json")
                        .secret_header("Authorization", format!("Bearer {}", token.expose()))
                        .header("Content-Type", "application/json")
                        .header("Prefer", format!("wait={wait}"))
                        .body(bytes.clone())
                        // A query only reads: a 408, a 429 or a gateway's
                        // 502, 503 or 504 is sent again, `Retry-After`
                        // honoured (`crate::retry`).
                        .idempotent()
                },
                cx.cancel,
            )
            .await?;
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

    /// The first table of the answer to each chunk of `span`, joined: the
    /// query of a chunk is `build(chunk)`. Stops once [`MAX_ROWS`] are held.
    async fn table(
        &self,
        cx: TenantContext<'_>,
        clock: Clock,
        span: TimeWindow,
        chunk: Duration,
        build: impl Fn(TimeWindow) -> String,
    ) -> Result<Table, ConnectorError> {
        let mut joined = Table::default();
        for part in chunks(span, chunk) {
            let reply = self
                .query(cx, &build(part), Some(api_span(clock, part)))
                .await?;
            let cut = reply.cut();
            let mut table = reply.into_table();
            joined.partial |= cut.partial;
            joined.truncated |= cut.timed_out;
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

/// What a query that did not answer `200` says: the class and the status,
/// fixed text.
fn failure(status: u16, tenant: &str) -> ConnectorError {
    if crate::error::is_inconclusive(status) {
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

/// A name as KQL reads it: bare when it is one word of ASCII letters, digits
/// and underscores that does not start with a digit, else `['...']` with `\`
/// and `'` escaped (a column or table named in any script).
pub fn ident(name: &str) -> String {
    let mut chars = name.chars();
    let bare = chars
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && chars.all(|next| next.is_ascii_alphanumeric() || next == '_');
    if bare {
        name.to_owned()
    } else {
        let escaped = name.replace('\\', "\\\\").replace('\'', "\\'");
        format!("['{escaped}']")
    }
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

/// `text` read on `clock` over `span`: every record whose time is in
/// `[span.start, span.end)`, as `opentide_at`.
fn read(text: &str, clock: Clock, span: TimeWindow) -> String {
    format!(
        "{}\n| extend {AT} = {}\n| where {AT} >= datetime({}) and {AT} < datetime({})",
        open(text),
        clock_expr(clock),
        serialize_iso(span.start),
        serialize_iso(span.end),
    )
}

/// The row query for `request`'s text on `clock` over `span`.
pub fn rows_text(request: &RowsRequest, clock: Clock, span: TimeWindow) -> String {
    let mut text = read(&request.text, clock, span);
    text.push_str(&format!("\n| project {AT}"));
    for column in &request.columns {
        text.push_str(", ");
        text.push_str(&ident(column));
    }
    text
}

/// The count query for `request`'s text on `clock` over `span`.
pub fn bins_text(request: &BinsRequest, clock: Clock, span: TimeWindow) -> String {
    let mut text = read(&request.text, clock, span);
    text.push_str(&format!(
        "\n| summarize {COUNT} = count() by {BIN} = bin({AT}, {})",
        timespan(request.bin)
    ));
    for column in &request.columns {
        text.push_str(", ");
        text.push_str(&ident(column));
    }
    text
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
}

/// Whether and why an answer is cut short.
struct Cut {
    partial: bool,
    timed_out: bool,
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
    fn cut(&self) -> Cut {
        let text = self
            .error
            .as_ref()
            .filter(|error| !error.is_null())
            .map(|error| Json::to_text(error).to_lowercase());
        Cut {
            partial: text.is_some(),
            timed_out: text.is_some_and(|text| {
                text.contains("timeout") || text.contains("timed out") || text.contains("exceeded")
            }),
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

/// The age of the oldest record, `now - oldest`, never negative.
pub fn age(oldest: Timestamp, now: Timestamp) -> Duration {
    Duration::try_from(now.duration_since(oldest)).unwrap_or_default()
}

/// The query for the oldest record of the workspace.
const OLDEST: &str =
    "union withsource=opentide_table *\n| summarize opentide_oldest = min(TimeGenerated)";

/// The sum of every whole number in the rows of a count: a count query answers
/// one number, or one per source beside its name.
fn events_of(table: &Table) -> u64 {
    table
        .rows
        .iter()
        .flat_map(|row| row.iter())
        .filter_map(|cell| match cell {
            Json::Int(_) | Json::UInt(_) => cell.as_u64(),
            _ => None,
        })
        .fold(0_u64, u64::saturating_add)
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
            let reply = self.query(cx, OLDEST, None).await?;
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
                    .map(|oldest| Some(age(oldest, Timestamp::now())))
                    .ok_or_else(|| unreadable(tenant)),
            }
        })
    }

    fn rows<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a RowsRequest,
    ) -> BoxFuture<'a, Result<Rows, ConnectorError>> {
        // The rule's clock is the event's own until the request carries one.
        Box::pin(self.rows_on(cx, Clock::Event, request))
    }

    fn bins<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a BinsRequest,
    ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
        Box::pin(self.bins_on(cx, Clock::Event, request))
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
            let partial = reply.cut().partial;
            let table = reply.into_table();
            Ok(SourceEvents {
                events: events_of(&table),
                partial,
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
    fn a_name_is_bare_only_when_it_is_one_ascii_word() {
        assert_eq!(ident("Account"), "Account");
        assert_eq!(ident("_x9"), "_x9");
        assert_eq!(ident("9lives"), "['9lives']");
        assert_eq!(ident("two words"), "['two words']");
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
    fn an_ingest_clock_reads_an_hour_earlier_and_an_event_clock_the_span() {
        let span = window("2026-12-01T10:00:00Z", "2026-12-01T10:01:00Z");
        assert_eq!(api_span(Clock::Event, span), span);
        assert_eq!(
            api_span(Clock::Ingest, span),
            window("2026-12-01T09:00:00Z", "2026-12-01T10:01:00Z")
        );
    }

    #[test]
    fn the_pacer_key_is_a_stable_digest_of_the_tenant() {
        assert_eq!(key_of("soc"), key_of("soc"));
        assert_ne!(key_of("soc"), key_of("soc-2"));
    }

    fn table(rows: Vec<Vec<Json>>) -> Table {
        Table {
            columns: vec!["a".into(), "b".into()],
            rows,
            ..Table::default()
        }
    }

    #[test]
    fn a_count_sums_every_whole_number_and_no_string_or_float() {
        let rows = vec![
            vec![Json::Str("7".into()), Json::Int(2)],
            vec![Json::Float(9.5), Json::UInt(u64::MAX)],
            vec![Json::Null, Json::Int(-4)],
        ];
        // negative numbers are not counts; the sum saturates
        assert_eq!(events_of(&table(rows)), u64::MAX);
        assert_eq!(events_of(&table(vec![vec![Json::Int(2), Json::Int(3)]])), 5);
        assert_eq!(events_of(&table(Vec::new())), 0);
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
        }
    }

    #[test]
    fn an_error_beside_the_tables_is_partial_and_a_timeout_is_also_truncated() {
        let none = reply(None).cut();
        assert!(!none.partial && !none.timed_out);
        let null = reply(Some("null")).cut();
        assert!(!null.partial && !null.timed_out);
        let part = reply(Some(
            r#"{"code":"PartialError","message":"A table failed."}"#,
        ))
        .cut();
        assert!(part.partial && !part.timed_out);
        for text in [
            r#"{"message":"the query hit its Timeout"}"#,
            r#"{"message":"request timed out"}"#,
            r#"{"message":"limits exceeded"}"#,
        ] {
            let cut = reply(Some(text)).cut();
            assert!(cut.partial && cut.timed_out, "{text}");
        }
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
}
