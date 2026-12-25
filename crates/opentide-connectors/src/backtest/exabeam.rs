//! Exabeam's backtester (`specs/backtest.md`, Platforms; RFC 0023 A.10; issue
//! 11g of epic #3632): the rule's sequence queries replayed through
//! `POST /search/v2/events`, 31 days of default search, at most 100 requests a
//! minute for the whole process.
//!
//! # What it sends
//!
//! * [`Backtester::rows`]: one search per chunk, `fields` the clock
//!   (`approxLogTime`) and the model's columns, no `groupBy`. A page of
//!   [`PAGE`] rows is the vendor's cap: a chunk that fills one is **split in
//!   half** and both halves read, down to [`MIN_SPLIT`]; a part that still
//!   fills a page is `truncated`.
//! * [`Backtester::bins`]: the same, with `groupBy` on the clock and the
//!   columns and a `count`, which the answer is read from **by name**
//!   (`opentide_count`), never by position or by summing cells. The bins are
//!   folded here, so the simulator windows client-side.
//! * [`Backtester::source_events`]: the `count_query` of the request's
//!   [`SourceFilter`](opentide_analysis::backtest::SourceFilter) (the rule's
//!   source filter alone, never its detection logic), counted and summed. A
//!   request with no count query is an error, which the executor reads as
//!   "cannot say": never 0.
//! * [`Backtester::retention`]: [`MAX_SPAN`], the default search span, with no
//!   request, so the planner clips the window to it.
//!
//! A query is read on the **Exabeam syntax tree** (`opentide-exabeam`), never
//! scanned: text that does not parse, or that carries clauses of its own
//! (`SELECT`, `GROUP-BY`, `ORDER-BY`, `LIMIT`, `FROM`), is refused, because
//! the request's own `fields` and `groupBy` would contradict them. A query is
//! otherwise sent as the rule has it.
//!
//! The answers are **clamped to each request's window** (`[start, end)`), so
//! adjacent chunks never count a row twice whichever way the vendor reads its
//! `endTime`.
//!
//! # What it never does
//!
//! * **No retry of a timeout or a gateway error.** A chunk that times out, or
//!   answers `408`, `502`,
//!   `503` or `504`, is never sent again: the table so far is returned
//!   `truncated`, or, when no chunk answered, the error is
//!   [`ConnectorError::Inconclusive`] and the tenant is not `unreachable`. The
//!   planner shrinks the chunk (`chunk_hint`) on that.
//! * **No transport retry and no `.idempotent()`.** The only resend is the
//!   connector session's own, a `429` waited out through [`shared_pacer`]
//!   (every attempt takes a place in the 100-a-minute window, so a backtest and
//!   a deploy in one process share the budget).
//! * **No partial answer counted as complete.** An `errors` list on a `200`
//!   makes the answer `partial`; `totalRows` beyond the rows returned makes a
//!   page full.
//! * **No error kind from words.** Kinds come from the HTTP status and the
//!   connector's codes; a failure's text is the class and the status, fixed,
//!   and the tenant's own words never reach a result (drift's rule,
//!   `docs/cli/drift.md`).
//!
//! # Read-only
//!
//! A search is the only call (`Session::search`, a `POST` to a read
//! endpoint). `FORBIDDEN` lists what this file must never name: the rule
//! endpoints' writes and the case and outcome writes.
//!
//! # Not verified
//!
//! No vendor answer was recorded for this file: the fixtures are `synthetic`
//! (shaped from the documentation), the field names `groupBy` and
//! `COUNT(*) AS ...` in `fields` and the answer's `errors` list are
//! unconfirmed, and the capability stays `no` until issue 18. Least privilege
//! the backtest needs: an API key that may read events through search
//! (`POST /search/v2/events`), and nothing on correlation rules or cases.

use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_compile::backtest::Observation;
use opentide_compile::exabeam::search_body;
use opentide_core::LanguageId;

use super::extent::{Extent, Parts};
use super::{
    Backtester, Bin, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceRequest,
};
use crate::connector::{BoxFuture, TenantContext, TimeWindow};
use crate::error::ConnectorError;
use crate::exabeam::{
    FEATURE_UNAVAILABLE, Failure, PLATFORM, Session, UNAUTHORIZED, UNREACHABLE, shared_pacer,
};
use crate::pace::Pacer;

/// What this file's code must not contain: the names of the platform's write
/// endpoints, and the helpers and verbs that send them. Read by
/// `tests/backtest_read_only.rs`; the strings inside this constant are not
/// checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // The rules API: create, update, delete.
    "correlation-rules",
    "RULES_PATH",
    "create_rule",
    "update_rule",
    "delete_rule",
    "deploy_rule",
    "rule_call",
    // Cases, outcomes and alert states.
    "/threat-center",
    "/cases",
    "/outcomes",
    // A search is a `POST`; no read here is any other writing verb.
    "Method::PUT",
    "Method::DELETE",
    "Method::PATCH",
];

/// The most rows or bins one backtest query keeps (the planner's bound).
pub const MAX_ROWS: u64 = 500_000;
/// The same, as a length.
const MAX_LEN: usize = 500_000;
/// The rows one search returns at most: the API's `limit` (the connector's
/// `MAX_ROWS`).
pub const PAGE: usize = crate::exabeam::MAX_ROWS;
/// How far back a default search reads: 31 days. Reported as the retention.
pub const MAX_SPAN: Duration = Duration::from_hours(31 * 24);
/// The chunk of a request that suggests none: one UTC day.
pub const DEFAULT_CHUNK: Duration = Duration::from_hours(24);
/// A part this short is not split again: a full page there is `truncated`.
pub const MIN_SPLIT: Duration = Duration::from_secs(1);
/// The longest a search may wait for its answer: `Limits::request_timeout`.
/// The client waits it, not the request: [`crate::backtest_connection`] builds
/// the client's read timeout from the limits (`exec::read_timeout`), and a
/// per-request timeout cannot lengthen the client's read timeout.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(150);
/// The most searches in flight at once: below the pacer's own limit.
pub const CONCURRENCY: u32 = 2;
/// The searches a minute: the vendor's limit, shared with deploys.
pub const PER_MINUTE: u32 = 100;

/// The field the clock is read on: the event's time.
pub const TIME: &str = "approxLogTime";
/// The name the count is requested as and read by.
pub const COUNT: &str = "opentide_count";
/// The `fields` entry that asks for it.
const COUNT_FIELD: &str = "COUNT(*) AS opentide_count";

/// The tree nodes that are a statement's or a clause's own: a query holding
/// one is not a bare filter.
const CLAUSES: [&str; 7] = [
    "Statement",
    "ForeachStatement",
    "SelectClause",
    "FromClause",
    "GroupByClause",
    "OrderByClause",
    "LimitClause",
];

/// Exabeam's backtester: read-only, on the process's pacer.
#[derive(Debug)]
pub struct ExabeamBacktest {
    pacer: Arc<Pacer>,
}

impl Default for ExabeamBacktest {
    fn default() -> Self {
        Self::new(shared_pacer())
    }
}

/// How one search ended.
enum Sent {
    /// A `200` with its JSON.
    Answered(Json),
    /// No complete answer: a timeout or a gateway error. Never resent.
    Cut(u16),
}

/// What one answer holds, read.
struct Read<T> {
    items: Vec<T>,
    /// The page was full: the part is split, if it may be.
    full: bool,
    extent: Extent,
}

/// What a backtest query gathered.
struct Gathered<T> {
    items: Vec<T>,
    extent: Extent,
}

impl ExabeamBacktest {
    /// A backtester paced by `pacer` (the process's: [`shared_pacer`]).
    pub fn new(pacer: Arc<Pacer>) -> Self {
        Self { pacer }
    }

    /// One search, sent once.
    async fn send(
        &self,
        session: &Session<'_>,
        tenant: &str,
        body: &Json,
    ) -> Result<Sent, ConnectorError> {
        let reply = match session.search(body, None).await {
            Ok(reply) => reply,
            Err(Failure::Tenant(error)) => {
                return Err(tenant_failure(error.code, error.status, tenant, session));
            }
            Err(Failure::Api(error)) => return Err(status_failure(error.status, tenant)),
            Err(Failure::NoAnswer(
                ConnectorError::Timeout { .. } | ConnectorError::QueryTimedOut { .. },
            )) => return Ok(Sent::Cut(408)),
            Err(Failure::NoAnswer(error)) => return Err(error),
        };
        match reply.answer.status {
            200 => reply.answer.json().map(Sent::Answered).ok_or_else(|| {
                ConnectorError::refused(
                    PLATFORM,
                    tenant,
                    Some(200),
                    format!("Exabeam answered the backtest's search on {tenant} with no JSON"),
                    None,
                )
            }),
            status @ (408 | 502..=504) => Ok(Sent::Cut(status)),
            status => Err(status_failure(status, tenant)),
        }
    }

    /// Reads `span` in `chunk`s: a part that fills a page is halved (when
    /// `split`), a part that times out ends the read `truncated`.
    async fn gather<T>(
        &self,
        cx: TenantContext<'_>,
        span: TimeWindow,
        chunk: Duration,
        split: bool,
        build: impl Fn(TimeWindow) -> Json,
        read: impl Fn(&Json, TimeWindow) -> Result<Read<T>, ConnectorError>,
    ) -> Result<Gathered<T>, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let session = Session::new(cx, Arc::clone(&self.pacer))?;
        // The sign-in first, so its failure keeps its own class: a refused key
        // is `Authentication`, a `429` or a `5xx` is `Inconclusive` with the
        // status, never "unreachable".
        match session.token(false).await {
            Ok(_) => {}
            Err(Failure::Tenant(error)) => {
                return Err(tenant_failure(error.code, error.status, &tenant, &session));
            }
            Err(Failure::Api(error)) => return Err(status_failure(error.status, &tenant)),
            Err(Failure::NoAnswer(
                ConnectorError::Timeout { .. } | ConnectorError::QueryTimedOut { .. },
            )) => return Err(cut_failure(408, &tenant)),
            Err(Failure::NoAnswer(error)) => return Err(error),
        }
        let mut items = Vec::new();
        let mut answered = false;
        let mut todo: VecDeque<TimeWindow> = chunks(span, chunk).into();
        let mut parts = Parts::new(todo.len());
        while let Some(part) = todo.pop_front() {
            if part.end <= part.start {
                parts.add(Extent::whole());
                continue;
            }
            let json = match self.send(&session, &tenant, &build(part)).await? {
                Sent::Answered(json) => json,
                Sent::Cut(status) if answered => {
                    tracing::debug!(status, "an Exabeam backtest search was cut");
                    parts.add(Extent::cut());
                    break;
                }
                Sent::Cut(status) => return Err(cut_failure(status, &tenant)),
            };
            answered = true;
            let mut got = read(&json, part)?;
            let mut extent = got.extent;
            if got.full {
                match halves(part).filter(|_| split && parts.halve()) {
                    Some((first, second)) => {
                        // The answer of a full page is dropped and both
                        // halves are read: the page's rows are in them. What it
                        // said of itself is kept.
                        parts.page(extent, true);
                        todo.push_front(second);
                        todo.push_front(first);
                        continue;
                    }
                    None => extent = extent.and(Extent::cut()),
                }
            }
            items.append(&mut got.items);
            if items.len() > MAX_LEN {
                items.truncate(MAX_LEN);
                parts.add(extent.and(Extent::cut()));
                break;
            }
            parts.add(extent);
        }
        Ok(Gathered {
            items,
            extent: parts.extent(),
        })
    }

    // unproved(pending #5281)
    async fn read_rows(
        &self,
        cx: TenantContext<'_>,
        request: &RowsRequest,
    ) -> Result<Rows, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let filter = filter_of(request.language, &request.text, &tenant)?;
        let mut fields = vec![TIME.to_owned()];
        fields.extend(request.columns.iter().cloned());
        let columns = &request.columns;
        let gathered = self
            .gather(
                cx,
                request.span,
                chunk_length(request.chunk_hint, Duration::ZERO),
                true,
                |part| body(filter, part, &fields, &[]),
                |json, part| {
                    let page = Page::of(json, &tenant)?;
                    let mut items = Vec::new();
                    for row in &page.rows {
                        let at = cell_time(row.get(TIME)).ok_or_else(|| unreadable(&tenant))?;
                        if at < part.start || at >= part.end {
                            continue;
                        }
                        let group = columns
                            .iter()
                            .map(|column| cell_text(row.get(column)))
                            .collect::<Vec<_>>();
                        items.push(Observation::new(at).with_group(group));
                    }
                    Ok(Read {
                        items,
                        full: page.full(),
                        extent: Extent::of(page.partial, false),
                    })
                },
            )
            .await?;
        let mut observations = gathered.items;
        observations.sort_by_key(|observation| observation.at);
        Ok(Rows {
            observations,
            truncated: gathered.extent.truncated(),
            partial: gathered.extent.partial(),
            // The API documents no run time.
            run_time: None,
        })
    }

    // unproved(pending #5281)
    async fn read_bins(
        &self,
        cx: TenantContext<'_>,
        request: &BinsRequest,
    ) -> Result<Bins, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let filter = filter_of(request.language, &request.text, &tenant)?;
        let width = request.bin.as_secs();
        if width == 0 {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                None,
                format!("the backtest's bin on {tenant} is shorter than a second"),
                None,
            ));
        }
        let mut group_by = vec![TIME.to_owned()];
        group_by.extend(request.columns.iter().cloned());
        let mut fields = group_by.clone();
        fields.push(COUNT_FIELD.to_owned());
        let columns = &request.columns;
        let gathered = self
            .gather(
                cx,
                request.span,
                chunk_length(request.chunk_hint, request.bin),
                true,
                |part| body(filter, part, &fields, &group_by),
                |json, part| {
                    let page = Page::of(json, &tenant)?;
                    let mut items = Vec::new();
                    for row in &page.rows {
                        let at = cell_time(row.get(TIME)).ok_or_else(|| unreadable(&tenant))?;
                        let count =
                            cell_count(row.get(COUNT)).ok_or_else(|| unreadable(&tenant))?;
                        if at < part.start || at >= part.end {
                            continue;
                        }
                        let group = columns
                            .iter()
                            .map(|column| cell_text(row.get(column)))
                            .collect::<Vec<_>>();
                        items.push((at, group, count));
                    }
                    Ok(Read {
                        items,
                        full: page.full(),
                        extent: Extent::of(page.partial, false),
                    })
                },
            )
            .await?;
        let mut folded: BTreeMap<(Timestamp, Vec<String>), u64> = BTreeMap::new();
        for (at, group, count) in gathered.items {
            let start = floor(at, width);
            let held = folded.entry((start, group)).or_default();
            *held = held.saturating_add(count);
        }
        Ok(Bins {
            bins: folded
                .into_iter()
                .map(|((start, group), count)| Bin {
                    start,
                    count,
                    group,
                })
                .collect(),
            truncated: gathered.extent.truncated(),
            partial: gathered.extent.partial(),
            // The API documents no run time.
            run_time: None,
        })
    }

    async fn read_source(
        &self,
        cx: TenantContext<'_>,
        request: &SourceRequest,
    ) -> Result<SourceEvents, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        if request.filter.count_query.trim().is_empty() {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                None,
                format!("the backtest has no Exabeam count query for the sources on {tenant}"),
                None,
            ));
        }
        let filter = filter_of(request.language, &request.filter.count_query, &tenant)?;
        let fields = [COUNT_FIELD.to_owned()];
        let gathered = self
            .gather(
                cx,
                request.span,
                MAX_SPAN,
                false,
                |part| body(filter, part, &fields, &[]),
                |json, _part| {
                    let page = Page::of(json, &tenant)?;
                    let mut items = Vec::new();
                    for row in &page.rows {
                        items.push(cell_count(row.get(COUNT)).ok_or_else(|| unreadable(&tenant))?);
                    }
                    Ok(Read {
                        items,
                        full: false,
                        // Sources are aggregated: a page of them is not all.
                        extent: Extent::of(page.partial || page.full(), false),
                    })
                },
            )
            .await?;
        Ok(SourceEvents {
            events: gathered
                .items
                .iter()
                .fold(0_u64, |sum, count| sum.saturating_add(*count)),
            partial: gathered.extent.lower_bound(),
        })
    }
}

impl Backtester for ExabeamBacktest {
    fn limits(&self) -> Limits {
        Limits {
            max_span: MAX_SPAN,
            max_rows: MAX_ROWS,
            native_chunk: None,
            concurrency: CONCURRENCY,
            per_minute: Some(PER_MINUTE),
            request_timeout: REQUEST_TIMEOUT,
        }
    }

    fn retention<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _now: Timestamp,
        _sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(async { Ok(Some(MAX_SPAN)) })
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
        Box::pin(self.read_source(cx, request))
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
                format!("Exabeam has no native backtest to run on {tenant}"),
                None,
            ))
        })
    }
}

// ---- the request ----

/// The query as a bare filter, read on the syntax tree: it parses, and it has
/// no statement or clause of its own.
fn filter_of<'a>(
    language: LanguageId,
    text: &'a str,
    tenant: &str,
) -> Result<&'a str, ConnectorError> {
    let refuse = |why: &str| {
        ConnectorError::refused(
            PLATFORM,
            tenant,
            None,
            format!("the backtest's Exabeam query on {tenant} {why}"),
            None,
        )
    };
    if language != LanguageId::Exabeam {
        return Err(refuse("is not in the Exabeam Query Language"));
    }
    if text.trim().is_empty() {
        return Err(refuse("is empty"));
    }
    let (errors, kinds) = opentide_exabeam::debug_kinds(text);
    if errors {
        return Err(refuse("does not parse"));
    }
    if kinds.iter().any(|kind| CLAUSES.contains(&kind.as_str())) {
        return Err(refuse("has clauses of its own"));
    }
    Ok(text.trim())
}

/// The search body: the filter, the window, one page, the fields and, when
/// folded, `groupBy`.
fn body(filter: &str, part: TimeWindow, fields: &[String], group_by: &[String]) -> Json {
    // `endTime` is written in whole seconds, which truncates: round the end up
    // so the last fraction of a second is read; the rows are clamped to the
    // half-open window afterwards.
    let end = ceil_second(part.end);
    let mut body = search_body(filter, part.start, end, PAGE, fields);
    if !group_by.is_empty()
        && let Json::Object(members) = &mut body
    {
        members.insert("groupBy".into(), group_by.to_vec().into());
    }
    body
}

/// `span` cut at the multiples of `length` since the epoch (a zero length or
/// an empty span is one part).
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
        let to = ((from.div_euclid(step) + 1) * step).min(end);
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

/// A chunk: the hint, else [`DEFAULT_CHUNK`], at most [`MAX_SPAN`], a whole
/// number of `unit`s (zero for none) and at least one.
pub fn chunk_length(hint: Option<Duration>, unit: Duration) -> Duration {
    let length = hint.unwrap_or(DEFAULT_CHUNK).min(MAX_SPAN);
    let unit_secs = unit.as_secs();
    if unit_secs == 0 {
        return length.max(MIN_SPLIT);
    }
    Duration::from_secs((length.as_secs() / unit_secs * unit_secs).max(unit_secs))
}

/// `part` in two at its middle (a whole second), or `None` when it is no
/// longer than [`MIN_SPLIT`].
pub fn halves(part: TimeWindow) -> Option<(TimeWindow, TimeWindow)> {
    let start = part.start.as_nanosecond();
    let end = part.end.as_nanosecond();
    if end.saturating_sub(start) <= i128::try_from(MIN_SPLIT.as_nanos()).unwrap_or(i128::MAX) {
        return None;
    }
    // The request writes whole seconds (`startTime`, `endTime`), so a cut
    // that is not one would be read as the second before it. Rounded down,
    // the middle is before the end; it may be no later than the start.
    let second = 1_000_000_000_i128;
    let middle = (start + (end - start) / 2).div_euclid(second) * second;
    let middle = Timestamp::from_nanosecond(middle).ok()?;
    (middle > part.start).then_some((
        TimeWindow {
            start: part.start,
            end: middle,
        },
        TimeWindow {
            start: middle,
            end: part.end,
        },
    ))
}

/// `at` rounded up to a whole second.
fn ceil_second(at: Timestamp) -> Timestamp {
    let nanos = at.as_nanosecond();
    let second = 1_000_000_000_i128;
    let up = (nanos + second - 1).div_euclid(second) * second;
    Timestamp::from_nanosecond(up).unwrap_or(at)
}

/// The start of the bin of `width` seconds `at` falls in, on the epoch grid.
fn floor(at: Timestamp, width: u64) -> Timestamp {
    let width = i64::try_from(width).unwrap_or(i64::MAX).max(1);
    let seconds = at.as_second();
    Timestamp::from_second(seconds - seconds.rem_euclid(width)).unwrap_or(at)
}

// ---- the answer ----

/// An answer's rows and what it says about itself.
struct Page<'a> {
    rows: Vec<&'a opentide_compile::json::Object>,
    total: Option<i64>,
    partial: bool,
}

impl<'a> Page<'a> {
    /// The page of an answer. An answer with no `rows` array, or a row that
    /// is not an object, is unreadable: never an empty page.
    fn of(json: &'a Json, tenant: &str) -> Result<Self, ConnectorError> {
        let rows = json
            .get("rows")
            .and_then(Json::as_array)
            .ok_or_else(|| unreadable(tenant))?
            .iter()
            .map(|row| row.as_object().ok_or_else(|| unreadable(tenant)))
            .collect::<Result<Vec<_>, _>>()?;
        let total = json.get("totalRows").and_then(Json::as_i64);
        let partial =
            !crate::completeness::listed_errors(json.get("errors").and_then(Json::as_array))
                .is_complete();
        Ok(Self {
            rows,
            total,
            partial,
        })
    }

    /// Whether the page is the vendor's cap, or says there are more rows.
    fn full(&self) -> bool {
        self.rows.len() >= PAGE
            || self.total.is_some_and(|total| {
                i64::try_from(self.rows.len()).is_ok_and(|returned| total > returned)
            })
    }
}

fn cell_text(cell: Option<&Json>) -> String {
    match cell {
        Some(Json::Str(text)) => text.clone(),
        Some(Json::Int(number)) => number.to_string(),
        Some(Json::UInt(number)) => number.to_string(),
        Some(Json::Bool(flag)) => flag.to_string(),
        // Each by its JSON text, so distinct values stay distinct groups.
        Some(value @ (Json::Float(_) | Json::Array(_) | Json::Object(_))) => value.to_text(),
        Some(Json::Null) | None => String::new(),
    }
}

/// The milliseconds a time cell may be: from 1973 (10^11) to the year 5138
/// (10^14). An integer outside it is seconds or microseconds, whose unit the
/// API does not fix, so it is unreadable, never a time in 1970.
const PLAUSIBLE_MILLIS: std::ops::Range<i64> = 100_000_000_000..100_000_000_000_000;

/// A time cell: an RFC 3339 string or milliseconds since the epoch.
fn cell_time(cell: Option<&Json>) -> Option<Timestamp> {
    match cell? {
        Json::Str(text) => text.parse().ok(),
        Json::Int(millis) if PLAUSIBLE_MILLIS.contains(millis) => {
            Timestamp::from_millisecond(*millis).ok()
        }
        _ => None,
    }
}

/// A count cell: a whole number, never negative.
fn cell_count(cell: Option<&Json>) -> Option<u64> {
    match cell? {
        Json::Int(number) => u64::try_from(*number).ok(),
        Json::UInt(number) => Some(*number),
        _ => None,
    }
}

// ---- failures: classes and statuses, fixed words ----

fn unreadable(tenant: &str) -> ConnectorError {
    ConnectorError::Answer {
        platform: PLATFORM.to_owned(),
        tenant: tenant.to_owned(),
        address: format!("POST {}", opentide_compile::exabeam::SEARCH_PATH),
        reason: "the answer to the backtest's search has no rows it can read".to_owned(),
        status: None,
    }
}

/// A tenant refusal, by the connector's code.
fn tenant_failure(
    code: &str,
    status: Option<u16>,
    tenant: &str,
    session: &Session<'_>,
) -> ConnectorError {
    match code {
        UNAUTHORIZED => ConnectorError::authentication(
            PLATFORM,
            tenant,
            status,
            format!("Exabeam refused the credentials of {tenant}"),
        ),
        FEATURE_UNAVAILABLE => ConnectorError::refused(
            PLATFORM,
            tenant,
            status,
            format!("the subscription of {tenant} does not include the search API"),
            None,
        ),
        UNREACHABLE => ConnectorError::Unreachable {
            platform: PLATFORM.to_owned(),
            tenant: tenant.to_owned(),
            address: session.base().to_owned(),
            reason: "no token could be had".to_owned(),
        },
        _ => ConnectorError::authentication(
            PLATFORM,
            tenant,
            status,
            format!("Exabeam refused the backtest on {tenant}"),
        ),
    }
}

/// An answer that is neither a result nor a cut.
fn status_failure(status: u16, tenant: &str) -> ConnectorError {
    if crate::error::is_inconclusive(status) {
        ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Exabeam answered HTTP {status} to the backtest's search on {tenant}"),
            None,
        )
    } else {
        ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("Exabeam refused the backtest's search with HTTP {status} on {tenant}"),
            None,
        )
    }
}

/// No chunk answered before the first cut: no counts at all.
fn cut_failure(status: u16, tenant: &str) -> ConnectorError {
    ConnectorError::inconclusive(
        PLATFORM,
        tenant,
        status,
        format!(
            "Exabeam gave no complete answer (HTTP {status}) to the backtest's search on {tenant}"
        ),
        None,
    )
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
    fn a_span_is_cut_at_multiples_of_the_chunk() {
        let parts = chunks(
            window("2026-12-01T10:00:00Z", "2026-12-03T02:00:00Z"),
            Duration::from_hours(24),
        );
        assert_eq!(
            parts,
            [
                window("2026-12-01T10:00:00Z", "2026-12-02T00:00:00Z"),
                window("2026-12-02T00:00:00Z", "2026-12-03T00:00:00Z"),
                window("2026-12-03T00:00:00Z", "2026-12-03T02:00:00Z"),
            ]
        );
    }

    #[test]
    fn a_span_that_ends_on_an_edge_has_no_empty_part() {
        let parts = chunks(
            window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
            Duration::from_hours(24),
        );
        assert_eq!(
            parts,
            [window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z")]
        );
    }

    #[test]
    fn a_zero_chunk_or_an_empty_span_is_one_part() {
        let span = window("2026-12-01T00:00:00Z", "2026-12-05T00:00:00Z");
        assert_eq!(chunks(span, Duration::ZERO), [span]);
        let empty = window("2026-12-01T00:00:00Z", "2026-12-01T00:00:00Z");
        assert_eq!(chunks(empty, Duration::from_hours(1)), [empty]);
    }

    #[test]
    fn a_chunk_is_a_whole_number_of_bins_and_at_least_one() {
        let bin = Duration::from_mins(4);
        assert_eq!(
            chunk_length(Some(Duration::from_mins(10)), bin),
            Duration::from_mins(8)
        );
        assert_eq!(
            chunk_length(Some(Duration::from_mins(3)), bin),
            Duration::from_mins(4)
        );
        assert_eq!(chunk_length(None, bin), DEFAULT_CHUNK);
        assert_eq!(
            chunk_length(Some(Duration::from_hours(24 * 90)), Duration::ZERO),
            MAX_SPAN
        );
        assert_eq!(
            chunk_length(Some(Duration::ZERO), Duration::ZERO),
            MIN_SPLIT
        );
    }

    #[test]
    fn a_part_is_halved_at_a_whole_second_until_a_second() {
        let (first, second) =
            halves(window("2026-12-01T00:00:00Z", "2026-12-01T00:00:10Z")).unwrap();
        assert_eq!(
            first,
            window("2026-12-01T00:00:00Z", "2026-12-01T00:00:05Z")
        );
        assert_eq!(
            second,
            window("2026-12-01T00:00:05Z", "2026-12-01T00:00:10Z")
        );
        // Two seconds halve; one second, and under it, does not.
        assert!(halves(window("2026-12-01T00:00:00Z", "2026-12-01T00:00:02Z")).is_some());
        assert_eq!(
            halves(window("2026-12-01T00:00:00Z", "2026-12-01T00:00:01Z")),
            None
        );
        assert_eq!(
            halves(window("2026-12-01T00:00:00Z", "2026-12-01T00:00:00.5Z")),
            None
        );
        // A middle that is not after the start is no cut: 1.5 s from 00:00:00.9
        // would cut at 00:00:01 (valid), 2.2 s from .9 would cut at 02.
        let (a, b) = halves(window("2026-12-01T00:00:00.9Z", "2026-12-01T00:00:03.1Z")).unwrap();
        assert_eq!(a.end, at("2026-12-01T00:00:02Z"));
        assert_eq!(b.start, at("2026-12-01T00:00:02Z"));
        // Over a second, but its middle rounds down to the start (00:00:00)
        // or before it (00:00:00 from 00:00:00.1): no cut.
        assert_eq!(
            halves(window("2026-12-01T00:00:00Z", "2026-12-01T00:00:01.5Z")),
            None
        );
        assert_eq!(
            halves(window("2026-12-01T00:00:00.1Z", "2026-12-01T00:00:01.3Z")),
            None
        );
    }

    #[test]
    fn a_bin_starts_on_the_epoch_grid() {
        assert_eq!(
            floor(at("2026-12-01T10:07:59Z"), 240),
            at("2026-12-01T10:04:00Z")
        );
        assert_eq!(
            floor(at("2026-12-01T10:08:00Z"), 240),
            at("2026-12-01T10:08:00Z")
        );
        assert_eq!(
            floor(at("1969-12-31T23:59:59Z"), 240),
            at("1969-12-31T23:56:00Z")
        );
    }

    #[test]
    fn cells_are_read_by_type() {
        assert_eq!(cell_count(Some(&Json::Int(7))), Some(7));
        assert_eq!(cell_count(Some(&Json::Int(-1))), None);
        assert_eq!(cell_count(Some(&Json::Str("7".into()))), None);
        assert_eq!(cell_count(None), None);
        assert_eq!(
            cell_time(Some(&Json::Int(1_796_119_200_000))),
            Some(at("2026-12-01T10:00:00Z"))
        );
        assert_eq!(cell_time(Some(&Json::Str("not a time".into()))), None);
        assert_eq!(cell_text(Some(&Json::Int(42))), "42");
        assert_eq!(cell_text(Some(&Json::Null)), "");
        // Floats, arrays and objects stay distinct by their JSON text.
        assert_eq!(cell_text(Some(&Json::Float(1.5))), "1.5");
        assert_eq!(cell_text(Some(&Json::Float(2.5))), "2.5");
        let list = Json::Array(vec![Json::Str("a".into()), Json::Int(2)]);
        assert_eq!(cell_text(Some(&list)), "[\"a\",2]");
        let mut object = opentide_compile::json::Object::new();
        object.insert("k".into(), Json::Bool(true));
        assert_eq!(cell_text(Some(&Json::Object(object))), "{\"k\":true}");
        // Seconds and microseconds are not milliseconds: unreadable.
        assert_eq!(cell_time(Some(&Json::Int(1_796_119_200))), None);
        assert_eq!(cell_time(Some(&Json::Int(1_796_119_200_000_000))), None);
        assert_eq!(cell_time(Some(&Json::Int(99_999_999_999))), None);
        assert_eq!(
            cell_time(Some(&Json::Int(100_000_000_000))),
            Some(Timestamp::from_millisecond(100_000_000_000).unwrap())
        );
        assert!(cell_time(Some(&Json::Int(99_999_999_999_999))).is_some());
        assert_eq!(cell_time(Some(&Json::Int(100_000_000_000_000))), None);
        assert_eq!(cell_text(None), "");
    }

    #[test]
    fn a_second_is_rounded_up_never_down() {
        assert_eq!(
            ceil_second(at("2026-12-01T10:00:00Z")),
            at("2026-12-01T10:00:00Z")
        );
        assert_eq!(
            ceil_second(at("2026-12-01T10:00:00.000000001Z")),
            at("2026-12-01T10:00:01Z")
        );
        assert_eq!(
            ceil_second(at("2026-12-01T10:00:00.9Z")),
            at("2026-12-01T10:00:01Z")
        );
    }

    #[test]
    fn an_answer_without_rows_or_with_a_row_that_is_not_an_object_is_unreadable() {
        let parse = |text: &str| serde_json::from_str::<Json>(text).unwrap();
        for text in [
            "{}",
            r#"{"totalRows": 0}"#,
            r#"{"rows": null}"#,
            r#"{"rows": "none"}"#,
            r#"{"rows": {}}"#,
            r#"{"rows": [{"a": 1}, 7]}"#,
            r#"{"rows": [null]}"#,
        ] {
            let json = parse(text);
            let error = Page::of(&json, "t").err().unwrap();
            assert!(matches!(error, ConnectorError::Answer { .. }), "{text}");
        }
        assert!(Page::of(&parse(r#"{"rows": []}"#), "t").is_ok());
    }

    #[test]
    fn a_page_is_full_at_the_cap_or_when_the_total_is_more() {
        let rows = |n: usize| {
            let rows: Vec<Json> = (0..n)
                .map(|_| Json::Object(opentide_compile::json::Object::new()))
                .collect();
            let mut object = opentide_compile::json::Object::new();
            object.insert("rows".into(), Json::Array(rows));
            object
        };
        let below = Json::Object(rows(PAGE - 1));
        assert!(!Page::of(&below, "t").unwrap().full());
        let at_cap = Json::Object(rows(PAGE));
        assert!(Page::of(&at_cap, "t").unwrap().full());
        let mut more = rows(2);
        more.insert("totalRows".into(), Json::Int(3));
        assert!(Page::of(&Json::Object(more), "t").unwrap().full());
        let mut all = rows(2);
        all.insert("totalRows".into(), Json::Int(2));
        assert!(!Page::of(&Json::Object(all), "t").unwrap().full());
        // A total below the rows returned, or one that is not a count, says
        // nothing more is there.
        for total in [1, 0, -1, i64::MIN] {
            let mut fewer = rows(2);
            fewer.insert("totalRows".into(), Json::Int(total));
            assert!(
                !Page::of(&Json::Object(fewer), "t").unwrap().full(),
                "totalRows {total}"
            );
        }
        let mut far_more = rows(2);
        far_more.insert("totalRows".into(), Json::Int(i64::MAX));
        assert!(Page::of(&Json::Object(far_more), "t").unwrap().full());
    }

    #[test]
    fn a_count_cell_is_a_whole_number_of_either_kind_and_never_negative() {
        assert_eq!(cell_count(Some(&Json::Int(7))), Some(7));
        assert_eq!(cell_count(Some(&Json::UInt(7))), Some(7));
        assert_eq!(cell_count(Some(&Json::UInt(u64::MAX))), Some(u64::MAX));
        assert_eq!(cell_count(Some(&Json::Int(-1))), None);
        assert_eq!(cell_count(Some(&Json::Str("7".into()))), None);
        assert_eq!(cell_count(None), None);
    }
}
