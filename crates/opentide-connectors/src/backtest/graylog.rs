//! Graylog's backtester (`specs/backtest.md`, Platforms; issue 11f of epic
//! #3632): **replayed**. opentide never runs the event definition (its
//! `execute` stores real events and notifies); it reads the messages the
//! definition's query matches with the search APIs and the simulator applies
//! the alert model.
//!
//! - [`Backtester::rows`]: `POST /api/search/messages`, the Lucene query on
//!   the tenant's streams, a page at a time, in time order.
//! - [`Backtester::bins`] and [`Backtester::source_events`]:
//!   `POST /api/search/aggregate` with a `count` metric (and the rule's
//!   `group_by` fields as groupings; Graylog refuses an empty `group_by`, so a
//!   count of the whole is grouped by `timestamp` in day buckets and summed).
//!   Graylog 6.3's groupings take `field` and `limit` only (no `timeunit`,
//!   HTTP 400 "Unable to map property timeunit"), so a count with no
//!   `group_by` field of the rule's is asked of the search API the aggregate
//!   endpoint is built on, `POST /api/views/search/sync`, as a pivot with one
//!   `count()` series and, for bins, one `time` row grouping: the same counts,
//!   from a request that stores nothing. The tenant is found to be of that
//!   kind by that 400, once, and is asked so from then on (no read of
//!   `/api/system`, which needs a permission the backtest does not).
//! - A source count (data presence) is the messages of the rule's streams with
//!   no query filter: `SourceFilter::count_query` is not read, and with no
//!   stream at all it is an error ("cannot say"), never 0.
//! - Retention, a native plan and an alert store are not read here
//!   ([`Backtester::retention`] is `None`, [`Backtester::native`] is refused).
//!
//! # What a request says
//!
//! - **The query is sent as the rule wrote it.** Graylog's time range is the
//!   request's `timerange`, so no query text is rewritten: there is no clock
//!   in a Lucene query to rebase and no edit to make to its syntax tree.
//!   Whether the text is valid is Graylog's answer (a `400` is
//!   [`ConnectorError::Refused`]).
//! - **Streams** are the request's `scope`, the aliases the rule's block
//!   names, resolved to ids as deploy resolves them (`stream_ids`), and
//!   the tenant's `streams` when the block names none (as deploy does). A
//!   source count with no `scope` uses its `SourceFilter::sources`, then the
//!   tenant's. A rule with `stream_categories` is unsupported at extraction: the
//!   search API is not recorded to take them.
//! - **A window is half-open, `[start, end)`.** Graylog's absolute range
//!   includes its `to`, so the request's `to` is `end` less a millisecond (the
//!   resolution of a Graylog timestamp), and the rows read are clamped to the
//!   window besides: a message at a boundary is in one chunk, never two.
//! - **Every matching message is returned**, not `event_limit` of them: that
//!   cap is the simulator's, per run.
//!
//! # Paging and cluster load
//!
//! A page is [`Caps::page`] rows, read until an empty page (the answer has no
//! total, and a vendor cap on `size` would cut a short page silently), sorted
//! by message id ([`TIEBREAK_SORT`]) so the offsets are stable. OpenSearch answers at most
//! [`Caps::result_window`] rows of one query (`from + size`): a window whose
//! pages fill it is split in two at its middle and each half read, down to one
//! millisecond, where what the window holds is kept and the result is
//! `truncated`. More than [`Caps::max_rows`] rows in all is `truncated`.
//! Every send takes a place on a [`Pacer`] (a tenant's requests per minute,
//! [`PER_MINUTE`]), a retry included: the transport never resends these
//! `POST`s, the loop here does, through the pacer.
//!
//! # Completeness
//!
//! - A `504`, or no answer within the client's wait (see [`REQUEST_TIMEOUT`]:
//!   the client's read timeout, which [`Limits::request_timeout`] sets past
//!   [`SERVER_WAIT`], what Graylog gives a search), is **not** `unreachable`
//!   and is never sent again: what was read before is `truncated` (a partial
//!   table), and with nothing read it is [`ConnectorError::Inconclusive`].
//! - A `429`, `408`, `502` or `503` is sent again after its `Retry-After`, up
//!   to the tenant's retry policy, then is `Inconclusive`.
//! - An answer with an `errors` member that is not empty is `partial`: the
//!   count is a lower bound, never complete. The error kinds are read from the
//!   HTTP status and from members, never from the vendor's words.
//! - A message without a group-by field is in no group: Graylog's own
//!   aggregation leaves it out, so the rows of a `group_by` rule drop it.
//! - A count is read from the `count()` column of the schema by name, an
//!   integer or the answer is refused. A group of 0 buckets is no bin.
//!
//! A failure's text is the error class and the HTTP status, fixed: the
//! tenant's own words never reach a result (drift's rule). An unset or a
//! refused credential is [`ConnectorError::MissingCredential`] or
//! [`ConnectorError::Authentication`], which the executor reports as
//! `unreachable`.
//!
//! # Least privilege
//!
//! A token of a user who may search the streams: `Read` on them and the
//! permission to run searches (`search:create`-free: nothing is saved; the
//! `/api/search/messages` and `/api/search/aggregate` endpoints, and
//! `/api/views/search/sync` where the tenant is a Graylog 6.3, store no
//! search). No write permission on event definitions, notifications or
//! streams is needed, and none is used.
//!
//! Every fixture is `synthetic` (shaped from the vendor's documentation, not
//! recorded from a tenant), so Graylog's `backtest` capability stays `no`
//! until issue 18 records them.

use std::collections::{HashSet, VecDeque};
use std::sync::{Mutex, OnceLock, PoisonError};
use std::time::Duration;

use jiff::{SignedDuration, Timestamp};
use opentide_compile::backtest::{Clock, Observation};
use opentide_core::LanguageId;
use serde_json::{Value, json};

use super::extent::{Extent, Parts};
use super::{
    Backtester, Bin, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceOrigin, SourceRequest,
};
use crate::answer::{Answer, Credentials};
use crate::connector::{BoxFuture, TenantContext, TimeWindow, utc_z};
use crate::error::{ConnectorError, is_inconclusive};
use crate::graylog::{MESSAGES_PATH, PLATFORM, REQUESTED_BY};
use crate::pace::Pacer;
use crate::retry::Attempt;

/// What this file's code must not contain: the names of the platform's write
/// endpoints. Read by `tests/backtest_read_only.rs`; the strings inside this
/// constant are not checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // Event definitions: `POST .../{id}/execute` stores real events and
    // notifies; create, update, delete and schedule change the tenant.
    "events/definitions",
    "/execute",
    // The helpers of the deploy client that send those.
    "create_path",
    "update_path",
    "delete_path",
    // Notifications: create, update, delete and the test endpoint, which
    // sends a real one.
    "events/notifications",
    // Streams: create, update, delete, pause, resume.
    "api/streams",
    // Saved searches and views are written by `POST /api/views`. The one path
    // under it this file sends is `POST /api/views/search/sync`, which runs a
    // search and stores none: an entry of `ALLOWED_WRITES` in
    // `tests/backtest_read_only.rs`.
    "api/views",
    // A read is a `POST` or a `GET`; these verbs are never one.
    "Method::PUT",
    "Method::DELETE",
    "Method::PATCH",
];

/// How long Graylog works on one search before it gives up: its default
/// `search` timeout.
pub const SERVER_WAIT: Duration = Duration::from_secs(60);

/// How long the client waits for an answer: [`SERVER_WAIT`] and a margin for
/// the answer to arrive. It is [`Limits::request_timeout`], which the executor
/// builds the tenant's transport with
/// ([`backtest_connection`](crate::backtest_connection)); no request sets a
/// timeout of its own, which could not lengthen the transport's per-read limit
/// (the tenant's connect and read timeouts together, 60 s at Graylog's usual
/// 30 s). A tenant connected otherwise cuts a search that takes longer, which is
/// the same cut as Graylog's own `504`: `truncated` or `Inconclusive`, never
/// `unreachable`.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(90);

/// The sort of a message read: Graylog's unique message id, so that
/// `from`-offset paging is a total order and two messages in one millisecond
/// are never skipped or repeated across a page boundary. The rows are put in
/// time order after they are read.
pub const TIEBREAK_SORT: &str = "gl2_message_id";

/// The most rows one answer holds before it is `truncated`.
pub const MAX_ROWS: u64 = 500_000;

/// The rows of one page of `/api/search/messages`.
pub const PAGE: usize = 1_000;

/// The most rows OpenSearch gives one query: its `index.max_result_window`,
/// `from + size`.
pub const RESULT_WINDOW: usize = 10_000;

/// The buckets a grouping may hold; a count that reaches it is `truncated`.
pub const GROUP_LIMIT: usize = 10_000;

/// The aggregate requests one `bins` call sends: a longer span is `truncated`
/// past its last bin.
pub const MAX_BINS: usize = 1_500;

/// The longest span one query may cover: the planner chunks beyond it, which
/// keeps a `bins` call (one request per bin) bounded.
pub const MAX_SPAN: Duration = Duration::from_hours(24);

/// The requests a minute to one tenant, below what a cluster shares with its
/// users.
pub const PER_MINUTE: u32 = 120;

/// The queries in flight at once.
pub const CONCURRENCY: u32 = 2;

/// The age of the oldest message is an offset from this read's clock, which the
/// planner subtracts from its own, later one, so an age taken to the second
/// starts the window after the data (a run, or several, lost, and the first
/// alert with it). It is rounded up to the hour instead: a window that starts
/// early costs no alert, since nothing is there, and one that starts late does.
const AGE_STEP_SECS: u64 = 3_600;

/// How far back the start of the data is looked for: the longest window.
const OLDEST_HORIZON: SignedDuration = SignedDuration::from_hours(91 * 24);

/// The query that matches every message of a stream.
const MATCH_ALL: &str = "*";

/// The grouping a count of the whole query is asked with. `/api/search/aggregate`
/// refuses a request with no grouping (`400`, "groupings must not be empty":
/// Graylog 6.3), so a count with no `group_by` field of the rule's is grouped
/// by the one field every message has, its `timestamp`, in buckets of a day,
/// and the buckets are summed. The grouping takes `timeunit` or `limit`, never
/// both: a span holds at most `MAX_SPAN` / a day + 1 buckets in a bin and a
/// retention's worth of days in a source count, far below any limit.
const WHOLE_COUNT_GROUP: (&str, &str) = ("timestamp", "1d");

/// The search API a count of the whole is asked of where the aggregate
/// endpoint's groupings take no `timeunit` (Graylog 6.3): it runs one search,
/// as the endpoint does, and stores none.
const SEARCH_PATH: &str = "/api/views/search/sync";

/// The `detail` of the refusal that says a tenant's groupings take no
/// `timeunit`: Graylog 6.3 answers `400`, `Unable to map property timeunit`.
const TIMEUNIT_UNMAPPED: &str = "timeunit_unmapped";

/// The aggregation's count column, as Graylog names a metric.
const COUNT_FUNCTIONS: [&str; 2] = ["count()", "count"];

/// The bounds of one read, set from the constants above; a test sets smaller.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Caps {
    /// Rows a page asks for.
    pub page: usize,
    /// Rows one query may give (`from + size`).
    pub result_window: usize,
    /// Rows in all before `truncated`.
    pub max_rows: usize,
    /// Buckets a grouping holds before `truncated`.
    pub group_limit: usize,
    /// Aggregate requests one `bins` call sends.
    pub max_bins: usize,
}

impl Default for Caps {
    fn default() -> Self {
        Self {
            page: PAGE,
            result_window: RESULT_WINDOW,
            max_rows: usize::try_from(MAX_ROWS).unwrap_or(usize::MAX),
            group_limit: GROUP_LIMIT,
            max_bins: MAX_BINS,
        }
    }
}

/// The Graylog backtester: sends to the tenant's search APIs through a
/// [`Pacer`] shared by every request.
#[derive(Debug)]
pub struct GraylogBacktest {
    pacer: Pacer,
    caps: Caps,
    /// The tenants (by [`key_of`]) whose groupings take no `timeunit`
    /// (Graylog 6.3): their counts of the whole are pivots ([`SEARCH_PATH`]).
    without_timeunit: Mutex<HashSet<u64>>,
}

impl Default for GraylogBacktest {
    fn default() -> Self {
        Self::on(
            Pacer::new(PER_MINUTE as usize, Duration::from_mins(1)),
            Caps::default(),
        )
    }
}

impl GraylogBacktest {
    /// The backtester over `pacer`, within `caps`.
    pub fn on(pacer: Pacer, caps: Caps) -> Self {
        Self {
            pacer,
            caps,
            without_timeunit: Mutex::new(HashSet::new()),
        }
    }
}

/// The platform's backtester, shared: its pacer counts a tenant's requests
/// across every rule.
pub(crate) fn shared() -> &'static GraylogBacktest {
    static SHARED: OnceLock<GraylogBacktest> = OnceLock::new();
    SHARED.get_or_init(GraylogBacktest::default)
}

impl Backtester for GraylogBacktest {
    fn counts_scope_source(&self) -> bool {
        true
    }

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

    /// An index set's rotation and retention are not read. What the rule's
    /// streams hold is: the age of their oldest message (`oldest_age`), which
    /// is where the data starts, and so where the effective window does.
    fn retention<'a>(
        &'a self,
        cx: TenantContext<'a>,
        now: Timestamp,
        sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(self.oldest_age(cx, now, sources))
    }

    /// The streams are the rule's, asked once for each set of them.
    fn retention_reads_sources(&self) -> bool {
        true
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

    /// Graylog has no replay of its own that stores nothing.
    fn native<'a>(
        &'a self,
        cx: TenantContext<'a>,
        _request: &'a NativeRequest,
    ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
        let tenant = cx.tenant.label.tenant.clone();
        Box::pin(async move {
            Err(unsupported(
                &tenant,
                "Graylog has no native backtest: its definitions are replayed from the search API",
            ))
        })
    }
}

// ---- failures ----

/// The mark of an [`ConnectorError::Authentication`] `detail` that names the
/// streams the credential may not read, ids separated by commas.
const STREAM_PERMISSION: &str = "stream_permission:";

/// The ids of the streams Graylog's `403 MissingStreamPermission` names: only
/// 24 lower-case hex digits are kept, so no other text of the answer is.
fn denied_streams_of(body: &[u8]) -> Option<Vec<String>> {
    let body: Value = serde_json::from_slice(body).ok()?;
    if body.get("type").and_then(Value::as_str) != Some("MissingStreamPermission") {
        return None;
    }
    let ids: Vec<String> = body
        .get("streams")?
        .as_array()?
        .iter()
        .filter_map(Value::as_str)
        .filter(|id| {
            id.len() == 24
                && id
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        })
        .map(str::to_owned)
        .collect();
    (!ids.is_empty()).then_some(ids)
}

/// The streams `error` says the credential may not read: ids only, in the
/// order Graylog named them.
#[must_use]
pub fn denied_streams(error: &ConnectorError) -> Vec<String> {
    match error {
        ConnectorError::Authentication {
            detail: Some(detail),
            ..
        } => detail
            .strip_prefix(STREAM_PERMISSION)
            .map(|ids| ids.split(',').map(str::to_owned).collect())
            .unwrap_or_default(),
        _ => Vec::new(),
    }
}

/// What went wrong with an answer, in fixed words: the class and the status,
/// never the tenant's text.
fn failure(tenant: &str, what: &str, status: u16) -> ConnectorError {
    match status {
        401 | 403 => ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(status),
            format!("Graylog refused the credential for the {what} on {tenant} (HTTP {status})"),
        ),
        status if is_inconclusive(status) => ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Graylog answered the {what} on {tenant} with HTTP {status}"),
            None,
        ),
        status => ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("Graylog refused the {what} on {tenant} (HTTP {status})"),
            None,
        ),
    }
}

/// A search that got no answer in time: the tenant is there, the query took
/// longer than it gives a search.
fn timed_out(tenant: &str, what: &str) -> ConnectorError {
    ConnectorError::inconclusive(
        PLATFORM,
        tenant,
        504,
        format!("Graylog did not answer the {what} on {tenant} in time"),
        None,
    )
}

/// A refusal of the backtester's own, in fixed words.
fn unsupported(tenant: &str, message: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("{message} (graylog '{tenant}')"),
        None,
    )
}

/// An answer that is not the shape its API has.
fn unreadable(tenant: &str, what: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("Graylog answered the {what} on {tenant} with a body that cannot be read"),
        None,
    )
}

// ---- sending ----

/// What one send came to: an answer, or the server's own limit (a `504`, or
/// the request's timeout).
enum Fetched {
    Answer(Answer),
    Cut,
}

/// What one attempt came to.
enum Sent {
    Done(Fetched),
    /// Refused for a rate or a gateway: the status and its `Retry-After`.
    Limited(u16, Option<String>),
}

/// An answer's JSON and whether it is `partial`, or that the search was cut.
enum Reply {
    Cut,
    Body { body: Value, partial: bool },
}

/// The ids of the stream aliases a rule reads: `aliases`, else the tenant's
/// `streams`, each through the tenant's `stream_ids` table, **and only through
/// it**: deploy refuses an alias the table lacks, a 24-hex id included, so the
/// replay of a rule deploy refuses is refused too (the query runner's
/// `resolve_streams` accepts a raw id for `--index`).
fn stream_ids(cx: TenantContext<'_>, aliases: &[String]) -> Result<Vec<String>, ConnectorError> {
    let names: Vec<String> = if aliases.is_empty() {
        cx.tenant.strings("streams")
    } else {
        aliases.to_vec()
    };
    let table = cx.tenant.table("stream_ids");
    let mut ids = Vec::new();
    let mut unknown = Vec::new();
    for name in &names {
        match table.iter().find(|(alias, _)| alias == name) {
            Some((_, id)) => ids.push(id.clone()),
            None => unknown.push(name.as_str()),
        }
    }
    if unknown.is_empty() {
        return Ok(ids);
    }
    let tenant = &cx.tenant.label.tenant;
    Err(ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!(
            "graylog_alias_unknown: stream alias(es) {} are not in tenant {tenant}'s stream_ids \
             table",
            unknown.join(", ")
        ),
        None,
    ))
}

/// Graylog's `timeunit` for a bin of `width`, when one request can count every
/// bin of a span: the width is a whole number of seconds that divides a day and
/// the span starts on a multiple of it from a UTC midnight, so that the buckets
/// Graylog keys on multiples of the width are the bins. `None` keeps one
/// request per bin.
fn bucket_unit(width: SignedDuration, start: Timestamp) -> Option<String> {
    const DAY: i64 = 86_400;
    let seconds = width.as_secs();
    if width.subsec_nanos() != 0 || seconds <= 0 || DAY % seconds != 0 {
        return None;
    }
    if start.as_second().checked_rem(seconds)? != 0 || start.subsec_nanosecond() != 0 {
        return None;
    }
    Some(if seconds % DAY == 0 {
        format!("{}d", seconds / DAY)
    } else if seconds % 3600 == 0 {
        format!("{}h", seconds / 3600)
    } else if seconds % 60 == 0 {
        format!("{}m", seconds / 60)
    } else {
        format!("{seconds}s")
    })
}

/// The most buckets one request may ask for: Graylog's grouping limit, with
/// room to spare.
const MAX_BUCKETS: i64 = 9_000;

/// The length of the chunk one bucketed request covers: a day, or fewer whole
/// bins when a day of them would hold more than [`MAX_BUCKETS`], so that a
/// chunk starts on the bin's grid and its answer is never cut by a limit.
fn bucket_chunk(width: SignedDuration) -> SignedDuration {
    const DAY: i64 = 86_400;
    let bins = (DAY / width.as_secs().max(1)).clamp(1, MAX_BUCKETS);
    SignedDuration::from_secs(bins.saturating_mul(width.as_secs()))
}

/// `to` of an absolute range that includes it: `end` less a millisecond.
fn last_instant(window: TimeWindow) -> Option<Timestamp> {
    window
        .end
        .checked_sub(SignedDuration::from_millis(1))
        .ok()
        .filter(|last| *last >= window.start)
}

fn timerange(window: TimeWindow, last: Timestamp) -> Value {
    json!({"type": "absolute", "from": utc_z(window.start), "to": utc_z(last)})
}

/// A digest of the tenant's name, so the pacer holds no name.
fn key_of(tenant: &str) -> u64 {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let mut hasher = DefaultHasher::new();
    tenant.hash(&mut hasher);
    hasher.finish()
}

impl GraylogBacktest {
    /// `body` posted to `path`, through the pacer. The loop is ours: the
    /// transport sends these `POST`s once, and each resend of a rate limit's
    /// refusal takes its own place in the window.
    async fn post(
        &self,
        cx: TenantContext<'_>,
        path: &str,
        body: &Value,
        what: &str,
    ) -> Result<Reply, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let base = cx
            .tenant
            .secret("url")?
            .expose()
            .trim_end_matches('/')
            .to_owned();
        cx.tenant.secret("token")?;
        let bytes = serde_json::to_vec(body).map_err(|_| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: tenant.clone(),
            message: "the backtest's request cannot be written".into(),
        })?;
        let url = format!("{base}{path}");
        let last = std::sync::atomic::AtomicU16::new(0);
        let fetched = cx
            .tenant
            .http
            .retry
            .wait_out(self.pacer.clock(), cx.cancel, || async {
                match self.send_once(cx, &url, &bytes).await? {
                    Sent::Done(fetched) => Ok::<_, ConnectorError>(Attempt::Done(fetched)),
                    Sent::Limited(status, retry_after) => {
                        last.store(status, std::sync::atomic::Ordering::Relaxed);
                        Ok(Attempt::RateLimited(retry_after))
                    }
                }
            })
            .await?;
        let answer = match fetched {
            Some(Fetched::Answer(answer)) => answer,
            Some(Fetched::Cut) => return Ok(Reply::Cut),
            None => {
                return Err(failure(
                    &tenant,
                    what,
                    last.load(std::sync::atomic::Ordering::Relaxed),
                ));
            }
        };
        if !(200..300).contains(&answer.status) {
            if answer.status == 403
                && let Some(ids) = denied_streams_of(&answer.body)
            {
                return Err(ConnectorError::Authentication {
                    platform: PLATFORM.to_owned(),
                    tenant,
                    message: format!(
                        "Graylog refused the {what}: the credential has no read permission \
                         on stream {} (HTTP 403)",
                        ids.join(", ")
                    ),
                    detail: Some(format!("{STREAM_PERMISSION}{}", ids.join(","))),
                    status: Some(answer.status),
                });
            }
            if answer.status == 400 && timeunit_unmapped(&answer.body) {
                return Err(ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    Some(answer.status),
                    format!("Graylog refused the {what} on {tenant} (HTTP 400)"),
                    Some(TIMEUNIT_UNMAPPED.to_owned()),
                ));
            }
            return Err(failure(&tenant, what, answer.status));
        }
        let body: Value =
            serde_json::from_slice(&answer.body).map_err(|_| unreadable(&tenant, what))?;
        let partial =
            !crate::completeness::listed_errors(body.get("errors").and_then(Value::as_array))
                .is_complete();
        Ok(Reply::Body { body, partial })
    }

    /// One send: a place in the window, then the request.
    async fn send_once(
        &self,
        cx: TenantContext<'_>,
        url: &str,
        bytes: &[u8],
    ) -> Result<Sent, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        self.pacer.wait(key_of(&tenant), cx.cancel).await?;
        let token = cx.tenant.secret("token")?;
        let request = cx
            .http
            .request(crate::transport::Method::POST, url)
            .header("Accept", "application/json")
            .header("Content-Type", "application/json")
            .header("X-Requested-By", REQUESTED_BY)
            .basic_auth(token.expose(), Some("token"))
            // A query only reads, so it is not a write the tenant took; and
            // it is never `.idempotent()`: the transport sends it once.
            .read_only()
            .body(bytes.to_vec())
            .build()
            .map_err(|error| ConnectorError::Setup {
                platform: PLATFORM.into(),
                tenant: tenant.clone(),
                message: error.describe(),
            })?;
        let credentials = Credentials::of(&request);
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
}

/// Whether a `400`'s body is Graylog 6.3 refusing a grouping's `timeunit`
/// (`Unable to map property timeunit`): the one text of an answer that is read,
/// as a fixed phrase and never kept.
fn timeunit_unmapped(body: &[u8]) -> bool {
    serde_json::from_slice::<Value>(body)
        .ok()
        .and_then(|body| {
            body.get("message")
                .and_then(Value::as_str)
                .map(|message| message.starts_with("Unable to map property timeunit"))
        })
        .unwrap_or(false)
}

/// Whether `error` is the refusal [`TIMEUNIT_UNMAPPED`] marks.
fn is_timeunit_unmapped(error: &ConnectorError) -> bool {
    matches!(
        error,
        ConnectorError::Refused { detail: Some(detail), .. } if detail == TIMEUNIT_UNMAPPED
    )
}

// ---- reading answers ----

/// One cell of a row as the text a group key holds: strings as they are,
/// other scalars as written; `None` for a value Graylog left out (`-`) or null.
fn cell(value: &Value) -> Option<String> {
    match value {
        Value::Null => None,
        Value::String(text) if text == "-" => None,
        Value::String(text) => Some(text.clone()),
        other => Some(other.to_string()),
    }
}

/// The schema of an answer: each entry's `field` and `function`.
fn schema(body: &Value) -> Vec<(Option<String>, Option<String>)> {
    body.get("schema")
        .and_then(Value::as_array)
        .map(|entries| {
            entries
                .iter()
                .map(|entry| {
                    let text =
                        |key: &str| entry.get(key).and_then(Value::as_str).map(str::to_owned);
                    (text("field"), text("function"))
                })
                .collect()
        })
        .unwrap_or_default()
}

/// The data rows of an answer, each a list of cells; `None` when `datarows`
/// is not a list of lists.
fn datarows(body: &Value) -> Option<Vec<&Vec<Value>>> {
    match body.get("datarows") {
        None => Some(Vec::new()),
        Some(Value::Array(rows)) => rows.iter().map(Value::as_array).collect(),
        Some(_) => None,
    }
}

/// What one page of a window came to.
enum Page {
    /// The window's rows, all of them (and whether the answer was partial).
    Done {
        rows: Vec<Observation>,
        partial: bool,
    },
    /// Its pages filled the result window: more may follow.
    Full {
        rows: Vec<Observation>,
        partial: bool,
    },
    /// The search was cut short.
    Cut,
}

impl GraylogBacktest {
    fn only_lucene(tenant: &str, language: LanguageId) -> Result<(), ConnectorError> {
        if language == LanguageId::Lucene {
            Ok(())
        } else {
            Err(unsupported(
                tenant,
                "Graylog's backtest replays Lucene queries only",
            ))
        }
    }

    /// Where the data of the rule's streams (the tenant's default when it names
    /// none) starts, as an age within [`OLDEST_HORIZON`]: the **youngest** of
    /// their oldest messages, because a rule has data only from the day every
    /// stream it reads has some, and an old stream must not hide a young one
    /// (its early runs would read as quiet days). One search for each stream,
    /// with no query filter (the data-presence count's scope), sorted by time
    /// with a page of one. A stream with no message in that time has no start
    /// and is left out; `None` when none has, or no stream is named to ask.
    ///
    /// # Errors
    ///
    /// The tenant's: a refused search, a cut or partial answer for any stream
    /// (the retention is then unknown, the rule measured all the same).
    async fn oldest_age(
        &self,
        cx: TenantContext<'_>,
        now: Timestamp,
        aliases: &[String],
    ) -> Result<Option<Duration>, ConnectorError> {
        let streams = stream_ids(cx, aliases)?;
        let window = TimeWindow {
            start: now - OLDEST_HORIZON,
            end: now,
        };
        let mut starts = Vec::new();
        for stream in &streams {
            starts.extend(self.oldest_message(cx, stream, window).await?);
        }
        // The data of the rule starts where the last stream's does.
        let Some(start) = starts.into_iter().max() else {
            return Ok(None);
        };
        let age = u64::try_from(now.duration_since(start).as_secs()).unwrap_or(0);
        Ok(Some(Duration::from_secs(
            age.div_ceil(AGE_STEP_SECS).saturating_mul(AGE_STEP_SECS),
        )))
    }

    /// The time of the oldest message of `stream` in `window`; `None` when it
    /// holds none.
    async fn oldest_message(
        &self,
        cx: TenantContext<'_>,
        stream: &str,
        window: TimeWindow,
    ) -> Result<Option<Timestamp>, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let Some(last) = last_instant(window) else {
            return Ok(None);
        };
        let body = json!({
            "query": MATCH_ALL,
            "streams": [stream],
            "timerange": timerange(window, last),
            "fields": ["timestamp"],
            "sort": "timestamp",
            "sort_order": "asc",
            "from": 0,
            "size": 1,
        });
        let (body, partial) = match self
            .post(cx, MESSAGES_PATH, &body, "message search")
            .await?
        {
            Reply::Cut => return Err(timed_out(&tenant, "message search")),
            Reply::Body { body, partial } => (body, partial),
        };
        if partial {
            return Err(ConnectorError::inconclusive(
                PLATFORM,
                &tenant,
                200,
                format!("Graylog answered the message search on {tenant} in part"),
                None,
            ));
        }
        let raw = datarows(&body).ok_or_else(|| unreadable(&tenant, "message search"))?;
        let Some(first) = raw.first() else {
            return Ok(None);
        };
        let index = schema(&body)
            .iter()
            .position(|(field, _)| field.as_deref() == Some("timestamp"))
            .ok_or_else(|| unreadable(&tenant, "message search"))?;
        first
            .get(index)
            .and_then(Value::as_str)
            .and_then(|text| text.parse().ok())
            .map(Some)
            .ok_or_else(|| unreadable(&tenant, "message search"))
    }

    async fn read_rows(
        &self,
        cx: TenantContext<'_>,
        request: &RowsRequest,
    ) -> Result<Rows, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        Self::only_lucene(&tenant, request.language)?;
        if request.clock != Clock::Event {
            return Err(unsupported(
                &tenant,
                "Graylog's backtest reads on the message's timestamp only",
            ));
        }
        let streams = stream_ids(cx, &request.scope)?;
        let mut fields = vec!["timestamp".to_owned()];
        for column in &request.columns {
            if !fields.contains(column) {
                fields.push(column.clone());
            }
        }
        let mut out = Rows::default();
        let mut queue = VecDeque::from([request.span]);
        let mut parts = Parts::new(queue.len());
        let mut read_any = false;
        while let Some(window) = queue.pop_front() {
            let Some(last) = last_instant(window) else {
                parts.add(Extent::whole());
                continue;
            };
            let page = self
                .window_rows(cx, request, &streams, &fields, window, last)
                .await?;
            let (rows, partial, full) = match page {
                Page::Done { rows, partial } => (rows, partial, false),
                Page::Full { rows, partial } => (rows, partial, true),
                // The window is left unread, which says so.
                Page::Cut if read_any => break,
                Page::Cut => return Err(timed_out(&tenant, "message search")),
            };
            if full {
                // One millisecond is the resolution of a timestamp: what it
                // holds past the window is lost, and said so.
                let width = window.end.duration_since(window.start);
                if width > SignedDuration::from_millis(1) && parts.halve() {
                    let middle = window.start + width / 2;
                    let middle =
                        Timestamp::from_millisecond(middle.as_millisecond()).unwrap_or(middle);
                    let middle = middle.max(window.start + SignedDuration::from_millis(1));
                    queue.push_front(TimeWindow {
                        start: middle,
                        end: window.end,
                    });
                    queue.push_front(TimeWindow {
                        start: window.start,
                        end: middle,
                    });
                    continue;
                }
            }
            read_any = true;
            out.observations.extend(rows);
            let capped = out.observations.len() > self.caps.max_rows;
            out.observations.truncate(self.caps.max_rows);
            parts.add(Extent::of(partial, full || capped));
            if capped {
                break;
            }
        }
        let extent = parts.extent();
        out.partial = extent.partial();
        out.truncated = extent.truncated();
        Ok(out)
    }

    /// The pages of one window, until a short page, or until the result
    /// window is full.
    async fn window_rows(
        &self,
        cx: TenantContext<'_>,
        request: &RowsRequest,
        streams: &[String],
        fields: &[String],
        window: TimeWindow,
        last: Timestamp,
    ) -> Result<Page, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let mut rows = Vec::new();
        let mut partial = false;
        let mut offset = 0_usize;
        loop {
            let size = self.caps.page.min(self.caps.result_window - offset).max(1);
            let body = json!({
                "query": request.text,
                "streams": streams,
                "timerange": timerange(window, last),
                "fields": fields,
                "sort": TIEBREAK_SORT,
                "sort_order": "asc",
                "from": offset,
                "size": size,
            });
            let (body, page_partial) = match self
                .post(cx, MESSAGES_PATH, &body, "message search")
                .await?
            {
                Reply::Cut => return Ok(Page::Cut),
                Reply::Body { body, partial } => (body, partial),
            };
            partial |= page_partial;
            let raw = datarows(&body).ok_or_else(|| unreadable(&tenant, "message search"))?;
            let names: Vec<Option<String>> =
                schema(&body).into_iter().map(|(field, _)| field).collect();
            let position = |name: &str| {
                names
                    .iter()
                    .position(|field| field.as_deref() == Some(name))
            };
            if !raw.is_empty() {
                for name in fields {
                    if position(name).is_none() {
                        return Err(unsupported(
                            &tenant,
                            &format!("Graylog did not return the field {name:?}"),
                        ));
                    }
                }
            }
            let at = position("timestamp");
            for row in &raw {
                let time: Timestamp = at
                    .and_then(|index| row.get(index))
                    .and_then(Value::as_str)
                    .and_then(|text| text.parse().ok())
                    .ok_or_else(|| unreadable(&tenant, "message search"))?;
                // The window is half-open: a message at `end` (or before
                // `start`) belongs to the neighbour's.
                if time < window.start || time >= window.end {
                    continue;
                }
                // A message without a group-by field is in no group: Graylog's
                // own aggregation leaves it out, so the rows do too.
                let group: Option<Vec<String>> = request
                    .columns
                    .iter()
                    .map(|column| {
                        position(column)
                            .and_then(|index| row.get(index))
                            .and_then(cell)
                    })
                    .collect();
                if let Some(group) = group {
                    rows.push(Observation::new(time).with_group(group));
                }
            }
            offset += raw.len();
            // A short page is not the last: the answer has no total, and a
            // vendor cap on `size` would cut it silently. Only an empty page is.
            if raw.is_empty() {
                rows.sort_by_key(|row| row.at);
                return Ok(Page::Done { rows, partial });
            }
            if offset >= self.caps.result_window {
                rows.sort_by_key(|row| row.at);
                return Ok(Page::Full { rows, partial });
            }
        }
    }

    async fn read_bins(
        &self,
        cx: TenantContext<'_>,
        request: &BinsRequest,
    ) -> Result<Bins, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        Self::only_lucene(&tenant, request.language)?;
        if request.clock != Clock::Event {
            return Err(unsupported(
                &tenant,
                "Graylog's backtest reads on the message's timestamp only",
            ));
        }
        let width = SignedDuration::try_from(request.bin)
            .ok()
            .filter(|width| width.as_secs() > 0)
            .ok_or_else(|| unsupported(&tenant, "a bin must be at least a second"))?;
        let streams = stream_ids(cx, &request.scope)?;
        let mut run = BinRun {
            request,
            streams: &streams,
            width,
            sent: 0,
            out: Bins::default(),
        };
        let unit = if request.columns.is_empty() {
            bucket_unit(width, request.span.start)
        } else {
            None
        };
        let Some(unit) = unit else {
            self.per_bin(cx, &mut run, request.span).await?;
            return Ok(run.out);
        };
        // One request a chunk of the span: its `timestamp` in buckets of the
        // bin's width.
        let chunk = bucket_chunk(width);
        let mut start = request.span.start;
        while start < request.span.end {
            let end = start
                .checked_add(chunk)
                .map_or(request.span.end, |end| end.min(request.span.end));
            let window = TimeWindow { start, end };
            start = end;
            if matches!(
                self.bucketed(cx, &mut run, window, &unit).await?,
                Flow::Stop
            ) {
                break;
            }
        }
        Ok(run.out)
    }

    /// The bins of `window` from one request counting its `timestamp` in
    /// buckets of `unit`. A bucket that holds messages but is not on the bin's
    /// grid or not in the window (Graylog keyed it on another clock) is never
    /// dropped: the window is read a request per bin instead.
    async fn bucketed(
        &self,
        cx: TenantContext<'_>,
        run: &mut BinRun<'_>,
        window: TimeWindow,
        unit: &str,
    ) -> Result<Flow, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let Some(last) = last_instant(window) else {
            return Ok(Flow::Go);
        };
        if run.sent >= self.caps.max_bins {
            run.out.truncated = true;
            return Ok(Flow::Stop);
        }
        run.sent += 1;
        let counted = self
            .aggregate(
                cx,
                &run.request.text,
                run.streams,
                &run.request.columns,
                (window, last),
                Some(unit),
            )
            .await?;
        let Some(counted) = counted else {
            if run.sent == 1 {
                return Err(timed_out(&tenant, "aggregation"));
            }
            run.out.truncated = true;
            return Ok(Flow::Stop);
        };
        let seconds = run.width.as_secs();
        // A bucket is on the grid at a whole second that is a multiple of the
        // width: a key with a fraction of a second is another clock's.
        let on_grid = |at: Timestamp| {
            at.subsec_nanosecond() == 0 && at.as_second().checked_rem(seconds) == Some(0)
        };
        let misplaced = counted.rows.iter().any(|(at, _, count)| {
            *count > 0 && at.is_none_or(|at| !on_grid(at) || at < window.start || at >= window.end)
        });
        if misplaced {
            return self.per_bin(cx, run, window).await;
        }
        run.out.partial |= counted.partial;
        run.out
            .bins
            .extend(counted.rows.into_iter().filter_map(|(at, group, count)| {
                at.filter(|_| count > 0).map(|start| Bin {
                    start,
                    count,
                    group,
                })
            }));
        Ok(self.within_rows(&mut run.out))
    }

    /// The bins of `window` a request each.
    async fn per_bin(
        &self,
        cx: TenantContext<'_>,
        run: &mut BinRun<'_>,
        window: TimeWindow,
    ) -> Result<Flow, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let mut start = window.start;
        while start < window.end {
            let end = start
                .checked_add(run.width)
                .map_or(window.end, |end| end.min(window.end));
            if run.sent >= self.caps.max_bins {
                run.out.truncated = true;
                return Ok(Flow::Stop);
            }
            let bin = TimeWindow { start, end };
            start = end;
            let Some(last) = last_instant(bin) else {
                continue;
            };
            run.sent += 1;
            let counted = self
                .aggregate(
                    cx,
                    &run.request.text,
                    run.streams,
                    &run.request.columns,
                    (bin, last),
                    None,
                )
                .await?;
            let Some(counted) = counted else {
                if run.sent == 1 {
                    return Err(timed_out(&tenant, "aggregation"));
                }
                run.out.truncated = true;
                return Ok(Flow::Stop);
            };
            run.out.partial |= counted.partial;
            run.out.truncated |= counted.truncated;
            run.out
                .bins
                .extend(counted.rows.into_iter().map(|(_, group, count)| Bin {
                    start: bin.start,
                    count,
                    group,
                }));
            if matches!(self.within_rows(&mut run.out), Flow::Stop) {
                return Ok(Flow::Stop);
            }
        }
        Ok(Flow::Go)
    }

    /// The answer holds at most `max_rows` bins, as a rows answer does.
    fn within_rows(&self, out: &mut Bins) -> Flow {
        if out.bins.len() > self.caps.max_rows {
            out.bins.truncate(self.caps.max_rows);
            out.truncated = true;
            Flow::Stop
        } else {
            Flow::Go
        }
    }

    async fn read_source(
        &self,
        cx: TenantContext<'_>,
        request: &SourceRequest,
    ) -> Result<SourceEvents, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        Self::only_lucene(&tenant, request.language)?;
        // The rule's own streams, else those its source filter names, else
        // the tenant's (`stream_ids` falls back on an empty list).
        let named: &[String] = match request.origin {
            // The rule names none: the tenant's default streams.
            SourceOrigin::TenantDefault => &[],
            _ if request.scope.is_empty() => &request.filter.sources,
            _ => &request.scope,
        };
        let streams = stream_ids(cx, named)?;
        // Data presence counts the rule's source only, never its detection
        // logic (spec, "Data presence"): the messages of its streams, with no
        // query filter. With no stream there is no source to count, and the
        // answer is "cannot say", never 0 (an unfiltered count would read
        // every stream the token may search).
        if streams.is_empty() {
            return Err(unsupported(
                &tenant,
                "the rule names no stream and the tenant has none, so its source cannot be counted",
            ));
        }
        let Some(last) = last_instant(request.span) else {
            return Ok(SourceEvents::default());
        };
        let Some(counted) = self
            .aggregate(cx, MATCH_ALL, &streams, &[], (request.span, last), None)
            .await?
        else {
            return Err(timed_out(&tenant, "source count"));
        };
        Ok(SourceEvents {
            events: counted.rows.iter().map(|(_, _, count)| count).sum(),
            partial: counted.partial || counted.truncated,
        })
    }

    /// Whether `tenant`'s groupings are known to take no `timeunit`.
    fn lacks_timeunit(&self, tenant: &str) -> bool {
        self.without_timeunit
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .contains(&key_of(tenant))
    }

    fn set_lacks_timeunit(&self, tenant: &str) {
        self.without_timeunit
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(key_of(tenant));
    }

    /// The count of the whole of `window`, or of each bucket of `bucket` in
    /// it, from one `POST /api/views/search/sync`: a pivot with one `count()`
    /// series and, for buckets, one `time` row grouping on `timestamp`. The
    /// rows are what [`Self::aggregate`] gives for the same request: a bucket
    /// by its start, or the one count of the whole. `None` when the search was
    /// cut short.
    async fn pivot(
        &self,
        cx: TenantContext<'_>,
        text: &str,
        streams: &[String],
        (window, last): (TimeWindow, Timestamp),
        bucket: Option<&str>,
    ) -> Result<Option<Counted>, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let row_groups: Vec<Value> = bucket
            .map(|unit| {
                json!({
                    "type": "time",
                    "fields": [WHOLE_COUNT_GROUP.0],
                    "interval": {"type": "timeunit", "timeunit": unit},
                })
            })
            .into_iter()
            .collect();
        let mut query = json!({
            "id": PIVOT_QUERY,
            "query": {"type": "elasticsearch", "query_string": text},
            "timerange": timerange(window, last),
            "search_types": [{
                "id": PIVOT_SEARCH_TYPE,
                "type": "pivot",
                "series": [{"type": "count", "id": PIVOT_COUNT}],
                "row_groups": row_groups,
                "column_groups": [],
                "rollup": true,
                "sort": [],
            }],
        });
        if !streams.is_empty() {
            query["filter"] = json!({
                "type": "or",
                "filters": streams
                    .iter()
                    .map(|id| json!({"type": "stream", "id": id}))
                    .collect::<Vec<_>>(),
            });
        }
        let body = json!({"queries": [query]});
        let body = match self.post(cx, SEARCH_PATH, &body, "aggregation").await? {
            Reply::Cut => return Ok(None),
            Reply::Body { body, .. } => body,
        };
        if body.pointer("/execution/done").and_then(Value::as_bool) == Some(false) {
            return Ok(None);
        }
        let result = body.pointer(&format!("/results/{PIVOT_QUERY}"));
        // A search that failed (a query Graylog cannot parse) answers `200`
        // with `errors` and no result: the refusal a `400` of the aggregate
        // endpoint is. With a result, `errors` make it partial.
        let counted = result
            .and_then(|result| result.pointer(&format!("/search_types/{PIVOT_SEARCH_TYPE}")))
            .filter(|counted| !counted.is_null());
        let Some(counted) = counted else {
            return Err(failure(&tenant, "aggregation", 400));
        };
        let partial = result
            .and_then(|result| result.get("errors"))
            .and_then(Value::as_array)
            .is_some_and(|errors| !errors.is_empty());
        let rows = pivot_counts(counted, bucket.is_some())
            .ok_or_else(|| unreadable(&tenant, "aggregation"))?;
        Ok(Some(Counted {
            rows,
            partial,
            truncated: false,
        }))
    }

    /// One `POST /api/search/aggregate`: the count per group over `window`.
    /// `None` when the search was cut short.
    async fn aggregate(
        &self,
        cx: TenantContext<'_>,
        text: &str,
        streams: &[String],
        columns: &[String],
        (window, last): (TimeWindow, Timestamp),
        bucket: Option<&str>,
    ) -> Result<Option<Counted>, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        if columns.is_empty() && self.lacks_timeunit(&tenant) {
            return self.pivot(cx, text, streams, (window, last), bucket).await;
        }
        let groups: Vec<Value> = if let (Some(timeunit), true) = (bucket, columns.is_empty()) {
            // One answer holds a bucket per `timeunit` of the window.
            vec![json!({"field": WHOLE_COUNT_GROUP.0, "timeunit": timeunit})]
        } else if columns.is_empty() {
            let (field, timeunit) = WHOLE_COUNT_GROUP;
            vec![json!({"field": field, "timeunit": timeunit})]
        } else {
            columns
                .iter()
                .map(|field| json!({"field": field, "limit": self.caps.group_limit}))
                .collect()
        };
        let body = json!({
            "query": text,
            "streams": streams,
            "timerange": timerange(window, last),
            "group_by": groups,
            "metrics": [{"function": "count"}],
        });
        let reply = match self
            .post(cx, "/api/search/aggregate", &body, "aggregation")
            .await
        {
            // Graylog 6.3: remember it, and ask the search API instead.
            Err(error) if columns.is_empty() && is_timeunit_unmapped(&error) => {
                self.set_lacks_timeunit(&tenant);
                return self.pivot(cx, text, streams, (window, last), bucket).await;
            }
            other => other?,
        };
        let (body, partial) = match reply {
            Reply::Cut => return Ok(None),
            Reply::Body { body, partial } => (body, partial),
        };
        let entries = schema(&body);
        let count_at = entries
            .iter()
            .position(|(_, function)| {
                function
                    .as_deref()
                    .is_some_and(|function| COUNT_FUNCTIONS.contains(&function))
            })
            .ok_or_else(|| unreadable(&tenant, "aggregation"))?;
        let mut group_at = Vec::new();
        for column in columns {
            group_at.push(
                entries
                    .iter()
                    .position(|(field, function)| {
                        function.is_none() && field.as_deref() == Some(column.as_str())
                    })
                    .ok_or_else(|| unreadable(&tenant, "aggregation"))?,
            );
        }
        let raw = datarows(&body).ok_or_else(|| unreadable(&tenant, "aggregation"))?;
        if bucket.is_some() && columns.is_empty() {
            return Ok(Some(Counted {
                rows: bucket_counts(&tenant, &entries, &raw, count_at)?,
                partial,
                truncated: false,
            }));
        }
        let mut rows = Vec::new();
        for row in &raw {
            let count = row
                .get(count_at)
                .and_then(Value::as_u64)
                .ok_or_else(|| unreadable(&tenant, "aggregation"))?;
            let group = group_at
                .iter()
                .map(|index| row.get(*index).and_then(cell).unwrap_or_default())
                .collect();
            rows.push((None, group, count));
        }
        // A grouping holds `group_limit` buckets: as many rows as that may be
        // a cut one.
        let truncated = !columns.is_empty() && raw.len() >= self.caps.group_limit;
        if columns.is_empty() {
            // The day buckets of `WHOLE_COUNT_GROUP` are one count of the whole,
            // zero when the query matched no message (no bucket at all).
            let whole = rows
                .iter()
                .fold(0_u64, |sum, (_, _, count)| sum.saturating_add(*count));
            rows = vec![(None, Vec::new(), whole)];
        }
        Ok(Some(Counted {
            rows,
            partial,
            truncated,
        }))
    }
}

/// The id of the query, and of its pivot, in a search request and its answer.
const PIVOT_QUERY: &str = "q";
const PIVOT_SEARCH_TYPE: &str = "count";
/// The series' id: Graylog names the count's column by it.
const PIVOT_COUNT: &str = "count()";

/// The counts of a pivot answer: the buckets of a `time` row grouping by their
/// start (the leaf rows, whose key is the bucket; the rollup row of the whole
/// has an empty key), or the one count of the whole, `0` when no row holds it.
/// `None` for an answer that is not the shape of a pivot.
fn pivot_counts(pivot: &Value, bucketed: bool) -> Option<Vec<Row>> {
    let mut rows = Vec::new();
    for row in pivot.get("rows")?.as_array()? {
        let key = row.get("key")?.as_array()?;
        let count = row
            .get("values")?
            .as_array()?
            .iter()
            .find(|value| {
                value
                    .get("key")
                    .and_then(Value::as_array)
                    .map(Vec::as_slice)
                    == Some(&[json!(PIVOT_COUNT)][..])
            })?
            .get("value")?
            .as_u64()?;
        match (bucketed, key.as_slice()) {
            (true, [start]) => {
                rows.push((
                    Some(start.as_str()?.parse::<Timestamp>().ok()?),
                    Vec::new(),
                    count,
                ));
            }
            (false, []) => return Some(vec![(None, Vec::new(), count)]),
            _ => {}
        }
    }
    Some(if bucketed {
        rows
    } else {
        vec![(None, Vec::new(), 0)]
    })
}

/// The count of each bucket of a `timestamp` grouping, by the bucket's start.
fn bucket_counts(
    tenant: &str,
    entries: &[(Option<String>, Option<String>)],
    raw: &[&Vec<Value>],
    count_at: usize,
) -> Result<Vec<Row>, ConnectorError> {
    let stamp_at = entries
        .iter()
        .position(|(field, function)| {
            function.is_none() && field.as_deref() == Some(WHOLE_COUNT_GROUP.0)
        })
        .ok_or_else(|| unreadable(tenant, "aggregation"))?;
    let mut buckets = Vec::new();
    for row in raw {
        let count = row
            .get(count_at)
            .and_then(Value::as_u64)
            .ok_or_else(|| unreadable(tenant, "aggregation"))?;
        let start = row
            .get(stamp_at)
            .and_then(Value::as_str)
            .and_then(|text| text.parse::<Timestamp>().ok())
            .ok_or_else(|| unreadable(tenant, "aggregation"))?;
        buckets.push((Some(start), Vec::new(), count));
    }
    Ok(buckets)
}

/// Whether a read of bins goes on.
enum Flow {
    Go,
    Stop,
}

/// What one read of bins has so far.
struct BinRun<'a> {
    request: &'a BinsRequest,
    streams: &'a [String],
    width: SignedDuration,
    /// Requests sent.
    sent: usize,
    out: Bins,
}

/// One row of an aggregation: the bucket's start (a bucketed count only), the
/// group (empty for a count of the whole) and the count.
type Row = (Option<Timestamp>, Vec<String>, u64);

/// What one aggregation counted.
struct Counted {
    /// The count of each group (an empty group for a count of the whole), or
    /// of each bucket of a bucketed count: a bucket with no message is not in it.
    rows: Vec<Row>,
    partial: bool,
    truncated: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    #[test]
    fn the_request_waits_longer_than_the_server_does() {
        assert!(REQUEST_TIMEOUT > SERVER_WAIT);
    }

    #[test]
    fn the_last_instant_of_a_window_is_a_millisecond_before_its_end() {
        let window = TimeWindow {
            start: at("2026-12-01T00:00:00Z"),
            end: at("2026-12-01T00:05:00Z"),
        };
        assert_eq!(last_instant(window), Some(at("2026-12-01T00:04:59.999Z")));
    }

    #[test]
    fn a_window_of_one_millisecond_is_its_start_and_one_of_none_is_nothing() {
        let start = at("2026-12-01T00:00:00Z");
        let one = TimeWindow {
            start,
            end: at("2026-12-01T00:00:00.001Z"),
        };
        assert_eq!(last_instant(one), Some(start));
        let none = TimeWindow { start, end: start };
        assert_eq!(last_instant(none), None);
    }

    #[test]
    fn a_cell_left_out_is_not_a_value() {
        assert_eq!(cell(&json!("-")), None);
        assert_eq!(cell(&Value::Null), None);
        assert_eq!(cell(&json!("host-1")), Some("host-1".to_owned()));
        assert_eq!(cell(&json!(4624)), Some("4624".to_owned()));
        assert_eq!(cell(&json!("")), Some(String::new()));
    }

    fn secs(n: i64) -> SignedDuration {
        SignedDuration::from_secs(n)
    }

    /// Each unit Graylog is asked for: the largest of `d`, `h`, `m`, `s` that
    /// holds the width.
    #[test]
    fn a_bin_is_asked_for_in_the_largest_whole_unit() {
        let midnight = at("2026-12-01T00:00:00Z");
        assert_eq!(bucket_unit(secs(86_400), midnight).as_deref(), Some("1d"));
        assert_eq!(bucket_unit(secs(7_200), midnight).as_deref(), Some("2h"));
        assert_eq!(bucket_unit(secs(3_600), midnight).as_deref(), Some("1h"));
        assert_eq!(bucket_unit(secs(300), midnight).as_deref(), Some("5m"));
        assert_eq!(bucket_unit(secs(90), midnight).as_deref(), Some("90s"));
        assert_eq!(bucket_unit(secs(1), midnight).as_deref(), Some("1s"));
    }

    #[test]
    fn a_bin_off_the_grid_has_no_unit() {
        let midnight = at("2026-12-01T00:00:00Z");
        // Not a divisor of a day, on a start that is a multiple of it.
        assert_eq!(bucket_unit(secs(420), at("2026-12-01T00:07:00Z")), None);
        // A divisor of a day, a start that is not a multiple of it.
        assert_eq!(bucket_unit(secs(300), at("2026-12-01T00:01:00Z")), None);
        // Two days is not a divisor of a day.
        assert_eq!(bucket_unit(secs(172_800), midnight), None);
        // A fraction of a second, and no width.
        assert_eq!(
            bucket_unit(SignedDuration::from_millis(1_500), midnight),
            None
        );
        assert_eq!(bucket_unit(secs(0), midnight), None);
        // A start with a fraction of a second.
        assert_eq!(bucket_unit(secs(300), at("2026-12-01T00:00:00.500Z")), None);
    }

    #[test]
    fn a_chunk_is_a_day_or_nine_thousand_bins() {
        assert_eq!(bucket_chunk(secs(300)), secs(86_400));
        assert_eq!(bucket_chunk(secs(10)), secs(86_400));
        assert_eq!(bucket_chunk(secs(9)), secs(81_000));
        assert_eq!(bucket_chunk(secs(1)), secs(9_000));
        assert_eq!(bucket_chunk(secs(86_400)), secs(86_400));
    }

    #[test]
    fn the_pacer_key_is_a_stable_digest_of_the_tenant() {
        assert_eq!(key_of("graylog-prod"), key_of("graylog-prod"));
        assert_ne!(key_of("graylog-prod"), key_of("graylog-dev"));
    }

    /// A bucket's start is the cell of the `timestamp` grouping, wherever the
    /// schema puts it: not another grouping's, nor a metric's over `timestamp`.
    #[test]
    fn a_buckets_start_is_read_from_the_timestamp_grouping() {
        let entry = |field: Option<&str>, function: Option<&str>| {
            (field.map(str::to_owned), function.map(str::to_owned))
        };
        let entries = [
            entry(Some("source"), None),
            entry(Some("timestamp"), Some("latest")),
            entry(Some("timestamp"), None),
            entry(None, Some("count")),
        ];
        let row = vec![
            json!("web-1"),
            json!("2026-12-09T00:00:00.000Z"),
            json!("2026-12-01T00:00:00.000Z"),
            json!(7),
        ];
        assert_eq!(
            bucket_counts("t", &entries, &[&row], 3).unwrap(),
            [(Some(at("2026-12-01T00:00:00Z")), Vec::new(), 7)]
        );
        // A schema with no `timestamp` grouping is unreadable.
        let error = bucket_counts("t", &entries[..2], &[&row], 3).unwrap_err();
        assert!(
            matches!(error, ConnectorError::Refused { .. })
                && error
                    .to_string()
                    .contains("aggregation on t with a body that cannot be read"),
            "{error:?}"
        );
    }

    #[test]
    fn only_a_whole_lower_case_hex_stream_id_is_kept_from_the_denial() {
        let id = "0123456789abcdef01234567";
        let body = serde_json::json!({
            "type": "MissingStreamPermission",
            "streams": [
                "abc",
                "zzzzzzzzzzzzzzzzzzzzzzzz",
                "0123456789ABCDEF01234567",
                id,
                "0123456789abcdef012345678",
                7,
            ],
        });
        assert_eq!(
            denied_streams_of(body.to_string().as_bytes()),
            Some(vec![id.to_owned()])
        );
        let none = serde_json::json!({
            "type": "MissingStreamPermission",
            "streams": ["abc", "zzzzzzzzzzzzzzzzzzzzzzzz"],
        });
        assert_eq!(denied_streams_of(none.to_string().as_bytes()), None);
    }

    #[test]
    fn only_graylog_6_3s_refusal_of_a_timeunit_is_read_as_one() {
        let unmapped = br#"{"type":"RequestError","message":"Unable to map property timeunit.\nKnown properties include: field, limit"}"#;
        assert!(timeunit_unmapped(unmapped));
        // Another 400, or a query that merely says the word.
        assert!(!timeunit_unmapped(
            br#"{"type":"ApiError","message":"query timeunit:1 is not valid"}"#
        ));
        assert!(!timeunit_unmapped(b"Unable to map property timeunit"));
        assert!(!timeunit_unmapped(br#"{"message":7}"#));
    }

    #[test]
    fn a_pivot_is_read_as_one_count_or_as_its_buckets() {
        let value = |n: u64| json!([{"key": ["count()"], "value": n, "rollup": true}]);
        let whole = json!({"rows": [{"key": [], "values": value(42)}]});
        assert_eq!(
            pivot_counts(&whole, false),
            Some(vec![(None, Vec::new(), 42)])
        );
        // No row at all is no message.
        assert_eq!(
            pivot_counts(&json!({"rows": []}), false),
            Some(vec![(None, Vec::new(), 0)])
        );
        let buckets = json!({"rows": [
            {"key": ["2026-12-01T10:00:00.000Z"], "values": value(3)},
            {"key": ["2026-12-01T10:05:00.000Z"], "values": value(0)},
            {"key": [], "values": value(3)},
        ]});
        assert_eq!(
            pivot_counts(&buckets, true),
            Some(vec![
                (Some(at("2026-12-01T10:00:00Z")), Vec::new(), 3),
                (Some(at("2026-12-01T10:05:00Z")), Vec::new(), 0),
            ])
        );
        // Not a pivot: no rows, a count that is no integer, a bucket that is no time.
        assert_eq!(pivot_counts(&json!({}), false), None);
        let fraction =
            json!({"rows": [{"key": [], "values": [{"key": ["count()"], "value": 1.5}]}]});
        assert_eq!(pivot_counts(&fraction, false), None);
        let no_time = json!({"rows": [{"key": ["soon"], "values": value(1)}]});
        assert_eq!(pivot_counts(&no_time, true), None);
        let other_series =
            json!({"rows": [{"key": [], "values": [{"key": ["avg()"], "value": 1}]}]});
        assert_eq!(pivot_counts(&other_series, false), None);
    }
}
