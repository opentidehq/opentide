//! `opentide backtest`'s edge (`specs/backtest.md`, Measuring a rule, Execution
//! plans, Safety and cost; epic #3632): the read-only [`Backtester`] of each
//! platform, which only fetches data (rows, bins, source-event counts, native
//! alerts), the planner ([`plan`]), the executor ([`exec`]) and the cache
//! ([`cache`]).
//!
//! The pure core (schedules, alert models, the simulator, budgets, the gate)
//! is [`opentide_compile::backtest`]; a query's shape is
//! [`opentide_analysis::backtest`]. This module is tier 2 of the layers and the
//! one that sends (decision D1).
//!
//! # The extension point
//!
//! A platform adds `src/backtest/<platform>.rs` (a file per platform, a stub
//! for each of the eleven that have a backtest) holding its [`Backtester`]
//! implementation, and one line in its `impl Platform` (in
//! `src/<platform>.rs`): `fn backtester(&self) -> Option<&dyn Backtester>`. It
//! edits no other file here.
//!
//! **Read-only by construction.** Each platform file declares the endpoints it
//! must never name, `pub(crate) const FORBIDDEN: &[&str]`, and
//! `tests/backtest_read_only.rs` fails when the file's own code names one. The
//! list is the file's own, so no issue edits another's. The one write the spec
//! allows, a Datadog historical job under `native_jobs`, is an entry of that
//! test's `ALLOWED_WRITES`, added with it.
//!
//! **Not `QueryRunner`.** `QueryRequest.limit` is at most
//! [`MAX_QUERY_LIMIT`](crate::connector::MAX_QUERY_LIMIT) (5,000), and a folded
//! replay needs up to 500,000 rows or bins: the requests and answers below
//! carry their own.

use std::time::Duration;

use jiff::Timestamp;
use opentide_analysis::backtest::SourceFilter;
use opentide_compile::Json;
use opentide_compile::backtest::{Alert, Clock, Observation};
use opentide_core::LanguageId;

use crate::connector::{BoxFuture, TenantContext, TimeWindow};
use crate::error::ConnectorError;

tokio::task_local! {
    /// The `execute` call the work belongs to, so that what a dropped request
    /// leaves running is waited for, and reported, by the run it came from.
    pub(crate) static RUN: u64;
}

/// The next run's id (0 is the id outside any `execute`).
pub(crate) static NEXT_RUN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// The id of the run the caller is in: 0 outside an `execute`.
pub(crate) fn run_id() -> u64 {
    RUN.try_with(|id| *id).unwrap_or(0)
}

pub mod cache;
pub mod exec;
pub mod extent;
pub mod kql;
pub mod plan;
pub mod rule;
pub mod slots;

pub mod carbon_black;
pub mod crowdstrike;
pub mod datadog;
pub mod datadog_jobs;
pub mod elastic;
pub mod exabeam;
pub mod google_secops;
pub mod graylog;
pub mod microsoft_defender;
pub mod sentinel;
pub mod sentinel_one;
pub mod splunk;

/// What a platform lets a backtest ask of it: the bounds `opentide` keeps below
/// the vendor's, which the planner (issue 07) reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    /// The longest span one query may cover.
    pub max_span: Duration,
    /// The most rows or bins one answer holds before it is `truncated`.
    pub max_rows: u64,
    /// The longest data window the planner hands one [`Backtester::native`]
    /// request (Elastic's UTC day, SecOps' 14 days); `None` for a platform with
    /// no native plan. The backtester chunks inside it where the vendor's call
    /// is shorter (Elastic's preview has 60 seconds of wall-clock per call and
    /// splits its window into calls itself, reporting each boundary in
    /// `state_resets`).
    pub native_chunk: Option<Duration>,
    /// The most queries in flight at once, below the vendor's limit and shared
    /// with production.
    pub concurrency: u32,
    /// The most queries a minute; `None` when the vendor states none.
    pub per_minute: Option<u32>,
    /// The longest one request to the vendor may wait for its answer (a
    /// Sentinel query waits on the server up to ten minutes). The tenant's
    /// transport must not cut a request sooner: build its client with
    /// [`exec::read_timeout`] ([`crate::backtest_connection`] does), because a
    /// request's own timeout cannot lengthen the client's read timeout.
    pub request_timeout: Duration,
}

/// A row query: the observations whose time falls in `span`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RowsRequest {
    /// Where the rule says it reads, as [`Extracted::scope`](opentide_compile::backtest::Extracted::scope)
    /// gives it (Elastic's `index` patterns, Graylog's `streams` aliases): read
    /// when it is not empty, else the tenant's default, as deploy does. Every
    /// other platform names its sources in the query text and ignores it.
    pub scope: Vec<String>,
    /// The query, as the rule sends it (rebased where the plan needs).
    pub text: String,
    /// Its language.
    pub language: LanguageId,
    /// The span to read.
    pub span: TimeWindow,
    /// The columns the alert model needs, in the order of
    /// [`AlertModel::columns`](opentide_compile::backtest::AlertModel::columns):
    /// the value of `columns[i]` is `Observation.group[i]`.
    pub columns: Vec<String>,
    /// A chunk length the planner suggests when the span is long.
    pub chunk_hint: Option<Duration>,
    /// Which timestamp the span is on: the rule's clock (Sentinel NRT reads on
    /// ingestion time). The planner sets it from the rule's alert model; there
    /// is no default.
    pub clock: Clock,
}

/// What a row query answers.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Rows {
    /// The matching rows, never more than [`Limits::max_rows`].
    pub observations: Vec<Observation>,
    /// A row cap was hit (`lower_bound: truncated`).
    pub truncated: bool,
    /// The platform answered with a partial result (`lower_bound: partial`).
    pub partial: bool,
    /// How long the platform says the request's queries ran, together; `None`
    /// when it did not say.
    pub run_time: Option<Duration>,
}

/// A count query: the matching rows per `bin` of `span` (and per group).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BinsRequest {
    /// Where the rule says it reads, as [`Extracted::scope`](opentide_compile::backtest::Extracted::scope)
    /// gives it (Elastic's `index` patterns, Graylog's `streams` aliases): read
    /// when it is not empty, else the tenant's default, as deploy does. Every
    /// other platform names its sources in the query text and ignores it.
    pub scope: Vec<String>,
    /// The query, as the rule sends it.
    pub text: String,
    /// Its language.
    pub language: LanguageId,
    /// The span to read.
    pub span: TimeWindow,
    /// The columns the alert model needs, in the order of
    /// [`AlertModel::columns`](opentide_compile::backtest::AlertModel::columns).
    pub columns: Vec<String>,
    /// A chunk length the planner suggests when the span is long.
    pub chunk_hint: Option<Duration>,
    /// The width of a bin, the rule's `every`.
    pub bin: Duration,
    /// Which timestamp the span and the bins are on: the rule's clock. The
    /// planner sets it; there is no default.
    pub clock: Clock,
}

/// One bin of a count query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bin {
    /// The start of the bin.
    pub start: Timestamp,
    /// The matching rows in it.
    pub count: u64,
    /// The group the count is of; empty for a count of the whole query.
    pub group: Vec<String>,
}

/// What a count query answers.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Bins {
    /// The bins, never more than [`Limits::max_rows`].
    pub bins: Vec<Bin>,
    /// A row cap was hit.
    pub truncated: bool,
    /// The platform answered with a partial result.
    pub partial: bool,
    /// How long the platform says the request's queries ran, together; `None`
    /// when it did not say.
    pub run_time: Option<Duration>,
}

/// Where a [`SourceRequest`]'s source is named.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SourceOrigin {
    /// In the rule's query text: the request's `filter` names the sources.
    /// Every backtester serves it.
    #[default]
    Query,
    /// In the rule's block (Elastic's `index`, Graylog's `streams`): the
    /// request's `scope` names them, and `filter` holds only what the query
    /// adds (it may be empty). Only a backtester that reads `scope`
    /// ([`Backtester::counts_scope_source`]) serves it; the executor does not
    /// send it to another, and the presence stays unknown.
    Scope,
    /// Nowhere in the rule: it names no source and reads the tenant's default
    /// (`Extracted::reads_tenant_default`: Graylog's default streams,
    /// Elastic's `index` list). `scope` is empty, and the backtester resolves
    /// the default as deploy does; a tenant that sets none leaves the count
    /// unanswered. Served like [`SourceOrigin::Scope`], by a backtester that
    /// says so ([`Backtester::counts_scope_source`]).
    TenantDefault,
}

/// A count of the events of a rule's sources over a span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceRequest {
    /// Where the source is named: the rule's scope wins when the block names
    /// one, as it does in deploy.
    pub origin: SourceOrigin,
    /// Where the rule says it reads, as [`Extracted::scope`](opentide_compile::backtest::Extracted::scope)
    /// gives it (Elastic's `index` patterns, Graylog's `streams` aliases): read
    /// when it is not empty, else the tenant's default, as deploy does. Every
    /// other platform names its sources in the query text and ignores it.
    pub scope: Vec<String>,
    /// The language of the rule's query.
    pub language: LanguageId,
    /// The sources and the query that counts them.
    pub filter: SourceFilter,
    /// The span to count over.
    pub span: TimeWindow,
}

/// What a source count answers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct SourceEvents {
    /// The events over the span, summed over every source.
    pub events: u64,
    /// The platform answered with a partial result.
    pub partial: bool,
}

/// Which call of a chunked native backtest this is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Invocation {
    /// The call's position, from 0.
    pub chunk: u32,
    /// How many calls the backtest makes.
    pub of: u32,
}

/// A native backtest of one chunk: the vendor's engine replays the rule.
#[derive(Debug, Clone, PartialEq)]
pub struct NativeRequest {
    /// The compiled rule, as a deploy sends it to this tenant.
    pub compiled: Json,
    /// The window of this call.
    pub window: TimeWindow,
    /// Which call it is.
    pub invocation: Invocation,
}

/// The alerts a vendor counted in one UTC day, without listing them. A day with
/// none is `0`, a quiet day, never an unknown one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DayCount {
    /// The day's first instant (00:00:00 UTC).
    pub day: Timestamp,
    /// The alerts counted in it.
    pub alerts: u64,
}

/// What a native backtest answers.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct NativeAlerts {
    /// The alerts the vendor's engine raised, each at its own time.
    pub alerts: Vec<Alert>,
    /// The alerts the vendor counted per UTC day without listing them (Elastic's
    /// `date_histogram`), beside `alerts`: a count has no document cap.
    pub counted: Vec<DayCount>,
    /// The preview stopped early (`lower_bound: aborted`).
    pub aborted: bool,
    /// A detection cap was hit (`lower_bound: truncated`).
    pub truncated: bool,
    /// Where the call began without the suppression state of the one before
    /// (`state_reset`).
    pub state_resets: Vec<Timestamp>,
    /// How long the platform says its slowest run of the rule took; `None` when
    /// it did not say.
    pub slowest_run: Option<Duration>,
}

/// Why the sources a rule names cannot be replayed ([`Backtester::scope`]): the
/// result is `unsupported` with this reason, never `unreachable`, and nothing is
/// searched. Fixed words, never the vendor's.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnsupportedScope {
    /// The data view the rule reads could not be read (an error status, an
    /// answer that is not a data view, no answer in time).
    DataViewUnreadable,
    /// The data view defines runtime fields, which a plain search of its
    /// index pattern cannot reproduce.
    DataViewRuntimeFields,
}

impl UnsupportedScope {
    /// The fixed word a result reports as its `reason`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DataViewUnreadable => "data_view_unreadable",
            Self::DataViewRuntimeFields => "data_view_runtime_fields",
        }
    }

    /// The fixed text that says why.
    #[must_use]
    pub const fn text(self) -> &'static str {
        match self {
            Self::DataViewUnreadable => {
                "the data view the rule reads could not be read, so its indices are not known \
                 and the rule cannot be replayed"
            }
            Self::DataViewRuntimeFields => {
                "the data view the rule reads defines runtime fields, which a search of its \
                 index pattern cannot reproduce, so the rule cannot be replayed"
            }
        }
    }
}

impl std::fmt::Display for UnsupportedScope {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.text())
    }
}

/// A platform's read-only backtester: only search, preview and test endpoints
/// (see the module docs). Every method sends to the tenant `cx` names and
/// returns what the platform answered; none counts alerts, which is the
/// simulator's work (and, for [`native`](Backtester::native), the vendor's).
///
/// # The contract with the executor
///
/// - **Resends stay under the backtester's own pace.** The executor paces
///   each request once ([`Limits::per_minute`]) and bounds the requests in
///   flight ([`Limits::concurrency`]); it does not count an attempt a
///   backtester sends again. Sentinel and Elastic resend after a 429, 502,
///   503, 408 or 401 under their own `Pace`, which holds the resend to the
///   vendor's rate; a backtester that resends must do the same, or not at
///   all.
/// - **Failures are the connector's classes.** A credential the tenant does
///   not accept is [`ConnectorError::Authentication`] (the tenant is
///   `unreachable`); [`ConnectorError::Refused`] is a query the tenant will not
///   run. A request that timed out ([`ConnectorError::Timeout`],
///   [`ConnectorError::QueryTimedOut`], [`ConnectorError::Gateway`], a 408)
///   or an answer that cannot be read ([`ConnectorError::Answer`]) is that
///   query's alone; a 429 that persists is the quota.
/// - **A request may wait [`Limits::request_timeout`].** The transport is
///   built with [`exec::read_timeout`].
pub trait Backtester: Send + Sync {
    /// Whether [`source_events`](Backtester::source_events) can count the
    /// events of the sources a rule's block names ([`SourceOrigin::Scope`]), or
    /// of the tenant's default ([`SourceOrigin::TenantDefault`]).
    /// A platform that names its sources in the query alone keeps `false`.
    fn counts_scope_source(&self) -> bool {
        false
    }

    /// The bounds the planner keeps the backtest within.
    fn limits(&self) -> Limits;

    /// How long the tenant keeps the data a rule reads; `None` when it cannot
    /// say. `sources` are the tables, indexes, data views or streams the rule's
    /// query reads ([`SourceFilter::sources`](opentide_analysis::backtest::SourceFilter::sources)),
    /// empty when it names none the backtest can read. A platform that keeps
    /// data per source and can read it (Splunk's indexes) answers for exactly
    /// those, so a rule that reads only a long-retention source is not
    /// `clipped` by a short one; every other ignores `sources`, and
    /// [`retention_reads_sources`](Backtester::retention_reads_sources) says
    /// `false`. `now` is the instant the answer is counted back from: a
    /// platform that reads its oldest record answers that record's age at `now`.
    fn retention<'a>(
        &'a self,
        cx: TenantContext<'a>,
        now: Timestamp,
        sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>>;

    /// Whether [`retention`](Backtester::retention) answers differently for
    /// different `sources`. A caller that asks once per tenant (the command's
    /// cache) asks once per set of sources when it does, and once per tenant
    /// when it does not.
    fn retention_reads_sources(&self) -> bool {
        false
    }

    /// The rows of a query over a span.
    fn rows<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a RowsRequest,
    ) -> BoxFuture<'a, Result<Rows, ConnectorError>>;

    /// The counts of a query per bin over a span.
    fn bins<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a BinsRequest,
    ) -> BoxFuture<'a, Result<Bins, ConnectorError>>;

    /// The events of a rule's sources over a span, for the data presence of a
    /// result.
    fn source_events<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a SourceRequest,
    ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>>;

    /// The sources a replay of a rule reads, from the `scope` its block names
    /// ([`Extracted::scope`](opentide_compile::backtest::Extracted::scope)):
    /// the executor calls it once for each execution that is not native, before
    /// any search, through the same pace, deadline and cancellation, and sends
    /// the requests with what it returns. A platform that names its sources in
    /// the query text, or whose scope is read as written, returns `scope`
    /// unchanged (the default). An `Err(UnsupportedScope)` is a rule this
    /// platform cannot replay: nothing is sent and the result is `unsupported`;
    /// a [`ConnectorError`] is the tenant's (a credential, a cancelled run).
    fn scope<'a>(
        &'a self,
        cx: TenantContext<'a>,
        scope: &'a [String],
    ) -> BoxFuture<'a, Result<Result<Vec<String>, UnsupportedScope>, ConnectorError>> {
        let _ = cx;
        Box::pin(async move { Ok(Ok(scope.to_vec())) })
    }

    /// One chunk of the vendor's own replay (Elastic's rule preview, SecOps'
    /// test rule, Datadog's historical job under `native_jobs`).
    fn native<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a NativeRequest,
    ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>>;

    /// Told, once the tenant is connected (`backtest_connection`), what its
    /// `[tenants.backtest]` makes of the run (`settings`) and which tenant it
    /// is (`tenant`): a backtester whose native plan writes (Datadog's job)
    /// allows it for exactly that tenant when `settings` makes the plan
    /// [`Native::Allowed`](crate::tenant::Native::Allowed), and **withdraws**
    /// any earlier permission otherwise, so a process that connects again after
    /// a configuration change fails closed. The default does nothing.
    ///
    /// The command and the SDK call it right after `backtest_connection`, with
    /// the `Tenant` and the `Backtest` that returned.
    fn configure(&self, _tenant: &crate::tenant::Tenant, _settings: &crate::tenant::Backtest) {}

    /// Waits, for a bounded time, for what the backtester left running on its
    /// own after a request of **this run** was dropped (a cancelled run or an
    /// expired deadline does not stop a historical job's cleanup), and returns
    /// what it could not clean up: the jobs that may remain on a tenant, each
    /// named, for the run to report. The run awaits it before it returns, so a
    /// run that ends on its own leaves no delete pending; another run's work
    /// is not waited for, and a caller outside `execute` (run 0) shares one
    /// list with every other. The wait is bounded, and a process that exits
    /// before it ends (a second Ctrl-C, a hard exit) leaves a job on the
    /// tenant: `datadog_jobs::pending_jobs` names it for the exit path to print.
    ///
    /// The backtest command keeps the process alive while this runs after a
    /// first Ctrl-C (the settle bound, with a line saying jobs are being
    /// cleaned up and that a second Ctrl-C abandons them), never drops the
    /// run, and on a second Ctrl-C or when the wait ends names every
    /// `datadog_jobs::pending_jobs()` on standard error before it exits. It
    /// reads `ExecError::job_may_remain` as the note `job_may_remain` on an
    /// `unreachable` result, through `reason()`, `cause()` and
    /// `job_may_remain()`. The SDKs cancel one backtest through
    /// `BacktestCancel` and await this, so an abort cleans up before the call
    /// settles. The default has nothing to wait for or report.
    fn settle(&self) -> BoxFuture<'_, Vec<String>> {
        Box::pin(async { Vec::new() })
    }
}

/// The platform's own alert store, which `--calibrate` counts a deployed rule's
/// real alerts in (`specs/backtest.md`, Calibration).
pub trait AlertStore: Send + Sync {
    /// The alerts the platform raised for the rule `rule_id` (its UUID or the
    /// vendor id the deployment state records) over `window`.
    fn count<'a>(
        &'a self,
        cx: TenantContext<'a>,
        rule_id: &'a str,
        window: &'a TimeWindow,
    ) -> BoxFuture<'a, Result<u64, ConnectorError>>;

    /// How the alerts of `count`'s query were closed, when the store records
    /// it: `None` when it cannot show it (the default), so that the rule is
    /// counted as it is. The calibration leaves out a rule whose alerts
    /// [`Closures::bulk_closed`] says were closed in bulk.
    fn closures<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _rule_id: &'a str,
        _window: &'a TimeWindow,
    ) -> BoxFuture<'a, Result<Option<Closures>, ConnectorError>> {
        Box::pin(async { Ok(None) })
    }
}

/// The fewest alerts closed in one [`CLOSING_SPAN`] slot that are a bulk close:
/// below it a person closed a few alerts one after the other.
pub const BULK_MIN_ALERTS: u64 = 10;

/// The width in seconds of the slot of the clock that closes are counted in:
/// two alerts closed in the same slot are closed together. The slots start on
/// every multiple of the span, or on every odd multiple of half of it, so that a
/// run of closes lasting half the span or less (a bulk close of thousands of
/// alerts takes seconds) is always in one slot of one of the two layouts.
pub const CLOSING_SPAN: u64 = 120;

/// What an alert store shows of how a rule's alerts were closed, over the
/// alerts `count` counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Closures {
    /// The alerts the rule raised over the window.
    pub alerts: u64,
    /// The most of them that were closed in one [`CLOSING_SPAN`] slot, whenever
    /// the closing happened (a close after the window is a close).
    pub peak: u64,
}

impl Closures {
    /// Whether the rule's alerts were **closed in bulk**: at least
    /// [`BULK_MIN_ALERTS`] of them were closed in one [`CLOSING_SPAN`] slot, and
    /// those are **more than half** of the alerts the rule raised over the
    /// window. Both hold, each at its boundary: 10 closed together is a bulk
    /// close of 10 alerts raised, and 9 is not; half of the alerts is not
    /// "most" of them.
    ///
    /// Such a rule's alerts count how many a person was asked to close, not how
    /// many the engine raised for them to triage, so comparing it with a backtest
    /// hides a bad calibration or invents one.
    #[must_use]
    pub const fn bulk_closed(&self) -> bool {
        self.peak >= BULK_MIN_ALERTS && self.peak.saturating_mul(2) > self.alerts
    }
}

/// The endpoints each platform's backtester must never name: the platform
/// files' own `FORBIDDEN` lists, in one table, in the registry's order of the
/// eleven platforms with a backtest.
pub const DENYLISTS: [(&str, &[&str]); 11] = [
    ("sentinel", sentinel::FORBIDDEN),
    ("microsoft_defender", microsoft_defender::FORBIDDEN),
    ("splunk", splunk::FORBIDDEN),
    ("sentinel_one", sentinel_one::FORBIDDEN),
    ("crowdstrike", crowdstrike::FORBIDDEN),
    ("carbon_black_cloud", carbon_black::FORBIDDEN),
    ("elastic", elastic::FORBIDDEN),
    ("graylog", graylog::FORBIDDEN),
    ("exabeam", exabeam::FORBIDDEN),
    ("google_secops", google_secops::FORBIDDEN),
    ("datadog", datadog::FORBIDDEN),
];

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connector::Platform;

    /// A backtester that answers from its fields.
    struct Fake {
        rows: Rows,
    }

    impl Backtester for Fake {
        fn limits(&self) -> Limits {
            Limits {
                max_span: Duration::from_hours(24),
                max_rows: 500_000,
                native_chunk: None,
                concurrency: 5,
                per_minute: Some(400),
                request_timeout: Duration::from_mins(11),
            }
        }

        fn retention<'a>(
            &'a self,
            _cx: TenantContext<'a>,
            _now: Timestamp,
            _sources: &'a [String],
        ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
            Box::pin(async { Ok(Some(Duration::from_hours(720))) })
        }

        fn rows<'a>(
            &'a self,
            _cx: TenantContext<'a>,
            _request: &'a RowsRequest,
        ) -> BoxFuture<'a, Result<Rows, ConnectorError>> {
            let rows = self.rows.clone();
            Box::pin(async move { Ok(rows) })
        }

        fn bins<'a>(
            &'a self,
            _cx: TenantContext<'a>,
            _request: &'a BinsRequest,
        ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
            Box::pin(async { Ok(Bins::default()) })
        }

        fn source_events<'a>(
            &'a self,
            _cx: TenantContext<'a>,
            _request: &'a SourceRequest,
        ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
            Box::pin(async {
                Ok(SourceEvents {
                    events: 1_840_233,
                    partial: false,
                })
            })
        }

        fn native<'a>(
            &'a self,
            _cx: TenantContext<'a>,
            _request: &'a NativeRequest,
        ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
            Box::pin(async { Ok(NativeAlerts::default()) })
        }
    }

    /// A platform with no backtester, and one that has the fake.
    struct Plain;
    struct WithBacktest(Fake);

    impl Platform for Plain {
        fn id(&self) -> &'static str {
            "plain"
        }
    }

    impl Platform for WithBacktest {
        fn id(&self) -> &'static str {
            "with_backtest"
        }
        fn backtester(&self) -> Option<&dyn Backtester> {
            Some(&self.0)
        }
    }

    fn fake() -> Fake {
        Fake {
            rows: Rows {
                run_time: None,
                observations: vec![Observation::new("2026-12-01T10:00:00Z".parse().unwrap())],
                truncated: true,
                partial: false,
            },
        }
    }

    #[test]
    fn a_platform_has_no_backtester_and_no_alert_store_unless_it_says_so() {
        assert!(Plain.backtester().is_none());
        assert!(Plain.alert_store().is_none());
        assert!(WithBacktest(fake()).backtester().is_some());
        assert!(WithBacktest(fake()).alert_store().is_none());
    }

    #[test]
    fn the_backtester_a_platform_hands_out_is_its_own() {
        let platform = WithBacktest(fake());
        let limits = platform.backtester().unwrap().limits();
        assert_eq!(limits.max_rows, 500_000);
        assert_eq!(limits.concurrency, 5);
        assert_eq!(limits.per_minute, Some(400));
        assert_eq!(limits.native_chunk, None);
        assert_eq!(limits.max_span, Duration::from_hours(24));
    }

    #[test]
    fn a_row_answer_is_beyond_a_query_runners_limit() {
        // A folded replay reads up to 500,000 rows; a QueryRequest holds 5,000.
        assert!(
            fake().limits().max_rows > u64::try_from(crate::connector::MAX_QUERY_LIMIT).unwrap()
        );
    }

    #[test]
    fn the_answers_start_empty() {
        let rows = Rows::default();
        assert!(rows.observations.is_empty() && !rows.truncated && !rows.partial);
        let bins = Bins::default();
        assert!(bins.bins.is_empty() && !bins.truncated && !bins.partial);
        assert_eq!(
            SourceEvents::default(),
            SourceEvents {
                events: 0,
                partial: false
            }
        );
        let native = NativeAlerts::default();
        assert!(native.alerts.is_empty() && !native.aborted && !native.truncated);
        assert!(native.state_resets.is_empty());
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "one pin per platform: the table grows with each platform's list"
    )]
    fn the_denylists_are_the_platform_files_own() {
        let by_platform: std::collections::BTreeMap<_, _> = DENYLISTS.into_iter().collect();
        assert_eq!(by_platform.len(), 11);
        assert_eq!(
            by_platform["graylog"],
            [
                "events/definitions",
                "/execute",
                "create_path",
                "update_path",
                "delete_path",
                "events/notifications",
                "api/streams",
                "api/views",
                "Method::PUT",
                "Method::DELETE",
                "Method::PATCH",
            ]
        );
        assert_eq!(
            by_platform["google_secops"],
            [
                "retrohunts",
                "legacyCreateRetrohunt",
                "legacyUpdateAlert",
                "/cases",
                "/rules",
                "legacyCreateOrUpdateRule",
                "create_request",
                "update_text_request",
                "update_scope_request",
                "deployment_request",
                "archived_request",
                "delete_request",
                ".create(",
                ".update_text(",
                ".update_scope(",
                ".update_deployment(",
                ".set_archived(",
                ".delete(",
                "referenceLists",
                "dataTables",
                "Method::PUT",
                "Method::DELETE",
                "Method::PATCH",
            ]
        );
        assert_eq!(
            by_platform["sentinel"],
            [
                "alertRules",
                "Microsoft.SecurityInsights",
                "incidents",
                "bookmarks",
                "management.azure.com",
                "ARM_ENDPOINT",
                "ARM_SCOPE",
                "ALERT_RULES_API_VERSION",
            ]
        );
        assert_eq!(
            by_platform["splunk"],
            [
                "saved/searches",
                "alerts/fired_alerts",
                "notable_update",
                "services/receivers",
                "data/inputs",
                "configs/conf-",
                "storage/collections",
                "/control",
                "authorization/",
                "authentication/",
            ]
        );
        assert_eq!(
            by_platform["carbon_black_cloud"],
            [
                "watchlistmgr",
                "deploy_report",
                "held_report",
                "watchlist_evaluation",
                "/alerts/",
                "workflow",
                "dismiss",
            ]
        );
        assert_eq!(
            by_platform["crowdstrike"],
            [
                "correlation-rules",
                "create_detection_rule",
                "update_detection_rule",
                "delete_detection_rule",
                "get_rules",
                "/detects/",
                "/incidents/",
                "/alerts/",
                "lookupfiles",
                "/ngsiem-content/",
            ]
        );
    }

    #[test]
    fn sentinel_one_names_its_write_endpoints_by_path() {
        let by_platform: std::collections::BTreeMap<_, _> = DENYLISTS.into_iter().collect();
        assert_eq!(
            by_platform["sentinel_one"],
            [
                "cloud-detection",
                "RULES_PATH",
                "create_update_rule",
                "disable_rule",
                "delete_rule",
                "api/v2.1/threats",
                "agents/actions",
                "api/v2.1/exclusions",
                "api/v2.1/restrictions",
                "firewall-control",
            ]
        );
    }

    #[test]
    fn exabeam_names_its_write_endpoints_and_helpers() {
        let by_platform: std::collections::BTreeMap<_, _> = DENYLISTS.into_iter().collect();
        assert_eq!(
            by_platform["exabeam"],
            [
                "correlation-rules",
                "RULES_PATH",
                "create_rule",
                "update_rule",
                "delete_rule",
                "deploy_rule",
                "rule_call",
                "/threat-center",
                "/cases",
                "/outcomes",
                "Method::PUT",
                "Method::DELETE",
                "Method::PATCH",
            ]
        );
    }

    #[test]
    fn the_elastic_denylist_is_its_own() {
        let by_platform: std::collections::BTreeMap<_, _> = DENYLISTS.into_iter().collect();
        assert_eq!(
            by_platform["elastic"],
            [
                "_bulk_action",
                "fill_gaps",
                "create_rule",
                "update_rule",
                "delete_rule",
                "rule_query",
                ".rules()",
                "Method::PUT",
                "Method::DELETE",
                "Method::PATCH",
                "_bulk",
                "rules/_import",
                "/api/detection_engine/signals",
                "/api/exception_lists",
                "/api/lists",
                "/api/cases",
                "saved_objects",
                "/api/actions",
                "/api/alerting",
                "_run_soon",
                "_ml/",
                "/_doc",
                "/_create",
                "_reindex",
                "_update_by_query",
                "_delete_by_query",
            ]
        );
    }

    #[test]
    fn the_datadog_denylist_is_its_own() {
        let by_platform: std::collections::BTreeMap<_, _> = DENYLISTS.into_iter().collect();
        assert_eq!(
            by_platform["datadog"],
            [
                "security_monitoring",
                "deploy_rule",
                "RuleDeploy",
                "RULES_PATH",
                "VALIDATION_PATH",
                "siem-historical-detections",
                "Method::PUT",
                "Method::DELETE",
                "Method::PATCH",
            ]
        );
    }

    #[test]
    fn the_defender_denylist_is_its_own() {
        let by_platform: std::collections::BTreeMap<_, _> = DENYLISTS.into_iter().collect();
        assert_eq!(
            by_platform["microsoft_defender"],
            [
                "detectionRules",
                "DETECTION_RULES_ENDPOINT",
                "microsoft_defender::ENDPOINT",
                "rule_url",
                "create_body",
                "GRAPH_API_ENDPOINT",
                "security/rules",
                "security/alerts",
                "alerts_v2",
                "security/incidents",
                "security/cases",
                "security/triggers",
                "security/labels",
                "security/collaboration",
                "security/attackSimulation",
                "tiIndicators",
                "threatSubmission",
                "securityActions",
                "subjectRightsRequests",
                "api.securitycenter.microsoft.com",
                "api.security.microsoft.com",
                "machineactions",
            ]
        );
    }

    /// The platforms of the table: eleven have a backtest, and the registry
    /// says so.
    #[test]
    fn the_denylists_name_the_eleven_platforms_with_a_backtest() {
        use opentide_schema::platforms::{BacktestSupport, PLATFORMS};
        let with_backtest: Vec<&str> = PLATFORMS
            .iter()
            .filter(|platform| platform.backtest != BacktestSupport::Unsupported)
            .map(|platform| platform.id)
            .collect();
        let mut listed: Vec<&str> = DENYLISTS.iter().map(|(id, _)| *id).collect();
        listed.sort_unstable();
        let mut expected = with_backtest;
        expected.sort_unstable();
        assert_eq!(listed, expected);
    }

    #[tokio::test]
    async fn the_run_id_is_the_runs_and_zero_outside_any_run() {
        assert_eq!(run_id(), 0);
        assert_eq!(RUN.scope(7, async { run_id() }).await, 7);
        assert_eq!(RUN.scope(1, async { run_id() }).await, 1);
    }
}
