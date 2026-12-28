//! Splunk Enterprise Security's backtester (`specs/backtest.md`, Platforms; RFC
//! 0023 section 5.6 and A.3; issue #3651): search jobs over the replayed span,
//! never a rule read, dispatched or written.
//!
//! Splunk has no backtest API, so opentide replays. A run is a search job whose
//! `earliest_time` and `latest_time` are the run's span and whose `now` is the
//! span's end, which moves every relative time modifier, `now()` and
//! `relative_time()` of the rule to the run's own instant with no rewrite of
//! the text (`opentide_analysis::backtest::rebase` answers `JobParameter`). A
//! row-wise rule is one job over the whole span (`now` is then the end of the
//! span, which only a rule that reads no clock may be folded under: the
//! planner's contract); an aggregating rule is one job per run.
//!
//! The rule's text is the one deploy sends the tenant, with
//! `trigger.custom_condition` appended when it is set: both are the planner's
//! concern (`Extracted::append_search`), this file only wraps it.
//!
//! # What a request sends
//!
//! The rule's search (`crate::splunk::spl_search`, as deploy and `opentide
//! query` send it), then the clock and the columns the alert model needs:
//!
//! ```text
//! <rule search>
//! | eval opentide_at = coalesce(_time, <last second of the span>)
//! | table opentide_at, "<column>", ...
//! ```
//!
//! and, for bins (`every` seconds wide, epoch-aligned), in place of the `table`:
//!
//! ```text
//! | bin opentide_at span=<every>s
//! | fillnull value="(opentide-null)" "<column>", ...
//! | stats count AS opentide_count BY opentide_at, "<column>", ...
//! ```
//!
//! A result with no `_time` (an aggregation dropped it) is read at a literal: the
//! last second inside the span (`span.end - 1 s`, no earlier than its start), so
//! it stays in the half-open window and in its last bin; the text does not
//! depend on `now()`. `fillnull` keeps a row with a missing group column in its
//! bin, which `stats ... BY` would drop.
//!
//! # Built on the syntax tree
//!
//! No text is inserted into the rule's: stages are appended after it, and the
//! result is parsed again (`opentide_spl::syntax_tree`) and must end in exactly
//! the stages this file wrote. A text that does not parse, holds no search, or
//! has a command that writes ([`WRITING`]: `outputlookup`, `collect`,
//! `sendalert`, `delete`, `map`, ...) or a `rest` that is not a `GET`, in any
//! pipeline at any depth (subsearches and the sub-pipelines of `append`,
//! `join`, `foreach`, ...), is refused with fixed text and nothing is sent.
//! A macro is opaque to the parser, so a text with one is expanded through the
//! tenant's read-only search parser (`POST search/v2/parser`, `parse_only`, the
//! call the live check makes; `GET search/parser` where the tenant has no v2
//! route, which Splunk 10.6 answers HTTP 405) and the
//! expansion is checked the same way, again until no macro is left, at most
//! [`MAX_MACRO_DEPTH`] times; a parser that fails or expands nothing, or a macro
//! still there after the last level, refuses the text (fixed text naming the
//! macro) and nothing is sent. The parser's answer is read for `eventsSearch`,
//! `reportsSearch` and the names in `commands` **(unverified shapes)**. The role
//! the backtest's token has must still not be able to write (the least
//! privilege is in the pull request that adds this file).
//!
//! # The job
//!
//! `POST search/jobs` (`exec_mode=normal`), polled with `GET search/jobs/<sid>`
//! until `isDone`, then its results in pages of [`PAGE`] rows. Every job asks
//! the server to finish itself: `max_time` ([`MAX_WAIT`]) finalizes a search
//! that runs on, `auto_cancel` and `timeout` remove a job nobody reads, so no
//! job is ever cancelled or deleted by this file and none outlives its use.
//! The endpoints are the v1 ones, which every version serves **(unverified:
//! the connector's own search picks v2 where `server/info` says so)**.
//!
//! # Completeness
//!
//! Never a smaller count with no flag:
//!
//! - `truncated`: the job was finalized (`isFinalized`, the `max_time` above),
//!   a gateway's `504` or the request's own timeout cut a call, the job did not
//!   finish within the wait, more than [`MAX_ROWS`] rows arrive (exactly
//!   [`MAX_ROWS`] is complete), or fewer arrive than the job's own `resultCount`
//!   reports (a cap of the tenant's `limits.conf`). Rows read before the
//!   cut are kept, the chunks after it are still read, and **a cut is never
//!   sent again** (a long search would run again).
//! - `partial`: the job or a page carries a message of type `WARN`, `ERROR` or
//!   `FATAL` (a subsearch cut, a limit). Types are codes; no message text is
//!   read.
//! - a job that failed (`isFailed`, `dispatchState`) or was cancelled is an
//!   error of the tenant, never a count.
//! - the job asks for [`MAX_ROWS`] + 1 rows (`max_count`), so one more than the
//!   cap shows it was cut.
//!
//! A poll or a page read that the gateway cut is asked again (reads run
//! nothing twice); only the creation of a job, and a page that was cut, are
//! not.
//!
//! # Retention
//!
//! Per index: `| rest /services/data/indexes splunk_server=*`,
//! `frozenTimePeriodInSecs`, the shortest over the servers that hold an index; a
//! period of 0 or less is unknown for that index, never a retention of nothing
//! ([`SplunkBacktest::retention_by_index`], and
//! [`SplunkBacktest::retention_for`]: exactly the indexes a rule names, an
//! internal one included, else every enabled non-internal one).
//! [`Backtester::retention`] takes the indexes the rule reads (the executor
//! feeds it the plan's `SourceFilter.retention`: `index=` values only, never a
//! `sourcetype` or `source`) and narrows only when it knows every one: the
//! **shortest** over exactly those indexes, so a rule that reads only a
//! long-retention index is not `clipped` by a short one. An exact name matches a
//! listed, enabled index whatever its case; a pattern matches the enabled
//! non-internal indexes it fits. Anything else (no index named, a pattern that
//! matches nothing, a disabled, unlisted or period-less index, alone or among
//! listed ones) answers the shortest of every enabled non-internal index, the
//! conservative minimum, which never counts days that hold no data as quiet.
//! The size limit of an index (`maxTotalDataSizeMB`) can freeze data sooner
//! than the period: a lower bound the other way, **unverified**.
//!
//! # Pace
//!
//! Splunk states no request rate, only a quota of concurrent searches per role
//! (`srchJobsQuota`: 3 for `user`, 10 for `power`). [`CONCURRENCY`] (2) is below
//! the smallest, so the analyst's own searches still run, and every request
//! takes a place in the window ([`PACED_REQUESTS`] per [`PACE_WINDOW`]). A job
//! holds its slot from creation to its last page. A resend after a `429`, a
//! `502`, a `503` (Splunk's own answer to a quota) or a `408` is the loop of
//! this file, through the pacer, `Retry-After` honoured: never the
//! transport's, which would not pass it.
//!
//! # What a failure says
//!
//! The error class and the HTTP status with fixed text, never the vendor's
//! message (which can quote the search or a credential): drift's rule
//! (`docs/cli/drift.md`, "What a report prints"). A token that is not set or
//! was refused (`401`, and `403`: the role lacks a capability) is
//! [`ConnectorError::MissingCredential`] or
//! [`ConnectorError::Authentication`], which the executor makes `unreachable`.
//!
//! Read-only: `FORBIDDEN` lists what this file must never name and
//! `tests/backtest_read_only.rs` holds it to that. A search job is the one
//! `POST` it sends.

use std::collections::BTreeMap;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash as _, Hasher as _};
use std::sync::atomic::{AtomicU16, Ordering};
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_core::LanguageId;
use opentide_spl::{SyntaxKind as K, SyntaxNode};
use tokio::sync::Semaphore;

use super::extent::{Extent, Parts};
use super::{
    Backtester, Bin, Bins, BinsRequest, Clock, Limits, NativeAlerts, NativeRequest, Observation,
    Rows, RowsRequest, SourceEvents, SourceRequest,
};
use crate::answer::{Answer, Credentials};
use crate::connector::{BoxFuture, TenantContext, TimeWindow};
use crate::error::ConnectorError;
use crate::pace::Pacer;
use crate::retry::Attempt;
use crate::run_time::{self, Total};
use crate::segment::seg;
use crate::splunk::{PLATFORM, Splunk, spl_search};

/// What this file's code must not contain: the names of the platform's write
/// endpoints. Read by `tests/backtest_read_only.rs`; the strings inside this
/// constant are not checked against themselves.
///
/// By endpoint, not by verb: a search job is a `POST`.
pub(crate) const FORBIDDEN: &[&str] = &[
    // The rule's own saved search: dispatching it (which runs its alert actions), and every create or update.
    "saved/searches",
    // Fired alerts: read by the calibration's store, never by a replay.
    "alerts/fired_alerts",
    // Notable event and risk writes (Enterprise Security).
    "notable_update",
    "services/receivers",
    // Inputs, configuration and the key-value store.
    "data/inputs",
    "configs/conf-",
    "storage/collections",
    // Job control (cancel, finalize, pause): a job ends by the server's own limits.
    "/control",
    // Roles, users and tokens.
    "authorization/",
    "authentication/",
];

/// The commands of a search that write, or run what writes, on the tenant: a
/// text that has one is refused and never sent. Lower case; compared with the
/// first token of each stage of every pipeline of the tree, a subsearch or a
/// command's own sub-pipeline (`append`, `join`, `foreach`, `union`, ...) at
/// any depth included. `map` and `savedsearch` run another search by its text
/// or its name, which this file cannot read: they are refused whole. `rest` is
/// allowed only as a `GET` (see [`TextError::Rest`]).
pub const WRITING: &[&str] = &[
    "collect",
    "createrss",
    "dbxlookup",
    "dbxoutput",
    "dbxquery",
    "delete",
    "fit",
    "input",
    "localop",
    "map",
    "mcollect",
    "meventcollect",
    "outputcsv",
    "outputlookup",
    "outputtext",
    "run",
    "runshellscript",
    "savedsearch",
    "script",
    "sendalert",
    "sendemail",
    "sichart",
    "sirare",
    "sistats",
    "sitimechart",
    "sitop",
    "summaryindex",
    "tscollect",
];

/// How many times a text with a macro is sent to the tenant's parser to expand
/// it, nested macros included; one still there after that is refused.
pub const MAX_MACRO_DEPTH: usize = 8;
/// Rows one answer holds at most.
pub const MAX_ROWS: u64 = 500_000;
/// [`MAX_ROWS`] as a length.
const MAX_LEN: usize = 500_000;
/// Rows one page of results holds (below Splunk's `maxresultrows`, 50,000).
pub const PAGE: usize = 10_000;
/// The longest a search runs before the server finalizes it (`max_time`).
pub const MAX_WAIT: Duration = Duration::from_mins(20);
/// How much longer than the server's `max_time` a job is waited for before it
/// is given up: the server finalizes first and its rows are read.
pub const WAIT_MARGIN: Duration = Duration::from_secs(60);
/// How long the client waits for one answer: longer than any one call's own work
/// (a page of [`PAGE`] rows). It is [`Limits::request_timeout`], which the
/// executor builds the tenant's transport with
/// ([`backtest_connection`](crate::backtest_connection)); no request sets a
/// timeout of its own.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(300);
/// How long to wait between two polls of a job.
pub const POLL: Duration = Duration::from_secs(1);
/// Seconds a finished job is kept for its results to be read (`timeout`).
const KEEP_SECS: u64 = 600;
/// Seconds without a read after which the server cancels a job
/// (`auto_cancel`).
const AUTO_CANCEL_SECS: u64 = 300;
/// The longest span one job covers when the request suggests no chunk.
pub const MAX_SPAN: Duration = Duration::from_hours(24 * 30);
/// Searches in flight at once: below the smallest role quota (3).
pub const CONCURRENCY: u32 = 2;
/// Requests in one [`PACE_WINDOW`]: Splunk states none, this keeps polling and
/// paging polite.
pub const PACED_REQUESTS: usize = 120;
/// The window [`PACED_REQUESTS`] are counted in.
pub const PACE_WINDOW: Duration = Duration::from_secs(60);

/// The column the row's time is read into.
const AT: &str = "opentide_at";
/// The column a bin's count is read into.
const COUNT: &str = "opentide_count";
/// The columns a count query may name its count: ours, then `stats count`'s.
const COUNT_COLUMNS: [&str; 2] = [COUNT, "count"];
/// What a missing group column is filled with, so `stats ... BY` keeps its row;
/// read back as no value.
const NULL_GROUP: &str = "(opentide-null)";
/// The search that lists the indexes and how long each keeps its data.
const INDEXES: &str = "| rest /services/data/indexes splunk_server=* count=0\n| table title, frozenTimePeriodInSecs, disabled, isInternal";

/// How fast a backtest may search: jobs in flight, and requests per window.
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
    /// `requests` per `window` and `slots` jobs at once, on the system clock.
    pub fn new(requests: usize, window: Duration, slots: usize) -> Self {
        Self::on(Pacer::new(requests, window), slots)
    }

    /// `slots` jobs at once and the requests of `pacer`.
    pub fn on(pacer: Pacer, slots: usize) -> Self {
        Self {
            pacer,
            slots: Semaphore::new(slots),
        }
    }
}

/// The Splunk backtester: sends search jobs to the tenant's management port.
#[derive(Debug)]
pub struct SplunkBacktest {
    /// A stand-in's address, in place of the tenant's `https://<url>:<port>`.
    base: Option<String>,
    pace: Pace,
    wait: Duration,
    margin: Duration,
    poll: Duration,
}

impl Default for SplunkBacktest {
    fn default() -> Self {
        Self {
            base: None,
            pace: Pace::default(),
            wait: MAX_WAIT,
            margin: WAIT_MARGIN,
            poll: POLL,
        }
    }
}

impl SplunkBacktest {
    /// A backtester at the tenant's address and the default pace.
    pub fn new() -> Self {
        Self::default()
    }

    /// The same backtester sending to `base` (`scheme://host:port`, a stand-in
    /// tenant) in place of the tenant's address.
    #[must_use]
    pub fn at(mut self, base: impl Into<String>) -> Self {
        self.base = Some(base.into());
        self
    }

    /// The same backtester on `pace`.
    #[must_use]
    pub fn paced(mut self, pace: Pace) -> Self {
        self.pace = pace;
        self
    }

    /// The same backtester asking the server to finalize a search after
    /// `wait` (`max_time`, whole seconds).
    #[must_use]
    pub fn waiting(mut self, wait: Duration) -> Self {
        self.wait = wait;
        self
    }

    /// The same backtester giving up on a search `margin` after the server's
    /// `max_time` (by default [`WAIT_MARGIN`]).
    #[must_use]
    pub fn margin(mut self, margin: Duration) -> Self {
        self.margin = margin;
        self
    }

    /// The same backtester polling a job every `poll`.
    #[must_use]
    pub fn polling(mut self, poll: Duration) -> Self {
        self.poll = poll;
        self
    }

    /// `https://<url>:<port>` of the tenant, or the stand-in's.
    fn base(&self, cx: TenantContext<'_>) -> Result<String, ConnectorError> {
        match &self.base {
            Some(base) => Ok(base.trim_end_matches('/').to_owned()),
            None => Splunk::authority(cx),
        }
    }

    // unproved(pending #5281)
    async fn read_rows(
        &self,
        cx: TenantContext<'_>,
        request: &RowsRequest,
    ) -> Result<Rows, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        self.vet(cx, &request.text).await?;
        let chunk = chunk_length(request.chunk_hint, Duration::ZERO);
        let joined = self
            .joined(cx, request.span, chunk, request.clock, |part| {
                rows_text(request, part)
            })
            .await?;
        Ok(Rows {
            observations: joined.observations(&tenant, &request.columns)?,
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
        let tenant = cx.tenant.label.tenant.clone();
        self.vet(cx, &request.text).await?;
        let chunk = chunk_length(request.chunk_hint, request.bin);
        let joined = self
            .joined(cx, request.span, chunk, request.clock, |part| {
                bins_text(request, part)
            })
            .await?;
        Ok(Bins {
            bins: joined.bins(&tenant, &request.columns)?,
            truncated: joined.extent.truncated(),
            partial: joined.extent.partial(),
            run_time: joined.run_time.get(),
        })
    }

    /// The results of each chunk of `span`, joined: the search of a chunk is
    /// `build(chunk)`. Stops once [`MAX_ROWS`] are held.
    // unproved(pending #5281)
    async fn joined(
        &self,
        cx: TenantContext<'_>,
        span: TimeWindow,
        chunk: Duration,
        clock: Clock,
        build: impl Fn(TimeWindow) -> Result<String, TextError>,
    ) -> Result<Results, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        if clock != Clock::Event {
            return Err(unplaceable(&tenant, &TextError::Clock));
        }
        let mut rows = Vec::new();
        let parts = chunks(span, chunk);
        let mut read = Parts::new(parts.len());
        let mut run_time = Total::new();
        for part in parts {
            let text = build(part).map_err(|error| unplaceable(&tenant, &error))?;
            let mut results = self.search(cx, &text, part).await?;
            run_time.add(results.run_time.get());
            rows.append(&mut results.rows);
            if rows.len() > MAX_LEN {
                rows.truncate(MAX_LEN);
                read.add(results.extent.and(Extent::cut()));
                break;
            }
            read.add(results.extent);
        }
        Ok(Results {
            rows,
            extent: read.extent(),
            run_time,
        })
    }

    /// One search job over `span`, to its last page.
    async fn search(
        &self,
        cx: TenantContext<'_>,
        text: &str,
        span: TimeWindow,
    ) -> Result<Results, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        // The token is looked for before any slot or place in the window is
        // taken: unset, nothing is sent.
        cx.tenant.secret("token")?;
        let _slot = tokio::select! {
            slot = self.pace.slots.acquire() => slot.map_err(|_| ConnectorError::Cancelled)?,
            () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
        };
        let namespace = Splunk::namespace(cx)?;
        // 0 would be unlimited: at least a second.
        let max_time = self.wait.as_secs().max(1).to_string();
        let form = url::form_urlencoded::Serializer::new(String::new())
            .extend_pairs([
                ("search", text),
                ("exec_mode", "normal"),
                ("earliest_time", epoch(span.start).as_str()),
                ("latest_time", epoch(span.end).as_str()),
                // `now()` and the relative modifiers of the rule read the
                // run's instant, which is the end of its span.
                ("now", epoch(span.end).as_str()),
                ("max_time", max_time.as_str()),
                ("max_count", (MAX_ROWS + 1).to_string().as_str()),
                ("timeout", KEEP_SECS.to_string().as_str()),
                ("auto_cancel", AUTO_CANCEL_SECS.to_string().as_str()),
                ("status_buckets", "0"),
                ("output_mode", "json"),
            ])
            .finish();
        let created = self
            .call(
                cx,
                crate::transport::Method::POST,
                &format!("{namespace}search/jobs"),
                Some(form),
            )
            .await?;
        let Called::Answer(created) = created else {
            // The creation was cut: it may or may not have started a job, and
            // sending it again may run a long search twice.
            return Ok(Results::cut());
        };
        let body = json_of(&created, &[200, 201], &tenant)?;
        let sid = body
            .get("sid")
            .and_then(Json::as_str)
            .filter(|sid| !sid.is_empty())
            .ok_or_else(|| no_result(&tenant))?
            .to_owned();
        let job = format!("{namespace}search/jobs/{}", seg(&cx.tenant.label, &sid)?);
        match self.wait_for(cx, &job).await? {
            Some(progress) => self.pages(cx, &job, &progress).await,
            None => Ok(Results::cut()),
        }
    }

    /// Polls the job at `job` until it is done: the server finalizes it at
    /// `max_time`, and the wait is a little longer. `None` when it is still
    /// running after that.
    async fn wait_for(
        &self,
        cx: TenantContext<'_>,
        job: &str,
    ) -> Result<Option<Progress>, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let clock = self.pace.pacer.clock();
        let started = clock.now();
        let give_up = self.wait + self.margin;
        loop {
            let polled = self
                .call(
                    cx,
                    crate::transport::Method::GET,
                    &format!("{job}?output_mode=json"),
                    None,
                )
                .await?;
            // A poll the gateway cut: the job runs on, ask again.
            if let Called::Answer(polled) = polled {
                let progress = Progress::of(&json_of(&polled, &[200], &tenant)?);
                if progress.failed {
                    return Err(ended(&tenant, "failed"));
                }
                if progress.cancelled {
                    return Err(ended(&tenant, "was cancelled"));
                }
                if progress.done {
                    return Ok(Some(progress));
                }
            }
            if clock.now().saturating_sub(started) >= give_up {
                return Ok(None);
            }
            clock.sleep(self.poll, cx.cancel).await?;
        }
    }

    /// The results of the finished job at `job`, page by page, up to
    /// [`MAX_ROWS`].
    // unproved(pending #5281)
    async fn pages(
        &self,
        cx: TenantContext<'_>,
        job: &str,
        progress: &Progress,
    ) -> Result<Results, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let mut results = Results {
            rows: Vec::new(),
            extent: Extent::of(progress.warned, progress.finalized),
            run_time: Total::of(progress.run_time),
        };
        let total = progress.count.map_or(usize::MAX, |count| {
            usize::try_from(count).unwrap_or(usize::MAX)
        });
        while results.rows.len() < total {
            // one row past the cap says the result was cut there
            let count = PAGE.min(MAX_LEN + 1 - results.rows.len());
            let page = self
                .call(
                    cx,
                    crate::transport::Method::GET,
                    &format!(
                        "{job}/results?output_mode=json&count={count}&offset={}",
                        results.rows.len()
                    ),
                    None,
                )
                .await?;
            let Called::Answer(page) = page else {
                results.extent = results.extent.and(Extent::cut());
                break;
            };
            let body = json_of(&page, &[200], &tenant)?;
            let warned = body.get("messages").is_some_and(warns);
            results.extent = results.extent.and(Extent::of(warned, false));
            let Some(Json::Array(rows)) = body.get("results") else {
                // Asked for rows and answered no list of them: what is left of
                // the job is unknown, never none.
                results.extent = results.extent.and(Extent::of(true, false));
                break;
            };
            let rows = rows.clone();
            let read = rows.len();
            results.rows.extend(rows);
            if results.rows.len() > MAX_LEN {
                results.rows.truncate(MAX_LEN);
                results.extent = results.extent.and(Extent::cut());
                break;
            }
            if read < count {
                break;
            }
        }
        // Fewer rows than the job reports: a cap of the tenant's (limits.conf)
        // or a page that came short. The count is a lower bound.
        if progress
            .count
            .is_some_and(|reported| (results.rows.len() as u64) < reported)
        {
            results.extent = results.extent.and(Extent::cut());
        }
        Ok(results)
    }

    /// One request, sent until the tenant takes it: a resend after a rate or a
    /// gateway's refusal is this loop's, each taking a place in the window.
    async fn call(
        &self,
        cx: TenantContext<'_>,
        method: crate::transport::Method,
        path: &str,
        form: Option<String>,
    ) -> Result<Called, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let last = AtomicU16::new(0);
        let fetched = cx
            .tenant
            .http
            .retry
            .wait_out(self.pace.pacer.clock(), cx.cancel, || async {
                match self
                    .send_once(cx, method.clone(), path, form.as_deref())
                    .await?
                {
                    Sent::Done(called) => Ok::<_, ConnectorError>(Attempt::Done(called)),
                    Sent::Limited(status, retry_after) => {
                        last.store(status, Ordering::Relaxed);
                        Ok(Attempt::RateLimited(retry_after))
                    }
                }
            })
            .await?;
        match fetched {
            Some(called) => Ok(called),
            None => Err(failure(last.load(Ordering::Relaxed), &tenant)),
        }
    }

    /// One send: a place in the window, the token, the request, and what the
    /// status makes of it.
    async fn send_once(
        &self,
        cx: TenantContext<'_>,
        method: crate::transport::Method,
        path: &str,
        form: Option<&str>,
    ) -> Result<Sent, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let token = cx.tenant.secret("token")?.expose();
        let authorization = if token.starts_with("Splunk ") {
            token.to_owned()
        } else {
            format!("Splunk {token}")
        };
        self.pace.pacer.wait(key_of(&tenant), cx.cancel).await?;
        let url = format!("{}{path}", self.base(cx)?);
        let mut builder = cx
            .http
            .request(method, &url)
            .header("Accept", "application/json")
            .secret_header("Authorization", authorization);
        if let Some(form) = form {
            builder = builder
                .header("Content-Type", "application/x-www-form-urlencoded")
                .body(form.as_bytes().to_vec())
                // A search job changes nothing on the tenant but itself.
                .read_only();
        }
        let mut request = builder.build().map_err(|error| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: tenant.clone(),
            message: error.describe(),
        })?;
        // The transport's retry is not this file's: a read it sent again would
        // bypass the pacer.
        request.set_idempotent(false);
        let credentials = Credentials::of(&request);
        let started = std::time::Instant::now();
        let response = match cx.http.send(request, cx.cancel).await {
            Ok(response) => response,
            Err(ConnectorError::Timeout { .. }) => return Ok(Sent::Done(Called::Cut)),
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
            Err(ConnectorError::Timeout { .. }) => return Ok(Sent::Done(Called::Cut)),
            Err(error) => return Err(error),
        };
        match status {
            // The tenant's token is refused: a static token has no new one to
            // try.
            // A `403` is the token's role lacking a capability: the credential
            // is refused as well, `unreachable`, not a rate or a gateway.
            401 | 403 => Err(ConnectorError::authentication(
                PLATFORM,
                &tenant,
                Some(status),
                format!("Splunk refused the backtest's token for {tenant} with HTTP {status}"),
            )),
            // The gateway's own limit.
            504 => Ok(Sent::Done(Called::Cut)),
            408 | 429 | 502 | 503 => Ok(Sent::Limited(status, retry_after)),
            _ => Ok(Sent::Done(Called::Answer(Answer::new(
                status,
                content_type,
                body,
                started.elapsed(),
                &credentials,
            )))),
        }
    }

    /// Checks a text with a macro as it will run: a macro is opaque to the
    /// parser, so the tenant's read-only search parser expands it (`POST
    /// search/v2/parser`, `parse_only`), and the expansion is checked for the
    /// commands that write and for a `rest` that is not a `GET`, again until no
    /// macro is left, at most [`MAX_MACRO_DEPTH`] times. A text without a macro
    /// sends nothing here. A parser that fails, answers with no expansion or
    /// the text it was given, or a macro still there after the last level, is
    /// a refusal naming the macro, and nothing is sent.
    async fn vet(&self, cx: TenantContext<'_>, text: &str) -> Result<(), ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let mut current = spl_search(text);
        let mut last = String::new();
        for expansions in 0..=MAX_MACRO_DEPTH {
            match inspect(&current) {
                // The rule's own text that does not parse is `assemble`'s to
                // refuse; an expansion that does not is refused here.
                Inspected::Unreadable if expansions == 0 => return Ok(()),
                Inspected::Unreadable => break,
                Inspected::Writes(command) => {
                    return Err(unplaceable(&tenant, &TextError::Writes(command)));
                }
                Inspected::Rest => return Err(unplaceable(&tenant, &TextError::Rest)),
                Inspected::Clean => return Ok(()),
                Inspected::Macro(name) => last = name,
            }
            if expansions == MAX_MACRO_DEPTH {
                break;
            }
            current = self.expand(cx, &current, &last).await?;
        }
        Err(unplaceable(&tenant, &TextError::Macro(last)))
    }

    /// `text` with its macros expanded by the tenant's parser.
    async fn expand(
        &self,
        cx: TenantContext<'_>,
        text: &str,
        name: &str,
    ) -> Result<String, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let refused = || unplaceable(&tenant, &TextError::Macro(name.to_owned()));
        let query = url::form_urlencoded::Serializer::new(String::new())
            .extend_pairs([("q", text), ("parse_only", "t"), ("output_mode", "json")])
            .finish();
        let namespace = Splunk::namespace(cx)?;
        // The v2 parser, by POST, as the live check calls it: Splunk 10.6
        // answers the v1 route's GET with HTTP 405. A tenant without the v2
        // routes (before 9.0.2) answers its 404, and is asked the v1 way.
        let mut called = self
            .call(
                cx,
                crate::transport::Method::POST,
                &format!("{namespace}search/v2/parser"),
                Some(query.clone()),
            )
            .await?;
        if matches!(&called, Called::Answer(answer) if answer.status == 404) {
            called = self
                .call(
                    cx,
                    crate::transport::Method::GET,
                    &format!("{namespace}search/parser?{query}"),
                    None,
                )
                .await?;
        }
        let Called::Answer(answer) = called else {
            return Err(refused());
        };
        if answer.status != 200 {
            return Err(refused());
        }
        let body = answer.json().ok_or_else(refused)?;
        // The commands the parser lists are checked by name beside the text.
        if let Some(Json::Array(commands)) = body.get("commands") {
            for command in commands {
                let name = cell_text(command.get("command")).to_ascii_lowercase();
                if let Some(writes) = WRITING.iter().find(|writes| **writes == name) {
                    return Err(unplaceable(&tenant, &TextError::Writes(writes)));
                }
            }
        }
        let part = |key: &str| {
            body.get(key)
                .and_then(Json::as_str)
                .map(str::trim)
                .filter(|part| !part.is_empty())
                .map(str::to_owned)
        };
        let expanded = match (part("eventsSearch"), part("reportsSearch")) {
            (Some(events), Some(reports)) => format!("{events}\n| {reports}"),
            (Some(only), None) | (None, Some(only)) => only,
            (None, None) => return Err(refused()),
        };
        // An answer that expanded nothing would ask again for ever.
        if expanded == text {
            return Err(refused());
        }
        Ok(expanded)
    }

    /// Every index the tenant lists, one row for each server that holds it
    /// (`splunk_server=*`). `None` when the answer is partial or cut.
    async fn index_rows(
        &self,
        cx: TenantContext<'_>,
    ) -> Result<Option<Vec<IndexRow>>, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let now = Timestamp::now();
        // `rest` reads no time: the span is only the job's.
        let span = TimeWindow {
            start: now.checked_sub(Duration::from_secs(60)).unwrap_or(now),
            end: now,
        };
        let text = assemble(INDEXES, &[]).map_err(|error| unplaceable(&tenant, &error))?;
        let results = self.search(cx, &text, span).await?;
        // A partial list holds the indexes of the servers that answered: a
        // shorter retention, and a silent clip. It is "cannot say" instead.
        if results.extent.lower_bound() {
            return Ok(None);
        }
        results
            .rows
            .iter()
            .map(|row| {
                let title = cell_text(row.get("title"));
                if title.is_empty() {
                    return Err(unreadable(&tenant));
                }
                let seconds = cell_text(row.get("frozenTimePeriodInSecs"))
                    .trim()
                    .parse::<i64>()
                    .map_err(|_| unreadable(&tenant))?;
                Ok(IndexRow {
                    title,
                    // 0 or less is no time limit Splunk states: unknown for
                    // this index, never a retention of nothing.
                    age: u64::try_from(seconds)
                        .ok()
                        .filter(|seconds| *seconds > 0)
                        .map(Duration::from_secs),
                    disabled: truthy(row.get("disabled")),
                    internal: truthy(row.get("isInternal")),
                })
            })
            .collect::<Result<Vec<_>, _>>()
            .map(Some)
    }

    /// How long each enabled, non-internal index keeps its data
    /// (`frozenTimePeriodInSecs`): the shortest over the servers that hold it,
    /// an index with no stated period left out. `None` when the answer is
    /// partial or cut, or holds no index with one.
    ///
    /// # Errors
    ///
    /// The tenant's: a credential not set or refused, a search it refused.
    pub async fn retention_by_index(
        &self,
        cx: TenantContext<'_>,
    ) -> Result<Option<BTreeMap<String, Duration>>, ConnectorError> {
        let Some(rows) = self.index_rows(cx).await? else {
            return Ok(None);
        };
        let mut kept: BTreeMap<String, Duration> = BTreeMap::new();
        for row in rows.iter().filter(|row| !row.disabled && !row.internal) {
            if let Some(age) = row.age {
                kept.entry(row.title.clone())
                    .and_modify(|held| *held = (*held).min(age))
                    .or_insert(age);
            }
        }
        Ok((!kept.is_empty()).then_some(kept))
    }

    /// How long the data of a rule is kept. Narrower than the whole tenant
    /// only when every index the rule reads is known: the shortest period over
    /// those indexes. An exact name matches a listed, enabled index whatever
    /// its case (an internal one too); a pattern (`win*`) matches the enabled
    /// non-internal indexes it fits, an internal one only if the pattern starts
    /// with `_`. A rule that names no index, a name or pattern that matches no
    /// enabled index with a stated period, or any one such among several, gets
    /// the shortest over every enabled non-internal index: the conservative
    /// answer, never "cannot say". `None` only when the tenant's answer is
    /// partial, cut or holds no index with a period.
    ///
    /// # Errors
    ///
    /// The tenant's: a credential not set or refused, a search it refused.
    pub async fn retention_for(
        &self,
        cx: TenantContext<'_>,
        indexes: &[String],
    ) -> Result<Option<Duration>, ConnectorError> {
        let Some(rows) = self.index_rows(cx).await? else {
            return Ok(None);
        };
        let everywhere = rows
            .iter()
            .filter(|row| !row.disabled && !row.internal)
            .filter_map(|row| row.age)
            .min();
        if indexes.is_empty() {
            return Ok(everywhere);
        }
        let mut narrowed: Option<Duration> = None;
        for name in indexes {
            let held = rows
                .iter()
                .filter(|row| !row.disabled && index_matches(name, row))
                .filter_map(|row| row.age)
                .min();
            let Some(held) = held else {
                return Ok(everywhere);
            };
            narrowed = Some(narrowed.map_or(held, |so_far| so_far.min(held)));
        }
        Ok(narrowed)
    }
}

/// Whether the index `row` is one that `name`, as a rule's `index=` value, reads.
fn index_matches(name: &str, row: &IndexRow) -> bool {
    let name = name.to_lowercase();
    let title = row.title.to_lowercase();
    if !name.contains('*') {
        return name == title;
    }
    (!row.internal || name.starts_with('_')) && glob(&name, &title)
}

/// `pattern` (with `*` for any run of characters) against `text`, both lowercase.
fn glob(pattern: &str, text: &str) -> bool {
    let mut parts = pattern.split('*');
    let first = parts.next().unwrap_or("");
    let Some(mut rest) = text.strip_prefix(first) else {
        return false;
    };
    let mut parts: Vec<&str> = parts.collect();
    let last = parts.pop().unwrap_or("");
    for part in parts {
        match rest.split_once(part) {
            Some((_, after)) => rest = after,
            None => return false,
        }
    }
    rest.ends_with(last)
}

/// One index on one server, as `| rest /services/data/indexes` lists it.
struct IndexRow {
    title: String,
    /// `frozenTimePeriodInSecs`; `None` when it is not above zero.
    age: Option<Duration>,
    disabled: bool,
    internal: bool,
}

/// The pacer's key for a tenant: a digest, so the pacer holds no name.
fn key_of(tenant: &str) -> u64 {
    let mut hasher = DefaultHasher::new();
    tenant.hash(&mut hasher);
    hasher.finish()
}

/// What one request came to: an answer, or the gateway's or client's own limit
/// (a `504`, the request's timeout), which cuts the call short.
enum Called {
    Answer(Answer),
    Cut,
}

/// What one send of a request came to.
enum Sent {
    /// An answer, or the limit.
    Done(Called),
    /// Refused for a rate, a quota or a gateway: the status and its
    /// `Retry-After`.
    Limited(u16, Option<String>),
}

/// What a request that did not answer as it should says: the class and the
/// status, fixed text.
fn failure(status: u16, tenant: &str) -> ConnectorError {
    if crate::error::is_inconclusive(status) {
        ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Splunk answered HTTP {status} to the backtest's search on {tenant}"),
            None,
        )
    } else {
        ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("Splunk refused the backtest's search with HTTP {status} on {tenant}"),
            None,
        )
    }
}

/// What an answer with no readable result says.
fn no_result(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("Splunk answered the backtest's search on {tenant} with no result"),
        None,
    )
}

/// What a job that ended without its results says (`how`: fixed text).
fn ended(tenant: &str, how: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("Splunk's search for the backtest on {tenant} {how}"),
        None,
    )
}

/// What a row without a readable time or count says.
fn unreadable(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("Splunk answered the backtest's search on {tenant} with a row that cannot be read"),
        None,
    )
}

/// What a text the backtest will not send says: fixed text from the reason.
fn unplaceable(tenant: &str, error: &TextError) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("the backtest will not send the rule's search on {tenant}: {error}"),
        None,
    )
}

/// The body of an answer with one of the `accepted` statuses, as JSON.
fn json_of(answer: &Answer, accepted: &[u16], tenant: &str) -> Result<Json, ConnectorError> {
    if !accepted.contains(&answer.status) {
        return Err(failure(answer.status, tenant));
    }
    answer.json().ok_or_else(|| no_result(tenant))
}

/// Why a search is not sent.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TextError {
    /// The text does not parse, or holds no search.
    #[error("it does not parse or holds no search")]
    Unreadable,
    /// A command of the text writes on the tenant ([`WRITING`]).
    #[error("it has the command {0}, which writes")]
    Writes(&'static str),
    /// A macro the tenant's parser could not expand to a search this file can
    /// check (the name of the macro, as the text calls it).
    #[error("its macro {0} cannot be expanded through the tenant")]
    Macro(String),
    /// A `rest` command with a `method` that is not `GET`.
    #[error("its rest command is not a GET")]
    Rest,
    /// A column the search cannot name.
    #[error("a column name cannot be written into a search")]
    Column,
    /// The stages written after the text did not come out as stages of their
    /// own.
    #[error("the stages after it do not parse as stages of their own")]
    Appended,
    /// A clock the platform cannot read a span on.
    #[error("Splunk's span is on the event time only")]
    Clock,
}

/// The tree of `text` when it parses clean and holds a search.
fn tree(text: &str) -> Option<SyntaxNode> {
    let root = opentide_spl::syntax_tree(text)?;
    top_stages(&root)
        .map(|stages| !stages.is_empty())?
        .then_some(root)
}

/// The stages of the text's pipeline (not those of a subsearch).
fn top_stages(root: &SyntaxNode) -> Option<Vec<SyntaxNode>> {
    let pipeline = root.children().find(|node| node.kind() == K::PIPELINE)?;
    Some(pipeline.children().collect())
}

/// The lower-case name of a stage: its first token.
fn stage_name(stage: &SyntaxNode) -> String {
    stage
        .first_token()
        .map(|token| token.text().to_ascii_lowercase())
        .unwrap_or_default()
}

/// The stages of `root`, of every pipeline at any depth.
fn all_stages(root: &SyntaxNode) -> impl Iterator<Item = SyntaxNode> {
    root.descendants().filter(|node| {
        node.parent()
            .is_some_and(|parent| parent.kind() == K::PIPELINE)
    })
}

/// The command of `root`, at any depth, that is one of [`WRITING`].
fn writing(root: &SyntaxNode) -> Option<&'static str> {
    all_stages(root).find_map(|stage| {
        let name = stage_name(&stage);
        WRITING.iter().find(|writes| **writes == name).copied()
    })
}

/// What the tree of a text says of it.
enum Inspected {
    /// It does not parse, or holds no search.
    Unreadable,
    /// A command that writes.
    Writes(&'static str),
    /// A `rest` that is not a `GET`.
    Rest,
    /// A macro, by name, which only the tenant can expand.
    Macro(String),
    /// Nothing to expand, nothing that writes.
    Clean,
}

/// `text` read on its tree.
fn inspect(text: &str) -> Inspected {
    let Some(root) = tree(text) else {
        return Inspected::Unreadable;
    };
    if let Some(command) = writing(&root) {
        return Inspected::Writes(command);
    }
    if rest_writes(&root) {
        return Inspected::Rest;
    }
    first_macro(&root).map_or(Inspected::Clean, Inspected::Macro)
}

/// The name of the first macro of `root` (`name` of `` `name(args)` ``), at any
/// depth, as the text calls it.
fn first_macro(root: &SyntaxNode) -> Option<String> {
    let call = root
        .descendants()
        .find(|node| node.kind() == K::MACRO_CALL)?;
    let text = call.text().to_string();
    let name: String = text
        .trim()
        .trim_start_matches('`')
        .chars()
        .take_while(|c| !matches!(c, '(' | '`'))
        .take(80)
        .collect();
    Some(name.trim().to_owned())
}

/// Whether a `rest` stage of `root` names a `method` other than `get`: read
/// off the stage's tokens, as `method`, `=` and its value.
fn rest_writes(root: &SyntaxNode) -> bool {
    all_stages(root)
        .filter(|stage| stage_name(stage) == "rest")
        .any(|stage| {
            let tokens: Vec<String> = stage
                .descendants_with_tokens()
                .filter_map(|element| element.into_token())
                .filter(|token| !matches!(token.kind(), K::WHITESPACE | K::COMMENT))
                .map(|token| token.text().to_ascii_lowercase())
                .collect();
            tokens.windows(3).any(|window| {
                window[0] == "method"
                    && window[1] == "="
                    && window[2].trim_matches(['"', '\'']) != "get"
            })
        })
}

/// A field name as SPL reads it: double-quoted with `\` and `"` escaped. A name
/// with no characters, a wildcard, a leading `-` or `+` (an exclusion in
/// `fields`), a control character or a line break is refused: no search is
/// sent for it.
fn quoted(name: &str) -> Result<String, TextError> {
    if name.is_empty()
        || name.contains('*')
        || name.starts_with(['-', '+'])
        || name.chars().any(char::is_control)
    {
        return Err(TextError::Column);
    }
    let escaped = name.replace('\\', "\\\\").replace('"', "\\\"");
    Ok(format!("\"{escaped}\""))
}

/// `text` as Splunk runs it, then `tail` (the stages written after it, each
/// the name of its command and the stage). The whole is parsed again and must
/// end in exactly those stages: no text is placed by reading it.
fn assemble(text: &str, tail: &[(&str, String)]) -> Result<String, TextError> {
    // An empty text, or one of comments alone, would be sent as a bare
    // `search` over everything.
    let trimmed = text.trim();
    if opentide_spl::code_start(trimmed) >= trimmed.len() {
        return Err(TextError::Unreadable);
    }
    let sent = spl_search(text);
    let root = tree(&sent).ok_or(TextError::Unreadable)?;
    if let Some(command) = writing(&root) {
        return Err(TextError::Writes(command));
    }
    if rest_writes(&root) {
        return Err(TextError::Rest);
    }
    let before = top_stages(&root).map_or(0, |stages| stages.len());
    let mut whole = sent;
    for (_, stage) in tail {
        whole.push_str("\n| ");
        whole.push_str(stage);
    }
    let stages = opentide_spl::syntax_tree(&whole)
        .and_then(|root| top_stages(&root))
        .ok_or(TextError::Appended)?;
    let names: Vec<String> = stages.iter().skip(before).map(stage_name).collect();
    let expected: Vec<&str> = tail.iter().map(|(name, _)| *name).collect();
    if stages.len() != before + tail.len() || names != expected {
        return Err(TextError::Appended);
    }
    Ok(whole)
}

/// The columns the alert model needs, quoted.
fn columns_of(columns: &[String]) -> Result<Vec<String>, TextError> {
    columns.iter().map(|column| quoted(column)).collect()
}

/// `names` as a list that follows another name: each after a comma.
fn after_comma(names: &[String]) -> String {
    names.iter().fold(String::new(), |mut list, name| {
        list.push_str(", ");
        list.push_str(name);
        list
    })
}

/// The stage that reads the clock into [`AT`].
///
/// A row with no `_time` (an aggregation dropped it) is read at the last second
/// inside `span`, a literal, so it stays in the half-open window and in the last
/// bin; the text does not depend on `now()`.
fn clock_stage(span: TimeWindow) -> (&'static str, String) {
    let last = span
        .end
        .checked_sub(Duration::from_secs(1))
        .unwrap_or(span.start)
        .max(span.start);
    (
        "eval",
        format!("eval {AT} = coalesce(_time, {})", epoch(last)),
    )
}

/// The row search for `request`'s text over `span`.
///
/// # Errors
///
/// Why the text is not sent ([`TextError`]).
pub fn rows_text(request: &RowsRequest, span: TimeWindow) -> Result<String, TextError> {
    let columns = columns_of(&request.columns)?;
    assemble(
        &request.text,
        &[
            clock_stage(span),
            ("table", format!("table {AT}{}", after_comma(&columns))),
        ],
    )
}

/// The count search for `request`'s text over `span`: the rows per bin of
/// `request.bin` (whole seconds, at least one) and per group column.
///
/// # Errors
///
/// Why the text is not sent ([`TextError`]).
pub fn bins_text(request: &BinsRequest, span: TimeWindow) -> Result<String, TextError> {
    let columns = columns_of(&request.columns)?;
    let seconds = request.bin.as_secs().max(1);
    let mut tail = vec![
        clock_stage(span),
        ("bin", format!("bin {AT} span={seconds}s")),
    ];
    if !request.columns.is_empty() {
        tail.push((
            "fillnull",
            format!("fillnull value=\"{NULL_GROUP}\" {}", columns.join(" ")),
        ));
    }
    tail.push((
        "stats",
        format!("stats count AS {COUNT} BY {AT}{}", after_comma(&columns)),
    ));
    assemble(&request.text, &tail)
}

/// `at` as epoch seconds, exact to the nanosecond, written with at least three
/// decimals (`1764583200.000`): no floating point.
pub fn epoch(at: Timestamp) -> String {
    // A span before 1970 is not a thing a rule's window is.
    let at = at.max(Timestamp::UNIX_EPOCH);
    let nanos = at.subsec_nanosecond();
    let mut fraction = format!("{nanos:09}");
    while fraction.len() > 3 && fraction.ends_with('0') {
        fraction.pop();
    }
    format!("{}.{fraction}", at.as_second())
}

/// An epoch in seconds as text (`1764583200`, `1764583200.5`) as an instant;
/// `None` for anything else, a negative or an exponent included.
pub fn parse_epoch(text: &str) -> Option<Timestamp> {
    let text = text.trim();
    let (seconds, fraction) = text.split_once('.').unwrap_or((text, ""));
    if seconds.is_empty()
        || !seconds.bytes().all(|byte| byte.is_ascii_digit())
        || fraction.len() > 9
        || !fraction.bytes().all(|byte| byte.is_ascii_digit())
    {
        return None;
    }
    let nanos: i32 = format!("{fraction:0<9}").parse().ok()?;
    Timestamp::new(seconds.parse().ok()?, nanos).ok()
}

/// `span` cut at the multiples of `length` since the epoch: the parts, in
/// order, each inside it. A `length` of zero is one part; a span that is empty
/// is one part too (the search answers nothing).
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

/// A value of a job's entry or a result as a flag: a boolean, `1` or `true`.
fn truthy(value: Option<&Json>) -> bool {
    match value {
        Some(Json::Bool(flag)) => *flag,
        Some(Json::Str(text)) => matches!(text.trim().to_ascii_lowercase().as_str(), "1" | "true"),
        Some(other) => other.as_u64() == Some(1),
        None => false,
    }
}

/// Whether `messages` (a job's or a page's) holds one of type `WARN`, `ERROR`
/// or `FATAL`: an array of `{type, text}`, or an object keyed by the type. The
/// type is read, never the text.
fn warns(messages: &Json) -> bool {
    !crate::completeness::splunk(Some(messages)).is_complete()
}

/// What a job's entry says (`content`), by field name.
#[derive(Debug, Default, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the job's own flags, one per field of its entry"
)]
struct Progress {
    /// `isDone`.
    done: bool,
    /// `isFailed`, or `dispatchState` `FAILED`.
    failed: bool,
    /// `dispatchState` of a job ended without finishing (`USER_CANCEL`,
    /// `INTERNAL_CANCEL`, `BAD_INPUT_CANCEL`, `QUIT`).
    cancelled: bool,
    /// `isFinalized`: the search was stopped before it finished.
    finalized: bool,
    /// `resultCount`.
    count: Option<u64>,
    /// A message of type `WARN`, `ERROR` or `FATAL`.
    warned: bool,
    /// `runDuration`.
    run_time: Option<Duration>,
}

impl Progress {
    // unproved(pending #5281)
    fn of(body: &Json) -> Self {
        let content = body
            .get("entry")
            .and_then(Json::as_array)
            .and_then(|entries| entries.first())
            .and_then(|entry| entry.get("content"));
        let Some(content) = content else {
            return Self::default();
        };
        let state = content
            .get("dispatchState")
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_ascii_uppercase();
        Self {
            done: truthy(content.get("isDone")),
            failed: truthy(content.get("isFailed")) || state == "FAILED",
            cancelled: matches!(
                state.as_str(),
                "USER_CANCEL" | "INTERNAL_CANCEL" | "BAD_INPUT_CANCEL" | "QUIT"
            ),
            finalized: truthy(content.get("isFinalized")),
            count: content.get("resultCount").and_then(|count| match count {
                Json::Str(text) => text.trim().parse().ok(),
                other => other.as_u64(),
            }),
            warned: content.get("messages").is_some_and(warns),
            run_time: run_time::splunk(content),
        }
    }
}

/// The rows of a job (or of several, joined), as the objects Splunk answers.
#[derive(Debug)]
struct Results {
    rows: Vec<Json>,
    extent: Extent,
    /// How long the job ran, or the jobs together.
    run_time: Total,
}

impl Results {
    /// The result of a job a limit cut before any row was read.
    fn cut() -> Self {
        Self {
            rows: Vec::new(),
            extent: Extent::cut(),
            run_time: Total::of(None),
        }
    }

    fn observations(
        &self,
        tenant: &str,
        columns: &[String],
    ) -> Result<Vec<Observation>, ConnectorError> {
        self.rows
            .iter()
            .map(|row| {
                let when =
                    parse_epoch(&cell_text(row.get(AT))).ok_or_else(|| unreadable(tenant))?;
                Ok(Observation::new(when).with_group(
                    columns
                        .iter()
                        .map(|column| cell_text(row.get(column.as_str()))),
                ))
            })
            .collect()
    }

    fn bins(&self, tenant: &str, columns: &[String]) -> Result<Vec<Bin>, ConnectorError> {
        self.rows
            .iter()
            .map(|row| {
                let start =
                    parse_epoch(&cell_text(row.get(AT))).ok_or_else(|| unreadable(tenant))?;
                let count = cell_text(row.get(COUNT))
                    .trim()
                    .parse::<u64>()
                    .map_err(|_| unreadable(tenant))?;
                Ok(Bin {
                    start,
                    count,
                    group: columns
                        .iter()
                        .map(|column| match cell_text(row.get(column.as_str())) {
                            text if text == NULL_GROUP => String::new(),
                            text => text,
                        })
                        .collect(),
                })
            })
            .collect()
    }
}

/// A cell as text: a string as it is, `null` and no cell as nothing, any other
/// value (a number, a multi-value field's list) as JSON.
fn cell_text(cell: Option<&Json>) -> String {
    match cell {
        None | Some(Json::Null) => String::new(),
        Some(Json::Str(text)) => text.clone(),
        Some(other) => Json::to_text(other),
    }
}

/// The events of a count search's rows: the sum of the field [`COUNT`], else
/// `count`, by name. A row without it, or whose value is not a count, is
/// refused: no other field is guessed to be one.
fn events_of(rows: &[Json], tenant: &str) -> Result<u64, ConnectorError> {
    rows.iter().try_fold(0_u64, |sum, row| {
        let cell = COUNT_COLUMNS.iter().find_map(|name| row.get(name));
        let count = cell_text(cell)
            .trim()
            .parse::<u64>()
            .map_err(|_| unreadable(tenant))?;
        Ok(sum.saturating_add(count))
    })
}

impl Backtester for SplunkBacktest {
    fn limits(&self) -> Limits {
        Limits {
            max_span: MAX_SPAN,
            max_rows: MAX_ROWS,
            native_chunk: None,
            concurrency: CONCURRENCY,
            per_minute: None,
            request_timeout: REQUEST_TIMEOUT,
        }
    }

    /// The shortest period over exactly the indexes the rule reads
    /// ([`SplunkBacktest::retention_for`]); over every enabled index when it
    /// names none the backtest can read, as before.
    fn retention<'a>(
        &'a self,
        cx: TenantContext<'a>,
        _now: Timestamp,
        sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(self.retention_for(cx, sources))
    }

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
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.clone();
            if request.language != LanguageId::Spl || request.filter.count_query.trim().is_empty() {
                return Err(ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    None,
                    format!("the backtest has no SPL count query for the sources on {tenant}"),
                    None,
                ));
            }
            let text = assemble(&request.filter.count_query, &[])
                .map_err(|error| unplaceable(&tenant, &error))?;
            self.vet(cx, &request.filter.count_query).await?;
            let results = self.search(cx, &text, request.span).await?;
            // A search the limits cut counts a lower bound, which is partial.
            let partial = results.extent.lower_bound();
            Ok(SourceEvents {
                events: events_of(&results.rows, &tenant)?,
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
                None,
                format!("Splunk has no native backtest to run on {tenant}"),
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

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    // --- the clock -----------------------------------------------------

    #[test]
    fn an_epoch_is_exact_with_at_least_three_decimals() {
        assert_eq!(epoch(at("2026-12-01T10:00:00Z")), "1796119200.000");
        assert_eq!(epoch(at("2026-12-01T10:00:00.5Z")), "1796119200.500");
        assert_eq!(epoch(at("2026-12-01T10:00:00.123Z")), "1796119200.123");
        assert_eq!(
            epoch(at("2026-12-01T10:00:00.123456Z")),
            "1796119200.123456"
        );
        assert_eq!(
            epoch(at("2026-12-01T10:00:00.000000001Z")),
            "1796119200.000000001"
        );
        assert_eq!(epoch(at("2026-12-01T10:00:00.1000Z")), "1796119200.100");
        assert_eq!(epoch(Timestamp::UNIX_EPOCH), "0.000");
        // before 1970 is the epoch, never a malformed number
        assert_eq!(epoch(at("1969-12-31T23:59:58.5Z")), "0.000");
    }

    #[test]
    fn an_epoch_text_is_read_back_exactly() {
        for text in [
            "2026-12-01T10:00:00Z",
            "2026-12-01T10:00:00.5Z",
            "2026-12-01T10:00:00.123456789Z",
            "2026-12-01T10:00:00.000000001Z",
        ] {
            assert_eq!(parse_epoch(&epoch(at(text))), Some(at(text)), "{text}");
        }
        assert_eq!(parse_epoch("1796119200"), Some(at("2026-12-01T10:00:00Z")));
        assert_eq!(
            parse_epoch(" 1796119200.5 "),
            Some(at("2026-12-01T10:00:00.5Z"))
        );
        assert_eq!(parse_epoch("12."), Timestamp::new(12, 0).ok());
        assert_eq!(parse_epoch("0"), Some(Timestamp::UNIX_EPOCH));
        // nine decimals are read, ten are not
        assert_eq!(
            parse_epoch("1.123456789"),
            Timestamp::new(1, 123_456_789).ok()
        );
        assert_eq!(parse_epoch("1.1234567891"), None);
    }

    #[test]
    fn what_is_not_an_epoch_is_not_read() {
        for text in [
            "",
            " ",
            ".5",
            "-1",
            "-1.5",
            "+1",
            "1e9",
            "1.5e3",
            "1.2.3",
            "12a",
            "1.a",
            // ten decimals that parse as a small number, and a sign in the
            // fraction that parse takes for one
            "1.0000000001",
            "1.+5",
            "+1.5",
            "now",
            "٣٤",
            "99999999999999999999",
            "9999999999999",
        ] {
            assert_eq!(parse_epoch(text), None, "{text:?}");
        }
    }

    // --- chunks ----------------------------------------------------------

    #[test]
    fn a_span_is_cut_at_multiples_of_the_chunk() {
        let parts = chunks(
            window("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z"),
            Duration::from_hours(24),
        );
        assert_eq!(
            parts,
            vec![
                window("2026-12-01T10:00:00Z", "2026-12-02T00:00:00Z"),
                window("2026-12-02T00:00:00Z", "2026-12-03T00:00:00Z"),
                window("2026-12-03T00:00:00Z", "2026-12-03T10:00:00Z"),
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
            vec![window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z")]
        );
        // one nanosecond more is a part of its own
        let parts = chunks(
            window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00.000000001Z"),
            Duration::from_hours(24),
        );
        assert_eq!(parts.len(), 2);
    }

    #[test]
    fn a_zero_chunk_or_an_empty_span_is_one_part() {
        let span = window("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z");
        assert_eq!(chunks(span, Duration::ZERO), vec![span]);
        let empty = window("2026-12-01T10:00:00Z", "2026-12-01T10:00:00Z");
        assert_eq!(chunks(empty, Duration::from_hours(1)), vec![empty]);
        let backwards = window("2026-12-01T10:00:00Z", "2026-12-01T09:00:00Z");
        assert_eq!(chunks(backwards, Duration::from_hours(1)), vec![backwards]);
    }

    #[test]
    fn a_chunk_is_a_whole_number_of_bins_and_at_least_one() {
        let bin = Duration::from_mins(5);
        assert_eq!(chunk_length(None, Duration::ZERO), MAX_SPAN);
        assert_eq!(chunk_length(None, bin), MAX_SPAN);
        assert_eq!(
            chunk_length(Some(Duration::from_secs(1000)), bin),
            Duration::from_mins(15)
        );
        assert_eq!(
            chunk_length(Some(Duration::from_mins(15)), bin),
            Duration::from_mins(15)
        );
        // shorter than a bin: one bin
        assert_eq!(chunk_length(Some(Duration::from_secs(60)), bin), bin);
        // no unit: the hint as it is, never beyond the longest span
        assert_eq!(
            chunk_length(Some(Duration::from_secs(1000)), Duration::ZERO),
            Duration::from_secs(1000)
        );
        assert_eq!(
            chunk_length(Some(Duration::from_hours(24 * 90)), Duration::ZERO),
            MAX_SPAN
        );
    }

    // --- a name, and the tree ---------------------------------------------------

    #[test]
    fn a_name_is_double_quoted_with_its_escapes() {
        assert_eq!(quoted("user"), Ok("\"user\"".to_owned()));
        assert_eq!(quoted("src ip"), Ok("\"src ip\"".to_owned()));
        assert_eq!(quoted("a\"b"), Ok("\"a\\\"b\"".to_owned()));
        assert_eq!(quoted("a\\b"), Ok("\"a\\\\b\"".to_owned()));
        assert_eq!(quoted("Zoë"), Ok("\"Zoë\"".to_owned()));
        assert_eq!(quoted("a-b+c"), Ok("\"a-b+c\"".to_owned()));
    }

    #[test]
    fn a_name_that_cannot_be_written_is_refused_one_case_each() {
        for name in ["", "a*", "*", "-a", "+a", "a\nb", "a\tb", "a\u{0}b"] {
            assert_eq!(quoted(name), Err(TextError::Column), "{name:?}");
        }
    }

    #[test]
    fn the_stages_after_the_text_are_checked_on_the_tree() {
        // as they come out
        assert_eq!(
            assemble("index=a", &[("eval", "eval x = 1".to_owned())]),
            Ok("search index=a\n| eval x = 1".to_owned())
        );
        // a stage that is not the command it says
        assert_eq!(
            assemble("index=a", &[("table", "eval x = 1".to_owned())]),
            Err(TextError::Appended)
        );
        // a stage that is two
        assert_eq!(
            assemble("index=a", &[("eval", "eval x = 1 | eval y = 2".to_owned())]),
            Err(TextError::Appended)
        );
        // a stage that does not parse
        assert_eq!(
            assemble("index=a", &[("eval", "eval x =".to_owned())]),
            Err(TextError::Appended)
        );
        // a stage swallowed by the text before it
        assert_eq!(
            assemble("index=a \"open", &[("eval", "eval x = 1".to_owned())]),
            Err(TextError::Unreadable)
        );
    }

    #[test]
    fn a_text_with_no_search_is_unreadable() {
        for text in [
            "",
            "   ",
            "\n",
            "``` only a comment ```",
            "index=a [ search",
        ] {
            assert_eq!(assemble(text, &[]), Err(TextError::Unreadable), "{text:?}");
        }
        assert_eq!(assemble("index=a", &[]), Ok("search index=a".to_owned()));
        assert_eq!(
            assemble("  | tstats count where index=a  ", &[]),
            Ok("| tstats count where index=a".to_owned())
        );
    }

    /// The arguments a writing command takes for its grammar to parse it.
    fn arguments(name: &str) -> &'static str {
        match name {
            "collect" | "mcollect" | "meventcollect" => " index=x",
            "createrss" => " path=x",
            "dbxoutput" => " output=x",
            "input" => " add",
            "outputcsv" | "outputlookup" => " x.csv",
            "run" | "script" => " x",
            "sendalert" => " notable",
            "sendemail" => " to=x",
            "map" => " search=\"search index=b\"",
            "savedsearch" => " x",
            "dbxquery" => " query=\"select 1\"",
            "dbxlookup" => " x",
            "fit" => " LinearRegression y from x into m",
            "runshellscript" => " x.sh",
            "summaryindex" => " index=x",
            "sichart" | "sistats" | "sitimechart" | "sitop" | "sirare" => " count by x",
            "tscollect" => " namespace=x",
            _ => "",
        }
    }

    #[test]
    fn every_writing_command_is_refused_wherever_it_stands() {
        for name in WRITING {
            let text = format!("index=a | {name}{}", arguments(name));
            assert_eq!(assemble(&text, &[]), Err(TextError::Writes(name)), "{text}");
            let nested = format!("index=a [ search index=b | {name}{} ]", arguments(name));
            assert_eq!(
                assemble(&nested, &[]),
                Err(TextError::Writes(name)),
                "{nested}"
            );
        }
        // any case
        assert_eq!(
            assemble("index=a | OutputLookup x.csv", &[]),
            Err(TextError::Writes("outputlookup"))
        );
    }

    #[test]
    fn a_writer_hidden_in_a_map_or_deep_in_subsearches_is_refused() {
        // the search of a map is a string this file cannot read: map is refused
        assert_eq!(
            assemble(
                r#"index=a | map search="search index=b | outputlookup x.csv""#,
                &[]
            ),
            Err(TextError::Writes("map"))
        );
        // a writer three levels deep
        assert_eq!(
            assemble(
                "index=a [ search index=b [ search index=c [ search index=d | outputlookup x.csv ] ] ]",
                &[]
            ),
            Err(TextError::Writes("outputlookup"))
        );
        // in the sub-pipeline of a command's own argument
        for text in [
            "index=a | append [ search index=b | outputlookup x.csv ]",
            "index=a | appendcols [ search index=b | collect index=x ]",
            "index=a | appendpipe [ outputlookup x.csv ]",
            "index=a | join host [ search index=b | sendalert notable ]",
            "index=a | foreach x [ outputlookup y.csv ]",
            "index=a | union [ search index=b | delete ]",
            "| multisearch [ search index=a ] [ search index=b | outputlookup x.csv ]",
        ] {
            assert!(
                matches!(assemble(text, &[]), Err(TextError::Writes(_))),
                "{text}: {:?}",
                assemble(text, &[])
            );
        }
        // and the same text without the writer is read
        assert!(assemble("index=a | append [ search index=b ]", &[]).is_ok());
    }

    #[test]
    fn a_rest_command_is_a_get_or_refused() {
        for method in ["post", "POST", "delete", "put", "\"post\"", "'post'"] {
            let text = format!("| rest /services/x method={method}");
            assert_eq!(assemble(&text, &[]), Err(TextError::Rest), "{text}");
        }
        for text in [
            "| rest /services/x",
            "| rest /services/x method=get",
            "| rest /services/x method=GET",
            "| rest /services/x method=\"get\"",
            "| rest /services/data/indexes splunk_server=* count=0",
        ] {
            assert!(assemble(text, &[]).is_ok(), "{text}");
        }
        // in a subsearch too
        assert_eq!(
            assemble(
                "index=a [ | rest /services/x method=post | fields title ]",
                &[]
            ),
            Err(TextError::Rest)
        );
        // a field called method is not the option
        assert!(assemble("index=a method=post", &[]).is_ok());
    }

    #[test]
    fn a_name_that_is_a_writing_command_but_not_a_stage_is_not_one() {
        for text in [
            "index=a collect=1",
            "index=a | stats count by delete",
            "index=a | eval run = 1",
            "index=a | rename input as script",
            "index=a | search sendemail",
        ] {
            assert!(assemble(text, &[]).is_ok(), "{text}");
        }
    }

    #[test]
    fn the_writing_commands_are_sorted_lower_case_and_unique() {
        let mut sorted = WRITING.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(sorted, WRITING);
        assert!(WRITING.iter().all(|name| *name == name.to_lowercase()));
    }

    #[test]
    fn the_index_search_parses_and_is_a_generating_command() {
        assert_eq!(
            assemble(INDEXES, &[]),
            Ok(INDEXES.to_owned()),
            "the search that lists the indexes parses"
        );
    }

    #[test]
    fn a_denylisted_endpoint_is_not_one_the_backtester_sends() {
        for forbidden in FORBIDDEN {
            assert!(
                !INDEXES.contains(forbidden),
                "{forbidden} is in the index search"
            );
        }
    }

    // --- what a job says ---------------------------------------------------------

    #[test]
    fn a_flag_is_a_boolean_or_one_or_true() {
        assert!(truthy(Some(&Json::Bool(true))));
        assert!(!truthy(Some(&Json::Bool(false))));
        for text in ["1", "true", "TRUE", " True "] {
            assert!(truthy(Some(&Json::Str(text.into()))), "{text:?}");
        }
        for text in ["0", "false", "", "yes", "2"] {
            assert!(!truthy(Some(&Json::Str(text.into()))), "{text:?}");
        }
        assert!(truthy(Some(&Json::Int(1))));
        assert!(!truthy(Some(&Json::Int(0))));
        assert!(!truthy(Some(&Json::Int(2))));
        assert!(!truthy(Some(&Json::Null)));
        assert!(!truthy(None));
    }

    #[test]
    fn a_message_of_warn_error_or_fatal_type_is_a_warning_in_either_shape() {
        for kind in ["WARN", "warn", "ERROR", "Error", "FATAL"] {
            let messages = json(&format!(r#"[{{"type": "{kind}", "text": "x"}}]"#));
            assert!(warns(&messages), "{kind}");
        }
        for kind in ["INFO", "DEBUG", ""] {
            let messages = json(&format!(
                r#"[{{"type": "{kind}", "text": "warn error fatal"}}]"#
            ));
            assert!(!warns(&messages), "{kind:?}");
        }
        assert!(!warns(&json("[]")));
        assert!(!warns(&json(r#"[{"text": "x"}]"#)));
        assert!(!warns(&json(r#"[{"type": 1}]"#)));
        // by level
        for level in ["warn", "error", "fatal", "WARN", "ERROR", "FATAL"] {
            let messages = json(&format!(r#"{{"info": ["a"], "{level}": ["b"]}}"#));
            assert!(warns(&messages), "{level}");
        }
        assert!(!warns(&json(r#"{"info": ["a"], "warn": []}"#)));
        assert!(!warns(&json(r#"{"info": ["a"], "warn": null}"#)));
        assert!(warns(&json(r#"{"warn": "a limit"}"#)));
        assert!(!warns(&json(r#"{}"#)));
        assert!(!warns(&json(r#""WARN""#)));
        assert!(!warns(&Json::Null));
    }

    fn entry(content: &str) -> Json {
        json(&format!(r#"{{"entry": [{{"content": {content}}}]}}"#))
    }

    #[test]
    fn a_job_says_done_failed_cancelled_finalized_its_count_and_its_warnings() {
        let none = Progress::default();
        assert_eq!(Progress::of(&entry("{}")), none);
        assert_eq!(Progress::of(&json("{}")), none);
        assert_eq!(Progress::of(&json(r#"{"entry": []}"#)), none);
        assert_eq!(
            Progress::of(&entry(r#"{"isDone": true, "resultCount": 7}"#)),
            Progress {
                done: true,
                count: Some(7),
                ..none
            }
        );
        assert_eq!(
            Progress::of(&entry(r#"{"isDone": "1", "resultCount": "42"}"#)),
            Progress {
                done: true,
                count: Some(42),
                ..none
            }
        );
        assert_eq!(
            Progress::of(&entry(r#"{"isFinalized": true}"#)),
            Progress {
                finalized: true,
                ..none
            }
        );
        assert_eq!(
            Progress::of(&entry(r#"{"isFailed": true}"#)),
            Progress {
                failed: true,
                ..none
            }
        );
        assert_eq!(
            Progress::of(&entry(r#"{"dispatchState": "failed"}"#)),
            Progress {
                failed: true,
                ..none
            }
        );
        for state in ["USER_CANCEL", "INTERNAL_CANCEL", "BAD_INPUT_CANCEL", "QUIT"] {
            assert_eq!(
                Progress::of(&entry(&format!(r#"{{"dispatchState": "{state}"}}"#))),
                Progress {
                    cancelled: true,
                    ..none
                },
                "{state}"
            );
        }
        for state in [
            "QUEUED",
            "PARSING",
            "RUNNING",
            "FINALIZING",
            "DONE",
            "PAUSE",
        ] {
            assert_eq!(
                Progress::of(&entry(&format!(r#"{{"dispatchState": "{state}"}}"#))),
                none,
                "{state}"
            );
        }
        assert_eq!(
            Progress::of(&entry(r#"{"messages": [{"type": "WARN", "text": "x"}]}"#)),
            Progress {
                warned: true,
                ..none
            }
        );
        assert_eq!(
            Progress::of(&entry(r#"{"messages": [{"type": "INFO", "text": "x"}]}"#)),
            none
        );
        // a count that is not a number is none
        assert_eq!(
            Progress::of(&entry(r#"{"resultCount": "many"}"#)).count,
            None
        );
    }

    // --- cells and counts -----------------------------------------------------------

    #[test]
    fn a_cell_is_text_nothing_is_empty_and_a_list_is_json() {
        assert_eq!(cell_text(None), "");
        assert_eq!(cell_text(Some(&Json::Null)), "");
        assert_eq!(cell_text(Some(&Json::Str("Zoë".into()))), "Zoë");
        assert_eq!(cell_text(Some(&Json::Int(5))), "5");
        assert_eq!(cell_text(Some(&json(r#"["a", "b"]"#))), r#"["a","b"]"#);
    }

    #[test]
    fn the_events_are_the_count_field_by_name_and_ours_wins() {
        let rows = |text: &str| -> Vec<Json> { serde_json::from_str::<Vec<Json>>(text).unwrap() };
        assert_eq!(events_of(&rows(r#"[{"count": "5"}]"#), "t").unwrap(), 5);
        assert_eq!(
            events_of(&rows(r#"[{"opentide_count": "7", "count": "5"}]"#), "t").unwrap(),
            7
        );
        assert_eq!(
            events_of(&rows(r#"[{"count": 3}, {"count": "4"}]"#), "t").unwrap(),
            7
        );
        assert_eq!(events_of(&[], "t").unwrap(), 0);
        // an integer group column is never a count
        assert!(events_of(&rows(r#"[{"EventCode": "4625"}]"#), "t").is_err());
        assert!(events_of(&rows(r#"[{"count": "x"}]"#), "t").is_err());
        assert!(events_of(&rows(r#"[{"count": "-1"}]"#), "t").is_err());
        // a sum that would wrap saturates
        let big = format!(r#"[{{"count": "{}"}}, {{"count": "1"}}]"#, u64::MAX);
        assert_eq!(events_of(&rows(&big), "t").unwrap(), u64::MAX);
    }

    #[test]
    fn a_failure_is_the_class_and_status_with_fixed_text() {
        let text = |status| match failure(status, "soc") {
            ConnectorError::Inconclusive {
                status: got,
                message,
                detail,
                ..
            } => {
                assert_eq!(got, status);
                assert_eq!(detail, None);
                format!("inconclusive: {message}")
            }
            ConnectorError::Refused {
                message, detail, ..
            } => {
                assert_eq!(detail, None);
                format!("refused: {message}")
            }
            other => panic!("{other:?}"),
        };
        for status in [408, 429, 500, 502, 503, 599] {
            assert_eq!(
                text(status),
                format!(
                    "inconclusive: Splunk answered HTTP {status} to the backtest's search on soc"
                )
            );
        }
        for status in [400, 403, 404, 405, 409] {
            assert_eq!(
                text(status),
                format!("refused: Splunk refused the backtest's search with HTTP {status} on soc")
            );
        }
    }

    #[test]
    fn the_pacer_key_is_a_stable_digest_of_the_tenant() {
        assert_eq!(key_of("soc"), key_of("soc"));
        assert_ne!(key_of("soc"), key_of("soc2"));
    }

    #[test]
    fn the_limits_are_the_documented_ones() {
        assert_eq!(CONCURRENCY, 2);
        assert_eq!(MAX_ROWS, 500_000);
        assert_eq!(MAX_LEN as u64, MAX_ROWS);
        assert_eq!(WAIT_MARGIN, Duration::from_secs(60));
        assert_eq!(REQUEST_TIMEOUT, Duration::from_mins(5));
        assert_eq!(MAX_WAIT, Duration::from_mins(20));
        assert_eq!(PAGE, 10_000);
    }
}
