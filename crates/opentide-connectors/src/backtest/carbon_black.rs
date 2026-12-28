//! Carbon Black Cloud's backtester (`specs/backtest.md`, Platforms; RFC 0023
//! sections 5.5 and 5.6 and A.11; issue #3660): an **estimate** from the
//! process search over the replayed span, never a watchlist or a report read or
//! written.
//!
//! A watchlist's query IOC runs every 5 minutes over a rolling hour and is not
//! retroactive, so opentide cannot replay it. It counts the processes the
//! report's query finds: one row per distinct `process_guid`, which the alert
//! model then groups as alerts are (`threat_id`, unverified for watchlist
//! alerts: RFC question 14). The platform's evaluation of a watchlist on existing
//! data returns hits, not alerts: it is not used for the count (it is kept for
//! calibration).
//!
//! # The search
//!
//! The report's Lucene (Carbon Black dialect) query, as deploy builds it, is
//! sent as it is: the window is the job's own `time_range`, never spliced into
//! the text, so no query edit is made. Text that does not parse
//! (`opentide_lucene::syntax_tree`) is refused (fixed text) and nothing is sent.
//! No `search_validation` is posted: it would spend the tenant's POST budget on
//! a query deploy already checked, and a query the tenant refuses is refused at
//! the start.
//!
//! The search is sorted by `device_timestamp` and then `process_guid` (ascending),
//! so a page cannot shift under the next. The sort's field names and shape are
//! **unverified**.
//!
//! A search is asynchronous: `POST .../search_jobs` starts it, `GET .../results`
//! with `rows=0` is polled until the processes it `completed` reach those it
//! `contacted` (nothing is read from the `message`), and the results are paged
//! `rows` at a time until the vendor's own total (`num_available`) is read,
//! never because a page came back short; with no total it is read until a page is
//! empty, and the chunk is `partial`, since completeness cannot be judged. An
//! empty window (nothing contacted or completed, and the vendor's "no data"
//! message) settles at once as zero rows. A search has no stop call: a
//! cancelled run stops asking, which also stops spending the POST budget.
//!
//! One row per process: a document whose `process_guid` is already held is the
//! server repeating itself and is dropped, across pages and chunks. A row's
//! time is its `device_timestamp` and its group is read by the column's name;
//! its identity is the `process_guid`. A row that has no readable time is
//! refused (the whole call, with fixed text), never dropped and never kept.
//! Rows are clamped to each chunk's half-open `[start, end)`, after the
//! completeness of the chunk is decided. The clamp and the dedupe across chunks
//! both rest on `device_timestamp` (**unverified**): a process whose time falls
//! outside the `time_range` it was found in is dropped by the clamp, and may not
//! be found in another chunk.
//!
//! # Completeness
//!
//! A chunk is `truncated` when the vendor holds fewer rows than matched
//! (`num_found` above `num_available`), when more than [`MAX_ROWS`] distinct
//! processes are found (exactly [`MAX_ROWS`] is complete), when a search outlives
//! [`MAX_JOB`], and when a request times out or answers `504`: the rows read so
//! far are kept and the request is never sent again. A page that is empty
//! before the total is reached is `partial`.
//!
//! # Pace
//!
//! The tenant allows 1,000 `POST`s in 5 minutes across every search API, so the
//! process holds one [`Pacer`](crate::pace::Pacer) per tenant ([`shared_pace`]) of [`PACED_POSTS`]
//! (a margin below) in [`PACE_WINDOW`]; each start takes a place, and so does
//! each resend. [`CONCURRENCY`] searches run at once. The retries are this
//! file's own loop on the pacer, never the transport's: a `429` is sent again
//! after its `Retry-After` (nothing started); a `408`, `502` or `503` only for a
//! poll or a page, never for a start, where it is
//! [`ConnectorError::Inconclusive`]. The connector's own `opentide query`
//! does not take a place in this pacer yet.
//!
//! # What a failure says
//!
//! The error class and the HTTP status with fixed text, never the vendor's
//! words: drift's rule (`docs/cli/drift.md`, "What a report prints"). A `401`
//! or `403` is [`ConnectorError::Authentication`]; unset credentials are a setup
//! error, before any request.
//!
//! # Not used
//!
//! Counts per bin (the search counts processes, not events: the planner reads
//! rows) and the native backtest. The source count takes the count query the
//! planner supplies and reads the vendor's `num_found`; with none it is refused,
//! never `0`.
//!
//! # Least privilege
//!
//! The API key needs the Enterprise Search / process search read permission
//! (`org.search.events` READ) and none of the watchlist, report or alert
//! permissions (**unverified**).
//!
//! Read-only: `FORBIDDEN` lists what this file must never name and
//! `tests/backtest_read_only.rs` holds it to that.

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU16, Ordering};
use std::sync::{Arc, LazyLock, Mutex};
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_core::LanguageId;
use serde::Deserialize;

use super::extent::{Extent, Parts};
use super::kql::{chunk_length, chunks};
use super::slots::{Pace, key_of};
use super::{
    Backtester, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceRequest,
};
use crate::answer::Answer;
use crate::carbon_black::{JOB_ROWS, PLATFORM};
use crate::connector::{BoxFuture, TenantContext, TimeWindow, utc_z};
use crate::error::ConnectorError;
use crate::retry::Attempt;
use crate::segment::seg;
use crate::tenant::TenantLabel;

/// What this file's code must not contain: the names of the platform's write
/// endpoints, by endpoint and not by verb (a search is a `POST`). Read by
/// `tests/backtest_read_only.rs`; the strings inside this constant are not
/// checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // Watchlists and their reports: create, update, delete.
    "watchlistmgr",
    // The deploy's calls on them and the drift read-back.
    "deploy_report",
    "held_report",
    // The evaluation of a watchlist on existing data: hits, kept for calibration.
    "watchlist_evaluation",
    // Alert writes (dismissal, workflow).
    "/alerts/",
    "workflow",
    "dismiss",
];

/// The most distinct processes a chunk holds before it is `truncated`.
pub const MAX_ROWS: u64 = JOB_ROWS as u64;
/// [`MAX_ROWS`] as a length.
const MAX_LEN: usize = 10_000;
const _: () = assert!(MAX_LEN as u64 == MAX_ROWS);
/// Results read per page.
pub const PAGE_ROWS: usize = 500;
/// The longest span one search covers when the request suggests no chunk (ours).
pub const MAX_SPAN: Duration = Duration::from_hours(24);
/// How long the platform keeps the events a process search reads.
pub const RETENTION: Duration = Duration::from_hours(24 * 30);
/// Searches in flight at once (ours: the vendor states none).
pub const CONCURRENCY: u32 = 2;
/// The `POST`s the vendor allows in one [`PACE_WINDOW`], across its search APIs.
pub const VENDOR_POSTS: usize = 1000;
/// The `POST`s a backtest makes in one [`PACE_WINDOW`]: a margin below the
/// vendor's.
pub const PACED_POSTS: usize = 900;
/// The window the vendor's 1,000 `POST`s are counted in.
pub const PACE_WINDOW: Duration = Duration::from_secs(300);
/// The longest a search is polled before its rows so far are read and the chunk
/// is `truncated`.
pub const MAX_JOB: Duration = Duration::from_secs(600);
/// How long one request may wait: [`Limits::request_timeout`], which the
/// executor applies to the tenant's client as the read timeout
/// `backtest_connection` applies. Every call
/// here answers at once (a start, a poll, a page), so it is short. The backtester
/// sets no timeout on a request of its own: it cannot lengthen the client's
/// per-read limit.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(60);
/// The wait between two polls.
pub const POLL_DELAY: Duration = crate::carbon_black::POLL_DELAY;
/// The column a row's time is read from.
const TIME: &str = "device_timestamp";
/// The column a row's identity is read from.
const GUID: &str = "process_guid";

/// The pace of the vendor's limits: [`PACED_POSTS`] in [`PACE_WINDOW`],
/// [`CONCURRENCY`] searches at once.
pub fn pace() -> Pace {
    Pace::new(PACED_POSTS, PACE_WINDOW, CONCURRENCY as usize)
}

/// The pace of one tenant, shared by every backtest of the process: the
/// vendor's 1,000 `POST`s in 5 minutes are the tenant's, across its search
/// APIs, so rules run side by side spend one budget.
pub fn shared_pace(tenant: &TenantLabel) -> Arc<Pace> {
    static PACES: LazyLock<Mutex<HashMap<TenantLabel, Arc<Pace>>>> = LazyLock::new(Mutex::default);
    Arc::clone(
        PACES
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .entry(tenant.clone())
            .or_insert_with(|| Arc::new(pace())),
    )
}

/// The Carbon Black Cloud backtester: sends to the tenant's `url`.
#[derive(Debug)]
pub struct CarbonBlackBacktest {
    /// A pace of this backtester's own (a test's); `None` is the tenant's
    /// process-wide one ([`shared_pace`]).
    pace: Option<Arc<Pace>>,
    job: Duration,
    poll: Duration,
}

impl Default for CarbonBlackBacktest {
    fn default() -> Self {
        Self {
            pace: None,
            job: MAX_JOB,
            poll: POLL_DELAY,
        }
    }
}

impl CarbonBlackBacktest {
    /// A backtester on the tenant's shared pace.
    pub fn new() -> Self {
        Self::default()
    }

    /// The same backtester on `pace` of its own.
    #[must_use]
    pub fn paced(mut self, pace: Pace) -> Self {
        self.pace = Some(Arc::new(pace));
        self
    }

    /// The same backtester reading a search's rows so far after `job` of polling.
    #[must_use]
    pub fn job_timeout(mut self, job: Duration) -> Self {
        self.job = job;
        self
    }

    /// The same backtester polling every `poll`.
    #[must_use]
    pub fn polling(mut self, poll: Duration) -> Self {
        self.poll = poll;
        self
    }

    fn pace_of(&self, tenant: &TenantLabel) -> Arc<Pace> {
        self.pace.clone().unwrap_or_else(|| shared_pace(tenant))
    }

    /// The tenant's address, organisation and token, all set.
    fn org(cx: TenantContext<'_>) -> Result<Org, ConnectorError> {
        Ok(Org {
            server: cx
                .tenant
                .secret("url")?
                .expose()
                .trim_end_matches('/')
                .to_owned(),
            key: cx.tenant.secret("org_key")?.expose().to_owned(),
            token: cx.tenant.secret("token")?.clone(),
        })
    }

    /// One send of a call: a place for a `POST`, the request, and what the
    /// status makes of it.
    async fn send_once(
        &self,
        cx: TenantContext<'_>,
        org: &Org,
        call: &Call<'_>,
    ) -> Result<Sent, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        if call.kind == Kind::Start {
            self.pace_of(&cx.tenant.label)
                .pacer
                .wait(key_of(&tenant), cx.cancel)
                .await?;
        }
        let mut builder = cx
            .http
            .request(call.method.clone(), call.url)
            .secret_header("X-Auth-Token", org.token.expose())
            .header("Accept", "application/json");
        if let Some(body) = call.body {
            builder = builder
                .header("Content-Type", "application/json")
                .body(body.to_vec());
        }
        if call.kind == Kind::Start {
            // Starting a search changes nothing the tenant keeps.
            builder = builder.read_only();
        }
        let mut request = builder.build().map_err(|error| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: tenant.clone(),
            message: error.describe(),
        })?;
        // Never the transport's own resend: it would not pass the pacer, and a
        // start must not be sent twice.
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
            401 | 403 => Err(ConnectorError::authentication(
                PLATFORM,
                &tenant,
                Some(status),
                format!(
                    "Carbon Black Cloud refused the backtest's API key for {tenant} with HTTP {status}"
                ),
            )),
            // The server's own limit: never sent again.
            504 => Ok(Sent::Done(Fetched::Cut)),
            429 => Ok(Sent::Limited(status, retry_after)),
            408 | 502 | 503 if call.kind != Kind::Start => Ok(Sent::Limited(status, retry_after)),
            _ => Ok(Sent::Done(Fetched::Answer(Answer::new(
                status,
                content_type,
                body,
                started.elapsed(),
                &credentials,
            )))),
        }
    }

    /// A call with its resends: this loop's, on the pacer.
    async fn call(
        &self,
        cx: TenantContext<'_>,
        org: &Org,
        call: &Call<'_>,
    ) -> Result<Fetched, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let last = AtomicU16::new(0);
        let fetched = cx
            .tenant
            .http
            .retry
            .wait_out(
                self.pace_of(&cx.tenant.label).pacer.clock(),
                cx.cancel,
                || async {
                    match self.send_once(cx, org, call).await? {
                        Sent::Done(fetched) => Ok::<_, ConnectorError>(Attempt::Done(fetched)),
                        Sent::Limited(status, retry_after) => {
                            last.store(status, Ordering::Relaxed);
                            Ok(Attempt::RateLimited(retry_after))
                        }
                    }
                },
            )
            .await?;
        fetched.ok_or_else(|| failure(last.load(Ordering::Relaxed), &tenant))
    }

    /// The answer of `call` when it is a `200`, `None` when the server's own
    /// limit cut it.
    async fn ok(
        &self,
        cx: TenantContext<'_>,
        org: &Org,
        call: &Call<'_>,
    ) -> Result<Option<Answer>, ConnectorError> {
        match self.call(cx, org, call).await? {
            Fetched::Cut => Ok(None),
            Fetched::Answer(answer) if answer.status == 200 => Ok(Some(answer)),
            Fetched::Answer(answer) => Err(failure(answer.status, &cx.tenant.label.tenant)),
        }
    }

    /// One process search over `span`: started, polled, read. A slot is held
    /// from the start to the last page.
    async fn search(
        &self,
        cx: TenantContext<'_>,
        text: &str,
        span: TimeWindow,
        pages: bool,
    ) -> Result<Found, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let org = Self::org(cx)?;
        let pace = self.pace_of(&cx.tenant.label);
        let _slot = tokio::select! {
            slot = pace.slots.acquire() => slot.map_err(|_| ConnectorError::Cancelled)?,
            () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
        };
        let processes = format!(
            "{}/api/investigate/v2/orgs/{}/processes",
            org.server,
            seg(&cx.tenant.label, &org.key)?
        );
        let body = serde_json::to_vec(&serde_json::json!({
            "query": text,
            "rows": JOB_ROWS,
            "sort": [
                {"field": TIME, "order": "asc"},
                {"field": GUID, "order": "asc"},
            ],
            "time_range": {"end": utc_z(span.end), "start": utc_z(span.start)},
        }))
        .map_err(|_| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: tenant.clone(),
            message: "the backtest's request cannot be written".into(),
        })?;
        let url = format!("{processes}/search_jobs");
        let Some(started) = self
            .ok(
                cx,
                &org,
                &Call {
                    method: crate::transport::Method::POST,
                    url: &url,
                    body: Some(&body),
                    kind: Kind::Start,
                },
            )
            .await?
        else {
            // No job is known: nothing to read, nothing to send again.
            return Ok(Found::new(Extent::cut()));
        };
        let id = started
            .read::<Started>()
            .and_then(|started| started.job_id)
            .map(|id| id.to_text())
            .filter(|id| !id.trim().is_empty())
            .ok_or_else(|| {
                ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    Some(started.status),
                    format!(
                        "Carbon Black Cloud answered the backtest's search on {tenant} with no job"
                    ),
                    None,
                )
            })?;
        let results = format!(
            "{processes}/search_jobs/{}/results",
            seg(&cx.tenant.label, &id)?
        );
        let mut found = Found::new(Extent::whole());
        let polled = self.poll(cx, &org, &results, &mut found).await?;
        // A search cut by the server has nothing to read; one out of time has
        // what it found so far.
        if matches!(polled, Polled::Cut | Polled::Empty) || !pages {
            return Ok(found);
        }
        self.read_pages(cx, &org, &results, &mut found).await?;
        Ok(found)
    }

    /// Polls until the search is complete, out of time or cut (`found` says
    /// so for the last two).
    async fn poll(
        &self,
        cx: TenantContext<'_>,
        org: &Org,
        results: &str,
        found: &mut Found,
    ) -> Result<Polled, ConnectorError> {
        let tenant = &cx.tenant.label.tenant;
        // A `job` the clock cannot add has no deadline.
        let deadline = tokio::time::Instant::now().checked_add(self.job);
        let url = format!("{results}?start=0&rows=0");
        loop {
            let Some(answer) = self
                .ok(
                    cx,
                    org,
                    &Call {
                        method: crate::transport::Method::GET,
                        url: &url,
                        body: None,
                        kind: Kind::Poll,
                    },
                )
                .await?
            else {
                found.extent = found.extent.and(Extent::cut());
                return Ok(Polled::Cut);
            };
            let Some(page) = answer.read::<Page>() else {
                return Err(not_a_result(tenant, Some(answer.status)));
            };
            found.matched = count(page.num_found.as_ref());
            found.available = count(page.num_available.as_ref());
            let (contacted, completed) = (
                count(page.contacted.as_ref()).unwrap_or(0),
                count(page.completed.as_ref()).unwrap_or(0),
            );
            let job = crate::completeness::carbon_black_job(
                contacted,
                completed,
                says_no_data(page.message.as_ref()),
            );
            if job == crate::completeness::Job::Finished {
                return Ok(Polled::Complete);
            }
            // An empty window answers no process contacted and says so: the
            // vendor's own "no data" signal (as the connector's `run` reads it),
            // used only here and only with nothing contacted or completed. It is
            // zero rows, not a search to poll until its time runs out.
            if job == crate::completeness::Job::Empty {
                found.matched = Some(0);
                found.available = Some(0);
                return Ok(Polled::Empty);
            }
            if deadline.is_some_and(|deadline| tokio::time::Instant::now() >= deadline) {
                found.extent = found.extent.and(Extent::cut());
                return Ok(Polled::Late);
            }
            tokio::select! {
                biased;
                () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
                () = tokio::time::sleep(self.poll) => {}
            }
        }
    }

    /// Reads the results page by page until the vendor's total is read, or,
    /// when it names none, until a page is empty. Completeness that the vendor's
    /// counts cannot judge (no `num_available`, or no `num_found` to compare it
    /// with) is `partial`.
    async fn read_pages(
        &self,
        cx: TenantContext<'_>,
        org: &Org,
        results: &str,
        found: &mut Found,
    ) -> Result<(), ConnectorError> {
        let read = self.read_all_pages(cx, org, results, found).await;
        if read.is_ok()
            && !crate::completeness::carbon_black(found.matched, found.available).is_complete()
        {
            found.extent = found.extent.and(Extent::of(true, false));
        }
        read
    }

    async fn read_all_pages(
        &self,
        cx: TenantContext<'_>,
        org: &Org,
        results: &str,
        found: &mut Found,
    ) -> Result<(), ConnectorError> {
        let tenant = &cx.tenant.label.tenant;
        let mut seen: HashSet<String> = HashSet::new();
        let mut start = 0_usize;
        loop {
            let url = format!("{results}?start={start}&rows={PAGE_ROWS}");
            let Some(answer) = self
                .ok(
                    cx,
                    org,
                    &Call {
                        method: crate::transport::Method::GET,
                        url: &url,
                        body: None,
                        kind: Kind::Page,
                    },
                )
                .await?
            else {
                found.extent = found.extent.and(Extent::cut());
                return Ok(());
            };
            let Some(page) = answer.read::<Page>() else {
                return Err(not_a_result(tenant, Some(answer.status)));
            };
            found.matched = count(page.num_found.as_ref()).or(found.matched);
            let total = count(page.num_available.as_ref()).or(found.available);
            found.available = total;
            let received = page.results.len();
            let mut brought = 0_usize;
            for item in page.results {
                let fresh = match item.get(GUID).and_then(Json::as_str) {
                    Some(guid) => seen.insert(guid.to_owned()),
                    None => true,
                };
                if fresh {
                    brought += 1;
                    found.items.push(item);
                }
            }
            if found.items.len() > MAX_LEN {
                found.items.truncate(MAX_LEN);
                found.extent = found.extent.and(Extent::cut());
                return Ok(());
            }
            start = start.saturating_add(received);
            let Some(total) = total else {
                // No vendor total: read on until a page is empty (or repeats
                // the ones before it, a server that ignores `start`); the cap
                // above ends it at the latest.
                if received == 0 {
                    break;
                }
                if brought == 0 {
                    found.extent = found.extent.and(Extent::of(true, false));
                    break;
                }
                continue;
            };
            let total = usize::try_from(total).unwrap_or(usize::MAX);
            if start >= total {
                break;
            }
            if received == 0 {
                // The vendor's total says more, and a page brought none.
                found.extent = found.extent.and(Extent::of(true, false));
                break;
            }
        }
        // The vendor holds fewer rows than matched: a cap on its side.
        if let (Some(matched), Some(held)) = (found.matched, found.available) {
            found.extent = found.extent.and(Extent::of(false, matched > held));
        }
        Ok(())
    }

    // unproved(pending #5281)
    async fn read_rows(
        &self,
        cx: TenantContext<'_>,
        request: &RowsRequest,
    ) -> Result<Rows, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        search_text(&request.text, request.language, &tenant)?;
        if request.clock != opentide_compile::backtest::Clock::Event {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                None,
                format!("the backtest of {tenant} reads the event clock only"),
                None,
            ));
        }
        let chunk = chunk_length(request.chunk_hint, Duration::ZERO, MAX_SPAN);
        let mut observations = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        let parts = chunks(request.span, chunk);
        let mut read = Parts::new(parts.len());
        for part in parts {
            let found = self.search(cx, &request.text, part, true).await?;
            read.add(found.extent);
            for item in found.items {
                let at = cell_time(item.get(TIME)).ok_or_else(|| unreadable(&tenant))?;
                // Half-open `[start, end)`, after the chunk's completeness.
                if !(part.start <= at && at < part.end) {
                    continue;
                }
                let guid = item.get(GUID).and_then(Json::as_str).map(str::to_owned);
                if let Some(guid) = &guid
                    && !seen.insert(guid.clone())
                {
                    continue;
                }
                let mut observation = super::Observation::new(at)
                    .with_group(request.columns.iter().map(|name| cell_text(item.get(name))));
                if let Some(guid) = guid {
                    observation = observation.with_id(guid);
                }
                observations.push(observation);
            }
        }
        let mut extent = read.extent();
        if observations.len() > MAX_LEN {
            observations.truncate(MAX_LEN);
            extent = extent.and(Extent::cut());
        }
        Ok(Rows {
            observations,
            truncated: extent.truncated(),
            partial: extent.partial(),
            // The API documents no run time.
            run_time: None,
        })
    }
}

/// The tenant's address, organisation and token.
struct Org {
    server: String,
    key: String,
    token: crate::Secret,
}

/// What a call is, which decides what may be sent again.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// The start of a search: only a `429` (not executed) is sent again.
    Start,
    /// A poll.
    Poll,
    /// A page of results.
    Page,
}

/// One request of a search.
struct Call<'a> {
    method: crate::transport::Method,
    url: &'a str,
    body: Option<&'a [u8]>,
    kind: Kind,
}

/// What one request came to: an answer, or the server's own limit.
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

/// How a poll ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Polled {
    /// Every process was contacted and has completed.
    Complete,
    /// The window holds no data: nothing was contacted and the vendor says so.
    Empty,
    /// The search outlived its time.
    Late,
    /// The server's own limit cut the request.
    Cut,
}

/// What a search found.
struct Found {
    /// The distinct processes read, in the order served.
    items: Vec<Json>,
    /// The vendor's `num_found` and `num_available`.
    matched: Option<u64>,
    available: Option<u64>,
    extent: Extent,
}

impl Found {
    /// A search with nothing read of it yet, of `extent`.
    const fn new(extent: Extent) -> Self {
        Self {
            items: Vec::new(),
            matched: None,
            available: None,
            extent,
        }
    }
}

/// What `search_jobs` answers: the id of the job it started.
#[derive(Default, Deserialize)]
struct Started {
    #[serde(default)]
    job_id: Option<Json>,
}

/// A search's results, with `rows=0` or a page of them.
#[derive(Default, Deserialize)]
struct Page {
    #[serde(default)]
    contacted: Option<Json>,
    #[serde(default)]
    completed: Option<Json>,
    #[serde(default)]
    num_found: Option<Json>,
    #[serde(default)]
    num_available: Option<Json>,
    #[serde(default)]
    message: Option<Json>,
    #[serde(default)]
    results: Vec<Json>,
}

/// Whether a poll's `message` is the vendor's "no data" signal for an empty
/// window.
pub(crate) fn says_no_data(message: Option<&Json>) -> bool {
    message
        .and_then(Json::as_str)
        .is_some_and(|text| text.contains("No data available"))
}

/// A whole number: a number, or a string of digits.
pub(crate) fn count(cell: Option<&Json>) -> Option<u64> {
    let cell = cell?;
    cell.as_u64().or_else(|| cell.as_str()?.trim().parse().ok())
}

/// What a request that did not answer `200` says: the class and the status,
/// fixed text.
fn failure(status: u16, tenant: &str) -> ConnectorError {
    if matches!(status, 401 | 403) {
        ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(status),
            format!(
                "Carbon Black Cloud refused the backtest's API key for {tenant} with HTTP {status}"
            ),
        )
    } else if crate::error::is_inconclusive(status) {
        ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!(
                "Carbon Black Cloud answered HTTP {status} to the backtest's search on {tenant}"
            ),
            None,
        )
    } else {
        ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!(
                "Carbon Black Cloud refused the backtest's search with HTTP {status} on {tenant}"
            ),
            None,
        )
    }
}

fn not_a_result(tenant: &str, status: Option<u16>) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        status,
        format!("Carbon Black Cloud answered the backtest's search on {tenant} with no result"),
        None,
    )
}

/// A row whose time cannot be read.
fn unreadable(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!(
            "Carbon Black Cloud answered the backtest's search on {tenant} with a row that has no readable time"
        ),
        None,
    )
}

/// A cell as text: a string as it is, `null` or nothing as nothing, any other
/// value as JSON.
fn cell_text(cell: Option<&Json>) -> String {
    match cell {
        None | Some(Json::Null) => String::new(),
        Some(Json::Str(text)) => text.clone(),
        Some(other) => Json::to_text(other),
    }
}

/// A cell as an instant: an RFC 3339 string.
fn cell_time(cell: Option<&Json>) -> Option<Timestamp> {
    cell?.as_str()?.parse().ok()
}

/// Whether `text` is a query the search can take: Lucene that parses and holds
/// something. Refused with fixed text otherwise, before anything is sent.
fn search_text(text: &str, language: LanguageId, tenant: &str) -> Result<(), ConnectorError> {
    if language != LanguageId::Lucene {
        return Err(ConnectorError::refused(
            PLATFORM,
            tenant,
            None,
            format!("the backtest of {tenant} reads Lucene only"),
            None,
        ));
    }
    // The shape is read off the Lucene syntax tree: a text that does not parse,
    // or holds no query, is `Unknown`.
    if opentide_analysis::backtest::classify(LanguageId::Lucene, text)
        == opentide_analysis::backtest::QueryShape::Unknown
    {
        return Err(ConnectorError::refused(
            PLATFORM,
            tenant,
            None,
            format!(
                "the backtest cannot read the rule's query on {tenant}: it does not parse or holds no query"
            ),
            None,
        ));
    }
    Ok(())
}

impl Backtester for CarbonBlackBacktest {
    fn limits(&self) -> Limits {
        Limits {
            max_span: MAX_SPAN,
            max_rows: MAX_ROWS,
            native_chunk: None,
            concurrency: CONCURRENCY,
            per_minute: u32::try_from(PACED_POSTS as u64 * 60 / PACE_WINDOW.as_secs()).ok(),
            request_timeout: REQUEST_TIMEOUT,
        }
    }

    fn retention<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _now: Timestamp,
        _sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        // The platform keeps 30 days of events (RFC 0023 A.11); there is no call
        // that says so for a tenant.
        Box::pin(async { Ok(Some(RETENTION)) })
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
                format!(
                    "Carbon Black Cloud has no count per bin to read on {tenant}: the backtest reads rows"
                ),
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
            if request.filter.count_query.trim().is_empty() {
                return Err(ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    None,
                    format!("the backtest has no count query for the sources on {tenant}"),
                    None,
                ));
            }
            search_text(&request.filter.count_query, request.language, &tenant)?;
            // `num_found` counts processes, not events: the planner builds no
            // count query for Lucene today (06b gives none, so data presence is
            // "cannot say"), and this is reached only when it is given one.
            let mut events = 0_u64;
            let parts = chunks(request.span, MAX_SPAN);
            let mut read = Parts::new(parts.len());
            for part in parts {
                let found = self
                    .search(cx, request.filter.count_query.trim(), part, false)
                    .await?;
                // A search cut short or out of time counts what it matched: a
                // lower bound.
                read.add(found.extent);
                if found.extent.truncated() && found.matched.is_none() {
                    continue;
                }
                let matched = found.matched.ok_or_else(|| not_a_result(&tenant, None))?;
                events = events.saturating_add(matched);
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
                format!("Carbon Black Cloud has no native backtest to run on {tenant}"),
                None,
            ))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_count_is_a_number_or_digits_and_nothing_else() {
        assert_eq!(count(Some(&Json::from(7_u64))), Some(7));
        assert_eq!(count(Some(&Json::Str(" 7 ".into()))), Some(7));
        assert_eq!(count(Some(&Json::Str("seven".into()))), None);
        assert_eq!(count(Some(&Json::from(-1_i64))), None);
        assert_eq!(count(None), None);
    }

    #[test]
    fn a_time_is_an_rfc_3339_string_and_nothing_else() {
        let at: Timestamp = "2026-12-01T10:00:00Z".parse().unwrap();
        assert_eq!(
            cell_time(Some(&Json::Str("2026-12-01T10:00:00.000Z".into()))),
            Some(at)
        );
        assert_eq!(cell_time(Some(&Json::from(1_796_119_200_000_i64))), None);
        assert_eq!(cell_time(Some(&Json::Str("later".into()))), None);
        assert_eq!(cell_time(None), None);
    }

    #[test]
    fn a_cell_is_text_null_is_nothing_and_other_values_are_json() {
        assert_eq!(cell_text(Some(&Json::Str("é".into()))), "é");
        assert_eq!(cell_text(Some(&Json::Null)), "");
        assert_eq!(cell_text(None), "");
        assert_eq!(cell_text(Some(&Json::from(5_u64))), "5");
    }

    #[test]
    fn a_failure_is_its_class_with_fixed_text() {
        assert!(matches!(
            failure(401, "t"),
            ConnectorError::Authentication { .. }
        ));
        assert!(matches!(
            failure(403, "t"),
            ConnectorError::Authentication { .. }
        ));
        for status in [408_u16, 429, 500, 503] {
            assert!(
                matches!(failure(status, "t"), ConnectorError::Inconclusive { status: s, .. } if s == status),
                "{status}"
            );
        }
        for status in [400_u16, 404, 409] {
            assert!(
                matches!(failure(status, "t"), ConnectorError::Refused { .. }),
                "{status}"
            );
        }
        assert_eq!(
            failure(404, "soc").to_string(),
            "Carbon Black Cloud refused the backtest's search with HTTP 404 on soc"
        );
    }

    #[test]
    fn the_limits_are_the_vendors_margin_and_ours() {
        let limits = CarbonBlackBacktest::new().limits();
        assert_eq!(limits.max_rows, MAX_ROWS);
        assert_eq!(limits.request_timeout, REQUEST_TIMEOUT);
        assert_eq!(limits.per_minute, Some(180));
        const { assert!(PACED_POSTS < VENDOR_POSTS) };
    }
}
