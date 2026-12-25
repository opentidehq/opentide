//! Carbon Black Cloud (UC-4.3, #833): the watchlist reports a deploy writes
//! ([`CarbonBlack::deploy_report`]), the process searches `opentide query`
//! runs ([`CarbonBlack::run`]) and the `search_validation` check of
//! `validate query --live` ([`CarbonBlack::check`]).
//!
//! Every call carries `X-Auth-Token: <token>`; a body is compact JSON with
//! `Content-Type: application/json`. A search is validated, started as a
//! job, polled every half second until every searcher completed (or the
//! timeout passed), then read in pages. A status outside 2xx (a redirect
//! too) is an [`SdkError`] whose text names the status, the method and the
//! URI, then the body's text.

use crate::segment::seg;
use std::time::{Duration, Instant};

use opentide_compile::json::Json;
use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity, Refusal};
use serde::Deserialize;
use serde_json::{Map, Value};

use crate::answer::Answer;
use crate::connector::{
    AuditError, AuditRequest, BoxFuture, DeployEvent, DeployOutcome, DeployRequest, DeployWarning,
    Deployer, Expect, LiveCheck, LiveValidator, Operation, Platform, Prober, QueryOutcome,
    QueryRequest, QueryRunner, RULE_UNCHANGED, Row, TenantContext, columns_of, flatten,
    kept_undeleted, refused_delete, utc_z,
};
use crate::error::ConnectorError;
use crate::paging;
use crate::reply::{Member, lenient};
use crate::retry::RetryPolicy;
use crate::{HttpSettings, Secret};

mod retire;

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::CarbonBlackCloud.as_str();

/// How long between two polls of a running search (`time.sleep(.5)`).
pub const POLL_DELAY: Duration = Duration::from_millis(500);

/// The rows a search job is created for (`args["rows"] = 10000`).
pub const JOB_ROWS: i64 = 10_000;

/// The HTTP settings of a Carbon Black Cloud tenant: *timeout* on each
/// request, and the connectors' retries.
pub fn http_settings(timeout: Duration) -> HttpSettings {
    HttpSettings {
        timeout,
        retry: RetryPolicy::standard(),
        ..HttpSettings::default()
    }
}

/// An error status Carbon Black Cloud answered, by what it means for the
/// run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SdkError {
    /// HTTP 401: the API key was refused.
    Unauthorized(String),
    /// Any other error status, or an answer that cannot be read: the HTTP
    /// status Carbon Black answered (`None` for a refusal the client finds
    /// before any request), and what happened.
    Api(Option<u16>, String),
}

impl SdkError {
    /// What happened.
    pub fn text(&self) -> &str {
        match self {
            Self::Unauthorized(text) | Self::Api(_, text) => text,
        }
    }

    /// The HTTP status Carbon Black answered: `401` for a refused key.
    pub fn status(&self) -> Option<u16> {
        match self {
            Self::Unauthorized(_) => Some(401),
            Self::Api(status, _) => *status,
        }
    }
}

/// The error *answer* to `method uri` is, or `None` for a 2xx: a 3xx is an
/// error too, a redirect the client could not follow (#1142):
/// `Carbon Black Cloud answered HTTP <status> <reason> to <method> <uri>`,
/// then the body's text when there is one.
fn sdk_error(method: &str, uri: &str, answer: &Answer) -> Option<SdkError> {
    let status = answer.status;
    if (200..300).contains(&status) {
        return None;
    }
    let reason = crate::transport::StatusCode::from_u16(status)
        .ok()
        .and_then(|status| status.canonical_reason())
        .map(|reason| format!(" {reason}"))
        .unwrap_or_default();
    let mut message =
        format!("Carbon Black Cloud answered HTTP {status}{reason} to {method} {uri}");
    if status == 401 {
        message.push_str(" (check the API ID and key)");
    }
    let text = answer.text();
    let text = text.trim();
    if !text.is_empty() {
        message.push_str(&format!(": {text}"));
    }
    Some(if status == 401 {
        SdkError::Unauthorized(message)
    } else {
        SdkError::Api(Some(status), message)
    })
}

/// What a deploy of one rule does to its watchlist report: the fields the deployer worked
/// out from the rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReportDeploy {
    /// The rule's UUID: its IOC's id.
    pub uuid: String,
    /// The rule's name, trimmed: its report's title. Each rule is its own
    /// report (platform-carbon-black-cloud 1.4, #3619).
    pub name: String,
    /// The rule's description, trimmed.
    pub description: String,
    /// The block's query; new lines become spaces in the IOC.
    pub query: String,
    /// `true` unless the status disables or deletes the rule.
    pub deployment: bool,
    /// The report's tags: the status, the detection model and its
    /// techniques, the block's tags.
    pub tags: Vec<String>,
    /// The report's severity (`SEVERITY_MAPPING`).
    pub severity: i64,
    /// The watchlist the report is in (the block's, else the tenant's).
    pub watchlist: String,
    /// The time a built or updated report is stamped with, in epoch seconds.
    pub now: i64,
}

/// What the deploy did to the report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReportChange {
    /// A new report, added to the watchlist.
    Created,
    /// The report replaced: the rule's IOC alone, its fields the rule's.
    Updated,
    /// The tenant already holds the report as the deploy would send it
    /// ([`unchanged`]): nothing was written.
    Unchanged,
    /// The report deleted.
    Deleted,
    /// Nothing to retire: no report of that title.
    Absent,
}

/// What a deploy did: to the rule's own report, and to the other reports of
/// the watchlist that held the rule's IOC.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deployed {
    /// What the deploy did to the rule's report.
    pub change: ReportChange,
    /// The other reports the rule's IOC was taken out of, in the watchlist's
    /// order: reports rules shared before platform-carbon-black-cloud 1.4,
    /// which would otherwise alert for the rule a second time.
    pub elsewhere: Vec<Elsewhere>,
    /// The other reports that still hold the rule's IOC because taking it
    /// out failed, in the watchlist's order. Every report is tried, whatever
    /// the one before it answered; the rule's own report is written already.
    pub left: Vec<Left>,
}

/// A report other than the rule's own that still holds the rule's IOC: the
/// deploy could not take it out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Left {
    /// The report's title.
    pub title: String,
    /// The report's id.
    pub id: String,
    /// Why: the failure's text.
    pub reason: String,
}

/// A report other than the rule's own that held the rule's IOC, and what the
/// deploy did to it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Elsewhere {
    /// The report's title.
    pub title: String,
    /// `true` when the rule's IOC was its last, so the report was deleted;
    /// `false` when the report keeps other IOCs.
    pub deleted: bool,
}

/// The Carbon Black Cloud connector.
///
/// A run of `opentide drift` reads each tenant's watchlists and reports once,
/// however many rules it compares (`Reads`); a deploy keeps nothing.
#[derive(Debug, Default)]
pub struct CarbonBlack {
    /// The read-only backtester (`Platform::backtester`).
    backtest: crate::backtest::carbon_black::CarbonBlackBacktest,
    reads: std::sync::Mutex<std::collections::BTreeMap<String, std::sync::Arc<Reads>>>,
}

/// The tenant's base URL and token.
struct Org {
    server: String,
    key: String,
    token: Secret,
}

impl Org {
    fn of(cx: TenantContext<'_>) -> Result<Self, ConnectorError> {
        Ok(Self {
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
}

/// The body of a call that sends none (a `GET`, a `DELETE`).
const NO_BODY: Option<&Value> = None;

/// The end of the path of a query's validation, a `POST` that only reads it.
const SEARCH_VALIDATION: &str = "/search_validation";

// The bodies built here, rather than read from the tenant and sent back. Each
// struct lists its keys in sorted order, the order the `serde_json::Map` they
// replace wrote them in, so the bytes sent are unchanged.

/// A new watchlist report: the rule's IOC alone.
#[derive(serde::Serialize)]
struct NewReport<'a> {
    description: &'a str,
    iocs_v2: [&'a Value; 1],
    severity: i64,
    tags: Vec<&'a str>,
    timestamp: i64,
    title: &'a str,
}

/// A query for `search_validation`.
#[derive(serde::Serialize)]
struct SearchValidation<'a> {
    query: &'a str,
}

/// A process search job (`search_jobs`).
#[derive(serde::Serialize)]
struct SearchJob<'a> {
    query: &'a str,
    rows: i64,
    /// Always `null`: no sort is asked for.
    sort: Option<&'a str>,
    time_range: TimeRange<'a>,
}

/// A search job's window, as UTC timestamps (`utc_z`).
#[derive(serde::Serialize)]
struct TimeRange<'a> {
    end: &'a str,
    start: &'a str,
}

impl CarbonBlack {
    /// One request: the answer, or the [`SdkError`] for an error status.
    async fn call(
        cx: TenantContext<'_>,
        org: &Org,
        method: crate::transport::Method,
        path: &str,
        body: Option<&(impl serde::Serialize + ?Sized)>,
    ) -> Result<Result<Answer, SdkError>, ConnectorError> {
        let (uri, answer) = Self::send(cx, org, method.clone(), path, body).await?;
        Ok(match sdk_error(method.as_str(), &uri, &answer) {
            Some(error) => Err(error),
            None => Ok(answer),
        })
    }

    /// One request, whatever the status: the URI and the answer.
    async fn send(
        cx: TenantContext<'_>,
        org: &Org,
        method: crate::transport::Method,
        path: &str,
        body: Option<&(impl serde::Serialize + ?Sized)>,
    ) -> Result<(String, Answer), ConnectorError> {
        let uri = format!("{}{path}", org.server);
        let mut builder = cx
            .http
            .request(method, &uri)
            .secret_header("X-Auth-Token", org.token.expose());
        if let Some(body) = body {
            let bytes = serde_json::to_vec(body).map_err(|error| ConnectorError::Setup {
                platform: PLATFORM.into(),
                tenant: cx.tenant.label.tenant.clone(),
                message: format!("the request body cannot be written: {error}"),
            })?;
            builder = builder
                .header("Content-Type", "application/json")
                .body(bytes);
        }
        if path.ends_with(SEARCH_VALIDATION) {
            // A query's validation only reads it: a 429 or a gateway's 502,
            // 503 or 504 is sent again (#3425).
            builder = builder.idempotent();
        }
        let answer = crate::answer::exchange(cx, builder).await?;
        Ok((uri, answer))
    }

    /// Deletes the report *permit* is for, under the org's *reports* path: the
    /// URI and the answer.
    async fn delete_report(
        cx: TenantContext<'_>,
        org: &Org,
        reports: &str,
        permit: DeletePermit,
    ) -> Result<(String, Answer), ConnectorError> {
        let path = format!("{reports}/{}", seg(&cx.tenant.label, &permit.spend())?);
        Self::send(cx, org, crate::transport::Method::DELETE, &path, NO_BODY).await
    }

    /// A `GET`, `POST` or `PUT`: the answer's JSON (sorted keys; `None` for a
    /// 204), or the [`SdkError`] for an error status.
    async fn json(
        cx: TenantContext<'_>,
        org: &Org,
        method: crate::transport::Method,
        path: &str,
        body: Option<&(impl serde::Serialize + ?Sized)>,
    ) -> Result<Result<Option<Value>, SdkError>, ConnectorError> {
        let answer = match Self::call(cx, org, method, path, body).await? {
            Ok(answer) => answer,
            Err(error) => return Ok(Err(error)),
        };
        if answer.status == 204 {
            return Ok(Ok(None));
        }
        match serde_json::from_slice::<Value>(&answer.body) {
            Ok(value) => Ok(Ok(Some(value))),
            Err(error) => Ok(Err(SdkError::Api(
                Some(answer.status),
                format!(
                    "Carbon Black Cloud answered HTTP {} with a body that is not JSON ({error}): \
                     {}",
                    answer.status,
                    answer.text().trim()
                ),
            ))),
        }
    }

    /// A `GET`, `POST` or `PUT` read as the object type `T` the answer is
    /// (`T::default()` for a 204 and for JSON of another shape), or the
    /// [`SdkError`] for an error status or a body that is not JSON.
    async fn read<T>(
        cx: TenantContext<'_>,
        org: &Org,
        method: crate::transport::Method,
        path: &str,
        body: Option<&(impl serde::Serialize + ?Sized)>,
    ) -> Result<Result<T, SdkError>, ConnectorError>
    where
        T: serde::de::DeserializeOwned + Default,
    {
        let answer = match Self::call(cx, org, method, path, body).await? {
            Ok(answer) => answer,
            Err(error) => return Ok(Err(error)),
        };
        if answer.status == 204 {
            return Ok(Ok(T::default()));
        }
        Ok(crate::reply::read::<T>(&answer.body).ok_or_else(|| {
            // `Json`'s refusal, as `Answer::json` words it.
            let error = serde_json::from_slice::<Json>(&answer.body)
                .err()
                .map(|error| error.to_string())
                .unwrap_or_default();
            SdkError::Api(
                Some(answer.status),
                format!(
                    "Carbon Black Cloud answered HTTP {} with a body that is not JSON ({error}): \
                     {}",
                    answer.status,
                    answer.text().trim()
                ),
            )
        }))
    }

    /// A `GET` in a deploy: the JSON, or the refusal raised.
    async fn get(cx: TenantContext<'_>, org: &Org, path: &str) -> Result<Value, ConnectorError> {
        match Self::json(cx, org, crate::transport::Method::GET, path, NO_BODY).await? {
            Ok(value) => Ok(value.unwrap_or(Value::Null)),
            Err(error) => Err(Self::refused(cx, &error)),
        }
    }

    /// A deploy call the tenant refused: the [`SdkError`], raised out of the
    /// deployer.
    fn refused(cx: TenantContext<'_>, error: &SdkError) -> ConnectorError {
        match error {
            SdkError::Unauthorized(text) => ConnectorError::authentication(
                PLATFORM,
                &cx.tenant.label.tenant,
                error.status(),
                text.clone(),
            ),
            SdkError::Api(status, text) => ConnectorError::refused(
                PLATFORM,
                &cx.tenant.label.tenant,
                *status,
                text.clone(),
                None,
            ),
        }
    }

    /// Writes the rule's report (its IOC alone), or retires it; then takes
    /// the rule's IOC out of every other report of the watchlist that holds
    /// it, deleting a report it leaves empty (reports shared before
    /// platform-carbon-black-cloud 1.4, #3619). The rule's own report is
    /// written first, so the rule always has a report that alerts.
    pub async fn deploy_report(
        &self,
        cx: TenantContext<'_>,
        plan: &ReportDeploy,
    ) -> Result<Deployed, ConnectorError> {
        Self::write_report(cx, plan, false, &Clearance::by_caller())
            .await
            .map(|(done, ..)| done)
    }

    /// [`deploy_report`](Self::deploy_report), and, when *keep* (a run that
    /// cannot persist state on a tenant production uses,
    /// [`DeployRequest::keep_bound`]), what is left as it is: no report under
    /// another title is deleted or edited, and their titles are returned
    /// (deployment 1.20, "In a run that cannot persist state"). Nothing at
    /// all is written for a delete, or when the rule has no report under its
    /// title and another holds its IOC (a rename): a second report could not
    /// be told from production's once the change closes. The same goes when a
    /// report the deploy would delete, or take the rule's IOC out of, has no
    /// permit (*clearance*). Last, the ids of the [`Lookup::namesakes`] it left
    /// as they are.
    async fn write_report(
        cx: TenantContext<'_>,
        plan: &ReportDeploy,
        keep: bool,
        clearance: &Clearance,
    ) -> Result<(Deployed, Option<Kept>, Vec<String>), ConnectorError> {
        let org = Org::of(cx)?;
        let run = ReportRun {
            cx,
            org: &org,
            plan,
            clearance,
            watchlists_path: format!(
                "/threathunter/watchlistmgr/v3/orgs/{}/watchlists",
                seg(&cx.tenant.label, &org.key)?
            ),
            reports_path: format!(
                "/threathunter/watchlistmgr/v3/orgs/{}/reports",
                seg(&cx.tenant.label, &org.key)?
            ),
        };
        let Lookup {
            watchlist,
            report_ids,
            own,
            elsewhere,
            namesakes,
        } = run.lookup().await?;
        let mut kept = None;
        // Asked of every report that would go, before the first write.
        let mut gone = elsewhere
            .iter()
            .chain(own.iter().filter(|_| !plan.deployment));
        let refused = gone.find_map(|report| run.permit(&id_of(report)).err());
        let keep = keep || refused.is_some();
        if keep {
            let nothing = !plan.deployment || (own.is_none() && !elsewhere.is_empty());
            if nothing || !elsewhere.is_empty() {
                kept = Some(Kept {
                    titles: elsewhere.iter().map(title_of).collect(),
                    nothing,
                    refused,
                });
            }
            if nothing {
                let done = Deployed {
                    change: ReportChange::Absent,
                    elsewhere: Vec::new(),
                    left: Vec::new(),
                };
                return Ok((done, kept, namesakes));
            }
        }
        let ioc = ioc_of(plan);
        let change = match own {
            Some(existing) => run.change(existing, ioc).await?,
            None if plan.deployment => run.create(watchlist, report_ids, &ioc).await?,
            None => ReportChange::Absent,
        };
        let mut cleaned = Vec::with_capacity(elsewhere.len());
        let mut left = Vec::new();
        for report in elsewhere.into_iter().filter(|_| !keep) {
            match run.take_out(report).await {
                Ok(done) => cleaned.push(done),
                Err(failed) => left.push(failed),
            }
        }
        let done = Deployed {
            change,
            elsewhere: cleaned,
            left,
        };
        Ok((done, kept, namesakes))
    }

    /// A process search over the request's window:
    /// validated, started, polled until it completes, read until one row
    /// more than the limit.
    pub async fn run(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
    ) -> Result<QueryOutcome, ConnectorError> {
        let org = Org::of(cx)?;
        let search = Search {
            cx,
            org: &org,
            request,
            tenant: cx.tenant.label.tenant.clone(),
        };
        let results = search.start().await?;
        let submitted = Instant::now();
        // As the backtest reads it: a job with no data is not paged.
        let (found, matched, available) = match search.poll(&results, submitted).await? {
            crate::completeness::Job::Empty => (Vec::new(), Some(0), Some(0)),
            _ => search.pages(&results).await?,
        };
        let mut warnings = Vec::new();
        let completeness =
            crate::completeness::carbon_black(matched, available).warn(&mut warnings);
        let shown: Vec<Row> = found.iter().take(request.limit).cloned().collect();
        Ok(QueryOutcome {
            columns: columns_of(&shown),
            // The vendor holds fewer rows than matched: a cap on its side.
            truncated: found.len() > request.limit || matched > available && available.is_some(),
            rows: shown,
            completeness,
            warnings,
            vendor_query_id: None,
            sent: None,
            language: Some("lucene".into()),
        })
    }

    /// Carbon Black's `search_validation`:
    /// the query is parsed, no search runs.
    pub async fn check(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
    ) -> Result<LiveCheck, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let org = Org::of(cx)?;
        let answer: Result<Validation, SdkError> = Self::read(
            cx,
            &org,
            crate::transport::Method::POST,
            &format!(
                "/api/investigate/v2/orgs/{}/processes{SEARCH_VALIDATION}",
                seg(&cx.tenant.label, &org.key)?
            ),
            Some(&SearchValidation {
                query: &request.text,
            }),
        )
        .await?;
        let validated = match answer {
            Ok(validated) => validated,
            Err(SdkError::Unauthorized(text)) => {
                return Err(ConnectorError::authentication(
                    PLATFORM,
                    &tenant,
                    Some(401),
                    text,
                ));
            }
            Err(SdkError::Api(Some(status), text)) if crate::error::refuses_credential(status) => {
                return Err(ConnectorError::authentication(
                    PLATFORM,
                    &tenant,
                    Some(status),
                    text,
                ));
            }
            Err(SdkError::Api(status, text)) => {
                return Err(ConnectorError::Answer {
                    platform: PLATFORM.into(),
                    tenant,
                    address: crate::error::origin(&url::Url::parse(&org.server).map_err(|_| {
                        ConnectorError::Setup {
                            platform: PLATFORM.into(),
                            tenant: cx.tenant.label.tenant.clone(),
                            message: "url is not a URL".into(),
                        }
                    })?),
                    reason: text,
                    status,
                });
            }
        };
        if validated.valid.is_none() {
            return Err(crate::completeness::unanswered(
                PLATFORM,
                &tenant,
                "Carbon Black Cloud",
            ));
        }
        if rejection(&validated).is_some() {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                None,
                format!("Carbon Black Cloud refused the query on {tenant}"),
                Some("ensure each term has a value, and escape slashes, colons and spaces".into()),
            ));
        }
        Ok(LiveCheck::default())
    }
}

/// One process search: the tenant and the request its calls share.
struct Search<'a> {
    cx: TenantContext<'a>,
    org: &'a Org,
    request: &'a QueryRequest,
    tenant: String,
}

impl Search<'_> {
    /// *error* as the refusal of the query.
    fn refused(&self, error: SdkError) -> ConnectorError {
        let tenant = &self.tenant;
        match error {
            SdkError::Unauthorized(text) => ConnectorError::Authentication {
                platform: PLATFORM.into(),
                tenant: tenant.clone(),
                message: text,
                detail: None,
                status: Some(401),
            },
            SdkError::Api(Some(status), text) if crate::error::refuses_credential(status) => {
                ConnectorError::authentication(PLATFORM, tenant, Some(status), text)
            }
            SdkError::Api(status, text) => ConnectorError::refused(
                PLATFORM,
                tenant,
                status,
                format!("Carbon Black Cloud refused the query on {tenant}"),
                Some(text),
            ),
        }
    }

    /// Validates the query and starts the job: the path of the job's results.
    async fn start(&self) -> Result<String, ConnectorError> {
        let (cx, org, request) = (self.cx, self.org, self.request);
        let processes = format!(
            "/api/investigate/v2/orgs/{}/processes",
            seg(&cx.tenant.label, &org.key)?
        );
        let start = utc_z(request.window.start);
        let end = utc_z(request.window.end);
        let validated: Validation = CarbonBlack::read(
            cx,
            org,
            crate::transport::Method::POST,
            &format!("{processes}{SEARCH_VALIDATION}"),
            Some(&SearchValidation {
                query: &request.text,
            }),
        )
        .await?
        .map_err(|error| self.refused(error))?;
        if validated.valid.is_none() {
            return Err(crate::completeness::unanswered(
                PLATFORM,
                &cx.tenant.label.tenant,
                "Carbon Black Cloud",
            ));
        }
        if let Some(message) = rejection(&validated) {
            let sent = serde_json::json!({
                "time_range": {"start": start, "end": end},
                "query": request.text,
                "sort": null,
            });
            return Err(self.refused(SdkError::Api(
                None,
                format!("Invalid query: {sent}: {message}"),
            )));
        }
        let job = SearchJob {
            query: &request.text,
            rows: JOB_ROWS,
            sort: None,
            time_range: TimeRange {
                end: &end,
                start: &start,
            },
        };
        let started: Started = CarbonBlack::read(
            cx,
            org,
            crate::transport::Method::POST,
            &format!("{processes}/search_jobs"),
            Some(&job),
        )
        .await?
        .map_err(|error| self.refused(error))?;
        let job_id = job_id_of(&started);
        Ok(format!(
            "{processes}/search_jobs/{}/results",
            seg(&cx.tenant.label, &job_id)?
        ))
    }

    /// Polls the job at *results*, submitted at *submitted*, until it
    /// completes.
    async fn poll(
        &self,
        results: &str,
        submitted: Instant,
    ) -> Result<crate::completeness::Job, ConnectorError> {
        let (cx, org, request, tenant) = (self.cx, self.org, self.request, &self.tenant);
        loop {
            let status: Progress = CarbonBlack::read(
                cx,
                org,
                crate::transport::Method::GET,
                &format!("{results}?start=0&rows=0"),
                NO_BODY,
            )
            .await?
            .map_err(|error| self.refused(error))?;
            let (contacted, completed, message) = progress_of(&status);
            let job = crate::completeness::carbon_black_job(
                u64::try_from(contacted).unwrap_or(0),
                u64::try_from(completed).unwrap_or(0),
                message.contains("No data available"),
            );
            if job != crate::completeness::Job::Running {
                return Ok(job);
            }
            if submitted.elapsed() > request.timeout {
                return Err(ConnectorError::QueryTimedOut {
                    platform: PLATFORM.into(),
                    tenant: tenant.clone(),
                    message: format!(
                        "the process search did not finish within {}s on {tenant}",
                        request.timeout.as_secs_f64()
                    ),
                    detail: Some("narrow the window or raise --timeout".into()),
                    timeout: request.timeout,
                });
            }
            tokio::select! {
                biased;
                () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
                () = tokio::time::sleep(POLL_DELAY) => {}
            }
        }
    }

    /// The rows at *results*, read until one more than the limit.
    async fn pages(
        &self,
        results: &str,
    ) -> Result<(Vec<Row>, Option<u64>, Option<u64>), ConnectorError> {
        let (cx, org, request) = (self.cx, self.org, self.request);
        let wanted = request.limit.saturating_add(1);
        let counted = std::sync::Mutex::new((None, None));
        let counts = &counted;
        let rows = read_pages(wanted, |current| async move {
            let page = CarbonBlack::call(
                cx,
                org,
                crate::transport::Method::GET,
                &format!("{results}?start={current}&rows={wanted}"),
                NO_BODY,
            )
            .await?
            .map_err(|error| self.refused(error))?;
            // A page that is not JSON is an error, never an empty page (#1142).
            let Some(body) = page.read::<Page>() else {
                return Err(ConnectorError::Answer {
                    platform: PLATFORM.into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    address: url::Url::parse(&org.server)
                        .map(|url| crate::error::origin(&url))
                        .unwrap_or_else(|_| org.server.clone()),
                    reason: format!(
                        "reading the search's results: {}",
                        page.not_json_page().unwrap_or_default()
                    ),
                    status: Some(page.status),
                });
            };
            if crate::completeness::listing(&page.body, "/results", serde_json::Value::is_object)
                .is_none()
            {
                return Err(crate::completeness::unanswered(
                    PLATFORM,
                    &cx.tenant.label.tenant,
                    "Carbon Black Cloud",
                ));
            }
            let count = |cell: &Member| crate::backtest::carbon_black::count(cell.get());
            if let Ok(mut counts) = counts.lock() {
                counts.0 = count(&body.num_found).or(counts.0);
                counts.1 = count(&body.num_available).or(counts.1);
            }
            Ok(page_of(&body))
        })
        .await?;
        let (matched, available) = counted.lock().map(|counts| *counts).unwrap_or_default();
        Ok((rows, matched, available))
    }
}

/// The rows of a listing that wants `wanted`, read with `fetch` (from an
/// offset, the page's total and items) until it has them or the server has
/// no more. The rows to keep and whether to read on are the pager's proved
/// step (`paging::Rows`): at most `wanted` pages are read, whatever the
/// server answers. A row is held once by its `process_guid` (`paging::Seen`,
/// proved: an id is new once): a process search answers one aggregated
/// document per process, so a row whose process is already held is one the
/// server repeated, and is dropped. A page identical to the one before (a
/// server that ignores `start`) is not kept and ends the listing, as does a
/// page that brings no new row.
async fn read_pages<F, Fut>(wanted: usize, mut fetch: F) -> Result<Vec<Row>, ConnectorError>
where
    F: FnMut(usize) -> Fut,
    Fut: Future<Output = Result<(usize, Vec<Json>), ConnectorError>>,
{
    let mut found: Vec<Row> = Vec::new();
    let mut rows = paging::Rows::new(wanted);
    let mut seen = paging::Seen::new();
    let mut previous: Option<Vec<Json>> = None;
    let mut current: usize = 0;
    loop {
        let (total, items) = fetch(current).await?;
        let repeated = previous.as_ref() == Some(&items);
        let left = rows.left();
        let mut kept = 0;
        if !repeated {
            for item in &items {
                if kept == left {
                    break;
                }
                current = current.saturating_add(1);
                let fresh = match process_guid(item) {
                    Some(guid) => {
                        let fresh;
                        (seen, fresh) = seen.first_time(guid.to_owned());
                        fresh
                    }
                    None => true,
                };
                if fresh {
                    found.push(match item {
                        Json::Object(document) => flatten(document),
                        _ => Row::new(),
                    });
                    kept += 1;
                }
            }
        }
        let (_, more) = rows.page(kept, current < total, repeated);
        if !more {
            break;
        }
        previous = Some(items);
    }
    Ok(found)
}

/// A process search result's `process_guid`, when it has one as text.
fn process_guid(item: &Json) -> Option<&str> {
    match item {
        Json::Object(document) => match document.get("process_guid") {
            Some(Json::Str(guid)) => Some(guid),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a `PUT` of *sent* to a watchlist report would change nothing:
/// *held*, the report as `GET .../reports/{id}` answers it, already is the
/// body (the deploy and drift both call this).
///
/// The deploy builds *sent* from the held report (the `PUT` replaces the
/// whole report, so it sends every member back), changing `description`,
/// `tags`, `severity`, `iocs_v2` and `timestamp`. It is unchanged when:
///
/// 1. every member of either has the same value in the other, a missing
///    member being the same as one that is empty (`null`, `""`, `[]`,
///    `{}`), a number being compared by its value (`8` is `8.0`);
/// 2. `tags` are the same set, and `iocs_v2` the same IOCs by `id`, in any
///    order (the deploy puts its IOC last; "IOC order is not drift",
///    specifications `drift.md`);
/// 3. `timestamp` is not compared: the deploy stamps it with the time it
///    runs, so it differs on every run.
///
/// What cannot be read (a report or a body that is not an object) is a
/// difference, never a skipped write.
#[must_use]
pub fn unchanged(held: &Value, sent: &Value) -> bool {
    let (Some(held), Some(sent)) = (held.as_object(), sent.as_object()) else {
        return false;
    };
    held.keys().chain(sent.keys()).all(|key| {
        let (held, sent) = (held.get(key), sent.get(key));
        match key.as_str() {
            "timestamp" => true,
            "tags" => same_tags(held, sent),
            "iocs_v2" => same_iocs(held, sent),
            _ => same(held, sent),
        }
    })
}

/// Whether *value* is what the tenant leaves out: missing, `null`, `""`,
/// `[]` or `{}`.
fn is_empty(value: Option<&Value>) -> bool {
    match value {
        None | Some(Value::Null) => true,
        Some(Value::String(text)) => text.is_empty(),
        Some(Value::Array(items)) => items.is_empty(),
        Some(Value::Object(members)) => members.is_empty(),
        Some(_) => false,
    }
}

/// Two members with the same value: numbers by value, lists item by item in
/// order, objects member by member, a missing one as an empty one.
fn same(held: Option<&Value>, sent: Option<&Value>) -> bool {
    if is_empty(held) && is_empty(sent) {
        return true;
    }
    match (held, sent) {
        (Some(Value::Number(held)), Some(Value::Number(sent))) => {
            held == sent || held.as_f64() == sent.as_f64()
        }
        (Some(Value::Array(held)), Some(Value::Array(sent))) => {
            held.len() == sent.len()
                && held
                    .iter()
                    .zip(sent)
                    .all(|(held, sent)| same(Some(held), Some(sent)))
        }
        (Some(Value::Object(held)), Some(Value::Object(sent))) => held
            .keys()
            .chain(sent.keys())
            .all(|key| same(held.get(key), sent.get(key))),
        (Some(held), Some(sent)) => held == sent,
        _ => false,
    }
}

/// Two lists of tags as sets of text; anything else as [`same`].
fn same_tags(held: Option<&Value>, sent: Option<&Value>) -> bool {
    let tags = |value: Option<&Value>| -> Option<std::collections::BTreeSet<String>> {
        match value {
            None | Some(Value::Null) => Some(std::collections::BTreeSet::new()),
            Some(Value::Array(items)) => items
                .iter()
                .map(|item| item.as_str().map(str::to_owned))
                .collect(),
            Some(_) => None,
        }
    };
    match (tags(held), tags(sent)) {
        (Some(held), Some(sent)) => held == sent,
        _ => same(held, sent),
    }
}

/// Two lists of IOCs as the same IOCs by `id`, in any order; a list with an
/// IOC that has no text `id` is compared by [`same`], in order.
fn same_iocs(held: Option<&Value>, sent: Option<&Value>) -> bool {
    /// The IOCs of a list by `id`, or `None` when it is not a list of IOCs
    /// that each have a text `id`.
    fn by_id(value: Option<&Value>) -> Option<Vec<(&str, &Value)>> {
        let items = match value {
            None | Some(Value::Null) => return Some(Vec::new()),
            Some(Value::Array(items)) => items,
            Some(_) => return None,
        };
        let mut found: Vec<(&str, &Value)> = items
            .iter()
            .map(|item| Some((item.get("id")?.as_str()?, item)))
            .collect::<Option<_>>()?;
        found.sort_by_key(|(id, _)| *id);
        Some(found)
    }
    match (by_id(held), by_id(sent)) {
        (Some(held), Some(sent)) => {
            held.len() == sent.len()
                && held
                    .iter()
                    .zip(&sent)
                    .all(|((held_id, held), (sent_id, sent))| {
                        held_id == sent_id && same(Some(held), Some(sent))
                    })
        }
        _ => same(held, sent),
    }
}

/// One report deploy: the tenant, the plan and the paths its calls share.
struct ReportRun<'a> {
    cx: TenantContext<'a>,
    org: &'a Org,
    plan: &'a ReportDeploy,
    clearance: &'a Clearance,
    watchlists_path: String,
    reports_path: String,
}

/// What a run that cannot persist state left as it was.
struct Kept {
    /// The titles of the reports under another title that hold the rule's
    /// IOC, in the watchlist's order.
    titles: Vec<String>,
    /// Whether nothing at all was written.
    nothing: bool,
    /// Why a report had no permit, when one had none.
    refused: Option<Refusal>,
}

/// *report*'s id, empty when it has none.
fn id_of(report: &Map<String, Value>) -> String {
    let id = report.get("id").and_then(Value::as_str);
    id.unwrap_or_default().to_owned()
}

/// *report*'s title, empty when it has none.
fn title_of(report: &Map<String, Value>) -> String {
    report
        .get("title")
        .and_then(Value::as_str)
        .unwrap_or_default()
        .to_owned()
}

/// What a deploy's lookup found ([`ReportRun::lookup`]).
struct Lookup {
    /// The plan's watchlist, as the tenant holds it.
    watchlist: Map<String, Value>,
    /// The ids of its reports, in order.
    report_ids: Vec<String>,
    /// The rule's report: the last of the rule's title that holds the rule's
    /// IOC ([`is_own`]).
    own: Option<Map<String, Value>>,
    /// Every other report that holds the rule's IOC, in order.
    elsewhere: Vec<Map<String, Value>>,
    /// The ids of the reports of the rule's title without its IOC, in order:
    /// a person's, or another rule's. Never written nor deleted.
    namesakes: Vec<String>,
}

/// Whether *report* is the report a deploy of *plan* writes: titled with the
/// rule's name and holding the rule's IOC. The title alone proves nothing: a
/// person can give a report of their own the same one (#4653).
fn is_own(report: &Map<String, Value>, plan: &ReportDeploy) -> bool {
    has_title(report, plan) && holds_ioc(report, &plan.uuid)
}

/// Whether *report* is titled with the name of *plan*'s rule.
fn has_title(report: &Map<String, Value>, plan: &ReportDeploy) -> bool {
    report.get("title").and_then(Value::as_str) == Some(plan.name.as_str())
}

/// Whether *report* holds the IOC of the rule *uuid* ([`is_ioc_of`]).
fn holds_ioc(report: &Map<String, Value>, uuid: &str) -> bool {
    report
        .get("iocs_v2")
        .and_then(Value::as_array)
        .is_some_and(|iocs| iocs.iter().any(|ioc| is_ioc_of(ioc, uuid)))
}

/// Whether *report* shows whose it is: its title, its `iocs_v2` and each
/// IOC's id are absent, `null` or of their type. Any other type can't be told
/// from the rule's own report, and read as not the rule's it would have a
/// second one created (#4825).
fn recognisable(report: &Map<String, Value>) -> bool {
    let text =
        |member: Option<&Value>| matches!(member, None | Some(Value::Null | Value::String(_)));
    text(report.get("title"))
        && match report.get("iocs_v2") {
            None | Some(Value::Null) => true,
            Some(Value::Array(iocs)) => iocs
                .iter()
                .all(|ioc| ioc.is_object() && text(ioc.get("id"))),
            Some(_) => false,
        }
}

/// Whether *ioc* is the rule *uuid*'s: its id is that uuid, whatever its case.
/// Up to 0.28 a deploy wrote the uuid as the rule file spells it, upper case
/// included; since then it is lower case.
fn is_ioc_of(ioc: &Value, uuid: &str) -> bool {
    ioc.get("id")
        .and_then(Value::as_str)
        .is_some_and(|id| id.eq_ignore_ascii_case(uuid))
}

impl ReportRun<'_> {
    /// The plan's watchlist, the ids of its reports, the rule's report among
    /// them (the last titled with the rule's name that holds its IOC), the
    /// other reports that hold the rule's IOC, and those that only share its
    /// title.
    async fn lookup(&self) -> Result<Lookup, ConnectorError> {
        let (cx, org, plan) = (self.cx, self.org, self.plan);
        let listed = CarbonBlack::get(cx, org, &self.watchlists_path).await?;
        let mut watchlist: Option<Map<String, Value>> = None;
        for item in listed
            .get("results")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            if item.get("name").and_then(Value::as_str) == Some(plan.watchlist.as_str())
                && let Some(object) = item.as_object()
            {
                watchlist = Some(object.clone());
            }
        }
        let Some(watchlist) = watchlist else {
            return Err(ConnectorError::refused(
                PLATFORM,
                &cx.tenant.label.tenant,
                None,
                format!(
                    "The CBC Deployer cannot create a detection in a nonexistent Watchlist: {}. \
                     Create it on the console before retriggering deployment.",
                    plan.watchlist
                ),
                None,
            ));
        };
        // An id that can't be read would be dropped from the watchlist the
        // deploy writes back (#4825).
        let Ok(report_ids) = report_ids(watchlist.get("report_ids")) else {
            return Err(self.unreadable(&format!(
                "the watchlist {} lists report ids that are not text",
                plan.watchlist
            )));
        };
        let mut reports: Vec<Map<String, Value>> = Vec::with_capacity(report_ids.len());
        for id in &report_ids {
            let found = CarbonBlack::get(
                cx,
                org,
                &format!("{}/{}", self.reports_path, seg(&cx.tenant.label, id)?),
            )
            .await?;
            match found {
                Value::Object(report) if recognisable(&report) => reports.push(report),
                _ => {
                    return Err(self.unreadable(&format!(
                        "the title or the IOCs of the report {id} of the watchlist {} can't be \
                         read, and it could be the rule's",
                        plan.watchlist
                    )));
                }
            }
        }
        let own = reports.iter().rposition(|report| is_own(report, plan));
        let mut elsewhere = Vec::new();
        let mut namesakes = Vec::new();
        let mut mine = None;
        for (position, report) in reports.into_iter().enumerate() {
            if Some(position) == own {
                mine = Some(report);
            } else if holds_ioc(&report, &plan.uuid) {
                elsewhere.push(report);
            } else if has_title(&report, plan) {
                namesakes.push(
                    report
                        .get("id")
                        .and_then(Value::as_str)
                        .unwrap_or_default()
                        .to_owned(),
                );
            }
        }
        Ok(Lookup {
            watchlist,
            report_ids,
            own: mine,
            elsewhere,
            namesakes,
        })
    }

    /// The rule's failure when the lookup's answer can't be read: nothing is
    /// written.
    fn unreadable(&self, why: &str) -> ConnectorError {
        ConnectorError::refused(
            PLATFORM,
            &self.cx.tenant.label.tenant,
            None,
            format!("Carbon Black Cloud's answer can't be read, so nothing was written: {why}"),
            None,
        )
    }

    /// Takes the rule's IOC out of *report*, a report other than the rule's
    /// own that holds it: the report is put back without it, or deleted when
    /// it held no other IOC.
    async fn take_out(&self, mut report: Map<String, Value>) -> Result<Elsewhere, Left> {
        let (cx, plan) = (self.cx, self.plan);
        let title = title_of(&report);
        let id = id_of(&report);
        let left = |error: &ConnectorError| Left {
            title: title.clone(),
            id: id.clone(),
            reason: error.text(),
        };
        let path = format!(
            "{}/{}",
            self.reports_path,
            seg(&cx.tenant.label, &id).map_err(|error| left(&error))?
        );
        let mut iocs: Vec<Value> = report
            .get("iocs_v2")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        iocs.retain(|ioc| !is_ioc_of(ioc, &plan.uuid));
        if iocs.is_empty() {
            let permit = self.permit(&id).map_err(|why| left(&self.kept(&id, why)))?;
            return match self.delete(permit).await {
                Ok(Ok(_)) => Ok(Elsewhere {
                    title,
                    deleted: true,
                }),
                Ok(Err(error)) => Err(left(&CarbonBlack::refused(cx, &error))),
                Err(error) => Err(left(&error)),
            };
        }
        stamp(&mut report, plan.now, iocs);
        self.put(&path, &Value::Object(report))
            .await
            .map_err(|error| left(&error))?;
        Ok(Elsewhere {
            title,
            deleted: false,
        })
    }

    /// The permit to delete the rule's report *id*: one that holds the rule's
    /// IOC, whose id is the rule's address.
    fn permit(&self, id: &str) -> Result<DeletePermit, Refusal> {
        let address = self.plan.uuid.as_str();
        self.clearance
            .permit_addressed(address, id, Identity::Proven)
    }

    /// The refusal of the delete of the report *id*, for *why*.
    fn kept(&self, id: &str, why: Refusal) -> ConnectorError {
        let tenant = &self.cx.tenant.label.tenant;
        let message = refused_delete(&format!("report {id:?}"), tenant, why);
        ConnectorError::refused(PLATFORM, tenant, None, message, None)
    }

    /// Deletes the report *permit* is for.
    async fn delete(
        &self,
        permit: DeletePermit,
    ) -> Result<Result<Answer, SdkError>, ConnectorError> {
        let report = permit.id().to_owned();
        let sent = CarbonBlack::delete_report(self.cx, self.org, &self.reports_path, permit);
        let (uri, answer) = sent.await?;
        // The report's own not-found after a copy of the `DELETE` that may
        // have run is that copy's work (#5153).
        if answer.earlier_copy_may_have_run && retire::names_report(&answer, &report) {
            return Ok(Ok(answer));
        }
        Ok(match sdk_error("DELETE", &uri, &answer) {
            Some(error) => Err(error),
            None => Ok(answer),
        })
    }

    /// A `PUT` of *body* to *path*, the refusal raised.
    async fn put(&self, path: &str, body: &Value) -> Result<(), ConnectorError> {
        if let Err(error) = CarbonBlack::json(
            self.cx,
            self.org,
            crate::transport::Method::PUT,
            path,
            Some(body),
        )
        .await?
        {
            return Err(CarbonBlack::refused(self.cx, &error));
        }
        Ok(())
    }

    /// The report does not exist: create it with the IOC and add it to the
    /// watchlist.
    ///
    /// A report the watchlist does not list is one no later deploy finds
    /// (`lookup` reads the watchlist's `report_ids`), so it would be created
    /// again and the first left behind, unwatched (#3682). The watchlist's
    /// path is therefore worked out before anything is created, and a
    /// watchlist that refuses the new report has it deleted again
    /// ([`ReportRun::unwatched`]).
    async fn create(
        &self,
        mut watchlist: Map<String, Value>,
        report_ids: Vec<String>,
        ioc: &Value,
    ) -> Result<ReportChange, ConnectorError> {
        let (cx, plan) = (self.cx, self.plan);
        let watchlist_id = watchlist
            .get("id")
            .and_then(Value::as_str)
            .unwrap_or_default()
            .to_owned();
        let watchlist_path = format!(
            "{}/{}",
            self.watchlists_path,
            seg(&cx.tenant.label, &watchlist_id)?
        );
        let body = NewReport {
            description: &plan.description,
            iocs_v2: [ioc],
            severity: plan.severity,
            tags: plan.tags.iter().map(|tag| tag.trim()).collect(),
            timestamp: plan.now,
            title: &plan.name,
        };
        let created = match CarbonBlack::json(
            cx,
            self.org,
            crate::transport::Method::POST,
            &self.reports_path,
            Some(&body),
        )
        .await
        {
            Ok(Ok(value)) => value.unwrap_or(Value::Null),
            Ok(Err(error)) if error.status().is_some_and(may_have_created) => {
                return Err(self.unconfirmed(&CarbonBlack::refused(cx, &error)));
            }
            Ok(Err(error)) => return Err(CarbonBlack::refused(cx, &error)),
            Err(
                error @ (ConnectorError::Unreachable { .. }
                | ConnectorError::Timeout { .. }
                | ConnectorError::Answer { .. }),
            ) => return Err(self.unconfirmed(&error)),
            Err(error) => return Err(error),
        };
        // A report without an id cannot be added to the watchlist, and an
        // empty one would be (#1932): the report exists, unwatched.
        let Some(id) = created
            .get("id")
            .and_then(Value::as_str)
            .filter(|id| !id.trim().is_empty())
            .map(str::to_owned)
        else {
            return Err(ConnectorError::refused(
                PLATFORM,
                &cx.tenant.label.tenant,
                None,
                format!(
                    "Carbon Black created the report {:?} but its answer carries no id, so \
                     it was not added to the watchlist {}: delete the report in the console \
                     before retriggering deployment.",
                    plan.name, plan.watchlist
                ),
                None,
            ));
        };
        let mut ids: Vec<Value> = report_ids.into_iter().map(Value::String).collect();
        ids.push(Value::String(id.clone()));
        watchlist.insert("report_ids".into(), Value::Array(ids));
        if let Err(error) = self.put(&watchlist_path, &Value::Object(watchlist)).await {
            return Err(self.unwatched(&id, error).await);
        }
        Ok(ReportChange::Created)
    }

    /// The create of the report got no answer that says what became of it
    /// (*error*), so the report may exist on no watchlist. The API lists
    /// reports by their watchlist only and accepts no id for a new one, so no
    /// later run finds it: the failure is what names it (#4853). It is the
    /// rule's, not the tenant's, whose next request says whether it is down.
    fn unconfirmed(&self, error: &ConnectorError) -> ConnectorError {
        let plan = self.plan;
        ConnectorError::refused(
            PLATFORM,
            &self.cx.tenant.label.tenant,
            error.status(),
            format!(
                "the create of the report {:?} was not confirmed, so Carbon Black Cloud may hold \
                 the report on no watchlist, where it detects nothing and opentide cannot find \
                 it. The next deploy creates the report again; if the console then shows a second \
                 report of that title, on no watchlist, delete it",
                plan.name
            ),
            Some(error.text()),
        )
    }

    /// The report *id* was created but the watchlist did not take it
    /// (*error*): the report is deleted again, so that the tenant is left as
    /// the deploy found it and the next deploy creates it once. The error
    /// returned names the report; when the delete fails too (the watchlist may
    /// list it all the same, when its answer was lost), it names the report's id, which nothing else holds: Carbon Black Cloud's deployment
    /// state keeps no id.
    async fn unwatched(&self, id: &str, error: ConnectorError) -> ConnectorError {
        let (cx, plan) = (self.cx, self.plan);
        let deleted = match self.delete(DeletePermit::of_created(id)).await {
            Ok(Ok(_)) => Ok(()),
            Ok(Err(refused)) => Err(refused.text().to_owned()),
            Err(failed) => Err(failed.text()),
        };
        let note = match deleted {
            Ok(()) => format!(
                "Carbon Black created the report {:?} but could not add it to the watchlist {}, \
                 so the report was deleted again",
                plan.name, plan.watchlist
            ),
            Err(why) => format!(
                "Carbon Black created the report {:?} (id {id}) but did not confirm that the \
                 watchlist {} lists it, and it could not be deleted ({why}). If the watchlist \
                 lists report {id}, the next deploy uses it; if not, delete it in the console \
                 before retriggering deployment",
                plan.name, plan.watchlist
            ),
        };
        unwatched_error(&cx.tenant.label.tenant, error, note)
    }

    /// The report exists: retire the IOC from it, or put the IOC in it, as
    /// `next_report` decides.
    async fn change(
        &self,
        existing: Map<String, Value>,
        ioc: Value,
    ) -> Result<ReportChange, ConnectorError> {
        let (cx, plan) = (self.cx, self.plan);
        let report_id = id_of(&existing);
        let report_path = format!(
            "{}/{}",
            self.reports_path,
            seg(&cx.tenant.label, &report_id)?
        );
        match next_report(&existing, plan, &ioc) {
            Next::Delete => {
                let permit = self.permit(&report_id);
                let permit = permit.map_err(|why| self.kept(&report_id, why))?;
                match self.delete(permit).await? {
                    Ok(_) => Ok(ReportChange::Deleted),
                    Err(error) => Err(CarbonBlack::refused(cx, &error)),
                }
            }
            Next::Unchanged => Ok(ReportChange::Unchanged),
            Next::Replace(body, change) => {
                self.put(&report_path, &body).await?;
                Ok(change)
            }
        }
    }
}

/// Whether an answer of *status* to the create of a report, with no report in
/// it, leaves open that the report was made: a success that does not read, a
/// server's or a gateway's failure, a request timeout. Any other status is a
/// refusal.
fn may_have_created(status: u16) -> bool {
    matches!(status, 200..=299 | 408 | 500..=599)
}

/// *error*, the watchlist's refusal of the report a deploy just created on
/// *tenant*, led by *note*, which says what became of the report. A refusal
/// of the credentials stays one, its message led by the note: every later
/// call fails alike, so it fails the tenant. Any other failure becomes the
/// rule's refusal, the note its message and the failure's text its detail,
/// so that the note (and the id of a report left behind) reaches the user
/// whatever stopped the update, an interrupt or a lost connection included.
fn unwatched_error(tenant: &str, error: ConnectorError, note: String) -> ConnectorError {
    match error {
        ConnectorError::Authentication {
            platform,
            tenant,
            message,
            detail,
            status,
        } => ConnectorError::Authentication {
            platform,
            tenant,
            message: format!("{note}: {message}"),
            detail,
            status,
        },
        other => {
            ConnectorError::refused(PLATFORM, tenant, other.status(), note, Some(other.text()))
        }
    }
}

/// What a deploy does to a report it found (`next_report`).
#[derive(Clone, Debug, PartialEq)]
enum Next {
    /// The report is deleted.
    Delete,
    /// The tenant already holds the report as the deploy would send it
    /// ([`unchanged`]): nothing is written.
    Unchanged,
    /// The report is replaced by this body: the change it is.
    Replace(Value, ReportChange),
}

/// *report* with its IOCs *iocs* and stamped *now*, the time of the deploy.
fn stamp(report: &mut Map<String, Value>, now: i64, iocs: Vec<Value>) {
    report.insert("timestamp".into(), Value::from(now));
    report.insert("iocs_v2".into(), Value::Array(iocs));
}

/// What a deploy of *plan* does to *existing*, the rule's report
/// ([`is_own`]) as the tenant holds it: pure, so that the deploy and `opentide drift` (which calls
/// it for its verdict) cannot disagree. A rule that is not deployed deletes
/// its report, whatever it holds. A rule that is deployed replaces it: its
/// `iocs_v2` becomes the rule's IOC (*ioc*) alone, so an IOC of another id is
/// removed, and its `description`, `tags` and `severity` the rule's, never
/// merged with what the tenant holds (platform-carbon-black-cloud 1.4,
/// #3619). A write that would leave the report as it is ([`unchanged`]) is
/// not sent.
fn next_report(existing: &Map<String, Value>, plan: &ReportDeploy, ioc: &Value) -> Next {
    if !plan.deployment {
        return Next::Delete;
    }
    let held = Value::Object(existing.clone());
    let mut sent = existing.clone();
    stamp(&mut sent, plan.now, vec![ioc.clone()]);
    // Set whether the held report has them or not: a report made elsewhere,
    // or answered without an empty member, still gets the rule's.
    sent.insert(
        "description".into(),
        Value::String(plan.description.clone()),
    );
    sent.insert(
        "tags".into(),
        Value::Array(plan.tags.iter().cloned().map(Value::String).collect()),
    );
    sent.insert("severity".into(), Value::from(plan.severity));
    let sent = Value::Object(sent);
    if unchanged(&held, &sent) {
        return Next::Unchanged;
    }
    Next::Replace(sent, ReportChange::Updated)
}

/// The IOC a deploy of *plan* puts in its report.
fn ioc_of(plan: &ReportDeploy) -> Value {
    serde_json::json!({
        "id": plan.uuid,
        "match_type": "query",
        "values": [plan.query.replace('\n', " ")],
    })
}

/// What `search_validation` answers: whether the query is `valid`, else
/// why not.
#[derive(Default, Deserialize)]
struct Validation {
    #[serde(default, deserialize_with = "lenient")]
    valid: Option<bool>,
    #[serde(default)]
    invalid_message: Member<Value>,
}

/// What `search_jobs` answers: the id of the job it started.
#[derive(Default, Deserialize)]
struct Started {
    #[serde(default)]
    job_id: Member<Value>,
}

/// What a search job's results answer with `rows=0`: how far it is.
#[derive(Default, Deserialize)]
struct Progress {
    #[serde(default, deserialize_with = "lenient")]
    contacted: Option<i64>,
    #[serde(default, deserialize_with = "lenient")]
    completed: Option<i64>,
    #[serde(default)]
    message: Member<Value>,
}

/// A page of a search job's results.
#[derive(Default, Deserialize)]
struct Page {
    #[serde(default)]
    num_found: Member,
    #[serde(default)]
    num_available: Member,
    #[serde(default, deserialize_with = "lenient")]
    results: Vec<Json>,
}

/// Why a `search_validation` answer refuses the query (its `invalid_message`
/// as text, empty when it names none), or `None` when it accepts it.
fn rejection(validated: &Validation) -> Option<String> {
    if validated.valid == Some(true) {
        return None;
    }
    Some(
        validated
            .invalid_message
            .get()
            .map(value_str)
            .unwrap_or_default(),
    )
}

/// The id of the search job a `search_jobs` answer started, as text.
fn job_id_of(started: &Started) -> String {
    started.job_id.get().map(value_str).unwrap_or_default()
}

/// A search job's progress: the processes `contacted` and `completed` (0 when
/// they are no integer), and the `message` as text.
fn progress_of(status: &Progress) -> (i64, i64, String) {
    let message = status.message.get().map(value_str).unwrap_or_default();
    (
        status.contacted.unwrap_or(0),
        status.completed.unwrap_or(0),
        message,
    )
}

/// A page of a search's results: how many are `num_available` (0 when it is no
/// non-negative integer), and the page's `results`.
fn page_of(page: &Page) -> (usize, Vec<Json>) {
    let total = match page.num_available.get() {
        Some(Json::Int(total)) => usize::try_from(*total).unwrap_or(0),
        _ => 0,
    };
    (total, page.results.clone())
}

/// The report a deploy plans from the body the compiler hands it (`uuid`,
/// `name`, `description`, `query`, `tags`, `severity`, `watchlist`),
/// deployed or retired, stamped *now*. A member it lacks is the empty one,
/// and a severity it lacks is 3. The report's title is `name`.
fn plan_from_body(body: &Value, deployment: bool, now: i64) -> ReportDeploy {
    let text = |key: &str| {
        body.get(key)
            .and_then(Value::as_str)
            .unwrap_or_default()
            .to_owned()
    };
    ReportDeploy {
        uuid: text("uuid"),
        description: text("description"),
        query: text("query"),
        deployment,
        tags: body
            .get("tags")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .map(value_str)
            .collect(),
        severity: body.get("severity").and_then(Value::as_i64).unwrap_or(3),
        watchlist: text("watchlist"),
        name: text("name"),
        now,
    }
}

/// A JSON value as text: a string as it is, anything else as its JSON.
fn value_str(value: &Value) -> String {
    match value {
        Value::String(text) => text.clone(),
        other => other.to_string(),
    }
}

impl Prober for CarbonBlack {
    /// Opens the tenant as a deploy does (`url`, `org_key` and `token`
    /// resolved), then reads the organisation's watchlists: the `GET` a
    /// deploy makes first, which writes nothing and needs the token. The
    /// refusal of the token is [`ConnectorError::Authentication`].
    fn probe<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::probing(async move {
            let org = Org::of(cx)?;
            let path = format!(
                "/threathunter/watchlistmgr/v3/orgs/{}/watchlists",
                seg(&cx.tenant.label, &org.key)?
            );
            Self::get(cx, &org, &path).await.map(|_| ())
        })
    }
}

impl Deployer for CarbonBlack {
    /// A closed change's staging copy (platform-carbon-black-cloud 1.9,
    /// retiring a closed pull request): every watchlist of the org is
    /// listed, each distinct report id a watchlist without a `classifier`
    /// lists is read once, and each report whose `iocs_v2` holds the
    /// binding's IOC id (the rule's uuid) alone is deleted. None, every
    /// listed report read, is gone; one holding other IOCs too is left;
    /// a report's own not-found (a JSON `404` naming its id) holds nothing.
    ///
    /// # Errors
    ///
    /// A listing or report that does not read as its shape, a failed read,
    /// every listed report answering `404`, or a `DELETE` Carbon Black Cloud
    /// refuses, once every report was asked for (the rule's failure: the caller keeps the binding); a refused token or a connection that
    /// fails (the tenant's).
    fn retire_staged<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::StagedDelete,
    ) -> BoxFuture<'a, Result<crate::connector::Retired, crate::connector::DeployError>> {
        Box::pin(Self::retire(cx, request))
    }

    fn retires_staged(&self) -> bool {
        true
    }

    /// The organisation's `url`, `org_key` and `token`: nothing is sent.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move { Org::of(cx).map(|_| ()) })
    }

    /// The rule's report: `body` is a JSON object with the
    /// [`ReportDeploy`] fields (`uuid`, `name`, `description`, `query`,
    /// `tags`, `severity`, `watchlist`); a disable or a delete deletes the
    /// rule's report. What the deploy did to a report is said, not raised,
    /// each warning naming the report: `report_deleted_with_rule` when the
    /// rule's own report was deleted; for another report that held the
    /// rule's IOC (shared before platform-carbon-black-cloud 1.4),
    /// `report_ioc_removed` when the IOC was taken out of it and
    /// `report_auto_deleted` when it was its last, so the report was deleted.
    /// A report with the rule's title but not its IOC is left as it is, and
    /// said (`carbon_black_report_name_shared`) when the deploy creates the
    /// rule's own beside it, or finds none to delete.
    /// The report is stamped with the request's time. A deploy that wrote
    /// nothing is `rule_unchanged`.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, crate::connector::DeployError>> {
        Box::pin(async move {
            let setup = |message: &str| ConnectorError::Setup {
                platform: PLATFORM.into(),
                tenant: cx.tenant.label.tenant.clone(),
                message: message.to_owned(),
            };
            let body: Value = serde_json::from_slice(&request.body)
                .map_err(|_| setup("the compiled report is not JSON"))?;
            let plan = plan_from_body(
                &body,
                matches!(request.operation, Operation::Create | Operation::Update),
                request.time().as_second(),
            );
            let (
                Deployed {
                    change,
                    elsewhere,
                    left,
                },
                kept,
                namesakes,
            ) = Self::write_report(cx, &plan, request.keep_bound.is_some(), &request.cleared())
                .await?;
            let own = (change == ReportChange::Deleted).then(|| {
                DeployWarning::new("report_deleted_with_rule", plan.name.clone()).unraised()
            });
            let others = elsewhere.iter().map(|report| {
                let code = if report.deleted {
                    "report_auto_deleted"
                } else {
                    "report_ioc_removed"
                };
                DeployWarning::new(code, report.title.clone()).unraised()
            });
            // A deploy that wrote nothing: the rule's report as sent
            // (`RULE_UNCHANGED`), or a delete whose report the watchlist does
            // not hold, the rule gone already, which the sender skips
            // ([`RULE_GONE`](crate::connector::RULE_GONE), #3849). A deploy
            // that took the IOC out of another report, or failed to, wrote.
            let quiet = elsewhere.is_empty() && left.is_empty();
            let nothing = kept.as_ref().is_some_and(|kept| kept.nothing);
            let kept = kept.and_then(|kept| {
                let why = request.keep_bound.clone().or_else(|| {
                    let what = format!("a Carbon Black Cloud report of rule {}", plan.uuid);
                    let tenant = &cx.tenant.label.tenant;
                    Some(kept_undeleted(&what, tenant, kept.refused?))
                })?;
                Some((kept, why))
            });
            let kept = kept.map(|(kept, why)| {
                let mut message = why.message.clone();
                if !kept.titles.is_empty() {
                    message.push_str(&format!(" Left as they are: {:?}.", kept.titles));
                }
                if kept.nothing {
                    message.push_str(" Nothing was sent.");
                }
                DeployWarning::new(why.code.clone(), message)
            });
            let event = match change {
                ReportChange::Unchanged if quiet => Some(RULE_UNCHANGED),
                ReportChange::Absent if quiet && request.operation == Operation::Delete => {
                    Some(crate::connector::RULE_GONE)
                }
                _ => None,
            };
            // Production's report kept and nothing written: the row is
            // skipped, as a kept Sysdig rule's is.
            let event = if nothing {
                Some(crate::sysdig::RULE_KEPT)
            } else {
                event
            };
            let outcome = DeployOutcome {
                id_change: None,
                sysdig: None,
                sysdig_beside: None,
                events: event
                    .map(|name| DeployEvent::new(name).with_field("report", plan.name.clone()))
                    .into_iter()
                    .collect(),
                remote_id: matches!(
                    change,
                    ReportChange::Created | ReportChange::Updated | ReportChange::Unchanged
                )
                .then(|| request.rule_id.clone()),
                operation: request.operation,
                warnings: own
                    .into_iter()
                    .chain(others)
                    // One that kept what it found did not look for the
                    // rule's own report to delete.
                    .chain(name_shared(&plan, change, &namesakes).filter(|_| !nothing))
                    .chain(kept)
                    .collect(),
                released: false,
            };
            if left.is_empty() {
                return Ok(outcome);
            }
            let error = ConnectorError::refused(
                PLATFORM,
                &cx.tenant.label.tenant,
                None,
                left_message(&plan.name, change, &left),
                None,
            );
            Err(crate::connector::DeployError::from(error).with_partial(outcome))
        })
    }
}

/// The warning (`carbon_black_report_name_shared`) of a deploy that created the
/// rule's report beside *namesakes*, the reports of its title without its IOC,
/// or found no report of its own to delete. `None` without one, and when the
/// rule already had its own report, so a deployed rule says it once.
fn name_shared(
    plan: &ReportDeploy,
    change: ReportChange,
    namesakes: &[String],
) -> Option<DeployWarning> {
    let done = match change {
        ReportChange::Created => {
            "the deploy left it as it is and created the rule's own report, so both alert. Delete \
             the other one in the console once nothing needs it"
        }
        ReportChange::Absent => {
            "the rule has no report of its own to delete, and the deploy left that one as it is: \
             it still alerts"
        }
        ReportChange::Updated | ReportChange::Unchanged | ReportChange::Deleted => return None,
    };
    (!namesakes.is_empty()).then(|| {
        DeployWarning::new(
            "carbon_black_report_name_shared",
            format!(
                "watchlist {:?} also holds a report titled {:?} (id {}) without the rule's IOC \
                 {}. It is a person's, another rule's, or this rule's under an earlier uuid: \
                 {done}.",
                plan.watchlist,
                plan.name,
                namesakes.join(", "),
                plan.uuid,
            ),
        )
    })
}

/// What a deploy says when the rule's report *title* was written (*change*)
/// but its IOC is still in the other reports *left*: each by title and id,
/// with why, so the rule alerts from each until a deploy takes it out.
fn left_message(title: &str, change: ReportChange, left: &[Left]) -> String {
    let done = match change {
        ReportChange::Created => "created",
        ReportChange::Updated => "updated",
        ReportChange::Unchanged => "left unchanged",
        ReportChange::Deleted => "deleted",
        ReportChange::Absent => "found absent",
    };
    let reports: Vec<String> = left
        .iter()
        .map(|report| format!("{:?} (id {}): {}", report.title, report.id, report.reason))
        .collect();
    format!(
        "Carbon Black {done} the rule's report {title:?}, but could not take the rule's IOC out \
         of {} other report(s), which still alert for it: {}. Deploy again to retry",
        left.len(),
        reports.join("; ")
    )
}

impl QueryRunner for CarbonBlack {
    /// A process search over the request's window.
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(CarbonBlack::run(self, cx, request))
    }
}

impl LiveValidator for CarbonBlack {
    /// `search_validation`: no search runs.
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(self.check(cx, request))
    }
}

/// What Carbon Black Cloud does to a report between the write and the read, as
/// `opentide drift` explains a difference ([`audit_held`]): the report's
/// `timestamp` is the deploy's own, tags are a set, IOCs are compared by id
/// (`explainable`, so their order is nothing), and a member the tenant leaves
/// out equals an empty one. A deploy sends back every member of the report
/// it read, so no member of the report is only the tenant's; one the tenant
/// holds and no deploy sends is under `iocs_v2`, and is `added`: an IOC of
/// another id (the report holds the rule's IOC alone, #3619), or a member of
/// the rule's IOC set on the tenant, both of which the deploy's `PUT` drops.
pub const DRIFT: crate::drift::Profile = crate::drift::Profile {
    owned: None,
    server: &["timestamp"],
    report_added: true,
    default: crate::drift::no_default,
    omitted: crate::drift::no_default,
    required: &[],
    null_is_absent: true,
    empties_equal: false,
    // `unchanged` reads only `null`, `""`, `[]` and `{}` as empty, never
    // `false`; a deploy sends every held member back, so none is `added`.
    false_is_empty: false,
    durations: &[],
    seconds: crate::drift::no_seconds,
    sets: &["tags"],
    trim_end: false,
    final_newlines: &[],
    kept: &[],
    secrets: &[],
};

/// Whether *value* is what the tenant leaves out, as [`unchanged`] reads it:
/// `null`, `""`, `[]` or `{}` (not `false`, not `0`).
fn left_out(value: &Json) -> bool {
    match value {
        Json::Null => true,
        Json::Str(text) => text.is_empty(),
        Json::Array(items) => items.is_empty(),
        Json::Object(members) => members.is_empty(),
        _ => false,
    }
}

/// *report* as [`DRIFT`] compares it: its IOCs by `id` (an object keyed by the
/// IOC's id, so that a difference names the IOC it is in, and their order is
/// nothing), each without the members it leaves empty (the tenant answers
/// `field: null` and `link: null` where a deploy sends neither). A report whose
/// IOCs are not all objects with a text `id` is left as it is.
fn explainable(report: &Json) -> Json {
    let mut report = report.clone();
    let Json::Object(members) = &mut report else {
        return report;
    };
    let Some(Json::Array(iocs)) = members.get("iocs_v2") else {
        return report;
    };
    let mut by_id = opentide_compile::json::Object::new();
    for ioc in iocs {
        let (Some(id), Json::Object(held)) = (ioc.get("id").and_then(Json::as_str), ioc) else {
            return report;
        };
        let kept = held
            .iter()
            .filter(|(_, value)| !left_out(value))
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        by_id.insert(id.to_owned(), Json::Object(kept));
    }
    members.insert("iocs_v2".into(), Json::Object(by_id));
    report
}

/// What the tenant has read of one organisation in this run: its watchlists
/// once, and each report once.
#[derive(Debug, Default)]
struct TenantReads {
    watchlists: Option<std::sync::Arc<Vec<Value>>>,
    reports: std::collections::BTreeMap<String, std::sync::Arc<Value>>,
}

/// One tenant's reads, behind a lock a read holds while it asks the tenant, so
/// that two audits of one tenant never ask it the same thing twice.
type Reads = tokio::sync::Mutex<TenantReads>;

/// What a read of the tenant answered, by its status: the JSON of a `2xx`.
/// A `401` or `403` is the credentials' (the tenant's), a `429` or a `5xx` the
/// tenant's availability, a `404` of a listing the route's (the organisation
/// does not exist, the address is wrong), a `404` of one report a refusal of
/// that read: the rule is found by its report's title, never by an address
/// of its own.
fn answered(status: u16, body: &[u8], listing: bool) -> Result<Value, AuditError> {
    use crate::connector::AuditFailure;
    match status {
        200..=299 => serde_json::from_slice(body).map_err(|_| AuditError::answered(status)),
        404 if listing => Err(AuditError::with_status(AuditFailure::Route, 404)),
        429 => Err(AuditError::with_status(AuditFailure::Unavailable, 429)),
        _ => Err(AuditError::answered(status)),
    }
}

/// The watchlists a listing holds (its `results`); a listing without them is
/// unreadable, where a deploy would read it as empty.
fn watchlists_of(listed: &Value) -> Result<Vec<Value>, AuditError> {
    listed
        .get("results")
        .and_then(Value::as_array)
        .cloned()
        .ok_or(AuditError::new(crate::connector::AuditFailure::Unreadable))
}

/// The watchlist *name*, as the deploy finds it: the last of that name.
fn watchlist_named<'a>(watchlists: &'a [Value], name: &str) -> Option<&'a Value> {
    watchlists
        .iter()
        .rfind(|item| item.get("name").and_then(Value::as_str) == Some(name))
}

/// The ids of the reports a watchlist's `report_ids` (*listed*) holds, for a
/// deploy and for drift; anything but a list of texts is unreadable.
fn report_ids(listed: Option<&Value>) -> Result<Vec<String>, AuditError> {
    match listed {
        None | Some(Value::Null) => Ok(Vec::new()),
        Some(Value::Array(ids)) => ids
            .iter()
            .map(|id| id.as_str().map(str::to_owned))
            .collect::<Option<_>>()
            .ok_or(AuditError::new(crate::connector::AuditFailure::Unreadable)),
        Some(_) => Err(AuditError::new(crate::connector::AuditFailure::Unreadable)),
    }
}

/// *json* as the `serde_json` value [`unchanged`] takes.
fn to_value(json: &Json) -> Option<Value> {
    serde_json::from_str(&json.to_compact()).ok()
}

/// Whether *text* is what a dry run writes for a value only a send or a
/// tenant knows (`<send-time:…>`, `<tenant-read:…>`, `<tenant:…>`).
fn is_placeholder(text: &str) -> bool {
    let text = text.trim();
    text.ends_with('>')
        && ["<send-time:", "<tenant-read:", "<tenant:"]
            .iter()
            .any(|prefix| text.starts_with(prefix))
}

/// What an audit of *request* is about: the report the deploy would make of
/// its body ([`plan_from_body`]) and whether the rule must be gone. A rule
/// whose status is a DISABLEMENT is gone too: Carbon Black Cloud disables by
/// deleting its report, so it is in sync only when absent.
///
/// The request's `compiled` must be the body the compiler hands the deploy
/// (`opentide drift` fills it from the compile; the dry run's `body` is the
/// writes and is not read): its `uuid`,
/// `name`, `query`, `watchlist` and `description` text, its `tags` a list of
/// text and its `severity` an integer, none of them a placeholder. A request
/// without it, or with a body that lacks them, says nothing of where the rule
/// is: it is unreadable, never in sync.
fn audit_plan(request: &AuditRequest) -> Result<(ReportDeploy, Expect), AuditError> {
    let unreadable = || AuditError::new(crate::connector::AuditFailure::Unreadable);
    // The dry run's own body is the writes: it names no watchlist.
    let compiled = request.compiled.as_ref().ok_or_else(unreadable)?;
    let body = to_value(compiled).ok_or_else(unreadable)?;
    let object = body.as_object().ok_or_else(unreadable)?;
    let named = |key: &str| {
        object
            .get(key)
            .and_then(Value::as_str)
            .filter(|text| !is_placeholder(text))
    };
    for key in ["uuid", "name", "query", "watchlist"] {
        named(key)
            .filter(|text| !text.trim().is_empty())
            .ok_or_else(unreadable)?;
    }
    named("description").ok_or_else(unreadable)?;
    if object.get("severity").and_then(Value::as_i64).is_none()
        || !object
            .get("tags")
            .and_then(Value::as_array)
            .is_some_and(|tags| {
                tags.iter()
                    .all(|tag| tag.as_str().is_some_and(|tag| !is_placeholder(tag)))
            })
    {
        return Err(unreadable());
    }
    let absent = request.disabled || request.expect == Expect::Absent;
    Ok((
        plan_from_body(&body, !absent, 0),
        if absent {
            Expect::Absent
        } else {
            Expect::Present
        },
    ))
}

/// Whether the report the tenant answered is one this audit can read: an
/// object whose `iocs_v2`, when it has one, is a list.
fn readable(report: &Value) -> bool {
    report.as_object().is_some_and(|report| {
        matches!(
            report.get("iocs_v2"),
            None | Some(Value::Null | Value::Array(_))
        )
    })
}

/// Whether a deploy of the rule would write to the tenant, whose report of
/// the rule's title is *held* (`None` when it holds none): the deploy's own
/// decision (`next_report`), which calls [`unchanged`]. A report the rule
/// needs and the tenant lacks is created; a retirement of a report that
/// is not there is nothing.
///
/// # Errors
///
/// The request's body, or the report, cannot be read.
pub fn deploy_writes(request: &AuditRequest, held: Option<&Json>) -> Result<bool, AuditError> {
    let (plan, expect) = audit_plan(request)?;
    let Some(held) = held else {
        return Ok(expect == Expect::Present);
    };
    let value = to_value(held)
        .filter(readable)
        .ok_or(AuditError::new(crate::connector::AuditFailure::Unreadable))?;
    let existing = value.as_object().cloned().unwrap_or_default();
    Ok(next_report(&existing, &plan, &ioc_of(&plan)) != Next::Unchanged)
}

/// The verdict on the report the tenant holds under the rule's title (*held*,
/// `None` when it holds none): `next_report` decides, through
/// [`unchanged`], and [`DRIFT`] lists the fields that differ against the report
/// a deploy would send. A rule expected gone (removed, or disabled) lingers
/// while a deploy would delete its report.
///
/// # Errors
///
/// The request's body, or the report, cannot be read.
pub fn audit_held(
    request: &AuditRequest,
    held: Option<&Json>,
) -> Result<crate::connector::Audit, AuditError> {
    let (plan, expect) = audit_plan(request)?;
    let Some(held) = held else {
        return Ok(crate::connector::Audit::of(
            expect,
            None,
            |_| false,
            |_| Vec::new(),
        ));
    };
    let value = to_value(held)
        .filter(readable)
        .ok_or(AuditError::new(crate::connector::AuditFailure::Unreadable))?;
    let existing = value.as_object().cloned().unwrap_or_default();
    let next = next_report(&existing, &plan, &ioc_of(&plan));
    // Gone, or still holding what a deploy would take out of it.
    let held = (expect == Expect::Present || next != Next::Unchanged).then_some(held);
    let audit = crate::connector::Audit::of_without_held(
        expect,
        held,
        |_| next != Next::Unchanged,
        |held| match &next {
            Next::Replace(sent, _) => {
                crate::drift::diff(&explainable(&Json::from(sent)), &explainable(held), &DRIFT)
            }
            _ => Vec::new(),
        },
    );
    // The differences name the report as `explainable` reads it (its IOCs
    // keyed by id), so that is the body they resolve in.
    Ok(match held {
        Some(held) => audit.with_held(explainable(held)),
        None => audit,
    })
}

impl CarbonBlack {
    /// The reads of *tenant* this run has kept.
    fn reads_of(&self, tenant: &str) -> std::sync::Arc<Reads> {
        let mut kept = self
            .reads
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        std::sync::Arc::clone(kept.entry(tenant.to_owned()).or_default())
    }

    /// One `GET`, read as [`answered`] says.
    async fn audit_get(
        cx: TenantContext<'_>,
        org: &Org,
        path: &str,
        listing: bool,
    ) -> Result<Value, AuditError> {
        let (_, answer) = Self::send(cx, org, crate::transport::Method::GET, path, NO_BODY)
            .await
            .map_err(|error| AuditError::of(&error))?;
        answered(answer.status, &answer.body, listing)
    }

    /// The report of the plan's title in the plan's watchlist, read as a
    /// deploy looks for it: the watchlists, the watchlist's `report_ids`,
    /// then each `reports/<id>`. The watchlists and each report are read
    /// once for the run, however many rules it compares (N+1 reads); the
    /// last report of the title that holds the rule's IOC is the one, as a
    /// deploy takes it ([`is_own`]). Without one, a report of the title whose
    /// IOCs do not read is taken: the verdict is unreadable, never "missing",
    /// since it could be the rule's. `None`
    /// when the watchlist is not there or holds no such report.
    async fn held_report(
        &self,
        cx: TenantContext<'_>,
        org: &Org,
        plan: &ReportDeploy,
    ) -> Result<Option<Json>, AuditError> {
        let encoded = |id: &str| seg(&cx.tenant.label, id).map_err(|error| AuditError::of(&error));
        let base = format!("/threathunter/watchlistmgr/v3/orgs/{}", encoded(&org.key)?);
        let reads = self.reads_of(&cx.tenant.label.tenant);
        let mut reads = reads.lock().await;
        let watchlists = match &reads.watchlists {
            Some(kept) => std::sync::Arc::clone(kept),
            None => {
                let listed = Self::audit_get(cx, org, &format!("{base}/watchlists"), true).await?;
                let listed = std::sync::Arc::new(watchlists_of(&listed)?);
                reads.watchlists = Some(std::sync::Arc::clone(&listed));
                listed
            }
        };
        let Some(watchlist) = watchlist_named(&watchlists, &plan.watchlist) else {
            return Ok(None);
        };
        let mut found = None;
        let mut unreadable = None;
        for id in report_ids(watchlist.get("report_ids"))? {
            let report = match reads.reports.get(&id) {
                Some(kept) => std::sync::Arc::clone(kept),
                None => {
                    let path = format!("{base}/reports/{}", encoded(&id)?);
                    let read = Self::audit_get(cx, org, &path, false).await?;
                    // A report that is no object says nothing of any title.
                    if !read.is_object() {
                        return Err(AuditError::new(crate::connector::AuditFailure::Unreadable));
                    }
                    let read = std::sync::Arc::new(read);
                    reads.reports.insert(id, std::sync::Arc::clone(&read));
                    read
                }
            };
            let Some(held) = report.as_object() else {
                continue;
            };
            if is_own(held, plan) {
                found = Some(report);
            } else if has_title(held, plan) && !readable(&report) {
                unreadable = Some(report);
            }
        }
        Ok(found.or(unreadable).map(|report| Json::from(&*report)))
    }
}

impl crate::connector::Auditor for CarbonBlack {
    /// Forgets every tenant's reads: a run never answers with an older run's.
    fn begin_run(&self) {
        self.reads
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
    }

    /// The lookup a deploy makes before it writes (the watchlist, its
    /// `report_ids`, then `reports/<id>`), and the verdict of the deploy's own
    /// decision (`next_report`, which calls [`unchanged`]): the rule is in
    /// sync when a deploy would write nothing. [`DRIFT`] lists the fields that
    /// differ. A report the watchlist does not hold is a missing rule.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<crate::connector::Audit, AuditError>> {
        Box::pin(async move {
            let (plan, _) = audit_plan(request)?;
            let org = Org::of(cx).map_err(|error| AuditError::of(&error))?;
            let held = self.held_report(cx, &org, &plan).await?;
            audit_held(request, held.as_ref())
        })
    }

    /// The watchlist and report a rule goes to are in the compiled deploy
    /// body, not in the dry run's writes ([`AuditRequest::compiled`]).
    fn wants_compiled(&self) -> bool {
        true
    }
}

impl Platform for CarbonBlack {
    fn id(&self) -> &'static str {
        PLATFORM
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }

    fn prober(&self) -> Option<&dyn Prober> {
        Some(self)
    }

    fn live_validator(&self) -> Option<&dyn LiveValidator> {
        Some(self)
    }

    fn query_runner(&self) -> Option<&dyn QueryRunner> {
        Some(self)
    }

    fn auditor(&self) -> Option<&dyn crate::connector::Auditor> {
        Some(self)
    }

    fn backtester(&self) -> Option<&dyn crate::backtest::Backtester> {
        Some(&self.backtest)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // The bodies' bytes, keys in the sorted order the `serde_json::Map`s that
    // built them before wrote: the cassettes compare JSON bodies as data, so
    // these pin the order.
    /// A server that ignores `start` answers its first page to every read:
    /// the repeat is not kept and ends the listing (#2659), where the rows
    /// of every repeat were held until the limit.
    #[test]
    fn a_server_that_ignores_start_has_its_rows_held_once() {
        let asked = std::cell::RefCell::new(Vec::new());
        let page: Vec<Json> = (1..=2)
            .map(|pid| Json::Object([("pid".to_owned(), Json::Int(pid))].into_iter().collect()))
            .collect();
        let found = crate::runtime::block_on(read_pages(5, |start| {
            asked.borrow_mut().push(start);
            let page = page.clone();
            async move { Ok((10, page)) }
        }))
        .unwrap()
        .unwrap();
        assert_eq!(found.len(), 2);
        assert_eq!(*asked.borrow(), [0, 2]);
        // A server that pages as asked is read to the limit.
        let found = crate::runtime::block_on(read_pages(5, |start| {
            let page: Vec<Json> = (start..10)
                .take(2)
                .map(|pid| Json::Int(i64::try_from(pid).unwrap()))
                .collect();
            async move { Ok((10, page)) }
        }))
        .unwrap()
        .unwrap();
        assert_eq!(found.len(), 5);
    }

    // ---------------------------------------------------------- drift

    fn body() -> Json {
        serde_json::from_value(serde_json::json!({
            "description": "d", "name": "Rule", "query": "process_name:a.exe",
            "severity": 8, "tags": ["PRODUCTION"],
            "uuid": "u-1", "watchlist": "opentide",
        }))
        .unwrap()
    }

    fn audit_request(body: Json, expect: Expect, disabled: bool) -> AuditRequest {
        AuditRequest {
            uuid: None,
            rule_id: "u-1".into(),
            expect,
            disabled,
            compiled: Some(body.clone()),
            body,
        }
    }

    fn report(iocs: serde_json::Value) -> Json {
        serde_json::from_value(serde_json::json!({
            "id": "r-1", "title": "Rule", "description": "d", "severity": 8,
            "tags": ["PRODUCTION"], "timestamp": 1, "iocs_v2": iocs,
        }))
        .unwrap()
    }

    fn ours() -> serde_json::Value {
        serde_json::json!({"id": "u-1", "match_type": "query", "values": ["process_name:a.exe"]})
    }

    fn state(request: &AuditRequest, held: Option<&Json>) -> &'static str {
        audit_held(request, held).unwrap().state.name()
    }

    /// The body a deploy plans from is the one drift plans from: a member the
    /// deploy reads as empty is the same one drift refuses to read.
    #[test]
    fn a_deploy_plans_leniently_and_an_audit_strictly_from_one_body() {
        let lenient = plan_from_body(&serde_json::json!({"uuid": "u", "name": "n"}), true, 5);
        assert_eq!(lenient.severity, 3);
        assert_eq!(lenient.name, "n");
        assert_eq!((lenient.now, lenient.deployment), (5, true));
        let (plan, expect) = audit_plan(&audit_request(body(), Expect::Present, false)).unwrap();
        assert_eq!(expect, Expect::Present);
        assert_eq!(plan, plan_from_body(&to_value(&body()).unwrap(), true, 0));
        for broken in [
            ("severity", serde_json::json!("high")),
            ("severity", serde_json::Value::Null),
            ("tags", serde_json::json!([1])),
            ("tags", serde_json::json!("PRODUCTION")),
            ("tags", serde_json::json!(["<tenant:tags>"])),
            ("watchlist", serde_json::json!("")),
            ("watchlist", serde_json::json!("<tenant:watchlist>")),
            ("watchlist", serde_json::json!(3)),
            ("uuid", serde_json::json!(" ")),
            ("name", serde_json::Value::Null),
            ("query", serde_json::json!("<send-time:query>")),
            ("description", serde_json::json!(false)),
        ] {
            let mut changed = serde_json::to_value(body()).unwrap();
            changed[broken.0] = broken.1.clone();
            let request = audit_request(
                serde_json::from_value(changed).unwrap(),
                Expect::Present,
                false,
            );
            assert!(audit_plan(&request).is_err(), "{broken:?}");
        }
        // An empty description is a description.
        let mut bare = serde_json::to_value(body()).unwrap();
        bare["description"] = serde_json::json!("");
        assert!(
            audit_plan(&audit_request(
                serde_json::from_value(bare).unwrap(),
                Expect::Present,
                false
            ))
            .is_ok()
        );
    }

    /// A disabled rule and a removed one are both expected gone: the
    /// platform disables by deleting.
    #[test]
    fn a_disabled_rule_is_expected_gone_like_a_removed_one() {
        for (expect, disabled) in [
            (Expect::Absent, false),
            (Expect::Present, true),
            (Expect::Absent, true),
        ] {
            let (plan, expected) = audit_plan(&audit_request(body(), expect, disabled)).unwrap();
            assert_eq!(expected, Expect::Absent);
            assert!(!plan.deployment);
        }
    }

    /// What a deploy does to a held report, and so what drift says of it.
    #[test]
    fn the_verdict_follows_the_deploys_decision_for_each_report() {
        let deployed = audit_request(body(), Expect::Present, false);
        let gone = audit_request(body(), Expect::Absent, false);
        let own = report(serde_json::json!([ours()]));
        // Deployed: in sync, absent, or changed by hand.
        assert_eq!(state(&deployed, Some(&own)), "in_sync");
        assert_eq!(state(&deployed, None), "missing");
        assert_eq!(
            state(&deployed, Some(&report(serde_json::json!([])))),
            "drifted"
        );
        // #3619: the rule's report holds its IOC alone. Another IOC in it,
        // before or after the rule's, or in its place, is drift.
        let other = serde_json::json!({"id": "u-2", "match_type": "query", "values": ["x"]});
        for iocs in [
            serde_json::json!([other, ours()]),
            serde_json::json!([ours(), other]),
            serde_json::json!([other]),
        ] {
            assert_eq!(
                state(&deployed, Some(&report(iocs.clone()))),
                "drifted",
                "{iocs}"
            );
            assert!(deploy_writes(&deployed, Some(&report(iocs))).unwrap());
        }
        // Gone: the rule's report is deleted whatever it holds.
        assert_eq!(state(&gone, None), "in_sync");
        for iocs in [
            serde_json::json!([ours()]),
            serde_json::json!([]),
            serde_json::json!([other]),
            serde_json::json!([other, ours()]),
        ] {
            assert_eq!(
                state(&gone, Some(&report(iocs.clone()))),
                "lingering",
                "{iocs}"
            );
            assert!(deploy_writes(&gone, Some(&report(iocs))).unwrap());
        }
        // A report that cannot be read is an error, never a pass.
        let broken = report(serde_json::json!("none"));
        for request in [&deployed, &gone] {
            assert!(audit_held(request, Some(&broken)).is_err());
            assert!(deploy_writes(request, Some(&broken)).is_err());
        }
        assert!(audit_held(&deployed, Some(&Json::Array(Vec::new()))).is_err());
    }

    /// The profile and `unchanged` agree on what is empty: `false` is not, and
    /// a member the tenant holds that a deploy sends back whole (`false`
    /// included) is no drift.
    #[test]
    fn false_is_a_value_to_the_profile_as_it_is_to_the_check() {
        const { assert!(!DRIFT.false_is_empty) };
        assert!(!left_out(&Json::Bool(false)));
        let deployed = audit_request(body(), Expect::Present, false);
        let mut held = report(serde_json::json!([ours()]));
        if let Json::Object(members) = &mut held {
            members.insert("alerts_enabled".into(), Json::Bool(false));
        }
        assert_eq!(state(&deployed, Some(&held)), "in_sync");
        assert!(!deploy_writes(&deployed, Some(&held)).unwrap());
    }

    /// What the tenant leaves out is `null`, `""`, `[]` and `{}`: each is
    /// dropped from an IOC, and nothing else is (`false` and `0` are values).
    #[test]
    fn an_ioc_keeps_only_the_members_the_tenant_does_not_leave_out() {
        let report = serde_json::from_value::<Json>(serde_json::json!({
            "title": "t",
            "iocs_v2": [{
                "id": "a", "match_type": "query", "values": ["x"],
                "field": null, "link": "", "extra": [], "nested": {},
                "flag": false, "count": 0
            }]
        }))
        .unwrap();
        let held = explainable(&report);
        let ioc = held.get("iocs_v2").and_then(|iocs| iocs.get("a")).unwrap();
        assert_eq!(
            ioc.to_compact(),
            r#"{"count":0,"flag":false,"id":"a","match_type":"query","values":["x"]}"#
        );
        for empty in [
            Json::Null,
            Json::Str(String::new()),
            Json::Array(Vec::new()),
        ] {
            assert!(left_out(&empty), "{empty:?}");
        }
        assert!(left_out(&Json::Object(
            opentide_compile::json::Object::new()
        )));
        assert!(!left_out(&Json::Int(0)));
    }

    /// Lists are compared item by item with [`same`]'s own rules: `8` is
    /// `8.0` inside a list, and a list of another length is not the same.
    #[test]
    fn lists_are_the_same_item_by_item_by_value() {
        let eight = serde_json::json!([8]);
        let eight_float = serde_json::json!([8.0]);
        assert!(same(Some(&eight), Some(&eight_float)));
        assert!(same(
            Some(&serde_json::json!([{"a": null}])),
            Some(&serde_json::json!([{}]))
        ));
        assert!(!same(
            Some(&serde_json::json!([1])),
            Some(&serde_json::json!([1, 2]))
        ));
        assert!(!same(
            Some(&serde_json::json!([1, 2])),
            Some(&serde_json::json!([2, 1]))
        ));
        assert!(unchanged(
            &serde_json::json!({"values": [8]}),
            &serde_json::json!({"values": [8.0]})
        ));
    }

    /// Drift asks the auditor whether it wants the compiled body: this one
    /// does, and the trait's default is no.
    #[test]
    fn the_auditor_asks_for_the_compiled_body() {
        use crate::connector::{Auditor, Platform};
        let connector = CarbonBlack::default();
        assert!(connector.auditor().unwrap().wants_compiled());
        struct Plain;
        impl Auditor for Plain {
            fn audit<'a>(
                &'a self,
                _: TenantContext<'a>,
                _: &'a AuditRequest,
            ) -> BoxFuture<'a, Result<crate::connector::Audit, AuditError>> {
                Box::pin(async { Err(AuditError::new(crate::connector::AuditFailure::Setup)) })
            }
        }
        assert!(!Plain.wants_compiled());
    }

    /// The deploy's own writes: a report it would leave as it is is not sent.
    #[test]
    fn deploy_writes_says_what_the_deploy_would_send() {
        let deployed = audit_request(body(), Expect::Present, false);
        let gone = audit_request(body(), Expect::Absent, false);
        let own = report(serde_json::json!([ours()]));
        assert!(!deploy_writes(&deployed, Some(&own)).unwrap());
        assert!(deploy_writes(&deployed, None).unwrap());
        assert!(!deploy_writes(&gone, None).unwrap());
        assert!(deploy_writes(&gone, Some(&own)).unwrap());
    }

    /// A read's status is the tenant's, the rule's, or the route's.
    #[test]
    fn a_status_is_read_as_the_class_of_failure_it_is() {
        use crate::connector::AuditFailure as F;
        assert_eq!(
            answered(200, b"{\"a\":1}", true).unwrap(),
            serde_json::json!({"a": 1})
        );
        for (status, body, listing, class) in [
            (200, &b"nope"[..], true, F::Unreadable),
            (204, &b""[..], false, F::Unreadable),
            (401, &b"{}"[..], true, F::Authentication),
            (403, &b"{}"[..], false, F::Authentication),
            (404, &b"{}"[..], true, F::Route),
            (404, &b"{}"[..], false, F::Refused),
            (429, &b"{}"[..], false, F::Unavailable),
            (503, &b"{}"[..], true, F::Unavailable),
            (302, &b""[..], true, F::Refused),
        ] {
            let error = answered(status, body, listing).unwrap_err();
            assert_eq!(error.class, class, "{status} {listing}");
            assert_eq!(error.status, Some(status));
        }
    }

    /// The watchlist is found as the deploy finds it: the last of the name;
    /// its report ids are the ones that are text.
    #[test]
    fn the_watchlist_and_its_reports_are_found_as_the_deploy_finds_them() {
        let listed = serde_json::json!({"results": [
            {"name": "a", "id": 1}, {"name": "b", "id": 2}, {"name": "a", "id": 3}, 7,
        ]});
        let all = watchlists_of(&listed).unwrap();
        assert_eq!(watchlist_named(&all, "a").unwrap()["id"], 3);
        assert!(watchlist_named(&all, "c").is_none());
        assert!(watchlists_of(&serde_json::json!({})).is_err());
        assert!(watchlists_of(&serde_json::json!({"results": {}})).is_err());
        let ids = |value: serde_json::Value| report_ids(value.get("report_ids"));
        assert_eq!(ids(serde_json::json!({})).unwrap(), Vec::<String>::new());
        assert_eq!(
            ids(serde_json::json!({"report_ids": null})).unwrap(),
            Vec::<String>::new()
        );
        assert_eq!(
            ids(serde_json::json!({"report_ids": ["a", "b"]})).unwrap(),
            ["a", "b"]
        );
        // Dropped, the id would leave the watchlist a deploy writes back.
        assert!(ids(serde_json::json!({"report_ids": ["a", 1, "b"]})).is_err());
        assert!(ids(serde_json::json!({"report_ids": "a"})).is_err());
    }

    /// #3682: what stopped the watchlist's update is said after the note of
    /// what became of the report. A refused token stays the tenant's
    /// failure; any other failure, an interrupt included, is the rule's
    /// refusal, so the note always reaches the user.
    #[test]
    fn a_report_the_watchlist_refused_is_said_whatever_stopped_the_update() {
        let note = || "the note".to_owned();
        match unwatched_error(
            "t",
            ConnectorError::Authentication {
                platform: PLATFORM.into(),
                tenant: "t".into(),
                message: "401".into(),
                detail: Some("logged".into()),
                status: Some(401),
            },
            note(),
        ) {
            ConnectorError::Authentication {
                platform,
                tenant,
                message,
                detail,
                status,
            } => {
                assert_eq!((platform.as_str(), tenant.as_str()), (PLATFORM, "t"));
                assert_eq!(message, "the note: 401");
                assert_eq!(detail.as_deref(), Some("logged"));
                assert_eq!(status, Some(401));
            }
            other => panic!("{other:?}"),
        }
        for (error, said, wanted) in [
            (
                ConnectorError::refused(PLATFORM, "t", Some(400), "400", Some("why".into())),
                "400: why",
                Some(400),
            ),
            (ConnectorError::Cancelled, "interrupted", None),
            (
                ConnectorError::Timeout {
                    platform: PLATFORM.into(),
                    tenant: "t".into(),
                    address: "https://cbc.invalid".into(),
                    seconds: 7,
                },
                "carbon_black_cloud tenant 't' at https://cbc.invalid sent no complete answer \
                 within 7s",
                None,
            ),
        ] {
            match unwatched_error("other", error, note()) {
                ConnectorError::Refused {
                    platform,
                    tenant,
                    message,
                    detail,
                    status,
                } => {
                    assert_eq!((platform.as_str(), tenant.as_str()), (PLATFORM, "other"));
                    assert_eq!(message, "the note");
                    assert_eq!(detail.as_deref(), Some(said));
                    // The answer's status carries over from the failure it
                    // was raised for.
                    assert_eq!(status, wanted);
                }
                other => panic!("{other:?}"),
            }
        }
    }

    /// The tenant's HTTP settings carry the timeout asked for and the
    /// connectors' retries, not the library's defaults.
    #[test]
    fn the_tenant_is_reached_with_the_timeout_asked_for_and_the_standard_retries() {
        let settings = http_settings(Duration::from_secs(7));
        assert_eq!(settings.timeout, Duration::from_secs(7));
        assert_eq!(settings.retry, RetryPolicy::standard());
    }

    /// A listing whose rows all came with the first page is not read again:
    /// the rows read equal the server's total, so there is no next page.
    #[test]
    fn a_listing_read_to_its_total_asks_for_no_more() {
        let asked = std::cell::RefCell::new(Vec::new());
        let found = crate::runtime::block_on(read_pages(5, |start| {
            asked.borrow_mut().push(start);
            let page: Vec<Json> = (start..2)
                .map(|pid| Json::Int(i64::try_from(pid).unwrap()))
                .collect();
            async move { Ok((2, page)) }
        }))
        .unwrap()
        .unwrap();
        assert_eq!(found.len(), 2);
        assert_eq!(*asked.borrow(), [0]);
    }

    /// A server whose pages overlap repeats rows across pages: each process
    /// is held once by its `process_guid` (#2659), and the positions read
    /// still advance past the repeats.
    #[test]
    fn a_row_repeated_across_pages_is_held_once() {
        let asked = std::cell::RefCell::new(Vec::new());
        let row = |n: usize| {
            Json::Object(
                [("process_guid".to_owned(), Json::Str(format!("guid-{n}")))]
                    .into_iter()
                    .collect(),
            )
        };
        // Each page starts one row before the offset asked for.
        let found = crate::runtime::block_on(read_pages(4, |start| {
            asked.borrow_mut().push(start);
            let page: Vec<Json> = (start.saturating_sub(1)..6).take(2).map(row).collect();
            async move { Ok((6, page)) }
        }))
        .unwrap()
        .unwrap();
        let guids: Vec<&Json> = found.iter().map(|row| &row["process_guid"]).collect();
        let expected: Vec<Json> = (0..4).map(|n| Json::Str(format!("guid-{n}"))).collect();
        assert_eq!(guids, expected.iter().collect::<Vec<_>>());
        assert_eq!(*asked.borrow(), [0, 2, 4]);
    }

    /// An answer read as the object type `T`, as a process search reads it.
    fn read<T: serde::de::DeserializeOwned + Default>(text: &str) -> T {
        crate::reply::read(text.as_bytes()).unwrap()
    }

    /// What is not JSON is `Json`'s to say, as `Answer::json` has it: a syntax
    /// error reads the same whatever it reads into, and a body `Json` refuses
    /// (a number out of range, a lone surrogate, nesting past the depth) is
    /// not JSON to `read`, never an empty answer (#1142).
    #[test]
    fn a_body_that_is_not_json_says_what_serde_says_of_it() {
        let deep = format!("{}{}", "[".repeat(200), "]".repeat(200));
        for body in [
            "",
            "<html>",
            r#"{"a":1} x"#,
            "{",
            r#"{"a":}"#,
            "nul",
            "\u{feff}{}",
            r#"{"a":1e999}"#,
            r#"{"a":"\ud800"}"#,
            r#"{"valid":true,"x":1e999}"#,
            r#"{"results":[1e999],"num_available":1}"#,
            deep.as_str(),
        ] {
            let json = serde_json::from_slice::<Json>(body.as_bytes())
                .unwrap_err()
                .to_string();
            let value = serde_json::from_slice::<Value>(body.as_bytes())
                .unwrap_err()
                .to_string();
            assert_eq!(json, value, "{body:?}");
            assert!(
                crate::reply::read::<Page>(body.as_bytes()).is_none(),
                "{body:?}"
            );
            assert!(
                crate::reply::read::<Validation>(body.as_bytes()).is_none(),
                "{body:?}"
            );
        }
    }

    /// A key given twice is read as `Json` and `Value` read it: the last one.
    #[test]
    fn a_repeated_key_is_the_last_one() {
        assert_eq!(rejection(&read(r#"{"valid":false,"valid":true}"#)), None);
        assert_eq!(
            rejection(&read(
                r#"{"valid":true,"valid":false,"invalid_message":"a","invalid_message":"b"}"#
            ))
            .as_deref(),
            Some("b")
        );
        assert_eq!(job_id_of(&read(r#"{"job_id":"a","job_id":"b"}"#)), "b");
        let (contacted, completed, _) =
            progress_of(&read(r#"{"contacted":5,"contacted":6,"completed":3}"#));
        assert_eq!((contacted, completed), (6, 3));
        let (total, items) = page_of(&read(
            r#"{"num_available":1,"num_available":2,"results":[1],"results":[]}"#,
        ));
        assert_eq!((total, items.len()), (2, 0));
        let (total, items) = page_of(&read(r#"{"num_available":2,"results":[],"results":[1,2]}"#));
        assert_eq!((total, items.len()), (2, 2));
    }

    #[test]
    fn a_query_is_accepted_only_by_a_valid_that_is_true() {
        assert_eq!(rejection(&read(r#"{"valid":true}"#)), None);
        assert_eq!(
            rejection(&read(r#"{"valid":true,"invalid_message":"x"}"#)),
            None
        );
        for (answer, message) in [
            (
                r#"{"valid":false,"invalid_message":"bad term"}"#,
                "bad term",
            ),
            (r#"{"valid":false}"#, ""),
            (r#"{"valid":false,"invalid_message":null}"#, "null"),
            (r#"{"valid":false,"invalid_message":7}"#, "7"),
            (
                r#"{"valid":false,"invalid_message":["a",{"z":1,"b":2}]}"#,
                r#"["a",{"b":2,"z":1}]"#,
            ),
            (r#"{"valid":"true","invalid_message":"m"}"#, "m"),
            (r#"{"valid":1,"invalid_message":"m"}"#, "m"),
            (r#"{"valid":null}"#, ""),
            (r#"{}"#, ""),
            ("[]", ""),
            ("null", ""),
            ("true", ""),
        ] {
            assert_eq!(
                rejection(&read(answer)).as_deref(),
                Some(message),
                "{answer}"
            );
        }
    }

    #[test]
    fn a_job_id_is_text_of_any_type() {
        for (answer, expected) in [
            (r#"{"job_id":"abc-1"}"#, "abc-1"),
            (r#"{"job_id":7}"#, "7"),
            (r#"{"job_id":null}"#, "null"),
            (r#"{"job_id":["a"]}"#, r#"["a"]"#),
            (r#"{"job_id":""}"#, ""),
            (r#"{}"#, ""),
            ("[]", ""),
            ("null", ""),
        ] {
            assert_eq!(job_id_of(&read(answer)), expected, "{answer}");
        }
    }

    #[test]
    fn a_jobs_progress_counts_the_integers_it_names() {
        for (answer, expected) in [
            (
                r#"{"contacted":4,"completed":3,"message":"working"}"#,
                (4, 3, "working"),
            ),
            (
                r#"{"contacted":4,"completed":4,"message":"No data available"}"#,
                (4, 4, "No data available"),
            ),
            (r#"{"contacted":"4","completed":4.0}"#, (0, 0, "")),
            (
                r#"{"contacted":4.5,"completed":null,"message":null}"#,
                (0, 0, "null"),
            ),
            (
                r#"{"contacted":-1,"completed":9223372036854775807}"#,
                (-1, i64::MAX, ""),
            ),
            (r#"{"contacted":18446744073709551615}"#, (0, 0, "")),
            (r#"{"message":["a"]}"#, (0, 0, r#"["a"]"#)),
            (r#"{"message":7}"#, (0, 0, "7")),
            ("{}", (0, 0, "")),
            ("[1]", (0, 0, "")),
            ("null", (0, 0, "")),
        ] {
            let (contacted, completed, message) = progress_of(&read(answer));
            assert_eq!(
                (contacted, completed, message.as_str()),
                expected,
                "{answer}"
            );
        }
    }

    #[test]
    fn a_page_is_its_results_and_the_integer_total() {
        let page = |text: &str| {
            let (total, items) = page_of(&read(text));
            (
                total,
                items.iter().map(Json::to_compact).collect::<Vec<_>>(),
            )
        };
        assert_eq!(
            page(r#"{"num_available":12,"results":[{"b":1,"a":2},3,null,"x"]}"#),
            (
                12,
                vec![
                    r#"{"b":1,"a":2}"#.to_owned(),
                    "3".to_owned(),
                    "null".to_owned(),
                    r#""x""#.to_owned()
                ]
            )
        );
        for (total, expected) in [
            ("0", 0),
            ("-3", 0),
            ("1.5", 0),
            (r#""12""#, 0),
            ("null", 0),
            ("[12]", 0),
            ("18446744073709551615", 0),
            ("9007199254740993", 9_007_199_254_740_993),
        ] {
            assert_eq!(
                page(&format!(r#"{{"num_available":{total}}}"#)).0,
                expected,
                "{total}"
            );
        }
        for results in ["{}", r#""x""#, "null", "7", "true"] {
            assert_eq!(
                page(&format!(r#"{{"num_available":2,"results":{results}}}"#)),
                (2, Vec::new()),
                "{results}"
            );
        }
        for body in ["[]", "null", "7", r#""x""#] {
            assert_eq!(page(body), (0, Vec::new()), "{body}");
        }
    }

    #[test]
    fn a_new_report_is_sent_with_its_keys_sorted() {
        let ioc = serde_json::json!({
            "id": "6a1f-é",
            "match_type": "query",
            "values": ["process_name:😀.exe"],
        });
        let body = NewReport {
            description: "Détecte 😀",
            iocs_v2: [&ioc],
            severity: 7,
            tags: vec!["status:é", "technique:T1059"],
            timestamp: 1_793_088_000,
            title: "Rapport é",
        };
        assert_eq!(
            serde_json::to_string(&body).unwrap(),
            r#"{"description":"Détecte 😀","iocs_v2":[{"id":"6a1f-é","match_type":"query","values":["process_name:😀.exe"]}],"severity":7,"tags":["status:é","technique:T1059"],"timestamp":1793088000,"title":"Rapport é"}"#
        );
    }

    #[test]
    fn a_search_validation_sends_the_query_alone() {
        let body = SearchValidation {
            query: "process_name:é😀",
        };
        assert_eq!(
            serde_json::to_string(&body).unwrap(),
            r#"{"query":"process_name:é😀"}"#
        );
    }

    #[test]
    fn a_search_job_is_sent_with_its_keys_sorted() {
        let body = SearchJob {
            query: "process_name:é😀",
            rows: JOB_ROWS,
            sort: None,
            time_range: TimeRange {
                end: "2026-11-28T00:00:00Z",
                start: "2026-11-27T00:00:00Z",
            },
        };
        assert_eq!(
            serde_json::to_string(&body).unwrap(),
            r#"{"query":"process_name:é😀","rows":10000,"sort":null,"time_range":{"end":"2026-11-28T00:00:00Z","start":"2026-11-27T00:00:00Z"}}"#
        );
    }

    fn answer(status: u16, body: &[u8]) -> Answer {
        Answer {
            earlier_copy_may_have_run: false,
            status,
            content_type: None,
            body: body.to_vec(),
            elapsed: Duration::ZERO,
            credentials: crate::answer::Credentials::default(),
        }
    }

    #[test]
    fn error_statuses_name_the_status_the_call_and_the_answer() {
        let uri = "https://cbc.invalid/x?y=1";
        assert_eq!(sdk_error("GET", uri, &answer(200, b"")), None);
        // #1142: a redirect the client could not follow is no success.
        assert_eq!(
            sdk_error("PUT", uri, &answer(307, b"")),
            Some(SdkError::Api(
                Some(307),
                "Carbon Black Cloud answered HTTP 307 Temporary Redirect to PUT \
                 https://cbc.invalid/x?y=1"
                    .into()
            ))
        );
        assert_eq!(
            sdk_error("GET", uri, &answer(502, b"")),
            Some(SdkError::Api(
                Some(502),
                "Carbon Black Cloud answered HTTP 502 Bad Gateway to GET https://cbc.invalid/x?y=1"
                    .into()
            ))
        );
        assert_eq!(
            sdk_error("GET", uri, &answer(404, b"gone\n")),
            Some(SdkError::Api(
                Some(404),
                "Carbon Black Cloud answered HTTP 404 Not Found to GET https://cbc.invalid/x?y=1: \
                 gone"
                    .into()
            ))
        );
        assert_eq!(
            sdk_error("POST", uri, &answer(401, b"")),
            Some(SdkError::Unauthorized(
                "Carbon Black Cloud answered HTTP 401 Unauthorized to POST \
                 https://cbc.invalid/x?y=1 (check the API ID and key)"
                    .into()
            ))
        );
        assert_eq!(
            sdk_error(
                "POST",
                uri,
                &answer(400, br#"{"reason": "query_malformed_syntax"}"#)
            ),
            Some(SdkError::Api(
                Some(400),
                "Carbon Black Cloud answered HTTP 400 Bad Request to POST \
                 https://cbc.invalid/x?y=1: {\"reason\": \"query_malformed_syntax\"}"
                    .into()
            ))
        );
        assert_eq!(
            format!("{}s", Duration::from_millis(1500).as_secs_f64()),
            "1.5s"
        );
        assert_eq!(
            format!("{}s", Duration::from_secs(120).as_secs_f64()),
            "120s"
        );
    }

    #[test]
    fn an_sdk_error_carries_the_status_carbon_black_answered() {
        assert_eq!(SdkError::Unauthorized("refused".into()).status(), Some(401));
        assert_eq!(SdkError::Api(Some(503), "down".into()).status(), Some(503));
        assert_eq!(SdkError::Api(None, "no request".into()).status(), None);
        // The status of an error built from an answer is the answer's.
        let uri = "https://cbc.invalid/x";
        let status_of =
            |status| sdk_error("GET", uri, &answer(status, b"")).and_then(|e| e.status());
        assert_eq!(status_of(401), Some(401));
        assert_eq!(status_of(429), Some(429));
        assert_eq!(status_of(307), Some(307));
    }

    #[test]
    fn sdk_values_are_strings_as_they_are_and_anything_else_as_json() {
        let value = |text: &str| serde_json::from_str::<Value>(text).unwrap_or(Value::Null);
        // A string as it is, anything else as its JSON (the job status's
        // `message`, a tag that is not a string).
        assert_eq!(
            value_str(&value("\"No data available\"")),
            "No data available"
        );
        assert_eq!(value_str(&value("7")), "7");
        assert_eq!(value_str(&value("[true, null]")), "[true,null]");
        assert_eq!(value_str(&value("{\"a\": \"b\"}")), r#"{"a":"b"}"#);
    }
    /// The report as the tenant answers its `GET`, and the body a deploy
    /// of the same rule would send for it (stamped later).
    fn held() -> Value {
        serde_json::json!({
            "id": "report-1", "timestamp": 1_790_000_000, "title": "Rule",
            "description": "d", "severity": 8, "link": null, "visibility": null,
            "tags": ["STAGING", "attack.t1059"],
            "iocs_v2": [
                {"id": "ioc-other", "match_type": "query", "values": ["a:b"], "field": null, "link": null},
                {"id": "ioc-1", "match_type": "query", "values": ["process_name:cmd.exe"], "field": null, "link": null},
            ],
        })
    }

    fn sent_from(edit: impl FnOnce(&mut Value)) -> Value {
        let mut sent = held();
        sent["timestamp"] = Value::from(1_793_088_000);
        edit(&mut sent);
        sent
    }

    /// #3619: what a deploy sends for a report it found. Deployed: the held
    /// report with its `iocs_v2` the rule's IOC alone (an IOC of another id
    /// dropped, never merged), and its description, tags and severity the
    /// rule's, a lower severity and fewer tags included; a member the
    /// tenant holds and the rule does not name is sent back as held. Retired:
    /// the report is deleted whatever it holds.
    #[test]
    fn a_report_is_replaced_by_the_rules_own_fields_and_its_ioc_alone() {
        let plan = plan_from_body(
            &serde_json::json!({
                "uuid": "ioc-1", "name": "Rule", "description": "new é",
                "query": "process_name:cmd.exe", "tags": ["PRODUCTION"],
                "severity": 3, "watchlist": "opentide",
            }),
            true,
            1_793_088_000,
        );
        let existing = held().as_object().unwrap().clone();
        let Next::Replace(sent, change) = next_report(&existing, &plan, &ioc_of(&plan)) else {
            panic!("a report that differs is written");
        };
        assert_eq!(change, ReportChange::Updated);
        assert_eq!(
            sent,
            serde_json::json!({
                "id": "report-1", "timestamp": 1_793_088_000, "title": "Rule",
                "description": "new é", "severity": 3, "link": null, "visibility": null,
                "tags": ["PRODUCTION"],
                "iocs_v2": [{"id": "ioc-1", "match_type": "query", "values": ["process_name:cmd.exe"]}],
            })
        );
        // Held as it would be sent (its stamp aside): nothing is written.
        let mut same = sent.as_object().unwrap().clone();
        same.insert("timestamp".into(), Value::from(1));
        assert_eq!(next_report(&same, &plan, &ioc_of(&plan)), Next::Unchanged);
        // Retired: deleted, whatever the report holds.
        let retired = ReportDeploy {
            deployment: false,
            ..plan.clone()
        };
        for report in [&existing, &same, &Map::new()] {
            assert_eq!(
                next_report(report, &retired, &ioc_of(&retired)),
                Next::Delete
            );
        }
        // A report that lacks a member gets the rule's, never stays without.
        for missing in ["description", "tags", "severity"] {
            let mut lacking = same.clone();
            lacking.remove(missing);
            let Next::Replace(sent, _) = next_report(&lacking, &plan, &ioc_of(&plan)) else {
                panic!("a report without {missing} is written");
            };
            assert_eq!(sent.get(missing), same.get(missing), "{missing}");
        }
    }

    /// #3619: a report holds the rule's IOC when one of its `iocs_v2` has the
    /// rule's uuid as its `id`, in either case; anything else does not.
    #[test]
    fn a_report_holds_the_ioc_whose_id_is_the_rules_uuid() {
        let report = |value: Value| value.as_object().unwrap().clone();
        assert!(holds_ioc(&report(held()), "ioc-1"));
        assert!(holds_ioc(&report(held()), "ioc-other"));
        assert!(!holds_ioc(&report(held()), "ioc-2"));
        // An id is a UUID, the same in either case.
        assert!(holds_ioc(&report(held()), "IOC-1"));
        for iocs in [
            serde_json::json!(null),
            serde_json::json!([]),
            serde_json::json!("ioc-1"),
            serde_json::json!([{"id": 1}, {"values": ["ioc-1"]}]),
        ] {
            assert!(!holds_ioc(
                &report(serde_json::json!({ "iocs_v2": iocs })),
                "ioc-1"
            ));
        }
        assert!(!holds_ioc(&Map::new(), "ioc-1"));
    }

    #[test]
    fn a_report_held_as_it_would_be_sent_is_unchanged() {
        assert!(unchanged(&held(), &held()));
        // Only the stamp differs, and it differs on every run.
        assert!(unchanged(&held(), &sent_from(|_| ())));
        // The deploy's IOC is last and carries no `field` or `link`.
        let sent = sent_from(|sent| {
            sent["iocs_v2"] = serde_json::json!([
                {"id": "ioc-other", "match_type": "query", "values": ["a:b"], "field": null, "link": null},
                {"id": "ioc-1", "match_type": "query", "values": ["process_name:cmd.exe"]},
            ]);
        });
        assert!(unchanged(&held(), &sent));
    }

    #[test]
    fn each_member_sent_that_differs_is_a_difference() {
        for (key, value) in [
            ("title", Value::from("Other")),
            ("description", Value::from("e")),
            ("severity", Value::from(6)),
            ("tags", serde_json::json!(["STAGING"])),
            (
                "tags",
                serde_json::json!(["STAGING", "attack.t1059", "extra"]),
            ),
            ("id", Value::from("report-2")),
            ("link", Value::from("https://x")),
            ("visibility", Value::from("private")),
        ] {
            let sent = sent_from(|sent| sent[key] = value.clone());
            assert!(!unchanged(&held(), &sent), "{key}");
        }
    }

    #[test]
    fn an_ioc_that_differs_is_a_difference() {
        for ioc in [
            serde_json::json!({"id": "ioc-1", "match_type": "query", "values": ["process_name:calc.exe"]}),
            serde_json::json!({"id": "ioc-1", "match_type": "equality", "values": ["process_name:cmd.exe"]}),
            serde_json::json!({"id": "ioc-1", "match_type": "query", "values": ["process_name:cmd.exe", "x"]}),
            // The tenant holds a `field` the deploy does not send: the `PUT` drops it.
            serde_json::json!({"id": "ioc-1", "match_type": "query", "values": ["process_name:cmd.exe"], "field": "process"}),
            serde_json::json!({"id": "ioc-2", "match_type": "query", "values": ["process_name:cmd.exe"]}),
        ] {
            let sent = sent_from(|sent| {
                sent["iocs_v2"][1] = ioc.clone();
            });
            assert!(!unchanged(&held(), &sent), "{ioc}");
        }
        // An IOC added or dropped.
        let added = sent_from(|sent| {
            sent["iocs_v2"]
                .as_array_mut()
                .unwrap()
                .push(serde_json::json!({"id": "ioc-3", "match_type": "query", "values": ["z"]}));
        });
        assert!(!unchanged(&held(), &added));
        let dropped = sent_from(|sent| {
            sent["iocs_v2"].as_array_mut().unwrap().pop();
        });
        assert!(!unchanged(&held(), &dropped));
    }

    #[test]
    fn the_order_of_iocs_and_of_tags_is_not_a_difference() {
        let sent = sent_from(|sent| {
            sent["iocs_v2"].as_array_mut().unwrap().reverse();
            sent["tags"].as_array_mut().unwrap().reverse();
        });
        assert!(unchanged(&held(), &sent));
        // The values of one IOC are a list: their order is.
        let held = serde_json::json!({"iocs_v2": [{"id": "i", "values": ["a", "b"]}]});
        let swapped = serde_json::json!({"iocs_v2": [{"id": "i", "values": ["b", "a"]}]});
        assert!(!unchanged(&held, &swapped));
        // An IOC without an id is compared in order.
        let held = serde_json::json!({"iocs_v2": [{"values": ["a"]}, {"values": ["b"]}]});
        let swapped = serde_json::json!({"iocs_v2": [{"values": ["b"]}, {"values": ["a"]}]});
        assert!(unchanged(&held, &held));
        assert!(!unchanged(&held, &swapped));
    }

    #[test]
    fn a_member_the_tenant_holds_that_the_body_omits_is_a_difference() {
        // The `PUT` replaces the report: a member it leaves out is gone.
        let mut sent = held();
        sent.as_object_mut().unwrap().remove("description");
        assert!(!unchanged(&held(), &sent));
        let mut sent = held();
        sent.as_object_mut().unwrap().remove("severity");
        assert!(!unchanged(&held(), &sent));
        // The other way round: a member sent that the tenant lacks.
        let mut lacking = held();
        lacking.as_object_mut().unwrap().remove("severity");
        assert!(!unchanged(&lacking, &held()));
    }

    #[test]
    fn empty_members_are_the_same_as_missing_ones() {
        let mut sent = held();
        sent.as_object_mut().unwrap().remove("link");
        sent["visibility"] = Value::from("");
        sent["extra"] = serde_json::json!([]);
        assert!(unchanged(&held(), &sent));
        let mut sent = held();
        sent["extra"] = serde_json::json!({});
        assert!(unchanged(&held(), &sent));
        // A zero or a false is a value, not an empty member.
        let mut sent = held();
        sent["extra"] = Value::from(0);
        assert!(!unchanged(&held(), &sent));
        sent["extra"] = Value::Bool(false);
        assert!(!unchanged(&held(), &sent));
        // No tags is no tags, whichever way the tenant says it.
        let mut none = held();
        none["tags"] = Value::Null;
        let mut sent = held();
        sent["tags"] = serde_json::json!([]);
        assert!(unchanged(&none, &sent));
    }

    #[test]
    fn numbers_are_compared_by_value() {
        let sent = sent_from(|sent| sent["severity"] = serde_json::json!(8.0));
        assert!(unchanged(&held(), &sent));
        let sent = sent_from(|sent| sent["severity"] = serde_json::json!(8.5));
        assert!(!unchanged(&held(), &sent));
        // A number is not its text.
        let sent = sent_from(|sent| sent["severity"] = Value::from("8"));
        assert!(!unchanged(&held(), &sent));
    }

    #[test]
    fn what_is_not_a_report_is_a_difference() {
        assert!(!unchanged(&Value::Null, &held()));
        assert!(!unchanged(&held(), &Value::Null));
        assert!(!unchanged(&serde_json::json!([]), &serde_json::json!([])));
        assert!(unchanged(&serde_json::json!({}), &serde_json::json!({})));
        // Tags or IOCs that are not lists are compared as they are.
        let held = serde_json::json!({"tags": "a", "iocs_v2": "b"});
        assert!(unchanged(&held, &held));
        assert!(!unchanged(
            &held,
            &serde_json::json!({"tags": "a", "iocs_v2": "c"})
        ));
        assert!(!unchanged(
            &held,
            &serde_json::json!({"tags": "d", "iocs_v2": "b"})
        ));
        // Tags that are not all text are compared in order.
        let held = serde_json::json!({"tags": [1, 2]});
        assert!(unchanged(&held, &held));
        assert!(!unchanged(&held, &serde_json::json!({"tags": [2, 1]})));
    }
}
