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
use serde::Deserialize;
use serde_json::{Map, Value};

use crate::answer::Answer;
use crate::connector::{
    BoxFuture, DeployEvent, DeployOutcome, DeployRequest, DeployWarning, Deployer, LiveCheck,
    LiveValidator, Operation, Platform, Prober, QueryOutcome, QueryRequest, QueryRunner,
    RULE_UNCHANGED, Row, TenantContext, columns_of, flatten, utc_z,
};
use crate::error::ConnectorError;
use crate::paging;
use crate::reply::{Member, lenient};
use crate::retry::RetryPolicy;
use crate::{HttpSettings, Secret};

/// The platform's identifier.
pub const PLATFORM: &str = "carbon_black_cloud";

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
    /// Any other error status.
    Api(String),
}

impl SdkError {
    /// What happened.
    pub fn text(&self) -> &str {
        match self {
            Self::Unauthorized(text) | Self::Api(text) => text,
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
        SdkError::Api(message)
    })
}

/// What a deploy of one rule does to its watchlist report: the fields the deployer worked
/// out from the rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReportDeploy {
    /// The rule's UUID: its IOC's id.
    pub uuid: String,
    /// The rule's name, trimmed: its own report's title.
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
    /// The report the IOC goes to (the block's `report`, else the rule's
    /// name).
    pub report: String,
    /// The time a built or updated report is stamped with, in epoch seconds.
    pub now: i64,
}

/// What the deploy did to the report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReportChange {
    /// A new report, added to the watchlist.
    Created,
    /// The report's IOC replaced (or added) and the report updated.
    Updated,
    /// The rule's IOC taken out of a shared report, which keeps others.
    IocRemoved,
    /// The tenant already holds the report as the deploy would send it
    /// ([`unchanged`]): nothing was written.
    Unchanged,
    /// The report deleted.
    Deleted,
    /// Nothing to retire: no report of that title.
    Absent,
}

/// The Carbon Black Cloud connector.
#[derive(Debug, Default)]
pub struct CarbonBlack;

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
        let uri = format!("{}{path}", org.server);
        let mut builder = cx
            .http
            .request(method.clone(), &uri)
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
        Ok(match sdk_error(method.as_str(), &uri, &answer) {
            Some(error) => Err(error),
            None => Ok(answer),
        })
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
            Err(error) => Ok(Err(SdkError::Api(format!(
                "Carbon Black Cloud answered HTTP {} with a body that is not JSON ({error}): {}",
                answer.status,
                answer.text().trim()
            )))),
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
            SdkError::Api(format!(
                "Carbon Black Cloud answered HTTP {} with a body that is not JSON ({error}): {}",
                answer.status,
                answer.text().trim()
            ))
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
            SdkError::Unauthorized(text) => {
                ConnectorError::authentication(PLATFORM, &cx.tenant.label.tenant, text.clone())
            }
            SdkError::Api(text) => {
                ConnectorError::refused(PLATFORM, &cx.tenant.label.tenant, text.clone(), None)
            }
        }
    }

    /// Writes the rule's IOC to its watchlist report, or retires it.
    pub async fn deploy_report(
        &self,
        cx: TenantContext<'_>,
        plan: &ReportDeploy,
    ) -> Result<ReportChange, ConnectorError> {
        let org = Org::of(cx)?;
        let run = ReportRun {
            cx,
            org: &org,
            plan,
            watchlists_path: format!(
                "/threathunter/watchlistmgr/v3/orgs/{}/watchlists",
                seg(&cx.tenant.label, &org.key)?
            ),
            reports_path: format!(
                "/threathunter/watchlistmgr/v3/orgs/{}/reports",
                seg(&cx.tenant.label, &org.key)?
            ),
        };
        let (watchlist, report_ids, report) = run.lookup().await?;
        // A value, not a struct: an update adds it to the report's own list.
        let ioc = serde_json::json!({
            "id": plan.uuid,
            "match_type": "query",
            "values": [plan.query.replace('\n', " ")],
        });
        let Some(existing) = report else {
            if !plan.deployment {
                return Ok(ReportChange::Absent);
            }
            return run.create(watchlist, report_ids, &ioc).await;
        };
        run.change(existing, ioc).await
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
        search.poll(&results, submitted).await?;
        let found = search.pages(&results).await?;
        let shown: Vec<Row> = found.iter().take(request.limit).cloned().collect();
        Ok(QueryOutcome {
            columns: columns_of(&shown),
            truncated: found.len() > request.limit,
            rows: shown,
            partial: false,
            warnings: Vec::new(),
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
                return Err(ConnectorError::authentication(PLATFORM, &tenant, text));
            }
            Err(SdkError::Api(text)) => {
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
                });
            }
        };
        if rejection(&validated).is_some() {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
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
            },
            SdkError::Api(text) => ConnectorError::refused(
                PLATFORM,
                tenant,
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
        if let Some(message) = rejection(&validated) {
            let sent = serde_json::json!({
                "time_range": {"start": start, "end": end},
                "query": request.text,
                "sort": null,
            });
            return Err(self.refused(SdkError::Api(format!("Invalid query: {sent}: {message}"))));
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
    async fn poll(&self, results: &str, submitted: Instant) -> Result<(), ConnectorError> {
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
            if message.contains("No data available") {
                break;
            }
            if contacted != 0 && completed >= contacted {
                break;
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
        Ok(())
    }

    /// The rows at *results*, read until one more than the limit.
    async fn pages(&self, results: &str) -> Result<Vec<Row>, ConnectorError> {
        let (cx, org, request) = (self.cx, self.org, self.request);
        let wanted = request.limit.saturating_add(1);
        read_pages(wanted, |current| async move {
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
                });
            };
            Ok(page_of(&body))
        })
        .await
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
    watchlists_path: String,
    reports_path: String,
}

impl ReportRun<'_> {
    /// The plan's watchlist, the ids of its reports and the plan's report
    /// among them, if it is.
    async fn lookup(
        &self,
    ) -> Result<(Map<String, Value>, Vec<String>, Option<Map<String, Value>>), ConnectorError> {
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
                format!(
                    "The CBC Deployer cannot create a detection in a nonexistent Watchlist: {}. \
                     Create it on the console before retriggering deployment.",
                    plan.watchlist
                ),
                None,
            ));
        };
        let mut report: Option<Map<String, Value>> = None;
        let report_ids: Vec<String> = watchlist
            .get("report_ids")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .map(str::to_owned)
            .collect();
        for id in &report_ids {
            let found = CarbonBlack::get(
                cx,
                org,
                &format!("{}/{}", self.reports_path, seg(&cx.tenant.label, id)?),
            )
            .await?;
            if found.get("title").and_then(Value::as_str) == Some(plan.report.as_str())
                && let Some(object) = found.as_object()
            {
                report = Some(object.clone());
            }
        }
        Ok((watchlist, report_ids, report))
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
    async fn create(
        &self,
        mut watchlist: Map<String, Value>,
        report_ids: Vec<String>,
        ioc: &Value,
    ) -> Result<ReportChange, ConnectorError> {
        let (cx, plan) = (self.cx, self.plan);
        let body = NewReport {
            description: &plan.description,
            iocs_v2: [ioc],
            severity: plan.severity,
            tags: plan.tags.iter().map(|tag| tag.trim()).collect(),
            timestamp: plan.now,
            title: &plan.report,
        };
        let created = match CarbonBlack::json(
            cx,
            self.org,
            crate::transport::Method::POST,
            &self.reports_path,
            Some(&body),
        )
        .await?
        {
            Ok(value) => value.unwrap_or(Value::Null),
            Err(error) => return Err(CarbonBlack::refused(cx, &error)),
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
                format!(
                    "Carbon Black created the report {:?} but its answer carries no id, so \
                     it was not added to the watchlist {}: delete the report in the console \
                     before retriggering deployment.",
                    plan.report, plan.watchlist
                ),
                None,
            ));
        };
        let mut ids: Vec<Value> = report_ids.into_iter().map(Value::String).collect();
        ids.push(Value::String(id));
        watchlist.insert("report_ids".into(), Value::Array(ids));
        let id = watchlist
            .get("id")
            .and_then(Value::as_str)
            .unwrap_or_default()
            .to_owned();
        self.put(
            &format!("{}/{}", self.watchlists_path, seg(&cx.tenant.label, &id)?),
            &Value::Object(watchlist),
        )
        .await?;
        Ok(ReportChange::Created)
    }

    /// Adds *fields* to the report *existing* (those it has) and its
    /// timestamp, and *iocs* when given.
    fn touch(
        &self,
        existing: &mut Map<String, Value>,
        iocs: Option<Vec<Value>>,
        fields: &[(&str, Value)],
    ) {
        for (key, value) in fields {
            if existing.contains_key(*key) {
                existing.insert((*key).to_owned(), value.clone());
            }
        }
        existing.insert("timestamp".into(), Value::from(self.plan.now));
        if let Some(iocs) = iocs {
            existing.insert("iocs_v2".into(), Value::Array(iocs));
        }
    }

    /// The report exists: retire the IOC from it, or put the IOC in it.
    async fn change(
        &self,
        mut existing: Map<String, Value>,
        ioc: Value,
    ) -> Result<ReportChange, ConnectorError> {
        let (cx, plan) = (self.cx, self.plan);
        let own_report = plan.report == plan.name;
        let report_id = existing
            .get("id")
            .and_then(Value::as_str)
            .unwrap_or_default()
            .to_owned();
        let report_path = format!(
            "{}/{}",
            self.reports_path,
            seg(&cx.tenant.label, &report_id)?
        );
        let mut iocs: Vec<Value> = existing
            .get("iocs_v2")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        let before = iocs.len();
        iocs.retain(|item| item.get("id").and_then(Value::as_str) != Some(plan.uuid.as_str()));
        let removed = iocs.len() < before;
        let current_severity = existing
            .get("severity")
            .and_then(Value::as_i64)
            .unwrap_or(0);
        if !plan.deployment {
            if own_report || iocs.is_empty() {
                return match CarbonBlack::call(
                    cx,
                    self.org,
                    crate::transport::Method::DELETE,
                    &report_path,
                    NO_BODY,
                )
                .await?
                {
                    Ok(_) => Ok(ReportChange::Deleted),
                    Err(error) => Err(CarbonBlack::refused(cx, &error)),
                };
            }
            let held = Value::Object(existing.clone());
            self.touch(&mut existing, removed.then_some(iocs), &[]);
            let body = Value::Object(existing);
            if unchanged(&held, &body) {
                return Ok(ReportChange::Unchanged);
            }
            self.put(&report_path, &body).await?;
            return Ok(ReportChange::IocRemoved);
        }
        iocs.push(ioc);
        let mut all_tags = plan.tags.clone();
        let mut fields = vec![("description", Value::String(plan.description.clone()))];
        let raise = if own_report {
            plan.severity != current_severity
        } else {
            for tag in existing
                .get("tags")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
            {
                if !all_tags.iter().any(|known| known == tag) {
                    all_tags.push(tag.to_owned());
                }
            }
            plan.severity > current_severity
        };
        fields.push((
            "tags",
            Value::Array(all_tags.iter().cloned().map(Value::String).collect()),
        ));
        if raise {
            fields.push(("severity", Value::from(plan.severity)));
        }
        let held = Value::Object(existing.clone());
        self.touch(&mut existing, Some(iocs), &fields);
        let body = Value::Object(existing);
        if unchanged(&held, &body) {
            return Ok(ReportChange::Unchanged);
        }
        self.put(&report_path, &body).await?;
        Ok(ReportChange::Updated)
    }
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
    /// The organisation's `url`, `org_key` and `token`: nothing is sent.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move { Org::of(cx).map(|_| ()) })
    }

    /// The rule's report: `body` is a JSON object with the
    /// [`ReportDeploy`] fields (`uuid`, `name`, `description`, `query`,
    /// `tags`, `severity`, `watchlist`, `report`); a disable or a delete
    /// retires the rule's IOC. A report the retirement deletes is said, not
    /// raised: `report_deleted_with_rule` when the report was the rule's own,
    /// `report_auto_deleted` when the rule's IOC was its last, each naming
    /// the report. The report is stamped with the request's time.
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
            let text = |key: &str| {
                body.get(key)
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_owned()
            };
            let name = text("name");
            let report = body
                .get("report")
                .and_then(Value::as_str)
                .filter(|report| !report.is_empty())
                .map_or_else(|| name.clone(), str::to_owned);
            let plan = ReportDeploy {
                uuid: text("uuid"),
                description: text("description"),
                query: text("query"),
                deployment: matches!(request.operation, Operation::Create | Operation::Update),
                tags: body
                    .get("tags")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                    .map(value_str)
                    .collect(),
                severity: body.get("severity").and_then(Value::as_i64).unwrap_or(3),
                watchlist: text("watchlist"),
                report,
                name,
                now: request.time().as_second(),
            };
            let change = self.deploy_report(cx, &plan).await?;
            let deleted = match change {
                ReportChange::Deleted if plan.report == plan.name => {
                    Some("report_deleted_with_rule")
                }
                ReportChange::Deleted => Some("report_auto_deleted"),
                _ => None,
            };
            Ok(DeployOutcome {
                id_change: None,
                sysdig: None,
                events: (change == ReportChange::Unchanged)
                    .then(|| {
                        DeployEvent::new(RULE_UNCHANGED).with_field("report", plan.report.clone())
                    })
                    .into_iter()
                    .collect(),
                remote_id: matches!(
                    change,
                    ReportChange::Created | ReportChange::Updated | ReportChange::Unchanged
                )
                .then(|| request.rule_id.clone()),
                operation: request.operation,
                warnings: deleted
                    .map(|code| DeployWarning::new(code, plan.report.clone()).unraised())
                    .into_iter()
                    .collect(),
            })
        })
    }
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
                "Carbon Black Cloud answered HTTP 307 Temporary Redirect to PUT \
                 https://cbc.invalid/x?y=1"
                    .into()
            ))
        );
        assert_eq!(
            sdk_error("GET", uri, &answer(502, b"")),
            Some(SdkError::Api(
                "Carbon Black Cloud answered HTTP 502 Bad Gateway to GET https://cbc.invalid/x?y=1"
                    .into()
            ))
        );
        assert_eq!(
            sdk_error("GET", uri, &answer(404, b"gone\n")),
            Some(SdkError::Api(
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
