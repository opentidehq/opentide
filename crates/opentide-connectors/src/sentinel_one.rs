//! SentinelOne's management API (UC-4.2, #832): the STAR custom detection
//! rules a deploy creates, replaces, disables and deletes, and the
//! PowerQuery searches `opentide query` runs, each submitted then polled
//! until it finishes. `validate query --live` runs each of a rule's queries
//! as such a search, for one row over the request's window
//! ([`SentinelOne::check`]).
//!
//! Every call carries `Authorization: ApiToken <api_token>` and `Content-Type:
//! application/json`; the rule bodies are the compiled STAR rule
//! (`opentide-compile` `sentinel_one::body`), sent as compact JSON.

use std::time::{Duration, Instant};

use opentide_compile::json::{Json, Object};
use opentide_compile::marker::{self, Marked};
use opentide_workspace::state::delete::DeletePermit;
use serde::Deserialize;

use crate::answer::Answer;
use crate::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, BoxFuture, Completeness, DELETE_PASSES,
    Deletion, DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployRequest, DeployScope,
    Deployer, LiveCheck, LiveValidator, Operation, Platform, Prober, QueryColumn, QueryOutcome,
    QueryRequest, QueryRunner, Retired, Row, StagedDelete, TenantContext, TimeWindow,
    probe_verdict, quoted_code, utc_z,
};
use crate::deploy::adopt::{self, Codes, Listing, Sent, Target};
use crate::deploy::listing::Listings;
use crate::drift::path::{self, Segment};
use crate::drift::{Difference, Kind, shown};
use crate::error::ConnectorError;
use crate::reply::{Lenient, Member, Obj, lenient, object};
use crate::retry::RetryPolicy;
use crate::{HttpSettings, Secret};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::SentinelOne.as_str();

/// The event of a rule found by its opentide marker and adopted (#4228): a
/// rule with no recorded id, or a recorded rule the console lost. Its
/// `rule_id` is the adopted rule's id, which deployment state records.
pub const RULE_ADOPTED: &str = "sentinel_one_rule_adopted";
/// The failure of a rule whose opentide marker several rules in the tenant's
/// scope carry (#4228): nothing is written; its `ids` field lists them.
pub const RULE_DUPLICATED: &str = "sentinel_one_rule_duplicated";
/// The failure of a rule the tenant's STAR rules could not be listed for, to
/// look it up by its opentide marker (#4228): nothing is written, never a
/// create.
pub const RULE_LOOKUP_FAILED: &str = "sentinel_one_rule_lookup_failed";
/// What adoption by marker raises on SentinelOne.
pub const CODES: Codes = Codes {
    product: "SentinelOne",
    adopted: RULE_ADOPTED,
    duplicated: RULE_DUPLICATED,
    lookup_failed: RULE_LOOKUP_FAILED,
};

/// The STAR rules collection, under the tenant's `url`.
pub const RULES_PATH: &str = "/web/api/v2.1/cloud-detection/rules";
/// PowerQuery, under the tenant's `url`.
pub const QUERY_PATH: &str = "/web/api/v2.1/dv/events/pq";
/// A PowerQuery's progress, under the tenant's `url`.
pub const PING_PATH: &str = "/web/api/v2.1/dv/events/pq-ping";

/// The first wait between two polls of a running PowerQuery, doubled after
/// each poll up to [`MAX_POLL_DELAY`].
pub const FIRST_POLL_DELAY: Duration = Duration::from_millis(500);
/// The longest wait between two polls of a running PowerQuery.
pub const MAX_POLL_DELAY: Duration = Duration::from_secs(5);

/// The HTTP settings of a SentinelOne tenant: 120 s and the connectors'
/// retries.
pub fn http_settings() -> HttpSettings {
    HttpSettings {
        retry: RetryPolicy::standard(),
        ..HttpSettings::default()
    }
}

/// Why a STAR rule call failed.
#[derive(Debug, thiserror::Error)]
pub enum SentinelOneError {
    /// HTTP 400: the console refused the rule (`invalid user input`).
    #[error("SentinelOne refused the rule (HTTP 400): {detail}")]
    Invalid {
        /// The console's answer, as text.
        detail: String,
    },
    /// HTTP 401: the token may not do this.
    #[error("SentinelOne refused the API token (HTTP 401): {detail}")]
    Unauthorized {
        /// The console's answer, as text.
        detail: String,
    },
    /// HTTP 404: the rule is not on the console.
    #[error(
        "SentinelOne has no such rule (HTTP 404): {detail}. Check in the SentinelOne console whether the rule still exists. If not, remove its sentinel_one entry from the rule's deployment state in .opentide/states/deployment/"
    )]
    NotFound {
        /// The console's answer, as text.
        detail: String,
    },
    /// Any other status (`Unforeseen error with code`).
    #[error("Unforeseen error with code [{status}]: {context}")]
    Unforeseen {
        /// The status.
        status: u16,
        /// The console's answer.
        context: String,
    },
    /// The console's answer could not be read.
    #[error("SentinelOne answered without the rule's id: {detail}")]
    Unreadable {
        /// What it answered.
        detail: String,
    },
    /// A deployment-state id that is not a number.
    #[error("deployment id {0:?} is not a number")]
    BadId(String),
    /// The tenant could not be reached, or the run was cancelled.
    #[error(transparent)]
    Connector(#[from] ConnectorError),
}

impl SentinelOneError {
    /// This error with *shown*, what the read of the rule after a delete
    /// showed (#3849), after the console's answer.
    fn with_read(self, shown: &str) -> Self {
        let more = |text: String| format!("{text}; {shown}");
        match self {
            Self::Invalid { detail } => Self::Invalid {
                detail: more(detail),
            },
            Self::NotFound { detail } => Self::NotFound {
                detail: more(detail),
            },
            Self::Unforeseen { status, context } => Self::Unforeseen {
                status,
                context: more(context),
            },
            other => other,
        }
    }

    /// The error as a deploy's failure on *tenant*: each kind its code,
    /// scope and the console's status and answer (`detail`), its message
    /// this error's; a connector error as [`DeployError::from`] has it.
    ///
    /// | Kind | Code | Fails | Status |
    /// |---|---|---|---|
    /// | `Invalid` | `sentinel_one_rule_invalid` | the rule | 400 |
    /// | `Unauthorized` | `sentinel_one_unauthorized` | the tenant | 401 |
    /// | `NotFound` | `sentinel_one_rule_not_found` | the rule | 404 |
    /// | `Unforeseen` | `sentinel_one_request_failed` | the rule | its status |
    /// | `Unreadable` | `tenant_answer_invalid` | the rule | — |
    /// | `BadId` | `deployment_id_invalid` | the rule | — |
    pub fn into_deploy(self, tenant: &str) -> DeployError {
        let message = self.to_string();
        let (code, status, detail) = match self {
            Self::Connector(error) => return DeployError::from(error),
            Self::Unauthorized { detail } => {
                return DeployError::tenant(
                    DeployFailure::new("sentinel_one_unauthorized", message)
                        .with_status(401)
                        .with_field("platform", PLATFORM)
                        .with_field("tenant", tenant)
                        .with_field("detail", detail),
                );
            }
            Self::Invalid { detail } => ("sentinel_one_rule_invalid", Some(400), detail),
            Self::NotFound { detail } => ("sentinel_one_rule_not_found", Some(404), detail),
            Self::Unforeseen { status, context } => {
                ("sentinel_one_request_failed", Some(status), context)
            }
            Self::Unreadable { detail } => ("tenant_answer_invalid", None, detail),
            Self::BadId(id) => ("deployment_id_invalid", None, id),
        };
        let mut failure = DeployFailure::new(code, message)
            .with_field("platform", PLATFORM)
            .with_field("tenant", tenant)
            .with_field("detail", detail);
        failure.status = status;
        DeployError::rule(failure)
    }
}

/// What `validate_query` concluded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QueryValidation {
    /// The query ran.
    Ran,
    /// The console refused it (HTTP 400), with its detail.
    Refused(String),
}

/// The SentinelOne connector. A registry, so a run, has its own: the tenants'
/// listings it keeps for adoption by marker last as long as it does.
#[derive(Debug, Default)]
pub struct SentinelOne {
    /// Each tenant's marked rules, listed once a run (#4228).
    marked: Listings<Vec<Marked>>,
}

/// The lookup by opentide marker of one rule on one tenant, over the run's
/// listing of that tenant.
struct Lookup<'s> {
    marked: &'s Listings<Vec<Marked>>,
    tenant: &'s str,
    uuid: &'s str,
    /// The ids bound to other rules ([`DeployRequest::bound_elsewhere`]):
    /// never this rule's, whatever marker they carry.
    bound: &'s [String],
}

impl Lookup<'_> {
    /// The ids of the rules that carry the marker, in listing order, but the
    /// ids bound to other rules. The run's listing is read once and kept; a
    /// listing that failed is not, so the next lookup lists again.
    /// [`Listing::StillListed`] when the tenant still lists *gone*, the
    /// recorded id it answered not found ([`Listings::proving`]).
    ///
    /// # Errors
    ///
    /// The tenant's failure when the listing fails the way that stops the
    /// tenant; otherwise, for a listing that failed for the rule, a
    /// [`RULE_LOOKUP_FAILED`] rule failure.
    async fn listing(
        &self,
        platform: &SentinelOne,
        cx: TenantContext<'_>,
        gone: Option<&str>,
    ) -> Result<Listing, DeployError> {
        let tenant = self.tenant;
        let listing = self
            .marked
            .proving(tenant, gone, || platform.marked_in(cx))
            .await
            .map_err(|error| {
                let reason = error.to_string();
                let failed = error.into_deploy(tenant);
                if failed.scope == DeployScope::Tenant {
                    return failed;
                }
                DeployError::rule(
                    DeployFailure::new(
                        RULE_LOOKUP_FAILED,
                        format!(
                            "the SentinelOne STAR rules of tenant {tenant:?} could not be listed \
                             ({reason})"
                        ),
                    )
                    .with_field("platform", PLATFORM)
                    .with_field("tenant", tenant),
                )
            })?;
        let Some(listing) = listing else {
            return Ok(Listing::StillListed);
        };
        Ok(Listing::Complete(
            marker::ids_marked(&listing, self.uuid)
                .into_iter()
                .filter(|id| !self.bound.iter().any(|bound| bound == id))
                .map(str::to_owned)
                .collect(),
        ))
    }

    /// Adds the rule this run just created, *id*, to the run's listing under
    /// the lookup's marker, so a later lookup of the rule in the run finds it
    /// rather than creating it again.
    fn created(&self, id: &str) {
        let marked = Marked {
            id: id.to_owned(),
            uuids: marker::is_uuid(self.uuid)
                .then(|| self.uuid.to_owned())
                .into_iter()
                .collect(),
        };
        self.marked.record(self.tenant, id, marked);
    }
}

/// The tenant's `url`, `api_token`, `account_id` and `site_id`.
pub(crate) struct Setup {
    pub(crate) url: String,
    pub(crate) token: Secret,
    pub(crate) account_id: String,
    pub(crate) site_id: Option<String>,
}

pub(crate) fn setup(cx: TenantContext<'_>) -> Result<Setup, ConnectorError> {
    let url = cx.tenant.secret("url")?.expose().to_owned();
    let token = cx.tenant.secret("api_token")?.clone();
    let account_id = cx.tenant.secret("account_id")?.expose().to_owned();
    // `if site_id := setup.site_id`: an empty or zero site is none.
    let site_id = cx
        .tenant
        .setup
        .get("site_id")
        .and_then(crate::Credential::secret)
        .map(|secret| secret.expose().to_owned())
        .filter(|site| !site.is_empty() && site != "0");
    Ok(Setup {
        url,
        token,
        account_id,
        site_id,
    })
}

impl SentinelOne {
    /// A call with the session's headers; *body* is sent as given.
    async fn call(
        cx: TenantContext<'_>,
        setup: &Setup,
        method: crate::transport::Method,
        url: &str,
        body: Option<Vec<u8>>,
    ) -> Result<Answer, ConnectorError> {
        let mut builder = cx
            .http
            .request(method, url)
            .secret_header(
                "Authorization",
                format!("ApiToken {}", setup.token.expose()),
            )
            .header("Content-Type", "application/json");
        if let Some(body) = body {
            builder = builder.body(body);
        }
        crate::answer::exchange(cx, builder).await
    }

    /// One read of the STAR rules of the tenant's account (and site), a page
    /// of one (`opentide doctor --live`): the API token is what the console
    /// checks, nothing is written.
    pub async fn probe(&self, cx: TenantContext<'_>) -> Result<(), ConnectorError> {
        let setup = setup(cx)?;
        let url = {
            let mut query = url::form_urlencoded::Serializer::new(String::new());
            query
                .append_pair("limit", "1")
                .append_pair("accountIds", &setup.account_id);
            if let Some(site) = &setup.site_id {
                query.append_pair("siteIds", site);
            }
            format!("{}{RULES_PATH}?{}", setup.url, query.finish())
        };
        let answer = Self::call(cx, &setup, crate::transport::Method::GET, &url, None).await?;
        probe_verdict(
            PLATFORM,
            &cx.tenant.label.tenant,
            "reading the STAR rules",
            answer.status,
        )
    }

    /// Creates the STAR rule *body*, or replaces rule *rule_id* with it; returns the rule's id.
    pub async fn create_update_rule(
        &self,
        cx: TenantContext<'_>,
        body: &Json,
        rule_id: Option<i64>,
    ) -> Result<i64, SentinelOneError> {
        let setup = setup(cx)?;
        let bytes = write(cx, body)?;
        let mut url = format!("{}{RULES_PATH}", setup.url);
        let method = match rule_id {
            Some(id) => {
                url.push_str(&format!("/{id}"));
                crate::transport::Method::PUT
            }
            None => crate::transport::Method::POST,
        };
        let answer = Self::call(cx, &setup, method, &url, Some(bytes)).await?;
        if answer.status == 200 {
            return created_id(&answer).ok_or_else(|| SentinelOneError::Unreadable {
                detail: answer.text(),
            });
        }
        Err(http_error(&answer))
    }

    /// Disables rule *rule_id*.
    pub async fn disable_rule(
        &self,
        cx: TenantContext<'_>,
        rule_id: i64,
    ) -> Result<(), SentinelOneError> {
        self.by_filter(cx, crate::transport::Method::PUT, rule_id)
            .await
    }

    /// The `DELETE` of the rule *permit* is for.
    async fn send_delete(
        cx: TenantContext<'_>,
        setup: &Setup,
        permit: DeletePermit,
    ) -> Result<Answer, SentinelOneError> {
        let rule_id = rule_id(&permit.spend())?;
        Self::send_filter(cx, setup, crate::transport::Method::DELETE, rule_id).await
    }

    /// Deletes the rule *permit* is for (`delete_detection_rule`): one
    /// `DELETE`, its answer not confirmed
    /// ([`delete_unless_gone`](Self::delete_unless_gone) reads the rule back).
    pub async fn delete_rule(
        &self,
        cx: TenantContext<'_>,
        permit: DeletePermit,
    ) -> Result<(), SentinelOneError> {
        let answer = Self::send_delete(cx, &setup(cx)?, permit).await?;
        if answer.status == 200 {
            return Ok(());
        }
        Err(http_error(&answer))
    }

    async fn by_filter(
        &self,
        cx: TenantContext<'_>,
        method: crate::transport::Method,
        rule_id: i64,
    ) -> Result<(), SentinelOneError> {
        let setup = setup(cx)?;
        let answer = Self::send_filter(cx, &setup, method, rule_id).await?;
        if answer.status == 200 {
            return Ok(());
        }
        Err(http_error(&answer))
    }

    /// *method* on the rules with the filter `{"filter": {"ids": [rule_id]}}`.
    async fn send_filter(
        cx: TenantContext<'_>,
        setup: &Setup,
        method: crate::transport::Method,
        rule_id: i64,
    ) -> Result<Answer, SentinelOneError> {
        let mut ids = Object::new();
        ids.insert("ids".into(), Json::Array(vec![Json::Int(rule_id)]));
        let mut filter = Object::new();
        filter.insert("filter".into(), Json::Object(ids));
        let bytes = write(cx, &Json::Object(filter))?;
        let url = format!("{}{RULES_PATH}", setup.url);
        Ok(Self::call(cx, setup, method, &url, Some(bytes)).await?)
    }

    /// Deletes the rule *permit* is for (#3849), and says what came of it
    /// ([`Deletion`]). The delete is a
    /// filter: SentinelOne answers `200` with `data.affected`, the count of
    /// the rules it matched, and a filter that names an id it does not hold
    /// with `400` "Could not find rule with id"; a `404` may be the route's.
    /// A `200` does not prove the rule deleted either: the console counts in
    /// `affected` a rule it only disabled (one still activating, or `Active`
    /// ones), and the vendor's notes on the [Custom Detection Rule API][s1]
    /// say to list the ids again and delete those still listed. So every
    /// `DELETE` is followed by the read of the rule drift makes
    /// (`GET ?ids=`, [`held_rule`]):
    ///
    /// - a 2xx that does not list it: deleted when a pass's `200` matched
    ///   the rule, else gone;
    /// - the rule still listed after a `200` that matched it: deleted again
    ///   and read again, [`DELETE_PASSES`] passes at most, then the rule
    ///   fails (`the console still lists the rule (<status>) after 3
    ///   deletes`);
    /// - anything else fails the rule with the `DELETE`'s answer and what the
    ///   read showed. A `DELETE` answered otherwise than `200`, `400` or
    ///   `404` fails it with nothing read.
    ///
    /// [s1]: https://github.com/Sentinel-One/ai-siem/blob/main/plugins/s1-secops-skills/skills/mgmt-console-api/references/detection-rules.md
    ///
    /// # Errors
    ///
    /// The delete's refusal, with what the read showed in its detail.
    pub async fn delete_unless_gone(
        &self,
        cx: TenantContext<'_>,
        permit: DeletePermit,
    ) -> Result<Deletion, SentinelOneError> {
        let id = rule_id(permit.id())?.to_string();
        let setup = setup(cx)?;
        let query = url::form_urlencoded::Serializer::new(String::new())
            .append_pair("ids", &id)
            .finish();
        let url = format!("{}{RULES_PATH}?{query}", setup.url);
        let mut deleted = false;
        let mut unanswered = false;
        let mut pass = 1;
        loop {
            let answer = Self::send_delete(cx, &setup, permit.clone()).await?;
            unanswered |= answer.earlier_copy_may_have_run;
            let refusal = match answer.status {
                200 if affected(&answer) != Some(0) => {
                    deleted = true;
                    None
                }
                200 => Some(SentinelOneError::Unforeseen {
                    status: 200,
                    context: format!("the delete matched no rule: {}", answer.text()),
                }),
                400 | 404 => Some(http_error(&answer)),
                _ => return Err(http_error(&answer)),
            };
            let read = Self::call(cx, &setup, crate::transport::Method::GET, &url, None).await?;
            let shown = match confirms_gone(read.status, read.json().as_ref(), &id) {
                Ok(()) if deleted => return Ok(Deletion::Deleted),
                Ok(()) => return Ok(Deletion::confirmed_gone(unanswered)),
                Err(NotGone::Held(_)) if refusal.is_none() && pass < DELETE_PASSES => {
                    pass += 1;
                    continue;
                }
                Err(held @ NotGone::Held(_)) if refusal.is_none() => {
                    format!("{held} after {DELETE_PASSES} deletes")
                }
                Err(shown) => shown.to_string(),
            };
            return Err(match refusal {
                Some(refusal) => refusal.with_read(&shown),
                None => SentinelOneError::Unforeseen {
                    status: 200,
                    context: format!("the delete answered {}; {shown}", answer.text()),
                },
            });
        }
    }

    /// Runs *query* as a PowerQuery over the minute before *now*
    /// (`validate_query`): whether the console can run it.
    pub async fn validate_query(
        &self,
        cx: TenantContext<'_>,
        query: &str,
        now: jiff::Timestamp,
    ) -> Result<QueryValidation, SentinelOneError> {
        let setup = setup(cx)?;
        let window = TimeWindow::check(now);
        let mut body = Object::new();
        body.insert("accountIds".into(), Json::Str(setup.account_id.clone()));
        if let Some(site) = &setup.site_id {
            body.insert("site_id".into(), Json::Str(site.clone()));
        }
        body.insert("query".into(), Json::Str(query.to_owned()));
        body.insert("toDate".into(), Json::Str(utc_z(window.end)));
        body.insert("fromDate".into(), Json::Str(utc_z(window.start)));
        let bytes =
            serde_json::to_vec(&Json::Object(body)).map_err(|error| ConnectorError::Setup {
                platform: PLATFORM.into(),
                tenant: cx.tenant.label.tenant.clone(),
                message: format!("the query cannot be written: {error}"),
            })?;
        let url = format!("{}{QUERY_PATH}", setup.url);
        let answer = Self::call(
            cx,
            &setup,
            crate::transport::Method::POST,
            &url,
            Some(bytes),
        )
        .await?;
        match answer.status {
            200 if crate::completeness::answered(&answer.body, "/data/status") => {
                Ok(QueryValidation::Ran)
            }
            400 => Ok(QueryValidation::Refused(refusal_detail(&answer))),
            status => Err(SentinelOneError::Unforeseen {
                status,
                context: answer
                    .quotable_json()
                    .map_or_else(|| answer.text(), |b| Json::to_text(&b)),
            }),
        }
    }

    /// Runs a PowerQuery over the request's window and polls it until it
    /// finishes.
    pub async fn run(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
    ) -> Result<QueryOutcome, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let setup = setup(cx)?;
        let sent = powerquery_with_limit(&request.text, request.limit);
        let mut body = Object::new();
        body.insert("query".into(), Json::Str(sent.clone()));
        body.insert("fromDate".into(), Json::Str(utc_z(request.window.start)));
        body.insert("toDate".into(), Json::Str(utc_z(request.window.end)));
        body.insert(
            "limit".into(),
            Json::Int(i64::try_from(request.limit).unwrap_or(i64::MAX - 1) + 1),
        );
        body.insert(
            "accountIds".into(),
            Json::Array(vec![Json::Str(setup.account_id.clone())]),
        );
        if let Some(site) = &setup.site_id {
            body.insert("siteIds".into(), Json::Array(vec![Json::Str(site.clone())]));
        }
        let bytes = write(cx, &Json::Object(body))?;
        let url = format!("{}{QUERY_PATH}", setup.url);
        // A timeout too long to add to the clock never comes: the deadline
        // is at most 30 years away (`deadline::horizon`).
        let deadline = Instant::now().checked_add(crate::deadline::horizon(request.timeout));
        let answer = Self::call(
            cx,
            &setup,
            crate::transport::Method::POST,
            &url,
            Some(bytes),
        )
        .await?;
        let mut answer = answer;
        let mut data = data(&answer, &tenant)?;
        let query_id = query_id_of(&data);
        let ping = format!("{}{PING_PATH}", setup.url);
        let mut delay = FIRST_POLL_DELAY;
        while !finished(&data, &tenant)? {
            let Some(id) = &query_id else {
                return Err(crate::completeness::not_understood(
                    PLATFORM,
                    &tenant,
                    format!("SentinelOne returned no query id on {tenant}"),
                    None,
                ));
            };
            if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                return Err(ConnectorError::QueryTimedOut {
                    platform: PLATFORM.into(),
                    tenant: tenant.clone(),
                    message: format!(
                        "the PowerQuery did not finish within {}s on {tenant}",
                        seconds_text(request.timeout)
                    ),
                    detail: Some("narrow the window or raise --timeout".into()),
                    timeout: request.timeout,
                });
            }
            tokio::select! {
                biased;
                () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
                () = tokio::time::sleep(delay) => {}
            }
            delay = (delay * 2).min(MAX_POLL_DELAY);
            let url = format!(
                "{ping}?{}",
                url::form_urlencoded::Serializer::new(String::new())
                    .extend_pairs([("queryId", id.as_str())])
                    .finish()
            );
            answer = Self::call(cx, &setup, crate::transport::Method::GET, &url, None).await?;
            data = self::data(&answer, &tenant)?;
        }
        if crate::completeness::listing(&answer.body, "/data/data", serde_json::Value::is_array)
            .is_none()
        {
            return Err(crate::completeness::unanswered(
                PLATFORM,
                &tenant,
                "SentinelOne",
            ));
        }
        let names = names_of(&data);
        let rows = rows_of(&data, &names);
        let warnings = warnings_of(&data);
        let truncated = rows.len() > request.limit;
        Ok(QueryOutcome {
            columns: names.into_iter().map(QueryColumn::named).collect(),
            rows: rows.into_iter().take(request.limit).collect(),
            truncated,
            // PowerQuery has no signal of an incomplete answer opentide knows.
            completeness: Completeness::Complete,
            warnings,
            vendor_query_id: query_id,
            sent: (sent != request.text.trim()).then_some(sent),
            language: Some("powerquery".into()),
        })
    }

    /// `validate query --live`'s check of one query: one row over the
    /// request's window.
    pub async fn check(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
    ) -> Result<QueryOutcome, ConnectorError> {
        self.run(cx, &request.for_check()).await
    }
}

/// `{request.timeout:g}`.
fn seconds_text(timeout: Duration) -> String {
    let seconds = timeout.as_secs_f64();
    if seconds.fract() == 0.0 && seconds < 1e16 {
        format!("{}", timeout.as_secs())
    } else {
        format!("{seconds}")
    }
}

/// What the rules API answers to a create or an update.
#[derive(Default, Deserialize)]
struct Created {
    #[serde(default, deserialize_with = "object")]
    data: CreatedData,
}

/// The `data` of a [`Created`].
#[derive(Default, Deserialize)]
struct CreatedData {
    #[serde(default)]
    id: Member,
}

/// The id of the rule a 200 answer of the rules API names: `data.id`, an
/// integer or the text of one.
fn created_id(answer: &Answer) -> Option<i64> {
    let created: Created = answer.read()?;
    match created.data.id.get()? {
        Json::Str(text) => text.trim().parse::<i64>().ok(),
        Json::Int(id) => Some(*id),
        _ => None,
    }
}

/// What the API answers to a PowerQuery call.
#[derive(Default, Deserialize)]
struct Reply {
    /// The refusals of an answer that is not a 200.
    #[serde(default, deserialize_with = "lenient")]
    errors: Vec<Lenient<Option<Obj<ErrorItem>>>>,
    #[serde(default, deserialize_with = "object")]
    data: Data,
}

/// One of an answer's `errors`.
#[derive(Default, Deserialize)]
struct ErrorItem {
    #[serde(default)]
    detail: Member,
    #[serde(default)]
    title: Member,
}

impl Reply {
    /// The first of the `errors`, when it is an object.
    fn first_error(&self) -> Option<&ErrorItem> {
        self.errors
            .first()
            .and_then(|error| error.0.as_ref())
            .map(|error| &error.0)
    }
}

/// The `data` of a PowerQuery answer: its progress, and its result.
#[derive(Default, Deserialize)]
struct Data {
    #[serde(default)]
    status: Member,
    #[serde(default, rename = "queryId")]
    query_id: Member,
    /// What `finished` copies into the refusal it raises.
    #[serde(default, rename = "responseError")]
    response_error: Member,
    #[serde(default)]
    error: Member,
    #[serde(default, deserialize_with = "lenient")]
    columns: Vec<Column>,
    /// Each row a list of cells; anything else is not a row.
    #[serde(default, rename = "data", deserialize_with = "lenient")]
    rows: Vec<Lenient<Option<Vec<Json>>>>,
    #[serde(default, deserialize_with = "lenient")]
    recommendations: Vec<Json>,
}

/// A column: an object with a `name`, or whatever else the API wrote.
#[derive(Deserialize)]
#[serde(untagged)]
enum Column {
    /// An object: its `name`, else its `title`.
    Named(Obj<ColumnName>),
    /// Anything else, named as its text.
    Other(Json),
}

/// The names of a column that is an object.
#[derive(Default, Deserialize)]
struct ColumnName {
    #[serde(default)]
    name: Member,
    #[serde(default)]
    title: Member,
}

/// The id a PowerQuery answers with, to poll it by.
fn query_id_of(data: &Data) -> Option<String> {
    data.query_id
        .get()
        .filter(|id| id.is_filled())
        .map(Json::to_text)
        .filter(|id| !id.is_empty())
}

/// The names of a finished PowerQuery's columns.
fn names_of(data: &Data) -> Vec<String> {
    data.columns
        .iter()
        .map(|column| match column {
            Column::Named(Obj(names)) => names
                .name
                .get()
                .filter(|value| value.is_filled())
                .or_else(|| names.title.get())
                .filter(|value| value.is_filled())
                .map(Json::to_text)
                .unwrap_or_default(),
            Column::Other(other) => Json::to_text(other),
        })
        .collect()
}

/// A finished PowerQuery's rows, each cell under its column's name.
fn rows_of(data: &Data, names: &[String]) -> Vec<Row> {
    data.rows
        .iter()
        .filter_map(|row| row.0.as_ref())
        .map(|values| {
            names
                .iter()
                .cloned()
                .zip(values.iter().cloned())
                .collect::<Object>()
        })
        .collect()
}

/// What a PowerQuery recommends: each filled item, as text.
fn warnings_of(data: &Data) -> Vec<String> {
    data.recommendations
        .iter()
        .filter(|item| item.is_filled())
        .map(Json::to_text)
        .collect()
}

/// *value* as a JSON request body.
fn write(cx: TenantContext<'_>, value: &Json) -> Result<Vec<u8>, ConnectorError> {
    serde_json::to_vec(value).map_err(|error| ConnectorError::Setup {
        platform: PLATFORM.into(),
        tenant: cx.tenant.label.tenant.clone(),
        message: format!("the request body cannot be written: {error}"),
    })
}

/// The first error's `detail` of a `400` to a PowerQuery check, else the
/// whole body.
fn refusal_detail(answer: &Answer) -> String {
    let said = answer.read::<Reply>().and_then(|reply| {
        reply
            .first_error()
            .and_then(|error| error.detail.get().cloned())
    });
    match said {
        Some(detail) => Json::to_text(&answer.quoted(&detail)),
        None => Json::to_text(&answer.quotable_json().unwrap_or(Json::Null)),
    }
}

/// The error of a STAR rule call that did not answer 200.
fn http_error(answer: &Answer) -> SentinelOneError {
    let detail = answer.text();
    match answer.status {
        400 => SentinelOneError::Invalid { detail },
        401 => SentinelOneError::Unauthorized { detail },
        404 => SentinelOneError::NotFound { detail },
        status => SentinelOneError::Unforeseen {
            status,
            context: answer
                .quotable_json()
                .map_or(detail, |body| Json::to_text(&body)),
        },
    }
}

/// `powerquery_with_limit`: `| limit limit+1` on a line of its own, unless
/// the query has a `limit` stage of its own: outside its strings and comments
/// and outside any parentheses, so a `limit` in a `join` or `union` subquery
/// is not it (#2813). The connectors do not ask the engine, whose S1QL crate
/// parses PowerQuery, so that a query it refuses still runs as written: the
/// text, with strings and comments blanked, is read with its nesting counted.
pub fn powerquery_with_limit(query: &str, limit: usize) -> String {
    static STAGE: std::sync::OnceLock<Option<regex::Regex>> = std::sync::OnceLock::new();
    let text = query.trim();
    let code = quoted_code(text);
    let outer = outside_parentheses(&code);
    let has_stage = STAGE
        .get_or_init(|| regex::Regex::new(r"(?i)\|\s*limit\s+\d+").ok())
        .as_ref()
        .is_some_and(|stage| stage.is_match(&outer));
    if has_stage {
        return text.to_owned();
    }
    format!("{text}\n| limit {}", limit.saturating_add(1))
}

/// *code* with everything inside parentheses blanked to spaces (line breaks
/// kept), for a search that must see the outer pipeline only.
fn outside_parentheses(code: &str) -> String {
    let mut depth = 0_usize;
    code.chars()
        .map(|c| match c {
            '(' => {
                depth += 1;
                ' '
            }
            ')' => {
                depth = depth.saturating_sub(1);
                ' '
            }
            '\n' | '\r' => c,
            _ if depth > 0 => ' ',
            _ => c,
        })
        .collect()
}

/// Whether a PowerQuery is done; a failed one is a refusal.
fn finished(data: &Data, tenant: &str) -> Result<bool, ConnectorError> {
    let status = data
        .status
        .get()
        .map(Json::to_text)
        .unwrap_or_default()
        .to_uppercase();
    if ["FAILED", "FAILED_CLIENT", "TIMED_OUT", "CANCELLED"].contains(&status.as_str()) {
        let detail = data
            .response_error
            .get()
            .filter(|value| value.is_filled())
            .or_else(|| data.error.get())
            .filter(|value| value.is_filled())
            .map(Json::to_text)
            .filter(|text| !text.is_empty());
        return Err(ConnectorError::refused(
            PLATFORM,
            tenant,
            None,
            format!("the PowerQuery ended {}", status.to_lowercase()),
            detail,
        ));
    }
    Ok(status == "FINISHED")
}

/// The `data` of a PowerQuery answer, or the refusal it is.
fn data(answer: &Answer, tenant: &str) -> Result<Data, ConnectorError> {
    let Some(reply) = answer.read::<Reply>() else {
        if answer.status == 200 {
            return Err(crate::completeness::not_understood(
                PLATFORM,
                tenant,
                format!("SentinelOne did not answer the PowerQuery on {tenant} with JSON"),
                answer.not_json_detail(),
            ));
        }
        return Err(ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(answer.status),
            format!("SentinelOne did not answer the PowerQuery on {tenant} with JSON"),
            answer.not_json_detail(),
        ));
    };
    if answer.status != 200 {
        let detail = reply
            .first_error()
            .and_then(|error| {
                error
                    .detail
                    .get()
                    .filter(|value| value.is_filled())
                    .or_else(|| error.title.get())
            })
            .filter(|value| value.is_filled())
            .map(|value| Json::to_text(&answer.quoted(value)))
            .filter(|text| !text.is_empty());
        let text: String = answer.text().chars().take(500).collect();
        let detail = detail.or((!text.is_empty()).then_some(text));
        if crate::error::refuses_credential(answer.status) {
            // The API token or its role, not the query: the tenant's failure (#1658, E8).
            let reason = detail
                .map(|detail| format!(": {detail}"))
                .unwrap_or_default();
            return Err(ConnectorError::authentication(
                PLATFORM,
                tenant,
                Some(answer.status),
                format!(
                    "SentinelOne refused the API token on {tenant} (HTTP {}){reason}",
                    answer.status
                ),
            ));
        }
        return Err(ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(answer.status),
            format!(
                "SentinelOne refused the PowerQuery on {tenant} (HTTP {})",
                answer.status
            ),
            detail,
        ));
    }
    // `finished` copies these two into the refusal it raises: the request's
    // credentials are masked in them, and in nothing else (rows are data).
    let mut data = reply.data;
    for member in [&mut data.response_error, &mut data.error] {
        if let Member::Present(value) = member {
            *value = answer.quoted(value);
        }
    }
    Ok(data)
}

/// A deployment-state id as the integer STAR rule id: only an id written
/// exactly as the console writes it. One that is padded, signed or zero-led
/// is refused, never read as another rule's id: whose rule an id is, is
/// checked on its text.
pub fn rule_id(text: &str) -> Result<i64, SentinelOneError> {
    text.parse::<i64>()
        .ok()
        .filter(|id| *id > 0 && id.to_string() == text)
        .ok_or_else(|| SentinelOneError::BadId(text.to_owned()))
}

/// The members of a STAR rule's `data` that a deploy writes
/// (`opentide-compile`'s `sentinel_one::body`). The update `PUT` replaces
/// `data` whole, so each is compared both ways by [`unchanged`].
const WRITABLE: [&str; 13] = [
    "name",
    "description",
    "severity",
    "status",
    "queryType",
    "queryLang",
    "s1ql",
    "expirationMode",
    "expiration",
    "networkQuarantine",
    "treatAsThreat",
    "coolOffSettings",
    "correlationParams",
];

/// The members of a rule on a read that SentinelOne writes itself, which
/// [`unchanged`] does not compare: the id, the timestamps, the creator, the
/// alert counters, and the names and scope kind derived from the scope ids
/// (the ids themselves are checked against the sent `filter`). Any other member
/// the read holds with a value is not known, and is a difference.
const SELF_WRITTEN: [&str; 11] = [
    "id",
    "createdAt",
    "updatedAt",
    "creator",
    "creatorId",
    "lastAlertTime",
    "generatedAlerts",
    "scope",
    "accountName",
    "siteName",
    "groupName",
];

/// The scope ids of a read rule, each paired with the `filter` list that
/// names it (`accountIds`, `siteIds`, `groupIds`), the widest first: an
/// account holds sites, a site groups ([`holds_scope`]).
const SCOPES: [(&str, &str); 3] = [
    ("accountIds", "accountId"),
    ("siteIds", "siteId"),
    ("groupIds", "groupId"),
];

/// Whether writing `sent` (the `{data, filter}` envelope [`SentinelOne::create_update_rule`]
/// puts) over the rule `held` (one item of the `data` array that
/// `GET /web/api/v2.1/cloud-detection/rules?ids=<id>` answers) would leave the
/// tenant's rule as it is. `false` whenever that is not certain: a false
/// `true` would hide drift.
///
/// The update `PUT` replaces `data` whole, so:
/// - each member of `WRITABLE` must hold the same value on both sides, and a
///   member only one side holds (with a value other than `null`) is a
///   difference, whichever side it is;
/// - a member of `held` that is neither writable nor in `SELF_WRITTEN` and
///   has a value is a difference (a member the model does not know, or
///   `coolOffSetting`, which SentinelOne's API does not name: the connector
///   writes `coolOffSettings`, [#3599]);
/// - the scope: `sent.filter` must name exactly one id in exactly one of
///   `accountIds`, `siteIds`, `groupIds`, and `held` must carry that id as
///   `accountId`, `siteId` or `groupId` and no other of the three. A
///   `filter` member other than those three that has a value is a difference.
///
/// A `null` member is a missing one, at every depth. Text, booleans and
/// strings are compared exactly (no trimming, no case folding, timestamps
/// as text); a whole number by value, never through `f64` (a [`Json::Float`]
/// equals a whole number only when it is integral and below 2^53); arrays in
/// order; objects without regard to member order. A `held` or `sent` that is
/// not an object, or whose `data` or `filter` is not, is changed.
///
/// Source: SentinelOne's Management Console API reference, "Cloud Detection"
/// (STAR custom rules): `GET /cloud-detection/rules` (the rule item: `id`,
/// `name`, `description`, `severity`, `status`, `queryType`, `queryLang`,
/// `s1ql`, `expirationMode`, `expiration`, `networkQuarantine`,
/// `treatAsThreat`, `coolOffSettings`, `correlationParams`, `accountId`,
/// `siteId`, `groupId`, `scope`, `createdAt`, `updatedAt`, `creator`,
/// `creatorId`, `lastAlertTime`, `generatedAlerts`) and `PUT
/// /cloud-detection/rules/{id}`. The reference is served from the console
/// (`<console>/api-doc/`) behind a sign-in; `coolOffSettings` (plural, #3599) is
/// confirmed from SentinelOne's published copy of it and its detection-as-code
/// examples (sources in `opentide-compile`'s `sentinel_one::body`), and no
/// repository cassette records the read, so the other names are as recalled.
/// Where the read's form is uncertain this errs towards `false`.
///
/// [#3599]: https://github.com/opentidehq/opentide/issues/3599
pub fn unchanged(held: &Json, sent: &Json) -> bool {
    let (Some(held), Some(sent)) = (held.as_object(), sent.as_object()) else {
        return false;
    };
    let (Some(data), Some(filter)) = (
        sent.get("data").and_then(Json::as_object),
        sent.get("filter").and_then(Json::as_object),
    ) else {
        return false;
    };
    for (key, value) in held {
        let known = WRITABLE.contains(&key.as_str())
            || SELF_WRITTEN.contains(&key.as_str())
            || SCOPES.iter().any(|(_, member)| key == member);
        if !known && !value.is_null() {
            return false;
        }
    }
    WRITABLE
        .iter()
        .all(|key| same(held.get(*key), data.get(*key)))
        && same_scope(held, filter)
}

/// Whether two members agree, a missing one and a `null` being the same.
fn same(held: Option<&Json>, sent: Option<&Json>) -> bool {
    match (
        held.filter(|value| !value.is_null()),
        sent.filter(|value| !value.is_null()),
    ) {
        (None, None) => true,
        (Some(held), Some(sent)) => same_value(held, sent),
        _ => false,
    }
}

/// [`same`] for two present values: numbers by value, objects by member.
fn same_value(held: &Json, sent: &Json) -> bool {
    match (held, sent) {
        (Json::Object(held), Json::Object(sent)) => {
            let present =
                |object: &Object| object.iter().filter(|(_, value)| !value.is_null()).count();
            present(held) == present(sent)
                && sent
                    .iter()
                    .all(|(key, value)| same(held.get(key.as_str()), Some(value)))
        }
        (Json::Array(held), Json::Array(sent)) => {
            held.len() == sent.len() && held.iter().zip(sent).all(|(a, b)| same_value(a, b))
        }
        (Json::Str(held), Json::Str(sent)) => held == sent,
        (Json::Bool(held), Json::Bool(sent)) => held == sent,
        (Json::Null, Json::Null) => true,
        (held, sent) => match (whole(held), whole(sent)) {
            (Some(held), Some(sent)) => held == sent,
            _ => false,
        },
    }
}

/// A number's value when it is a whole number held exactly: an integer
/// variant, or a float that is integral and below 2^53.
fn whole(value: &Json) -> Option<i128> {
    match value {
        Json::Int(number) => Some(i128::from(*number)),
        Json::UInt(number) => Some(i128::from(*number)),
        Json::Float(number)
            if number.is_finite()
                && number.fract() == 0.0
                && number.abs() < 9_007_199_254_740_992.0 =>
        {
            #[expect(
                clippy::cast_possible_truncation,
                reason = "the float is integral and below 2^53, so the cast is exact"
            )]
            Some(*number as i128)
        }
        _ => None,
    }
}

/// An id as text: a string, or a whole number, never through `f64`.
fn id_text(value: &Json) -> Option<String> {
    match value {
        Json::Str(text) => Some(text.clone()),
        Json::Int(number) => Some(number.to_string()),
        Json::UInt(number) => Some(number.to_string()),
        _ => None,
    }
}

/// The one scope `filter` names: the member of a read rule that carries it
/// (`accountId`, `siteId` or `groupId`) and its id as text. `None` unless
/// `filter` names exactly one id in exactly one of `accountIds`, `siteIds`
/// and `groupIds` and holds no other member with a value.
fn wanted_scope(filter: &Object) -> Option<(&'static str, String)> {
    let named = |key: &str| filter.get(key).filter(|value| !value.is_null());
    if filter
        .iter()
        .any(|(key, value)| !value.is_null() && !SCOPES.iter().any(|(list, _)| key == list))
    {
        return None;
    }
    let mut named_scopes = SCOPES.iter().filter(|(list, _)| named(list).is_some());
    let (Some((list, member)), None) = (named_scopes.next(), named_scopes.next()) else {
        return None;
    };
    match named(list).and_then(Json::as_array).map(Vec::as_slice) {
        Some([only]) => id_text(only).map(|id| (*member, id)),
        _ => None,
    }
}

/// Whether `held` sits in the one scope `filter` names.
fn same_scope(held: &Object, filter: &Object) -> bool {
    let Some((member, wanted)) = wanted_scope(filter) else {
        return false;
    };
    SCOPES.iter().all(|(_, held_member)| {
        let value = held.get(*held_member).filter(|value| !value.is_null());
        if *held_member == member {
            value.and_then(id_text).as_deref() == Some(wanted.as_str())
        } else {
            // The parent a site or group sits under is its own, not a move.
            // Only a narrower scope than the one written is a move.
            value.is_none() || holds_scope(held_member, member)
        }
    })
}

/// Whether `held_member` names a scope that holds the written scope
/// `written`, one before it in [`SCOPES`]: a site's rule carries its account,
/// a group's its site and account; an account's carries no site or group, a
/// site's no group.
fn holds_scope(held_member: &str, written: &str) -> bool {
    SCOPES
        .iter()
        .map(|(_, member)| *member)
        .take_while(|member| *member != written)
        .any(|member| member == held_member)
}

/// What `opentide drift` reads of a SentinelOne rule: the profile its report
/// prints values under. The update `PUT` replaces `data` whole, so a member
/// the tenant holds that no deploy sends is reported ([`Kind::Added`]), a
/// `null` is a member the tenant leaves out, an empty string is not, and a
/// `false` the model does not know is a value of its own. A query is the
/// tenant's own and is printed (cut); the rule holds no secret.
///
/// [`Kind::Added`]: crate::drift::Kind::Added
pub const DRIFT: crate::drift::Profile = crate::drift::Profile {
    owned: None,
    server: &SELF_WRITTEN,
    report_added: true,
    default: crate::drift::no_default,
    omitted: crate::drift::no_default,
    required: &[],
    null_is_absent: true,
    empties_equal: false,
    false_is_empty: false,
    durations: &[],
    seconds: crate::drift::no_seconds,
    sets: &[],
    trim_end: false,
    final_newlines: &[],
    kept: &[],
    secrets: &[],
};

/// Whether *text* names the rule *id*: *id* with no digit before or after
/// it, so `19000000000000000012` does not name `1900000000000000001`.
fn names_id(text: &str, id: &str) -> bool {
    let bytes = text.as_bytes();
    text.match_indices(id).any(|(start, found)| {
        let before = start.checked_sub(1).and_then(|at| bytes.get(at));
        let after = bytes.get(start + found.len());
        !before.is_some_and(u8::is_ascii_digit) && !after.is_some_and(u8::is_ascii_digit)
    })
}

/// Whether an answer's `errors` says that nothing went wrong: it is missing,
/// `null` or an empty list. Any other form (an object, a text) is an error.
fn no_errors(errors: Option<&Json>) -> bool {
    match errors {
        None | Some(Json::Null) => true,
        Some(Json::Array(errors)) => errors.is_empty(),
        Some(_) => false,
    }
}

/// The rule the tenant answered a read of *rule_id* with, as drift reads it:
/// `Ok(Some(rule))` the item of `data` whose `id` is *rule_id*; `Ok(None)` a
/// rule the tenant does not hold: a 2xx whose `data` omits the id with no
/// `errors` and no further page, or a 404 whose `errors` name the id. A 404
/// that does not name it is the route's ([`AuditFailure::Route`]); a body
/// that is not the `data`/`errors` envelope, an item that is not an object or
/// has no readable `id`, two items for one id, an omitted id the answer also
/// lists an error or a next page for, is unreadable, never a pass. Ids are
/// compared as text (they are near 1.9e18): never as floats.
///
/// # Errors
///
/// The [`AuditError`] the answer is.
pub fn held_rule(
    status: u16,
    body: Option<&Json>,
    rule_id: &str,
) -> Result<Option<Json>, AuditError> {
    let errors = body.and_then(|body| body.get("errors"));
    match status {
        200..=299 => {
            let unreadable = || AuditError::with_status(AuditFailure::Unreadable, status);
            let items = body
                .and_then(|body| body.get("data"))
                .and_then(Json::as_array)
                .ok_or_else(unreadable)?;
            let mut named = Vec::new();
            for item in items {
                let id = item
                    .as_object()
                    .and_then(|object| object.get("id"))
                    .and_then(id_text)
                    .ok_or_else(unreadable)?;
                if id == rule_id {
                    named.push(item);
                }
            }
            let more_pages = body
                .and_then(|body| body.get("pagination"))
                .and_then(|pagination| pagination.get("nextCursor"))
                .is_some_and(|cursor| !cursor.is_null());
            let clean = no_errors(errors);
            match named.as_slice() {
                [one] if clean => Ok(Some((*one).clone())),
                [] if clean && !more_pages => Ok(None),
                _ => Err(unreadable()),
            }
        }
        404 => {
            let names_the_rule = errors.and_then(Json::as_array).is_some_and(|errors| {
                errors.iter().any(|error| {
                    ["detail", "title"].iter().any(|member| {
                        error
                            .get(member)
                            .and_then(Json::as_str)
                            .is_some_and(|text| names_id(text, rule_id))
                    })
                })
            });
            if names_the_rule {
                Ok(None)
            } else {
                Err(AuditError::with_status(AuditFailure::Route, 404))
            }
        }
        other => Err(AuditError::answered(other)),
    }
}

/// The `data.affected` of a filter call's answer: how many rules it matched.
/// `None` when the answer does not say.
fn affected(answer: &Answer) -> Option<i64> {
    answer
        .json()?
        .get("data")?
        .get("affected")
        .and_then(Json::as_i64)
}

/// Why the read of a rule after its delete does not confirm it gone
/// ([`confirms_gone`], #3849).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NotGone {
    /// The console still lists the rule, with its `status` when the item
    /// has one as text.
    Held(Option<String>),
    /// The read answered otherwise: what it showed.
    Unread(String),
}

impl std::fmt::Display for NotGone {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Held(Some(status)) => write!(f, "the console still lists the rule ({status})"),
            Self::Held(None) => f.write_str("the console still lists the rule"),
            Self::Unread(shown) => f.write_str(shown),
        }
    }
}

/// Whether the read of *rule_id* (`GET ?ids=`) that answered `status` with
/// `body` confirms the rule gone (#3849): a 2xx whose `data` does not hold
/// it ([`held_rule`]: no item for the id, no `errors`, no further page). Only
/// a 2xx confirms: it proves the console's address and the token right,
/// where a `404` may be a route's, whatever its words.
///
/// # Errors
///
/// What the read showed instead, for the failure's detail: the rule still
/// held ([`NotGone::Held`]), an answer that is not a 2xx, or a 2xx that is
/// not the console's envelope.
pub fn confirms_gone(status: u16, body: Option<&Json>, rule_id: &str) -> Result<(), NotGone> {
    if !(200..300).contains(&status) {
        return Err(NotGone::Unread(format!(
            "reading the rule back answered HTTP {status}, which does not show it gone"
        )));
    }
    match held_rule(status, body, rule_id) {
        Ok(None) => Ok(()),
        Ok(Some(held)) => Err(NotGone::Held(
            held.get("status").and_then(Json::as_str).map(str::to_owned),
        )),
        Err(_) => Err(NotGone::Unread(format!(
            "reading the rule back answered HTTP {status} without a readable list of rules"
        ))),
    }
}

/// The `{data, filter}` envelope an update sends for *request*, in the form
/// [`unchanged`] takes: the compiled body itself (the one write's body, when
/// the dry run shows the writes: [`crate::drift::sent_body`]). `None` for a body that is
/// not that envelope with a filter naming exactly one scope id, and for a
/// rule expected disabled whose `data.status` is not `Disabled`: the
/// comparison is then changed, never a pass.
pub fn sent_by_update(request: &AuditRequest) -> Option<&Json> {
    let body = crate::drift::sent_body(&request.body);
    let data = body.get("data")?.as_object()?;
    let filter = body.get("filter")?.as_object()?;
    wanted_scope(filter)?;
    if request.disabled && data.get("status").and_then(Json::as_str) != Some("Disabled") {
        return None;
    }
    Some(body)
}

/// The fields of *held* that [`unchanged`] rejects against *sent*, each where
/// it is: the walk of [`unchanged`], member by member. A member the tenant
/// holds that the update does not send, and the model does not know as
/// SentinelOne's own, is [`Kind::Added`] (`coolOffSetting` where the deploy
/// writes `coolOffSettings`, [#3599]); a scope id the tenant holds that is not
/// the one written is where it is.
///
/// [#3599]: https://github.com/opentidehq/opentide/issues/3599
pub fn differences(held: &Json, sent: &Json) -> Vec<Difference> {
    let (Some(held), Some(sent)) = (held.as_object(), sent.as_object()) else {
        return Vec::new();
    };
    let (Some(data), Some(filter)) = (
        sent.get("data").and_then(Json::as_object),
        sent.get("filter").and_then(Json::as_object),
    ) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for key in WRITABLE {
        explain(
            &[Segment::Key(key.to_owned())],
            data.get(key),
            held.get(key),
            &mut found,
        );
    }
    for (key, value) in held {
        let known = WRITABLE.contains(&key.as_str())
            || SELF_WRITTEN.contains(&key.as_str())
            || SCOPES.iter().any(|(_, member)| key == member);
        if !known {
            explain(&[Segment::Key(key.clone())], None, Some(value), &mut found);
        }
    }
    if let Some((member, wanted)) = wanted_scope(filter) {
        for (_, held_member) in SCOPES {
            let value = held.get(held_member).filter(|value| !value.is_null());
            let at = [Segment::Key(held_member.to_owned())];
            if held_member == member {
                if value.and_then(id_text).as_deref() != Some(wanted.as_str()) {
                    let wanted = Json::Str(wanted.clone());
                    explain(&at, Some(&wanted), value, &mut found);
                }
            } else if value.is_some() && !holds_scope(held_member, member) {
                explain(&at, None, value, &mut found);
            }
        }
    }
    found
}

/// The differences between one member the update sends (*sent*) and the one
/// the tenant holds (*held*) at *at*, appended to *found*: nothing where
/// [`same`] holds. A `null` is a member left out.
fn explain(at: &[Segment], sent: Option<&Json>, held: Option<&Json>, found: &mut Vec<Difference>) {
    let sent = sent.filter(|value| !value.is_null());
    let held = held.filter(|value| !value.is_null());
    if same(held, sent) {
        return;
    }
    let below = |key: Segment| {
        let mut deeper = at.to_vec();
        deeper.push(key);
        deeper
    };
    match (sent, held) {
        (Some(Json::Object(sent)), Some(Json::Object(held))) => {
            let keys = sent
                .keys()
                .chain(held.keys().filter(|key| !sent.contains_key(*key)));
            for key in keys {
                explain(
                    &below(Segment::Key(key.clone())),
                    sent.get(key.as_str()),
                    held.get(key.as_str()),
                    found,
                );
            }
        }
        (Some(Json::Array(sent)), Some(Json::Array(held))) if sent.len() == held.len() => {
            for (index, (sent, held)) in sent.iter().zip(held).enumerate() {
                explain(&below(Segment::Index(index)), Some(sent), Some(held), found);
            }
        }
        (Some(sent), None) => found.push(Difference {
            path: path::join(at),
            kind: Kind::Missing,
            expected: Some(shown(&DRIFT, at, sent)),
            observed: None,
        }),
        (None, Some(held)) => found.push(Difference {
            path: path::join(at),
            kind: Kind::Added,
            expected: None,
            observed: Some(shown(&DRIFT, at, held)),
        }),
        (Some(sent), Some(held)) => found.push(Difference {
            path: path::join(at),
            kind: Kind::Changed,
            expected: Some(shown(&DRIFT, at, sent)),
            observed: Some(shown(&DRIFT, at, held)),
        }),
        (None, None) => {}
    }
}

/// The verdict on the rule the tenant holds (`held`, `None` when it has
/// none): [`unchanged`] decides, on the envelope an update would send
/// ([`sent_by_update`]); [`differences`] lists the fields. A rule
/// expected disabled is in sync when it is gone too: a disable creates
/// nothing (deployment-state row 3b, #4695).
pub fn audit_held(request: &AuditRequest, held: Option<&Json>) -> Audit {
    if held.is_none() && request.expect == crate::connector::Expect::Present && request.disabled {
        return Audit {
            found: None,
            state: crate::connector::AuditState::InSync,
            differences: Vec::new(),
            held: None,
        };
    }
    Audit::of(
        request.expect,
        held,
        |held| !sent_by_update(request).is_some_and(|sent| unchanged(held, sent)),
        |held| sent_by_update(request).map_or_else(Vec::new, |sent| differences(held, sent)),
    )
}

impl SentinelOne {
    /// Reads the rule *rule_id* (`GET ?ids=`, one id) as drift does:
    /// [`held_rule`] of the answer. Nothing is written. An id that is not
    /// exactly a rule's is refused before any request, as a deploy refuses it.
    pub async fn get_rule(
        &self,
        cx: TenantContext<'_>,
        rule_id: &str,
    ) -> Result<Option<Json>, AuditError> {
        let id = self::rule_id(rule_id)
            .map_err(|_| AuditError::new(AuditFailure::Refused))?
            .to_string();
        let setup = setup(cx)?;
        let query = url::form_urlencoded::Serializer::new(String::new())
            .append_pair("ids", &id)
            .finish();
        let url = format!("{}{RULES_PATH}?{query}", setup.url);
        let answer = Self::call(cx, &setup, crate::transport::Method::GET, &url, None).await?;
        held_rule(answer.status, answer.json().as_ref(), &id)
    }
}

/// The rules a listing page holds.
const LIST_PAGE: usize = 100;
/// The most pages [`SentinelOne::list_marked`] reads.
const LIST_PAGE_CAP: usize = 100;

/// The scope a deploy writes into (`filter`: the site, else the account):
/// the listing's filter member and the id.
fn scope_of(setup: &Setup) -> (&'static str, &str) {
    match &setup.site_id {
        Some(site) => ("siteIds", site),
        None => ("accountIds", &setup.account_id),
    }
}

/// The URL of one page of the tenant's rules: the scope, `isLegacy=false`, the
/// page size, and the cursor of a page after the first.
fn list_url(setup: &Setup, cursor: Option<&str>) -> String {
    let (member, id) = scope_of(setup);
    let mut query = url::form_urlencoded::Serializer::new(String::new());
    query
        .append_pair(member, id)
        .append_pair("isLegacy", "false")
        .append_pair("limit", &LIST_PAGE.to_string());
    if let Some(cursor) = cursor {
        query.append_pair("cursor", cursor);
    }
    format!("{}{RULES_PATH}?{}", setup.url, query.finish())
}

/// The id of the site or account a listed rule sits in, as text: its
/// `siteId`, else its `accountId`. `None` for a rule in a group, which carries
/// its site's and its account's ids too ([`SCOPES`]): a tenant is a site or an
/// account, so a group's rule is never one deploy wrote (sentinel-one-1.0,
/// "Pull-request staging", #4375). `Err` for an id that is there but can't be
/// read: the rule could be in any scope (#4825).
fn item_scope(item: &Object) -> Result<Option<String>, ()> {
    let held = |key: &str| {
        item.get(key)
            .filter(|value| !value.is_null())
            .map(|value| id_text(value).ok_or(()))
            .transpose()
    };
    // An empty id names no group.
    if held("groupId")?.is_some_and(|group| !group.is_empty()) {
        return Ok(None);
    }
    match held("siteId")? {
        Some(site) => Ok(Some(site)),
        None => held("accountId"),
    }
}

/// A rule of a listing as a [`Marked`]: its id (text, never through `f64`)
/// and the marker UUID its description ends with, as held. `Err` for an item
/// that is not an object, has no readable id, or whose scope or description
/// is there in another type: it could be the rule deploy looks for. A rule that sits in another
/// scope than `scope_id` is never a match, so it is read as carrying no
/// marker: its id alone says the tenant still lists it.
fn marked_item(item: &Json, scope_id: &str) -> Result<Marked, ()> {
    let object = item.as_object().ok_or(())?;
    let id = object.get("id").and_then(id_text).ok_or(())?;
    if item_scope(object)?.as_deref() != Some(scope_id) {
        return Ok(Marked {
            id,
            uuids: Vec::new(),
        });
    }
    let uuids = crate::reply::text_or_none(object.get("description"))
        .map_err(|_| ())?
        .and_then(opentide_compile::marker::description_uuid)
        .map(str::to_owned)
        .into_iter()
        .collect();
    Ok(Marked { id, uuids })
}

/// One page of the listing.
#[derive(Debug, PartialEq)]
struct ListedPage {
    /// Every rule on the page, one of another scope with no marker.
    marked: Vec<Marked>,
    /// The ids of every rule on the page, whatever its scope.
    ids: Vec<String>,
    /// The cursor of the next page: `None` for the last.
    next: Option<String>,
    /// `pagination.totalItems`, when the page gives it as a whole number.
    total: Option<u64>,
}

/// What one page of the listing holds: its rules, the markers only of those
/// of the scope `scope_id`, the ids of every rule on it, the cursor of the next page (`None` for the
/// last: a `null` or missing `nextCursor`) and the total the console counts.
/// `None` when the body is not `{"data": [...]}` with no `errors`, no
/// `pagination` object, a cursor that is neither non-empty text nor `null`,
/// or an item [`marked_item`] can't read.
fn listed_page(body: &Json, scope_id: &str) -> Option<ListedPage> {
    let body = body.as_object()?;
    let items = body.get("data")?.as_array()?;
    if !no_errors(body.get("errors")) {
        return None;
    }
    let pagination = body.get("pagination")?.as_object()?;
    let next = match pagination.get("nextCursor") {
        None | Some(Json::Null) => None,
        Some(Json::Str(text)) if !text.is_empty() => Some(text.clone()),
        Some(_) => return None,
    };
    let total = match pagination.get("totalItems") {
        Some(Json::Int(total)) => u64::try_from(*total).ok(),
        Some(Json::UInt(total)) => Some(*total),
        _ => None,
    };
    let mut marked = Vec::new();
    let mut ids = Vec::new();
    for item in items {
        ids.push(item.get("id").and_then(id_text)?);
        marked.push(marked_item(item, scope_id).ok()?);
    }
    Some(ListedPage {
        marked,
        ids,
        next,
        total,
    })
}

impl SentinelOne {
    /// The rules of the tenant's scope with the opentide marker UUIDs their
    /// descriptions carry (#4233): `GET /web/api/v2.1/cloud-detection/rules`
    /// with the scope (`siteIds`, else `accountIds`), `isLegacy=false` and
    /// `limit=100`, then `cursor=<pagination.nextCursor>` until it is `null`,
    /// at most 100 pages. A rule in another scope than the one the deploy writes
    /// into is listed with no marker. Nothing is written.
    ///
    /// # Errors
    ///
    /// A request that fails, a page answered other than 2xx, a body that is
    /// not `{"data": [...]}`, one with `errors`, an item without a readable
    /// id, a cursor that comes back, a next cursor after 100 pages, or a last
    /// page that leaves the distinct rules read short of the largest
    /// `pagination.totalItems` a page gave.
    pub async fn list_marked(&self, cx: TenantContext<'_>) -> Result<Vec<Marked>, ConnectorError> {
        let tenant = &cx.tenant.label.tenant;
        self.marked_in(cx).await.map_err(|error| match error {
            SentinelOneError::Connector(error) => error,
            SentinelOneError::Unauthorized { .. } => ConnectorError::authentication(
                PLATFORM,
                tenant,
                Some(401),
                format!("SentinelOne refused the listing of the STAR rules on {tenant} (HTTP 401)"),
            ),
            other => ConnectorError::refused(PLATFORM, tenant, None, other.to_string(), None),
        })
    }

    /// [`SentinelOne::list_marked`], a key the console refuses (401) as
    /// [`SentinelOneError::Unauthorized`] with the console's answer, so a
    /// deploy reports it `sentinel_one_unauthorized` as a write's 401 is.
    ///
    /// A rule deleted while the listing pages makes the pages count fewer
    /// rules than the largest `totalItems` read, so the lookup fails rather
    /// than reading the listing as whole: safe, nothing is written.
    async fn marked_in(&self, cx: TenantContext<'_>) -> Result<Vec<Marked>, SentinelOneError> {
        let setup = setup(cx)?;
        let scope_id = scope_of(&setup).1.to_owned();
        let tenant = &cx.tenant.label.tenant;
        let failed = |status: Option<u16>, message: String, detail: Option<String>| {
            SentinelOneError::from(ConnectorError::refused(
                PLATFORM, tenant, status, message, detail,
            ))
        };
        let mut marked = Vec::new();
        let mut census = crate::paging::Census::new();
        let mut cursor: Option<String> = None;
        let mut pages = crate::paging::Pages::new(LIST_PAGE_CAP);
        let mut seen = crate::paging::Seen::new();
        while pages.take() {
            let url = list_url(&setup, cursor.as_deref());
            let answer = Self::call(cx, &setup, crate::transport::Method::GET, &url, None).await?;
            if !(200..300).contains(&answer.status) {
                let text: String = answer.text().chars().take(500).collect();
                let message = format!(
                    "SentinelOne refused the listing of the STAR rules on {tenant} (HTTP {})",
                    answer.status
                );
                if answer.status == 401 {
                    return Err(http_error(&answer));
                }
                return Err(failed(
                    Some(answer.status),
                    message,
                    Some(text).filter(|text| !text.is_empty()),
                ));
            }
            let Some(page) = answer
                .json()
                .as_ref()
                .and_then(|body| listed_page(body, &scope_id))
            else {
                return Err(failed(
                    Some(answer.status),
                    format!(
                        "SentinelOne did not answer the listing of the STAR rules on {tenant} \
                         with a data list"
                    ),
                    answer.not_json_detail(),
                ));
            };
            for id in page.ids {
                census = census.item(Some(id)).0;
            }
            marked.extend(page.marked);
            census = census.total(page.total.unwrap_or(0));
            let Some(next) = page.next else {
                // A listing that ends short of the total the console counts
                // is not the whole scope: a rule it left out could carry the
                // marker (deployment-state, the end of a listing).
                if !census.whole() {
                    return Err(failed(
                        Some(answer.status),
                        format!(
                            "the listing of the STAR rules on {tenant} ended after {} rules of \
                             the {} SentinelOne counts",
                            census.held(),
                            census.expected()
                        ),
                        None,
                    ));
                }
                return Ok(marked);
            };
            let (held, fresh) = seen.first_time(next.clone());
            seen = held;
            if !fresh {
                return Err(failed(
                    Some(answer.status),
                    format!(
                        "SentinelOne repeated the cursor {next:?} in the listing of the STAR \
                         rules on {tenant}"
                    ),
                    None,
                ));
            }
            cursor = Some(next);
        }
        Err(failed(
            None,
            format!(
                "the listing of the STAR rules still had a next cursor after {LIST_PAGE_CAP} \
                 pages on {tenant}"
            ),
            None,
        ))
    }
}

impl crate::connector::Auditor for SentinelOne {
    /// `GET /web/api/v2.1/cloud-detection/rules?ids=` for the one rule, on the
    /// tenant's API token, and the verdict of [`unchanged`]. A rule the read
    /// omits is missing, expected disabled or not.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        Box::pin(async move {
            let held = self.get_rule(cx, &request.rule_id).await?;
            Ok(audit_held(request, held.as_ref()))
        })
    }
}

impl Prober for SentinelOne {
    /// Resolves the console's `url`, `api_token` and `account_id` as a deploy
    /// does, then reads one STAR rule (`GET <url>/web/api/v2.1/cloud-detection/rules?limit=1`).
    /// SentinelOne has no sign-in of its own: the API token is the credential.
    fn probe<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::probing(async move { self.probe(cx).await })
    }
}

impl Deployer for SentinelOne {
    /// The console's `url`, `api_token` and `account_id`: nothing is sent.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move { setup(cx).map(|_| ()) })
    }

    /// A run of deploys to the tenant starts: its marker listing from an
    /// earlier run is forgotten, so this run lists the tenant afresh (an SDK
    /// connection begins again once its tenant state is stale); then
    /// [`Deployer::open`].
    fn begin<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<crate::connector::TenantState, crate::connector::DeployError>> {
        self.marked.invalidate(&cx.tenant.label.tenant);
        Box::pin(async move {
            self.open(cx)
                .await
                .map(|()| crate::connector::TenantState::none())
        })
    }

    /// A request that adopts ([`DeployRequest::adopt`], #4228) looks the rule
    /// up by its opentide marker first, over one listing of the tenant's scope
    /// per tenant per run ([`adopt::deploy`]): the one rule found is updated
    /// (or disabled, or deleted) by its id, which is recorded
    /// ([`RULE_ADOPTED`]); several fail [`RULE_DUPLICATED`]; a listing that
    /// fails fails [`RULE_LOOKUP_FAILED`], or the tenant when it fails the way
    /// that stops it. Nothing is written in either case. A recorded rule the
    /// console answers not found is looked up the same way, by the seam, before
    /// anything is written (row 3b): never created again here.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, crate::connector::DeployError>> {
        Box::pin(async move {
            // An adoption names the rule by its UUID; any other request by its
            // recorded id, its UUID being the request's own
            // ([`DeployRequest::uuid`]): a request that names none is never
            // looked up.
            let uuid = if request.adopt {
                request.rule_id.clone()
            } else {
                request.uuid.clone().unwrap_or_default()
            };
            let tenant = cx.tenant.label.tenant.as_str();
            let forget = |id: &str| self.marked.forget(tenant, id);
            // A recorded rule's marker that is not a UUID names no rule, but the
            // listing still says whether the recorded id is gone.
            let lookup =
                (marker::is_uuid(&uuid) || !request.adopt && request.uuid.is_some()).then(|| {
                    Lookup {
                        marked: &self.marked,
                        tenant,
                        uuid: &uuid,
                        bound: &request.bound_elsewhere,
                    }
                });
            let find = |gone: Option<String>| {
                let lookup = &lookup;
                async move {
                    match lookup {
                        Some(lookup) => lookup.listing(self, cx, gone.as_deref()).await,
                        None => Err(unmarked(request, tenant)),
                    }
                }
            };
            let apply = |target: Target| async {
                let addressed = target.id().map(str::to_owned);
                let sent = self.apply(cx, request, target).await;
                match (&addressed, &sent) {
                    // The rule this run created is found by its marker for
                    // the rest of the run.
                    (None, Ok(Sent::Done(done))) => {
                        if let (Some(id), Some(lookup)) = (&done.remote_id, &lookup) {
                            lookup.created(id);
                        }
                    }
                    // A rule the run deleted is never found again in the run
                    // (a delete then a create of the same rule on one SDK
                    // connection); one answered not found is listed again.
                    (Some(id), Ok(Sent::Gone(_))) => {
                        if lookup.is_none() || !adopt::looks_up_gone(request, id) {
                            self.marked.doubt(tenant, id);
                        }
                    }
                    (Some(id), Ok(Sent::Done(_))) if request.operation == Operation::Delete => {
                        forget(id);
                    }
                    _ => {}
                }
                sent
            };
            adopt::deploy(&CODES, (tenant, request), find, apply).await
        })
    }

    /// A pull request's staging copy, deleted once its ownership is checked
    /// (deployment-state "The ownership check", sentinel-one-1.0 "Pull-request
    /// staging"). An id that is not a STAR rule id exactly as recorded (a
    /// positive whole number in canonical digits: no padding, no leading
    /// zero, no sign) is [`Retired::Left`], with nothing sent. The rule is read by its id
    /// (`GET ?ids=<id>`, [`held_rule`]): one the read does not find is
    /// [`Retired::Gone`]; one outside the tenant's scope (its `siteId`, else
    /// `accountId`; a group's rule is outside) is [`Retired::Left`]; one whose description's last non-empty line is not
    /// the marker `opentide: <uuid>`, compared exactly, is [`Retired::Left`].
    /// Then the delete a deploy makes, read back
    /// ([`SentinelOne::delete_unless_gone`]): a rule the read-back shows gone
    /// is [`Retired::Gone`]. A `displaced` copy ([`StagedDelete::displaced`])
    /// is deleted without the read. A copy deleted or gone leaves the run's
    /// listing, so a later adoption in the run never finds it.
    ///
    /// # Errors
    ///
    /// A read that fails or cannot be read ([`RULE_LOOKUP_FAILED`]: nothing is
    /// deleted) or a delete the console refuses is the rule's failure; refused
    /// credentials (`401`, `403`) or no answer stop the tenant.
    fn retire_staged<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a StagedDelete,
    ) -> BoxFuture<'a, Result<Retired, DeployError>> {
        Box::pin(self.retire(cx, request))
    }

    fn retires_staged(&self) -> bool {
        true
    }
}

impl SentinelOne {
    /// [`Deployer::retire_staged`].
    async fn retire(
        &self,
        cx: TenantContext<'_>,
        request: &StagedDelete,
    ) -> Result<Retired, DeployError> {
        let tenant = cx.tenant.label.tenant.as_str();
        // Only the exact id the caller checked is acted on: an id that is not
        // in canonical form (padded, zero-led, signed) is left, never
        // normalised into another rule's id.
        let text = request.id();
        if rule_id(text).is_err() {
            return Ok(Retired::Left(format!(
                "{text:?} is not a SentinelOne rule id (a whole number, as recorded)"
            )));
        }
        if request.marker_required() {
            let Some(rule) = read_staged(cx, text).await? else {
                self.marked.doubt(tenant, text);
                return Ok(Retired::Gone);
            };
            // A rule of another scope is never this deploy's (sentinel-one-1.0,
            // as adoption reads it).
            let scope = setup(cx).map_err(DeployError::from)?;
            let (_, scope) = scope_of(&scope);
            let held = rule
                .as_object()
                .and_then(|rule| item_scope(rule).ok().flatten());
            if held.as_deref() != Some(scope) {
                return Ok(Retired::Left(format!(
                    "SentinelOne rule {text} is not in the tenant's scope {scope}"
                )));
            }
            let description = rule.get("description").and_then(Json::as_str);
            if !description.is_some_and(|text| marker::description_marks(text, request.uuid())) {
                return Ok(Retired::Left(format!(
                    "SentinelOne rule {text} does not carry the marker \"{}{}\"",
                    marker::DESCRIPTION_MARKER,
                    request.uuid()
                )));
            }
        }
        let permit = match request.permit(&format!("SentinelOne rule {text}"), tenant) {
            Ok(permit) => permit,
            Err(left) => return Ok(left),
        };
        let gone = self
            .delete_unless_gone(cx, permit)
            .await
            .map_err(|error| retire_error(error, tenant))?;
        if gone == Deletion::AlreadyGone {
            self.marked.doubt(tenant, text);
            Ok(Retired::Gone)
        } else {
            self.marked.forget(tenant, text);
            Ok(Retired::Deleted)
        }
    }
}

/// The rule *id* read by its id for a staging retire (`GET ?ids=<id>`,
/// [`held_rule`]): `None` when the console does not hold it.
///
/// # Errors
///
/// [`RULE_LOOKUP_FAILED`], the rule's failure, for a read refused or that
/// cannot be read; the tenant's for refused credentials or no answer.
async fn read_staged(cx: TenantContext<'_>, id: &str) -> Result<Option<Json>, DeployError> {
    let tenant = cx.tenant.label.tenant.as_str();
    let setup = setup(cx).map_err(DeployError::from)?;
    let query = url::form_urlencoded::Serializer::new(String::new())
        .append_pair("ids", id)
        .finish();
    let url = format!("{}{RULES_PATH}?{query}", setup.url);
    let answer = SentinelOne::call(cx, &setup, crate::transport::Method::GET, &url, None)
        .await
        .map_err(DeployError::from)?;
    if matches!(answer.status, 401 | 403) {
        return Err(retire_error(
            SentinelOneError::Unauthorized {
                detail: answer.text(),
            },
            tenant,
        ));
    }
    held_rule(answer.status, answer.json().as_ref(), id).map_err(|error| {
        let failure = DeployFailure::new(
            RULE_LOOKUP_FAILED,
            format!(
                "SentinelOne rule {id} of tenant {tenant:?} could not be read ({}); it is left \
                 for the next run",
                error.reason()
            ),
        )
        .with_field("platform", PLATFORM)
        .with_field("tenant", tenant);
        if error.stops_the_tenant() {
            DeployError::tenant(failure)
        } else {
            DeployError::rule(failure)
        }
    })
}

/// A staging retire's failure: a `403` refuses the credentials, as a `401`
/// does (the tenant's failure); anything else as a deploy has it
/// ([`SentinelOneError::into_deploy`]).
fn retire_error(error: SentinelOneError, tenant: &str) -> DeployError {
    match error {
        SentinelOneError::Unforeseen {
            status: 403,
            context,
        } => SentinelOneError::Unauthorized { detail: context },
        error => error,
    }
    .into_deploy(tenant)
}

/// Why a request whose UUID names no marker is not looked up: an adoption is
/// decided by its marker alone, so it fails [`RULE_LOOKUP_FAILED`] and
/// nothing is written. Never an empty listing, which would say the tenant was
/// read (a recorded rule answered not found is looked for by its id instead).
fn unmarked(request: &DeployRequest, tenant: &str) -> DeployError {
    DeployError::rule(
        DeployFailure::new(
            RULE_LOOKUP_FAILED,
            format!(
                "{:?} is not a UUID, so no marker can name it",
                request.rule_id
            ),
        )
        .with_field("platform", PLATFORM)
        .with_field("tenant", tenant),
    )
}

impl SentinelOne {
    /// *request* sent to *target* (the rule found by its marker, or a create):
    /// the outcome [`Deployer::deploy`] reports. A recorded rule the console
    /// answers not found is [`Sent::Gone`], nothing more written: [`adopt::deploy`]
    /// looks it up by its marker (row 3b), then adopts, creates or reports it
    /// gone.
    async fn apply(
        &self,
        cx: TenantContext<'_>,
        request: &DeployRequest,
        target: Target,
    ) -> Result<Sent, DeployError> {
        // Each kind of the console's refusal keeps its code and status.
        let answer = |error: SentinelOneError| error.into_deploy(&cx.tenant.label.tenant);
        let body = || -> Result<Json, DeployError> {
            serde_json::from_slice(&request.body).map_err(|error| {
                DeployError::from(ConnectorError::Setup {
                    platform: PLATFORM.into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    message: format!("the compiled rule is not JSON: {error}"),
                })
            })
        };
        let mut events = Vec::new();
        let remote_id = match target {
            Target::Create => Some(
                self.create_update_rule(cx, &body()?, None)
                    .await
                    .map_err(answer)?
                    .to_string(),
            ),
            Target::Delete(permit) => {
                let rule = permit.id().to_owned();
                let deletion = self.delete_unless_gone(cx, permit).await.map_err(answer)?;
                if deletion != Deletion::Deleted {
                    if deletion == Deletion::AlreadyGone {
                        events.push(
                            DeployEvent::new(crate::connector::RULE_GONE)
                                .with_field("rule_id", rule),
                        );
                    }
                    return Ok(Sent::Gone(DeployOutcome {
                        id_change: None,
                        sysdig: None,
                        sysdig_beside: None,
                        events,
                        remote_id: None,
                        operation: request.operation,
                        warnings: Vec::new(),
                        released: false,
                    }));
                }
                None
            }
            // A disabled rule is the rule with `status` "Disabled".
            Target::Existing(rule) => {
                let id = rule_id(&rule).map_err(answer)?;
                match self.create_update_rule(cx, &body()?, Some(id)).await {
                    Ok(done) => Some(done.to_string()),
                    // A request that names no rule UUID (the SDK's) is never
                    // looked up: the console's refusal stands, as before.
                    Err(error @ SentinelOneError::NotFound { .. })
                        if !request.adopt && request.uuid.is_none() =>
                    {
                        return Err(answer(error));
                    }
                    Err(SentinelOneError::NotFound { .. }) => {
                        // Nothing written: the seam fails with the request's
                        // recreate refusal, or looks the rule up. With nothing
                        // found, it fails a disable `external_id_missing`,
                        // which forgets the binding.
                        return Ok(Sent::Gone(DeployOutcome::new(None, request.operation)));
                    }
                    Err(error) => return Err(answer(error)),
                }
            }
        };
        Ok(Sent::Done(DeployOutcome {
            id_change: None,
            sysdig: None,
            sysdig_beside: None,
            events,
            remote_id,
            operation: request.operation,
            warnings: Vec::new(),
            released: false,
        }))
    }
}

impl QueryRunner for SentinelOne {
    /// A PowerQuery over the request's window, polled until it finishes.
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(async move { SentinelOne::run(self, cx, request).await })
    }
}

impl LiveValidator for SentinelOne {
    /// The runner's check: one row over the request's window.
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(async move {
            let result = self.check(cx, request).await?;
            Ok(LiveCheck {
                result: Some(result),
                errors: Vec::new(),
                warnings: Vec::new(),
            })
        })
    }
}

impl Platform for SentinelOne {
    /// Deploy looks a rule up by its opentide marker (#4228), as the
    /// registry row says.
    fn adopts_by_marker(&self) -> bool {
        true
    }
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
        Some(&crate::backtest::sentinel_one::BACKTEST)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::answer::{TEST_BEARER, answer_to_bearer};

    fn json(text: &str) -> Json {
        Json::parse(text).unwrap()
    }

    /// Only a 2xx that does not list the rule confirms it gone (#3849): the
    /// status bounds, the rule held (with its status, when it has one as
    /// text), an envelope that cannot be read.
    #[test]
    fn a_rule_is_confirmed_gone_only_by_a_2xx_that_does_not_list_it() {
        let empty = json(r#"{"data":[],"pagination":{"nextCursor":null}}"#);
        assert_eq!(confirms_gone(200, Some(&empty), "7"), Ok(()));
        assert_eq!(confirms_gone(299, Some(&empty), "7"), Ok(()));
        assert_eq!(
            confirms_gone(200, Some(&json(r#"{"data":[{"id":"70"}]}"#)), "7"),
            Ok(())
        );
        for status in [199, 300, 404] {
            assert_eq!(
                confirms_gone(status, Some(&empty), "7"),
                Err(NotGone::Unread(format!(
                    "reading the rule back answered HTTP {status}, which does not show it gone"
                )))
            );
        }
        assert_eq!(
            confirms_gone(200, Some(&json(r#"{"data":[{"id":7}]}"#)), "7"),
            Err(NotGone::Held(None))
        );
        assert_eq!(
            confirms_gone(
                200,
                Some(&json(r#"{"data":[{"id":7,"status":"Disabled"}]}"#)),
                "7"
            ),
            Err(NotGone::Held(Some("Disabled".to_owned())))
        );
        assert_eq!(
            confirms_gone(200, Some(&json(r#"{"data":[{"id":7,"status":1}]}"#)), "7"),
            Err(NotGone::Held(None))
        );
        let unreadable = Err(NotGone::Unread(
            "reading the rule back answered HTTP 200 without a readable list of rules".into(),
        ));
        assert_eq!(confirms_gone(200, None, "7"), unreadable);
        assert_eq!(
            confirms_gone(200, Some(&json(r#"{"data":[],"errors":["x"]}"#)), "7"),
            unreadable
        );
    }

    /// What a read that does not confirm a rule gone says.
    #[test]
    fn a_read_that_does_not_confirm_gone_says_what_it_showed() {
        assert_eq!(
            NotGone::Held(Some("Active".into())).to_string(),
            "the console still lists the rule (Active)"
        );
        assert_eq!(
            NotGone::Held(None).to_string(),
            "the console still lists the rule"
        );
        assert_eq!(NotGone::Unread("x y".into()).to_string(), "x y");
    }

    /// A read error's detail gets what the read showed; the kinds without a
    /// detail are as they were.
    #[test]
    fn a_read_after_a_delete_is_told_after_the_consoles_answer() {
        let shown = "the console still lists the rule";
        let detail = |error: SentinelOneError| error.with_read(shown).to_string();
        assert_eq!(
            detail(SentinelOneError::Invalid { detail: "x".into() }),
            "SentinelOne refused the rule (HTTP 400): x; the console still lists the rule"
        );
        assert!(
            detail(SentinelOneError::NotFound { detail: "y".into() })
                .starts_with("SentinelOne has no such rule (HTTP 404): y; the console still")
        );
        assert_eq!(
            detail(SentinelOneError::Unforeseen {
                status: 200,
                context: "z".into()
            }),
            "Unforeseen error with code [200]: z; the console still lists the rule"
        );
        assert_eq!(
            detail(SentinelOneError::BadId("q".into())),
            "deployment id \"q\" is not a number"
        );
    }

    /// A float is a whole number held exactly only below 2^53: the last
    /// float under it is, 2^53 itself (which 2^53 + 1 rounds to) is not.
    #[test]
    fn a_float_is_whole_only_below_two_to_the_53() {
        assert_eq!(
            whole(&Json::Float(9_007_199_254_740_991.0)),
            Some(9_007_199_254_740_991)
        );
        assert_eq!(whole(&Json::Float(9_007_199_254_740_992.0)), None);
        assert_eq!(whole(&Json::Float(-9_007_199_254_740_992.0)), None);
        assert_eq!(whole(&Json::Float(-3.0)), Some(-3));
        assert_eq!(whole(&Json::Float(0.5)), None);
        assert_eq!(whole(&Json::Float(f64::INFINITY)), None);
        assert!(!same_value(
            &Json::Float(9_007_199_254_740_992.0),
            &Json::Int(9_007_199_254_740_992)
        ));
        assert!(same_value(
            &Json::Float(9_007_199_254_740_991.0),
            &Json::Int(9_007_199_254_740_991)
        ));
    }

    /// What a deploy of a correlation rule to a site sends.
    const SENT: &str = r#"{"data":{"expirationMode":"Temporary","name":"N","description":"D",
        "queryType":"correlation","severity":"High","status":"Active","networkQuarantine":false,
        "treatAsThreat":"Malicious","queryLang":"2.0","expiration":"2027-01-01T00:00:00.000000Z",
        "coolOffSettings":{"renotifyMinutes":30},
        "correlationParams":{"entity":"host","matchInOrder":true,"timeWindow":{"windowMinutes":60},
        "subQueries":[{"matchesRequired":1,"subQuery":"a"},{"matchesRequired":2,"subQuery":"b"}]}},
        "filter":{"siteIds":["77"]}}"#;

    /// The same rule as the tenant holds it, with what SentinelOne adds.
    const HELD: &str = r#"{"id":"1900000000000000001","createdAt":"2026-01-01T00:00:00Z",
        "updatedAt":"2026-01-02T00:00:00Z","creator":"x","creatorId":"5","lastAlertTime":null,
        "generatedAlerts":3,"scope":"site","accountId":"1","accountName":"A","siteId":"77",
        "siteName":"S","groupId":null,"expirationMode":"Temporary","name":"N","description":"D",
        "queryType":"correlation","severity":"High","status":"Active","networkQuarantine":false,
        "treatAsThreat":"Malicious","queryLang":"2.0","expiration":"2027-01-01T00:00:00.000000Z",
        "s1ql":null,"coolOffSettings":{"renotifyMinutes":30},
        "correlationParams":{"entity":"host","matchInOrder":true,"timeWindow":{"windowMinutes":60},
        "subQueries":[{"matchesRequired":1,"subQuery":"a"},{"matchesRequired":2,"subQuery":"b"}]}}"#;

    fn held_with(edit: impl FnOnce(&mut Object)) -> Json {
        let mut held = json(HELD);
        edit(held.as_object_mut().unwrap());
        held
    }

    fn sent_with(edit: impl FnOnce(&mut Object)) -> Json {
        let mut sent = json(SENT);
        edit(sent.get_mut("data").unwrap().as_object_mut().unwrap());
        sent
    }

    #[test]
    fn a_rule_as_sent_is_unchanged() {
        assert!(unchanged(&json(HELD), &json(SENT)));
    }

    /// Each writable member, flipped on the tenant's side and removed from it,
    /// and removed from the sent side where the tenant holds it.
    #[test]
    fn every_writable_member_counts_flipped_or_removed() {
        let flipped = [
            ("name", json(r#""other""#)),
            ("description", json(r#""other""#)),
            ("severity", json(r#""Low""#)),
            ("status", json(r#""Disabled""#)),
            ("queryType", json(r#""events""#)),
            ("queryLang", json(r#""1.0""#)),
            ("expirationMode", json(r#""Permanent""#)),
            ("expiration", json(r#""2027-01-01T00:00:00Z""#)),
            ("networkQuarantine", json("true")),
            ("treatAsThreat", json(r#""Suspicious""#)),
            ("coolOffSettings", json(r#"{"renotifyMinutes":31}"#)),
            ("correlationParams", json(r#"{"entity":"user"}"#)),
        ];
        for (key, value) in flipped {
            assert!(
                !unchanged(
                    &held_with(|h| _ = h.put(key.into(), value.clone())),
                    &json(SENT)
                ),
                "{key} flipped"
            );
            assert!(
                !unchanged(&held_with(|h| _ = h.take(key)), &json(SENT)),
                "{key} removed from the tenant's rule"
            );
            assert!(
                !unchanged(&json(HELD), &sent_with(|d| _ = d.take(key))),
                "{key} removed from the sent body"
            );
        }
        // `s1ql` is on neither side of the correlation rule: held or sent, it differs.
        assert!(!unchanged(
            &held_with(|h| _ = h.put("s1ql".into(), json(r#""q""#))),
            &json(SENT)
        ));
        assert!(!unchanged(
            &json(HELD),
            &sent_with(|d| _ = d.put("s1ql".into(), json(r#""q""#)))
        ));
        assert!(unchanged(&held_with(|h| _ = h.take("s1ql")), &json(SENT)));
    }

    #[test]
    fn nested_members_and_their_order_count() {
        let sub = |edit: &str| {
            held_with(|h| {
                let text = HELD.replace(r#""subQuery":"b""#, edit);
                *h = json(&text).as_object().unwrap().clone();
            })
        };
        assert!(!unchanged(&sub(r#""subQuery":"c""#), &json(SENT)));
        let swapped = HELD.replace(
            r#"{"matchesRequired":1,"subQuery":"a"},{"matchesRequired":2,"subQuery":"b"}"#,
            r#"{"matchesRequired":2,"subQuery":"b"},{"matchesRequired":1,"subQuery":"a"}"#,
        );
        assert!(!unchanged(&json(&swapped), &json(SENT)));
        // Member order is not a difference; a member the tenant adds in an object is.
        let reordered = r#"{"renotifyMinutes":30}"#;
        assert!(unchanged(
            &held_with(|h| _ = h.put("coolOffSettings".into(), json(reordered))),
            &json(SENT)
        ));
        assert!(!unchanged(
            &held_with(|h| _ = h.put(
                "coolOffSettings".into(),
                json(r#"{"renotifyMinutes":30,"x":1}"#)
            )),
            &json(SENT)
        ));
        let nulled = r#"{"renotifyMinutes":30,"x":null}"#;
        assert!(unchanged(
            &held_with(|h| _ = h.put("coolOffSettings".into(), json(nulled))),
            &json(SENT)
        ));
    }

    #[test]
    fn a_writable_member_the_body_omits_is_a_difference() {
        let sent = sent_with(|d| {
            _ = d.take("coolOffSettings");
            _ = d.take("expiration");
        });
        assert!(!unchanged(&json(HELD), &sent));
        let held = held_with(|h| {
            _ = h.take("coolOffSettings");
            _ = h.take("expiration");
        });
        assert!(unchanged(&held, &sent));
        // `null` is as missing as a missing member.
        let nulls = held_with(|h| {
            _ = h.put("coolOffSettings".into(), Json::Null);
            _ = h.put("expiration".into(), Json::Null);
        });
        assert!(unchanged(&nulls, &sent));
    }

    #[test]
    fn numbers_compare_by_value_never_through_f64() {
        let cool = |held: &str, sent: &str| {
            unchanged(
                &held_with(|h| _ = h.put("coolOffSettings".into(), json(held))),
                &sent_with(|d| _ = d.put("coolOffSettings".into(), json(sent))),
            )
        };
        assert!(cool(
            r#"{"renotifyMinutes":30.0}"#,
            r#"{"renotifyMinutes":30}"#
        ));
        assert!(cool(
            r#"{"renotifyMinutes":3e1}"#,
            r#"{"renotifyMinutes":30}"#
        ));
        assert!(!cool(
            r#"{"renotifyMinutes":30.5}"#,
            r#"{"renotifyMinutes":30}"#
        ));
        // 2^53 + 1 is not 2^53 as an f64, and not as an integer.
        assert!(!cool(
            r#"{"n":9007199254740993}"#,
            r#"{"n":9007199254740992}"#
        ));
        assert!(!cool(
            r#"{"n":9007199254740992.0}"#,
            r#"{"n":9007199254740993}"#
        ));
        assert!(cool(
            r#"{"n":1900000000000000001}"#,
            r#"{"n":1900000000000000001}"#
        ));
        assert!(!cool(
            r#"{"n":1900000000000000001}"#,
            r#"{"n":1900000000000000002}"#
        ));
        assert!(!cool(
            r#"{"n":1900000000000000000}"#,
            r#"{"n":1900000000000000000.0}"#
        ));
        // Above i64::MAX.
        assert!(cool(
            r#"{"n":18446744073709551615}"#,
            r#"{"n":18446744073709551615}"#
        ));
        assert!(!cool(
            r#"{"n":18446744073709551615}"#,
            r#"{"n":18446744073709551614}"#
        ));
        // A string is not the number it spells; a bool is not 1.
        assert!(!cool(r#"{"n":"30"}"#, r#"{"n":30}"#));
        assert!(!cool(r#"{"n":true}"#, r#"{"n":1}"#));
        // A scope id is text or a whole number, compared exactly.
        let sent = json(r#"{"data":{},"filter":{"siteIds":[1900000000000000001]}}"#);
        let held = |id: &str| json(&format!(r#"{{"siteId":{id}}}"#));
        assert!(unchanged(&held("1900000000000000001"), &sent));
        assert!(unchanged(&held(r#""1900000000000000001""#), &sent));
        assert!(!unchanged(&held("1900000000000000002"), &sent));
        assert!(!unchanged(&held("1.9e18"), &sent));
    }

    #[test]
    fn what_sentinelone_writes_itself_is_not_compared() {
        for (key, value) in [
            ("id", r#""2""#),
            ("createdAt", r#""2020""#),
            ("updatedAt", r#""2021""#),
            ("creator", r#""someone""#),
            ("creatorId", r#""9""#),
            ("lastAlertTime", r#""2022""#),
            ("generatedAlerts", "99"),
            ("scope", r#""group""#),
            ("accountName", r#""Z""#),
            ("siteName", r#""Z""#),
            ("groupName", r#""Z""#),
            ("accountId", r#""999""#),
        ] {
            let held = held_with(|h| _ = h.put(key.into(), json(value)));
            assert!(unchanged(&held, &json(SENT)), "{key}");
        }
    }

    #[test]
    fn a_member_the_model_does_not_know_is_a_difference_unless_null() {
        // The singular spelling of the cool-off is no member (#3599): a tenant
        // that holds it, beside the written plural, is a difference.
        let singular =
            held_with(|h| _ = h.put("coolOffSetting".into(), json(r#"{"renotifyMinutes":30}"#)));
        assert!(!unchanged(&singular, &json(SENT)));
        let extra = held_with(|h| _ = h.put("somethingNew".into(), json("1")));
        assert!(!unchanged(&extra, &json(SENT)));
        let null = held_with(|h| _ = h.put("somethingNew".into(), Json::Null));
        assert!(unchanged(&null, &json(SENT)));
    }

    #[test]
    fn the_scope_is_the_filters() {
        let with_filter = |filter: &str| {
            let mut sent = json(SENT);
            sent.as_object_mut()
                .unwrap()
                .put("filter".into(), json(filter));
            sent
        };
        // A site-scoped rule written to its site: its account is its parent.
        assert!(unchanged(
            &json(HELD),
            &with_filter(r#"{"siteIds":["77"]}"#)
        ));
        assert!(unchanged(
            &json(HELD),
            &with_filter(r#"{"siteIds":[77],"accountIds":null}"#)
        ));
        assert!(!unchanged(
            &json(HELD),
            &with_filter(r#"{"siteIds":["78"]}"#)
        ));
        // A site's rule is not an account's rule, though the account matches.
        assert!(!unchanged(
            &json(HELD),
            &with_filter(r#"{"accountIds":["1"]}"#)
        ));
        let account = held_with(|h| _ = h.put("siteId".into(), Json::Null));
        assert!(unchanged(&account, &with_filter(r#"{"accountIds":["1"]}"#)));
        assert!(!unchanged(
            &account,
            &with_filter(r#"{"accountIds":["2"]}"#)
        ));
        assert!(!unchanged(&account, &with_filter(r#"{"siteIds":["77"]}"#)));
        let group = held_with(|h| _ = h.put("groupId".into(), json(r#""5""#)));
        assert!(!unchanged(&group, &with_filter(r#"{"siteIds":["77"]}"#)));
        assert!(unchanged(&group, &with_filter(r#"{"groupIds":["5"]}"#)));
        assert!(!unchanged(&group, &with_filter(r#"{"groupIds":["6"]}"#)));
        // The held rule carries no id of the named scope.
        assert!(!unchanged(
            &held_with(|h| _ = h.take("siteId")),
            &json(SENT)
        ));
        // No scope, two scopes, two ids, no id, a filter member that is not a scope.
        assert!(!unchanged(&json(HELD), &with_filter("{}")));
        assert!(!unchanged(
            &json(HELD),
            &with_filter(r#"{"siteIds":["77"],"accountIds":["1"]}"#)
        ));
        assert!(!unchanged(
            &json(HELD),
            &with_filter(r#"{"siteIds":["77","78"]}"#)
        ));
        assert!(!unchanged(&json(HELD), &with_filter(r#"{"siteIds":[]}"#)));
        assert!(!unchanged(
            &json(HELD),
            &with_filter(r#"{"siteIds":[true]}"#)
        ));
        assert!(!unchanged(&json(HELD), &with_filter(r#"{"siteIds":"77"}"#)));
        assert!(!unchanged(
            &json(HELD),
            &with_filter(r#"{"siteIds":["77"],"tagFilterIds":["1"]}"#)
        ));
        assert!(unchanged(
            &json(HELD),
            &with_filter(r#"{"siteIds":["77"],"tagFilterIds":null}"#)
        ));
    }

    #[test]
    fn anything_that_is_not_the_expected_shape_is_changed() {
        let sent = json(SENT);
        let held = json(HELD);
        for other in [
            json("null"),
            json("[]"),
            json(r#""x""#),
            json("1"),
            json("{}"),
        ] {
            assert!(!unchanged(&other, &sent), "held {other:?}");
            assert!(!unchanged(&held, &other), "sent {other:?}");
            assert!(!unchanged(&other, &other), "both {other:?}");
        }
        for (data, filter) in [
            (r#"[]"#, r#"{"siteIds":["77"]}"#),
            (r#"{}"#, r#"[]"#),
            (r#"null"#, r#"{"siteIds":["77"]}"#),
        ] {
            let envelope = json(&format!(r#"{{"data":{data},"filter":{filter}}}"#));
            assert!(!unchanged(&held, &envelope), "{data} {filter}");
        }
        // No `filter` at all, and no `data` at all.
        assert!(!unchanged(&held, &sent_without("filter")));
        assert!(!unchanged(&held, &sent_without("data")));
    }

    fn sent_without(key: &str) -> Json {
        let mut sent = json(SENT);
        sent.as_object_mut().unwrap().take(key);
        sent
    }

    fn held_of(status: u16, text: &str) -> Result<Option<Json>, AuditError> {
        held_rule(status, Some(&json(text)), "1900000000000000001")
    }

    #[test]
    fn held_rule_reads_only_the_item_of_the_id_as_text() {
        let one = held_of(200, r#"{"data":[{"id":"1900000000000000001","name":"a"}]}"#);
        assert_eq!(one.unwrap().unwrap().get("name"), Some(&"a".into()));
        // The id as a number is the same id; a neighbour is not (as a float it would be).
        let number = held_of(200, r#"{"data":[{"id":1900000000000000001}]}"#);
        assert!(number.unwrap().is_some());
        let neighbour = held_of(200, r#"{"data":[{"id":1900000000000000002}]}"#);
        assert_eq!(neighbour.unwrap(), None);
        assert_eq!(held_of(200, r#"{"data":[]}"#).unwrap(), None);
        for clean in ["null", "[]"] {
            let text = format!(r#"{{"data":[],"errors":{clean}}}"#);
            assert_eq!(held_of(200, &text).unwrap(), None, "{text}");
        }
        // Not the envelope, an item without a readable id, two items for one id,
        // an omitted id with an error or a next page: unreadable, never a pass.
        for text in [
            "[]",
            r#"{"errors":[]}"#,
            r#"{"data":{"id":"1900000000000000001"}}"#,
            r#"{"data":["x"]}"#,
            r#"{"data":[{"name":"no id"}]}"#,
            r#"{"data":[{"id":1.9e18}]}"#,
            r#"{"data":[{"id":"1900000000000000001"},{"id":1900000000000000001}]}"#,
            r#"{"data":[],"errors":[{"detail":"denied"}]}"#,
            r#"{"data":[{"id":"1900000000000000001"}],"errors":[{"detail":"x"}]}"#,
            // An error in any form, not only a list of them.
            r#"{"data":[],"errors":{"detail":"denied"}}"#,
            r#"{"data":[],"errors":{}}"#,
            r#"{"data":[],"errors":"denied"}"#,
            r#"{"data":[{"id":"1900000000000000001"}],"errors":{"detail":"x"}}"#,
            r#"{"data":[],"pagination":{"nextCursor":"abc"}}"#,
        ] {
            let error = held_of(200, text).unwrap_err();
            assert_eq!(error.class, AuditFailure::Unreadable, "{text}");
        }
        assert_eq!(
            held_rule(200, None, "1").unwrap_err().class,
            AuditFailure::Unreadable
        );
    }

    #[test]
    fn held_rule_404_is_missing_only_when_it_names_the_rule() {
        let named = r#"{"errors":[{"detail":"rule 1900000000000000001 not found"}]}"#;
        assert_eq!(held_of(404, named).unwrap(), None);
        let titled = r#"{"errors":[{"title":"1900000000000000001"}]}"#;
        assert_eq!(held_of(404, titled).unwrap(), None);
        for text in [
            r#"{"errors":[{"detail":"rule 19000000000000000012 not found"}]}"#,
            r#"{"errors":[{"detail":"rule 11900000000000000001 not found"}]}"#,
            r#"{"errors":[]}"#,
            r#"{"errors":[{"code":404}]}"#,
        ] {
            assert_eq!(
                held_of(404, text).unwrap_err().class,
                AuditFailure::Route,
                "{text}"
            );
        }
        assert_eq!(
            held_rule(404, None, "1").unwrap_err().class,
            AuditFailure::Route
        );
        let status = |status| held_rule(status, None, "1").unwrap_err();
        assert_eq!(status(401).class, AuditFailure::Authentication);
        assert_eq!(status(403).class, AuditFailure::Authentication);
        assert_eq!(status(429).class, AuditFailure::Unavailable);
        assert_eq!(status(503).class, AuditFailure::Unavailable);
    }

    fn audit_request(body: &str, expect: crate::connector::Expect, disabled: bool) -> AuditRequest {
        AuditRequest {
            uuid: None,
            rule_id: "1900000000000000001".into(),
            expect,
            disabled,
            body: json(body),
            compiled: None,
        }
    }

    #[test]
    fn an_uninterpretable_expectation_is_drifted_never_in_sync() {
        use crate::connector::{AuditState, Expect};
        let held = json(HELD);
        let present = AuditRequest {
            uuid: None,
            rule_id: "1900000000000000001".into(),
            expect: Expect::Present,
            disabled: false,
            body: json(SENT),
            compiled: None,
        };
        assert_eq!(audit_held(&present, Some(&held)).state, AuditState::InSync);
        // No envelope, a filter naming no (or two) scopes, a disablement that is
        // not `Disabled`: no expectation, so changed with nothing to list.
        let two = SENT.replace(
            r#""siteIds":["77"]"#,
            r#""siteIds":["77"],"accountIds":["1"]"#,
        );
        for body in ["null", "[]", r#"{"data":{}}"#, &two] {
            let audited = audit_held(&audit_request(body, Expect::Present, false), Some(&held));
            assert_eq!(audited.state, AuditState::Drifted, "{body}");
            assert!(audited.differences.is_empty(), "{body}");
        }
        let disabled = audit_request(SENT, Expect::Present, true);
        assert_eq!(
            audit_held(&disabled, Some(&held)).state,
            AuditState::Drifted
        );
        // A rule that is gone is missing, or in sync when expected disabled (a
        // disable creates nothing, #4695); expected gone and absent is in
        // sync, expected gone and held is lingering.
        for (disabled, state) in [(false, AuditState::Missing), (true, AuditState::InSync)] {
            let absent = audit_request(SENT, Expect::Present, disabled);
            assert_eq!(audit_held(&absent, None).state, state);
        }
        let gone = audit_request("null", Expect::Absent, false);
        assert_eq!(audit_held(&gone, None).state, AuditState::InSync);
        assert_eq!(audit_held(&gone, Some(&held)).state, AuditState::Lingering);
    }

    #[test]
    fn differences_agree_with_unchanged_on_a_cool_off_held_under_the_singular_name() {
        // #3599: `coolOffSettings` is the member; if a tenant holds the value
        // under `coolOffSetting`, the written plural is gone and the singular
        // is a member nobody sent.
        let held = held_with(|held| {
            let cool = held.shift_remove("coolOffSettings").unwrap();
            held.insert("coolOffSetting".into(), cool);
        });
        assert!(!unchanged(&held, &json(SENT)));
        let paths: Vec<_> = differences(&held, &json(SENT))
            .into_iter()
            .map(|difference| (difference.path, difference.kind))
            .collect();
        assert_eq!(
            paths,
            [
                ("coolOffSettings".to_owned(), Kind::Missing),
                ("coolOffSetting".to_owned(), Kind::Added),
            ]
        );
    }

    #[test]
    fn a_validate_400_gives_the_detail_and_never_the_bearer() {
        let detail = |body: &str| refusal_detail(&answer_to_bearer(body));
        assert_eq!(
            detail(&format!(
                r#"{{"errors":[{{"detail":"bad {TEST_BEARER}"}}]}}"#
            )),
            "bad ***"
        );
        assert_eq!(
            detail(&format!(r#"{{"errors":[],"note":"{TEST_BEARER}"}}"#)),
            r#"{"errors":[],"note":"***"}"#
        );
    }

    #[test]
    fn a_refused_powerquery_does_not_quote_the_bearer() {
        let mut answer = answer_to_bearer(&format!(
            r#"{{"errors":[{{"detail":"bad {TEST_BEARER}","title":"t"}}]}}"#
        ));
        let refused = |answer: &Answer| match data(answer, "t").err().unwrap() {
            ConnectorError::Refused { detail, .. } => detail.unwrap(),
            other => panic!("{other:?}"),
        };
        assert_eq!(refused(&answer), "bad ***");
        // A finished-with-failure answer copies `responseError`; rows stay as sent.
        answer.status = 200;
        answer.body = format!(
            r#"{{"data":{{"status":"FAILED","responseError":"no {TEST_BEARER}","data":[["{TEST_BEARER}"]]}}}}"#
        )
        .into_bytes();
        let data = data(&answer, "t").unwrap();
        let ConnectorError::Refused { detail, .. } = finished(&data, "t").unwrap_err() else {
            panic!("a failed query is a refusal");
        };
        assert_eq!(detail.as_deref(), Some("no ***"));
        let rows = rows_of(&data, &["c".to_owned()]);
        assert_eq!(rows[0].get("c").and_then(Json::as_str), Some(TEST_BEARER));
    }

    /// An answer with `body`, status `status`.
    fn answered(status: u16, body: &str) -> Answer {
        let mut answer = answer_to_bearer(body);
        answer.status = status;
        answer
    }

    /// The id the rules API names, whatever it wrote: an integer, or the text
    /// of one; nothing else.
    #[test]
    fn a_created_rules_id_is_an_integer_or_its_text() {
        let id = |body: &str| created_id(&answered(200, body));
        assert_eq!(id(r#"{"data":{"id":"12"}}"#), Some(12));
        assert_eq!(id(r#"{"data":{"id":" 12 "}}"#), Some(12));
        assert_eq!(id(r#"{"data":{"id":12}}"#), Some(12));
        for body in [
            r#"{"data":{"id":1.5}}"#,
            r#"{"data":{"id":true}}"#,
            r#"{"data":{"id":null}}"#,
            r#"{"data":{"id":"x"}}"#,
            r#"{"data":{"id":[1]}}"#,
            r#"{"data":{}}"#,
            r#"{"data":"x"}"#,
            r#"{"data":[1]}"#,
            "{}",
            "[1]",
            "no json",
        ] {
            assert_eq!(id(body), None, "{body}");
        }
    }

    /// The `detail` of a 400's first error as text, else the whole body.
    #[test]
    fn a_400s_detail_is_the_first_errors_or_the_body() {
        let detail = |body: &str| refusal_detail(&answered(400, body));
        assert_eq!(detail(r#"{"errors":[{"detail":"d"},{"detail":"e"}]}"#), "d");
        assert_eq!(detail(r#"{"errors":[{"detail":5}]}"#), "5");
        assert_eq!(detail(r#"{"errors":[{"detail":null}]}"#), "null");
        assert_eq!(detail(r#"{"errors":[{"detail":""}]}"#), "");
        for body in [
            r#"{"errors":[{}]}"#,
            r#"{"errors":["x"]}"#,
            r#"{"errors":{"detail":"d"}}"#,
            r#"{"errors":[]}"#,
            r#"{"errors":null}"#,
            r#"{"b":1,"a":2}"#,
            "[1]",
        ] {
            assert_eq!(detail(body), body, "{body}");
        }
        assert_eq!(detail("no json"), "null");
    }

    /// What a PowerQuery answer comes to: the refusal it is, or what the
    /// query reads of its `data`.
    fn summary(status: u16, body: &str) -> String {
        let answer = answered(status, body);
        match data(&answer, "t") {
            Err(ConnectorError::Refused {
                message, detail, ..
            }) => format!("refused: {message} / {detail:?}"),
            Err(ConnectorError::Authentication { message, .. }) => {
                format!("authentication: {message}")
            }
            Err(other) => format!("other: {other}"),
            Ok(data) => {
                let names = names_of(&data);
                format!(
                    "finished={:?} id={:?} names={names:?} rows={} warnings={:?}",
                    finished(&data, "t").map_err(|error| error.to_string()),
                    query_id_of(&data),
                    Json::Array(
                        rows_of(&data, &names)
                            .into_iter()
                            .map(Json::Object)
                            .collect()
                    )
                    .to_compact(),
                    warnings_of(&data),
                )
            }
        }
    }

    #[test]
    fn a_powerquery_answer_reads_its_data_and_ignores_the_rest() {
        assert_eq!(
            summary(
                200,
                r#"{"data":{"status":"finished","queryId":"q1","columns":[{"name":"a"},{"title":"b"},{"name":"","title":"c"},{},"d",7,{"name":5}],"data":[[1,2,3,4,5,6,7,8],"x",[9]],"recommendations":["r",null,"",{"k":1},0]}}"#
            ),
            r#"finished=Ok(true) id=Some("q1") names=["a", "b", "c", "", "d", "7", "5"] rows=[{"a":1,"b":2,"c":3,"":4,"d":5,"7":6,"5":7},{"a":9}] warnings=["r", "{\"k\":1}", "0"]"#
        );
        // A running query: its id as text, the status in any case and type.
        assert_eq!(
            summary(200, r#"{"data":{"status":"RUNNING","queryId":55}}"#),
            r#"finished=Ok(false) id=Some("55") names=[] rows=[] warnings=[]"#
        );
        assert_eq!(
            summary(200, r#"{"data":{"queryId":"","status":null}}"#),
            r#"finished=Ok(false) id=None names=[] rows=[] warnings=[]"#
        );
        // Data of the wrong type is data that is not there.
        for body in [
            r#"{"data":{"columns":"x","data":"x","recommendations":"x","queryId":null}}"#,
            r#"{"data":[]}"#,
            r#"{"data":"x"}"#,
            r#"{"data":null}"#,
            r#"{"other":1}"#,
            "{}",
            "[1]",
            "7",
        ] {
            assert_eq!(
                summary(200, body),
                "finished=Ok(false) id=None names=[] rows=[] warnings=[]",
                "{body}"
            );
        }
        assert!(summary(200, "<html>").starts_with("other: SentinelOne did not answer"));
    }

    #[test]
    fn a_failed_powerquery_is_a_refusal_with_its_error() {
        for (data, ended, detail) in [
            (
                r#""status":"FAILED","responseError":"bad""#,
                "failed",
                Some("bad"),
            ),
            (
                r#""status":"failed_client","error":{"a":1}"#,
                "failed_client",
                Some(r#"{"a":1}"#),
            ),
            (
                r#""status":"TIMED_OUT","responseError":"","error":"e""#,
                "timed_out",
                Some("e"),
            ),
            (r#""status":"CANCELLED""#, "cancelled", None),
            (
                r#""status":"CANCELLED","responseError":null,"error":[]"#,
                "cancelled",
                None,
            ),
        ] {
            let body = format!(r#"{{"data":{{{data}}}}}"#);
            let read = self::data(&answered(200, &body), "t").unwrap();
            let Err(ConnectorError::Refused {
                message,
                detail: said,
                ..
            }) = finished(&read, "t")
            else {
                panic!("{body}: a failed query is a refusal");
            };
            assert_eq!(message, format!("the PowerQuery ended {ended}"), "{body}");
            assert_eq!(said.as_deref(), detail, "{body}");
        }
    }

    /// A refusal's detail: the first error's `detail`, else its `title`, else
    /// the answer's first 500 characters; a 401 is the tenant's.
    #[test]
    fn a_refused_powerquery_says_what_the_console_said() {
        let refused = |status: u16, body: &str| summary(status, body);
        assert_eq!(
            refused(400, r#"{"errors":[{"detail":"d","title":"t"}]}"#),
            r#"refused: SentinelOne refused the PowerQuery on t (HTTP 400) / Some("d")"#
        );
        assert_eq!(
            refused(400, r#"{"errors":[{"detail":"","title":"t"}]}"#),
            r#"refused: SentinelOne refused the PowerQuery on t (HTTP 400) / Some("t")"#
        );
        assert_eq!(
            refused(400, r#"{"errors":[{"detail":5}]}"#),
            r#"refused: SentinelOne refused the PowerQuery on t (HTTP 400) / Some("5")"#
        );
        for body in [
            r#"{"errors":["x"]}"#,
            r#"{"errors":[{}]}"#,
            r#"{"errors":[{"detail":null,"title":""}]}"#,
            r#"{"errors":{"detail":"d"}}"#,
            r#"{"errors":[]}"#,
            "[1]",
        ] {
            assert_eq!(
                refused(500, body),
                format!(
                    "refused: SentinelOne refused the PowerQuery on t (HTTP 500) / Some({body:?})"
                ),
                "{body}"
            );
        }
        assert_eq!(
            refused(401, r#"{"errors":[{"detail":"no token"}]}"#),
            "authentication: SentinelOne refused the API token on t (HTTP 401): no token"
        );
        assert_eq!(
            refused(401, r#"{"errors":[]}"#),
            r#"authentication: SentinelOne refused the API token on t (HTTP 401): {"errors":[]}"#
        );
    }

    #[test]
    fn an_unforeseen_answer_does_not_quote_the_bearer() {
        use crate::answer::{TEST_BEARER, answer_to_bearer};
        let mut answer = answer_to_bearer(&format!(
            r#"{{"errors":[{{"detail":"bad {TEST_BEARER}"}}]}}"#
        ));
        answer.status = 500;
        let SentinelOneError::Unforeseen { context, .. } = http_error(&answer) else {
            panic!("a 500 is unforeseen");
        };
        assert!(
            context.contains("bad ***") && !context.contains(TEST_BEARER),
            "{context}"
        );
    }

    /// #2980: `~~~` is Kusto's multi-line string, not PowerQuery's: it must
    /// not blank what follows it, the stage the rewrite wrote included, or
    /// the next rewrite adds a second one.
    #[test]
    fn a_tilde_run_is_no_string_and_the_limit_is_written_once() {
        for (query, limit, once) in [
            ("~~~", 1, "~~~\n| limit 2"),
            ("~~~", 10, "~~~\n| limit 11"),
            ("a ~~~ b", 5, "a ~~~ b\n| limit 6"),
        ] {
            assert_eq!(powerquery_with_limit(query, limit), once, "{query:?}");
            assert_eq!(powerquery_with_limit(once, limit), once, "{query:?} again");
        }
        // Quotes still hide a stage.
        assert_eq!(
            powerquery_with_limit("a = \"~~~\" | limit 5", 9),
            "a = \"~~~\" | limit 5"
        );
    }

    #[test]
    fn the_limit_stage_is_read_past_strings_and_comments() {
        assert_eq!(powerquery_with_limit(" a | LIMIT 5 ", 100), "a | LIMIT 5");
        // A `limit` inside a subquery limits the subquery, not the answer.
        assert_eq!(
            powerquery_with_limit("a | union (b | limit 5)", 9),
            "a | union (b | limit 5)\n| limit 10"
        );
        assert_eq!(
            powerquery_with_limit("a = '| limit 5' // | limit 3", 100),
            "a = '| limit 5' // | limit 3\n| limit 101"
        );
        let mut body = Object::new();
        body.insert("accountIds".into(), Json::Str("42".into()));
        body.insert("q".into(), Json::Str("é".into()));
        body.insert("ids".into(), Json::Array(vec![]));
        let text = serde_json::to_vec(&Json::Object(body)).unwrap_or_default();
        assert_eq!(
            String::from_utf8(text).unwrap_or_default(),
            r#"{"accountIds":"42","q":"é","ids":[]}"#
        );
        assert!(matches!(rule_id("x1"), Err(SentinelOneError::BadId(_))));
    }

    #[test]
    fn a_tenant_is_reached_with_the_connectors_retries_and_the_default_timeout() {
        let settings = http_settings();
        assert_eq!(settings.retry, crate::retry::RetryPolicy::standard());
        assert_ne!(settings.retry, crate::retry::RetryPolicy::none());
        let default = HttpSettings::default();
        assert_eq!(
            settings,
            HttpSettings {
                retry: crate::retry::RetryPolicy::standard(),
                ..default
            }
        );
    }

    #[test]
    fn only_the_outer_pipeline_is_left_outside_parentheses() {
        // A closing parenthesis ends the blanking: what follows it is the outer pipeline.
        assert_eq!(outside_parentheses("a (b) c"), "a     c");
        assert_eq!(outside_parentheses("(a(b)c) d"), "        d");
        // Line breaks are kept, inside parentheses too, so offsets and lines hold.
        assert_eq!(outside_parentheses("(a\nb)\r\nc"), "  \n  \r\nc");
        // An unmatched `)` does not go below the outer level.
        assert_eq!(outside_parentheses(") (a) b"), "      b");
    }

    /// A scope id is a string or a whole number, one above `i64::MAX`
    /// included, as its exact digits; anything else names no scope.
    #[test]
    fn a_scope_id_above_i64_max_is_its_exact_digits() {
        let object = |text: &str| json(text).as_object().unwrap().clone();
        let filter = object(r#"{"siteIds": [18446744073709551615]}"#);
        assert_eq!(
            wanted_scope(&filter),
            Some(("siteId", "18446744073709551615".to_owned()))
        );
        assert!(same_scope(
            &object(r#"{"siteId": "18446744073709551615"}"#),
            &filter
        ));
        assert_eq!(
            wanted_scope(&object(r#"{"groupIds": [-7]}"#)),
            Some(("groupId", "-7".to_owned()))
        );
        assert_eq!(
            wanted_scope(&object(r#"{"accountIds": ["a-1"]}"#)),
            Some(("accountId", "a-1".to_owned()))
        );
        assert_eq!(wanted_scope(&object(r#"{"siteIds": [1.5]}"#)), None);
    }

    /// A held rule carries the scopes that hold the written one (a site's
    /// rule its account, a group's its site and account), never a narrower.
    #[test]
    fn a_scope_is_held_by_the_wider_ones_only() {
        for (held_member, written, holds) in [
            ("accountId", "siteId", true),
            ("accountId", "groupId", true),
            ("siteId", "groupId", true),
            ("siteId", "accountId", false),
            ("groupId", "accountId", false),
            ("groupId", "siteId", false),
        ] {
            assert_eq!(
                holds_scope(held_member, written),
                holds,
                "{held_member} beside {written}"
            );
        }
    }

    const UUID: &str = "00000000-0000-4000-8005-0000000004e1";

    /// #4233: a rule read back with the marker line the deploy sends is
    /// unchanged; one deployed before the marker (the description without it)
    /// reads as changed, so the next update adds it.
    #[test]
    fn the_marker_is_part_of_the_description_drift_compares() {
        let marked = format!("D\nopentide: {UUID}");
        let sent = sent_with(|data| _ = data.insert("description".into(), marked.clone().into()));
        let held = held_with(|held| _ = held.insert("description".into(), marked.clone().into()));
        assert!(unchanged(&held, &sent));
        // Deployed before the marker: the tenant's description lacks it.
        assert!(!unchanged(&json(HELD), &sent));
        // And the other way: the marker held, the compiled body without it.
        assert!(!unchanged(&held, &json(SENT)));
        // A marker of another rule is a difference.
        let other = held_with(|held| {
            _ = held.insert(
                "description".into(),
                "D\nopentide: 00000000-0000-4000-8005-0000000004e2".into(),
            );
        });
        assert!(!unchanged(&other, &sent));
    }

    fn setup_for(site: Option<&str>) -> Setup {
        Setup {
            url: "https://s1.invalid".to_owned(),
            token: Secret::new("t"),
            account_id: "4242".to_owned(),
            site_id: site.map(str::to_owned),
        }
    }

    #[test]
    fn the_listing_url_has_the_filter_the_scope_the_limit_and_the_cursor() {
        let base = "https://s1.invalid/web/api/v2.1/cloud-detection/rules?";
        assert_eq!(
            list_url(&setup_for(None), None),
            format!("{base}accountIds=4242&isLegacy=false&limit=100")
        );
        assert_eq!(
            list_url(&setup_for(Some("77")), None),
            format!("{base}siteIds=77&isLegacy=false&limit=100")
        );
        assert_eq!(
            list_url(&setup_for(Some("77")), Some("a b+c")),
            format!("{base}siteIds=77&isLegacy=false&limit=100&cursor=a+b%2Bc")
        );
    }

    fn marked(id: &str, uuids: &[&str]) -> Marked {
        Marked {
            id: id.to_owned(),
            uuids: uuids.iter().map(|uuid| (*uuid).to_owned()).collect(),
        }
    }

    /// An item is a `Marked` of its id as text and its description's markers
    /// (as held); one without a readable id is an error.
    #[test]
    fn a_listed_item_is_its_id_as_text_and_its_marker_uuids_as_held() {
        // A number above 2^53, read as text, never through f64.
        assert_eq!(
            marked_item(
                &json(&format!(
                    r#"{{"id":1900000000000000001,"siteId":"77","description":"x\nopentide: {UUID}"}}"#
                )),
                "77"
            ),
            Ok(marked("1900000000000000001", &[UUID]))
        );
        assert_eq!(
            marked_item(
                &json(&format!(
                    r#"{{"id":"1900000000000000003","siteId":77,"description":"opentide: {}"}}"#,
                    UUID.to_uppercase()
                )),
                "77"
            ),
            // Held in upper case: kept as held, so it matches no rule's marker.
            Ok(marked("1900000000000000003", &[&UUID.to_uppercase()]))
        );
        // A marker only ends a description: on an earlier line it is none.
        assert_eq!(
            marked_item(
                &json(&format!(
                    r#"{{"id":"5","siteId":"77","description":"opentide: {UUID}\nmore text"}}"#
                )),
                "77"
            ),
            Ok(marked("5", &[]))
        );
        for no_description in [
            r#"{"id":"5","siteId":"77"}"#,
            r#"{"id":"5","siteId":"77","description":null}"#,
            r#"{"id":"5","siteId":"77","description":""}"#,
        ] {
            assert_eq!(
                marked_item(&json(no_description), "77"),
                Ok(marked("5", &[])),
                "{no_description}"
            );
        }
        // There in another type: it could be the rule looked for (#4825).
        for unread in [
            r#"{"id":"5","siteId":"77","description":7}"#,
            r#"{"id":"5","siteId":["77"],"description":"d"}"#,
            r#"{"id":"5","siteId":null,"accountId":{},"description":"d"}"#,
            r#"{"id":"5","siteId":"77","groupId":[],"description":"d"}"#,
        ] {
            assert_eq!(marked_item(&json(unread), "77"), Err(()), "{unread}");
        }
        for no_id in [
            r#"{"siteId":"77","description":"d"}"#,
            r#"{"id":null,"siteId":"77"}"#,
            r#"{"id":true,"siteId":"77"}"#,
            r#"{"id":1.5,"siteId":"77"}"#,
            r#"[1]"#,
            r#""text""#,
            "null",
        ] {
            assert_eq!(marked_item(&json(no_id), "77"), Err(()), "{no_id}");
        }
    }

    /// The scope id of a rule is its site, else its account; a rule of
    /// another scope is listed with no marker, whatever its description.
    #[test]
    fn a_rule_of_another_scope_is_listed_without_its_marker() {
        let json = |text: &str| {
            let mut item = json(text);
            if let Json::Object(item) = &mut item {
                item.insert("description".into(), Json::Str(format!("opentide: {UUID}")));
            }
            item
        };
        let site = r#"{"id":"1","siteId":"77","accountId":"4242"}"#;
        assert_eq!(marked_item(&json(site), "77"), Ok(marked("1", &[UUID])));
        // An account tenant does not take a site's rule (its account is held too).
        assert_eq!(marked_item(&json(site), "4242"), Ok(marked("1", &[])));
        let account = r#"{"id":"2","siteId":null,"accountId":4242}"#;
        assert_eq!(
            marked_item(&json(account), "4242"),
            Ok(marked("2", &[UUID]))
        );
        assert_eq!(marked_item(&json(account), "77"), Ok(marked("2", &[])));
        // A group's rule carries its site's and account's ids, and is neither's
        // (#4375), nor a tenant's named by the group's own id.
        for group in [
            r#"{"id":"4","groupId":"5","siteId":"77","accountId":"4242"}"#,
            r#"{"id":"4","groupId":5,"siteId":null,"accountId":"4242"}"#,
        ] {
            for tenant in ["77", "4242", "5"] {
                assert_eq!(
                    marked_item(&json(group), tenant),
                    Ok(marked("4", &[])),
                    "{group}"
                );
            }
        }
        for no_group in [
            r#"{"id":"1","groupId":null,"siteId":"77","accountId":"4242"}"#,
            r#"{"id":"1","groupId":"","siteId":"77","accountId":"4242"}"#,
        ] {
            assert_eq!(marked_item(&json(no_group), "77"), Ok(marked("1", &[UUID])));
        }
        for none in [
            r#"{"id":"3"}"#,
            r#"{"id":"3","siteId":null,"accountId":null}"#,
        ] {
            assert_eq!(
                marked_item(&json(none), "77"),
                Ok(marked("3", &[])),
                "{none}"
            );
        }
    }

    #[test]
    fn a_page_is_its_items_and_its_next_cursor() {
        let page = listed_page(
            &json(
                r#"{"data":[{"id":"1","siteId":"77"},{"id":"9","siteId":"78"},{"id":2,"siteId":77}],
                "errors":[],"pagination":{"nextCursor":"c1","totalItems":7}}"#,
            ),
            "77",
        );
        assert_eq!(
            page,
            Some(ListedPage {
                marked: vec![marked("1", &[]), marked("9", &[]), marked("2", &[])],
                ids: vec!["1".into(), "9".into(), "2".into()],
                next: Some("c1".into()),
                total: Some(7),
            })
        );
        for last in [
            r#"{"data":[],"pagination":{}}"#,
            r#"{"data":[],"errors":null,"pagination":{"nextCursor":null}}"#,
            r#"{"data":[],"errors":[],"pagination":{"nextCursor":null}}"#,
        ] {
            assert_eq!(
                listed_page(&json(last), "77"),
                Some(ListedPage {
                    marked: vec![],
                    ids: vec![],
                    next: None,
                    total: None,
                }),
                "{last}"
            );
        }
        for unreadable in [
            r#"{}"#,
            r#"{"data":null}"#,
            r#"{"data":{"id":"1"}}"#,
            r#"{"data":"x"}"#,
            r#"[]"#,
            r#"{"data":[],"errors":[{"title":"x"}]}"#,
            r#"{"data":[],"errors":"x"}"#,
            r#"{"data":[],"pagination":[]}"#,
            r#"{"data":[]}"#,
            r#"{"data":[],"pagination":null}"#,
            r#"{"data":[],"pagination":{"nextCursor":""}}"#,
            r#"{"data":[],"pagination":{"nextCursor":5}}"#,
            r#"{"data":[],"pagination":{"nextCursor":true}}"#,
            r#"{"data":[{"siteId":"77"}],"pagination":{"nextCursor":null}}"#,
            r#"{"data":[{"id":"1","siteId":"77"},{"siteId":"77"}],"pagination":{"nextCursor":null}}"#,
            r#"{"data":[3],"pagination":{"nextCursor":null}}"#,
        ] {
            assert_eq!(listed_page(&json(unreadable), "77"), None, "{unreadable}");
        }
    }

    #[test]
    fn a_pages_total_is_any_integer_that_fits_u64() {
        for (written, total) in [
            ("0", Some(0)),
            ("9223372036854775807", Some(9_223_372_036_854_775_807)),
            ("9223372036854775808", Some(9_223_372_036_854_775_808)),
            ("18446744073709551615", Some(u64::MAX)),
            ("18446744073709551616", None),
            ("-1", None),
            ("7.0", None),
            (r#""7""#, None),
        ] {
            let page = json(&format!(
                r#"{{"data":[],"pagination":{{"totalItems":{written}}}}}"#
            ));
            assert_eq!(
                listed_page(&page, "77").map(|page| page.total),
                Some(total),
                "{written}"
            );
        }
    }
}
