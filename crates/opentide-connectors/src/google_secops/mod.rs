//! Google Security Operations (google-secops-1.0, 0.28.0's platform rev 1.2):
//! YARA-L 2.0 detection rules through the Chronicle API v1.
//!
//! - [`audit`]: `opentide drift`'s read-back of a rule, with the verdict of
//!   [`deploy`]'s own check.
//! - [`auth`]: access tokens from a service-account key or Application
//!   Default Credentials, on the tenant's own client.
//! - [`client`]: one instance's requests, the bounded waits on 429 and 503.
//! - [`deploy`]: the rule lifecycle (`verifyRuleText`, create, bound-rule
//!   updates, run state, archive or delete).
//! - [`diagnostics`]: `verifyRuleText` answers put back on the block's
//!   section keys and lines.
//! - [`search`]: `udmSearch` results as rows.
//!
//! The text a rule deploys is `opentide-schema`'s assembled rule, built by
//! `opentide-compile`'s `google_secops` module with the requests.

pub mod audit;
pub mod auth;
pub mod client;
pub mod deploy;
pub mod diagnostics;
pub mod search;

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use opentide_compile::Json;
use opentide_compile::google_secops::{default_endpoint, instance_resource};
use opentide_compile::marker::Marked;
use opentide_schema::objects::platform::google_secops::assemble::{AssembledRule, SectionPlace};
use opentide_schema::objects::platform::google_secops::yaral::SECTION_KEYS;

use crate::connector::{
    BoxFuture, CREDENTIALS_UNAVAILABLE, CodedError, DeployError, DeployEvent, DeployFailure,
    DeployOutcome, DeployRequest, DeployScope, DeployWarning, Deployer, LiveCheck, LiveValidator,
    Operation, Platform, Prober, QueryOutcome, QueryRequest, QueryRunner, RULE_UNCHANGED, Retired,
    StagedDelete, TenantContext,
};
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::{Environment, TenantLabel};
use opentide_workspace::state::delete::DeletePermit;

use self::auth::{Authorizer, Clock};
use self::client::{Client, Failure};
use crate::deploy::adopt::{Sent, Target, looks_up_gone};
use crate::deploy::listing::{Listings, Shown, shown};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::GoogleSecops.as_str();

/// The live check's error code (`google_secops_compile_error`).
pub const COMPILE_ERROR: &str = "google_secops_compile_error";

/// The live check's warning code (`google_secops_compile_warning`).
pub const COMPILE_WARNING: &str = "google_secops_compile_warning";

/// A block `run_frequency` Google does not allow for the rule.
pub const FREQUENCY_NOT_ALLOWED: &str = "google_secops_run_frequency_not_allowed";

/// How an instance is reached: the caller's timeout, and no
/// transport-level retry (the client waits out 429 and 503 itself).
pub fn http_settings(timeout: std::time::Duration) -> HttpSettings {
    HttpSettings {
        timeout,
        ..HttpSettings::default()
    }
}

/// [`http_settings`] at the client's default, 60 s (deploy's).
pub fn http_defaults() -> HttpSettings {
    http_settings(client::DEFAULT_TIMEOUT)
}

/// Where a tenant's requests go: its endpoint and instance resource.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instance {
    /// `setup.endpoint`, else `https://{location}-chronicle.googleapis.com`.
    pub endpoint: String,
    /// `projects/{project}/locations/{location}/instances/{instance}`.
    pub resource: String,
}

impl Instance {
    /// The tenant's instance; a value still `$NAME` is refused.
    ///
    /// # Errors
    ///
    /// [`ConnectorError::MissingCredential`] or [`ConnectorError::Setup`].
    pub fn of(tenant: &crate::Tenant) -> Result<Self, ConnectorError> {
        let project = tenant.secret("project")?.expose().to_owned();
        let location = tenant.secret("location")?.expose().to_owned();
        let instance = tenant.secret("instance")?.expose().to_owned();
        let endpoint = match tenant.setup.get("endpoint") {
            Some(_) => tenant.secret("endpoint")?.expose().to_owned(),
            None => default_endpoint(&location),
        };
        let endpoint = if endpoint.is_empty() {
            default_endpoint(&location)
        } else {
            endpoint
        };
        Ok(Self {
            endpoint,
            resource: instance_resource(&project, &location, &instance),
        })
    }

    /// The `scope` for the tenant's `data_access_scope`.
    pub fn scope(&self, tenant: &crate::Tenant) -> Option<String> {
        let scope = tenant
            .setup
            .get("data_access_scope")
            .and_then(crate::Credential::secret)
            .map(|secret| secret.expose().to_owned());
        opentide_compile::google_secops::scope_resource(&self.resource, scope.as_deref())
    }
}

/// The Google SecOps connector: the environment Application Default
/// Credentials are read from, the clock tokens are dated with, and each
/// tenant's credentials with its cached token.
pub struct GoogleSecops {
    env: Environment,
    clock: Clock,
    authorizers: Mutex<BTreeMap<TenantLabel, Arc<Authorizer>>>,
    /// Each tenant's rules as listed by marker, once per run.
    marked: Listings<Vec<Marked>>,
    /// How fast a backtest may call (`backtest::google_secops`).
    pub(crate) pace: Arc<crate::backtest::google_secops::Pace>,
}

impl std::fmt::Debug for GoogleSecops {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("GoogleSecops").finish_non_exhaustive()
    }
}

impl GoogleSecops {
    /// A connector reading Application Default Credentials from `env`.
    pub fn new(env: Environment) -> Self {
        Self::with_clock(env, auth::system_clock())
    }

    /// A connector whose tokens are dated by `clock`.
    pub fn with_clock(env: Environment, clock: Clock) -> Self {
        Self {
            env,
            clock,
            authorizers: Mutex::new(BTreeMap::new()),
            marked: Listings::default(),
            pace: crate::backtest::google_secops::Pace::shared(),
        }
    }

    /// The same connector backtesting at `pace`.
    #[must_use]
    pub fn paced(mut self, pace: crate::backtest::google_secops::Pace) -> Self {
        self.pace = Arc::new(pace);
        self
    }

    /// The tenant's authorizer, its credentials loaded on first use.
    ///
    /// # Errors
    ///
    /// [`ConnectorError::Authentication`] under
    /// [`CREDENTIALS_MISSING`](auth::CREDENTIALS_MISSING) when the
    /// credentials are missing or cannot be read.
    pub fn authorizer(&self, tenant: &crate::Tenant) -> Result<Arc<Authorizer>, CodedError> {
        let mut authorizers = self
            .authorizers
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some(found) = authorizers.get(&tenant.label) {
            return Ok(Arc::clone(found));
        }
        let credentials = auth::load(tenant.setup.get("credentials"), &self.env)
            .map_err(|error| auth::credentials_missing(&tenant.label.tenant, &error))?;
        let authorizer = Arc::new(Authorizer::new(credentials, Arc::clone(&self.clock)));
        authorizers.insert(tenant.label.clone(), Arc::clone(&authorizer));
        Ok(authorizer)
    }
}

/// What the live check found for one rule (`RuleCheck`): its errors and
/// warnings, each with its code.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RuleCheck {
    /// Errors, each `<code>: <where>: <message>`.
    pub errors: Vec<String>,
    /// Warnings, each `google_secops_compile_warning: <where>: <message>`.
    pub warnings: Vec<String>,
}

/// The rule's assembled text compiled by `verifyRuleText` on one instance
/// (`validator.check_rule`): Google's `ERROR` diagnostics, then a
/// `run_frequency` Google does not allow, are errors; its `WARNING`
/// diagnostics are warnings, each placed on the section key and line it
/// falls in.
///
/// # Errors
///
/// The tenant's [`ConnectorError`]: refused credentials, an instance that
/// cannot be reached.
pub async fn check_rule(
    client: &Client<'_>,
    assembled: &AssembledRule,
    run_frequency: Option<&str>,
) -> Result<RuleCheck, ConnectorError> {
    let outcome = match client.verify(&assembled.text).await {
        Ok(outcome) => outcome,
        Err(Failure::Tenant(error)) => return Err(error.into()),
        // A 2xx the client could not read is not the check's verdict.
        Err(Failure::Api(error)) if error.http_status < 300 => {
            return Err(crate::completeness::unanswered(
                PLATFORM,
                client.tenant(),
                "Google SecOps",
            ));
        }
        Err(Failure::Api(error)) => {
            let status = if error.status.is_empty() {
                error.http_status.to_string()
            } else {
                error.status.clone()
            };
            return Ok(RuleCheck {
                errors: vec![format!(
                    "verifyRuleText failed: {status}: {}",
                    error.message
                )],
                warnings: Vec::new(),
            });
        }
    };
    // Neither success nor a diagnostic: not `verifyRuleText`'s answer.
    if !outcome.success && outcome.errors.is_empty() && outcome.warnings.is_empty() {
        return Err(crate::completeness::unanswered(
            PLATFORM,
            client.tenant(),
            "Google SecOps",
        ));
    }
    let mut errors: Vec<String> = outcome
        .errors
        .iter()
        .map(|item| {
            format!(
                "{COMPILE_ERROR}: {}",
                diagnostics::describe_diagnostic(item, assembled)
            )
        })
        .collect();
    if !outcome.success && errors.is_empty() {
        errors.push(format!(
            "{COMPILE_ERROR}: verifyRuleText did not report success"
        ));
    }
    if let Some(frequency) = run_frequency.filter(|frequency| !frequency.is_empty())
        && !outcome.allowed.is_empty()
        && !outcome.allowed.iter().any(|allowed| allowed == frequency)
    {
        errors.push(format!(
            "{FREQUENCY_NOT_ALLOWED}: configurations.google_secops.run_frequency {frequency} is \
             not one Google allows for this rule ({})",
            outcome.allowed.join(", ")
        ));
    }
    let warnings = outcome
        .warnings
        .iter()
        .map(|item| {
            format!(
                "{COMPILE_WARNING}: {}",
                diagnostics::describe_diagnostic(item, assembled)
            )
        })
        .collect();
    Ok(RuleCheck { errors, warnings })
}

impl LiveValidator for GoogleSecops {
    /// `request.text` as a whole YARA-L rule, compiled by `verifyRuleText`;
    /// its diagnostics carry Google's positions in that text. The CLI checks
    /// a rule's block with [`check_rule`] instead, which places them on the
    /// block's section keys.
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(async move {
            let instance = Instance::of(cx.tenant)?;
            let authorizer = self.authorizer(cx.tenant)?;
            let client = Client::new(cx, &authorizer, &instance.endpoint, &instance.resource);
            let assembled = AssembledRule {
                name: String::new(),
                text: request.text.clone(),
                sections: Vec::new(),
            };
            let check = check_rule(&client, &assembled, None).await?;
            if !check.errors.is_empty() {
                return Err(ConnectorError::refused(
                    PLATFORM,
                    &cx.tenant.label.tenant,
                    None,
                    format!(
                        "Google SecOps tenant {} does not compile the rule",
                        cx.tenant.label.tenant
                    ),
                    Some(check.errors.join("; ")),
                ));
            }
            Ok(LiveCheck {
                result: None,
                errors: Vec::new(),
                warnings: check.warnings,
            })
        })
    }
}

impl QueryRunner for GoogleSecops {
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(async move {
            let instance = Instance::of(cx.tenant)?;
            let authorizer = self.authorizer(cx.tenant)?;
            let client = Client::new(cx, &authorizer, &instance.endpoint, &instance.resource);
            match client.udm_search(&search::params(request)).await {
                Ok(answer) => Ok(answer.into_outcome(request.limit)),
                Err(Failure::Tenant(error)) => Err(error.into()),
                Err(Failure::Api(error)) if error.http_status < 300 => {
                    Err(crate::completeness::unanswered(
                        PLATFORM,
                        &cx.tenant.label.tenant,
                        "Google SecOps",
                    ))
                }
                Err(Failure::Api(error)) => {
                    let status = if error.status.is_empty() {
                        format!("HTTP {}", error.http_status)
                    } else {
                        error.status.clone()
                    };
                    Err(ConnectorError::refused(
                        PLATFORM,
                        &cx.tenant.label.tenant,
                        Some(error.http_status),
                        format!(
                            "Google SecOps refused the search on {} ({status})",
                            cx.tenant.label.tenant
                        ),
                        Some(error.message).filter(|message| !message.is_empty()),
                    ))
                }
            }
        })
    }
}

impl GoogleSecops {
    /// The instance and the credentials, loaded, then the sign-in, once (the
    /// requests that follow reuse the token): what [`Deployer::open`] and
    /// [`Prober::probe`] both do first.
    async fn signed_in(
        &self,
        cx: TenantContext<'_>,
    ) -> Result<(Instance, Arc<Authorizer>), CodedError> {
        let instance = Instance::of(cx.tenant)?;
        let authorizer = self.authorizer(cx.tenant)?;
        authorizer.token(cx).await?;
        Ok((instance, authorizer))
    }

    /// What [`Deployer::open`] does, with the failure's code as data: Google
    /// SecOps's ([`CREDENTIALS_MISSING`](auth::CREDENTIALS_MISSING),
    /// [`TENANT_UNAUTHORIZED`](auth::TENANT_UNAUTHORIZED)) when the sign-in
    /// names one, so `opentide deploy` never reads it back from the message.
    ///
    /// # Errors
    ///
    /// The tenant's [`CodedError`].
    pub async fn sign_in(&self, cx: TenantContext<'_>) -> Result<(), CodedError> {
        self.signed_in(cx).await.map(|_| ())
    }
}

impl GoogleSecops {
    /// The sign-in a deploy makes, then one `GET rules?pageSize=1`.
    async fn read_rules(&self, cx: TenantContext<'_>) -> Result<(), CodedError> {
        let (instance, authorizer) = self.signed_in(cx).await?;
        let client = Client::new(cx, &authorizer, &instance.endpoint, &instance.resource);
        let request = opentide_compile::google_secops::Request {
            method: "GET",
            path: format!("/v1/{}/rules", instance.resource),
            query: vec![("pageSize", "1".to_owned())],
            body: None,
        };
        let tenant = &cx.tenant.label.tenant;
        // A 503 is not waited out: the probe says the tenant is not
        // answering rather than holding doctor for a minute and a half.
        match client.request(&request, false).await {
            Ok(_) => Ok(()),
            Err(Failure::Tenant(error)) => Err(error),
            // A 2xx the client could not read (a gateway's page) is not
            // the API's answer.
            Err(Failure::Api(error)) if error.http_status < 300 => Err(ConnectorError::refused(
                PLATFORM,
                tenant,
                Some(error.http_status),
                format!(
                    "{PLATFORM} tenant '{tenant}' answered HTTP {} with something other \
                     than the API's JSON (listing the rules)",
                    error.http_status
                ),
                None,
            )
            .into()),
            Err(Failure::Api(error)) => Ok(crate::connector::probe_verdict(
                PLATFORM,
                tenant,
                "listing the rules",
                error.http_status,
            )?),
        }
    }
}

impl Prober for GoogleSecops {
    /// The sign-in a deploy makes, then one `GET rules?pageSize=1` on the
    /// instance, which lists a rule and changes nothing. A 401 or 403 is
    /// `authentication_failed`; any other non-2xx `tenant_refused`.
    ///
    /// A tenant that names no `credentials`, on a machine with no
    /// Application Default Credentials file and no variable naming one,
    /// whose metadata server does not answer, has no credentials anywhere:
    /// [`CREDENTIALS_UNAVAILABLE`], which `doctor --live` skips. A
    /// `credentials` value or `GOOGLE_APPLICATION_CREDENTIALS` that is set
    /// but unusable still fails as `authentication_failed`.
    fn probe<'a>(&'a self, cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        Box::pin(async move {
            let metadata_only = !cx.tenant.setup.contains_key("credentials")
                && !auth::has_local_default_credentials(&self.env);
            match self.read_rules(cx).await {
                Err(CodedError {
                    code: Some(auth::CREDENTIALS_MISSING),
                    ..
                }) if metadata_only => Err(DeployError::tenant(DeployFailure::new(
                    CREDENTIALS_UNAVAILABLE,
                    format!(
                        "{PLATFORM} tenant '{}' names no credentials and none are set up \
                             (no {}, no gcloud credentials file, \
                             and the metadata server did not answer)",
                        cx.tenant.label.tenant,
                        auth::credentials_variable()
                    ),
                ))),
                // The connector error's own code (`authentication_failed`, ...).
                other => other.map_err(|error| {
                    let mut failed = DeployError::from(ConnectorError::from(error));
                    failed.scope = DeployScope::Tenant;
                    failed
                }),
            }
        })
    }
}

impl Deployer for GoogleSecops {
    /// The instance and the credentials, loaded, then the sign-in, once:
    /// the first rule's requests reuse the token. A failure is the tenant's,
    /// under Google SecOps's own code when the request that raised it names
    /// one ([`auth::CREDENTIALS_MISSING`], [`auth::TENANT_UNAUTHORIZED`]).
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        Box::pin(async move {
            self.sign_in(cx)
                .await
                .map_err(CodedError::into_tenant_failure)
        })
    }

    /// A run of deploys to the instance starts: its marker listing from an
    /// earlier run is forgotten, so this run lists the instance afresh (an
    /// SDK connection begins again once its tenant state is stale); then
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

    /// One rule from its plan payload: the `rules.create` body's `text`,
    /// with the `name`, `sections`, `run_state` (`mask`, `body`) and
    /// `run_frequency` that `opentide deploy`'s plan compiles beside it
    /// (`opentide_compile::google_secops::compile_deployment`, the
    /// `deploy_plan` payload), so a PREVIEW rule deploys without alerting; a
    /// `run_state` that is not one fails the tenant's setup. A body with the
    /// text alone runs a create or an update under RELEASE. A
    /// [`Operation::Disable`] always disables. A
    /// [`Operation::Delete`] archives the rule, or deletes it under the
    /// tenant's `deletion = "delete"`. A rule's failure is an error here.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.as_str();
            let body: Json = serde_json::from_slice(&request.body).unwrap_or(Json::Null);
            let instance = Instance::of(cx.tenant).map_err(tenant_failure)?;
            let authorizer = self.authorizer(cx.tenant).map_err(tenant_failure)?;
            let disabling = request.operation == Operation::Disable;
            // A disable disables, whatever state the payload was planned with.
            let run_state = if disabling {
                opentide_compile::google_secops::RunState::disabled()
            } else {
                match body.get("run_state") {
                    None => opentide_compile::google_secops::run_state(
                        &opentide_compile::google_secops::RunSettings::default(),
                        opentide_compile::strategy::StatusStrategy::Release,
                    ),
                    Some(state) => {
                        planned_run_state(state).ok_or_else(|| ConnectorError::Setup {
                            platform: PLATFORM.to_owned(),
                            tenant: tenant.to_owned(),
                            message: "the payload's run_state is not {\"mask\": text, \"body\": \
                                      object}"
                                .to_owned(),
                        })?
                    }
                }
            };
            let rule = deploy::RuleDeploy {
                action: deploy::Action::Create,
                assembled: planned_rule(&body),
                run_state,
                run_frequency: body
                    .get("run_frequency")
                    .and_then(Json::as_str)
                    .map(str::to_owned),
                disabling,
                retiring: matches!(request.operation, Operation::Disable | Operation::Delete),
                scope: instance.scope(cx.tenant),
                delete: cx
                    .tenant
                    .setup
                    .get("deletion")
                    .and_then(crate::Credential::secret)
                    .is_some_and(|value| value.expose() == "delete"),
                recreate_refusal: request
                    .recreate_refusal
                    .as_ref()
                    .filter(|refusal| !refusal.message.is_empty())
                    .map(|refusal| (refusal.code, refusal.message.clone())),
                // Row 3b is the seam's only where the request names the rule's
                // UUID; without one, a lost rule is created again here.
                adopting: request.adopt || request.uuid.is_some(),
            };
            // An adoption names the rule by its UUID; any other request by
            // its recorded id, the UUID being the marker its text carries.
            let uuid = if request.adopt {
                request.rule_id.clone()
            } else if let Some(uuid) = &request.uuid {
                uuid.clone()
            } else {
                match client::meta_uuids(&rule.assembled.text).as_slice() {
                    [one] => one.clone(),
                    _ => String::new(),
                }
            };
            let kept = (&self.marked, tenant);
            let lookup = lookup(&self.marked, tenant, &uuid, request);
            let located = |failure: DeployFailure| {
                failure
                    .with_field("platform", PLATFORM)
                    .with_field("tenant", tenant)
            };
            let find = |gone: Option<String>| {
                let (lookup, authorizer, instance) = (&lookup, &authorizer, &instance);
                async move {
                    let Some(lookup) = lookup else {
                        return Err(DeployError::rule(located(unmarked(request))));
                    };
                    let client =
                        Client::new(cx, authorizer, &instance.endpoint, &instance.resource);
                    let read = lookup.listing(&client, gone.as_deref()).await;
                    read.map_err(tenant_failure)?
                        .map_err(|message| unread(message, located))
                }
            };
            let lost = AtomicBool::new(false);
            let apply = |target: Target| {
                let addressed = target.id().map(str::to_owned);
                let sent = Self::apply_after(
                    cx,
                    &authorizer,
                    &instance,
                    request,
                    rule.clone(),
                    target,
                    &lost,
                );
                noted(sent, request, addressed, kept, lookup.as_ref())
            };
            crate::deploy::adopt::deploy(&CODES, (tenant, request), find, apply).await
        })
    }

    /// A pull request's staging copy, deleted once its ownership is checked
    /// (deployment-state "The ownership check", google-secops-1.0 "Retiring
    /// the staging copy"). An id that is not a rule id (`ru_` and a
    /// lower-case UUID) is [`Retired::Left`], with nothing sent. The rule is
    /// read by its id (`GET rules/<id>`): one whose `meta:` does not hold
    /// `opentide_uuid = "<uuid>"`, compared exactly, or holds another
    /// `opentide_uuid` too, is [`Retired::Left`]; a `404` with `NOT_FOUND` is
    /// [`Retired::Gone`] only once the instance's rule list does not name the
    /// rule. Then `DELETE rules/<id>`, never with `force`: a `404` with
    /// `NOT_FOUND` the list confirms is [`Retired::Gone`]; a delete Google
    /// refuses (any 4xx but 401, 403, 404 and 429) fails the rule, and a rule
    /// whose marker was checked is first disabled and archived, so it stops
    /// running. A `displaced` copy
    /// ([`StagedDelete::displaced`]) is deleted without the read. A copy
    /// deleted or gone leaves the run's listing, so a later adoption in the
    /// run never finds it.
    ///
    /// # Errors
    ///
    /// A read that fails or cannot be read ([`deploy::RULE_LOOKUP_FAILED`]:
    /// nothing is deleted), a delete Google refuses, or a `NOT_FOUND` the
    /// list does not confirm, is the rule's failure; refused credentials
    /// (`401`, `403`) or no answer stop the tenant.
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

impl GoogleSecops {
    /// [`Deployer::retire_staged`].
    async fn retire(
        &self,
        cx: TenantContext<'_>,
        request: &StagedDelete,
    ) -> Result<Retired, DeployError> {
        let tenant = cx.tenant.label.tenant.as_str();
        // Only the exact id the caller checked is acted on: one that is not
        // `ru_<lower-case uuid>` as passed (padded, a path) is left, never
        // normalised.
        let id = request.id();
        if deploy::returned_rule_id(Some(&Json::Str(id.to_owned()))).as_deref() != Some(id) {
            return Ok(Retired::Left(format!(
                "{id:?} is not a Google SecOps rule id (ru_ and a lower-case UUID)"
            )));
        }
        let failed = |code: &'static str, message: String| {
            DeployError::rule(
                DeployFailure::new(code, message)
                    .with_field("platform", PLATFORM)
                    .with_field("tenant", tenant),
            )
        };
        let instance = Instance::of(cx.tenant).map_err(tenant_failure)?;
        let authorizer = self.authorizer(cx.tenant).map_err(tenant_failure)?;
        let client = Client::new(cx, &authorizer, &instance.endpoint, &instance.resource);
        if request.marker_required() {
            let unread = |reason: String| {
                failed(
                    deploy::RULE_LOOKUP_FAILED,
                    format!(
                        "Google SecOps rule {id} of tenant {tenant:?} could not be read \
                         ({reason}); it is left for the next run"
                    ),
                )
            };
            let rule = match client.get_rule(id).await {
                Ok(rule) => rule,
                Err(Failure::Tenant(error)) => return Err(tenant_failure(error)),
                Err(Failure::Api(error)) if deploy::rule_not_found(&error) => {
                    return match listed(&client, id).await? {
                        Shown::Gone => {
                            self.marked.forget(tenant, id);
                            Ok(Retired::Gone)
                        }
                        Shown::Listed => Err(unread(format!(
                            "{}; the instance still lists the rule",
                            error.short()
                        ))),
                        Shown::Unread(shown) => Err(unread(format!("{}; {shown}", error.short()))),
                    };
                }
                Err(Failure::Api(error)) => return Err(unread(error.short())),
            };
            // An answer with no rule text (an empty body, `{}`, a list) is
            // unreadable, not unmarked: the binding is kept for the next run.
            let Some(text) = rule.get("text").and_then(Json::as_str) else {
                return Err(unread("the answer holds no rule text".to_owned()));
            };
            let markers = client::meta_uuids(text);
            if markers.is_empty() || markers.iter().any(|uuid| uuid != request.uuid()) {
                return Ok(Retired::Left(format!(
                    "Google SecOps rule {id} does not carry the marker opentide_uuid = \"{}\" \
                     alone",
                    request.uuid()
                )));
            }
        }
        let permit = match request.permit(&format!("Google SecOps rule {id}"), tenant) {
            Ok(permit) => permit,
            Err(left) => return Ok(left),
        };
        let retired = delete_staged(&client, permit, tenant, request.marker_required()).await?;
        self.marked.forget(tenant, id);
        Ok(retired)
    }
}

/// `DELETE rules/<id>`, never with `force`, for a staging retire: a `404`
/// with `NOT_FOUND` the instance's rule list confirms is [`Retired::Gone`];
/// a delete Google refuses (any 4xx but 401, 403, 404 and 429) fails the
/// rule. Only a rule whose marker was *checked* is then disabled and archived
/// ([`deploy::disable_and_archive`]): a `displaced` copy, deleted without
/// the read, is never written to but by the delete.
///
/// # Errors
///
/// The rule's failure for a refused delete or a `NOT_FOUND` the list does
/// not confirm; the tenant's for refused credentials or no answer.
async fn delete_staged(
    client: &Client<'_>,
    permit: DeletePermit,
    tenant: &str,
    checked: bool,
) -> Result<Retired, DeployError> {
    let id = &permit.id().to_owned();
    let failed = |message: String| {
        DeployError::rule(
            DeployFailure::new(crate::tenant_codes::GOOGLE_SECOPS.request_failed, message)
                .with_field("platform", PLATFORM)
                .with_field("tenant", tenant),
        )
    };
    let mut earlier = false;
    Ok(match client.delete_noting(permit, &mut earlier).await {
        Ok(_) => Retired::Deleted,
        Err(Failure::Tenant(error)) => return Err(tenant_failure(error)),
        Err(Failure::Api(error)) if deploy::rule_not_found(&error) => {
            match listed(client, id).await? {
                Shown::Gone => Retired::Gone.deleted_if(earlier),
                Shown::Listed => {
                    return Err(failed(format!(
                        "{}; the instance still lists the rule",
                        error.short()
                    )));
                }
                Shown::Unread(shown) => {
                    return Err(failed(format!("{}; {shown}", error.short())));
                }
            }
        }
        Err(Failure::Api(error)) if error.refused_delete() && !checked => {
            return Err(failed(format!(
                "Google refused to delete rule {id} (HTTP {} {}: {}); it is left as it is, and \
                 its binding is kept",
                error.http_status, error.status, error.message
            )));
        }
        Err(Failure::Api(error)) if error.refused_delete() => {
            let archived = match deploy::disable_and_archive(client, id).await {
                Ok(()) => "it is disabled and archived instead".to_owned(),
                Err(Failure::Tenant(error)) => return Err(tenant_failure(error)),
                Err(Failure::Api(archive)) => {
                    format!(
                        "disabling and archiving it failed too ({})",
                        archive.short()
                    )
                }
            };
            return Err(failed(format!(
                "Google refused to delete rule {id} (HTTP {} {}: {}); {archived}, and its \
                 binding is kept",
                error.http_status, error.status, error.message
            )));
        }
        Err(Failure::Api(error)) => return Err(failed(error.short())),
    })
}

/// What the instance's rule list shows of the rule *id*
/// ([`Client::rule_listed`]); [`Shown::Unread`] says why it could not tell.
///
/// # Errors
///
/// The tenant's failure, as a deploy has it.
async fn listed(client: &Client<'_>, id: &str) -> Result<Shown<String>, DeployError> {
    Ok(match shown(client.rule_listed(id).await) {
        Shown::Gone => Shown::Gone,
        Shown::Listed => Shown::Listed,
        Shown::Unread(Failure::Tenant(error)) => return Err(tenant_failure(error)),
        Shown::Unread(Failure::Api(error)) => Shown::Unread(format!(
            "listing the instance's rules to confirm it gone failed ({})",
            error.short()
        )),
    })
}

impl GoogleSecops {
    /// [`GoogleSecops::apply`], minding whether the recorded rule answered
    /// gone (row 3b, *lost*): a create the seam then makes is the rule created
    /// again, said with `google_secops_rule_recreated` as the spec's Errors
    /// row asks.
    async fn apply_after(
        cx: TenantContext<'_>,
        authorizer: &Authorizer,
        instance: &Instance,
        request: &DeployRequest,
        rule: deploy::RuleDeploy,
        target: Target,
        lost: &AtomicBool,
    ) -> Result<Sent, DeployError> {
        let create = matches!(target, Target::Create);
        let sent = Self::apply(cx, authorizer, instance, request, rule, target).await;
        if matches!(sent, Ok(Sent::Gone(_))) {
            lost.store(true, Ordering::Relaxed);
        }
        if create && lost.load(Ordering::Relaxed) {
            return recreated(sent);
        }
        sent
    }

    /// *request*'s *rule* sent to *target* (the recorded rule, the rule found
    /// by its marker, or a create): the outcome [`Deployer::deploy`] reports,
    /// the outcome's id the target's, [`Sent::Gone`] when the rule addressed
    /// is gone and nothing was written in its place.
    async fn apply(
        cx: TenantContext<'_>,
        authorizer: &Authorizer,
        instance: &Instance,
        request: &DeployRequest,
        mut rule: deploy::RuleDeploy,
        target: Target,
    ) -> Result<Sent, DeployError> {
        let tenant = cx.tenant.label.tenant.as_str();
        let addressed = match target {
            Target::Create => {
                rule.action = deploy::Action::Create;
                request.rule_id.clone()
            }
            Target::Existing(id) => {
                rule.action = deploy::Action::Update(id.clone());
                id
            }
            Target::Delete(permit) => {
                let id = permit.id().to_owned();
                rule.action = deploy::Action::Delete(permit);
                id
            }
        };
        let (outcome, missing) = deploy::deploy_traced(
            cx,
            authorizer,
            &instance.endpoint,
            &instance.resource,
            &rule,
        )
        .await
        .map_err(|stopped| {
            // A rule created before the tenant failed keeps its id (#3484).
            let (mut done, recorded, _) = parts_of(stopped.outcome, request, &addressed);
            done.remote_id = recorded;
            tenant_failure(stopped.error).with_partial(done)
        })?;
        outcome_of(outcome, request, &addressed, tenant).map(|done| {
            if missing {
                Sent::Gone(done)
            } else {
                Sent::Done(done)
            }
        })
    }
}

/// *sent*, kept in step with the run's listing of *tenant* (in *marked*).
/// When it created the rule (*addressed* is `None`), the new id is noted
/// under the rule's marker, so the rest of the run finds it; a create that
/// failed after the rule was made (its run state could not be set) is noted
/// too: the instance holds the rule all the same, and a retry in the run must
/// adopt it, never make a second. When the rule *addressed* was deleted,
/// its id is dropped, so the rest of the run never addresses it; when it was
/// answered not found, the tenant is listed again (#4724); one the seam is
/// about to look up is left for that lookup to judge (#4507).
async fn noted(
    sent: impl Future<Output = Result<Sent, DeployError>>,
    request: &DeployRequest,
    addressed: Option<String>,
    (marked, tenant): (&Listings<Vec<Marked>>, &str),
    lookup: Option<&deploy::Lookup<'_>>,
) -> Result<Sent, DeployError> {
    let sent = sent.await;
    if let Some(id) = &addressed {
        // A delete that forgets the rule had it confirmed gone by the
        // instance's rule list (`deploy::confirm_gone`).
        let confirmed = matches!(&sent, Ok(Sent::Gone(done))
            if request.operation == Operation::Delete && done.id_change == Some(crate::deploy::outcome::IdChange::Forget));
        if !confirmed
            && matches!(&sent, Ok(Sent::Gone(_)))
            && (lookup.is_none() || !looks_up_gone(request, id))
        {
            marked.doubt(tenant, id);
        }
        let removed = match &sent {
            Ok(Sent::Gone(_)) => confirmed && (lookup.is_none() || !looks_up_gone(request, id)),
            Ok(Sent::Done(done)) => {
                // Gone, and created again under a new id by a request the
                // seam does not look up.
                let again = done.remote_id.as_deref().filter(|new| new != id);
                if let (Some(new), Some(lookup)) = (again, lookup) {
                    lookup.created(new);
                }
                again.is_some() || request.operation == Operation::Delete
            }
            // The same, when the rule created again then failed (its run
            // state could not be set).
            Err(error) => {
                let partial = error.partial.as_deref();
                let again = partial
                    .and_then(|partial| partial.remote_id.as_deref())
                    .filter(|new| new != id);
                if let (Some(new), Some(lookup)) = (again, lookup) {
                    lookup.created(new);
                }
                again.is_some()
            }
        };
        if removed {
            marked.forget(tenant, id);
        }
        return sent;
    }
    let made = match &sent {
        Ok(Sent::Done(done)) => done.remote_id.as_deref(),
        Err(error) => error
            .partial
            .as_deref()
            .and_then(|partial| partial.remote_id.as_deref()),
        Ok(Sent::Gone(_)) => None,
    };
    if let (Some(id), Some(lookup)) = (made, lookup) {
        lookup.created(id);
    }
    sent
}

/// A lookup by marker that did not read (*message*), as a rule's failure:
/// nothing is written.
fn unread(message: String, located: impl Fn(DeployFailure) -> DeployFailure) -> DeployError {
    DeployError::rule(located(DeployFailure::new(
        deploy::RULE_LOOKUP_FAILED,
        message,
    )))
}

/// *request*'s lookup by the marker *uuid*, `None` when it is not one a
/// lookup can answer ([`unmarked`]). A recorded rule's marker that is not a
/// UUID names no rule, but the listing still says whether the recorded id is
/// gone.
fn lookup<'s>(
    marked: &'s Listings<Vec<Marked>>,
    tenant: &'s str,
    uuid: &'s str,
    request: &'s DeployRequest,
) -> Option<deploy::Lookup<'s>> {
    let bound = &request.bound_elsewhere;
    deploy::Lookup::of(marked, tenant, uuid, bound).or_else(|| {
        (!request.adopt && request.uuid.is_some()).then_some(deploy::Lookup {
            marked,
            tenant,
            uuid,
            bound,
        })
    })
}

/// Why a request whose UUID names no marker is not looked up: an adoption is
/// decided by its marker alone, so it fails `google_secops_rule_lookup_failed` and
/// nothing is written. Never an empty listing, which would say the tenant was
/// read (a recorded rule answered not found is looked for by its id instead).
fn unmarked(request: &DeployRequest) -> DeployFailure {
    DeployFailure::new(
        deploy::RULE_LOOKUP_FAILED,
        format!(
            "{:?} is not a UUID, so no marker can name it",
            request.rule_id
        ),
    )
}

/// *sent*, the create of a recorded rule found gone: it leads with the
/// `google_secops_rule_recreated` warning, on the outcome or on what a failed
/// create did.
fn recreated(sent: Result<Sent, DeployError>) -> Result<Sent, DeployError> {
    let warning = DeployWarning::new(
        deploy::RULE_RECREATED,
        "the recorded rule no longer exists on the instance; creating it again",
    );
    match sent {
        Ok(Sent::Done(mut done)) => {
            done.warnings.insert(0, warning);
            Ok(Sent::Done(done))
        }
        Err(mut error) => {
            let mut partial = error
                .partial
                .take()
                .map_or_else(|| DeployOutcome::new(None, Operation::Create), |done| *done);
            partial.warnings.insert(0, warning);
            Err(error.with_partial(partial))
        }
        other => other,
    }
}

/// What the CLI's [`deploy::RuleOutcome`] is to a [`Deployer`]: the
/// outcome, or the rule's failures (the first, then [`DeployError::more`])
/// with what was done before them in [`DeployError::partial`].
fn outcome_of(
    outcome: deploy::RuleOutcome,
    request: &DeployRequest,
    addressed: &str,
    tenant: &str,
) -> Result<DeployOutcome, DeployError> {
    let (mut done, recorded, failures) = parts_of(outcome, request, addressed);
    let mut failures = failures.into_iter().map(|failure| {
        DeployFailure::new(failure.code, failure.message)
            .with_field("platform", PLATFORM)
            .with_field("tenant", tenant)
    });
    let Some(first) = failures.next() else {
        return Ok(done);
    };
    // A failure keeps what was done before it: the id a create
    // recorded (its run state then refused), the warnings, the event.
    done.remote_id = recorded;
    Err(DeployError::rule(first)
        .with_more(failures)
        .with_partial(done))
}

/// What *outcome* did to the rule *addressed* (the recorded id, or the one
/// found by its marker), as a [`DeployOutcome`], the id a create or an
/// adoption recorded (the `remote_id` a failure's partial keeps), and its
/// failures.
fn parts_of(
    outcome: deploy::RuleOutcome,
    request: &DeployRequest,
    addressed: &str,
) -> (DeployOutcome, Option<String>, Vec<deploy::RuleFailure>) {
    let unchanged = outcome.unchanged && outcome.failures.is_empty();
    // A DELETION of a rule Google no longer has deleted nothing: the sender
    // skips it (#3849).
    let gone = request.operation == Operation::Delete && deploy::deletion_found_gone(&outcome);
    let recorded = match &outcome.state {
        deploy::IdChange::Record(id) => Some(id.clone()),
        deploy::IdChange::Keep | deploy::IdChange::Forget => None,
    };
    let done = DeployOutcome::with_id_change(outcome.state.clone(), addressed, request.operation)
        .with_warnings(
            outcome
                .warnings
                .into_iter()
                .map(|warning| DeployWarning::new(warning.code, warning.detail))
                .collect(),
        )
        .with_events(
            recorded
                .iter()
                .map(|id| DeployEvent::new(RULE_CREATED).with_field("rule_id", id.as_str()))
                .chain(unchanged.then(|| DeployEvent::new(RULE_UNCHANGED)))
                .chain(gone.then(|| {
                    DeployEvent::new(crate::connector::RULE_GONE).with_field("rule_id", addressed)
                }))
                .collect(),
        );
    (done, recorded, outcome.failures)
}

/// The event a created rule's id is logged with.
pub const RULE_CREATED: &str = "google_secops_rule_created";

/// How adoption names Google SecOps's outcomes (RFC 0041).
pub const CODES: crate::deploy::adopt::Codes = crate::deploy::adopt::Codes {
    product: "Google SecOps",
    adopted: deploy::RULE_ADOPTED,
    duplicated: deploy::RULE_DUPLICATED,
    lookup_failed: deploy::RULE_LOOKUP_FAILED,
};

/// A tenant's failure (its instance, its credentials, an answer it did not
/// give): Google SecOps's code when the request that raised it names one
/// ([`CREDENTIALS_MISSING`](auth::CREDENTIALS_MISSING),
/// [`TENANT_UNAUTHORIZED`](auth::TENANT_UNAUTHORIZED)), else the connector
/// error's own (`tenant_unreachable`, `tenant_timeout`, `interrupted`, ...).
fn tenant_failure(error: impl Into<CodedError>) -> DeployError {
    error.into().into_tenant_failure()
}

/// The rule a plan payload carries: its `text`, its `name` (else the one
/// the text declares) and the `sections` written, each key one of
/// YARA-L's.
fn planned_rule(body: &Json) -> AssembledRule {
    let text = body
        .get("text")
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned();
    let name = body
        .get("name")
        .and_then(Json::as_str)
        .map(str::to_owned)
        .unwrap_or_else(|| {
            text.strip_prefix("rule ")
                .and_then(|rest| rest.split_whitespace().next())
                .unwrap_or_default()
                .to_owned()
        });
    let count = |section: &Json, key: &str| {
        section
            .get(key)
            .and_then(|value| match value {
                Json::Int(count) => usize::try_from(*count).ok(),
                _ => None,
            })
            .unwrap_or_default()
    };
    let sections = match body.get("sections") {
        Some(Json::Array(sections)) => sections
            .iter()
            .filter_map(|section| {
                let key = section.get("key").and_then(Json::as_str)?;
                let key = SECTION_KEYS.into_iter().find(|known| *known == key)?;
                Some(SectionPlace {
                    key,
                    label_line: count(section, "label_line"),
                    lines: count(section, "lines"),
                    dropped: count(section, "dropped"),
                })
            })
            .collect(),
        _ => Vec::new(),
    };
    AssembledRule {
        name,
        text,
        sections,
    }
}

/// A plan payload's `run_state` (`mask`, `body`), or `None` when it is not
/// one.
fn planned_run_state(state: &Json) -> Option<opentide_compile::google_secops::RunState> {
    Some(opentide_compile::google_secops::RunState {
        mask: state.get("mask")?.as_str()?.to_owned(),
        body: state.get("body")?.as_object()?.clone(),
    })
}

impl Platform for GoogleSecops {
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
        Some(self)
    }
}
