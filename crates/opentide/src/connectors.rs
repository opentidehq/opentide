//! Tenant operations (feature `connectors`): run a query on a tenant, check a
//! query live, deploy a compiled rule, through the platform connectors
//! (tokio and reqwest on rustls) that `opentide query`,
//! `opentide validate query --live` and `opentide deploy` run on.
//!
//! A [`Connection`] is one tenant's client, built from that tenant's own
//! configuration ([`Workspace::tenants`]): its TLS and CA settings, its
//! proxy, its timeout and retries, its credentials. Its operations are
//! `async` and need a [tokio](https://tokio.rs) runtime: `.await` them in a
//! tokio task, or run one from synchronous code with [`block_on`].
//!
//! ```no_run
//! use opentide::connectors::{self, ConnectOptions, Connection, QueryRequest, TimeWindow, Timestamp};
//!
//! let ws = opentide::Workspace::open("path/to/workspace", &opentide::Options::default())?;
//! let tenant = &ws.tenants("splunk")?[0];
//! let connection = Connection::open(tenant, &ConnectOptions::default())?;
//! let request = QueryRequest::new("index=main | head 5", "spl", TimeWindow::check(Timestamp::now()));
//! let outcome = connectors::block_on(connection.query(&request))??;
//! println!("{} rows", outcome.rows.len());
//! # Ok::<(), opentide::Error>(())
//! ```
//!
//! A query saves nothing on the tenant. A platform that cannot do an
//! operation (CrowdStrike, Bitdefender and Sysdig cannot check a query live,
//! Sysdig runs no queries) answers it
//! with [`Error::Connector`] and the code `operation_unsupported`, never with
//! a faked result. A whole deploy run (the plan, the deployment state, the
//! retirements) is the command line's `deploy` (`cli::run_json`); a
//! [`Connection`] deploys one compiled rule.

use std::collections::BTreeMap;
use std::future::Future;
use std::time::Duration;

use opentide_connectors::connector::TenantState;
use opentide_connectors::credentials::Mode;
use opentide_connectors::{
    ConnectorError, Environment, HttpClient, HttpSettings, Platform, Registry, Tenant,
};
use tokio_util::sync::CancellationToken;

use crate::{Error, Workspace};

pub use jiff::Timestamp;
/// A value of a [`Row`]: JSON that keeps its keys' order (`serde_json`'s map
/// sorts them), as the tenant returned it.
pub use opentide_compile::Json;
pub use opentide_connectors::connector::{
    Completeness, DEFAULT_LIMIT, DEFAULT_QUERY_TIMEOUT, DeployError, DeployEvent, DeployFailure,
    DeployOutcome, DeployRequest, DeployScope, DeployWarning, LiveCheck, MAX_QUERY_LIMIT,
    Operation, QueryColumn, QueryOutcome, QueryRequest, Row, TimeWindow,
};
/// A Sysdig binding as deployment state records it beside the rule id
/// ([`DeployRequest::recorded`], [`DeployOutcome::sysdig`]): the rule's
/// name, the policies deploy put it in, and the rule a replacement retires.
pub use opentide_workspace::state::sysdig::{Recorded, Replaced, SysdigBinding};

/// The code of an operation the platform's connector does not have (a live
/// check on CrowdStrike), or of a platform without a connector.
pub const OPERATION_UNSUPPORTED: &str = "operation_unsupported";

/// Refuses a `limit` outside 1 to [`MAX_QUERY_LIMIT`], as `opentide query
/// --limit` refuses it: before anything is sent.
fn check_limit(request: &QueryRequest) -> Result<(), Error> {
    if (1..=MAX_QUERY_LIMIT).contains(&request.limit) {
        return Ok(());
    }
    Err(Error::Usage {
        code: "usage_invalid_value",
        message: format!(
            "limit must be between 1 and {MAX_QUERY_LIMIT}, not {}",
            request.limit
        ),
    })
}

/// The platforms with a connector, in the order opentide lists them.
///
/// ```
/// assert!(opentide::connectors::platforms().contains(&"splunk"));
/// ```
pub fn platforms() -> Vec<&'static str> {
    // The built-in platforms, in `builtin()`'s order: a registry's ids
    // borrow from it, since a plugin's is its own (UC-4.5).
    opentide_connectors::plugin::BUILTIN.to_vec()
}

/// What a platform's connector can do.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub struct Capabilities {
    /// [`Connection::deploy`].
    pub deploy: bool,
    /// [`Connection::validate_query`] (`validate query --live`).
    pub live_validation: bool,
    /// [`Connection::query`] (`opentide query`).
    pub query: bool,
}

/// What the connector of `platform` can do; `None` for a platform without
/// one.
///
/// ```
/// let crowdstrike = opentide::connectors::capabilities("crowdstrike").unwrap();
/// assert!(crowdstrike.query && !crowdstrike.live_validation);
/// assert_eq!(opentide::connectors::capabilities("nowhere"), None);
/// ```
pub fn capabilities(platform: &str) -> Option<Capabilities> {
    opentide_connectors::builtin()
        .get(platform)
        .map(capabilities_of)
}

fn capabilities_of(platform: &dyn Platform) -> Capabilities {
    Capabilities {
        deploy: platform.deployer().is_some(),
        live_validation: platform.live_validator().is_some(),
        query: platform.query_runner().is_some(),
    }
}

/// A tenant as the workspace configures it: an entry of `[[tenants]]` in
/// `.opentide/configurations/platforms/<platform>.toml`, its `setup` as
/// written (`$NAME` credentials unresolved). Its `Debug` names the setup's
/// keys, never their values.
#[derive(Clone, PartialEq)]
pub struct TenantConfig {
    platform: String,
    name: String,
    setup: opentide_compile::json::Object,
    /// `[tenants.backtest]`: the credentials a backtest reads in place of
    /// `setup`'s (`None`: the tenant has none, or was configured in code
    /// without one).
    backtest: Option<opentide_compile::json::Object>,
    /// The platform's `[[modifiers]]` of the workspace: a backtest measures
    /// the rule as a deploy sends it to this tenant, as the command does.
    modifiers: opentide_compile::modifiers::Modifiers,
    /// The workspace's `exclusions.toml`, which a backtest compiles in.
    exclusions: std::sync::Arc<opentide_schema::configuration::exclusions::WorkspaceExclusions>,
}

impl TenantConfig {
    /// The tenant `name` of `platform` with its `setup` table: a tenant
    /// configured in code rather than in the workspace.
    ///
    /// ```
    /// let tenant = opentide::connectors::TenantConfig::new(
    ///     "harfanglab",
    ///     "lab",
    ///     [("url", "https://hl.example"), ("api_token", "$HL_TOKEN"), ("type", "Sigma")],
    /// );
    /// assert_eq!((tenant.platform(), tenant.name()), ("harfanglab", "lab"));
    /// ```
    pub fn new<K: Into<String>, V: Into<String>>(
        platform: impl Into<String>,
        name: impl Into<String>,
        setup: impl IntoIterator<Item = (K, V)>,
    ) -> Self {
        Self {
            platform: platform.into(),
            name: name.into(),
            setup: setup
                .into_iter()
                .map(|(key, value)| (key.into(), opentide_compile::Json::Str(value.into())))
                .collect(),
            backtest: None,
            modifiers: opentide_compile::modifiers::Modifiers::empty(),
            exclusions: std::sync::Arc::default(),
        }
    }

    /// The same tenant with `[tenants.backtest]`'s `credentials`: for a
    /// backtest, they replace the `setup`'s credential keys (a read-only
    /// credential, so that CI holds no write scope for a backtest), as
    /// `opentide backtest` reads the tenant's table. A tenant of
    /// [`Workspace::tenants`] carries its table already; a tenant built from
    /// raw credentials backtests with those.
    ///
    /// ```
    /// let tenant = opentide::connectors::TenantConfig::new(
    ///     "sentinel_one",
    ///     "soc",
    ///     [("url", "https://s1.example"), ("api_token", "$S1_WRITE")],
    /// )
    /// .with_backtest([("api_token", "$S1_READ")]);
    /// assert_eq!(tenant.backtest_keys().collect::<Vec<_>>(), ["api_token"]);
    /// ```
    #[must_use]
    pub fn with_backtest<K: Into<String>, V: Into<String>>(
        mut self,
        credentials: impl IntoIterator<Item = (K, V)>,
    ) -> Self {
        self.backtest = Some(
            credentials
                .into_iter()
                .map(|(key, value)| (key.into(), opentide_compile::Json::Str(value.into())))
                .collect(),
        );
        self
    }

    /// Sets `native_jobs` of its `[tenants.backtest]` table (Datadog only:
    /// whether a backtest may start the platform's historical job, which
    /// writes). `with_backtest` takes strings, and the table refuses the
    /// string `"true"`, so a Datadog tenant built in code sets it here; one
    /// from a workspace carries the file's own boolean. Another platform's
    /// table with `native_jobs` is refused when a backtest opens it.
    ///
    /// ```
    /// let tenant = opentide::connectors::TenantConfig::new(
    ///     "datadog",
    ///     "prod",
    ///     [("api_key", "$DD_WRITE"), ("app_key", "$DD_APP")],
    /// )
    /// .with_backtest([("api_key", "$DD_READ"), ("app_key", "$DD_READ_APP")])
    /// .with_native_jobs(true);
    /// assert_eq!(
    ///     tenant.backtest_keys().collect::<Vec<_>>(),
    ///     ["api_key", "app_key", "native_jobs"]
    /// );
    /// ```
    #[must_use]
    pub fn with_native_jobs(mut self, allowed: bool) -> Self {
        self.backtest.get_or_insert_with(Default::default).insert(
            "native_jobs".to_owned(),
            opentide_compile::Json::Bool(allowed),
        );
        self
    }

    /// The keys of its `[tenants.backtest]` table, in name order; empty when
    /// it has none. Never their values.
    pub fn backtest_keys(&self) -> impl Iterator<Item = &str> {
        let mut keys: Vec<&str> = self
            .backtest
            .iter()
            .flat_map(|table| table.keys().map(String::as_str))
            .collect();
        keys.sort_unstable();
        keys.into_iter()
    }

    /// The platform's identifier (`splunk`, `sentinel`).
    pub fn platform(&self) -> &str {
        &self.platform
    }

    /// The tenant's name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The keys of its `setup`, in name order.
    pub fn setup_keys(&self) -> impl Iterator<Item = &str> {
        let mut keys: Vec<&str> = self.setup.keys().map(String::as_str).collect();
        keys.sort_unstable();
        keys.into_iter()
    }
}

impl std::fmt::Debug for TenantConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TenantConfig")
            .field("platform", &self.platform)
            .field("name", &self.name)
            .field("setup", &self.setup_keys().collect::<Vec<_>>())
            .field("backtest", &self.backtest_keys().collect::<Vec<_>>())
            .finish_non_exhaustive()
    }
}

impl Workspace {
    /// The tenants the workspace configures for `platform`, in file order;
    /// empty when it configures none.
    ///
    /// ```
    /// let ws = opentide::Workspace::from_files(
    ///     "/ws",
    ///     [(
    ///         ".opentide/configurations/platforms/splunk.toml",
    ///         "[platform]\nenabled = true\n[[tenants]]\nname = \"prod\"\n[tenants.setup]\nurl = \"$SPLUNK_URL\"\n",
    ///     )],
    /// )?;
    /// let tenants = ws.tenants("splunk")?;
    /// assert_eq!(tenants[0].name(), "prod");
    /// assert!(ws.tenants("elastic")?.is_empty());
    /// assert_eq!(ws.tenants("splunck").unwrap_err().code(), "usage_invalid_choice");
    ///
    /// // A tenant's `manual` of the wrong type is refused, naming the file and the key.
    /// let faulty = opentide::Workspace::from_files(
    ///     "/ws",
    ///     [(
    ///         ".opentide/configurations/platforms/splunk.toml",
    ///         "[platform]\nenabled = true\n[[tenants]]\nname = \"prod\"\nmanual = \"no\"\n",
    ///     )],
    /// )?;
    /// let refused = faulty.tenants("splunk").unwrap_err();
    /// assert_eq!(refused.code(), "schema_validation");
    /// assert!(refused.to_string().starts_with("platforms/splunk.toml: tenants.0.manual:"));
    /// # Ok::<(), opentide::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::Usage`] (`usage_invalid_choice`) for a `platform` the command
    /// line's `--platform` refuses: neither built in nor a loaded platform
    /// plugin's. [`Error::Configuration`] when the platform's file holds
    /// a key of the wrong type (`schema_validation`) or one opentide does not
    /// know (`unknown_key`), naming the file and the key.
    pub fn tenants(&self, platform: &str) -> Result<Vec<TenantConfig>, Error> {
        crate::workspace::known_platform(platform)?;
        let config = opentide_compile::config::Config::for_platform(
            &self.inner().configuration().resolved,
            platform,
        )
        .map_err(|error| Error::Configuration {
            code: error.code(),
            message: error.to_string(),
        })?;
        Ok(opentide_connectors::tenant::configured(&config, platform)
            .into_iter()
            .zip(config.tenants(platform))
            .map(|((name, setup), listed)| TenantConfig {
                platform: platform.to_owned(),
                name,
                setup,
                backtest: listed.backtest.as_object().cloned(),
                modifiers: config.modifiers(platform).clone(),
                exclusions: std::sync::Arc::clone(&config.exclusions),
            })
            .collect())
    }
}

/// How [`Connection::open`] reaches a tenant.
///
/// ```
/// let options = opentide::connectors::ConnectOptions::default()
///     .environment([("SPLUNK_TOKEN", "t0ken")])
///     .proxy("http://proxy.internal:3128");
/// assert_eq!(options.proxy.as_deref(), Some("http://proxy.internal:3128"));
/// ```
#[derive(Clone, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct ConnectOptions {
    /// The environment the tenant's `$NAME` credentials, `ssl`, CA bundles
    /// (`SSL_CERT_FILE`, `REQUESTS_CA_BUNDLE`, `CURL_CA_BUNDLE`) and proxies
    /// (`OPENTIDE_PROXY`, `HTTPS_PROXY`, `NO_PROXY`, ...) are read from, and
    /// Google SecOps's Application Default Credentials
    /// (`GOOGLE_APPLICATION_CREDENTIALS`, gcloud's well-known file under
    /// `CLOUDSDK_CONFIG` or `HOME`, `GCE_METADATA_HOST`). `None`: the
    /// process's, read when the connection opens.
    pub environment: Option<BTreeMap<String, String>>,
    /// The proxy every request goes through (`--proxy`), before the
    /// environment's.
    pub proxy: Option<String>,
    /// How long a tenant may take to answer a read in a query or a live
    /// check, for the platforms whose client takes the caller's (Elastic,
    /// Splunk, Carbon Black Cloud, Sentinel, Google SecOps); the others keep
    /// their own. A deploy reads for `opentide deploy`'s timeout instead.
    /// Default: [`DEFAULT_QUERY_TIMEOUT`].
    pub timeout: Option<Duration>,
}

impl std::fmt::Debug for ConnectOptions {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // The environment holds credentials: its names only.
        f.debug_struct("ConnectOptions")
            .field(
                "environment",
                &self
                    .environment
                    .as_ref()
                    .map(|vars| vars.keys().collect::<Vec<_>>()),
            )
            .field("proxy", &self.proxy)
            .field("timeout", &self.timeout)
            .finish()
    }
}

impl ConnectOptions {
    /// Reads credentials (Google SecOps's Application Default Credentials
    /// too: `GOOGLE_APPLICATION_CREDENTIALS`, gcloud's well-known file under
    /// `CLOUDSDK_CONFIG` or `HOME`, `GCE_METADATA_HOST`), CA bundles and
    /// proxies from `vars` instead of the process's environment; `vars`
    /// that name none of Google SecOps's leave it the metadata server.
    pub fn environment<K: Into<String>, V: Into<String>>(
        mut self,
        vars: impl IntoIterator<Item = (K, V)>,
    ) -> Self {
        self.environment = Some(
            vars.into_iter()
                .map(|(key, value)| (key.into(), value.into()))
                .collect(),
        );
        self
    }

    /// Sends every request through `proxy`.
    pub fn proxy(mut self, proxy: impl Into<String>) -> Self {
        self.proxy = Some(proxy.into());
        self
    }

    /// Gives a tenant `timeout` to answer a read in a query or a live check.
    pub fn timeout(mut self, timeout: Duration) -> Self {
        self.timeout = Some(timeout);
        self
    }
}

/// One tenant's client: its HTTP clients, built from the tenant's own
/// settings (never another tenant's), its resolved credentials, and the
/// platform's connector. Queries and live checks read for the
/// [`ConnectOptions::timeout`]; a deploy reads for the timeout `opentide
/// deploy` reads for ([`opentide_connectors::deploy_http_settings`]). Secrets never reach a message, a log or a `Debug`.
///
/// It is `Send + Sync`: one connection serves many operations, at once or in
/// turn, and keeps what the platform reuses between them (a sign-in token).
pub struct Connection {
    platform: String,
    tenant: Tenant,
    http: HttpClient,
    /// The tenant and its client as a deploy reaches it: the same
    /// credentials and TLS, `opentide deploy`'s timeout and retries.
    deploy: (Tenant, HttpClient),
    /// What `Deployer::begin` read of the tenant, and when: handed to every
    /// request that carries no state of its own, so a platform reads the
    /// tenant once per run of deploys, not once per rule (Sysdig's policy
    /// listing, Graylog's version). It is kept for [`TENANT_STATE_TTL`] and
    /// dropped when a deploy finds a policy missing from it, so a
    /// long-lived connection does not read the tenant as it was at its
    /// first deploy for good.
    begun: tokio::sync::Mutex<Option<(std::time::Instant, TenantState)>>,
    registry: Registry,
    cancel: CancellationToken,
    /// What a backtest's client is built from: the environment and proxy the
    /// connection opened with, and the tenant's `setup` as configured (what a
    /// rule's schedule is extracted with).
    backtest: BacktestSource,
}

/// See [`Connection`]'s `backtest` field.
struct BacktestSource {
    environment: Environment,
    proxy: Option<String>,
    setup: opentide_compile::Json,
    /// The tenant's `[tenants.backtest]` table, when it has one.
    table: Option<opentide_compile::json::Object>,
    /// The platform's `[[modifiers]]`, as the workspace lists them.
    modifiers: opentide_compile::modifiers::Modifiers,
    /// The workspace's `exclusions.toml`.
    exclusions: std::sync::Arc<opentide_schema::configuration::exclusions::WorkspaceExclusions>,
    /// The tenant's own `setup` was opened without its credential, because
    /// the `[tenants.backtest]` table supplies the backtest's: a query, a
    /// check or a deploy fails until it is set.
    setup_unset: bool,
    /// The tenant as configured, for the error such an operation names.
    configured: TenantConfig,
}

impl std::fmt::Debug for Connection {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Connection")
            .field("platform", &self.platform)
            .field("tenant", &self.tenant.label.tenant)
            .finish_non_exhaustive()
    }
}

impl Connection {
    /// Connects to `tenant`: resolves its credentials (an unset `$NAME` is
    /// an error naming the variable) and builds its client. Nothing is sent
    /// until an operation runs.
    ///
    /// # Errors
    ///
    /// [`Error::Connector`]: `operation_unsupported` for a platform without
    /// a connector, `credential_unset` for an unset `$NAME`,
    /// `tenant_setup_invalid` for a setup the client cannot use (an `ssl`
    /// that is not a boolean, a CA bundle or proxy that does not read).
    pub fn open(tenant: &TenantConfig, options: &ConnectOptions) -> Result<Self, Error> {
        let environment = match &options.environment {
            Some(vars) => Environment::from_pairs(vars.clone()),
            None => Environment::process(),
        };
        // Every connector reads this environment, Google SecOps's
        // Application Default Credentials too.
        let registry = opentide_connectors::builtin_with(&environment);
        if registry.get(&tenant.platform).is_none() {
            return Err(unsupported(tenant, "has no connector"));
        }
        let settings = opentide_connectors::http_settings(
            &tenant.platform,
            options.timeout.unwrap_or(DEFAULT_QUERY_TIMEOUT),
        );
        // A tenant whose `[tenants.backtest]` supplies the credential a
        // backtest signs in with (a read-only one, the only secret CI holds)
        // opens without the `setup`'s: the operations that need it say so
        // when they run ([`Connection::ready`]).
        let (resolved, setup_unset) = match Tenant::from_setup(
            &tenant.platform,
            &tenant.name,
            &tenant.setup,
            &environment,
            Mode::Required,
            &settings,
        ) {
            Ok(resolved) => (resolved, false),
            Err(ConnectorError::MissingCredential { .. }) if tenant.backtest.is_some() => (
                Tenant::from_setup(
                    &tenant.platform,
                    &tenant.name,
                    &tenant.setup,
                    &environment,
                    Mode::Counting,
                    &settings,
                )
                .map_err(Error::from)?,
                true,
            ),
            Err(error) => return Err(Error::from(error)),
        };
        let http = HttpClient::new(
            &resolved.label,
            &resolved.http,
            &environment,
            options.proxy.as_deref(),
        )
        .map_err(Error::from)?;
        let mut deployed = resolved.clone();
        deployed.http = HttpSettings {
            tls: resolved.http.tls.clone(),
            ..opentide_connectors::deploy_http_settings(&tenant.platform)
        };
        let deploy_http = HttpClient::new(
            &deployed.label,
            &deployed.http,
            &environment,
            options.proxy.as_deref(),
        )
        .map_err(Error::from)?;
        Ok(Self {
            platform: tenant.platform.clone(),
            tenant: resolved,
            http,
            deploy: (deployed, deploy_http),
            begun: tokio::sync::Mutex::new(None),
            registry,
            cancel: CancellationToken::new(),
            backtest: BacktestSource {
                environment,
                proxy: options.proxy.clone(),
                setup: opentide_compile::Json::Object(tenant.setup.clone()),
                table: tenant.backtest.clone(),
                modifiers: tenant.modifiers.clone(),
                exclusions: tenant.exclusions.clone(),
                setup_unset,
                configured: tenant.clone(),
            },
        })
    }

    /// The platform's identifier.
    pub fn platform(&self) -> &str {
        &self.platform
    }

    /// The tenant's name.
    pub fn tenant(&self) -> &str {
        &self.tenant.label.tenant
    }

    /// What this tenant's connector can do.
    pub fn capabilities(&self) -> Capabilities {
        self.connector().map_or(
            Capabilities {
                deploy: false,
                live_validation: false,
                query: false,
            },
            capabilities_of,
        )
    }

    /// A handle that cancels this connection's operations from elsewhere
    /// (another task, a Ctrl-C handler).
    pub fn canceller(&self) -> Canceller {
        Canceller(self.cancel.clone())
    }

    fn connector(&self) -> Option<&dyn Platform> {
        self.registry.get(&self.platform)
    }

    fn context(&self) -> opentide_connectors::connector::TenantContext<'_> {
        opentide_connectors::connector::TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }

    /// What every operation that signs in with the tenant's `setup` checks
    /// first: that its credential is set. A connection opened for a backtest
    /// alone (the `[tenants.backtest]` credential set, the `setup`'s not) fails
    /// here with the `credential_unset` the open deferred, naming the variable.
    fn ready(&self) -> Result<(), Error> {
        if !self.backtest.setup_unset {
            return Ok(());
        }
        let tenant = &self.backtest.configured;
        Tenant::from_setup(
            &tenant.platform,
            &tenant.name,
            &tenant.setup,
            &self.backtest.environment,
            Mode::Required,
            &self.tenant.http,
        )
        .map(|_| ())
        .map_err(Error::from)
    }

    pub(crate) fn backtester(&self) -> Option<&dyn opentide_connectors::backtest::Backtester> {
        self.connector().and_then(Platform::backtester)
    }

    pub(crate) fn unsupported_error(&self, what: &str) -> Error {
        self.unsupported(what)
    }

    pub(crate) fn modifiers(&self) -> &opentide_compile::modifiers::Modifiers {
        &self.backtest.modifiers
    }

    pub(crate) fn exclusions(
        &self,
    ) -> &opentide_schema::configuration::exclusions::WorkspaceExclusions {
        &self.backtest.exclusions
    }

    pub(crate) fn setup_json(&self) -> &opentide_compile::Json {
        &self.backtest.setup
    }

    pub(crate) fn cancel_ref(&self) -> &CancellationToken {
        &self.cancel
    }

    /// The tenant and a client that waits as long as the platform's
    /// backtester lets one request wait, through the proxy and environment the
    /// connection opened with (`opentide_connectors::backtest_connection`).
    pub(crate) fn backtest_tenant(
        &self,
    ) -> Result<(Tenant, HttpClient, opentide_connectors::tenant::Backtest), Error> {
        let opentide_compile::Json::Object(setup) = &self.backtest.setup else {
            return Err(Error::Usage {
                code: "usage_invalid_value",
                message: "the tenant's setup is not a table".to_owned(),
            });
        };
        let (tenant, http, held) = opentide_connectors::backtest_connection(
            &self.platform,
            &self.tenant.label.tenant,
            setup,
            self.backtest.table.as_ref(),
            &self.backtest.environment,
            &self.tenant.http,
            self.backtest.proxy.as_deref(),
        )
        .map_err(Error::from)?;
        Ok((tenant, http, held))
    }

    fn unsupported(&self, what: &str) -> Error {
        Error::Connector {
            code: OPERATION_UNSUPPORTED,
            platform: self.platform.clone(),
            tenant: self.tenant().to_owned(),
            message: format!("{} {what}", self.platform),
            detail: None,
        }
    }

    /// Runs `request` on the tenant (`opentide query`) and returns its rows,
    /// at most `request.limit` (`truncated` when there were more). Nothing
    /// is saved on the tenant; a search this stops waiting for (cancelled,
    /// dropped) is stopped on the tenant where the API allows it.
    ///
    /// # Errors
    ///
    /// [`Error::Connector`]: `tenant_refused` when the tenant refuses the
    /// query (its message, the vendor's in `detail`), `query_timed_out`,
    /// `tenant_unreachable`, `authentication_failed`, `interrupted`, ...
    /// (the table on [`Error`]); `operation_unsupported` on a platform
    /// without a query runner (Sysdig). [`Error::Usage`]
    /// (`usage_invalid_value`) when `request.limit` is not between 1 and
    /// [`MAX_QUERY_LIMIT`], as the command line's `--limit` refuses it;
    /// nothing is sent then.
    pub async fn query(&self, request: &QueryRequest) -> Result<QueryOutcome, Error> {
        self.ready()?;
        check_limit(request)?;
        let runner = self
            .connector()
            .and_then(Platform::query_runner)
            .ok_or_else(|| self.unsupported("has no query runner"))?;
        Ok(runner.run(self.context(), request).await?)
    }

    /// Measures `rule` on the tenant (`opentide backtest`): what it would have
    /// raised over `options`' window, counted on the tenant's own data, and
    /// graded against `options`' budget. Read-only: it searches, previews and
    /// tests, and writes nothing on the tenant. The connection's bounds are
    /// the command's: `max_queries_per_rule`, `timeout`, the platform's
    /// concurrency and pace (shared by every backtest of the process). A
    /// backtest this stops waiting for (cancelled, dropped) stops its searches
    /// where the API allows. A tenant from a workspace backtests with its
    /// `[tenants.backtest]` credentials when it has them (they replace the
    /// `setup`'s credential keys for backtests only), as the command does; a
    /// tenant built from raw credentials uses those. An unset variable of the
    /// table is `credential_unset`, naming it.
    ///
    /// # Errors
    ///
    /// [`Error::Connector`]: `operation_unsupported` on a platform or a rule
    /// type with no backtest, `not_modelled` for a part not filled in yet,
    /// `tenant_unreachable`, `authentication_failed`, `tenant_refused` (a
    /// query the tenant rejected), `interrupted`, ... (the table on
    /// [`Error`]). [`Error::Usage`] (`usage_invalid_value`) for an invalid
    /// window or a rule with nothing to search. A tenant that answers part of
    /// the way is not an error: the result is `incomplete`, with its
    /// `lower_bound`.
    pub async fn backtest(
        &self,
        rule: &crate::backtest::Rule,
        options: &crate::backtest::BacktestOptions,
    ) -> Result<crate::backtest::BacktestResult, Error> {
        crate::backtest::measure(self, rule, options, None).await
    }

    /// [`Connection::backtest`] that `cancel` stops, this backtest alone (the
    /// connection's other operations run on; [`Connection::canceller`] stops
    /// them all). Cancelling does not drop the backtest: it stops its
    /// searches where the API allows and **runs the platform's cleanup before
    /// it settles** (a Datadog historical job is cancelled and deleted), then
    /// fails with `interrupted`. A job the cleanup could not delete in its
    /// bound is named: the error is [`Error::Backtest`], whose `jobs` the
    /// caller must tell its user about. Await the call after cancelling, or
    /// the cleanup is left to the background (`opentide_connectors`' pending
    /// jobs, which a hard exit prints).
    ///
    /// # Errors
    ///
    /// As [`Connection::backtest`].
    pub async fn backtest_until(
        &self,
        rule: &crate::backtest::Rule,
        options: &crate::backtest::BacktestOptions,
        cancel: &crate::backtest::BacktestCancel,
    ) -> Result<crate::backtest::BacktestResult, Error> {
        crate::backtest::measure(self, rule, options, Some(cancel)).await
    }

    /// Checks `request` on the tenant (`opentide validate query --live`): by
    /// default a search for one row over its window, which
    /// [`TimeWindow::check`] sets to the minute before now. A query the
    /// tenant accepts returns a [`LiveCheck`]; its `errors` are why
    /// validation still fails it (Defender's required columns).
    ///
    /// # Errors
    ///
    /// [`Error::Connector`]: `tenant_refused` when the tenant refuses the
    /// query, and the other codes of [`Connection::query`];
    /// `operation_unsupported` on a platform that cannot check a query live
    /// (CrowdStrike, HarfangLab, Sysdig): never a faked verdict.
    /// [`Error::Usage`] (`usage_invalid_value`) for a `limit` outside 1 to
    /// [`MAX_QUERY_LIMIT`], before anything is sent.
    pub async fn validate_query(&self, request: &QueryRequest) -> Result<LiveCheck, Error> {
        self.ready()?;
        check_limit(request)?;
        let validator = self
            .connector()
            .and_then(Platform::live_validator)
            .ok_or_else(|| self.unsupported("cannot check a query live"))?;
        Ok(validator.validate(self.context(), request).await?)
    }

    /// Applies `request` to the tenant: creates, updates, disables or
    /// deletes one rule from the body `opentide-compile` wrote (a deploy
    /// plan's payload for this tenant), sent as its bytes. Returns the
    /// platform's identifier of the rule, which a deploy keeps in deployment
    /// state.
    ///
    /// # Errors
    ///
    /// [`Error::Deploy`] when the deploy failed: `tenant_refused` when the
    /// tenant refuses the rule, and the other codes of [`Connection::query`],
    /// with its scope (the rule, or the whole tenant), the HTTP status when
    /// the tenant gave one, and its fields. [`Error::Connector`]:
    /// `interrupted`, and
    /// `operation_unsupported` on a platform without a deployer, which no
    /// built-in platform is.
    pub async fn deploy(&self, request: &DeployRequest) -> Result<DeployOutcome, Error> {
        self.ready()?;
        let deployer = self
            .connector()
            .and_then(Platform::deployer)
            .ok_or_else(|| self.unsupported("has no deployer"))?;
        let (tenant, http) = &self.deploy;
        let cx = opentide_connectors::connector::TenantContext {
            tenant,
            http,
            cancel: &self.cancel,
        };
        let (state, reused) = self.tenant_state(deployer, cx).await?;
        let outcome = self.deploy_with(deployer, cx, request, &state).await;
        // A policy the kept listing lacks may have been made since: list once
        // more before failing the rule. Only a failure before any write is
        // retried (`partial` is none), so nothing is sent twice.
        if reused
            && let Err(error) = &outcome
            && error.failure.code == opentide_connectors::sysdig::POLICY_MISSING
            && error.partial.is_none()
        {
            *self.begun.lock().await = None;
            let (state, _) = self.tenant_state(deployer, cx).await?;
            return self
                .deploy_with(deployer, cx, request, &state)
                .await
                .map_err(Error::from);
        }
        outcome.map_err(Error::from)
    }

    /// The tenant's state: the kept one while it is fresh, else a new
    /// `begin` (a failed begin is not kept). `true` when it was kept.
    async fn tenant_state(
        &self,
        deployer: &dyn opentide_connectors::connector::Deployer,
        cx: opentide_connectors::connector::TenantContext<'_>,
    ) -> Result<(TenantState, bool), Error> {
        let mut begun = self.begun.lock().await;
        if let Some((at, state)) = begun.as_ref()
            && is_fresh(at.elapsed())
        {
            return Ok((state.clone(), true));
        }
        let state = deployer.begin(cx).await.map_err(Error::from)?;
        *begun = Some((std::time::Instant::now(), state.clone()));
        Ok((state, false))
    }

    async fn deploy_with(
        &self,
        deployer: &dyn opentide_connectors::connector::Deployer,
        cx: opentide_connectors::connector::TenantContext<'_>,
        request: &DeployRequest,
        state: &TenantState,
    ) -> Result<DeployOutcome, opentide_connectors::connector::DeployError> {
        if request.state == TenantState::none() && *state != TenantState::none() {
            let request = request.clone().with_state(state.clone());
            return deployer.deploy(cx, &request).await;
        }
        deployer.deploy(cx, request).await
    }
}

/// How long a [`Connection`] keeps what it read of the tenant at its first
/// deploy (a Sysdig tenant's policies) before it reads it again.
const TENANT_STATE_TTL: Duration = Duration::from_secs(60);

/// Whether state read `age` ago is still kept: strictly younger than
/// [`TENANT_STATE_TTL`].
fn is_fresh(age: Duration) -> bool {
    age < TENANT_STATE_TTL
}

/// Cancels a [`Connection`]'s operations: the one running stops with the
/// code `interrupted` (a search stopped on the tenant where the API allows
/// it), and so does every later one. Cloning it is cheap.
#[derive(Debug, Clone)]
pub struct Canceller(CancellationToken);

impl Canceller {
    /// Cancels.
    pub fn cancel(&self) {
        self.0.cancel();
    }

    /// Whether [`Canceller::cancel`] was called.
    pub fn is_cancelled(&self) -> bool {
        self.0.is_cancelled()
    }
}

/// Runs `work` (a [`Connection`]'s operation) to completion on the
/// process's tokio runtime, for a synchronous caller. Call it outside any
/// async runtime, a `spawn_blocking` thread of one of yours included (a thread that
/// has a runtime's handle may be driving it, and blocking there would
/// panic); inside one, await the operation instead.
///
/// # Errors
///
/// [`Error::Connector`] with the code `runtime_unavailable` when the runtime
/// cannot start, or when called from a thread that drives async work (inside
/// a runtime), where blocking is refused rather than tokio's panic.
pub fn block_on<F: Future>(work: F) -> Result<F::Output, Error> {
    opentide_connectors::runtime::block_on(work).map_err(|message| Error::Connector {
        code: RUNTIME_UNAVAILABLE,
        platform: String::new(),
        tenant: String::new(),
        message: message.to_string(),
        detail: None,
    })
}

/// The process's tokio runtime, the one [`block_on`] drives: started by its
/// first caller and never dropped. For the language bindings, which await
/// the operations on it (Node's promises, Python's awaitables), so that a
/// process starts one runtime whichever way it reaches a tenant (#1558).
///
/// # Errors
///
/// [`Error::Connector`] with the code `runtime_unavailable`: the runtime
/// cannot start.
#[doc(hidden)]
pub fn runtime() -> Result<&'static tokio::runtime::Runtime, Error> {
    opentide_connectors::runtime::shared().map_err(|message| Error::Connector {
        code: RUNTIME_UNAVAILABLE,
        platform: String::new(),
        tenant: String::new(),
        message: message.to_string(),
        detail: None,
    })
}

/// The code of [`block_on`]'s failure to start its runtime.
pub const RUNTIME_UNAVAILABLE: &str = "runtime_unavailable";

fn unsupported(tenant: &TenantConfig, what: &str) -> Error {
    Error::Connector {
        code: OPERATION_UNSUPPORTED,
        platform: tenant.platform.clone(),
        tenant: tenant.name.clone(),
        message: format!("{} {what}", tenant.platform),
        detail: None,
    }
}

impl From<opentide_connectors::connector::DeployError> for Error {
    /// A failed deploy as [`Error::Deploy`]; an interrupt stays the
    /// connector's `interrupted`.
    fn from(error: opentide_connectors::connector::DeployError) -> Self {
        use opentide_connectors::connector::DeployScope;
        if error.is_interrupted() {
            return error.into_connector().into();
        }
        let failure = &error.failure;
        let field = |key: &str| failure.field(key).unwrap_or_default().to_owned();
        Self::Deploy(Box::new(crate::error::DeployFailed {
            code: failure.code,
            scope: match error.scope {
                DeployScope::Rule => crate::error::FailureScope::Rule,
                _ => crate::error::FailureScope::Tenant,
            },
            platform: field("platform"),
            tenant: field("tenant"),
            message: failure.message.clone(),
            detail: failure.field("detail").map(str::to_owned),
            status: failure.status,
            fields: failure.fields.clone(),
            partial: error.partial,
            more_failures: error.more,
        }))
    }
}

impl From<ConnectorError> for Error {
    fn from(error: ConnectorError) -> Self {
        let message = error.to_string();
        let (code, platform, tenant, detail) = match error {
            ConnectorError::Unreachable {
                platform, tenant, ..
            } => ("tenant_unreachable", platform, tenant, None),
            ConnectorError::Timeout {
                platform, tenant, ..
            } => ("tenant_timeout", platform, tenant, None),
            ConnectorError::Answer {
                platform, tenant, ..
            } => ("tenant_answer_invalid", platform, tenant, None),
            ConnectorError::Setup {
                platform, tenant, ..
            } => ("tenant_setup_invalid", platform, tenant, None),
            ConnectorError::MissingCredential {
                platform, tenant, ..
            } => ("credential_unset", platform, tenant, None),
            ConnectorError::Crashed {
                platform, tenant, ..
            } => ("connector_crashed", platform, tenant, None),
            ConnectorError::Refused {
                platform,
                tenant,
                detail,
                ..
            } => ("tenant_refused", platform, tenant, detail),
            ConnectorError::Authentication {
                platform,
                tenant,
                detail,
                ..
            } => ("authentication_failed", platform, tenant, detail),
            ConnectorError::Forbidden {
                platform,
                tenant,
                detail,
                ..
            } => ("authentication_failed", platform, tenant, detail),
            ConnectorError::Unsupported {
                platform, tenant, ..
            } => ("operation_unsupported", platform, tenant, None),
            ConnectorError::QueryTimedOut {
                platform,
                tenant,
                detail,
                ..
            } => ("query_timed_out", platform, tenant, detail),
            ConnectorError::Inconclusive {
                platform,
                tenant,
                detail,
                ..
            } => ("query_inconclusive", platform, tenant, detail),
            ConnectorError::Gateway {
                platform, tenant, ..
            } => ("tenant_gateway", platform, tenant, None),
            ConnectorError::Cancelled => ("interrupted", String::new(), String::new(), None),
            ConnectorError::NetworkUnavailable { platform, tenant } => {
                ("network_unavailable", platform, tenant, None)
            }
        };
        Self::Connector {
            code,
            platform,
            tenant,
            message,
            detail: detail.filter(|detail| !detail.is_empty()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn who() -> (String, String) {
        ("splunk".to_owned(), "prod".to_owned())
    }

    /// One error of each kind with its code.
    fn connector_error_cases(platform: &str, tenant: &str) -> [(ConnectorError, &'static str); 11] {
        let (platform, tenant) = (platform.to_owned(), tenant.to_owned());
        [
            (
                ConnectorError::Unreachable {
                    platform: platform.clone(),
                    tenant: tenant.clone(),
                    address: "https://splunk.example:8089".into(),
                    reason: "connection refused".into(),
                },
                "tenant_unreachable",
            ),
            (
                ConnectorError::Timeout {
                    platform: platform.clone(),
                    tenant: tenant.clone(),
                    address: "https://splunk.example:8089".into(),
                    seconds: 5,
                },
                "tenant_timeout",
            ),
            (
                ConnectorError::Answer {
                    status: None,
                    platform: platform.clone(),
                    tenant: tenant.clone(),
                    address: "https://splunk.example:8089".into(),
                    reason: "not JSON".into(),
                },
                "tenant_answer_invalid",
            ),
            (
                ConnectorError::Setup {
                    platform: platform.clone(),
                    tenant: tenant.clone(),
                    message: "url is missing".into(),
                },
                "tenant_setup_invalid",
            ),
            (
                ConnectorError::MissingCredential {
                    platform: platform.clone(),
                    tenant: tenant.clone(),
                    key: "token".into(),
                    variable: "SPLUNK_TOKEN".into(),
                },
                "credential_unset",
            ),
            (
                ConnectorError::Crashed {
                    platform: platform.clone(),
                    tenant: tenant.clone(),
                    message: "panicked".into(),
                },
                "connector_crashed",
            ),
            (
                ConnectorError::Gateway {
                    platform: platform.clone(),
                    tenant: tenant.clone(),
                    message: "a gateway answered".into(),
                    status: 504,
                },
                "tenant_gateway",
            ),
            (
                ConnectorError::QueryTimedOut {
                    platform: platform.clone(),
                    tenant: tenant.clone(),
                    message: "the search did not finish".into(),
                    detail: Some("narrow the window".into()),
                    timeout: Duration::from_secs(5),
                },
                "query_timed_out",
            ),
            (
                ConnectorError::inconclusive(
                    &platform,
                    &tenant,
                    503,
                    "HTTP 503 on prod",
                    Some("busy".into()),
                ),
                "query_inconclusive",
            ),
            (
                ConnectorError::authentication(&platform, &tenant, None, "bad token"),
                "authentication_failed",
            ),
            (
                ConnectorError::refused(&platform, &tenant, None, "refused", Some(String::new())),
                "tenant_refused",
            ),
        ]
    }

    #[test]
    fn every_connector_error_has_its_code_and_keeps_its_tenant() {
        let (platform, tenant) = who();
        let cases = connector_error_cases(&platform, &tenant);
        for (error, code) in cases {
            let message = error.to_string();
            let converted = Error::from(error);
            assert_eq!(converted.code(), code);
            assert_eq!(converted.to_string(), message);
            let Error::Connector {
                platform: on,
                tenant: at,
                detail,
                ..
            } = &converted
            else {
                panic!("{converted:?}");
            };
            assert_eq!((on, at), (&platform, &tenant));
            // An empty detail is none.
            let kept = match code {
                "query_timed_out" => Some("narrow the window"),
                "query_inconclusive" => Some("busy"),
                _ => None,
            };
            assert_eq!(detail.as_deref(), kept, "{code}");
        }
        let cancelled = Error::from(ConnectorError::Cancelled);
        assert_eq!(cancelled.code(), "interrupted");
        assert_eq!(cancelled.to_string(), "interrupted");
    }

    #[test]
    fn a_deploy_reads_for_opentide_deploys_settings_and_a_query_for_the_options() {
        for platform in opentide_schema::platforms::PLATFORMS.iter().map(|p| p.id) {
            let tenant = TenantConfig::new(platform, "t", [("url", "https://t.invalid")]);
            let options = ConnectOptions::default().timeout(Duration::from_secs(7));
            let connection = Connection::open(&tenant, &options)
                .unwrap_or_else(|error| panic!("{platform}: {error}"));
            assert_eq!(
                connection.deploy.0.http,
                opentide_connectors::deploy_http_settings(platform),
                "{platform}'s deploy"
            );
            assert_eq!(
                connection.tenant.http,
                opentide_connectors::http_settings(platform, Duration::from_secs(7)),
                "{platform}'s queries"
            );
        }
    }

    #[test]
    fn a_tenant_with_ssl_false_deploys_without_verifying_too() {
        let tenant = TenantConfig::new(
            "splunk",
            "t",
            [("url", "https://t.invalid"), ("ssl", "false")],
        );
        let connection = Connection::open(&tenant, &ConnectOptions::default())
            .unwrap_or_else(|error| panic!("{error}"));
        assert!(!connection.tenant.http.tls.verify, "queries");
        assert!(!connection.deploy.0.http.tls.verify, "a deploy");

        let verified = TenantConfig::new("splunk", "t", [("url", "https://t.invalid")]);
        let connection = Connection::open(&verified, &ConnectOptions::default())
            .unwrap_or_else(|error| panic!("{error}"));
        assert!(
            connection.deploy.0.http.tls.verify,
            "a deploy verifies by default"
        );
    }

    #[test]
    fn a_failed_deploy_keeps_what_it_did_before_failing() {
        use opentide_connectors::connector::{DeployError, DeployFailure, Operation};
        let created = DeployOutcome::new(Some("43".into()), Operation::Create);
        let error = Error::from(
            DeployError::rule(DeployFailure::new("sysdig_request_failed", "HTTP 409"))
                .with_partial(created.clone()),
        );
        let Error::Deploy(failed) = error else {
            panic!("{error:?}")
        };
        assert_eq!(failed.partial.as_deref(), Some(&created));
        let twice = Error::from(
            DeployError::rule(DeployFailure::new("google_secops_text_failed", "HTTP 400"))
                .with_more(vec![DeployFailure::new(
                    "google_secops_deployment_failed",
                    "HTTP 500",
                )]),
        );
        let Error::Deploy(twice) = twice else {
            panic!("{twice:?}")
        };
        assert_eq!(
            twice.more_failures[0].code,
            "google_secops_deployment_failed"
        );
    }

    #[test]
    fn kept_tenant_state_expires_at_its_ttl() {
        assert!(is_fresh(Duration::from_secs(59)));
        assert!(!is_fresh(TENANT_STATE_TTL));
        assert!(!is_fresh(TENANT_STATE_TTL + Duration::from_nanos(1)));
    }

    #[test]
    fn the_options_build() {
        let options = ConnectOptions::default()
            .environment([("A", "1")])
            .proxy("http://proxy:3128")
            .timeout(Duration::from_secs(9));
        assert_eq!(options.timeout, Some(Duration::from_secs(9)));
        assert_eq!(
            options.environment.as_ref().and_then(|vars| vars.get("A")),
            Some(&"1".to_owned())
        );
    }

    /// `native_jobs` set in code reaches the backtest connection's held
    /// credential, which the planner and the executor read (a Datadog job).
    #[test]
    fn native_jobs_set_in_code_reaches_the_connection_the_backtest_holds() {
        use opentide_connectors::tenant::{Native, NativeWrite};
        let env = ConnectOptions::default().environment([("DD_R", "r"), ("DD_RA", "ra")]);
        let held = |tenant: TenantConfig| {
            Connection::open(&tenant, &env)
                .unwrap()
                .backtest_tenant()
                .unwrap()
                .2
        };
        let datadog = || {
            TenantConfig::new(
                "datadog",
                "prod",
                [("api_key", "$DD_W"), ("app_key", "$DD_WA")],
            )
            .with_backtest([("api_key", "$DD_R"), ("app_key", "$DD_RA")])
        };
        let on = held(datadog().with_native_jobs(true));
        let off = held(datadog().with_native_jobs(false));
        let unset = held(datadog());
        assert!(on.native_jobs);
        assert!(!off.native_jobs);
        assert!(!unset.native_jobs);
        // A read-only credential never writes: the job falls back either way,
        // and without `native_jobs` it is not even asked for.
        assert_eq!(on.native(NativeWrite::Job), Native::FallBack);
        assert_eq!(off.native(NativeWrite::Job), Native::NotRequested);
    }
}
