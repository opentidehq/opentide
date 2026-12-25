//! opentide's tenant connectors (plan D-8, ADR 0008; UC-4.1, #831).
//!
//! One framework for every request opentide sends to a tenant or to the
//! network: the HTTP client ([`http::HttpClient`], reqwest on rustls), built
//! per tenant from that tenant's own settings, never another tenant's
//! (#742): TLS on or off, the CA bundles it trusts, the proxy it goes
//! through, its timeout and its retries. Around it: credentials resolved from
//! the environment and never printed ([`credentials`]), the connector traits
//! the platforms implement and their registry ([`connector`]), the tokio
//! runtime with a bounded fan-out over tenants and cancellation
//! ([`runtime`]) and the errors with the failure codes they map to
//! ([`error`]).
//!
//! The platforms built on it: [`crowdstrike`], [`microsoft_defender`], [`elastic`],
//! [`harfanglab`], [`sentinel_one`] and [`sysdig`] (UC-4.2, #832), the REST
//! platforms, and [`splunk`], [`carbon_black`] and [`sentinel`] (UC-4.3,
//! #833), whose vendors ship SDKs; each a client, deployer and query runner
//! that speaks its vendor's API directly, on one set of query types
//! ([`connector::QueryRequest`], [`connector::QueryOutcome`]);
//! [`builtin`] registers them, and [`plugin::with_plugins`] adds the platforms
//! a Python package registers (UC-4.5, #835) after them.
//!
//! The recorded-HTTP harness that proves what a connector sends is
//! `opentide-cassette`, a test crate.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead (its
//! `connectors` feature, and `plugins` for the plugin host).

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![cfg_attr(not(test), warn(clippy::disallowed_methods))]

use opentide_schema::platforms::PlatformId;

pub mod answer;
#[doc(hidden)]
pub mod backtest;
pub mod bitdefender;
pub mod carbon_black;
mod completeness;
pub mod connector;
pub mod credentials;
pub mod crowdstrike;
pub mod datadog;
pub mod deadline;
pub mod deploy;
pub mod drift;
pub mod elastic;
pub mod entra;
pub mod env;
pub mod error;
pub mod exabeam;
pub mod extract;
pub mod google_secops;
pub mod graylog;
pub mod harfanglab;
pub mod http;
pub mod microsoft_defender;
pub mod misp;
pub mod pace;
pub mod paging;
pub mod plugin;
pub mod proxy;
pub mod rapid7;
mod reply;
pub mod retry;
pub mod runtime;
mod segment;
pub mod sentinel;
pub mod sentinel_one;
pub mod share;
pub mod splunk;
pub mod sysdig;
pub mod sysdig_catalog;
pub mod tenant;
pub mod tenant_codes;
pub mod tls;
pub mod token;
pub mod transport;
pub mod vulnerability;

pub use connector::{Platform, Registry};
pub use credentials::{Credential, Secret};
pub use env::Environment;
pub use error::ConnectorError;
pub use http::{HttpClient, HttpSettings};
pub use plugin::{PluginError, PluginHost};
pub use tenant::{Tenant, TenantLabel};

use opentide_core::text::cut;

/// The HTTP settings *platform*'s client mounts: its timeout and retries.
/// *timeout* is the read timeout of the
/// clients that take the caller's (Elastic, Splunk, Carbon Black Cloud and
/// Google SecOps; Sentinel's at least 300 s, azure-core's read); the others
/// keep their own.
/// A platform that is not a built-in one (a plugin's) gets the defaults.
pub fn http_settings(platform: &str, timeout: std::time::Duration) -> HttpSettings {
    PlatformId::parse(platform).map_or_else(HttpSettings::default, |platform| {
        builtin_http_settings(platform, timeout)
    })
}

/// [`http_settings`] for a built-in platform: a platform added to the
/// registry fails to compile here until it says what its client mounts.
fn builtin_http_settings(platform: PlatformId, timeout: std::time::Duration) -> HttpSettings {
    match platform {
        PlatformId::MicrosoftDefender => microsoft_defender::http_settings(),
        PlatformId::SentinelOne => sentinel_one::http_settings(),
        PlatformId::Crowdstrike => crowdstrike::http_defaults(),
        PlatformId::Harfanglab => harfanglab::http_defaults(),
        PlatformId::Sysdig => sysdig::http_defaults(),
        PlatformId::Bitdefender => bitdefender::http_defaults(),
        PlatformId::Exabeam => exabeam::http_defaults(),
        PlatformId::Datadog => datadog::http_defaults(),
        // No client yet (#5161).
        PlatformId::Rapid7 => HttpSettings::default(),
        PlatformId::GoogleSecops => google_secops::http_settings(timeout),
        PlatformId::Graylog => graylog::http_defaults(),
        PlatformId::Elastic => elastic::http_settings(timeout),
        PlatformId::Splunk => splunk::http_settings(timeout),
        PlatformId::CarbonBlackCloud => carbon_black::http_settings(timeout),
        PlatformId::Sentinel => sentinel::http_settings(timeout.max(sentinel::MIN_QUERY_TIMEOUT)),
    }
}

/// The HTTP settings a deploy mounts for *platform* (`opentide deploy` and
/// `opentide::Connection::deploy`). A deploy takes no `--timeout`, so each
/// client reads for the timeout 0.28's deployer used: Sentinel's ARM session
/// 60 s (a deploy sends no query, so azure-core's 300 s does not apply),
/// Elastic 30 s, Google SecOps 60 s, and the transport's 120 s for the
/// clients that take the caller's; the others keep their own, as in
/// [`http_settings`]. Only the timeout follows 0.28: the retries are the
/// connectors' own ([`retry::RetryPolicy`]).
pub fn deploy_http_settings(platform: &str) -> HttpSettings {
    let Some(platform) = PlatformId::parse(platform) else {
        return HttpSettings::default();
    };
    match platform {
        PlatformId::Sentinel => sentinel::http_settings(sentinel::DEPLOY_TIMEOUT),
        PlatformId::Elastic => elastic::http_settings(elastic::DEPLOY_TIMEOUT),
        PlatformId::GoogleSecops => google_secops::http_defaults(),
        PlatformId::MicrosoftDefender
        | PlatformId::Splunk
        | PlatformId::SentinelOne
        | PlatformId::Crowdstrike
        | PlatformId::Harfanglab
        | PlatformId::CarbonBlackCloud
        | PlatformId::Sysdig
        | PlatformId::Bitdefender
        | PlatformId::Graylog
        | PlatformId::Exabeam
        | PlatformId::Datadog
        | PlatformId::Rapid7 => builtin_http_settings(platform, http::DEFAULT_TIMEOUT),
    }
}

/// A tenant and its client: the setup resolved in *mode*
/// ([`credentials::Mode::Counting`] for a run that sends nothing,
/// [`credentials::Mode::Required`] for one that reaches the tenant) on
/// *settings* (the timeout and retries no tenant key sets), and a client built
/// from them, *env*'s CA bundles and proxies and the run's `--proxy`
/// (*explicit_proxy*). Every command that reaches a tenant opens it this way.
///
/// # Errors
///
/// [`ConnectorError::Setup`] for a setup value that cannot be used,
/// [`ConnectorError::MissingCredential`] for a variable unset in
/// [`credentials::Mode::Required`], and the client's own refusal (a CA bundle
/// that cannot be read, a proxy that cannot be parsed).
pub fn connect(
    platform: &str,
    name: &str,
    setup: &opentide_core::json::Object,
    env: &Environment,
    mode: credentials::Mode,
    settings: &HttpSettings,
    explicit_proxy: Option<&str>,
) -> Result<(Tenant, HttpClient), ConnectorError> {
    let tenant = Tenant::from_setup(platform, name, setup, env, mode, settings)?;
    let http = HttpClient::new(&tenant.label, &tenant.http, env, explicit_proxy)?;
    Ok((tenant, http))
}

/// [`connect`] as a deploy opens a tenant: on the settings
/// [`deploy_http_settings`] gives *platform* (a plugin's platform the
/// defaults). `opentide deploy` opens every tenant this way, a built-in
/// platform's and a plugin's alike.
///
/// # Errors
///
/// As [`connect`].
pub fn deploy_connection(
    platform: &str,
    name: &str,
    setup: &opentide_core::json::Object,
    env: &Environment,
    mode: credentials::Mode,
    explicit_proxy: Option<&str>,
) -> Result<(Tenant, HttpClient), ConnectorError> {
    connect(
        platform,
        name,
        setup,
        env,
        mode,
        &deploy_http_settings(platform),
        explicit_proxy,
    )
}

/// [`connect`] as a backtest opens a tenant: *setup* with the credentials
/// of the tenant's `[tenants.backtest]` *table* in their place
/// ([`tenant::backtest_setup`]), on *settings* (the timeout and retries no tenant key sets) with a client that reads for the platform's [`backtest::Limits::request_timeout`] ([`HttpClient::with_read_timeout`]), always in [`credentials::Mode::Required`]: a backtest reaches the tenant. Returns what
/// the table makes of the run: the credential the connection holds
/// ([`credentials::CredentialSource`]) and `native_jobs`. A deploy, a query and
/// a drift run never call this, so they never read the table.
///
/// # Errors
///
/// As [`connect`], and [`tenant::backtest_setup`]'s. An unset variable is
/// [`ConnectorError::MissingCredential`] naming the variable;
/// [`tenant::unset_variables`] lists every unset one.
pub fn backtest_connection(
    platform: &str,
    name: &str,
    setup: &opentide_core::json::Object,
    table: Option<&opentide_core::json::Object>,
    env: &Environment,
    settings: &HttpSettings,
    explicit_proxy: Option<&str>,
) -> Result<(Tenant, HttpClient, tenant::Backtest), ConnectorError> {
    let (merged, backtest) = match table {
        Some(table) => tenant::backtest_setup(platform, name, setup, table)?,
        None => (setup.clone(), tenant::Backtest::SETUP),
    };
    let tenant = Tenant::from_setup(
        platform,
        name,
        &merged,
        env,
        credentials::Mode::Required,
        settings,
    )?;
    // The transport gives every call the client's read timeout, which a
    // request's own timeout cannot lengthen: the client waits as long as the
    // platform's backtester lets one request wait. Only the read side: the
    // tenant's `timeout` stays its connect timeout.
    let http = match builtin_with(env)
        .get(platform)
        .and_then(|found| found.backtester())
    {
        Some(backtester) => HttpClient::with_read_timeout(
            &tenant.label,
            &tenant.http,
            backtest::exec::read_timeout(&backtester.limits(), &tenant.http),
            env,
            explicit_proxy,
        )?,
        None => HttpClient::new(&tenant.label, &tenant.http, env, explicit_proxy)?,
    };
    Ok((tenant, http, backtest))
}

/// The built-in platforms with a connector, in the platform table's order
/// ([`plugin::BUILTIN`]): CrowdStrike,
/// HarfangLab and Sysdig (UC-4.2a), Microsoft Defender, Elastic and
/// SentinelOne (UC-4.2b), Sentinel, Splunk and Carbon Black Cloud (UC-4.3),
/// Bitdefender GravityZone and Graylog (the catch-up to 0.28.0), and Exabeam
/// New-Scale SIEM (P-EX), and Datadog Cloud SIEM. Google SecOps reads Application Default
/// Credentials from the process environment; [`builtin_with`] names another.
pub fn builtin() -> Registry {
    builtin_with(&Environment::process())
}

/// [`builtin`], each connector that reads the environment beyond a tenant's
/// setup (Google SecOps's Application Default Credentials:
/// `GOOGLE_APPLICATION_CREDENTIALS`, gcloud's well-known file, the metadata
/// server) reading `environment`, as a caller with an environment of its
/// own (the SDK's `ConnectOptions::environment`, the command line) sets it.
pub fn builtin_with(environment: &Environment) -> Registry {
    let mut platforms: Vec<Box<dyn Platform>> = vec![
        Box::new(sentinel::Sentinel::new()),
        Box::new(microsoft_defender::MicrosoftDefender::new()),
        Box::new(splunk::Splunk::new()),
        Box::new(sentinel_one::SentinelOne::default()),
        Box::new(crowdstrike::Crowdstrike::new()),
        Box::new(harfanglab::HarfangLab::default()),
        Box::new(carbon_black::CarbonBlack::default()),
        Box::new(elastic::Elastic),
        Box::new(sysdig::Sysdig::default()),
        Box::new(bitdefender::Bitdefender::default()),
        Box::new(graylog::Graylog::new()),
        Box::new(exabeam::Exabeam::new()),
        // Application Default Credentials are the environment's ambient
        // credentials (google-auth's `default()`).
        Box::new(google_secops::GoogleSecops::new(environment.clone())),
        Box::new(datadog::Datadog::new()),
        Box::new(rapid7::Rapid7),
    ];
    // The table's order, wherever a connector is listed above; a connector
    // the table does not name would go last (the tests refuse one).
    platforms.sort_by_key(|platform| {
        plugin::BUILTIN
            .iter()
            .position(|id| *id == platform.id())
            .unwrap_or(usize::MAX)
    });
    let mut registry = Registry::new();
    for platform in platforms {
        // Distinct identifiers: registering cannot be refused.
        let _ = registry.register(platform);
    }
    registry
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    #[test]
    fn each_platform_mounts_its_own_http_settings() {
        let timeout = Duration::from_secs(7);
        assert_eq!(
            super::http_settings("elastic", timeout),
            super::elastic::http_settings(timeout)
        );
        assert_eq!(
            super::http_settings("sentinel", timeout),
            super::sentinel::http_settings(Duration::from_secs(300))
        );
        assert_eq!(
            super::http_settings("sentinel", Duration::from_mins(15)).timeout,
            super::sentinel::http_settings(Duration::from_mins(15)).timeout
        );
        assert_eq!(
            super::http_settings("microsoft_defender", timeout),
            super::microsoft_defender::http_settings()
        );
        assert_eq!(
            super::http_settings("google_secops", timeout),
            super::google_secops::http_settings(timeout)
        );
        assert_eq!(
            super::http_settings("sysdig", timeout),
            super::sysdig::http_defaults()
        );
        assert_eq!(
            super::http_settings("exabeam", timeout),
            super::exabeam::http_defaults()
        );
        assert_eq!(
            super::http_settings("unknown", timeout),
            super::HttpSettings::default()
        );
    }

    fn deploying() -> impl Iterator<Item = &'static str> {
        opentide_schema::platforms::PLATFORMS
            .iter()
            .filter(|platform| platform.deploys)
            .map(|platform| platform.id)
    }

    #[test]
    fn the_platforms_that_make_the_staging_ownership_check_are_pinned() {
        // Every platform in the registry, so a new one is decided, never
        // switched on (or left off) by accident: `opentide deploy
        // retire-staging` opens only these.
        let registry = super::builtin();
        for platform in deploying() {
            let want = matches!(
                platform,
                "bitdefender"
                    | "sentinel_one"
                    | "crowdstrike"
                    | "google_secops"
                    | "graylog"
                    | "datadog"
                    | "exabeam"
                    | "sysdig"
                    | "harfanglab"
                    | "elastic"
                    | "splunk"
                    | "sentinel"
                    | "microsoft_defender"
                    | "carbon_black_cloud"
            );
            let deployer = registry
                .get(platform)
                .and_then(crate::Platform::deployer)
                .unwrap_or_else(|| panic!("{platform}: no deployer"));
            assert_eq!(deployer.retires_staged(), want, "{platform}");
        }
    }

    #[test]
    fn each_platform_deploys_with_its_pinned_timeout() {
        // Every platform in the registry, so none goes unchecked.
        for platform in deploying() {
            let seconds = match platform {
                "sentinel" | "google_secops" => 60,
                "elastic" | "exabeam" | "sysdig" | "bitdefender" | "graylog" | "datadog" => 30,
                "microsoft_defender" | "splunk" | "sentinel_one" | "carbon_black_cloud"
                | "crowdstrike" | "harfanglab" => 120,
                other => panic!("{other}: no deploy timeout pinned"),
            };
            assert_eq!(
                super::deploy_http_settings(platform).timeout,
                Duration::from_secs(seconds),
                "{platform}"
            );
        }
        assert_eq!(
            super::deploy_http_settings("sysdig"),
            super::sysdig::http_defaults()
        );
        // A plugin's platform is no built-in one: the defaults.
        assert_eq!(
            super::deploy_http_settings("a_plugin"),
            super::HttpSettings::default()
        );
        assert_eq!(
            super::deploy_http_settings("sentinel").retry,
            super::sentinel::http_settings(Duration::from_secs(60)).retry
        );
    }

    #[test]
    fn a_deploy_connection_takes_the_platforms_deploy_settings_and_the_runs_mode() {
        let setup = |url: &str| {
            let mut setup = opentide_core::json::Object::new();
            setup.insert("url".into(), url.into());
            setup
        };
        let env = super::Environment::from_pairs([("HOST", "https://tenant.example")]);
        let counting = super::credentials::Mode::Counting;
        let required = super::credentials::Mode::Required;
        // A plugin's platform mounts the defaults; a built-in one its pinned
        // deploy timeout.
        let (plugin, _) =
            super::deploy_connection("a_plugin", "lab", &setup("$HOST"), &env, required, None)
                .expect("a plugin tenant");
        assert_eq!(plugin.http, super::HttpSettings::default());
        let (sysdig, _) =
            super::deploy_connection("sysdig", "lab", &setup("$HOST"), &env, required, None)
                .expect("a Sysdig tenant");
        assert_eq!(sysdig.http, super::deploy_http_settings("sysdig"));
        // `connect` mounts the settings it is given, whatever the platform.
        let slow = super::HttpSettings {
            timeout: Duration::from_secs(7),
            ..super::HttpSettings::default()
        };
        let (custom, _) = super::connect(
            "sysdig",
            "lab",
            &setup("$HOST"),
            &env,
            required,
            &slow,
            None,
        )
        .expect("a tenant on its own settings");
        assert_eq!(custom.http.timeout, Duration::from_secs(7));
        // An unset variable fails a run that reaches the tenant, and is a
        // placeholder in one that sends nothing.
        let unset = setup("$NOT_SET_ANYWHERE");
        let refused = super::deploy_connection("a_plugin", "lab", &unset, &env, required, None)
            .expect_err("an unset variable");
        assert!(matches!(
            refused,
            super::ConnectorError::MissingCredential { .. }
        ));
        assert!(super::deploy_connection("a_plugin", "lab", &unset, &env, counting, None).is_ok());
    }

    #[test]
    fn configured_tenants_keep_file_order_and_their_setup() {
        let config: opentide_compile::Json = serde_json::from_str(
            r#"{"platforms": {"splunk": {"tenants": [
                {"name": "prod", "setup": {"url": "$SPLUNK_URL", "port": 8089, "ssl": false,
                 "index": ["main", 3], "nested": {"a": 1}, "none": null, "ratio": 0.5}},
                {"name": "lab"}
            ]}}}"#,
        )
        .expect("JSON");
        let config = opentide_compile::config::Config::from_tree(&config).unwrap();
        let tenants = super::tenant::configured(&config, "splunk");
        let names: Vec<&str> = tenants.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, ["prod", "lab"]);
        let setup = &tenants[0].1;
        assert_eq!(setup["url"].as_str(), Some("$SPLUNK_URL"));
        assert_eq!(setup["port"].as_i64(), Some(8089));
        assert_eq!(setup["ssl"].as_bool(), Some(false));
        assert_eq!(setup["ratio"], opentide_compile::Json::Float(0.5));
        assert_eq!(
            setup["index"],
            opentide_compile::Json::Array(vec!["main".into(), 3_i64.into()])
        );
        // A table is kept, for the tenant's string tables (Graylog's
        // `stream_ids`); a null is kept as written.
        assert_eq!(
            setup["nested"],
            opentide_compile::Json::object([("a", 1_i64.into())])
        );
        assert!(setup["none"].is_null());
        // File order, not name order.
        let keys: Vec<&str> = setup.keys().map(String::as_str).collect();
        assert_eq!(
            keys,
            ["url", "port", "ssl", "index", "nested", "none", "ratio"]
        );
        assert!(tenants[1].1.is_empty());
        assert!(super::tenant::configured(&config, "elastic").is_empty());
    }

    /// #1967: the setup used to reach the tenant through a `toml::Table`,
    /// which has no null and no integer past `i64`: the null was dropped and
    /// `u64::MAX` became the float `18446744073709552000.0`.
    #[test]
    fn a_setup_keeps_its_nulls_and_its_integers_digit_for_digit() {
        let config: opentide_compile::Json = serde_json::from_str(
            r#"{"platforms": {"splunk": {"tenants": [{"name": "prod", "setup": {
                "url": "https://splunk.example", "token": "$TOKEN", "unset": null,
                "account": 18446744073709551615, "id": 9007199254740993, "ratio": 2.0,
                "ssl": null
            }}]}}}"#,
        )
        .expect("JSON");
        let config = opentide_compile::config::Config::from_tree(&config).unwrap();
        let tenants = super::tenant::configured(&config, "splunk");
        let (name, setup) = &tenants[0];
        assert!(setup.contains_key("unset"), "the null is kept: {setup:?}");
        let env = super::Environment::from_pairs([("TOKEN", "t0ken")]);
        let tenant = super::Tenant::from_setup(
            "splunk",
            name,
            setup,
            &env,
            super::credentials::Mode::Required,
            &super::HttpSettings::default(),
        )
        .expect("the tenant");
        let secret = |key: &str| {
            tenant
                .secret(key)
                .ok()
                .map(|secret| secret.expose().to_owned())
        };
        assert_eq!(secret("account").as_deref(), Some("18446744073709551615"));
        assert_eq!(secret("id").as_deref(), Some("9007199254740993"));
        assert_eq!(secret("ratio").as_deref(), Some("2.0"));
        assert_eq!(secret("token").as_deref(), Some("t0ken"));
        // A null is unset: no credential, and a null `ssl` keeps verifying.
        assert!(secret("unset").is_none());
        assert!(tenant.http.tls.verify);
    }

    #[test]
    fn the_builtin_registry_holds_the_platforms_and_what_each_can_do() {
        let registry = super::builtin();
        assert_eq!(registry.ids(), super::plugin::BUILTIN);
        assert_eq!(
            registry.ids(),
            [
                "sentinel",
                "microsoft_defender",
                "splunk",
                "sentinel_one",
                "crowdstrike",
                "harfanglab",
                "carbon_black_cloud",
                "elastic",
                "sysdig",
                "bitdefender",
                "graylog",
                "exabeam",
                "google_secops",
                "datadog",
                "rapid7"
            ]
        );
        let can = |id: &str| {
            let platform = registry.get(id).expect("registered");
            (
                platform.deployer().is_some(),
                platform.live_validator().is_some(),
                platform.query_runner().is_some(),
            )
        };
        assert_eq!(can("sentinel"), (true, true, true));
        assert_eq!(can("splunk"), (true, true, true));
        assert_eq!(can("carbon_black_cloud"), (true, true, true));
        assert_eq!(can("microsoft_defender"), (true, true, true));
        assert_eq!(can("sentinel_one"), (true, true, true));
        assert_eq!(can("elastic"), (true, true, true));
        assert_eq!(can("crowdstrike"), (true, false, true));
        assert_eq!(can("harfanglab"), (true, true, true));
        assert_eq!(can("sysdig"), (true, false, false));
        assert_eq!(can("bitdefender"), (true, false, false));
        assert_eq!(can("exabeam"), (true, true, true));
        assert_eq!(can("google_secops"), (true, true, true));
        assert_eq!(can("graylog"), (true, true, true));
        assert_eq!(can("datadog"), (true, true, true));
        // No HTTP connector yet (#5161).
        assert_eq!(can("rapid7"), (false, false, false));
        // The platform table says the same of each connector.
        for row in opentide_schema::platforms::PLATFORMS {
            let (_, live, query) = can(row.id);
            assert_eq!(
                (live, query),
                (row.live_check, row.query_runner),
                "{}",
                row.id
            );
        }
    }
}
