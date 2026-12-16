//! `[tenants.backtest]` at the connection: the credentials a backtest reads in
//! place of a tenant's `setup` ones, key by key, which credential the
//! connection holds, and what that lets a native plan do (specifications
//! `backtest` 1.0, "Safety and cost"). A deploy, a query and a drift run open
//! a tenant from its `setup` alone.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_connectors::backtest::exec::read_timeout;
use opentide_connectors::credentials::{CredentialSource, Mode};
use opentide_connectors::error::ConnectorError;
use opentide_connectors::http::HttpSettings;
use opentide_connectors::tenant::{
    Backtest, Native, NativeWrite, Tenant, backtest_setup, unset_variables,
};
use opentide_connectors::{
    Environment, backtest_connection, builtin_with, connect, deploy_connection,
};
use opentide_core::json::{Json, Object};

/// A `[tenants.setup]` (or `[tenants.backtest]`) table from TOML.
fn table(text: &str) -> Object {
    toml::from_str(text).unwrap()
}

fn sentinel_setup() -> Object {
    table(
        "resource_group = \"rg\"\nworkspace_name = \"ws\"\nworkspace_id = \"$WS_ID\"\n\
         azure_tenant_id = \"$DEPLOY_TENANT\"\nazure_subscription_id = \"$SUB\"\n\
         azure_client_id = \"$DEPLOY_CLIENT\"\nazure_client_secret = \"$DEPLOY_SECRET\"\n",
    )
}

fn text(object: &Object, key: &str) -> Option<String> {
    object.get(key).and_then(Json::as_str).map(str::to_owned)
}

fn message(error: &ConnectorError) -> String {
    error.to_string()
}

#[test]
fn a_tenant_without_the_table_keeps_its_setup_and_holds_the_setup_credential() {
    let setup = sentinel_setup();
    let (merged, settings) =
        backtest_setup("sentinel", "prod", &setup, &Object::default()).unwrap();
    assert_eq!(merged, setup);
    assert_eq!(settings, Backtest::SETUP);
    assert_eq!(settings.source, CredentialSource::Setup);
    assert!(!settings.native_jobs);
}

#[test]
fn the_table_replaces_exactly_the_credentials_it_sets() {
    // Two of the three credential keys are set: the third is still the setup's.
    let setup = sentinel_setup();
    let backtest =
        table("azure_client_id = \"$RO_CLIENT\"\nazure_client_secret = \"$RO_SECRET\"\n");
    let (merged, settings) = backtest_setup("sentinel", "prod", &setup, &backtest).unwrap();
    assert_eq!(settings.source, CredentialSource::ReadOnly);
    assert_eq!(
        text(&merged, "azure_client_id").as_deref(),
        Some("$RO_CLIENT")
    );
    assert_eq!(
        text(&merged, "azure_client_secret").as_deref(),
        Some("$RO_SECRET")
    );
    assert_eq!(
        text(&merged, "azure_tenant_id").as_deref(),
        Some("$DEPLOY_TENANT")
    );
    // The settings stay too.
    assert_eq!(text(&merged, "workspace_id").as_deref(), Some("$WS_ID"));
    assert_eq!(text(&merged, "resource_group").as_deref(), Some("rg"));
    assert_eq!(merged.len(), setup.len());
    // The setup it was read from is not changed.
    assert_eq!(
        text(&setup, "azure_client_id").as_deref(),
        Some("$DEPLOY_CLIENT")
    );
}

fn oidc_setup() -> Object {
    let mut setup = sentinel_setup();
    setup.shift_remove("azure_client_secret");
    setup.insert("auth".to_owned(), Json::Str("oidc".to_owned()));
    setup.insert(
        "azure_federated_token".to_owned(),
        Json::Str("$DEPLOY_FEDERATED".to_owned()),
    );
    setup.insert(
        "azure_oidc_audience".to_owned(),
        Json::Str("api://deploy-audience".to_owned()),
    );
    setup
}

fn refused(platform: &str, setup: &Object, backtest: &str) -> String {
    message(&backtest_setup(platform, "prod", setup, &table(backtest)).unwrap_err())
}

#[test]
fn auth_set_by_the_table_selects_the_mode() {
    // The setup signs in with a secret; the table brings an OIDC token.
    let backtest = table(
        "auth = \"oidc\"\nazure_client_id = \"$RO_CLIENT\"\nazure_federated_token = \"${RO_TOKEN}\"\n",
    );
    let (merged, settings) =
        backtest_setup("sentinel", "prod", &sentinel_setup(), &backtest).unwrap();
    assert_eq!(settings.source, CredentialSource::ReadOnly);
    assert_eq!(text(&merged, "auth").as_deref(), Some("oidc"));
    assert_eq!(
        text(&merged, "azure_federated_token").as_deref(),
        Some("${RO_TOKEN}")
    );
    assert_eq!(
        text(&merged, "azure_client_id").as_deref(),
        Some("$RO_CLIENT")
    );
    // The deploy secret is gone, not merged in.
    assert!(merged.get("azure_client_secret").is_none());
    assert_eq!(
        text(&merged, "azure_tenant_id").as_deref(),
        Some("$DEPLOY_TENANT")
    );
}

#[test]
fn auth_is_inherited_from_the_setup_when_the_table_omits_it() {
    let mut setup = sentinel_setup();
    setup.insert("auth".to_owned(), Json::Str("client_secret".to_owned()));
    let backtest =
        table("azure_client_id = \"$RO_CLIENT\"\nazure_client_secret = \"$RO_SECRET\"\n");
    let (merged, settings) = backtest_setup("sentinel", "prod", &setup, &backtest).unwrap();
    assert_eq!(settings.source, CredentialSource::ReadOnly);
    assert_eq!(text(&merged, "auth").as_deref(), Some("client_secret"));
    assert_eq!(
        text(&merged, "azure_client_secret").as_deref(),
        Some("$RO_SECRET")
    );
}

#[test]
fn an_oidc_setup_never_lends_its_token_to_a_table_with_a_client_secret() {
    // The usual CI setup signs in with a federated token that may write.
    let backtest = table(
        "auth = \"client_secret\"\nazure_client_id = \"$RO_CLIENT\"\nazure_client_secret = \"$RO_SECRET\"\n",
    );
    let (merged, settings) = backtest_setup("sentinel", "prod", &oidc_setup(), &backtest).unwrap();
    assert_eq!(settings.source, CredentialSource::ReadOnly);
    assert_eq!(text(&merged, "auth").as_deref(), Some("client_secret"));
    assert_eq!(
        text(&merged, "azure_client_secret").as_deref(),
        Some("$RO_SECRET")
    );
    for gone in ["azure_federated_token", "azure_oidc_audience"] {
        assert!(merged.get(gone).is_none(), "{gone}");
    }
    // Left to inherit `auth = "oidc"`, the table's secret is refused, not mixed.
    assert_eq!(
        refused(
            "sentinel",
            &oidc_setup(),
            "azure_client_id = \"$RO_CLIENT\"\nazure_client_secret = \"$RO_SECRET\"\n"
        ),
        "sentinel tenant 'prod' setup: [tenants.backtest] azure_client_secret is for auth = \"client_secret\", not \"oidc\""
    );
}

#[test]
fn a_table_with_only_an_identity_key_is_an_error_not_read_only() {
    for (platform, setup, key) in [
        ("sentinel", sentinel_setup(), "azure_tenant_id"),
        ("sentinel", sentinel_setup(), "azure_client_id"),
        ("microsoft_defender", Object::default(), "tenant_id"),
        ("crowdstrike", Object::default(), "client_id"),
    ] {
        assert_eq!(
            refused(platform, &setup, &format!("{key} = \"$X\"\n")),
            format!(
                "{platform} tenant 'prod' setup: [tenants.backtest] sets {key} and no secret: a backtest credential supplies the secret that signs in"
            )
        );
    }
}

#[test]
fn an_incomplete_credential_names_the_missing_key() {
    // A secret without the client it belongs to.
    assert_eq!(
        refused(
            "sentinel",
            &sentinel_setup(),
            "azure_client_secret = \"$S\"\n"
        ),
        "sentinel tenant 'prod' setup: [tenants.backtest] azure_client_id is missing: the table supplies the whole credential"
    );
    // A client without the secret of its mode: the setup's is not borrowed.
    assert_eq!(
        refused(
            "sentinel",
            &sentinel_setup(),
            "azure_client_id = \"$C\"\nazure_oidc_audience = \"api://x\"\n"
        ),
        "sentinel tenant 'prod' setup: [tenants.backtest] azure_client_secret is missing: the table supplies the whole credential"
    );
    // OIDC with no token source, and with half of GitHub's pair.
    assert_eq!(
        refused(
            "sentinel",
            &oidc_setup(),
            "azure_client_id = \"$C\"\nazure_oidc_audience = \"api://x\"\n"
        ),
        "sentinel tenant 'prod' setup: [tenants.backtest] auth = \"oidc\" needs one of azure_federated_token, azure_federated_token_file, or azure_oidc_request_url with azure_oidc_request_token"
    );
    assert_eq!(
        refused(
            "sentinel",
            &oidc_setup(),
            "azure_client_id = \"$C\"\nazure_oidc_request_url = \"$U\"\n"
        ),
        "sentinel tenant 'prod' setup: [tenants.backtest] azure_oidc_request_token is missing: the table supplies the whole credential"
    );
    // CrowdStrike's pair.
    assert_eq!(
        refused(
            "crowdstrike",
            &Object::default(),
            "client_secret = \"$S\"\n"
        ),
        "crowdstrike tenant 'prod' setup: [tenants.backtest] client_id is missing: the table supplies the whole credential"
    );
}

#[test]
fn contradicting_credentials_are_refused() {
    assert_eq!(
        refused(
            "sentinel",
            &oidc_setup(),
            "azure_client_id = \"$C\"\nazure_federated_token = \"$T\"\nazure_federated_token_file = \"$F\"\n"
        ),
        "sentinel tenant 'prod' setup: [tenants.backtest] auth = \"oidc\" takes exactly one of azure_federated_token, azure_federated_token_file, or azure_oidc_request_url with azure_oidc_request_token"
    );
    assert_eq!(
        refused(
            "sentinel",
            &sentinel_setup(),
            "azure_client_id = \"$C\"\nazure_client_secret = \"$S\"\nazure_federated_token = \"$T\"\n"
        ),
        "sentinel tenant 'prod' setup: [tenants.backtest] azure_federated_token is for auth = \"oidc\", not \"client_secret\""
    );
    assert_eq!(
        refused(
            "sentinel",
            &sentinel_setup(),
            "auth = \"password\"\nazure_client_id = \"$C\"\nazure_client_secret = \"$S\"\n"
        ),
        "sentinel tenant 'prod' setup: [tenants.backtest] auth is client_secret or oidc, not password"
    );
}

#[test]
fn defender_takes_the_same_whole_credential() {
    let setup = table("tenant_id = \"$T\"\nclient_id = \"$C\"\nclient_secret = \"$S\"\n");
    let backtest = table("client_id = \"$RO_C\"\nclient_secret = \"$RO_S\"\n");
    let (merged, settings) =
        backtest_setup("microsoft_defender", "prod", &setup, &backtest).unwrap();
    assert_eq!(settings.source, CredentialSource::ReadOnly);
    assert_eq!(text(&merged, "client_secret").as_deref(), Some("$RO_S"));
    assert_eq!(text(&merged, "tenant_id").as_deref(), Some("$T"));
    assert_eq!(
        refused(
            "microsoft_defender",
            &setup,
            "client_id = \"$RO_C\"\noidc_audience = \"api://x\"\n"
        ),
        "microsoft_defender tenant 'prod' setup: [tenants.backtest] client_secret is missing: the table supplies the whole credential"
    );
}

#[test]
fn an_empty_table_holds_the_setup_credential() {
    let (merged, settings) =
        backtest_setup("sentinel", "prod", &sentinel_setup(), &Object::default()).unwrap();
    assert_eq!(merged, sentinel_setup());
    assert_eq!(settings.source, CredentialSource::Setup);
}

#[test]
fn a_null_credential_is_unset_and_holds_the_setup_credential() {
    let mut backtest = Object::default();
    backtest.insert("azure_client_secret".to_owned(), Json::Null);
    let (merged, settings) =
        backtest_setup("sentinel", "prod", &sentinel_setup(), &backtest).unwrap();
    assert_eq!(settings.source, CredentialSource::Setup);
    assert_eq!(
        text(&merged, "azure_client_secret").as_deref(),
        Some("$DEPLOY_SECRET")
    );
}

#[test]
fn a_literal_secret_is_refused_without_printing_it() {
    let backtest = table("azure_client_secret = \"s3cr3t-literal-value\"\n");
    let error = backtest_setup("sentinel", "prod", &sentinel_setup(), &backtest).unwrap_err();
    let shown = message(&error);
    assert_eq!(
        shown,
        "sentinel tenant 'prod' setup: [tenants.backtest] azure_client_secret must be a $NAME placeholder"
    );
    assert!(!shown.contains("s3cr3t-literal-value"));
    assert!(!format!("{error:?}").contains("s3cr3t-literal-value"));
}

#[test]
fn a_credential_that_is_not_text_is_refused() {
    let backtest = table("azure_client_secret = 7\n");
    let error = backtest_setup("sentinel", "prod", &sentinel_setup(), &backtest).unwrap_err();
    assert_eq!(
        message(&error),
        "sentinel tenant 'prod' setup: [tenants.backtest] azure_client_secret must be a $NAME placeholder"
    );
}

#[test]
fn a_setting_is_not_replaced_by_the_table() {
    let backtest = table("resource_group = \"$OTHER\"\n");
    let error = backtest_setup("sentinel", "prod", &sentinel_setup(), &backtest).unwrap_err();
    assert_eq!(
        message(&error),
        "sentinel tenant 'prod' setup: [tenants.backtest] resource_group is not a credential of sentinel: only its credential keys are replaced"
    );
}

#[test]
fn another_platforms_credential_key_is_refused() {
    // `client_secret` is Defender's; Sentinel's is `azure_client_secret`.
    let backtest = table("client_secret = \"$X\"\n");
    assert_eq!(
        message(&backtest_setup("sentinel", "prod", &sentinel_setup(), &backtest).unwrap_err()),
        "sentinel tenant 'prod' setup: [tenants.backtest] client_secret is not a credential of sentinel: only its credential keys are replaced"
    );
}

#[test]
fn a_platform_without_a_model_takes_no_credential() {
    let setup = table("url = \"https://x.example\"\n");
    let backtest = table("token = \"$X\"\n");
    let error = backtest_setup("a_plugin", "lab", &setup, &backtest).unwrap_err();
    assert_eq!(
        message(&error),
        "a_plugin tenant 'lab' setup: [tenants.backtest] token is not a credential of a_plugin: only its credential keys are replaced"
    );
    let (merged, settings) = backtest_setup("a_plugin", "lab", &setup, &Object::default()).unwrap();
    assert_eq!(merged, setup);
    assert_eq!(settings, Backtest::SETUP);
}

fn datadog_setup() -> Object {
    table("api_key = \"$DD_KEY\"\napp_key = \"$DD_APP\"\n")
}

#[test]
fn native_jobs_is_read_on_datadog() {
    for (value, expected) in [("true", true), ("false", false)] {
        let backtest = table(&format!("native_jobs = {value}\n"));
        let (merged, settings) =
            backtest_setup("datadog", "eu", &datadog_setup(), &backtest).unwrap();
        assert_eq!(settings.native_jobs, expected, "{value}");
        // `native_jobs` is a setting of the run, not a credential: it is not merged.
        assert_eq!(merged, datadog_setup(), "{value}");
        assert_eq!(settings.source, CredentialSource::Setup, "{value}");
    }
}

#[test]
fn native_jobs_that_is_not_a_boolean_is_refused() {
    let backtest = table("native_jobs = \"true\"\n");
    let error = backtest_setup("datadog", "eu", &datadog_setup(), &backtest).unwrap_err();
    assert_eq!(
        message(&error),
        "datadog tenant 'eu' setup: [tenants.backtest] native_jobs is true or false"
    );
}

#[test]
fn native_jobs_is_refused_on_every_platform_but_datadog() {
    for platform in [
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
        "a_plugin",
    ] {
        let backtest = table("native_jobs = true\n");
        let error = backtest_setup(platform, "t", &Object::default(), &backtest).unwrap_err();
        assert_eq!(
            message(&error),
            format!(
                "{platform} tenant 't' setup: [tenants.backtest] native_jobs is Datadog-only: {platform} has no historical job"
            )
        );
    }
}

#[test]
fn a_datadog_table_sets_the_credential_and_native_jobs_together() {
    let backtest = table("api_key = \"$RO_KEY\"\napp_key = \"$RO_APP\"\nnative_jobs = true\n");
    let (merged, settings) = backtest_setup("datadog", "eu", &datadog_setup(), &backtest).unwrap();
    assert_eq!(
        settings,
        Backtest {
            source: CredentialSource::ReadOnly,
            native_jobs: true,
        }
    );
    assert_eq!(text(&merged, "app_key").as_deref(), Some("$RO_APP"));
    assert_eq!(text(&merged, "api_key").as_deref(), Some("$RO_KEY"));
}

#[test]
fn a_datadog_table_with_half_the_credential_names_the_missing_key() {
    // Either half alone would pair the table's key with the deploy's.
    assert_eq!(
        refused("datadog", &datadog_setup(), "app_key = \"$RO_APP\"\n"),
        "datadog tenant 'prod' setup: [tenants.backtest] api_key is missing: the table supplies the whole credential"
    );
    assert_eq!(
        refused(
            "datadog",
            &datadog_setup(),
            "api_key = \"$RO_KEY\"\nnative_jobs = true\n"
        ),
        "datadog tenant 'prod' setup: [tenants.backtest] app_key is missing: the table supplies the whole credential"
    );
    // `native_jobs` alone sets no credential: the setup's is held.
    let (merged, settings) = backtest_setup(
        "datadog",
        "prod",
        &datadog_setup(),
        &table("native_jobs = true\n"),
    )
    .unwrap();
    assert_eq!(settings.source, CredentialSource::Setup);
    assert_eq!(merged, datadog_setup());
}

fn backtest_of(source: CredentialSource, native_jobs: bool) -> Backtest {
    Backtest {
        source,
        native_jobs,
    }
}

#[test]
fn a_preview_is_tried_with_whichever_credential_the_backtest_holds() {
    // Spec 1.9: a `[tenants.backtest]` credential is not assumed read-only. The
    // preview is tried with it, and a tenant that refuses it for privilege is
    // replayed (the executor's fallback), so the credential decides nothing here.
    let preview = NativeWrite::Preview;
    // `native_jobs` does not change an Elastic-style preview.
    for native_jobs in [false, true] {
        for source in [CredentialSource::Setup, CredentialSource::ReadOnly] {
            assert_eq!(
                backtest_of(source, native_jobs).native(preview),
                Native::Allowed,
                "{source:?} {native_jobs}"
            );
        }
    }
}

#[test]
fn a_job_needs_native_jobs_and_a_credential_that_may_write() {
    let job = NativeWrite::Job;
    assert_eq!(
        backtest_of(CredentialSource::Setup, true).native(job),
        Native::Allowed
    );
    assert_eq!(
        backtest_of(CredentialSource::ReadOnly, true).native(job),
        Native::FallBack
    );
    // Not asked for: the ordinary plan, not a fallback, whichever credential.
    assert_eq!(
        backtest_of(CredentialSource::Setup, false).native(job),
        Native::NotRequested
    );
    assert_eq!(
        backtest_of(CredentialSource::ReadOnly, false).native(job),
        Native::NotRequested
    );
}

#[test]
fn unset_variables_are_sorted_once_and_leave_out_the_set_ones() {
    let setup =
        table("a = \"$ZED\"\nb = \"${ALPHA}\"\nc = \"$ZED\"\nd = \"$SET\"\ne = \"plain\"\nf = 3\n");
    let env = Environment::from_pairs([("SET", "1")]);
    assert_eq!(unset_variables(&setup, &env), ["ALPHA", "ZED"]);
    assert_eq!(
        unset_variables(
            &setup,
            &Environment::from_pairs([("SET", ""), ("ZED", ""), ("ALPHA", "")])
        ),
        // A variable set to nothing is as unset as one not set at all.
        ["ALPHA", "SET", "ZED"]
    );
    assert!(
        unset_variables(
            &setup,
            &Environment::from_pairs([("SET", "1"), ("ZED", "z"), ("ALPHA", "a")])
        )
        .is_empty()
    );
}

fn settings() -> HttpSettings {
    HttpSettings::default()
}

fn full_env() -> Environment {
    Environment::from_pairs([
        ("WS_ID", "ws-id"),
        ("SUB", "sub"),
        ("DEPLOY_TENANT", "deploy-tenant"),
        ("DEPLOY_CLIENT", "deploy-client"),
        ("DEPLOY_SECRET", "deploy-secret-value"),
        ("RO_CLIENT", "ro-client"),
        ("RO_SECRET", "ro-secret-value"),
    ])
}

fn secret(tenant: &Tenant, key: &str) -> String {
    tenant.secret(key).unwrap().expose().to_owned()
}

#[test]
fn a_backtest_connects_with_the_read_only_credential_and_keeps_the_rest_of_the_setup() {
    let backtest =
        table("azure_client_id = \"$RO_CLIENT\"\nazure_client_secret = \"$RO_SECRET\"\n");
    let (tenant, _http, held) = backtest_connection(
        "sentinel",
        "prod",
        &sentinel_setup(),
        Some(&backtest),
        &full_env(),
        &settings(),
        None,
    )
    .unwrap();
    assert_eq!(held.source, CredentialSource::ReadOnly);
    assert_eq!(secret(&tenant, "azure_client_id"), "ro-client");
    assert_eq!(secret(&tenant, "azure_client_secret"), "ro-secret-value");
    assert_eq!(secret(&tenant, "azure_tenant_id"), "deploy-tenant");
    assert_eq!(secret(&tenant, "workspace_id"), "ws-id");
    // Nothing prints a value.
    let shown = format!("{tenant:?}");
    assert!(!shown.contains("ro-secret-value"), "{shown}");
    assert!(!shown.contains("deploy-secret-value"), "{shown}");
}

#[test]
fn a_backtest_without_the_table_connects_with_the_setup_credential() {
    let (tenant, _http, held) = backtest_connection(
        "sentinel",
        "prod",
        &sentinel_setup(),
        None,
        &full_env(),
        &settings(),
        None,
    )
    .unwrap();
    assert_eq!(held, Backtest::SETUP);
    assert_eq!(secret(&tenant, "azure_client_id"), "deploy-client");
    assert_eq!(
        secret(&tenant, "azure_client_secret"),
        "deploy-secret-value"
    );
}

#[test]
fn an_unset_backtest_variable_is_a_missing_credential_naming_it_not_a_fallback_to_setup() {
    // RO_SECRET is unset: the tenant is unreachable, and the setup's secret
    // (which is set) is not used in its place.
    let env = Environment::from_pairs([
        ("WS_ID", "w"),
        ("SUB", "s"),
        ("DEPLOY_TENANT", "t"),
        ("DEPLOY_CLIENT", "c"),
        ("DEPLOY_SECRET", "deploy-secret-value"),
        ("RO_CLIENT", "ro-client"),
    ]);
    let backtest =
        table("azure_client_id = \"$RO_CLIENT\"\nazure_client_secret = \"$RO_SECRET\"\n");
    let error = backtest_connection(
        "sentinel",
        "prod",
        &sentinel_setup(),
        Some(&backtest),
        &env,
        &settings(),
        None,
    )
    .unwrap_err();
    assert!(
        matches!(
            &error,
            ConnectorError::MissingCredential { key, variable, .. }
                if key == "azure_client_secret" && variable == "RO_SECRET"
        ),
        "{error:?}"
    );
    let (merged, _) = backtest_setup("sentinel", "prod", &sentinel_setup(), &backtest).unwrap();
    assert_eq!(unset_variables(&merged, &env), ["RO_SECRET"]);
}

#[test]
fn a_refused_table_fails_before_a_client_is_built() {
    let backtest = table("azure_client_secret = \"literal\"\n");
    let error = backtest_connection(
        "sentinel",
        "prod",
        &sentinel_setup(),
        Some(&backtest),
        &full_env(),
        &settings(),
        None,
    )
    .unwrap_err();
    assert!(matches!(error, ConnectorError::Setup { .. }), "{error:?}");
    assert!(!message(&error).contains("literal\""));
}

/// A deploy, a query and a drift run open a tenant from its `setup` alone:
/// their builders take no table, so a `[tenants.backtest]` credential, set or
/// not, is never read. `deploy_connection` is the deploy's and the drift run's;
/// `connect` the query's, `sync`'s and `validate --live`'s.
#[test]
fn the_deploy_drift_and_query_builders_read_the_setup_credentials_only() {
    let env = full_env();
    let setup = sentinel_setup();
    let (deploy, _) =
        deploy_connection("sentinel", "prod", &setup, &env, Mode::Required, None).unwrap();
    assert_eq!(
        secret(&deploy, "azure_client_secret"),
        "deploy-secret-value"
    );
    assert_eq!(secret(&deploy, "azure_client_id"), "deploy-client");
    let (query, _) = connect(
        "sentinel",
        "prod",
        &setup,
        &env,
        Mode::Required,
        &settings(),
        None,
    )
    .unwrap();
    assert_eq!(secret(&query, "azure_client_secret"), "deploy-secret-value");
    assert_eq!(secret(&query, "azure_client_id"), "deploy-client");
}

#[test]
fn a_backtest_connection_waits_as_long_as_the_platforms_backtester_lets_a_request_wait() {
    use std::time::Duration;
    let (tenant, http, _) = backtest_connection(
        "sentinel",
        "prod",
        &sentinel_setup(),
        None,
        &full_env(),
        &settings(),
        None,
    )
    .unwrap();
    // Sentinel's server wait (600 s) and its margin (30 s).
    assert_eq!(http.read_timeout(), Duration::from_secs(630));
    // and the connect timeout is the tenant's own, never the request's
    assert_eq!(tenant.http.timeout, settings().timeout);
    assert!(settings().timeout < Duration::from_secs(630));
}

#[test]
fn a_backtest_connection_keeps_a_longer_timeout_than_the_backtesters() {
    use std::time::Duration;
    let long = HttpSettings {
        timeout: Duration::from_secs(3_600),
        ..HttpSettings::default()
    };
    let (tenant, http, _) = backtest_connection(
        "sentinel",
        "prod",
        &sentinel_setup(),
        None,
        &full_env(),
        &long,
        None,
    )
    .unwrap();
    assert_eq!(tenant.http.timeout, Duration::from_secs(3_600));
    assert_eq!(http.read_timeout(), Duration::from_secs(3_600));
}

#[test]
fn a_deploy_connection_has_no_read_timeout_of_its_own() {
    // only a backtest raises the read side: every other caller reads for
    // `timeout`, exactly as before
    let (tenant, http) = deploy_connection(
        "sentinel",
        "prod",
        &sentinel_setup(),
        &full_env(),
        Mode::Required,
        None,
    )
    .unwrap();
    assert_eq!(http.read_timeout(), tenant.http.timeout);
}

#[test]
fn every_backtesters_connection_reads_for_what_its_limits_ask() {
    // A backtester that built its own client from the tenant's settings would
    // get the base read timeout again: every platform with a backtester is
    // connected through `backtest_connection`, and its client reads for the
    // platform's own limit (or the tenant's own timeout when that is longer, as
    // Elastic's 75 s is under the default 120 s), with the tenant's connect
    // timeout untouched.
    let env = full_env();
    let registry = builtin_with(&env);
    let mut seen = Vec::new();
    for id in registry.ids() {
        let Some(backtester) = registry.get(id).and_then(|platform| platform.backtester()) else {
            continue;
        };
        let limits = backtester.limits();
        let (tenant, http, _) =
            backtest_connection(id, "prod", &Object::new(), None, &env, &settings(), None).unwrap();
        assert_eq!(
            http.read_timeout(),
            read_timeout(&limits, &settings()),
            "{id}"
        );
        assert!(http.read_timeout() >= limits.request_timeout, "{id}");
        assert_eq!(tenant.http.timeout, settings().timeout, "{id}");
        seen.push(id.to_owned());
    }
    seen.sort();
    assert!(seen.len() >= 9, "{seen:?}");
    assert!(seen.iter().any(|id| id == "sentinel"));
}

/// A listener whose accept queue is full, so that a further connection hangs
/// instead of being refused or accepted; `None` where the system does not do
/// that (the connection is accepted or refused at once).
fn hanging_address() -> Option<(
    std::net::TcpListener,
    Vec<std::net::TcpStream>,
    std::net::SocketAddr,
)> {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").ok()?;
    let address = listener.local_addr().ok()?;
    let mut held = Vec::new();
    for _ in 0..2_000 {
        match std::net::TcpStream::connect_timeout(&address, std::time::Duration::from_millis(100))
        {
            Ok(stream) => held.push(stream),
            // the queue is full: the connection hangs
            Err(error) if error.kind() == std::io::ErrorKind::TimedOut => {
                return Some((listener, held, address));
            }
            Err(_) => return None,
        }
    }
    None
}

#[test]
fn an_unreachable_tenant_fails_within_its_connect_timeout_not_the_requests() {
    use std::time::{Duration, Instant};
    let Some((_listener, _held, address)) = hanging_address() else {
        // this system does not leave a connection hanging; the transport's own
        // test (`a_read_timeout_of_its_own_leaves_the_connect_timeout_alone`)
        // holds the connect side there
        return;
    };
    // Sentinel's backtest waits 630 s for an answer; the tenant's own timeout
    // is 300 ms, and that is all a tenant that cannot be reached may take.
    let base = HttpSettings {
        timeout: Duration::from_millis(300),
        ..HttpSettings::default()
    };
    let (_tenant, http, _) = backtest_connection(
        "sentinel",
        "prod",
        &sentinel_setup(),
        None,
        &full_env(),
        &base,
        None,
    )
    .unwrap();
    assert_eq!(http.read_timeout(), Duration::from_secs(630));
    let request = http
        .request(
            opentide_connectors::transport::Method::GET,
            &format!("http://{address}/"),
        )
        .build()
        .unwrap();
    let started = Instant::now();
    let answered = opentide_connectors::runtime::block_on(async {
        http.send(request, &tokio_util::sync::CancellationToken::new())
            .await
    })
    .unwrap();
    let took = started.elapsed();
    assert!(answered.is_err(), "reached a listener that never accepts");
    assert!(took < Duration::from_secs(10), "{took:?}");
}
