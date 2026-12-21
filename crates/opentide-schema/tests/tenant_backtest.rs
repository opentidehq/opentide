//! `[tenants.backtest]` (specifications `backtest` 1.0, "Safety and cost"):
//! every platform file's tenant model takes the table, closed, its credentials
//! `$NAME` placeholders, and `native_jobs` Datadog's alone.

use opentide_schema::configuration::checks::{self, Layers};
use opentide_schema::configuration::models::{NATIVE_JOBS_KEY, backtest_credential_keys};
use opentide_schema::configuration::{Finding, Severity};
use opentide_schema::platforms::PlatformId;

/// Each platform's file name, a valid `[tenants.setup]` body and one
/// credential key its `[tenants.backtest]` takes.
const TENANTS: [(&str, &str, &str); 14] = [
    (
        "sentinel",
        "resource_group = \"rg\"\nworkspace_name = \"ws\"\nworkspace_id = \"$WS\"\nazure_tenant_id = \"$T\"\nazure_subscription_id = \"$S\"\nazure_client_id = \"$C\"\nazure_client_secret = \"$SECRET\"\n",
        "azure_client_secret",
    ),
    (
        "splunk",
        "url = \"https://splunk.example\"\nport = 8089\napp = \"search\"\ntoken = \"$TOKEN\"\n",
        "token",
    ),
    (
        "carbon_black_cloud",
        "url = \"https://cbc.example\"\norg_key = \"ORG\"\ntoken = \"$TOKEN\"\n",
        "token",
    ),
    (
        "sentinel_one",
        "url = \"https://s1.example\"\naccount_id = \"1\"\napi_token = \"$TOKEN\"\n",
        "api_token",
    ),
    (
        "microsoft_defender",
        "tenant_id = \"$T\"\nclient_id = \"$C\"\nclient_secret = \"$SECRET\"\n",
        "client_secret",
    ),
    (
        "crowdstrike",
        "api = \"us-1\"\nclient_id = \"$ID\"\nclient_secret = \"$SECRET\"\ncustomer_id = \"cid\"\n",
        "client_secret",
    ),
    (
        "harfanglab",
        "url = \"https://hl.example\"\napi_token = \"$TOKEN\"\nsigma_source_id = \"src\"\n",
        "api_token",
    ),
    (
        "elastic",
        "url = \"https://kibana.example\"\nelasticsearch_url = \"https://es.example\"\napi_key = \"$KEY\"\nspace = \"default\"\n",
        "api_key",
    ),
    (
        "sysdig",
        "url = \"https://sysdig.example\"\napi_token = \"$TOKEN\"\n",
        "api_token",
    ),
    (
        "bitdefender",
        "url = \"https://bd.example\"\napi_key = \"$KEY\"\n",
        "api_key",
    ),
    (
        "exabeam",
        "region = \"us-west\"\nclient_id = \"$ID\"\nclient_secret = \"$SECRET\"\n",
        "client_secret",
    ),
    (
        "google_secops",
        "project = \"p\"\nlocation = \"eu\"\ninstance = \"i\"\n",
        "credentials",
    ),
    (
        "datadog",
        "api_key = \"$KEY\"\napp_key = \"$APP\"\n",
        "app_key",
    ),
    (
        "graylog",
        "url = \"https://graylog.example\"\ntoken = \"$TOKEN\"\n",
        "token",
    ),
];

fn issues(platform: &str, setup: &str, backtest: &str) -> Vec<Finding> {
    let text = format!("[[tenants]]\nname = \"prod\"\n[tenants.setup]\n{setup}{backtest}");
    checks::text_issues(
        &format!("/w/.opentide/configurations/platforms/{platform}.toml"),
        &text,
        &Layers::default(),
    )
}

fn backtest(body: &str) -> String {
    format!("[tenants.backtest]\n{body}")
}

fn rows(found: &[Finding]) -> Vec<(String, Severity, Vec<String>)> {
    found
        .iter()
        .map(|f| (f.code.clone(), f.severity, f.field_path.clone()))
        .collect()
}

#[test]
fn every_platform_tenant_is_valid_without_the_table() {
    for (platform, setup, _) in TENANTS {
        assert_eq!(rows(&issues(platform, setup, "")), [], "{platform}");
    }
}

#[test]
fn every_platform_tenant_takes_an_empty_table() {
    for (platform, setup, _) in TENANTS {
        assert_eq!(
            rows(&issues(platform, setup, &backtest(""))),
            [],
            "{platform}"
        );
    }
}

#[test]
fn every_platform_tenant_takes_a_credential_placeholder() {
    for (platform, setup, key) in TENANTS {
        let table = backtest(&format!("{key} = \"$READONLY\"\n"));
        assert_eq!(rows(&issues(platform, setup, &table)), [], "{platform}");
    }
}

#[test]
fn a_literal_credential_is_refused_at_its_key() {
    for (platform, setup, key) in TENANTS {
        let table = backtest(&format!("{key} = \"hunter2-literal\"\n"));
        let found = issues(platform, setup, &table);
        assert_eq!(found.len(), 1, "{platform}: {found:?}");
        assert_eq!(
            found[0].field_path,
            ["tenants", "0", "backtest", key],
            "{platform}"
        );
        assert_eq!(found[0].severity, Severity::Error, "{platform}");
        assert_eq!(found[0].code, "backtest_invalid_value", "{platform}");
        assert!(
            !found[0].message.contains("hunter2-literal"),
            "{platform}: {}",
            found[0].message
        );
    }
}

#[test]
fn a_key_that_is_not_a_credential_is_an_unknown_key() {
    // `url` is a setting of the tenant, never replaced by a backtest.
    for (platform, setup, _) in TENANTS {
        let found = issues(platform, setup, &backtest("url = \"https://x.example\"\n"));
        assert_eq!(
            rows(&found),
            [(
                "backtest_unknown_key".to_owned(),
                Severity::Error,
                ["tenants", "0", "backtest", "url"]
                    .map(String::from)
                    .to_vec()
            )],
            "{platform}"
        );
    }
}

#[test]
fn a_table_the_setup_does_not_have_a_key_for_is_refused() {
    // Sentinel's secret is `azure_client_secret`; Defender's `client_secret`.
    let (_, setup, _) = TENANTS[0];
    let found = issues("sentinel", setup, &backtest("client_secret = \"$X\"\n"));
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].code, "backtest_unknown_key");
}

#[test]
fn native_jobs_is_accepted_on_datadog_and_a_boolean() {
    let (_, setup, _) = TENANTS[12];
    for value in ["true", "false"] {
        let found = issues(
            "datadog",
            setup,
            &backtest(&format!("native_jobs = {value}\n")),
        );
        assert_eq!(rows(&found), [], "{value}");
    }
    let found = issues("datadog", setup, &backtest("native_jobs = \"yes\"\n"));
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].code, "backtest_invalid_value");
    assert_eq!(
        found[0].field_path,
        ["tenants", "0", "backtest", "native_jobs"]
    );
    assert_eq!(found[0].severity, Severity::Error);
}

#[test]
fn native_jobs_is_an_error_naming_the_platform_on_every_other_platform() {
    for (platform, setup, _) in TENANTS {
        if platform == "datadog" {
            continue;
        }
        let found = issues(platform, setup, &backtest("native_jobs = true\n"));
        assert_eq!(found.len(), 1, "{platform}: {found:?}");
        assert_eq!(found[0].severity, Severity::Error, "{platform}");
        assert_eq!(found[0].code, "backtest_unknown_key", "{platform}");
        assert_eq!(
            found[0].field_path,
            ["tenants", "0", "backtest", "native_jobs"],
            "{platform}"
        );
        assert_eq!(
            found[0].message,
            format!(
                "native_jobs is Datadog-only: {platform} has no historical job a backtest could run"
            ),
            "{platform}"
        );
    }
}

#[test]
fn a_native_jobs_error_is_only_reworded_at_that_key() {
    // An unknown key elsewhere on a non-Datadog tenant keeps the model's words.
    let (_, setup, _) = TENANTS[0];
    let found = issues("sentinel", setup, &backtest("other = true\n"));
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].message, "unknown key");
    assert_eq!(found[0].code, "backtest_unknown_key");
}

#[test]
fn a_table_that_is_not_a_table_is_an_invalid_value() {
    let (_, setup, _) = TENANTS[0];
    let text = format!("[[tenants]]\nname = \"prod\"\nbacktest = \"x\"\n[tenants.setup]\n{setup}");
    let found = checks::text_issues(
        "/w/.opentide/configurations/platforms/sentinel.toml",
        &text,
        &Layers::default(),
    );
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].code, "backtest_invalid_value");
    assert_eq!(found[0].field_path, ["tenants", "0", "backtest"]);
}

#[test]
fn native_jobs_false_is_still_unknown_off_datadog() {
    // The key does not exist there, whatever its value.
    let (_, setup, _) = TENANTS[0];
    let found = issues("sentinel", setup, &backtest("native_jobs = false\n"));
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].code, "backtest_unknown_key");
}

#[test]
fn a_finding_outside_the_table_keeps_its_own_code() {
    let (_, setup, _) = TENANTS[0];
    let found = issues("sentinel", setup, "oops = 1\n");
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].code, "unknown_key");
}

/// What the editor's hover reads is the schema generated from these models:
/// the table and each credential key are in it, with their documentation.
#[test]
fn the_editor_schema_lists_the_table_and_its_keys() {
    let schemas = opentide_schema::generate::configuration::configuration_schemas();
    let (_, schema) = schemas
        .iter()
        .find(|(name, _)| name.contains("sentinel") && !name.contains("one"))
        .expect("a sentinel configuration schema");
    let table = &schema["$defs"]["SentinelBacktest"]["properties"];
    for key in backtest_credential_keys(PlatformId::Sentinel) {
        assert!(table[key].is_object(), "{key}: {table}");
    }
    assert!(
        table["azure_client_secret"]["description"]
            .as_str()
            .is_some_and(|text| text.contains("Replaces `setup`")),
        "{table}"
    );
    assert!(schema["$defs"]["SentinelTenant"]["properties"]["backtest"].is_object());
}

#[test]
fn each_platform_lists_its_own_credential_keys() {
    let keys = |platform| backtest_credential_keys(PlatformId::parse(platform).unwrap());
    assert_eq!(
        keys("sentinel"),
        [
            "auth",
            "azure_oidc_audience",
            "azure_tenant_id",
            "azure_client_id",
            "azure_client_secret",
            "azure_federated_token",
            "azure_federated_token_file",
            "azure_oidc_request_url",
            "azure_oidc_request_token",
        ]
    );
    assert_eq!(
        keys("microsoft_defender"),
        [
            "auth",
            "oidc_audience",
            "tenant_id",
            "client_id",
            "client_secret",
            "federated_token",
            "federated_token_file",
            "oidc_request_url",
            "oidc_request_token",
        ]
    );
    assert_eq!(keys("crowdstrike"), ["client_id", "client_secret"]);
    assert_eq!(keys("datadog"), ["api_key", "app_key"]);
    assert_eq!(keys("elastic"), ["api_key"]);
    assert_eq!(keys("splunk"), ["token"]);
    assert_eq!(keys("google_secops"), ["credentials"]);
    assert_eq!(NATIVE_JOBS_KEY, "native_jobs");
}

#[test]
fn every_platform_has_a_credential_key_and_none_names_native_jobs() {
    for platform in PlatformId::ALL {
        let keys = backtest_credential_keys(platform);
        assert!(!keys.is_empty(), "{platform}");
        assert!(!keys.contains(&NATIVE_JOBS_KEY), "{platform}");
    }
}
