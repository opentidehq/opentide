//! The dry run's entry per rule shows what each tenant receives (#2095):
//! `bodies`, the body of every tenant the run reaches, by name, beside
//! `api_request` and `tenant` (the first's); a rule to disable or delete is
//! shown as it is sent; a compile failure names its tenant.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::{Json, Owned, Rule, preview};
use opentide_schema::platforms::PlatformKey;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

/// A Datadog rule in `status`, which notifies the `soc` alias.
fn datadog_rule(status: &str) -> String {
    format!(
        "name: Failed logins\nmetadata:\n  uuid: 11111111-2222-4333-8444-555555555555\n  \
         schema: rule::1.0\n  version: 1\n  created: \"2026-01-01\"\n  modified: \"2026-01-02\"\n  \
         tlp: clear\n  author: Detection Engineering\ndescription: Failed logins.\n\
         configurations:\n  datadog:\n    schema: platform::datadog::1.0\n    status: {status}\n    \
         queries:\n      - query: source:x\n    cases:\n      - condition: a > 1\n        \
         notify: [soc]\n"
    )
}

/// `eu` and `us` know the `soc` alias and tag differently; `bare` does not
/// know it.
const DATADOG_TENANTS: &str = "[platform]\nenabled = true\n\n\
    [[tenants]]\nname = \"eu\"\n[tenants.setup]\nsite = \"datadoghq.eu\"\n\
    tags = [\"region:eu\"]\n[tenants.setup.notifications]\nsoc = \"@slack-eu\"\n\n\
    [[tenants]]\nname = \"us\"\n[tenants.setup]\nsite = \"datadoghq.com\"\n\
    tags = [\"region:us\"]\n[tenants.setup.notifications]\nsoc = \"@slack-us\"\n\n\
    [[tenants]]\nname = \"bare\"\n[tenants.setup]\nsite = \"datadoghq.com\"\n";

fn workspace(platform: &str, config: &str, rule: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/r.yaml", rule.to_owned());
    fs.write(
        format!("/ws/.opentide/configurations/platforms/{platform}.toml"),
        config.to_owned(),
    );
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

/// The dry run's entry for the workspace's one rule on `platform`, sent to
/// `tenants`, where the deployment state records the ids `ids` (tenant,
/// id).
fn entry(workspace: &Workspace, platform: &str, tenants: &[&str], ids: &[(&str, &str)]) -> Json {
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index
        .get("rule", "11111111-2222-4333-8444-555555555555")
        .unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let tenants: Vec<String> = tenants.iter().map(|name| (*name).to_owned()).collect();
    let known = |tenant: &str| {
        ids.iter()
            .find(|(name, _)| *name == tenant)
            .map(|(_, id)| (*id).to_owned())
    };
    preview::preview_planned(&cx, &PlatformKey::new(platform), &rule, &tenants, &known)
}

fn bodies(entry: &Json) -> &opentide_compile::json::Object {
    entry.get("bodies").unwrap().as_object().unwrap()
}

#[test]
fn each_tenant_has_the_body_it_receives_and_the_first_is_the_api_request() {
    let ws = workspace("datadog", DATADOG_TENANTS, &datadog_rule("PRODUCTION"));
    let shown = entry(&ws, "datadog", &["eu", "us"], &[]);
    assert_eq!(shown.get("tenant").and_then(Json::as_str), Some("eu"));
    let bodies = bodies(&shown);
    assert_eq!(bodies.keys().collect::<Vec<_>>(), ["eu", "us"]);
    // What the first tenant receives is the entry's request, byte for byte.
    assert_eq!(
        shown.get("api_request").unwrap().to_compact(),
        bodies["eu"].to_compact()
    );
    // The tenants differ in what they are sent: tags and notification handle.
    let (eu, us) = (bodies["eu"].to_compact(), bodies["us"].to_compact());
    assert!(eu.contains("region:eu") && eu.contains("@slack-eu"), "{eu}");
    assert!(us.contains("region:us") && us.contains("@slack-us"), "{us}");
    assert!(!eu.contains("region:us") && !us.contains("region:eu"));
}

#[test]
fn a_run_that_reaches_one_tenant_has_one_body() {
    let ws = workspace("datadog", DATADOG_TENANTS, &datadog_rule("PRODUCTION"));
    let shown = entry(&ws, "datadog", &["us"], &[]);
    assert_eq!(shown.get("tenant").and_then(Json::as_str), Some("us"));
    assert_eq!(bodies(&shown).keys().collect::<Vec<_>>(), ["us"]);
}

#[test]
fn a_run_that_reaches_no_tenant_has_no_bodies() {
    let ws = workspace("datadog", DATADOG_TENANTS, &datadog_rule("PRODUCTION"));
    let shown = entry(&ws, "datadog", &[], &[]);
    assert!(shown.get("bodies").is_none(), "{shown:?}");
    assert!(shown.get("tenant").is_none(), "{shown:?}");
}

#[test]
fn a_compile_failure_names_the_tenant_it_failed_for() {
    let ws = workspace("datadog", DATADOG_TENANTS, &datadog_rule("PRODUCTION"));
    // `eu` compiles; `bare` lacks the `soc` alias the rule notifies.
    let shown = entry(&ws, "datadog", &["eu", "bare"], &[]);
    assert_eq!(shown.get("status").and_then(Json::as_str), Some("failed"));
    let error = shown.get("error").and_then(Json::as_str).unwrap();
    assert!(error.ends_with("(tenant 'bare')"), "{error}");
    assert!(shown.get("bodies").is_none(), "{shown:?}");
}

#[test]
fn a_rule_to_disable_is_shown_as_the_disable_alone() {
    let ws = workspace("datadog", DATADOG_TENANTS, &datadog_rule("DISABLED"));
    // Datadog turns the rule off and reads its `version` as it sends; a
    // tenant whose state holds no id is sent nothing.
    let shown = entry(&ws, "datadog", &["eu", "us"], &[("eu", "abc-123")]);
    let bodies = bodies(&shown);
    assert_eq!(
        bodies["eu"].to_compact(),
        r#"{"method":"PUT","path":"/api/v2/security_monitoring/rules/abc-123","body":{"isEnabled":false,"version":"<tenant-read:version>"}}"#
    );
    assert_eq!(bodies["us"], Json::Null);
    assert_eq!(shown.get("api_request"), Some(&bodies["eu"]));
    assert_eq!(shown.get("status"), None);
}

#[test]
fn a_rule_to_delete_is_sent_no_body() {
    let ws = workspace("datadog", DATADOG_TENANTS, &datadog_rule("REMOVED"));
    let shown = entry(&ws, "datadog", &["eu", "us"], &[("eu", "abc-123")]);
    let bodies = bodies(&shown);
    assert_eq!(bodies["eu"], Json::Null);
    assert_eq!(bodies["us"], Json::Null);
    assert_eq!(shown.get("api_request"), Some(&Json::Null));
}

/// A deploy compiles nothing for a rule to delete, or to disable with no id
/// recorded, so a tenant that could not take the rule does not fail it: `bare`
/// lacks the `soc` alias the rule notifies.
#[test]
fn a_rule_a_deploy_compiles_nothing_for_does_not_fail_on_a_tenant_that_cannot_take_it() {
    for (status, ids) in [("REMOVED", vec![("bare", "x")]), ("DISABLED", vec![])] {
        let ws = workspace("datadog", DATADOG_TENANTS, &datadog_rule(status));
        let shown = entry(&ws, "datadog", &["eu", "bare"], &ids);
        assert_eq!(shown.get("status"), None, "{status}: {shown:?}");
        assert_eq!(bodies(&shown)["bare"], Json::Null, "{status}");
    }
}

#[test]
fn a_rule_to_release_is_shown_whole_whatever_the_state_holds() {
    let ws = workspace("datadog", DATADOG_TENANTS, &datadog_rule("PRODUCTION"));
    let with = entry(&ws, "datadog", &["eu"], &[("eu", "abc-123")]);
    let without = entry(&ws, "datadog", &["eu"], &[]);
    assert_eq!(with, without);
    assert!(with.get("api_request").unwrap().get("body").is_some());
}

/// A Sentinel rule is its own id on the tenant: a disabled one is sent as
/// the compiled rule, off.
#[test]
fn a_platform_that_keeps_no_id_shows_the_rule_to_disable_as_compiled() {
    const RULE: &str = "name: Rule\nmetadata:\n  uuid: 11111111-2222-4333-8444-555555555555\n  \
        schema: rule::1.0\ndescription: d\nconfigurations:\n  elastic:\n    status: DISABLED\n    \
        type: query\n    language: kuery\n    query: 'process.name: \"cmd.exe\"'\n    \
        scheduling:\n      interval: 5m\n";
    const TENANTS: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"basic\"\n\
        [tenants.setup]\nurl = \"https://kibana.invalid\"\ntags = [\"soc\"]\n\n\
        [[tenants]]\nname = \"full\"\n[tenants.setup]\nurl = \"https://kibana-full.invalid\"\n";
    let ws = workspace("elastic", TENANTS, RULE);
    let shown = entry(&ws, "elastic", &["basic", "full"], &[]);
    let bodies = bodies(&shown);
    assert_eq!(bodies.keys().collect::<Vec<_>>(), ["basic", "full"]);
    for body in bodies.values() {
        assert_eq!(
            body.get("payload").unwrap().get("enabled"),
            Some(&Json::Bool(false)),
            "{body:?}"
        );
    }
    // Each tenant's own tags are in its own body.
    assert!(bodies["basic"].to_compact().contains("\"soc\""));
    assert!(!bodies["full"].to_compact().contains("\"soc\""));
}

/// A Sentinel rule, to preview on one tenant, on two, and on none.
const SENTINEL_RULE: &str = "name: Rule\nmetadata:\n  uuid: 11111111-2222-4333-8444-555555555555\n  \
    schema: rule::1.0\ndescription: d\nresponse:\n  alert_severity: High\nconfigurations:\n  sentinel:\n    status: STAGING\n    \
    query: SecurityEvent\n    scheduling:\n      frequency: PT1H\n      lookback: PT1H\n    \
    alert:\n      create_incident: true\n    grouping:\n      event: SingleAlert\n      \
    alert:\n        enabled: false\n";

/// Two Sentinel tenants.
const SENTINEL_TENANTS: &str = "[platform]\nenabled = true\n\n\
    [[tenants]]\nname = \"eu\"\n[tenants.setup]\nssl = true\nresource_group = \"soc-rg\"\n\
    workspace_name = \"eu-workspace\"\nworkspace_id = \"11111111-2222-4333-8444-555555555555\"\n\
    azure_tenant_id = \"contoso\"\nazure_subscription_id = \"sub-0001\"\n\
    azure_client_id = \"app\"\nazure_client_secret = \"secret\"\n\n\
    [[tenants]]\nname = \"us\"\n[tenants.setup]\nssl = true\nresource_group = \"soc-rg\"\n\
    workspace_name = \"us-workspace\"\nworkspace_id = \"11111111-2222-4333-8444-666666666666\"\n\
    azure_tenant_id = \"contoso\"\nazure_subscription_id = \"sub-0001\"\n\
    azure_client_id = \"app\"\nazure_client_secret = \"secret\"\n";

#[test]
fn a_sentinel_rule_has_the_body_each_tenant_receives() {
    let ws = workspace("sentinel", SENTINEL_TENANTS, SENTINEL_RULE);
    let shown = entry(&ws, "sentinel", &["eu", "us"], &[]);
    assert_eq!(shown.get("tenant").and_then(Json::as_str), Some("eu"));
    let bodies = bodies(&shown);
    assert_eq!(bodies.keys().collect::<Vec<_>>(), ["eu", "us"]);
    assert_eq!(
        shown.get("api_request").unwrap().to_compact(),
        bodies["eu"].to_compact()
    );
    let body = r#"{"kind":"Scheduled","properties":{"enabled":true,"query":"SecurityEvent","suppressionEnabled":false,"suppressionDuration":"PT01H00M00S","queryFrequency":"PT01H00M00S","queryPeriod":"PT01H00M00S","alertDetailsOverride":{},"eventGroupingSettings":{"aggregationKind":"SingleAlert"},"incidentConfiguration":{"createIncident":true,"groupingConfiguration":{"enabled":false,"lookbackDuration":"PT01H00M00S","reopenClosedIncident":false,"matchingMethod":"AllEntities"}},"severity":"High","displayName":"Rule","description":"d"}}"#;
    assert_eq!(bodies["eu"].to_compact(), body);
    assert_eq!(bodies["us"].to_compact(), body);
}

#[test]
fn a_sentinel_rule_on_no_tenant_is_compiled_for_the_preview_tenant() {
    let ws = workspace("sentinel", SENTINEL_TENANTS, SENTINEL_RULE);
    let shown = entry(&ws, "sentinel", &[], &[]);
    assert!(shown.get("bodies").is_none(), "{shown:?}");
    assert!(shown.get("api_request").is_some(), "{shown:?}");
}

#[test]
fn a_read_back_is_compared_with_the_body_sent_with_the_recorded_ids() {
    const NAMED: &str = "99999999-2222-4333-8444-555555555555";
    let rule = datadog_rule("PRODUCTION").replace(
        "- query: source:x\n",
        &format!("- query: source:x\n        from: signals\n        rules: [{NAMED}]\n"),
    );
    let ws = workspace("datadog", DATADOG_TENANTS, &rule);
    let owned = Owned::new(&Vocabularies::bundled(), &ws.configuration().resolved).unwrap();
    let index = ws.index().clone();
    let cx = owned.context(&index);
    let object = index
        .get("rule", "11111111-2222-4333-8444-555555555555")
        .unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let ids = [(NAMED.to_owned(), "q7x-2mf-k9d".to_owned())].into();
    let shown = entry(&ws, "datadog", &["eu"], &[]);
    let dry = bodies(&shown)["eu"].get("body").unwrap().to_compact();
    assert!(dry.contains(&format!("<rule:{NAMED}>")), "{dry}");
    let sent = preview::datadog_body(&cx, &rule, "eu", &ids).map(|body| body.to_compact());
    assert_eq!(
        sent,
        Some(dry.replace(&format!("<rule:{NAMED}>"), "q7x-2mf-k9d"))
    );
    assert_eq!(preview::datadog_body(&cx, &rule, "other", &ids), None);
}
