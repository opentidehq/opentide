//! Deploy verification (RFC 0034, #4039) against each platform's own
//! comparison: the run is `opentide deploy`'s own flow on the
//! `deploy-tenants` fixture, the deployer takes the write, and the auditor is
//! the platform's real read-back comparison (`opentide_connectors::<platform>::
//! audit_held`), fed the body the tenant would hold after the write: the
//! body of the dry run that verification takes as the rule's expectation, as
//! the vendor answers it.
//!
//! Every built-in platform with a read-back is a row of [`platforms`], on the
//! `deploy-tenants` fixture where it has a suitable rule and on a workspace
//! the test completes otherwise (a tenant, a rule of `tests/fixtures`, the
//! vendor id state records); a typed held shape (Sentinel, Splunk, Google
//! SecOps, Carbon Black Cloud) is built from the dry run's body as the
//! platform's drift tests build it (`opentide-connectors`'s `drift_parity.rs`,
//! `opentide-cli`'s `drift_deployers.rs`).
//!
//! `deploy_verify.rs` holds the run's behaviour (the window, `--strict`, the
//! rows) with a scripted verdict; this file holds the join the first
//! `opentide drift` of these platforms lacked (`drift_deployers.rs`): a rule
//! a deploy wrote and the tenant holds as sent is verified, and one field
//! the tenant changed (a defect of the class RFC 0034 section 11.2 names: a
//! write the vendor accepts and does not keep) is `deploy_unverified`, naming
//! the field, with exit 0 and, under `--strict`, exit 1. A platform is one row
//! of [`platforms`].

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Duration;

use opentide_cli::commands::deploy_send::{Args, Context, Lines, Pace, Sent, run};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::connector::{
    Audit, AuditError, AuditRequest, Auditor, BoxFuture, DeployError, DeployOutcome, DeployRequest,
    Deployer, Operation, Platform, TenantContext, TenantState, deploying,
};
use opentide_connectors::google_secops::audit as google_secops;
use opentide_connectors::{
    Registry, bitdefender, carbon_black, crowdstrike, datadog, elastic, exabeam, graylog,
    harfanglab, microsoft_defender, sentinel, sentinel_one, splunk, sysdig,
};
use opentide_workspace::state::sysdig::{Recorded, SysdigBinding};
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

/// One platform's rule, as a deploy writes it and verification reads it.
struct Case {
    /// The platform's id, as `--platform` names it.
    platform: &'static str,
    /// The rule's UUID, in `tests/golden/fixtures/deploy-tenants` or in
    /// [`Case::files`].
    uuid: &'static str,
    /// The path verification names for the edit, when the platform's profile
    /// names it otherwise than where the held body has it (Google SecOps
    /// reads the deployment's `enabled` as `enabled`); `None`: the edit's own.
    named: Option<&'static str>,
    /// What the workspace needs that `deploy-tenants` lacks (a tenant of
    /// the platform, the rule, the vendor id its state records), as
    /// workspace-relative paths and their text.
    files: fn() -> Vec<(String, String)>,
    /// The platform's read-back comparison.
    audit_held: fn(&AuditRequest, Option<&Json>) -> Audit,
    /// What the tenant holds after the deploy wrote the rule the request
    /// expects (its body is the dry run's): in the form the tenant answers it.
    held: fn(&AuditRequest) -> Json,
    /// What the tenant changed after the write: where, and to what.
    edit: (&'static [&'static str], &'static str),
}

#[expect(
    clippy::too_many_lines,
    reason = "a table: one row for each platform, each with its held shape"
)]
fn platforms() -> Vec<Case> {
    vec![
        Case {
            platform: "crowdstrike",
            // `crowdstrike-b-update`: PATCH `[update_rule]`.
            uuid: "00000000-0000-4000-8047-000000000022",
            audit_held: crowdstrike::audit_held,
            named: None,
            files: none,
            held: |request| {
                with(
                    the_one_write(&request.body).as_array().unwrap()[0].clone(),
                    &[
                        ("rule_id", r#""stable-1""#),
                        ("created_on", r#""2026-01-01T10:00:00Z""#),
                        ("last_updated_on", r#""2026-01-02T10:00:00Z""#),
                        ("version", "3"),
                        ("user_id", r#""u-1""#),
                        ("user_uuid", r#""00000000-0000-4000-8000-000000000001""#),
                    ],
                )
            },
            edit: (&["search", "filter"], r##""#event_simpleName=Edited""##),
        },
        Case {
            platform: "sentinel_one",
            // `sentinel-one-d-update`: PUT `{data, filter}`.
            uuid: "00000000-0000-4000-8047-000000000014",
            audit_held: sentinel_one::audit_held,
            named: None,
            files: none,
            held: |request| {
                with(
                    the_one_write(&request.body).get("data").unwrap().clone(),
                    &[
                        ("id", r#""1800000000000000014""#),
                        ("accountId", r#""1001""#),
                        ("accountName", r#""Account""#),
                        ("scope", r#""account""#),
                        ("createdAt", r#""2026-01-01T09:14:07.123456Z""#),
                        ("updatedAt", r#""2026-01-02T09:14:07.123456Z""#),
                        ("creator", r#""opentide""#),
                        ("generatedAlerts", "0"),
                    ],
                )
            },
            edit: (&["s1ql"], r#""src.process.name = 'edited.exe'""#),
        },
        Case {
            platform: "microsoft_defender",
            // `microsoft-defender-b-update`: one PATCH.
            uuid: "00000000-0000-4000-8047-0000000000d2",
            audit_held: microsoft_defender::audit_held,
            named: None,
            files: none,
            held: |request| {
                with(
                    the_one_write(&request.body).clone(),
                    &[
                        ("id", r#""opentide-00000000-0000-4000-8047-0000000000d2""#),
                        ("isEnabled", "true"),
                        ("createdBy", r#""opentide-app-id""#),
                        ("createdDateTime", r#""2026-01-01T09:00:00.000Z""#),
                        ("lastModifiedBy", r#""opentide-app-id""#),
                        ("lastModifiedDateTime", r#""2026-01-02T09:00:00.000Z""#),
                    ],
                )
            },
            edit: (
                &["detectionAction", "alertTemplate", "severity"],
                r#""low""#,
            ),
        },
        Case {
            platform: "elastic",
            // `elastic-b-update`: one PUT of the rule.
            uuid: "6b2e9c14-7a31-4f58-9d0c-1e8a4b7c0002",
            audit_held: elastic::audit_held,
            // The dry run's body is `{payload, block}`: Kibana holds the payload.
            named: None,
            files: none,
            held: |request| {
                with(
                    request.body.get("payload").unwrap().clone(),
                    &[("id", r#""kb-2""#)],
                )
            },
            edit: (&["severity"], r#""low""#),
        },
        Case {
            platform: "sentinel",
            // `sentinel-a-create`: one PUT of the rule, named by its uuid.
            uuid: "00000000-0000-4000-8047-000000000071",
            named: None,
            files: none,
            audit_held: sentinel::audit_held,
            // The rule as ARM answers it: the body, the members ARM writes
            // itself and the defaults it fills in.
            held: |request| {
                let mut held = with(
                    request.body.clone(),
                    &[
                        (
                            "id",
                            r#""/subscriptions/sub-0001/resourceGroups/soc-rg/providers/Microsoft.OperationalInsights/workspaces/soc/providers/Microsoft.SecurityInsights/alertRules/00000000-0000-4000-8047-000000000071""#,
                        ),
                        ("etag", r#""\"3c00a1f2\"""#),
                        ("name", r#""00000000-0000-4000-8047-000000000071""#),
                        ("type", r#""Microsoft.SecurityInsights/alertRules""#),
                        ("systemData", r#"{"createdBy": "opentide-app-id"}"#),
                    ],
                );
                for (member, text) in [
                    ("lastModifiedUtc", r#""2026-01-02T09:00:00Z""#),
                    ("triggerOperator", r#""GreaterThan""#),
                    ("triggerThreshold", "0"),
                    ("tactics", "[]"),
                    ("techniques", "[]"),
                    ("entityMappings", "[]"),
                ] {
                    set(&mut held, &["properties", member], text);
                }
                held
            },
            // RFC 0024 section 11.2, defect 4: the tenant keeps a field the
            // repository no longer sends (here the tactics a rule once had),
            // which a redeploy does not clear.
            edit: (&["properties", "tactics"], r#"["Execution"]"#),
        },
        Case {
            platform: "splunk",
            // `splunk-a-create`: the saved search's three writes.
            uuid: "00000000-0000-4000-8047-000000000041",
            named: None,
            files: none,
            audit_held: splunk::audit_held,
            held: |request| splunk_answers(&request.body),
            // RFC 0024 section 11.2, defect 1: the search stays disabled,
            // which the deploy's unchanged check once ignored.
            edit: (&["disabled"], r#""1""#),
        },
        Case {
            platform: "harfanglab",
            // `harfanglab-a-sigma`: one PUT; the rule's id is its uuid.
            uuid: "00000000-0000-4000-8047-000000000051",
            named: None,
            files: none,
            audit_held: harfanglab::audit_held,
            held: |request| harfanglab_answers(&request.body, None),
            edit: (&["global_state"], r#""block""#),
        },
        Case {
            platform: "harfanglab",
            // `harfanglab-b-yara`: HarfangLab gives a YARA rule an id of its
            // own, which is not the uuid it was sent under (RFC 0024 section
            // 11.2, defect 5): the id is the rule's address, never compared,
            // so a rule held under another id must still be verified.
            uuid: "00000000-0000-4000-8047-000000000052",
            named: None,
            files: none,
            audit_held: harfanglab::audit_held,
            held: |request| {
                harfanglab_answers(&request.body, Some("5b2c7d34-1e0f-4c6a-9a77-3d1f2a0b9c11"))
            },
            edit: (&["global_state"], r#""block""#),
        },
        Case {
            platform: "carbon_black_cloud",
            // A rule of the tenant's `opentide` watchlist: not in
            // `deploy-tenants`, whose Carbon Black rules are to retire.
            uuid: "00000000-0000-4000-8047-000000000063",
            named: None,
            files: || {
                let retire = std::fs::read_to_string(
                    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/golden/fixtures/deploy-tenants/objects/rules/carbon-black-a-retire.yaml"),
                )
                .unwrap();
                vec![(
                    "objects/rules/carbon-black-c-create.yaml".to_owned(),
                    retire
                        .replace("000000000061", "000000000063")
                        .replace("Carbon Black retire rule", "Carbon Black create rule")
                        .replace("status: REMOVED", "status: STAGING"),
                )]
            },
            audit_held: |request, held| carbon_black::audit_held(request, held).unwrap(),
            // The report the tenant answers: the deploy body's report, with
            // the members Carbon Black fills in.
            held: |request| {
                let writes = request.body.as_array().unwrap();
                let mut report = writes[0].get("body").unwrap().clone();
                for (member, text) in [
                    ("id", r#""report-1""#),
                    ("timestamp", "1790000000"),
                    ("link", "null"),
                    ("visibility", "null"),
                ] {
                    set(&mut report, &[member], text);
                }
                let Some(Json::Array(iocs)) = report.get_mut("iocs_v2") else {
                    panic!("no iocs_v2: {report:?}")
                };
                for ioc in iocs {
                    for member in ["field", "link"] {
                        ioc.as_object_mut()
                            .unwrap()
                            .insert(member.to_owned(), Json::Null);
                    }
                }
                report
            },
            edit: (&["description"], r#""Edited in the console.""#),
        },
        Case {
            platform: "sysdig",
            // `sysdig-a-create`, bound to rule 97 in the policy 7 the tenant
            // lists, as a deploy that put it there records it.
            uuid: "00000000-0000-4000-8047-000000000031",
            named: None,
            files: || {
                vec![state_file(
                    "00000000-0000-4000-8047-000000000031",
                    "sysdig",
                    "lab",
                    r#"{"id": "97", "name": "Sysdig create rule", "policies": [7]}"#,
                )]
            },
            audit_held: |request, held| sysdig::audit_held(request, held, &[]),
            held: |request| {
                with(
                    request.body.clone(),
                    &[
                        ("id", "97"),
                        ("version", "1"),
                        ("origin", r#""Secure UI""#),
                        ("createdOn", "1700000000000"),
                        ("modifiedOn", "1700000100000"),
                    ],
                )
            },
            edit: (&["details", "priority"], r#""notice""#),
        },
        Case {
            platform: "graylog",
            // A Graylog 7.1 event definition, as the stand-in server's
            // version compiles it for the tenant.
            uuid: "00000000-0000-4000-8003-000000000061",
            named: None,
            files: || {
                vec![
                    tenant_file(
                        "graylog",
                        "soc",
                        &format!(
                            "url = \"{}\"\ntoken = \"$GRAYLOG_TOKEN\"\nstreams = [\"sysmon\"]\n\
                             [tenants.setup.stream_ids]\nsysmon = \"65f0c0ffee0123456789abcd\"",
                            graylog_url()
                        ),
                    ),
                    rule_file("graylog-filter", "graylog/rule-graylog-filter-1.1.yaml"),
                    state_file(
                        "00000000-0000-4000-8003-000000000061",
                        "graylog",
                        "soc",
                        r#""65f0c0ffee0123456789ab01""#,
                    ),
                ]
            },
            audit_held: graylog::audit_held,
            // The definition the request wraps (`entity`), with what Graylog
            // writes itself.
            held: |request| {
                let mut held = request.body.get("entity").unwrap().clone();
                for (member, text) in [
                    ("id", r#""65f0c0ffee0123456789ab01""#),
                    ("state", r#""ENABLED""#),
                    ("updated_at", r#""2026-01-03T00:00:00.000Z""#),
                    ("storage", "[]"),
                    ("scheduler", r#"{"is_scheduled": true}"#),
                ] {
                    set(&mut held, &[member], text);
                }
                held
            },
            edit: (&["priority"], "3"),
        },
        Case {
            platform: "bitdefender",
            uuid: "00000000-0000-4000-8003-000000000051",
            named: None,
            files: || {
                vec![
                    tenant_file(
                        "bitdefender",
                        "eu",
                        "url = \"https://gravityzone.invalid/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n\
                         key_type = \"personal\"\n[tenants.setup.endpoint_tags]\n\
                         tier0-servers = { tag_id = \"5b680f6fb1a43d860a7b23c8\", company_id = \"61827b8036492c2fc0718722\" }",
                    ),
                    rule_file(
                        "bitdefender-detection",
                        "bitdefender/rule-bitdefender-detection-1.0.yaml",
                    ),
                    state_file(
                        "00000000-0000-4000-8003-000000000051",
                        "bitdefender",
                        "eu",
                        r#""5b680f6fb1a43d860a7b23c9""#,
                    ),
                ]
            },
            audit_held: bitdefender::audit_held,
            // The rule `getCustomRulesList` lists: the request's parameters
            // as the list answers them, with the members GravityZone adds.
            held: |request| {
                let mut held = request.body.get("params").unwrap().clone();
                let object = held.as_object_mut().unwrap();
                object.shift_remove("returnRuleId");
                for (member, text) in [
                    ("id", r#""5b680f6fb1a43d860a7b23c9""#),
                    ("companyId", r#""61827b8036492c2fc0718722""#),
                    ("owner", r#""5b680f6fb1a43d860a7b23c9""#),
                ] {
                    set(&mut held, &[member], text);
                }
                set(&mut held, &["settings", "enableAutomaticActions"], "true");
                set(&mut held, &["settings", "filters"], "[]");
                held
            },
            edit: (&["description"], r#""Edited in the console""#),
        },
        Case {
            platform: "exabeam",
            uuid: "00000000-0000-4000-8003-000000000071",
            named: None,
            files: || {
                vec![
                    tenant_file(
                        "exabeam",
                        "eu",
                        "region = \"eu\"\nclient_id = \"$EXABEAM_CLIENT_ID\"\n\
                         client_secret = \"$EXABEAM_CLIENT_SECRET\"",
                    ),
                    rule_file(
                        "exabeam-threshold",
                        "exabeam/rule-exabeam-threshold-1.0.yaml",
                    ),
                    state_file(
                        "00000000-0000-4000-8003-000000000071",
                        "exabeam",
                        "eu",
                        r#""016dbc1d-a727-43df-a143-9546dcc81a5a""#,
                    ),
                ]
            },
            audit_held: exabeam::audit_held,
            held: |request| {
                with(
                    request.body.clone(),
                    &[
                        ("id", r#""016dbc1d-a727-43df-a143-9546dcc81a5a""#),
                        ("type", r#""custom""#),
                        ("author", r#""api-client""#),
                        ("lastModifier", r#""api-client""#),
                        ("createdAt", r#""2026-11-02T08:15:00Z""#),
                        ("updatedAt", r#""2026-11-02T08:15:00Z""#),
                        ("lastTriggeredAt", "null"),
                        ("timesTriggered", "0"),
                        ("timesSuppressed", "0"),
                        ("autoDisabled", "false"),
                    ],
                )
            },
            edit: (&["severity"], r#""medium""#),
        },
        Case {
            platform: "google_secops",
            uuid: "00000000-0000-4000-8003-000000000061",
            named: Some("enabled"),
            files: || {
                vec![
                    tenant_file(
                        "google_secops",
                        "eu",
                        "project = \"acme-secops\"\nlocation = \"eu\"\n\
                         instance = \"3f0ac524-5ae1-4bfd-b86d-53afc953e7e6\"\n\
                         credentials = \"$GOOGLE_SECOPS_CREDENTIALS\"\ndeletion = \"archive\"",
                    ),
                    rule_file(
                        "google-secops-process",
                        "google_secops/rule-google-secops-process-1.0.yaml",
                    ),
                    state_file(
                        "00000000-0000-4000-8003-000000000061",
                        "google_secops",
                        "eu",
                        r#""ru_3f0ac524-5ae1-4bfd-b86d-53afc953e7e6""#,
                    ),
                ]
            },
            audit_held: |request, held| {
                google_secops::audit_held(request, None, true, held).unwrap()
            },
            // The rule and its deployment, as the two reads answer them: the
            // text sent, and the run state the request carries.
            held: |request| {
                let name = "projects/acme-secops/locations/eu/instances/3f0ac524-5ae1-4bfd-b86d-53afc953e7e6/rules/ru_3f0ac524-5ae1-4bfd-b86d-53afc953e7e6";
                let rule = with(
                    Json::parse(&format!(
                        r#"{{"name": "{name}@v_1700000000_000000000", "revisionId": "v_1700000000_000000000"}}"#
                    ))
                    .unwrap(),
                    &[
                        ("displayName", r#""office_application_spawns_encoded_powershell""#),
                        ("author", r#""opentide""#),
                        ("compilationState", r#""SUCCEEDED""#),
                        ("type", r#""SINGLE_EVENT""#),
                    ],
                );
                let rule = with(
                    rule,
                    &[("text", &request.body.get("text").unwrap().to_compact())],
                );
                let mut deployment = request
                    .body
                    .get("run_state")
                    .and_then(|state| state.get("body"))
                    .unwrap()
                    .clone();
                for (member, text) in [
                    ("name", format!(r#""{name}/deployment""#)),
                    ("executionState", r#""DEFAULT""#.to_owned()),
                ] {
                    set(&mut deployment, &[member], &text);
                }
                Json::object([("rule", rule), ("deployment", deployment)])
            },
            // The rule the deploy enabled is held disabled.
            edit: (&["deployment", "enabled"], "false"),
        },
        Case {
            platform: "datadog",
            uuid: "00000000-0000-4000-8004-000000000001",
            named: None,
            files: || {
                vec![
                    tenant_file(
                        "datadog",
                        "eu",
                        "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"",
                    ),
                    rule_file("datadog-minimal", "datadog/rule-datadog-minimal-1.0.yaml"),
                    state_file(
                        "00000000-0000-4000-8004-000000000001",
                        "datadog",
                        "eu",
                        r#""abc-def-ghi""#,
                    ),
                ]
            },
            audit_held: datadog::audit_held,
            held: |request| {
                with(
                    request.body.clone(),
                    &[
                        ("id", r#""abc-def-ghi""#),
                        ("version", "3"),
                        ("isDefault", "false"),
                        ("createdAt", "1790000000000"),
                        ("defaultTags", "[]"),
                        ("filters", "[]"),
                    ],
                )
            },
            // The window the deploy sent is not the one the rule runs on.
            edit: (&["options", "evaluationWindow"], "900"),
        },
        // A rule whose queries name others: held with the ids the tenant gave
        // them, which the dry run shows as `<rule:UUID>` (#4722).
        Case {
            platform: "datadog",
            uuid: "00000000-0000-4000-8003-000000000143",
            named: None,
            files: || {
                let state = |uuid, id| state_file(uuid, "datadog", "eu", id);
                vec![
                    tenant_file(
                        "datadog",
                        "eu",
                        "site = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"",
                    ),
                    rule_file(
                        "datadog-signals",
                        "datadog/rule-datadog-signal-correlation-1.2.yaml",
                    ),
                    state("00000000-0000-4000-8003-000000000143", r#""abc-def-ghi""#),
                    state("00000000-0000-4000-8003-000000000110", r#""q7x-2mf-k9d""#),
                    state("00000000-0000-4000-8003-000000000141", r#""k2p-8vn-4cx""#),
                ]
            },
            audit_held: datadog::audit_held,
            held: |request| {
                let create = fixture("datadog/rule-datadog-signal-correlation-1.2.create.api.json");
                let sent = Json::parse(&create).unwrap().get("body").unwrap().clone();
                let tags = request.body.get("tags").unwrap().to_compact();
                with(sent, &[("id", r#""abc-def-ghi""#), ("tags", &tags)])
            },
            edit: (&["options", "evaluationWindow"], "900"),
        },
    ]
}

/// A platform whose tenant, rule and state `deploy-tenants` holds.
fn none() -> Vec<(String, String)> {
    Vec::new()
}

/// The Graylog 7.1 server that answers the version a verification reads
/// before it compiles the expected body for the tenant (as `opentide drift`
/// does; a version it cannot read keeps the dry run's body): the one request
/// of the test that reaches a server, answered by a stand-in on localhost.
fn graylog_url() -> String {
    graylog_stand().1.uri()
}

fn graylog_stand() -> &'static (tokio::runtime::Runtime, MockServer) {
    static SERVER: OnceLock<(tokio::runtime::Runtime, MockServer)> = OnceLock::new();
    SERVER.get_or_init(|| {
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let server = runtime.block_on(async {
            let server = MockServer::start().await;
            Mock::given(method("GET"))
                .and(path("/api/"))
                .respond_with(
                    ResponseTemplate::new(200)
                        .set_body_json(serde_json::json!({"version": "7.1.12"})),
                )
                .mount(&server)
                .await;
            server
        });
        (runtime, server)
    })
}

/// How many requests the stand-in Graylog server has answered.
fn graylog_requests() -> usize {
    let (runtime, server) = graylog_stand();
    runtime.block_on(server.received_requests()).unwrap().len()
}

/// The text of a file of `tests/fixtures`.
fn fixture(path: &str) -> String {
    std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/fixtures")
            .join(path),
    )
    .unwrap()
}

/// A tenant of `platform`: its configuration file, `setup` being the
/// tenant's `[tenants.setup]` table.
fn tenant_file(platform: &str, tenant: &str, setup: &str) -> (String, String) {
    (
        format!(".opentide/configurations/platforms/{platform}.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"{platform}\"\n\n[[tenants]]\nname = \"{tenant}\"\n\
             strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\nssl = true\n{setup}\n"
        ),
    )
}

/// What deployment state records for the rule on the tenant: the vendor id,
/// as JSON text (a string, or Sysdig's binding object).
fn state_file(uuid: &str, platform: &str, tenant: &str, binding: &str) -> (String, String) {
    (
        format!(".opentide/states/deployment/{uuid}.json"),
        format!(
            "{{\"object_uuid\": \"{uuid}\", \"platforms\": {{\"{platform}\": {{\"{tenant}\": {binding}}}}}, \
             \"schema\": \"deployment.state::1.0\"}}"
        ),
    )
}

/// A rule of `tests/fixtures` as a file of the workspace.
fn rule_file(name: &str, path: &str) -> (String, String) {
    (format!("objects/rules/{name}.yaml"), fixture(path))
}

/// The dry run shows these platforms' request as the list of its writes; the
/// one write of an update has the method, the URL and the body, and its body
/// is returned. Elastic's body is not a list and is returned as is.
fn the_one_write(expected: &Json) -> &Json {
    match expected.as_array() {
        Some(writes) => {
            assert_eq!(writes.len(), 1, "{expected:?}");
            writes[0].get("body").unwrap()
        }
        None => expected,
    }
}

/// The saved search Splunk answers after the dry run's writes: each setting
/// as text, with the settings Splunk fills in.
fn splunk_answers(writes: &Json) -> Json {
    let mut held = opentide_cli::json::Object::new();
    for write in writes.as_array().unwrap() {
        for (setting, value) in write.get("body").unwrap().as_object().unwrap() {
            if setting != "name" {
                let text = match value {
                    Json::Str(text) => text.clone(),
                    other => other.to_compact(),
                };
                held.insert(setting.clone(), Json::Str(text));
            }
        }
    }
    with(
        Json::Object(held),
        &[
            ("disabled", r#""0""#),
            ("alert.digest_mode", r#""1""#),
            ("alert.expires", r#""24h""#),
            ("alert.suppress", r#""0""#),
            ("alert.track", r#""0""#),
            ("alert_type", r#""always""#),
        ],
    )
}

/// The rule HarfangLab answers after the dry run's one PUT: the body without
/// its `overwrite`, the members HarfangLab writes itself and, when it gives
/// the rule an id of its own, that id.
fn harfanglab_answers(writes: &Json, id: Option<&str>) -> Json {
    let mut held = the_one_write(writes).clone();
    held.as_object_mut().unwrap().shift_remove("overwrite");
    let held = with(
        held,
        &[
            ("creation_date", r#""2026-01-01T09:00:00Z""#),
            ("last_update", r#""2026-01-02T09:00:00Z""#),
            ("hits", "0"),
            ("rule_level", r#""high""#),
        ],
    );
    match id {
        Some(id) => with(held, &[("id", &format!("\"{id}\""))]),
        None => with(held, &[("id", r#""00000000-0000-4000-8047-000000000051""#)]),
    }
}

/// `rule` with each of `members` (name, JSON text) added.
fn with(mut rule: Json, members: &[(&str, &str)]) -> Json {
    let object = rule.as_object_mut().unwrap();
    for (name, text) in members {
        object.insert((*name).to_owned(), Json::parse(text).unwrap());
    }
    rule
}

/// `value` with the member at `path` set to the JSON `text`.
fn set(value: &mut Json, path: &[&str], text: &str) {
    let (last, parents) = path.split_last().unwrap();
    let mut at = value;
    for key in parents {
        at = at.get_mut(key).unwrap();
    }
    at.as_object_mut()
        .unwrap()
        .insert((*last).to_owned(), Json::parse(text).unwrap());
}

/// A tenant that takes every write and holds what the case says it holds:
/// the body verification expects, as the vendor answers it, with the edit
/// when the tenant is to have changed a field.
struct Tenant {
    case: Case,
    edited: AtomicBool,
}

impl Deployer for Tenant {
    fn begin<'a>(
        &'a self,
        _cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<TenantState, DeployError>> {
        // Graylog's deployer reads the tenant's version before any rule, and
        // the sender compiles each rule for it.
        let state = if self.case.platform == "graylog" {
            TenantState::of(opentide_compile::graylog::Version(7, 1, 12))
        } else {
            TenantState::none()
        };
        Box::pin(async move { Ok(state) })
    }

    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        // A platform that keeps the vendor id reads a write answered without
        // one as the rule gone: the tenant answers the id the request named.
        let id = (request.operation != Operation::Delete).then(|| request.rule_id.clone());
        let mut outcome = DeployOutcome::new(id, request.operation);
        // Deployment state records a Sysdig rule's name and policies beside
        // its id, and refuses the id alone.
        if self.case.platform == "sysdig" {
            outcome = outcome.with_sysdig(SysdigBinding::new(
                "97",
                Recorded::new("Sysdig create rule", vec![7]),
            ));
        }
        deploying(async move { Ok(outcome) })
    }
}

impl Auditor for Tenant {
    fn wants_compiled(&self) -> bool {
        // As the platform's own auditor answers: the one whose dry-run body
        // names no watchlist.
        self.case.platform == "carbon_black_cloud"
    }

    fn audit<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        let mut held = (self.case.held)(request);
        if self.edited.load(Ordering::SeqCst) {
            let (path, text) = self.case.edit;
            set(&mut held, path, text);
        }
        let audited = (self.case.audit_held)(request, Some(&held));
        Box::pin(async move { Ok(audited) })
    }
}

struct Stand(&'static Tenant, &'static str);

impl Platform for Stand {
    fn id(&self) -> &str {
        self.1
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }

    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self.0)
    }
}

#[derive(Clone, Default)]
struct Buffer(Arc<Mutex<Vec<u8>>>);

impl std::io::Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

/// `opentide deploy --uuid <case's rule>` on the fixture, verified, with the
/// tenant as the case has it (changed after the write when `edited`).
fn deploy(case: Case, edited: bool, strict: bool) -> (Sent, Vec<Duration>) {
    let platform = case.platform;
    let uuid = case.uuid;
    let files = (case.files)();
    let tenant: &'static Tenant = Box::leak(Box::new(Tenant {
        case,
        edited: AtomicBool::new(edited),
    }));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Stand(tenant, platform)))
        .unwrap();
    let dir = tempfile::tempdir().unwrap();
    copy(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/golden/fixtures/deploy-tenants"),
        dir.path(),
    );
    for (path, text) in files {
        let path = dir.path().join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    let env = Env::from_pairs([
        ("CROWDSTRIKE_CLIENT_SECRET", "dummy-secret-1"),
        ("S1_API_TOKEN", "dummy-token-1"),
        ("DEFENDER_CLIENT_SECRET", "dummy-secret-2"),
        ("ELASTIC_API_KEY", "dummy-key-1"),
        ("AZURE_CLIENT_SECRET", "dummy-secret-3"),
        ("SPLUNK_TOKEN", "dummy-token-2"),
        ("HARFANGLAB_API_TOKEN", "dummy-token-3"),
        ("CBC_TOKEN", "dummy-token-4"),
        ("SYSDIG_SECURE_API_TOKEN", "dummy-token-5"),
        ("GRAYLOG_TOKEN", "dummy-token-6"),
        ("GRAVITYZONE_API_KEY", "dummy-key-2"),
        ("EXABEAM_CLIENT_ID", "dummy-id-1"),
        ("EXABEAM_CLIENT_SECRET", "dummy-secret-4"),
        ("DD_API_KEY", "dummy-key-3"),
        ("DD_APP_KEY", "dummy-key-4"),
        ("GOOGLE_SECOPS_CREDENTIALS", "dummy-credentials"),
    ]);
    let waited = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&waited);
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        uuids: vec![uuid.to_owned()],
        platform: Some(platform.to_owned()),
        keep_deprecated: Some(true),
        verify: true,
        strict,
        pace: Pace::new(move |wait| sink.lock().unwrap().push(wait)),
        ..Args::default()
    };
    let buffer = Buffer::default();
    let lines = Lines {
        sink: Arc::new(Mutex::new(buffer)),
        console: Console {
            colour: Colour::None,
            width: None,
        },
        silent: false,
        quiet: false,
        progress: false,
        terminal: false,
        live: None,
    };
    let never = || false;
    let sent = run(
        &args,
        &Context {
            repo: Some(dir.path().to_str().unwrap()),
            env: &env,
            cwd: dir.path(),
            proxy: None,
            interrupted: &never,
            now: jiff::Timestamp::from_second(0).unwrap(),
            registry: &registry,
            lines,
            debug: false,
        },
    );
    let waits = waited.lock().unwrap().clone();
    (sent, waits)
}

fn the_row(sent: &Sent) -> Json {
    let rows = sent
        .result
        .get("results")
        .and_then(Json::as_array)
        .unwrap()
        .clone();
    assert_eq!(rows.len(), 1, "{rows:?}");
    rows[0].clone()
}

#[test]
fn a_rule_the_tenant_holds_as_sent_is_verified() {
    for case in platforms() {
        let name = format!("{} {}", case.platform, case.uuid);
        let (sent, waits) = deploy(case, false, true);
        let row = the_row(&sent);
        assert_eq!(
            row.get("status").and_then(Json::as_str),
            Some("deployed"),
            "{name}: {row:?}"
        );
        assert_eq!(
            row.get("verified"),
            Some(&Json::Bool(true)),
            "{name}: {row:?}"
        );
        assert_eq!(
            row.get("verification").and_then(Json::as_str),
            Some("verified"),
            "{name}"
        );
        assert!(
            waits.is_empty(),
            "{name}: a rule held at once is not read again"
        );
        assert_eq!(sent.result.exit, ExitCode::Success, "{name}");
        assert_eq!(sent.result.status, Status::Completed, "{name}");
    }
}

#[test]
fn a_field_the_tenant_did_not_keep_is_unverified_and_named() {
    for case in platforms() {
        let name = format!("{} {}", case.platform, case.uuid);
        let path = case
            .named
            .map_or_else(|| case.edit.0.join("."), str::to_owned);
        let (sent, waits) = deploy(case, true, false);
        let row = the_row(&sent);
        assert_eq!(
            row.get("verified"),
            Some(&Json::Bool(false)),
            "{name}: {row:?}"
        );
        assert_eq!(
            row.get("verification").and_then(Json::as_str),
            Some("unverified"),
            "{name}"
        );
        let differences = row.get("differences").and_then(Json::as_array).unwrap();
        let paths: Vec<&str> = differences
            .iter()
            .map(|difference| difference.get("path").and_then(Json::as_str).unwrap())
            .collect();
        assert_eq!(paths, [path.as_str()], "{name}: {row:?}");
        // The whole window was used: the platform's answer never changed.
        assert_eq!(waits, [1, 2, 4, 8, 15].map(Duration::from_secs), "{name}");
        // A warning, not a failure.
        assert_eq!(sent.result.exit, ExitCode::Success, "{name}");
        assert!(
            sent.result
                .warnings
                .iter()
                .any(|warning| warning.starts_with("deploy_unverified: ")),
            "{name}: {:?}",
            sent.result.warnings
        );
    }
}

#[test]
fn strict_fails_the_run_that_left_a_field_unkept() {
    for case in platforms() {
        let name = format!("{} {}", case.platform, case.uuid);
        let (sent, _) = deploy(case, true, true);
        assert_eq!(sent.result.exit, ExitCode::Failure, "{name}");
        assert_eq!(sent.result.status, Status::Failed, "{name}");
        let code = sent.result.failure.code.as_deref();
        assert_eq!(code, Some("deploy_unverified"), "{name}");
    }
}

/// Verification compiles Graylog's expected body for the version the tenant
/// runs, as `opentide drift` does: it asked the tenant, and the rule was held
/// to the body of that version.
#[test]
fn a_graylog_rule_is_held_to_the_body_of_the_version_the_tenant_runs() {
    let case = platforms()
        .into_iter()
        .find(|case| case.platform == "graylog")
        .unwrap();
    let before = graylog_requests();
    let (sent, _) = deploy(case, false, true);
    assert_eq!(sent.result.exit, ExitCode::Success);
    assert!(
        graylog_requests() > before,
        "the tenant's version was not read"
    );
}

/// The done-when of RFC 0034 is per platform: a platform added to the
/// registry has a row here, or this fails until it has (or the reason it
/// cannot be driven this way is written here).
#[test]
fn every_built_in_platform_has_a_case() {
    let mut covered: Vec<&str> = platforms().iter().map(|case| case.platform).collect();
    covered.sort_unstable();
    covered.dedup();
    let mut built_in = opentide_schema::platforms::ids();
    built_in.sort_unstable();
    assert_eq!(covered, built_in);
}
