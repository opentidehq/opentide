//! The requests `opentide deploy` sends, built from a rule and its planned
//! action (`opentide_connectors::deploy`, #1954, #2514): the branches the
//! platforms' cassettes do not reach.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::state_plan::Planned;
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Json, Owned, Rule};
use opentide_connectors::connector::Operation;
use opentide_connectors::credentials::Mode;
use opentide_connectors::deploy::{
    BuildError, bitdefender_request, carbon_black_request, datadog_request, elastic_suppression,
    exabeam_request, graylog_request, harfanglab_request, resolved_table, splunk_request,
};
use opentide_connectors::http::HttpSettings;
use opentide_connectors::{Environment, Tenant};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/bitdefender")
}

/// Runs *check* with the fixture Bitdefender rule (every platform tested here
/// uses it: a builder that needs a rule of its own needs its own fixture), its tenant's table and a
/// compile context over the workspace that holds it.
fn with_rule(
    check: impl FnOnce(&opentide_compile::Context<'_>, &Rule, &opentide_compile::config::Tenant),
) {
    let text =
        std::fs::read_to_string(fixtures().join("rule-bitdefender-detection-1.0.yaml")).unwrap();
    let uuid = text
        .lines()
        .find_map(|line| line.trim().strip_prefix("uuid: "))
        .unwrap()
        .to_owned();
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/r.yaml", text);
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let rule = Rule::new(index.get("rule", &uuid).unwrap().root().unwrap(), None);
    let tenant: toml::Value =
        toml::from_str(&std::fs::read_to_string(fixtures().join("tenant.toml")).unwrap()).unwrap();
    let table: Json =
        serde_json::from_value(serde_json::to_value(&tenant["tenants"][0]).unwrap()).unwrap();
    let table = opentide_compile::config::Tenant::from_json(&table).unwrap();
    check(&cx, &rule, &table);
}

fn body(request: &opentide_connectors::connector::DeployRequest) -> serde_json::Value {
    serde_json::from_slice(&request.body).unwrap()
}

#[test]
fn a_bitdefender_rule_with_actions_is_marked_when_the_tenant_runs_none() {
    with_rule(|cx, rule, table| {
        let create = |automatic| {
            bitdefender_request(
                cx,
                rule,
                table,
                &Planned::Create,
                StatusStrategy::Release,
                automatic,
            )
            .unwrap()
        };
        let marked = body(&create(false));
        assert_eq!(marked["actions_unsupported"], true);
        assert!(marked["params"].is_object());
        // A tenant that runs automatic actions sends the rule as compiled.
        assert!(body(&create(true)).get("actions_unsupported").is_none());
    });
}

#[test]
fn a_delete_names_the_stored_id_and_compiles_nothing_to_send() {
    with_rule(|cx, rule, table| {
        let delete = Planned::Delete("remote-1".into());
        let strategy = StatusStrategy::Deletion;
        let bitdefender = bitdefender_request(cx, rule, table, &delete, strategy, true).unwrap();
        assert_eq!(
            (bitdefender.operation, bitdefender.rule_id.as_str()),
            (Operation::Delete, "remote-1")
        );
        assert!(bitdefender.body.is_empty());
        // Datadog and Exabeam name the id with a JSON `null` body.
        for request in [
            datadog_request(
                cx,
                rule,
                table,
                &delete,
                strategy,
                opentide_compile::datadog::References::Placeholders,
            )
            .unwrap(),
            exabeam_request(cx, rule, table, &delete, strategy).unwrap(),
        ] {
            assert_eq!(
                (request.operation, request.rule_id.as_str()),
                (Operation::Delete, "remote-1")
            );
            assert_eq!(request.body, b"null");
        }
    });
}

#[test]
fn elastic_suppression_is_a_block_that_sets_one() {
    let with = Json::object([(
        "suppression",
        Json::object([("group_by", Json::Array(vec!["host.name".into()]))]),
    )]);
    let without = Json::object([("query", "q".into())]);
    assert!(elastic_suppression(&with));
    assert!(!elastic_suppression(&without));
}

/// A Datadog rule whose signals query names another: a send resolves the
/// named rule's id from `references`; a disable, which the deployer sends
/// as `isEnabled: false` alone, reads no id and needs none (datadog-1.2).
#[test]
fn a_datadog_send_resolves_the_rules_it_names_and_a_disable_needs_none() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/datadog");
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    for name in [
        "rule-datadog-signal-correlation-1.2.yaml",
        "rule-datadog-threshold-1.0.yaml",
        "rule-datadog-sequence-1.2.yaml",
    ] {
        fs.write(
            format!("/ws/objects/rules/{name}"),
            std::fs::read_to_string(fixtures.join(name)).unwrap(),
        );
    }
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let uuid = "00000000-0000-4000-8003-000000000143";
    let rule = Rule::new(index.get("rule", uuid).unwrap().root().unwrap(), None);
    let tenant: toml::Value =
        toml::from_str(&std::fs::read_to_string(fixtures.join("tenant.toml")).unwrap()).unwrap();
    let table: Json =
        serde_json::from_value(serde_json::to_value(&tenant["tenants"][0]).unwrap()).unwrap();
    let table = opentide_compile::config::Tenant::from_json(&table).unwrap();
    let ids: opentide_compile::datadog::RuleIds = [
        (
            "00000000-0000-4000-8003-000000000110".to_owned(),
            "id-a".to_owned(),
        ),
        (
            "00000000-0000-4000-8003-000000000141".to_owned(),
            "id-b".to_owned(),
        ),
    ]
    .into_iter()
    .collect();
    let tenant_name = table.name.clone();
    let created = datadog_request(
        &cx,
        &rule,
        &table,
        &Planned::Create,
        StatusStrategy::Release,
        opentide_compile::datadog::References::Tenant {
            tenant: &tenant_name,
            ids: &ids,
        },
    )
    .unwrap();
    let payload = body(&created);
    assert_eq!(payload["queries"][0]["query"], "@workflow.rule.id:(id-a)");
    let none = opentide_compile::datadog::RuleIds::new();
    let disable = datadog_request(
        &cx,
        &rule,
        &table,
        &Planned::Update("remote-1".into()),
        StatusStrategy::Disablement,
        opentide_compile::datadog::References::Tenant {
            tenant: &tenant_name,
            ids: &none,
        },
    )
    .unwrap();
    // The rule as the dry run compiles it: the deployer turns it off by id.
    assert_eq!(
        body(&disable)["queries"][0]["query"],
        "@workflow.rule.id:(<rule:00000000-0000-4000-8003-000000000110>)"
    );
}

/// A Splunk rule with *uuid*, its block's last line *extra* (none when empty).
fn splunk_rule(uuid: &str, extra: &str) -> String {
    format!(
        "name: Splunk SPL Rule\n\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\ndescription: |\n  A Splunk \
         rule.\nstatus: STAGING\nseverity: High\ntechniques:\n  - T1059\n\nresponse:\n  \
         alert_severity: High\n\nconfigurations:\n  splunk:\n    enabled: true\n    name: Splunk \
         SPL Rule\n    status: STAGING\n    query: index=main | head 5\n    scheduling:\n      \
         schedule:\n        cron: \"0 * * * *\"\n    {extra}\n"
    )
}

/// A Splunk rule sent carries the body of the dry run (no clock) for the
/// unchanged check (#3606); its deletion names the rule and carries none.
/// On a tenant that runs Enterprise Security the saved search is the
/// correlation search's (` - Rule`), unless the block says it is not one.
#[test]
fn a_splunk_send_carries_its_dry_run_body_and_a_deletion_none() {
    let (inherits, plain) = (
        "00000000-0000-4000-8003-000000000003",
        "00000000-0000-4000-8003-000000000004",
    );
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/a.yaml", splunk_rule(inherits, ""));
    fs.write(
        "/ws/objects/rules/b.yaml",
        splunk_rule(plain, "correlation_search: false"),
    );
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let rule = |uuid: &str| Rule::new(index.get("rule", uuid).unwrap().root().unwrap(), None);
    let table = opentide_compile::config::Tenant::from_json(
        &Json::parse(r#"{"name": "splunk-1", "setup": {"enterprise_security": true}}"#).unwrap(),
    )
    .unwrap();
    let now = "2026-12-14T10:00:00Z".parse().unwrap();
    let request = |uuid: &str, deletion| {
        splunk_request(&cx, &rule(uuid), "splunk", &table, now, deletion)
            .unwrap()
            .request
    };
    let sent = request(inherits, false);
    assert_eq!(
        (sent.operation, sent.rule_id.as_str()),
        (Operation::Update, "Splunk SPL Rule - Rule")
    );
    // The schedule is a cron of its own: the dry run's body is the one sent.
    assert_eq!(sent.dry_body.as_deref(), Some(sent.body.as_slice()));
    let deletion = request(inherits, true);
    assert_eq!(
        (deletion.operation, deletion.rule_id.as_str()),
        (Operation::Delete, "Splunk SPL Rule - Rule")
    );
    assert_eq!(deletion.dry_body, None);
    assert_eq!(request(plain, false).rule_id, "Splunk SPL Rule");
}

/// A Graylog adoption is addressed to the rule's UUID. Its deletion compiles
/// nothing; any other operation carries the definition a create sends.
#[test]
fn a_graylog_adoption_carries_the_definition_unless_it_deletes() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/graylog");
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write(
        "/ws/objects/rules/r.yaml",
        std::fs::read_to_string(fixtures.join("rule-graylog-aggregation-1.0.yaml")).unwrap(),
    );
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let uuid = "00000000-0000-4000-8003-000000000060";
    let rule = Rule::new(index.get("rule", uuid).unwrap().root().unwrap(), None);
    let tenant: toml::Value =
        toml::from_str(&std::fs::read_to_string(fixtures.join("tenant.toml")).unwrap()).unwrap();
    let table: Json =
        serde_json::from_value(serde_json::to_value(&tenant["tenants"][0]).unwrap()).unwrap();
    let table = opentide_compile::config::Tenant::from_json(&table).unwrap();
    // A version that cannot take a field of the block says which.
    let version = opentide_compile::graylog::Version(6, 3, 0);
    let older = graylog_request(
        &cx,
        &rule,
        &table,
        version,
        &Planned::Create,
        Operation::Create,
        None,
    )
    .unwrap();
    let warned: Vec<(&str, &str)> = older
        .warnings
        .iter()
        .map(|warning| (warning.code.as_str(), warning.message.as_str()))
        .collect();
    assert_eq!(
        warned,
        [
            (
                "graylog_field_unsupported_version",
                "summary is left out: Graylog 6.3.0 has no event summary template (7.1 and later)"
            ),
            (
                "graylog_field_unsupported_version",
                "tags are left out: Graylog 6.3.0 has no definition tags (7.2 and later)"
            ),
        ]
    );
    let built = |action: &Planned, operation| {
        let version = opentide_compile::graylog::Version(7, 2, 0);
        graylog_request(&cx, &rule, &table, version, action, operation, None)
            .unwrap()
            .request
    };
    let created = built(&Planned::Create, Operation::Create);
    assert!(!created.adopt);
    let sent: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(fixtures.join("rule-graylog-aggregation-1.0.7.2.create.api.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(body(&created), sent["body"]);
    for operation in [Operation::Create, Operation::Disable, Operation::Delete] {
        let adoption = built(&Planned::Adopt, operation);
        assert!(adoption.adopt, "{operation:?}");
        assert_eq!(
            (adoption.operation, adoption.rule_id.as_str()),
            (operation, uuid)
        );
        let carried: &[u8] = if operation == Operation::Delete {
            b""
        } else {
            &created.body
        };
        assert_eq!(adoption.body, carried, "{operation:?}");
    }
}

/// A tenant connection, for the builders that read its setup.
fn connection() -> Tenant {
    Tenant::from_setup(
        "harfanglab",
        "lab",
        &opentide_core::json::Object::new(),
        &Environment::from_pairs(std::iter::empty::<(String, String)>()),
        Mode::Required,
        &HttpSettings::default(),
    )
    .unwrap()
}

/// The builders of the platforms that go by uuid, for a rule that has no block
/// of theirs: Carbon Black Cloud has nothing to send, HarfangLab refuses it.
#[test]
fn a_rule_without_the_platforms_block_is_not_sent() {
    with_rule(|cx, rule, table| {
        let tenant = connection();
        let now = jiff::Timestamp::UNIX_EPOCH;
        let report = carbon_black_request(cx, rule, table, &tenant, now).unwrap();
        assert!(report.is_none());
        let refused = harfanglab_request(cx, rule, table, &tenant, false).unwrap_err();
        assert!(matches!(refused, BuildError::Refused(_)), "{refused:?}");
        assert_eq!(
            refused.to_string(),
            format!(
                "HarfangLab rule {} is neither a sigma nor a yara rule",
                rule.uuid
            )
        );
    });
}

#[test]
fn a_tenant_table_without_a_setup_has_nothing_to_resolve() {
    with_rule(|_, _, table| {
        let mut bare = table.clone();
        bare.setup = Json::Null;
        assert_eq!(resolved_table(&bare, &connection()).unwrap(), bare);
    });
}
