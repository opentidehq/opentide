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
use opentide_connectors::deploy::{
    bitdefender_request, datadog_request, elastic_suppression, exabeam_request,
};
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
