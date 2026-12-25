//! The Graylog compiler on the repository's fixtures (`tests/fixtures/graylog`,
//! from 0.28.0): each `*.api.json` is the request a rule deploys on the
//! fixture tenant at one server version, compared as data. The other cases
//! are 0.28.0's Graylog compile tests.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every fixture opens and every workspace loads"
)]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::graylog::{
    self, CompiledDefinition, PREVIEW_VERSION, Version, compile_definition, create_request,
    update_request, validate_body,
};
use opentide_compile::{Json, Owned, Rule};
use opentide_schema::platforms::PlatformKey;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn fixture(name: &str) -> String {
    std::fs::read_to_string(repo().join("tests/fixtures/graylog").join(name)).unwrap()
}

fn workspace(rule: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/r.yaml", rule.to_owned());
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

/// The fixture tenant (`tenant.toml`), as the compiler reads a tenant.
fn tenant() -> opentide_compile::config::Tenant {
    let table: Json = {
        let node = opentide_schema::configuration::toml::parse(&fixture("tenant.toml")).unwrap();
        let tenants = Json::from_node(node.node());
        match tenants.get("tenants") {
            Some(Json::Array(tenants)) => tenants[0].clone(),
            _ => panic!("tenant.toml has a tenant"),
        }
    };
    opentide_compile::config::Tenant::from_json(&table).unwrap()
}

fn uuid_of(rule: &str) -> String {
    let node = opentide_schema::node::load(rule).unwrap();
    let root = node.root_node().unwrap();
    Rule::new(root, None).uuid
}

/// What `rule` deploys on `tenant` (or offline) at `version`.
fn compiled(
    rule: &str,
    version: Version,
    tenant: Option<&opentide_compile::config::Tenant>,
) -> Result<CompiledDefinition, (String, String)> {
    let workspace = workspace(rule);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", &uuid_of(rule)).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let setup = tenant.and_then(graylog::tenant_setup);
    let name = tenant.map(|tenant| tenant.name.as_str());
    compile_definition(&cx, &rule, version, setup, name)
        .map_err(|error| (error.code.as_str().to_owned(), error.reason))
}

fn data(json: &Json) -> serde_json::Value {
    serde_json::from_str(&json.to_compact()).unwrap()
}

fn expected(name: &str) -> serde_json::Value {
    serde_json::from_str(&fixture(name)).unwrap()
}

const DEFINITION_ID: &str = "65f1c0de2a3b4c5d6e7f8091";

#[test]
fn every_create_request_equals_its_fixture() {
    let tenant = tenant();
    for (rule, version, name) in [
        (
            "rule-graylog-aggregation-1.0.yaml",
            Version(6, 3, 0),
            "rule-graylog-aggregation-1.0.6.3.create.api.json",
        ),
        (
            "rule-graylog-aggregation-1.0.yaml",
            Version(7, 0, 0),
            "rule-graylog-aggregation-1.0.7.0.create.api.json",
        ),
        (
            "rule-graylog-aggregation-1.0.yaml",
            Version(7, 2, 0),
            "rule-graylog-aggregation-1.0.7.2.create.api.json",
        ),
        (
            "rule-graylog-filter-1.1.yaml",
            Version(6, 3, 0),
            "rule-graylog-filter-1.1.6.3.create.api.json",
        ),
        (
            "rule-graylog-filter-1.1.yaml",
            Version(7, 1, 0),
            "rule-graylog-filter-1.1.7.1.create.api.json",
        ),
    ] {
        let compiled = compiled(&fixture(rule), version, Some(&tenant)).unwrap();
        assert_eq!(data(&create_request(&compiled)), expected(name), "{name}");
    }
}

#[test]
fn the_update_and_disable_requests_equal_their_fixtures() {
    let tenant = tenant();
    let compiled = compiled(
        &fixture("rule-graylog-aggregation-1.0.yaml"),
        Version(7, 2, 0),
        Some(&tenant),
    )
    .unwrap();
    assert_eq!(
        data(&update_request(&compiled, DEFINITION_ID, true)),
        expected("rule-graylog-aggregation-1.0.7.2.update.api.json")
    );
    assert_eq!(
        data(&update_request(&compiled, DEFINITION_ID, false)),
        expected("rule-graylog-aggregation-1.0.7.2.disable.api.json")
    );
}

#[test]
fn the_version_earns_warnings() {
    let tenant = tenant();
    let aggregation = fixture("rule-graylog-aggregation-1.0.yaml");
    let old = compiled(&aggregation, Version(7, 0, 0), Some(&tenant)).unwrap();
    let codes: Vec<&str> = old.warnings.iter().map(|(code, _)| *code).collect();
    assert_eq!(
        codes,
        [
            "graylog_field_unsupported_version",
            "graylog_field_unsupported_version"
        ]
    );
    assert_eq!(
        old.warnings[0].1,
        "summary is left out: Graylog 7.0.0 has no event summary template (7.1 and later)"
    );
    assert_eq!(
        old.warnings[1].1,
        "tags are left out: Graylog 7.0.0 has no definition tags (7.2 and later)"
    );
    assert!(
        compiled(&aggregation, Version(7, 2, 0), Some(&tenant))
            .unwrap()
            .warnings
            .is_empty()
    );
    let filter = compiled(
        &fixture("rule-graylog-filter-1.1.yaml"),
        Version(6, 3, 0),
        Some(&tenant),
    )
    .unwrap();
    assert_eq!(
        filter.warnings,
        [(
            "graylog_priority_collapsed",
            "Graylog 6.3.0 has no Informational priority: sent as Low (1)".to_owned()
        )]
    );
}

#[test]
fn offline_the_aliases_are_left_unresolved() {
    let compiled = compiled(
        &fixture("rule-graylog-aggregation-1.0.yaml"),
        PREVIEW_VERSION,
        None,
    )
    .unwrap();
    assert_eq!(
        compiled.unresolved,
        [
            ("streams", vec!["sysmon".to_owned()]),
            ("notifications", vec!["soc-slack".to_owned()])
        ]
    );
    let definition = Json::Object(compiled.definition.clone());
    assert_eq!(
        data(definition.get("config").unwrap().get("streams").unwrap()),
        serde_json::json!([])
    );
    assert_eq!(
        data(definition.get("notifications").unwrap()),
        serde_json::json!([])
    );
    // No tenant tags offline.
    assert_eq!(
        data(definition.get("tags").unwrap()),
        serde_json::json!([
            "opentide.00000000-0000-4000-8003-000000000060",
            "office",
            "initial-access",
            "opentide"
        ])
    );
    assert_eq!(
        compiled.uuid_tag().as_deref(),
        Some("opentide.00000000-0000-4000-8003-000000000060")
    );
}

#[test]
fn an_unknown_alias_is_graylog_alias_unknown() {
    let tenant = tenant();
    let rule = fixture("rule-graylog-aggregation-1.0.yaml").replace(
        "notifications: soc-slack",
        "notifications: [soc-slack, pager]",
    );
    let (code, reason) = compiled(&rule, PREVIEW_VERSION, Some(&tenant)).unwrap_err();
    assert_eq!(code, "graylog_alias_unknown");
    assert_eq!(
        reason,
        "tenant \"graylog-prod\": notification alias(es) pager are not in the tenant's \
         notification_ids table"
    );
    let rule = fixture("rule-graylog-aggregation-1.0.yaml")
        .replace("streams: sysmon", "streams: [sysmon, edr]");
    let (code, reason) = compiled(&rule, PREVIEW_VERSION, Some(&tenant)).unwrap_err();
    assert_eq!(code, "graylog_alias_unknown");
    assert!(
        reason.ends_with("stream alias(es) edr are not in the tenant's stream_ids table"),
        "{reason}"
    );
}

#[test]
fn the_tenant_streams_stand_in_for_a_block_without_streams() {
    let tenant = tenant();
    let compiled = compiled(
        &fixture("block-graylog.yaml").replace("    streams: sysmon\n", ""),
        PREVIEW_VERSION,
        Some(&tenant),
    )
    .unwrap();
    let definition = Json::Object(compiled.definition.clone());
    let config = definition.get("config").unwrap();
    assert_eq!(
        data(config.get("streams").unwrap()),
        serde_json::json!(["65f0c0ffee0123456789abcd"])
    );
    // A filter with no schedule: every 5 minutes over 5 minutes, 100 events.
    assert_eq!(data(config.get("search_within_ms").unwrap()), 300_000);
    assert_eq!(data(config.get("execute_every_ms").unwrap()), 300_000);
    assert_eq!(data(config.get("event_limit").unwrap()), 100);
    assert_eq!(
        data(&validate_body(&compiled)),
        serde_json::json!({
            "query": "EventID:1 AND image_lc:/.*\\\\mshta\\.exe/",
            "streams": ["65f0c0ffee0123456789abcd"],
            "stream_categories": [],
            "timerange": {"type": "relative", "range": 300},
        })
    );
    // Medium, from the rule's response; the rule's name; no ATT&CK.
    assert_eq!(data(definition.get("priority").unwrap()), 2);
    assert_eq!(compiled.title, "Graylog platform block");
    assert_eq!(
        data(definition.get("tactics_techniques").unwrap()),
        serde_json::json!([])
    );
}

#[test]
fn the_block_name_priority_and_alert_win() {
    let rule = fixture("block-graylog.yaml").replace(
        "    streams: sysmon\n",
        "    name: Own title\n    priority: Critical\n    alert: false\n    backlog: 5\n    \
         grace_period: 0s\n    event_key: [host]\n    event_fields: {host: source}\n",
    );
    let compiled = compiled(&rule, PREVIEW_VERSION, None).unwrap();
    let definition = Json::Object(compiled.definition.clone());
    assert_eq!(compiled.title, "Own title");
    assert_eq!(data(definition.get("priority").unwrap()), 4);
    assert_eq!(data(definition.get("alert").unwrap()), false);
    assert_eq!(
        data(definition.get("notification_settings").unwrap()),
        serde_json::json!({"grace_period_ms": 0, "backlog_size": 5})
    );
    assert_eq!(
        data(definition.get("key_spec").unwrap()),
        serde_json::json!(["host"])
    );
}

#[test]
fn a_cron_schedule_without_a_time_zone_runs_in_utc() {
    let rule = fixture("rule-graylog-filter-1.1.yaml").replace(", timezone: Europe/Paris", "");
    let compiled = compiled(&rule, PREVIEW_VERSION, None).unwrap();
    let definition = Json::Object(compiled.definition.clone());
    let config = definition.get("config").unwrap();
    assert_eq!(data(config.get("cron_timezone").unwrap()), "UTC");
    assert_eq!(data(config.get("use_cron_scheduling").unwrap()), true);
}

#[test]
fn a_rule_without_a_graylog_block_fails() {
    let rule = fixture("block-graylog.yaml").replace("  graylog:", "  splunk:");
    let (code, reason) = compiled(&rule, PREVIEW_VERSION, None).unwrap_err();
    assert_eq!(code, "compile_failed");
    assert!(reason.contains("has no graylog block"), "{reason}");
}

/// `block-graylog.yaml` with `extra` (block lines, indented by 4) in place of
/// its `streams`.
fn block_rule(extra: &str) -> String {
    let extra: String = extra
        .lines()
        .flat_map(|line| ["    ", line, "\n"])
        .collect();
    fixture("block-graylog.yaml").replace("    streams: sysmon\n", &extra)
}

fn definition(compiled: &CompiledDefinition) -> serde_json::Value {
    data(&Json::Object(compiled.definition.clone()))
}

/// #2005: a duration whose milliseconds do not fit an i64 saturated at
/// `i64::MAX` in the payload; the compiler now refuses the rule, as the model
/// does, naming the field.
#[test]
fn a_duration_past_the_deployable_bound_refuses_the_rule() {
    let over = "9223372036854776s";
    let huge = "9".repeat(40) + "s";
    let cases: [(String, &[&str]); 5] = [
        (
            format!("schedule: {{every: {over}}}"),
            &["schedule", "every"],
        ),
        (
            format!("schedule: {{every: 5m, window: {huge}}}"),
            &["schedule", "window"],
        ),
        (
            format!("schedule: {{cron: '0 */5 * * * ?', window: {over}}}"),
            &["schedule", "window"],
        ),
        (format!("grace_period: {over}"), &["grace_period"]),
        (
            "schedule: {every: 106751991167301d}".to_owned(),
            &["schedule", "every"],
        ),
    ];
    for (extra, field) in cases {
        let rule = block_rule(&extra);
        let workspace = workspace(&rule);
        let owned = Owned::new(
            &Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap();
        let index = workspace.index().clone();
        let cx = owned.context(&index);
        let object = index.get("rule", &uuid_of(&rule)).unwrap();
        let rule = Rule::new(object.root().unwrap(), None);
        let Err(error) = compile_definition(&cx, &rule, PREVIEW_VERSION, None, None) else {
            panic!("{extra} compiled");
        };
        assert_eq!(
            error.code,
            opentide_compile::CompileCode::InvalidRule,
            "{error}"
        );
        let mut path = vec!["configurations", "graylog"];
        path.extend(field);
        assert_eq!(error.field, path, "{error}");
        assert!(
            error
                .reason
                .contains(&format!("configurations.graylog.{}", field.join("."))),
            "{error}"
        );
        assert!(
            error.reason.contains("at most 9223372036854775 seconds"),
            "{error}"
        );
    }
    // At the bound, each duration is exact in milliseconds.
    let max = "9223372036854775s";
    let rule = block_rule(&format!(
        "schedule: {{every: {max}, window: {max}}}\ngrace_period: {max}"
    ));
    let compiled = compiled(&rule, PREVIEW_VERSION, None).unwrap();
    let definition = definition(&compiled);
    let millis = serde_json::json!(9_223_372_036_854_775_000_i64);
    assert_eq!(definition["config"]["search_within_ms"], millis);
    assert_eq!(definition["config"]["execute_every_ms"], millis);
    assert_eq!(
        definition["notification_settings"]["grace_period_ms"],
        millis
    );
}

/// The error `rule` fails to compile with, offline at the preview version.
fn error_of(rule: &str) -> opentide_compile::CompileError {
    let workspace = workspace(rule);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", &uuid_of(rule)).unwrap();
    let parsed = Rule::new(object.root().unwrap(), None);
    match compile_definition(&cx, &parsed, PREVIEW_VERSION, None, None) {
        Ok(_) => panic!("compiled:\n{rule}"),
        Err(error) => error,
    }
}

/// #1951: the block is read by `GraylogConfig`, the model `validate` checks
/// it with. A block whose shape the model refuses fails with
/// `compile_failed` at the field the rule got wrong, where it used to deploy
/// with a fallback (`alert: true`, the field dropped, `query: null`).
#[test]
fn a_block_the_model_refuses_fails_at_its_field() {
    let cases: [(String, &str); 4] = [
        (block_rule("alert: 'yes'"), "alert"),
        (block_rule("surprise: 1"), "surprise"),
        // The items' type, which `graylog_list_shape` also refuses: the
        // refusal names the first item, not the check's finding (#1951).
        (block_rule("streams: [1, 2]"), "streams.0"),
        (
            fixture("block-graylog.yaml").replace(
                "    query: 'EventID:1 AND image_lc:/.*\\\\mshta\\.exe/'",
                "",
            ),
            "query",
        ),
    ];
    for (rule, field) in cases {
        let error = error_of(&rule);
        assert_eq!(
            error.code,
            opentide_compile::CompileCode::Failed,
            "{field}: {error}"
        );
        let at: Vec<&str> = ["configurations", "graylog"]
            .into_iter()
            .chain(field.split('.'))
            .collect();
        assert_eq!(error.field, at, "{field}: {error}");
        assert!(
            error
                .reason
                .contains(&format!("configurations.graylog.{field}")),
            "{field}: {error}"
        );
        assert!(
            error
                .hint
                .as_deref()
                .is_some_and(|hint| hint.contains("opentide validate")),
            "{field}: {error}"
        );
    }
}

/// #1951: a value only the block's own check refuses does not hide a fault
/// of the block's shape. `graylog_constraints` refuses the event limit, and
/// its refusal stops the model's conversion of the fields; the refusal still
/// names each field whose shape is wrong, not the check's finding.
#[test]
fn a_value_the_check_refuses_does_not_hide_a_shape_error() {
    let rule = block_rule("event_limit: 5000\nalert: 'yes'\nsurprisé: 😀");
    let error = error_of(&rule);
    assert_eq!(error.code, opentide_compile::CompileCode::Failed, "{error}");
    assert_eq!(
        error.field,
        ["configurations", "graylog", "alert"],
        "{error}"
    );
    for part in [
        "configurations.graylog.alert: expected a boolean",
        "configurations.graylog.surprisé: unknown field",
    ] {
        assert!(error.reason.contains(part), "{part} not in {error}");
    }
    assert!(!error.reason.contains("event_limit"), "{error}");
}

/// #1951: a value only the block's own check refuses (`graylog_constraints`:
/// an event limit past 1,000) is compiled as before; `validate` reports it.
/// Text the rule writes is sent as written: a YAML timestamp, non-ASCII text,
/// and the event fields in the rule's order.
#[test]
fn a_value_the_check_refuses_compiles_and_text_is_kept() {
    let rule = block_rule(
        "event_limit: 5000\nsummary: 2026-01-01\nremediation: Isoler l'hôte 😀\n\
         event_fields: {zé: source, a😀: '${source.x}', m: {template: 'é ${source.y}'}}",
    );
    let compiled = compiled(&rule, PREVIEW_VERSION, None).unwrap();
    let definition = definition(&compiled);
    assert_eq!(definition["config"]["event_limit"], 5000);
    assert_eq!(definition["event_summary_template"], "2026-01-01");
    assert_eq!(definition["remediation_steps"], "Isoler l'hôte 😀");
    let spec = Json::Object(compiled.definition.clone());
    let Some(Json::Object(fields)) = spec.get("field_spec") else {
        panic!("no field_spec");
    };
    assert_eq!(
        fields.keys().map(String::as_str).collect::<Vec<_>>(),
        ["zé", "a😀", "m"]
    );
    let template = |name: &str| definition["field_spec"][name]["providers"][0]["template"].clone();
    assert_eq!(template("zé"), "${source.source}");
    assert_eq!(template("a😀"), "${source.x}");
    assert_eq!(template("m"), "é ${source.y}");
}

#[test]
fn tags_are_normalised_unique_and_capped() {
    let mut tenant = tenant();
    if let Some(setup) = tenant.setup.as_object_mut() {
        setup.insert("tags".into(), "extra".into());
    }
    let many: Vec<String> = (0..80).map(|n| format!("t{n}")).collect();
    let rule = block_rule(&format!("tags: [Office, office, {}]", many.join(", ")));
    let tags =
        definition(&compiled(&rule, PREVIEW_VERSION, Some(&tenant)).unwrap())["tags"].clone();
    let tags = tags.as_array().unwrap();
    assert_eq!(tags.len(), 64);
    // The marker comes first (#2596, #2655), then the block's own up to the
    // cap; `opentide` and the tenant's get no room.
    assert_eq!(tags[0], "opentide.00000000-0000-4000-8003-000000000062");
    assert_eq!(tags[1], "office");
    assert_eq!(tags[2], "t0");
    assert_eq!(tags[63], "t61");
    assert!(!tags.iter().any(|tag| tag == "opentide" || tag == "extra"));
    let few = compiled(&block_rule("tags: Office"), PREVIEW_VERSION, Some(&tenant)).unwrap();
    assert_eq!(
        definition(&few)["tags"],
        serde_json::json!([
            "opentide.00000000-0000-4000-8003-000000000062",
            "office",
            "opentide",
            "extra"
        ])
    );
}

/// #2596: a block with 64 tags of its own keeps `opentide.<uuid>`, the marker
/// the lookup finds the definition by, first (the bare `opentide` is the one
/// the cut drops); a block that already lists `opentide`, or another rule's
/// marker, does not move it (#2655).
#[test]
fn the_identity_tags_have_room_past_64_block_tags() {
    let uuid_tag = "opentide.00000000-0000-4000-8003-000000000062";
    let tags_of = |block_tags: &[String]| {
        let rule = block_rule(&format!("tags: [{}]", block_tags.join(", ")));
        let compiled = compiled(&rule, PREVIEW_VERSION, Some(&tenant())).unwrap();
        assert_eq!(compiled.uuid_tag().as_deref(), Some(uuid_tag));
        definition(&compiled)["tags"].as_array().unwrap().clone()
    };
    let many: Vec<String> = (0..64).map(|n| format!("t{n}")).collect();
    let tags = tags_of(&many);
    assert_eq!(tags.len(), 64);
    assert_eq!(tags[0], uuid_tag);
    assert_eq!(tags[1..], many[..63]);

    let other = "opentide.11111111-1111-4111-8111-111111111111".to_owned();
    let mut listed = vec!["opentide".to_owned(), other.clone()];
    listed.extend(many.iter().cloned());
    let tags = tags_of(&listed);
    assert_eq!(tags.len(), 64);
    assert_eq!(tags[..3], [uuid_tag, "opentide", other.as_str()]);
    assert_eq!(tags[3..], many[..61]);
}

#[test]
fn a_block_attack_techniques_field_is_kept() {
    let rule = block_rule("event_fields: {attack_techniques: {template: custom}}")
        .replace("response:", "techniques:\n- T1059.001\nresponse:");
    let compiled = compiled(&rule, Version(6, 3, 5), None).unwrap();
    assert_eq!(
        definition(&compiled)["field_spec"]["attack_techniques"]["providers"][0]["template"],
        "custom"
    );
    assert!(
        definition(&compiled)["description"]
            .as_str()
            .unwrap()
            .ends_with(
                "ATT&CK: T1059.001, TA0002\n\nopentide: 00000000-0000-4000-8003-000000000062"
            )
    );
}

#[test]
fn without_attack_ids_the_description_has_no_attack_line() {
    let compiled = compiled(&block_rule(""), Version(6, 3, 5), None).unwrap();
    assert_eq!(
        definition(&compiled)["description"],
        "Graylog event definition: the smallest useful block, a filter.\n\nopentide: 00000000-0000-4000-8003-000000000062"
    );
    assert!(
        definition(&compiled)["field_spec"]
            .get("attack_techniques")
            .is_none()
    );
}

#[test]
fn the_marker_paragraph_ends_the_description_before_7_2_and_only_there() {
    let marker = "\n\nopentide: 00000000-0000-4000-8003-000000000062";
    for version in [Version(6, 3, 0), Version(7, 0, 0), Version(7, 1, 9)] {
        let compiled = compiled(&block_rule(""), version, None).unwrap();
        let text = definition(&compiled)["description"]
            .as_str()
            .unwrap()
            .to_owned();
        assert!(text.ends_with(marker), "{version:?}: {text}");
        assert_eq!(text.matches("opentide:").count(), 1, "{version:?}");
    }
    for version in [Version(7, 2, 0), Version(7, 3, 1)] {
        let compiled = compiled(&block_rule(""), version, None).unwrap();
        assert_eq!(
            definition(&compiled)["description"],
            "Graylog event definition: the smallest useful block, a filter.",
            "{version:?}"
        );
    }
}

#[test]
fn the_block_priority_wins_over_the_severity() {
    let rule =
        block_rule("priority: Low").replace("alert_severity: Medium", "alert_severity: Critical");
    assert_eq!(
        definition(&compiled(&rule, PREVIEW_VERSION, None).unwrap())["priority"],
        1
    );
    let rule = block_rule("").replace("response:\n  alert_severity: Medium\n", "");
    assert_eq!(
        definition(&compiled(&rule, PREVIEW_VERSION, None).unwrap())["priority"],
        2
    );
}

#[test]
fn the_block_streams_win_over_the_tenant_streams() {
    let tenant = tenant();
    let rule = block_rule("streams: windows-security\nstream_categories: edr");
    let compiled = compiled(&rule, PREVIEW_VERSION, Some(&tenant)).unwrap();
    assert_eq!(
        definition(&compiled)["config"]["streams"],
        serde_json::json!(["65f0c0ffee0123456789abce"])
    );
    assert_eq!(
        definition(&compiled)["config"]["stream_categories"],
        serde_json::json!(["edr"])
    );
}

#[test]
fn the_uuid_tag_is_named_on_7_2_only() {
    let tenant = tenant();
    let rule = fixture("rule-graylog-aggregation-1.0.yaml");
    assert!(
        compiled(&rule, Version(7, 1, 0), Some(&tenant))
            .unwrap()
            .uuid_tag()
            .is_none()
    );
    assert!(
        compiled(&rule, Version(7, 2, 0), Some(&tenant))
            .unwrap()
            .uuid_tag()
            .is_some()
    );
}

#[test]
fn no_body_carries_a_server_owned_property_or_a_create_id() {
    let tenant = tenant();
    for version in [
        Version(6, 3, 5),
        Version(7, 0, 16),
        Version(7, 1, 12),
        Version(7, 2, 2),
    ] {
        let compiled = compiled(
            &fixture("rule-graylog-aggregation-1.0.yaml"),
            version,
            Some(&tenant),
        )
        .unwrap();
        let body = data(&graylog::create_body(&compiled));
        let definition = body.get("entity").unwrap_or(&body);
        assert_eq!(definition["_scope"], "DEFAULT");
        for key in [
            "id",
            "state",
            "storage",
            "scheduler",
            "updated_at",
            "matched_at",
            "_entity_source",
        ] {
            assert!(definition.get(key).is_none(), "{version}: {key}");
        }
    }
}

#[test]
fn parse_version_cases() {
    for (text, expected) in [
        ("6.3.5+eaa4b5d", Some(Version(6, 3, 5))),
        ("7.2.2+94adc86", Some(Version(7, 2, 2))),
        ("7.1", Some(Version(7, 1, 0))),
        ("7.0.16-SNAPSHOT", Some(Version(7, 0, 16))),
        ("", None),
        ("seven", None),
    ] {
        assert_eq!(graylog::parse_version(text), expected, "{text}");
    }
}

// --- the dry run's entry (`_graylog_compile_preview`) ----------------------------

/// A workspace holding `rule`, and the fixture tenant enabled in
/// `platforms/graylog.toml`.
fn workspace_with_tenant(rule: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/r.yaml", rule.to_owned());
    fs.write(
        "/ws/.opentide/configurations/platforms/graylog.toml",
        fixture("tenant.toml")
            .replace("identifier = \"graylog\"\n", "")
            .replace("subschema = \"Graylog\"\n", "")
            .replace("flags = []\n", ""),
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

fn preview_entry(rule: &str, tenants: &[&str]) -> serde_json::Value {
    let workspace = workspace_with_tenant(rule);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", &uuid_of(rule)).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let tenants: Vec<String> = tenants.iter().map(|name| (*name).to_owned()).collect();
    data(&opentide_compile::preview::preview_on(
        &cx,
        &PlatformKey::new("graylog"),
        &rule,
        &tenants,
    ))
}

#[test]
fn a_dry_run_shows_the_first_tenants_request_for_7_2() {
    let entry = preview_entry(
        &fixture("rule-graylog-aggregation-1.0.yaml"),
        &["graylog-prod"],
    );
    assert_eq!(entry["server_version"], "7.2");
    assert_eq!(entry["tenant"], "graylog-prod");
    assert!(entry.get("unresolved").is_none());
    assert_eq!(
        entry["api_request"],
        expected("rule-graylog-aggregation-1.0.7.2.create.api.json")
    );
}

#[test]
fn a_dry_run_without_a_tenant_lists_the_aliases_it_left_out() {
    let entry = preview_entry(&fixture("rule-graylog-aggregation-1.0.yaml"), &[]);
    assert!(entry.get("tenant").is_none());
    assert_eq!(
        entry["unresolved"],
        serde_json::json!({
            "reason": "this run deploys the rule to no graylog tenant: stream and notification \
                       aliases are resolved against a tenant at deploy",
            "streams": ["sysmon"],
            "notifications": ["soc-slack"],
        })
    );
    assert_eq!(
        entry["api_request"]["body"]["entity"]["config"]["streams"],
        serde_json::json!([])
    );
}

#[test]
fn a_dry_run_fails_on_an_alias_a_tenant_does_not_define() {
    let rule = fixture("rule-graylog-aggregation-1.0.yaml")
        .replace("notifications: soc-slack", "notifications: pager");
    let entry = preview_entry(&rule, &["graylog-prod"]);
    assert_eq!(entry["status"], "failed");
    assert_eq!(entry["code"], "graylog_alias_unknown");
    assert!(
        entry["error"]
            .as_str()
            .unwrap()
            .starts_with("tenant \"graylog-prod\": notification alias(es) pager"),
        "{entry}"
    );
    assert_eq!(entry["api_request"], serde_json::Value::Null);
}

/// graylog-1.0, "Exclusions": the definition's query holds the entries, and a
/// rule to delete is not held back by one it cannot compile.
#[test]
fn exclusions_are_in_the_definition_s_query() {
    let rule = |status: &str, operator: &str| {
        format!(
            "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8005-0000000006e2\n  \
             schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  \
             tlp: clear\ndescription: d\nconfigurations:\n  graylog:\n    status: {status}\n    \
             query: process_name:a\n    exclusions:\n      - name: a\n        reason: r\n        \
             owner: o\n        match: [{{field: source, {operator}}}]\n"
        )
    };
    let query = |text: &str| {
        compiled(text, PREVIEW_VERSION, None)
            .map(|definition| data(&Json::Object(definition.definition))["config"]["query"].clone())
    };
    assert_eq!(
        query(&rule("STAGING", "is: b")).unwrap(),
        "(process_name:a) AND NOT ((source:/[bB]/))"
    );
    let (_, reason) = query(&rule("STAGING", "cidr: 10.0.0.0/8")).unwrap_err();
    assert!(
        reason.contains("exclusion_operator_unsupported"),
        "{reason}"
    );
    assert_eq!(
        query(&rule("REMOVED", "cidr: 10.0.0.0/8")).unwrap(),
        "process_name:a"
    );
}
