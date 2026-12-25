//! The object models' unit tests: fields and their `tide.*` keys, metadata,
//! threat vectors, objectives and `rule::1.1`'s `reviewed`. Every case of
//! `tests/oracle/objects_cases.toml` is `table.rs`'s.

use garde::Validate;
use serde_json::{Value, json};

use super::*;
use crate::from_node::{self, Invalid};
use crate::node;
use crate::objects::objective::DEFINITION_KEYS;
use crate::pins::Pins;

const RULE: &str = "name: Reviewed rule\nmetadata:\n  uuid: 00000000-0000-4000-8000-000000000001\n  \
                    schema: rule::1.1\n  version: 1\n  created: '2026-01-01'\n  \
                    modified: '2026-01-02'\n  tlp: clear\ndescription: desc\n";

fn read<T: crate::FromNode>(text: &str) -> Result<T, Vec<crate::SchemaError>> {
    from_node::from_document(&node::load(text).unwrap())
}

fn with_reviewed(value: &str) -> String {
    RULE.replace(
        "  tlp: clear\n",
        &format!("  tlp: clear\n  reviewed: {value}\n"),
    )
}

fn messages(errors: &[crate::SchemaError]) -> Vec<(String, Option<&'static str>, String)> {
    errors
        .iter()
        .map(|e| {
            (
                e.field_path().join("."),
                crate::support::sdk_error_type(e.kind),
                crate::support::sdk_message(e),
            )
        })
        .collect()
}

// Fields and their `tide.*` keys.

#[test]
fn a_field_carries_its_tide_keys_in_the_schema() {
    let schema = schemars::schema_for!(RuleV1_1).to_value();
    let properties = &schema["properties"];
    assert_eq!(properties["file"]["tide.template.hide"], true);
    assert_eq!(properties["description"]["tide.template.multiline"], true);
    assert_eq!(properties["response"]["tide.template.required"], true);
}

#[test]
fn each_revision_names_its_schema_identifier() {
    assert_eq!(RuleV1_0::SCHEMA_IDENTIFIER, "rule::1.0");
    assert_eq!(RuleV1_1::SCHEMA_IDENTIFIER, "rule::1.1");
    assert_eq!(ThreatVectorV1_0::SCHEMA_IDENTIFIER, "threat::1.0");
    assert_eq!(ObjectiveV1_0::SCHEMA_IDENTIFIER, "objective::1.0");
    assert_eq!(ObjectiveV1_1::SCHEMA_IDENTIFIER, "objective::1.1");
    assert_eq!(Objective::SCHEMA_IDENTIFIER, "objective::1.1");
    assert_eq!(Rule::SCHEMA_IDENTIFIER, "rule::1.1");
    for identifier in [
        RuleV1_0::SCHEMA_IDENTIFIER,
        RuleV1_1::SCHEMA_IDENTIFIER,
        ThreatVectorV1_0::SCHEMA_IDENTIFIER,
        ObjectiveV1_0::SCHEMA_IDENTIFIER,
        ObjectiveV1_1::SCHEMA_IDENTIFIER,
    ] {
        assert!(checks::REGISTERED.contains(&identifier), "{identifier}");
    }
}

#[test]
fn field_roles_are_read_from_the_models() {
    let roles = |schema: Value| -> Vec<(String, FieldRole)> {
        role::fields_with_roles(&schema)
            .into_iter()
            .map(|(path, role)| (path.join("."), role))
            .collect()
    };
    assert_eq!(
        roles(schemars::schema_for!(RuleV1_1).to_value()),
        [
            ("configurations".to_owned(), FieldRole::Configurations),
            ("platforms".to_owned(), FieldRole::Configurations),
            ("techniques".to_owned(), FieldRole::Techniques),
        ]
    );
    assert_eq!(
        roles(schemars::schema_for!(ThreatVector).to_value()),
        [
            ("threat.actors".to_owned(), FieldRole::Actors),
            ("threat.mitre_attack".to_owned(), FieldRole::Techniques),
        ]
    );
    assert_eq!(
        roles(schemars::schema_for!(Objective).to_value()),
        [("objective.mitre_attack".to_owned(), FieldRole::Techniques)]
    );
}

// Metadata.

#[test]
fn public_reference_keys_are_numbers() {
    let references: ObjectReferences =
        read("public:\n  '1': ref\n  2: other\n  '+3': third\n").unwrap();
    let public = references.public.unwrap();
    assert_eq!(public[&1], "ref");
    assert_eq!(public[&2], "other");
    assert_eq!(public[&3], "third");
    let errors = read::<ObjectReferences>("public:\n  ' 4': x\n  1.5: y\n").unwrap_err();
    assert_eq!(
        messages(&errors),
        [
            (
                "public. 4.[key]".to_owned(),
                Some("int_parsing"),
                "Input should be a valid integer, unable to parse string as an integer".to_owned()
            ),
            (
                "public.1.5.[key]".to_owned(),
                Some("int_type"),
                "Input should be a valid integer".to_owned()
            ),
        ]
    );
}

/// A reference that is no string is a schema error, so a rule holding one never deploys: the
/// editor's HarfangLab Sigma document leaves it out without differing from a deploy (#4346).
#[test]
fn a_public_reference_that_is_no_string_is_refused() {
    let errors = read::<ObjectReferences>("public:\n  1: 7\n  2: true\n").unwrap_err();
    assert_eq!(
        messages(&errors)
            .iter()
            .map(|(path, code, _)| (path.as_str(), *code))
            .collect::<Vec<_>>(),
        [
            ("public.1", Some("string_type")),
            ("public.2", Some("string_type"))
        ]
    );
}

#[test]
fn organisation_model() {
    let organisation: Organisation = read("uuid: u\nname: Org\n").unwrap();
    assert_eq!(organisation.name, "Org");
}

#[test]
fn the_schema_identifier_reads_by_alias_and_by_name_and_writes_as_schema() {
    for key in ["schema", "schema_id"] {
        let text = format!(
            "uuid: u\n{key}: objective::1.0\nversion: 1\ncreated: '2026-01-01'\n\
             modified: '2026-01-02'\ntlp: clear\n"
        );
        let metadata: ObjectMetadata = read(&text).unwrap();
        assert_eq!(metadata.schema_id, "objective::1.0");
        assert_eq!(metadata.schema(), "objective::1.0");
        let written = serde_json::to_value(&metadata).unwrap();
        assert_eq!(written["schema"], "objective::1.0");
        assert!(written.get("schema_id").is_none());
    }
    let schema = schemars::schema_for!(ObjectMetadata).to_value();
    assert!(schema["properties"].get("schema").is_some());
}

#[test]
fn an_unknown_schema_identifier_is_rejected() {
    let text = RULE.replace("rule::1.1", "rule:1.0");
    let errors = read::<RuleV1_1>(&text).unwrap_err();
    assert_eq!(
        messages(&errors),
        [(
            "metadata.schema".to_owned(),
            Some("value_error"),
            "unknown schema identifier: \"rule:1.0\"".to_owned()
        )]
    );
}

#[test]
fn created_and_modified_are_strings() {
    let errors = read::<RuleV1_1>(&RULE.replace("'2026-01-01'", "20260101")).unwrap_err();
    assert_eq!(
        messages(&errors),
        [(
            "metadata.created".to_owned(),
            Some("string_type"),
            "Input should be a valid string".to_owned()
        )]
    );
    let rule: RuleV1_1 = read(&RULE.replace("'2026-01-01'", "2026-01-01 10:00:00")).unwrap();
    assert_eq!(rule.metadata.created, "2026-01-01 10:00:00");
}

// Threat vectors.

const THREAT: &str = "name: TVM\ncriticality: High\nmetadata:\n  uuid: u\n  schema: threat::1.0\n  \
                      version: 1\n  created: '2026-01-01'\n  modified: '2026-01-02'\n  tlp: clear\n\
                      threat:\n  description: d\n  severity: High\n  impact: [Data Breach]\n  \
                      leverage: [High]\n  viability: High\n  terrain: Endpoints.\n  \
                      surface: [OS::Windows::Desktop]\n  mitre_attack: [T1059]\n";

fn threat_with(field: &str, value: &str) -> String {
    let line = THREAT
        .lines()
        .find(|line| line.trim_start().starts_with(&format!("{field}:")))
        .map(|line| format!("{line}\n"));
    match line {
        Some(line) => THREAT.replace(&line, &format!("  {field}: {value}\n")),
        None => format!("{THREAT}  {field}: {value}\n"),
    }
}

#[test]
fn threat_vector_reads() {
    let threat: ThreatVector = read(THREAT).unwrap();
    assert_eq!(threat.threat.mitre_attack, ["T1059"]);
    assert_eq!(
        threat.metadata.schema_id,
        ThreatVectorV1_0::SCHEMA_IDENTIFIER
    );
}

#[test]
fn threat_actors_are_objects() {
    let text = threat_with(
        "actors",
        "\n    - name: att&ck::G0006\n      sighting: Simulated credential access.\n      \
         references: [https://attack.mitre.org/groups/G0006]",
    );
    let threat: ThreatVector = read(&text).unwrap();
    let actor = &threat.threat.actors.unwrap()[0];
    assert_eq!(actor.name, "att&ck::G0006");
    assert_eq!(
        actor.sighting.as_deref(),
        Some("Simulated credential access.")
    );
    assert_eq!(
        actor.references.as_deref(),
        Some(&["https://attack.mitre.org/groups/G0006".to_owned()][..])
    );
    assert!(read::<ThreatVector>(&threat_with("actors", "[G0006]")).is_err());
}

#[test]
fn threat_cve_round_trips() {
    let threat: ThreatVector = read(&threat_with(
        "cve",
        "[CVE-2024-3094, GHSA-rxwq-x6h5-x525, GCVE-0-2024-3094]",
    ))
    .unwrap();
    assert_eq!(
        threat.threat.cve.unwrap(),
        ["CVE-2024-3094", "GHSA-rxwq-x6h5-x525", "GCVE-0-2024-3094"]
    );
}

#[test]
fn impact_and_leverage_keep_every_name() {
    let text = threat_with("impact", "[Data Breach, Identity Theft]");
    let text = text.replace(
        "leverage: [High]",
        "leverage: [Elevation of privilege, Repudiation]",
    );
    let threat: ThreatVector = read(&text).unwrap();
    assert_eq!(threat.threat.impact, ["Data Breach", "Identity Theft"]);
    assert_eq!(
        threat.threat.leverage,
        ["Elevation of privilege", "Repudiation"]
    );
}

#[test]
fn a_single_string_a_packed_string_an_empty_list_and_a_packed_item() {
    for field in ["impact", "leverage"] {
        let errors = read::<ThreatVector>(&threat_with(field, "Data Breach")).unwrap_err();
        assert_eq!(
            messages(&errors),
            [(
                format!("threat.{field}"),
                Some("vocab_list_type"),
                format!("must be a YAML list of {field} vocabulary names, not a single string")
            )]
        );
        let errors =
            read::<ThreatVector>(&threat_with(field, "Data Breach; Identity Theft")).unwrap_err();
        assert_eq!(
            errors[0].message,
            format!(
                "must be a YAML list of {field} vocabulary names, not a single string; list each \
                 name in \"Data Breach; Identity Theft\" as its own item"
            )
        );
        let errors = read::<ThreatVector>(&threat_with(field, "[]")).unwrap_err();
        assert_eq!(
            messages(&errors),
            [(
                format!("threat.{field}"),
                Some("too_short"),
                "List should have at least 1 item after validation, not 0".to_owned()
            )]
        );
        let packed = "Elevation of privilege; Repudiation";
        let errors =
            read::<ThreatVector>(&threat_with(field, &format!("[Data Breach, '{packed}']")))
                .unwrap_err();
        assert_eq!(
            messages(&errors),
            [(
                format!("threat.{field}.1"),
                Some("vocab_packed_names"),
                format!(
                    "{packed:?} packs several vocabulary names into one string; list each name \
                     as its own item"
                )
            )]
        );
    }
}

#[test]
fn impact_and_leverage_are_non_empty_string_arrays_in_the_schema() {
    let schema = schemars::schema_for!(ThreatBody).to_value();
    for field in ["impact", "leverage"] {
        let property = &schema["properties"][field];
        assert_eq!(property["type"], "array");
        assert_eq!(property["items"], json!({"type": "string"}));
        assert_eq!(property["minItems"], 1);
        assert_eq!(property["tide.vocab"], true);
    }
}

// Objectives.

const OBJECTIVE: &str = "name: Objective\nmetadata:\n  uuid: u\n  schema: objective::1.0\n  \
                         version: 1\n  created: '2026-01-01'\n  modified: '2026-01-02'\n  \
                         tlp: clear\nobjective:\n  priority: High\n  type: Threat\n  \
                         description: obj\n  composition:\n    strategy: synergetic\n    \
                         description: compose\n  signals:\n    - name: Signal\n      \
                         uuid: 00000000-0000-4000-8000-000000000099\n      description: sig\n      \
                         severity: Medium\n      methodology: analytics\n      entities: [host]\n      \
                         data:\n        availability: Complete\n        requirements: logs\n";

#[test]
fn detection_objective_reads() {
    let objective: ObjectiveV1_0 = read(OBJECTIVE).unwrap();
    assert_eq!(objective.objective.signals.len(), 1);
    assert_eq!(objective.objective.r#type, "Threat");
    assert_eq!(
        objective.signal_uuids(),
        ["00000000-0000-4000-8000-000000000099"]
    );
    let written = serde_json::to_value(&objective).unwrap();
    assert_eq!(written["objective"]["type"], "Threat");
}

#[test]
fn a_root_composition_is_an_unknown_key() {
    let text = format!("{OBJECTIVE}composition:\n  strategy: synergetic\n  description: compose\n");
    let errors = read::<ObjectiveV1_0>(&text).unwrap_err();
    assert_eq!(
        messages(&errors),
        [(
            "composition".to_owned(),
            Some("extra_forbidden"),
            "Extra inputs are not permitted".to_owned()
        )]
    );
}

// `rule::1.1`'s `metadata.reviewed`.

#[test]
fn rule_1_1_accepts_a_date_and_a_datetime() {
    let dated: RuleV1_1 = read(&with_reviewed("2026-09-01")).unwrap();
    let stamped: RuleV1_1 = read(&with_reviewed("2026-09-01T15:04:05Z")).unwrap();
    assert_eq!(dated.metadata.reviewed.as_deref(), Some("2026-09-01"));
    assert_eq!(
        stamped.metadata.reviewed.as_deref(),
        Some("2026-09-01T15:04:05Z")
    );
}

#[test]
fn rule_1_1_without_reviewed() {
    let rule: RuleV1_1 = read(RULE).unwrap();
    assert_eq!(rule.metadata.reviewed, None);
    for empty in ["''", "'   '", "null"] {
        let rule: RuleV1_1 = read(&with_reviewed(empty)).unwrap();
        assert_eq!(rule.metadata.reviewed, None, "{empty}");
    }
    let padded: RuleV1_1 = read(&with_reviewed("'  2026-09-01  '")).unwrap();
    assert_eq!(padded.metadata.reviewed.as_deref(), Some("2026-09-01"));
}

#[test]
fn created_and_modified_must_be_dates() {
    // B1 (smoke test): `created: yesterday` and `modified: 2026-02-30`
    // passed `validate`, though the JSON Schema says `format: date`.
    let with = |field: &str, value: &str| {
        let line = RULE
            .lines()
            .find(|line| line.trim_start().starts_with(&format!("{field}:")))
            .unwrap()
            .to_owned();
        RULE.replace(&line, &format!("  {field}: {value}"))
    };
    for (field, value, message) in [
        (
            "created",
            "yesterday",
            "metadata.created must be an ISO 8601 date (YYYY-MM-DD) or datetime",
        ),
        (
            "created",
            "26-1-1",
            "metadata.created must be an ISO 8601 date (YYYY-MM-DD) or datetime",
        ),
        (
            "modified",
            "2026-02-30",
            "metadata.modified is not a valid date or time: parameter 'day' for `2026-02` is \
             invalid, must be in range `1..=28`",
        ),
    ] {
        let errors = read::<RuleV1_1>(&with(field, value)).unwrap_err();
        assert_eq!(
            messages(&errors),
            [(
                format!("metadata.{field}"),
                Some("value_error"),
                message.to_owned()
            )],
            "{field}: {value}"
        );
    }
    for value in [
        "2026-01-01",
        "'2026-01-01'",
        "2026-01-01T10:00:00Z",
        // Without an offset, as 0.28.1 took it.
        "2026-01-01 10:00:00",
    ] {
        let rule: RuleV1_1 = read(&with("created", value)).unwrap();
        assert!(rule.metadata.created.starts_with("2026-01-01"), "{value}");
    }
    let built = read::<RuleV1_1>(RULE).unwrap();
    let mut changed = built.clone();
    changed.metadata.modified = "2026-13-45".to_owned();
    assert!(garde::Validate::validate_with(&changed, &crate::Pins::default()).is_err());
}

#[test]
fn rule_1_1_rejects_a_bad_review_date() {
    let errors = read::<RuleV1_1>(&with_reviewed("yesterday")).unwrap_err();
    assert_eq!(
        messages(&errors),
        [(
            "metadata.reviewed".to_owned(),
            Some("value_error"),
            "metadata.reviewed must be an ISO 8601 date (YYYY-MM-DD) or datetime".to_owned()
        )]
    );
    let errors = read::<RuleV1_1>(&with_reviewed("2026-02-30")).unwrap_err();
    assert_eq!(
        messages(&errors),
        [(
            "metadata.reviewed".to_owned(),
            Some("value_error"),
            "metadata.reviewed is not a valid date or time: parameter 'day' for \
             `2026-02` is invalid, must be in range `1..=28`"
                .to_owned()
        )]
    );
}

#[test]
fn rule_1_0_threat_and_objective_reject_reviewed() {
    let text = with_reviewed("2026-09-01").replace("rule::1.1", "rule::1.0");
    let errors = read::<RuleV1_0>(&text).unwrap_err();
    assert_eq!(errors[0].field_path(), ["metadata", "reviewed"]);
    assert_eq!(
        crate::support::sdk_error_type(errors[0].kind),
        Some("extra_forbidden")
    );
    for schema in ["rule::1.0", "threat::1.0", "objective::1.0"] {
        let text = format!(
            "uuid: u\nschema: {schema}\nversion: 1\ncreated: '2026-01-01'\nmodified: '2026-01-02'\n\
             tlp: clear\nreviewed: 2026-09-01\n"
        );
        let errors = read::<ObjectMetadata>(&text).unwrap_err();
        assert_eq!(errors[0].field_path(), ["reviewed"], "{schema}");
    }
}

#[test]
fn the_schema_keeps_reviewed_on_1_1_only() {
    let current = schemars::schema_for!(RuleV1_1).to_value().to_string();
    let legacy = schemars::schema_for!(RuleV1_0).to_value().to_string();
    assert!(current.contains("reviewed"));
    assert!(!legacy.contains("reviewed"));
}

#[test]
fn rule_1_1_pins_rule_1_0s_vocabularies_and_severity_is_unset_unless_written() {
    // test_pins_match_rule_10, and the pins and default of
    // test_rule_severity_uses_alert_labels_and_threats_the_incident_scale.
    let table = crate::pins::PinTable::bundled();
    let current = table.get("rule::1.1").unwrap();
    assert_eq!(Some(current), table.get("rule::1.0"));
    let severity = current.contract("severity").unwrap();
    assert_eq!(
        (severity.field.as_str(), severity.version.to_string()),
        ("alert_severity", "1.0".to_owned())
    );
    let threat = table
        .get("threat::1.0")
        .unwrap()
        .contract("threat.severity");
    assert_eq!(threat.unwrap().field, "severity");
    let rule: RuleV1_0 = read(&RULE.replace("rule::1.1", "rule::1.0")).unwrap();
    assert_eq!(rule.severity, None);
    let rule: RuleV1_1 = read(RULE).unwrap();
    assert_eq!(rule.severity, None);
}

// garde: the same checks on a value built in memory.

#[test]
fn garde_runs_the_same_validators() {
    let pins = Pins::default();
    let rule: RuleV1_1 = read(&with_reviewed("2026-09-01")).unwrap();
    assert!(rule.validate_with(&pins).is_ok());
    let mut bad = rule.clone();
    bad.metadata.reviewed = Some("2026-02-30".to_owned());
    bad.metadata.schema_id = "rule::9.9".to_owned();
    let report = bad.validate_with(&pins).unwrap_err().to_string();
    assert!(
        report.contains("unknown schema identifier: \"rule::9.9\""),
        "{report}"
    );
    assert!(report.contains("not a valid date or time"), "{report}");
    let mut untrimmed = rule;
    untrimmed.metadata.reviewed = Some(" 2026-09-01".to_owned());
    let report = untrimmed.validate_with(&pins).unwrap_err().to_string();
    assert!(report.contains("is held trimmed and not empty"), "{report}");
    untrimmed.metadata.reviewed = Some(String::new());
    let report = untrimmed.validate_with(&pins).unwrap_err().to_string();
    assert!(report.contains("is held trimmed and not empty"), "{report}");

    let mut threat: ThreatVector = read(THREAT).unwrap();
    assert!(threat.validate_with(&pins).is_ok());
    threat.threat.impact = vec!["a; b".to_owned()];
    threat.threat.leverage = Vec::new();
    let report = threat.validate_with(&pins).unwrap_err().to_string();
    assert!(
        report.contains("packs several vocabulary names"),
        "{report}"
    );
    assert!(report.contains("threat.leverage"), "{report}");
}

#[test]
fn validate_reads_then_checks() {
    let document = node::load(&with_reviewed("2026-09-01")).unwrap();
    assert!(from_node::validate::<RuleV1_1>(&document, &Pins::default()).is_ok());
    let document = node::load(&with_reviewed("never")).unwrap();
    assert!(matches!(
        from_node::validate::<RuleV1_1>(&document, &Pins::default()),
        Err(Invalid::Structure(_))
    ));
}

// The rule's helpers (`displayed_severity`, `alert_severity`).

#[test]
fn the_severity_a_page_shows() {
    let rule: RuleV1_1 = read(RULE).unwrap();
    assert_eq!(rule.displayed_severity(), None);
    assert_eq!(rule.alert_severity(), "Informational");
    let rule: RuleV1_1 = read(&format!("{RULE}severity: High\n")).unwrap();
    assert_eq!(rule.displayed_severity(), Some("High"));
    let rule: RuleV1_1 =
        read(&format!("{RULE}severity: High\nresponse:\n  playbook: p\n")).unwrap();
    assert_eq!(rule.displayed_severity(), Some("Informational"));
    let rule: RuleV1_1 = read(&format!("{RULE}response:\n  alert_severity: Critical\n")).unwrap();
    assert_eq!(rule.alert_severity(), "Critical");
}

#[test]
fn configurations_hold_each_block_in_order() {
    let text = format!(
        "{RULE}configurations:\n  sysdig: {{status: PROD, condition: x}}\n  \
         splunk: {{status: STAGING, query: q}}\n"
    );
    let rule: RuleV1_1 = read(&text).unwrap();
    let configurations = rule.configurations.unwrap();
    assert_eq!(
        configurations.platform_statuses(),
        [("splunk", "STAGING"), ("sysdig", "PROD")]
    );
    let errors =
        read::<RuleV1_1>(&format!("{RULE}configurations:\n  sentinal: {{}}\n")).unwrap_err();
    assert_eq!(errors[0].field_path(), ["configurations", "sentinal"]);
}

// Serialisation: YAML written from a model reads back the same model.

#[test]
fn a_model_round_trips_through_yaml() {
    let text = format!(
        "{RULE}techniques: [T1059]\nreferences:\n  public:\n    1: https://example.org\n\
         response:\n  procedure:\n    analysis: look\nconfigurations:\n  sentinel:\n    \
         query: |\n      SecurityEvent\n    status: STAGING\n    scheduling: {{frequency: PT1H}}\n    \
         alert: {{suppression: PT1H, techniques: [T1059]}}\n  elastic:\n    status: PROD\n    \
         type: query\n    query: a\n    risk: {{score: 5}}\n    integration: [windows]\n  \
         sentinel_one:\n    status: PROD\n    condition: {{type: Single Event}}\n    \
         response: {{treat_as_threat: false, network_quarantine: true}}\n"
    );
    let rule: RuleV1_1 = read(&text).unwrap();
    let written = node::to_yaml(&rule).unwrap();
    let again: RuleV1_1 = read(&written).unwrap();
    assert_eq!(again, rule);
    let threat: ThreatVector = read(&threat_with("killchain", "[Delivery]")).unwrap();
    let again: ThreatVector = read(&node::to_yaml(&threat).unwrap()).unwrap();
    assert_eq!(again, threat);
    let objective: ObjectiveV1_0 = read(OBJECTIVE).unwrap();
    let again: ObjectiveV1_0 = read(&node::to_yaml(&objective).unwrap()).unwrap();
    assert_eq!(again, objective);
}

/// `RULE` (`rule::1.1`), or its `rule::1.0` form, named `name`, with a
/// HarfangLab block in YARA's decomposed form.
fn harfanglab_rule(schema: &str, name: &str) -> String {
    format!(
        "{}configurations:\n  harfanglab:\n    enabled: true\n    status: STAGING\n    \
         yara:\n      meta: {{context: [file], os: Windows}}\n      strings: '$a = \"x\"'\n      condition: $a\n",
        RULE.replace("name: Reviewed rule", &format!("name: {name}"))
            .replace("rule::1.1", schema)
    )
}

/// What the rule-name finding names: its code and the rule.
const RULE_NAME_ERROR: &str = "harfanglab_yara_rule_name (rule \"Condition\"";

#[test]
fn a_rules_name_and_harfanglab_block_feed_the_yara_rule_name_check() {
    // #1614: the check reads each revision's own name and HarfangLab block,
    // in the conversion and in garde: a name YARA takes passes, a keyword
    // is refused with its message.
    fn check<
        R: crate::FromNode + Validate<Context = Pins> + serde::de::DeserializeOwned + std::fmt::Debug,
    >(
        schema: &str,
    ) {
        let good = harfanglab_rule(schema, "Loader");
        let bad = harfanglab_rule(schema, "Condition");
        if let Err(errors) = read::<R>(&good) {
            panic!("{schema}: {errors:#?}");
        }
        let errors = read::<R>(&bad).unwrap_err();
        assert_eq!(errors.len(), 1, "{schema}: {errors:#?}");
        assert!(
            errors[0].message.contains(RULE_NAME_ERROR),
            "{schema}: {errors:#?}"
        );

        let built = |text: &str| -> R {
            let document = node::load(text).unwrap();
            let value = crate::configuration::merge::to_json(document.root_node().unwrap());
            serde_json::from_value(value).unwrap()
        };
        assert!(
            built(&good).validate_with(&Pins::default()).is_ok(),
            "{schema}"
        );
        let report = built(&bad).validate_with(&Pins::default()).unwrap_err();
        assert!(
            report.to_string().contains(RULE_NAME_ERROR),
            "{schema}: {report}"
        );
    }
    check::<RuleV1_0>("rule::1.0");
    check::<RuleV1_1>("rule::1.1");

    // The check measures the deployed name, which ends with the rule's own
    // UUID digits where the name is not plain ASCII (#4757).
    fn measured<R: crate::FromNode + std::fmt::Debug>(schema: &str) {
        let errors = read::<R>(&harfanglab_rule(schema, &"\u{1f600}".repeat(121))).unwrap_err();
        assert_eq!(errors.len(), 1, "{schema}: {errors:#?}");
        assert!(
            errors[0].message.contains("is 129 characters long"),
            "{schema}: {errors:#?}"
        );
    }
    measured::<RuleV1_0>("rule::1.0");
    measured::<RuleV1_1>("rule::1.1");
}

/// `RULE` (`rule::1.1`), or its `rule::1.0` form, named `name`, with a HarfangLab Sigma block.
fn harfanglab_sigma_rule(schema: &str, name: &str) -> String {
    format!(
        "{}configurations:\n  harfanglab:\n    enabled: true\n    status: STAGING\n    \
         sigma:\n      logsource: {{category: process_creation, product: windows}}\n      \
         selections:\n        - {{name: selection, field: Image, value: cmd.exe}}\n      \
         condition: selection\n",
        RULE.replace("name: Reviewed rule", &format!("name: {name}"))
            .replace("rule::1.1", schema)
    )
}

#[test]
fn a_harfanglab_sigma_rules_name_is_checked_in_the_conversion_and_in_garde() {
    // #4219: a name over 100 characters is the rule's `harfanglab_sigma_name`, in each
    // revision, read from a file and built in memory; 100 characters pass.
    fn check<
        R: crate::FromNode + Validate<Context = Pins> + serde::de::DeserializeOwned + std::fmt::Debug,
    >(
        schema: &str,
    ) {
        let good = harfanglab_sigma_rule(schema, &"n".repeat(100));
        let bad = harfanglab_sigma_rule(schema, &"n".repeat(101));
        if let Err(errors) = read::<R>(&good) {
            panic!("{schema}: {errors:#?}");
        }
        let errors = read::<R>(&bad).unwrap_err();
        assert_eq!(errors.len(), 1, "{schema}: {errors:#?}");
        assert!(
            errors[0]
                .message
                .contains("code(s): harfanglab_sigma_name (rule"),
            "{schema}: {errors:#?}"
        );
        let built = |text: &str| -> R {
            let document = node::load(text).unwrap();
            let value = crate::configuration::merge::to_json(document.root_node().unwrap());
            serde_json::from_value(value).unwrap()
        };
        assert!(
            built(&good).validate_with(&Pins::default()).is_ok(),
            "{schema}"
        );
        let report = built(&bad).validate_with(&Pins::default()).unwrap_err();
        assert!(
            report.to_string().contains("harfanglab_sigma_name"),
            "{schema}: {report}"
        );
    }
    check::<RuleV1_0>("rule::1.0");
    check::<RuleV1_1>("rule::1.1");
}

#[test]
fn a_rule_1_1_s_metadata_names_its_schema() {
    // #1614
    let rule: RuleV1_1 = read(RULE).unwrap();
    assert_eq!(rule.metadata.schema(), "rule::1.1");
}

// `objective::1.1`: a signal entry is a definition or a binding.

const SIGNAL_A: &str = "00000000-0000-4000-8000-0000000000a1";
const SIGNAL_B: &str = "00000000-0000-4000-8000-0000000000b2";
const SIGNAL_C: &str = "00000000-0000-4000-8000-0000000000c3";

/// An `objective::1.1` document whose `objective.signals` is `signals`, written as the lines of
/// a block list at the signals' indentation.
fn objective_1_1(signals: &str) -> String {
    let head = OBJECTIVE
        .replace("objective::1.0", "objective::1.1")
        .split("  signals:\n")
        .next()
        .unwrap()
        .to_owned();
    format!("{head}  signals:{signals}")
}

/// A definition entry, as a list item.
fn definition(uuid: &str) -> String {
    format!(
        "\n    - name: Signal {uuid}\n      uuid: {uuid}\n      description: sig\n      \
         severity: Medium\n      methodology: analytics\n      entities: [host]\n      \
         data:\n        availability: Complete\n        requirements: logs"
    )
}

fn binding(uuid: &str) -> String {
    format!("\n    - reuse: {uuid}")
}

#[test]
fn an_objective_1_1_reads_definitions_and_bindings_in_the_order_written() {
    let text = objective_1_1(&format!(
        "{}{}{}{}",
        binding(SIGNAL_B),
        definition(SIGNAL_A),
        binding(SIGNAL_C),
        definition("00000000-0000-4000-8000-0000000000d4"),
    ));
    let objective: ObjectiveV1_1 = read(&text).unwrap();
    let signals = &objective.objective.signals;
    assert_eq!(signals.len(), 4);
    assert!(matches!(&signals[0], SignalEntry::Binding(b) if b.reuse == SIGNAL_B));
    assert!(matches!(&signals[1], SignalEntry::Definition(d) if d.uuid == SIGNAL_A));
    assert!(matches!(&signals[2], SignalEntry::Binding(b) if b.reuse == SIGNAL_C));
    assert!(
        matches!(&signals[3], SignalEntry::Definition(d) if d.uuid == "00000000-0000-4000-8000-0000000000d4")
    );
    // Written order, as written (a binding's `reuse`, a definition's `uuid`).
    assert_eq!(
        objective.signal_uuids(),
        [
            SIGNAL_B,
            SIGNAL_A,
            SIGNAL_C,
            "00000000-0000-4000-8000-0000000000d4"
        ]
    );
    assert_eq!(objective.objective.signal_uuids().len(), 4);
    let definitions: Vec<&str> = objective.definitions().map(|d| d.uuid.as_str()).collect();
    assert_eq!(
        definitions,
        [SIGNAL_A, "00000000-0000-4000-8000-0000000000d4"]
    );
    let bindings: Vec<&str> = objective.bindings().map(|b| b.reuse.as_str()).collect();
    assert_eq!(bindings, [SIGNAL_B, SIGNAL_C]);
    assert_eq!(objective.objective.definitions().count(), 2);
    assert_eq!(objective.objective.bindings().count(), 2);
    assert!(garde::Validate::validate_with(&objective, &Pins::default()).is_ok());
    // Written back and read again: the same object, the same order.
    let again: ObjectiveV1_1 = read(&node::to_yaml(&objective).unwrap()).unwrap();
    assert_eq!(again, objective);
}

#[test]
fn an_objective_1_0_gives_its_signals_uuids_in_the_order_written() {
    let head = OBJECTIVE.split("  signals:\n").next().unwrap();
    let text = format!(
        "{head}  signals:{}{}",
        definition(SIGNAL_B),
        definition(SIGNAL_A)
    );
    let objective: ObjectiveV1_0 = read(&text).unwrap();
    assert_eq!(objective.signal_uuids(), [SIGNAL_B, SIGNAL_A]);
}

#[test]
fn an_objective_1_1_of_bindings_only_is_valid() {
    let objective: ObjectiveV1_1 = read(&objective_1_1(&binding(SIGNAL_A))).unwrap();
    assert_eq!(objective.objective.signals.len(), 1);
    assert_eq!(objective.definitions().count(), 0);
    assert_eq!(objective.signal_uuids(), [SIGNAL_A]);
}

#[test]
fn an_objective_1_1_without_entries_is_read_as_an_empty_list() {
    // The model, as `objective::1.0`'s, holds no minimum: `signals: []` reads.
    let objective: ObjectiveV1_1 = read(&objective_1_1(" []")).unwrap();
    assert!(objective.objective.signals.is_empty());
    assert!(objective.signal_uuids().is_empty());
    assert_eq!(objective.definitions().count(), 0);
    assert_eq!(objective.bindings().count(), 0);
}

#[test]
fn an_uppercase_reuse_is_a_uuid_and_is_kept_as_written() {
    let upper = SIGNAL_A.to_uppercase();
    let objective: ObjectiveV1_1 = read(&objective_1_1(&binding(&upper))).unwrap();
    assert_eq!(objective.signal_uuids(), [upper.as_str()]);
}

#[test]
fn a_binding_beside_any_definition_field_is_signal_entry_mixed() {
    for key in DEFINITION_KEYS {
        let text = objective_1_1(&format!("\n    - reuse: {SIGNAL_A}\n      {key}: x"));
        let errors = read::<ObjectiveV1_1>(&text).unwrap_err();
        assert_eq!(errors.len(), 1, "{key}: {errors:?}");
        let error = &errors[0];
        assert_eq!(
            error.kind,
            crate::ErrorKind::Constraint("signal_entry_mixed"),
            "{key}"
        );
        assert_eq!(error.field_path(), ["objective", "signals", "0"], "{key}");
        assert_eq!(
            error.message,
            format!(
                "a signal entry is a definition or a binding, not both: `reuse` cannot be \
                 combined with `{key}`"
            ),
            "{key}"
        );
        assert_eq!(error.context.get("fields").map(String::as_str), Some(*key));
    }
}

#[test]
fn a_binding_beside_several_definition_fields_names_each_in_the_order_written() {
    let text = objective_1_1(&format!(
        "\n    - name: n\n      reuse: {SIGNAL_A}\n      severity: High"
    ));
    let errors = read::<ObjectiveV1_1>(&text).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(
        errors[0].context.get("fields").map(String::as_str),
        Some("name, severity")
    );
    assert!(
        errors[0]
            .message
            .ends_with("combined with `name`, `severity`")
    );
}

#[test]
fn a_binding_with_an_unknown_key_is_an_unknown_key_and_no_mixed_entry() {
    let text = objective_1_1(&format!("\n    - reuse: {SIGNAL_A}\n      extra: 1"));
    let errors = read::<ObjectiveV1_1>(&text).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].kind, crate::ErrorKind::UnknownKey);
    assert_eq!(
        errors[0].field_path(),
        ["objective", "signals", "0", "extra"]
    );
}

#[test]
fn an_unknown_key_beside_a_bad_reuse_is_the_unknown_key_only() {
    // objective-1.1.md: an unknown key is the model's error and no later code is reported for
    // the entry, so `invalid_uuid` does not follow it.
    for bad in ["nope", "'00000000-0000-1000-8000-0000000000a1'", "''"] {
        let text = objective_1_1(&format!("\n    - reuse: {bad}\n      note: x"));
        let errors = read::<ObjectiveV1_1>(&text).unwrap_err();
        assert_eq!(errors.len(), 1, "{bad}: {errors:?}");
        assert_eq!(errors[0].kind, crate::ErrorKind::UnknownKey, "{bad}");
        assert_eq!(
            errors[0].field_path(),
            ["objective", "signals", "0", "note"],
            "{bad}"
        );
    }
}

#[test]
fn a_reuse_that_is_not_a_uuid_v4_is_invalid_uuid_at_the_value() {
    for bad in [
        "not-a-uuid",
        "'00000000-0000-1000-8000-0000000000a1'",
        "'00000000-0000-4000-8000-0000000000a'",
        "''",
        "'{00000000-0000-4000-8000-0000000000a1}'",
        "00000000000040008000000000a1",
    ] {
        let text = objective_1_1(&format!("{}\n    - reuse: {bad}", definition(SIGNAL_B)));
        let errors = read::<ObjectiveV1_1>(&text).unwrap_err();
        assert_eq!(errors.len(), 1, "{bad}: {errors:?}");
        let error = &errors[0];
        assert_eq!(
            error.kind,
            crate::ErrorKind::Constraint("invalid_uuid"),
            "{bad}"
        );
        assert_eq!(
            error.field_path(),
            ["objective", "signals", "1", "reuse"],
            "{bad}"
        );
        assert!(
            error.message.ends_with("is not a valid UUIDv4"),
            "{bad}: {}",
            error.message
        );
    }
}

#[test]
fn a_reuse_that_is_not_a_string_is_a_type_error_and_no_uuid_error() {
    for bad in ["1", "null", "[a]", "true"] {
        let errors =
            read::<ObjectiveV1_1>(&objective_1_1(&format!("\n    - reuse: {bad}"))).unwrap_err();
        assert_eq!(errors.len(), 1, "{bad}: {errors:?}");
        assert_eq!(
            errors[0].field_path(),
            ["objective", "signals", "0", "reuse"],
            "{bad}"
        );
        assert!(
            matches!(errors[0].kind, crate::ErrorKind::InvalidType(_)),
            "{bad}: {errors:?}"
        );
    }
}

#[test]
fn an_entry_that_is_not_a_mapping_is_read_as_a_definition() {
    let errors = read::<ObjectiveV1_1>(&objective_1_1("\n    - just text")).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].field_path(), ["objective", "signals", "0"]);
    assert!(
        matches!(errors[0].kind, crate::ErrorKind::InvalidType(_)),
        "{errors:?}"
    );
}

#[test]
fn a_definition_missing_fields_keeps_its_ordinary_errors_on_1_1() {
    let errors = read::<ObjectiveV1_1>(&objective_1_1("\n    - name: only a name")).unwrap_err();
    assert!(
        errors.iter().all(|e| e.kind == crate::ErrorKind::Missing),
        "{errors:?}"
    );
    assert!(
        errors
            .iter()
            .all(|e| e.field_path()[..3] == ["objective", "signals", "0"])
    );
    assert_eq!(errors.len(), 6, "{errors:?}");
}

#[test]
fn a_binding_on_the_1_0_model_is_an_unknown_key_and_the_missing_fields() {
    // The 1.0 model is unchanged: the workspace's check names the entry's real problem
    // (`binding_requires_1_1`) and drops these.
    let text = OBJECTIVE.replace(
        "    - name: Signal\n",
        &format!("    - reuse: {SIGNAL_A}\n    - name: Signal\n"),
    );
    let errors = read::<ObjectiveV1_0>(&text).unwrap_err();
    assert!(errors.iter().any(|e| e.kind == crate::ErrorKind::UnknownKey
        && e.field_path() == ["objective", "signals", "0", "reuse"]));
    assert!(errors.iter().any(|e| e.kind == crate::ErrorKind::Missing));
}

#[test]
fn a_signal_entry_serialises_as_its_definition_or_its_binding() {
    let binding = SignalEntry::from(SignalBinding {
        reuse: SIGNAL_A.to_owned(),
    });
    assert_eq!(
        serde_json::to_value(&binding).unwrap(),
        json!({"reuse": SIGNAL_A})
    );
    assert_eq!(binding.binding().map(|b| b.reuse.as_str()), Some(SIGNAL_A));
    assert!(binding.definition().is_none());
    assert_eq!(binding.signal_uuid(), SIGNAL_A);
    let objective: ObjectiveV1_1 = read(&objective_1_1(&definition(SIGNAL_B))).unwrap();
    let entry = objective.objective.signals[0].clone();
    assert_eq!(entry.signal_uuid(), SIGNAL_B);
    assert!(entry.binding().is_none());
    let definition = entry.definition().unwrap().clone();
    assert_eq!(serde_json::to_value(&entry).unwrap()["uuid"], SIGNAL_B);
    assert_eq!(SignalEntry::from(definition), entry);
    // serde reads an entry by its keys, as the structural conversion does.
    let from_json: SignalEntry = serde_json::from_value(json!({"reuse": SIGNAL_C})).unwrap();
    assert_eq!(from_json.signal_uuid(), SIGNAL_C);
    assert!(
        serde_json::from_value::<SignalEntry>(json!({"reuse": SIGNAL_C, "name": "n"})).is_err()
    );
    assert!(serde_json::from_value::<SignalEntry>(json!({"reuse": SIGNAL_C, "extra": 1})).is_err());
    assert!(serde_json::from_value::<SignalEntry>(json!({})).is_err());
}

#[test]
fn the_1_1_schema_offers_reuse_and_the_1_0_schema_does_not() {
    let new = schemars::schema_for!(ObjectiveV1_1).to_value();
    let old = schemars::schema_for!(ObjectiveV1_0).to_value();
    let items = &new["$defs"]["ObjectiveBody_v1_1"]["properties"]["signals"]["items"];
    assert_eq!(items["$ref"], "#/$defs/SignalEntry");
    let entry = &new["$defs"]["SignalEntry"];
    assert_eq!(
        entry["anyOf"],
        json!([
            {
                "$ref": "#/$defs/DetectionSignal",
                "description": "A signal this objective defines (and owns)."
            },
            {
                "$ref": "#/$defs/SignalBinding",
                "description": "A signal another objective defines, named by its UUID."
            }
        ])
    );
    let binding = &new["$defs"]["SignalBinding"];
    assert_eq!(binding["required"], json!(["reuse"]));
    assert_eq!(binding["additionalProperties"], false);
    assert_eq!(
        binding["properties"]["reuse"]["description"],
        "Signal UUID of a definition in the workspace library"
    );
    assert!(old.to_string().contains("DetectionSignal"));
    assert!(!old.to_string().contains("reuse"));
    assert!(!old.to_string().contains("SignalBinding"));
    assert!(!old.to_string().contains("SignalEntry"));
}

#[test]
fn an_objective_1_1_round_trips_through_serde_json() {
    let objective: ObjectiveV1_1 = read(&objective_1_1(&format!(
        "{}{}",
        binding(SIGNAL_A),
        definition(SIGNAL_B)
    )))
    .unwrap();
    let value = serde_json::to_value(&objective).unwrap();
    assert_eq!(value["objective"]["signals"][0], json!({"reuse": SIGNAL_A}));
    assert_eq!(value["objective"]["signals"][1]["uuid"], SIGNAL_B);
    let back: ObjectiveV1_1 = serde_json::from_value(value).unwrap();
    assert_eq!(back, objective);
}

#[test]
fn a_binding_beside_tlp_is_an_unknown_key_not_a_mixed_entry() {
    let text = objective_1_1(&format!("\n    - reuse: {SIGNAL_A}\n      tlp: amber"));
    let errors = read::<ObjectiveV1_1>(&text).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].kind, crate::ErrorKind::UnknownKey);
    assert_eq!(errors[0].field_path(), ["objective", "signals", "0", "tlp"]);
}

#[test]
fn an_entry_with_neither_reuse_nor_a_definition_field_is_signal_entry_mixed() {
    for entry in ["{}", "{note: x}", "{tlp: amber}"] {
        let errors =
            read::<ObjectiveV1_1>(&objective_1_1(&format!("\n    - {entry}"))).unwrap_err();
        assert_eq!(errors.len(), 1, "{entry}: {errors:?}");
        assert_eq!(
            errors[0].kind,
            crate::ErrorKind::Constraint("signal_entry_mixed"),
            "{entry}"
        );
        assert_eq!(
            errors[0].field_path(),
            ["objective", "signals", "0"],
            "{entry}"
        );
        assert!(
            errors[0]
                .message
                .contains("neither `reuse` nor a definition field")
        );
    }
}

#[test]
fn a_definition_uuid_on_1_1_must_be_a_uuid_v4_and_its_other_errors_are_independent() {
    let bad = definition(SIGNAL_A)
        .replace(SIGNAL_A, "not-a-uuid")
        .replace("severity: Medium\n      ", "");
    let errors = read::<ObjectiveV1_1>(&objective_1_1(&bad)).unwrap_err();
    let found: Vec<(String, crate::ErrorKind)> = errors
        .iter()
        .map(|e| (e.field_path().join("."), e.kind))
        .collect();
    assert_eq!(
        found,
        [
            (
                "objective.signals.0.uuid".to_owned(),
                crate::ErrorKind::Constraint("invalid_uuid")
            ),
            (
                "objective.signals.0.severity".to_owned(),
                crate::ErrorKind::Missing
            ),
        ]
    );
    // On objective::1.0 a definition's uuid stays unchecked.
    let old = OBJECTIVE.replace("00000000-0000-4000-8000-000000000099", "not-a-uuid");
    assert!(read::<ObjectiveV1_0>(&old).is_ok());
    // An uppercase v4 is kept as written.
    let upper = definition(&SIGNAL_A.to_uppercase());
    assert!(read::<ObjectiveV1_1>(&objective_1_1(&upper)).is_ok());
}

#[test]
fn a_definition_field_and_an_unknown_key_beside_reuse_is_signal_entry_mixed_alone() {
    let text = objective_1_1(&format!(
        "\n    - reuse: {SIGNAL_A}\n      name: n\n      extra: 1"
    ));
    let errors = read::<ObjectiveV1_1>(&text).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(
        errors[0].kind,
        crate::ErrorKind::Constraint("signal_entry_mixed")
    );
    assert_eq!(errors[0].field_path(), ["objective", "signals", "0"]);
}

/// #4490: `language` names one of Elastic's languages with `system: elastic`, and is refused with
/// any other `system`: read from a file and built in memory.
#[test]
fn a_search_names_its_language_for_elastic_alone() {
    let rule = |system: &str, language: &str| {
        format!(
            "{RULE}response:\n  procedure:\n    analysis: a\n    searches:\n      \
             - {{purpose: p, system: {system}, {language}query: q}}\n"
        )
    };
    for language in super::response::ELASTIC_SEARCH_LANGUAGES {
        let good: RuleV1_1 = read(&rule("elastic", &format!("language: {language}, "))).unwrap();
        assert!(good.validate_with(&Pins::default()).is_ok(), "{language}");
    }
    let mut unnamed: RuleV1_1 = read(&rule("elastic", "")).unwrap();
    assert!(unnamed.validate_with(&Pins::default()).is_ok());

    for (system, language, reason) in [
        (
            "elastic",
            "kql",
            "\"kql\" is not a language of an Elastic search",
        ),
        (
            "elastic",
            "KUERY",
            "\"KUERY\" is not a language of an Elastic search",
        ),
        (
            "sentinel",
            "kuery",
            "this search's `system` is \"sentinel\"",
        ),
        ("jira", "esql", "this search's `system` is \"jira\""),
    ] {
        let errors =
            read::<RuleV1_1>(&rule(system, &format!("language: {language}, "))).unwrap_err();
        assert_eq!(errors.len(), 1, "{errors:#?}");
        assert_eq!(
            errors[0].kind,
            crate::error::ErrorKind::Constraint(super::response::SEARCH_LANGUAGE)
        );
        assert!(errors[0].message.contains(reason), "{errors:#?}");

        let search = unnamed
            .response
            .as_mut()
            .and_then(|r| r.procedure.as_mut())
            .and_then(|p| p.searches.as_mut())
            .and_then(|s| s.first_mut())
            .unwrap();
        search.system = system.to_owned();
        search.language = Some(language.to_owned());
        let report = unnamed
            .validate_with(&Pins::default())
            .unwrap_err()
            .to_string();
        assert!(report.contains(reason), "{report}");
    }
}
