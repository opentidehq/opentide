//! The write-back's reverse mappings against the paths the connectors' own
//! read-backs emit: a field of the as-deployed fixture is changed, the real
//! `audit_held` of the platform compares it, and each difference it names
//! must find the field the reverse table writes back (never a hand-written
//! path: the table once held `data.s1ql`, `params.settings.severity` and
//! `body.iocs_v2` forms that no connector emits).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::{Path, PathBuf};

use opentide_compile::Json;
use opentide_compile::write_back::reverse::{self, Seg};
use opentide_connectors::connector::{Audit, AuditRequest, Expect};
use opentide_connectors::{
    bitdefender, carbon_black, crowdstrike, datadog, elastic, exabeam, graylog, harfanglab,
    microsoft_defender, sentinel, sentinel_one, splunk, sysdig,
};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/drift")
}

fn read(path: &Path) -> Json {
    Json::parse(&std::fs::read_to_string(path).unwrap()).unwrap()
}

/// `json` with the member at `segs` replaced.
fn replace(json: &Json, segs: &[Seg], value: &Json) -> Json {
    let Some((first, rest)) = segs.split_first() else {
        return value.clone();
    };
    match (first, json) {
        (Seg::Key(key), Json::Object(object)) => {
            let mut out = object.clone();
            let next = replace(object.get(key.as_str()).unwrap(), rest, value);
            out.insert(key.clone(), next);
            Json::Object(out)
        }
        (Seg::Index(index), Json::Array(items)) => {
            let mut out = items.clone();
            out[*index] = replace(&items[*index], rest, value);
            Json::Array(out)
        }
        _ => panic!("no member at {first:?}"),
    }
}

fn with(json: &Json, path: &str, value: Json) -> Json {
    replace(json, &reverse::split(path, false).unwrap(), &value)
}

fn audit(platform: &str, held: &Json) -> Audit {
    let compiled = read(&root().join(platform).join("compiled.json"));
    let request = AuditRequest {
        uuid: None,
        rule_id: "id".into(),
        expect: Expect::Present,
        disabled: false,
        compiled: Some(compiled.clone()),
        body: compiled,
    };
    match platform {
        "sentinel" => sentinel::audit_held(&request, Some(held)),
        "elastic" => elastic::audit_held(&request, Some(held)),
        "datadog" => datadog::audit_held(&request, Some(held)),
        "bitdefender" => bitdefender::audit_held(&request, Some(held)),
        "exabeam" => exabeam::audit_held(&request, Some(held)),
        "crowdstrike" => crowdstrike::audit_held(&request, Some(held)),
        "sentinel_one" => sentinel_one::audit_held(&request, Some(held)),
        "graylog" => graylog::audit_held(&request, Some(held)),
        "carbon_black_cloud" => carbon_black::audit_held(&request, Some(held)).unwrap(),
        "microsoft_defender" => microsoft_defender::audit_held(&request, Some(held)),
        "splunk" => splunk::audit_held(&request, Some(held)),
        "harfanglab" => harfanglab::audit_held(&request, Some(held)),
        "sysdig" => {
            // `held` is the case: `{rule, policies, recorded}`.
            let request = AuditRequest {
                rule_id: "4242".into(),
                compiled: None,
                ..request
            };
            let rule = held.get("rule").filter(|rule| !rule.is_null());
            let listed: Vec<opentide_compile::json::Object> = held
                .get("policies")
                .and_then(Json::as_array)
                .unwrap()
                .iter()
                .map(|policy| policy.as_object().unwrap().clone())
                .collect();
            let name = rule
                .and_then(|rule| rule.get("name"))
                .and_then(Json::as_str);
            let holding = sysdig::held_by_recorded(&listed, &[], name.unwrap()).unwrap();
            sysdig::audit_held(&request, rule, &holding)
        }
        other => panic!("{other}"),
    }
}

/// One change to the as-deployed fixture: the platform, its fixture, the
/// path changed, the new value, and the field every difference must find.
const CHANGES: &[(&str, &str, &str, &str, &str)] = &[
    (
        "sentinel",
        "as_arm_answers",
        "properties.query",
        "\"x\"",
        "query",
    ),
    (
        "sentinel",
        "as_arm_answers",
        "properties.severity",
        "\"Low\"",
        "severity",
    ),
    ("elastic", "as_kibana_answers", "query", "\"x:1\"", "query"),
    (
        "elastic",
        "as_kibana_answers",
        "severity",
        "\"low\"",
        "severity",
    ),
    (
        "elastic",
        "as_kibana_answers",
        "risk_score",
        "21",
        "risk_score",
    ),
    (
        "microsoft_defender",
        "as_graph_answers",
        "queryCondition.queryText",
        "\"x\"",
        "query",
    ),
    (
        "microsoft_defender",
        "as_graph_answers",
        "detectionAction.alertTemplate.severity",
        "\"low\"",
        "severity",
    ),
    (
        "crowdstrike",
        "as_falcon_answers",
        "search.filter",
        "\"x=1\"",
        "query",
    ),
    (
        "crowdstrike",
        "as_falcon_answers",
        "severity",
        "30",
        "severity",
    ),
    (
        "sentinel_one",
        "as_console_answers",
        "s1ql",
        "\"x = 1\"",
        "query",
    ),
    (
        "sentinel_one",
        "as_console_answers",
        "severity",
        "\"Low\"",
        "severity",
    ),
    (
        "carbon_black_cloud",
        "as_deployed",
        "iocs_v2[0].values[0]",
        "\"x:1\"",
        "query",
    ),
    (
        "carbon_black_cloud",
        "as_deployed",
        "severity",
        "3",
        "severity",
    ),
    (
        "graylog",
        "as_graylog_answers",
        "config.query",
        "\"x:1\"",
        "query",
    ),
    ("graylog", "as_graylog_answers", "priority", "2", "priority"),
    (
        "exabeam",
        "as_exabeam_answers",
        "sequencesConfig.sequences[0].query",
        "\"x\"",
        "query",
    ),
    (
        "exabeam",
        "as_exabeam_answers",
        "severity",
        "\"low\"",
        "severity",
    ),
    (
        "datadog",
        "as_datadog_answers",
        "queries[0].query",
        "\"y\"",
        "query",
    ),
    (
        "datadog",
        "as_datadog_answers",
        "cases[0].status",
        "\"low\"",
        "severity",
    ),
    (
        "bitdefender",
        "as_gravityzone_answers",
        "settings.severity",
        "3",
        "severity",
    ),
    // Splunk names its dotted keys with an escape: `alert\.severity`.
    (
        "splunk",
        "as_splunk_answers",
        "search",
        "\"index=x\"",
        "query",
    ),
    (
        "splunk",
        "as_splunk_answers",
        "alert\\.severity",
        "\"3\"",
        "severity",
    ),
    (
        "harfanglab",
        "sigma_as_the_tenant_answers",
        "content",
        "\"title: x\\n\"",
        "signature",
    ),
    (
        "sysdig",
        "as_sysdig_answers",
        "rule.details.priority",
        "\"ERROR\"",
        "priority",
    ),
];

#[test]
fn every_difference_the_connectors_emit_for_a_mapped_field_finds_its_reverse_mapping() {
    for (platform, file, path, value, field) in CHANGES {
        let name = format!("{platform}: {path}");
        let held = read(
            &root()
                .join(platform)
                .join("held")
                .join(format!("{file}.json")),
        );
        let changed = with(&held, path, Json::parse(value).unwrap());
        let audited = audit(platform, &changed);
        assert!(!audited.differences.is_empty(), "{name}: no difference");
        let found: Vec<(String, Option<&str>)> = audited
            .differences
            .iter()
            .map(|difference| {
                (
                    difference.path.clone(),
                    reverse::lookup(platform, &difference.path).map(|(found, _)| found.id),
                )
            })
            .collect();
        assert!(
            found.iter().any(|(_, id)| *id == Some(*field)),
            "{name}: the connector names {found:?}, and none is {field}"
        );
        // The held VALUE at each path, in the form the read-back compares
        // (a Carbon Black report keyed by IOC id, a Sysdig rule), is one the
        // field can write: a number held as text, or a float, is not refused.
        let view = audited
            .held
            .as_ref()
            .unwrap_or_else(|| panic!("{name}: a drifted audit holds no body"))
            .json();
        for difference in &audited.differences {
            let Some((found, _)) = reverse::lookup(platform, &difference.path) else {
                continue;
            };
            let segs = reverse::split(&difference.path, false).unwrap();
            let value = reverse::json_at(view, &segs)
                .unwrap_or_else(|| panic!("{name}: the held body has no {}", difference.path));
            assert!(
                found.text(value).is_ok() || found.shared_text(value).is_ok(),
                "{name}: {} cannot write the held {value:?}: {:?}",
                found.id,
                found.text(value)
            );
        }
        // Nothing else is mapped to another field by mistake.
        for (path, id) in &found {
            assert!(
                id.is_none() || *id == Some(*field),
                "{name}: {path} finds {id:?}"
            );
        }
    }
}

#[test]
fn a_path_the_fixtures_name_is_mapped_exactly_when_the_table_says() {
    // Every difference of every expected file, whichever platform: a path
    // that finds a field is one the table means to write back.
    let mut mapped = 0;
    for platform in std::fs::read_dir(root()).unwrap() {
        let platform = platform.unwrap().path();
        let name = platform.file_name().unwrap().to_string_lossy().into_owned();
        let expected = platform.join("expected");
        if !expected.is_dir() {
            continue;
        }
        for file in std::fs::read_dir(expected).unwrap() {
            let json = read(&file.unwrap().path());
            for difference in json
                .get("differences")
                .and_then(Json::as_array)
                .into_iter()
                .flatten()
            {
                let path = difference.get("path").and_then(Json::as_str).unwrap();
                if let Some((field, _)) = reverse::lookup(&name, path) {
                    mapped += 1;
                    assert!(
                        [
                            "query",
                            "severity",
                            "priority",
                            "sub_query",
                            "signature",
                            "condition",
                            "action",
                            "maturity",
                            "confidence"
                        ]
                        .contains(&field.id),
                        "{name}: {path} finds {}",
                        field.id
                    );
                }
            }
        }
    }
    assert!(mapped >= 8, "only {mapped} paths found a field");
}

/// Changes whose differences the table refuses with a reason of its own.
/// None today: Elastic's `severity` and `risk_score`, the last fields refused
/// for a reason of their own, have a reverse mapping ([`CHANGES`]).
const REFUSED_CHANGES: &[(&str, &str, &str, &str)] = &[];

#[test]
fn every_refused_path_is_one_a_connector_emits() {
    // The paths the connectors name: every expected fixture's, and those of
    // the changes above.
    let mut emitted: Vec<(String, String)> = Vec::new();
    for platform in std::fs::read_dir(root()).unwrap() {
        let platform = platform.unwrap().path();
        let name = platform.file_name().unwrap().to_string_lossy().into_owned();
        let expected = platform.join("expected");
        if !expected.is_dir() {
            continue;
        }
        for file in std::fs::read_dir(expected).unwrap() {
            let json = read(&file.unwrap().path());
            for difference in json
                .get("differences")
                .and_then(Json::as_array)
                .into_iter()
                .flatten()
            {
                let path = difference.get("path").and_then(Json::as_str).unwrap();
                emitted.push((name.clone(), path.to_owned()));
            }
        }
    }
    for (platform, file, path, value) in REFUSED_CHANGES {
        let held = read(
            &root()
                .join(platform)
                .join("held")
                .join(format!("{file}.json")),
        );
        let audited = audit(platform, &with(&held, path, Json::parse(value).unwrap()));
        for difference in audited.differences {
            emitted.push(((*platform).to_owned(), difference.path));
        }
    }
    let mut entries = 0;
    for (platform, prefix, reason) in reverse::refused_entries() {
        entries += 1;
        assert!(
            emitted.iter().any(|(name, path)| name == platform
                && reverse::refused(name, path).is_some_and(|(_, found)| found == reason)),
            "{platform}: no connector emits a path under `{prefix}`"
        );
    }
    // Three entries remain once Elastic's severity and risk score have a
    // reverse mapping (google_secops `text`, Exabeam's sequences).
    assert!(entries >= 3);
}

#[test]
fn the_sysdig_kinds_hold_the_body_their_write_back_reads() {
    use opentide_connectors::sysdig::Content;
    use opentide_connectors::sysdig::kinds::{
        falco_audit_held, membership_audit, policy_name_audit,
    };
    let json = |text: &str| Json::parse(text).unwrap();
    // A macro and a list, as the API answers an entry, read as the
    // differences name them.
    let entry = json(
        r#"{"id": 7, "name": "m", "condition": {"condition": "a and b"}, "append": false, "version": 2}"#,
    );
    let drifted = falco_audit_held(Some(&Content::Condition("a".into())), Some(&entry));
    let audit = drifted.expect("the entry reads");
    assert!(!audit.differences.is_empty(), "{audit:?}");
    let held = audit.held.as_ref().unwrap().json();
    assert_eq!(held.get("condition"), Some(&Json::Str("a and b".into())));
    let segs = reverse::split(&audit.differences[0].path, false).unwrap();
    assert!(reverse::json_at(held, &segs).is_some());
    // A membership holds whether the policy holds the rule; a name, the
    // policy as the tenant answered it.
    let audit = membership_audit("rule", true, Some(false));
    assert_eq!(
        audit.held.as_ref().unwrap().json().get("holds"),
        Some(&Json::Bool(false))
    );
    let audit = membership_audit("rule", false, Some(true));
    assert_eq!(
        audit.held.as_ref().unwrap().json().get("holds"),
        Some(&Json::Bool(true))
    );
    assert!(membership_audit("rule", true, Some(true)).held.is_none());
    let policy = json(r#"{"name": "Renamed by hand", "id": 4}"#);
    let audit = policy_name_audit("label", policy.as_object()).unwrap();
    let held = audit.held.as_ref().unwrap().json();
    let segs = reverse::split(&audit.differences[0].path, false).unwrap();
    assert_eq!(
        reverse::json_at(held, &segs),
        Some(&Json::Str("Renamed by hand".into()))
    );
}

#[test]
fn the_two_sysdig_paths_the_body_does_not_carry_are_the_documented_exceptions() {
    use opentide_connectors::sysdig::kinds::membership_audit;
    // A membership: the difference names `ruleNames`, the body says whether
    // the policy holds the rule.
    let audit = membership_audit("rule", true, Some(false));
    let held = audit.held.as_ref().unwrap().json();
    assert_eq!(audit.differences[0].path, "ruleNames");
    assert!(reverse::json_at(held, &reverse::split("ruleNames", false).unwrap()).is_none());
    assert_eq!(held.get("holds"), Some(&Json::Bool(false)));
    // A disabled rule a policy still holds: the difference names `policies`,
    // which the rule's body does not carry; the other paths resolve in it.
    let case = read(&root().join("sysdig/held/as_sysdig_answers.json"));
    let rule = case.get("rule").unwrap();
    let compiled = read(&root().join("sysdig/compiled.json"));
    let request = AuditRequest {
        uuid: None,
        rule_id: "4242".into(),
        expect: Expect::Present,
        disabled: true,
        compiled: None,
        body: compiled,
    };
    let audit = sysdig::audit_held(&request, Some(rule), &[101]);
    let paths: Vec<&str> = audit.differences.iter().map(|d| d.path.as_str()).collect();
    assert!(paths.contains(&"policies"), "{paths:?}");
    let held = audit.held.as_ref().unwrap().json();
    for path in paths {
        let found = reverse::json_at(held, &reverse::split(path, false).unwrap());
        assert_eq!(found.is_none(), path == "policies", "{path}");
    }
}
