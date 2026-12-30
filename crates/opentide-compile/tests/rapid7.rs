//! The Rapid7 compiler (rapid7-1.0): the specification's request goldens,
//! `tests/fixtures/rapid7/*.api.json`, and its invalid rules, each refused by
//! `validate` with the code its first line names. Nothing here calls Rapid7.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every fixture reads and every workspace opens"
)]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::rapid7::{self, Access, Rapid7Rule, Remote};
use opentide_compile::{Json, Owned, Rule, compiler};
use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::validate::{Check, Options as ValidateOptions};
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const RRN: &str = "rrn:cba:eu:00000000-0000-4000-8000-000000000000:detection-rule:9UB6ZVX1HZKF";
const KEY: &str = "$RAPID7_API_KEY";
const EU: Access<'static> = Access {
    region: "eu",
    api_key: KEY,
};

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/rapid7")
}

fn fixture(name: &str) -> String {
    std::fs::read_to_string(fixtures().join(name)).unwrap()
}

fn golden(name: &str) -> Json {
    Json::parse(&fixture(name)).unwrap()
}

fn workspace(rule: &str) -> Workspace {
    workspace_with(rule, &[])
}

/// The workspace of `rule` with the other objects of `extra`, as paths and texts.
fn workspace_with(rule: &str, extra: &[(&str, &str)]) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.create_dir("/ws/objects/objectives");
    fs.write("/ws/objects/rules/r.yaml", rule.to_owned());
    fs.write(
        "/ws/.opentide/configurations/platforms/rapid7.toml",
        fixture("tenant.toml"),
    );
    for (path, text) in extra {
        fs.write(path, (*text).to_owned());
    }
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

fn with_rule<T>(text: &str, f: impl FnOnce(&opentide_compile::Context<'_>, &Rule) -> T) -> T {
    let uuid = text
        .lines()
        .find_map(|line| line.trim().strip_prefix("uuid: "))
        .unwrap();
    let workspace = workspace(text);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", uuid).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    f(&cx, &rule)
}

fn compiled(text: &str) -> Rapid7Rule {
    with_rule(text, |cx, rule| rapid7::compile(cx, rule).unwrap())
}

fn complete() -> Rapid7Rule {
    compiled(&fixture("rule-rapid7-complete-1.0.yaml"))
}

fn remote() -> Remote {
    rapid7::read(&golden("rule-rapid7-complete-1.0.remote.json")).unwrap()
}

fn keys(json: &Json) -> Vec<&str> {
    json.as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect()
}

/// Equal in value and, object by object, in key order.
fn assert_golden(actual: &Json, name: &str) {
    let expected = golden(name);
    assert_eq!(actual, &expected, "{name}");
    assert_eq!(actual.to_pretty(2), expected.to_pretty(2), "{name}");
}

#[test]
fn the_create_requests_are_the_goldens() {
    assert_golden(
        &EU.create(&complete()),
        "rule-rapid7-complete-1.0.create.api.json",
    );
    let minimal = fixture("rule-rapid7-minimal-1.0.yaml");
    assert_golden(
        &EU.create(&compiled(&minimal)),
        "rule-rapid7-minimal-1.0.create.api.json",
    );
    let preview = minimal.replace("status: PRODUCTION", "status: STAGING");
    assert_golden(
        &EU.create(&compiled(&preview)),
        "rule-rapid7-minimal-1.0.preview.api.json",
    );
}

#[test]
fn the_other_requests_are_the_goldens() {
    let complete = complete();
    let update = EU
        .update(RRN, rapid7::update_events(&complete, &remote()))
        .unwrap();
    assert_golden(&update, "rule-rapid7-complete-1.0.update.api.json");
    let mut on = remote();
    on.owned
        .insert("rule_action".into(), "CREATES_INVESTIGATIONS".into());
    let disable = EU.update(RRN, rapid7::disable_events(&on)).unwrap();
    assert_golden(&disable, "rule-rapid7-complete-1.0.disable.api.json");
    assert_golden(&EU.delete(RRN), "rule-rapid7-complete-1.0.delete.api.json");
    assert_golden(
        &EU.lookup("00000000-0000-4000-8003-000000000137"),
        "rule-rapid7-complete-1.0.lookup.api.json",
    );
    let query = complete
        .body
        .get("match_value")
        .and_then(Json::as_str)
        .unwrap();
    assert_golden(
        &EU.live(query).unwrap(),
        "rule-rapid7-complete-1.0.live.api.json",
    );
}

#[test]
fn a_region_without_log_search_has_no_live_check() {
    for region in ["aps2", "me1"] {
        let access = Access {
            region,
            api_key: KEY,
        };
        assert_eq!(access.live("from(event_type = dns)where(a = 1)"), None);
    }
    assert_eq!(EU.live("where("), None);
}

/// The `$NAME` is shown; a value that is no placeholder never is.
#[test]
fn a_request_names_the_key_and_never_holds_it() {
    let setup = Json::parse(r#"{"region": "us2", "api_key": "s3cret"}"#).unwrap();
    let access = Access::of(Some(&setup));
    assert_eq!((access.region, access.api_key), ("us2", KEY));
    let setup = Json::parse(r#"{"region": "us2", "api_key": "$OTHER"}"#).unwrap();
    assert_eq!(Access::of(Some(&setup)).api_key, "$OTHER");
    assert_eq!(Access::of(None).region, "<tenant:region>");
}

#[test]
fn a_dry_run_with_no_tenant_shows_the_create_request() {
    with_rule(&fixture("rule-rapid7-complete-1.0.yaml"), |cx, rule| {
        let shown = compiler::request(cx, PlatformId::Rapid7, rule, None).unwrap();
        assert_eq!(
            shown.get("url").and_then(Json::as_str),
            Some("https://<tenant:region>.api.insight.rapid7.com/idr/v1/rules/create")
        );
        assert_eq!(shown.get("body"), Some(&complete().body));
    });
}

#[test]
fn a_disablement_sends_off_and_no_priority() {
    let text =
        fixture("rule-rapid7-complete-1.0.yaml").replace("status: PRODUCTION", "status: DISABLED");
    let body = compiled(&text).body;
    assert_eq!(body.get("rule_action").and_then(Json::as_str), Some("OFF"));
    assert_eq!(body.get("priority_level"), None);
    assert_eq!(
        keys(&body),
        [
            "name",
            "description",
            "rule_action",
            "recommendation",
            "techniques",
            "match_value",
            "threshold"
        ]
    );
}

#[test]
fn a_rule_that_is_already_what_it_compiles_to_has_no_events() {
    let complete = complete();
    let mut same = remote();
    for field in rapid7::OWNED {
        same.owned
            .insert(field.into(), complete.body.get(field).cloned().unwrap());
    }
    same.techniques = vec!["T1110.003".to_owned()];
    assert!(rapid7::update_events(&complete, &same).is_empty());
    assert_eq!(EU.update(RRN, Vec::new()), None);
    same.owned.insert("rule_action".into(), "OFF".into());
    assert!(rapid7::disable_events(&same).is_empty());
}

fn events(complete: &Rapid7Rule, remote: &Remote) -> Vec<(String, String, Json, Json)> {
    let text = |event: &Json, key: &str| event.get(key).and_then(Json::as_str).unwrap().to_owned();
    let value = |event: &Json, key: &str| event.get(key).cloned().unwrap_or(Json::Null);
    rapid7::update_events(complete, remote)
        .iter()
        .map(|event| {
            (
                text(event, "type"),
                text(event, "field"),
                value(event, "old_value"),
                value(event, "new_value"),
            )
        })
        .collect()
}

/// A removed `recommendation` is set to `""`, a removed `threshold` to
/// `null`, and a priority that no longer applies is left as read.
#[test]
fn a_field_the_block_no_longer_sets_is_cleared_or_left() {
    let mut bare = complete();
    let mut same = remote();
    for field in rapid7::OWNED {
        same.owned
            .insert(field.into(), bare.body.get(field).cloned().unwrap());
    }
    same.techniques = vec!["T1110.003".to_owned()];
    let Json::Object(body) = &mut bare.body else {
        unreachable!()
    };
    for field in ["recommendation", "threshold", "priority_level"] {
        body.shift_remove(field);
    }
    let held = |field: &str| same.owned.get(field).cloned().unwrap();
    assert_eq!(
        events(&bare, &same),
        [
            (
                "SET".to_owned(),
                "recommendation".to_owned(),
                held("recommendation"),
                Json::from("")
            ),
            (
                "SET".to_owned(),
                "threshold".to_owned(),
                held("threshold"),
                Json::Null
            ),
        ]
    );
    same.owned.insert("recommendation".into(), "".into());
    same.owned.insert("threshold".into(), Json::Null);
    assert!(events(&bare, &same).is_empty());
}

/// Only the four compared keys of a threshold are read, an absent list as `[]`.
#[test]
fn a_threshold_is_read_by_its_four_keys() {
    let read = rapid7::read(
        &Json::parse(
            r#"{"rrn": "r", "rule": {"condition": {"type": "LEQL", "value": "q"},
                "threshold": {"condition": "2..", "timespan": "5m", "group_by": null,
                    "dynamic_priority_levels": [], "added_by_rapid7": 1}}}"#,
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        read.owned.get("threshold"),
        Some(
            &Json::parse(
                r#"{"condition": "2..", "timespan": "5m", "group_by": [], "count_by": []}"#
            )
            .unwrap()
        )
    );
}

/// The parent of a sub-technique the body holds is never removed, and another
/// technique is.
#[test]
fn a_parent_of_a_sent_sub_technique_is_held() {
    let complete = complete();
    let mut read = remote();
    read.techniques = ["T1110", "T1110.003", "T1078"].map(str::to_owned).to_vec();
    let removed: Vec<_> = events(&complete, &read)
        .into_iter()
        .filter(|event| event.1 == "technique")
        .map(|event| (event.0, event.2))
        .collect();
    assert_eq!(removed, [("REMOVE".to_owned(), Json::from("T1078"))]);
}

#[test]
fn a_read_that_cannot_be_compared_is_unreadable() {
    let remote = golden("rule-rapid7-complete-1.0.remote.json").to_pretty(2);
    for (from, to) in [
        ("\"rrn\":", "\"was_rrn\":"),
        ("\"rule\":", "\"was_rule\":"),
        ("\"type\": \"LEQL\"", "\"type\": \"COMPOSITE\""),
        ("\"code\": \"T1110\"", "\"was_code\": \"T1110\""),
    ] {
        assert!(remote.contains(from), "{from}");
        let text = remote.replace(from, to);
        assert!(
            rapid7::read(&Json::parse(&text).unwrap()).is_err(),
            "{from}"
        );
    }
}

#[test]
fn sub_techniques_and_states_are_read() {
    let read = rapid7::read(
        &Json::parse(
            r#"{"rrn": "r", "state": {"value": "STOPPED", "reason": "EXCESSIVE_MATCHES"},
                "invalid": true,
                "rule": {"condition": {"type": "LEQL", "value": "q"},
                "techniques": [{"code": "T1", "sub_techniques": [{"code": "T1.1"}]}]}}"#,
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(read.techniques, ["T1", "T1.1"]);
    assert_eq!(read.state.as_deref(), Some("STOPPED"));
    assert_eq!(read.reason.as_deref(), Some("EXCESSIVE_MATCHES"));
    assert!(read.invalid && !read.obsolete);
    assert_eq!(read.owned.get("description"), Some(&Json::from("")));
}

/// Each invalid fixture of the specification fails `validate` with the code
/// its first line names.
#[test]
fn every_invalid_fixture_fails_with_its_code() {
    let mut seen = 0;
    for entry in std::fs::read_dir(fixtures().join("invalid")).unwrap() {
        let path = entry.unwrap().path();
        let text = std::fs::read_to_string(&path).unwrap();
        let code = text
            .lines()
            .next()
            .and_then(|line| line.strip_prefix("# "))
            .and_then(|line| line.split(':').next())
            .unwrap();
        let validation = workspace(&text).validate(&ValidateOptions {
            check: Some(Check::Schema),
            ..ValidateOptions::default()
        });
        let codes: Vec<String> = validation
            .report
            .issues
            .iter()
            .map(|issue| issue.code.clone())
            .collect();
        assert!(
            codes.iter().any(|found| found == code),
            "{path:?}: {codes:?}"
        );
        seen += 1;
    }
    assert_eq!(seen, 10);
}

const OBJECTIVE: &str = "name: Objective\nmetadata:\n  uuid: 00000000-0000-4000-8002-0000000000e9\n  \
    schema: objective::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  \
    tlp: clear\nobjective:\n  priority: High\n  type: Threat\n  mitre_attack: [T1078, T1110.003]\n";

/// The rule's techniques, then those it inherits through `detection_model`,
/// each once.
#[test]
fn the_detection_models_techniques_are_sent_too() {
    let text = format!(
        "{}detection_model: 00000000-0000-4000-8002-0000000000e9\n",
        fixture("rule-rapid7-complete-1.0.yaml")
    );
    let uuid = text
        .lines()
        .find_map(|line| line.trim().strip_prefix("uuid: "))
        .unwrap();
    let workspace = workspace_with(&text, &[("/ws/objects/objectives/o.yaml", OBJECTIVE)]);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", uuid).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let body = rapid7::compile(&cx, &rule).unwrap().body;
    assert_eq!(
        body.get("techniques"),
        Some(&Json::parse(r#"["T1110.003", "T1078"]"#).unwrap())
    );
}

#[test]
fn a_threshold_read_with_no_condition_and_no_window_is_no_threshold() {
    for threshold in [
        r#"{}"#,
        r#"{"condition": null, "timespan": null, "group_by": [], "count_by": []}"#,
        r#"{"dynamic_priority_levels": []}"#,
    ] {
        let resource = Json::parse(&format!(
            r#"{{"rrn": "{RRN}", "rule": {{"condition": {{"type": "LEQL", "value": "q"}}, "threshold": {threshold}}}}}"#
        ))
        .unwrap();
        let read = rapid7::read(&resource).unwrap();
        assert_eq!(
            read.owned.get("threshold"),
            Some(&Json::Null),
            "{threshold}"
        );
    }
    // A rule without a threshold on both sides has nothing to set.
    let compiled = compiled(&fixture("rule-rapid7-minimal-1.0.yaml"));
    let mut remote = remote();
    remote.owned.insert("threshold".into(), Json::Null);
    let sets_threshold = rapid7::update_events(&compiled, &remote)
        .iter()
        .any(|event| event.get("field").and_then(Json::as_str) == Some("threshold"));
    assert!(!sets_threshold);
}

#[test]
fn a_severity_derives_info_only_as_informational_or_left_out() {
    let minimal = fixture("rule-rapid7-minimal-1.0.yaml");
    let level = |severity: &str| {
        compiled(&minimal.replace("alert_severity: High", severity))
            .body
            .get("priority_level")
            .cloned()
    };
    // No severity is `INFO`, the rule's default (rapid7-1.0, Priority).
    assert_eq!(level("procedure: none"), Some("INFO".into()));
    assert_eq!(level("alert_severity: Low"), Some("LOW".into()));
    // One Rapid7 has no priority for is refused, never sent as `INFO`.
    let unknown = minimal.replace("alert_severity: High", "alert_severity: Urgent");
    let error = with_rule(&unknown, |cx, rule| rapid7::compile(cx, rule).unwrap_err());
    assert!(error.to_string().contains("Urgent"), "{error}");
}
