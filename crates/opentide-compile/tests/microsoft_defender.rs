//! The Microsoft Defender compiler on the specification's fixtures
//! (`tests/fixtures/microsoft_defender`, microsoft-defender-1.0): the create,
//! update and disable requests of `microsoft-defender.yaml` and the create
//! request of the complete block equal the `.api.json` goldens byte for
//! byte, pretty-printed as the specification writes them; and the tactics
//! are derived from the techniques through the `att&ck` vocabulary.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace and fixture here opens"
)]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::microsoft_defender::{self, ENDPOINT, create_body, rule_id, rule_url};
use opentide_compile::{Json, Owned, Rule};
use opentide_schema::objects::platform::microsoft_defender::{ACTIONS, ENTITY_KINDS, Kind};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/microsoft_defender")
}

fn fixture(name: &str) -> String {
    std::fs::read_to_string(fixtures().join(name)).unwrap()
}

fn workspace(files: &[(&str, &str)]) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.create_dir("/ws/objects/objectives");
    for (path, text) in files {
        fs.write(format!("/ws/objects/{path}"), (*text).to_owned());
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

fn uuid_of(text: &str) -> String {
    text.lines()
        .find_map(|line| line.trim().strip_prefix("uuid: "))
        .unwrap()
        .to_owned()
}

/// `{"method", "url", "body"}`, as the goldens are written: two-space
/// pretty JSON and one final newline.
fn request(method: &str, url: &str, body: Json) -> String {
    let mut object = opentide_compile::json::Object::new();
    object.insert("method".into(), method.into());
    object.insert("url".into(), url.into());
    object.insert("body".into(), body);
    format!("{}\n", Json::Object(object).to_pretty(2))
}

/// The update body of the rule `text` (one of `files`) for `tenant`, its
/// warnings, and its Defender id.
fn compiled(
    text: &str,
    files: &[(&str, &str)],
    tenant: &str,
) -> (Json, Vec<(&'static str, String)>, String) {
    let mut all = vec![("rules/r.yaml", text)];
    all.extend_from_slice(files);
    let workspace = workspace(&all);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", &uuid_of(text)).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let (body, warnings) = microsoft_defender::body_with_warnings(&cx, &rule, tenant).unwrap();
    (body, warnings, rule_id(&rule))
}

/// The create body of the rule `text` (no `id`) for `tenant`.
fn created(text: &str, tenant: &str) -> Json {
    let all = vec![("rules/r.yaml", text)];
    let workspace = workspace(&all);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", &uuid_of(text)).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    microsoft_defender::create_shape(&cx, &rule, tenant).unwrap()
}

#[test]
fn the_create_update_and_disable_requests_are_the_goldens() {
    let text = fixture("microsoft-defender.yaml");
    let (body, warnings, id) = compiled(&text, &[], "contoso");
    assert!(warnings.is_empty(), "{warnings:?}");
    assert_eq!(
        request(
            "POST",
            ENDPOINT,
            create_body(&id, &created(&text, "contoso"))
        ),
        fixture("rule-microsoft-defender.create.api.json")
    );
    assert_eq!(
        request("PATCH", &rule_url(&id), body),
        fixture("rule-microsoft-defender.update.api.json")
    );
    // The same rule under a DISABLEMENT status (`DISABLED`).
    let disabled = text.replace("    status: STAGING\n", "    status: DISABLED\n");
    assert_ne!(disabled, text);
    let (body, _, id) = compiled(&disabled, &[], "contoso");
    assert_eq!(
        request("PATCH", &rule_url(&id), body),
        fixture("rule-microsoft-defender.disable.api.json")
    );
}

#[test]
fn the_complete_blocks_create_request_is_the_golden() {
    // Deployed to contoso: the exclusion scoped to fabrikam is left out.
    let text = fixture("microsoft-defender-complete.yaml");
    let (_, warnings, id) = compiled(&text, &[], "contoso");
    assert!(warnings.is_empty(), "{warnings:?}");
    assert_eq!(
        request(
            "POST",
            ENDPOINT,
            create_body(&id, &created(&text, "contoso"))
        ),
        fixture("rule-microsoft-defender-complete.create.api.json")
    );
}

/// A block with no `alert.grouping` and no `incident` sends Graph's
/// defaults for both, so an update resets what the YAML no longer sets
/// (#1891, the specification's minimal golden).
#[test]
fn the_minimal_blocks_update_request_is_the_golden() {
    let text = fixture("microsoft-defender-minimal.yaml");
    let (body, warnings, id) = compiled(&text, &[], "contoso");
    assert!(warnings.is_empty(), "{warnings:?}");
    assert_eq!(
        request("PATCH", &rule_url(&id), body),
        fixture("rule-microsoft-defender-minimal.update.api.json")
    );
}

#[test]
fn a_tenants_exclusion_is_appended_to_the_query() {
    let text = fixture("microsoft-defender-complete.yaml");
    let (body, _, _) = compiled(&text, &[], "fabrikam");
    let query = body
        .get("queryCondition")
        .and_then(|condition| condition.get("queryText"))
        .and_then(Json::as_str)
        .unwrap();
    assert!(query.contains("DeviceName != BuildAgent"), "{query}");
    assert!(query.starts_with("let BuildAgent"), "{query}");
}

const MINIMAL: &str = "name: Minimal\nmetadata:\n  uuid: 00000000-0000-4000-8003-0000000000e9\n  \
    schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  \
    tlp: clear\ndescription: A rule.\n{model}configurations:\n  microsoft_defender:\n    \
    status: STAGING\n    query: DeviceProcessEvents | take 1\n    schedule:\n      \
    frequency: NRT\n{alert}";

fn minimal(model: &str, alert: &str) -> String {
    MINIMAL.replace("{model}", model).replace("{alert}", alert)
}

#[test]
fn an_update_sends_every_unset_key_as_its_default_and_a_create_omits_it() {
    // Written upper case, the id is `opentide-` and the lowercase canonical
    // uuid (#1886).
    let upper = minimal("", "").replace("0000000000e9\n  schema", "0000000000E9\n  schema");
    let (body, warnings, id) = compiled(&upper, &[], "contoso");
    assert!(warnings.is_empty(), "{warnings:?}");
    assert_eq!(id, "opentide-00000000-0000-4000-8003-0000000000e9");
    assert_eq!(
        body.to_compact(),
        r#"{"displayName":"Minimal","description":"A rule.","status":"enabled","queryCondition":{"queryText":"DeviceProcessEvents | take 1"},"schedule":{"frequency":"PT0S"},"detectionAction":{"alertTemplate":{"title":"Minimal","description":"A rule.","severity":"medium","recommendedActions":"","entityMappings":EMPTY_KINDS,"customDetails":{},"eventGroupingKind":"alertPerEvent"},"automatedActions":EMPTY_ACTIONS,"organizationalScope":{"deviceGroups":[]},"incidentConfiguration":{"isExcludedFromIncidentCorrelation":false}}}"#
        .replace("EMPTY_KINDS", &empty_kinds(&ENTITY_KINDS))
        .replace("EMPTY_ACTIONS", &empty_kinds(&ACTIONS))
    );
    // The create omits all of them, as before.
    assert_eq!(
        create_body(&id, &created(&upper, "contoso")).to_compact(),
        r#"{"id":"opentide-00000000-0000-4000-8003-0000000000e9","displayName":"Minimal","description":"A rule.","status":"enabled","queryCondition":{"queryText":"DeviceProcessEvents | take 1"},"schedule":{"frequency":"PT0S"},"detectionAction":{"alertTemplate":{"title":"Minimal","description":"A rule.","severity":"medium","eventGroupingKind":"alertPerEvent"},"incidentConfiguration":{"isExcludedFromIncidentCorrelation":false}}}"#
    );
}

/// `{"kind":[],...}` for every kind of `table`, in its order.
fn empty_kinds(table: &[Kind]) -> String {
    let kinds: Vec<String> = table
        .iter()
        .map(|kind| format!("\"{}\":[]", kind.graph))
        .collect();
    format!("{{{}}}", kinds.join(","))
}

/// The update body and the create body of `text`'s rule for `contoso`.
fn both(text: &str) -> (Json, Json) {
    let (body, warnings, id) = compiled(text, &[], "contoso");
    assert!(warnings.is_empty(), "{warnings:?}");
    (body, create_body(&id, &created(text, "contoso")))
}

/// The compact JSON at `path` of `body`, `None` when a key is missing.
fn at(body: &Json, path: &[&str]) -> Option<String> {
    let mut value = body;
    for key in path {
        value = value.get(key)?;
    }
    Some(value.to_compact())
}

/// #1891, `schedule.lookback`: unset, an update sends the lookback Defender
/// applies to the frequency; a create omits it; one the block sets goes to both.
#[test]
fn a_removed_lookback_is_sent_as_the_one_defender_applies_on_update_only() {
    for (frequency, lookback) in [
        ("1H", "PT4H"),
        ("3H", "PT12H"),
        ("12H", "PT48H"),
        ("24H", "PT720H"),
        ("1D", "PT720H"),
    ] {
        let text = minimal("", "").replace("frequency: NRT", &format!("frequency: {frequency}"));
        let (update, create) = both(&text);
        assert_eq!(
            at(&update, &["schedule", "lookback"]),
            Some(format!("\"{lookback}\"")),
            "{frequency}"
        );
        assert_eq!(at(&create, &["schedule", "lookback"]), None, "{frequency}");
    }
    // No lookback is documented for NRT (it takes none) or a custom frequency.
    for frequency in ["NRT", "5H"] {
        let text = minimal("", "").replace("frequency: NRT", &format!("frequency: {frequency}"));
        let (update, create) = both(&text);
        assert_eq!(at(&update, &["schedule", "lookback"]), None, "{frequency}");
        assert_eq!(at(&create, &["schedule", "lookback"]), None, "{frequency}");
    }
    // A lookback the block sets is sent on both.
    let text = minimal("", "").replace("frequency: NRT", "frequency: 1H\n      lookback: 8H");
    let (update, create) = both(&text);
    assert_eq!(
        at(&update, &["schedule", "lookback"]),
        Some(r#""PT8H""#.into())
    );
    assert_eq!(
        at(&create, &["schedule", "lookback"]),
        Some(r#""PT8H""#.into())
    );
}

/// #1891: a rule on Microsoft Sentinel data sets its own lookback, so a
/// removed one is not pinned to the Defender XDR value: the update omits it.
#[test]
fn a_sentinel_only_rule_gets_no_default_lookback() {
    for query in [
        "SecurityEvent | take 1",
        // A `let` alias named like an XDR table over a Sentinel table.
        "let DeviceEvents = SecurityEvent; DeviceEvents | take 1",
        // `IdentityInfo` is a Sentinel table too.
        "IdentityInfo | take 1",
    ] {
        let text = minimal("", "")
            .replace("frequency: NRT", "frequency: 1H")
            .replace("DeviceProcessEvents | take 1", query);
        assert_ne!(text, minimal("", ""), "{query}");
        let (update, create) = both(&text);
        assert_eq!(at(&update, &["schedule", "lookback"]), None, "{query}");
        assert_eq!(at(&create, &["schedule", "lookback"]), None, "{query}");
    }
    // One the block sets goes to both, whatever the query reads.
    let text = minimal("", "")
        .replace("frequency: NRT", "frequency: 1H\n      lookback: 8H")
        .replace("DeviceProcessEvents | take 1", "SecurityEvent | take 1");
    let (update, create) = both(&text);
    assert_eq!(
        at(&update, &["schedule", "lookback"]),
        Some(r#""PT8H""#.into())
    );
    assert_eq!(
        at(&create, &["schedule", "lookback"]),
        Some(r#""PT8H""#.into())
    );
}

/// #1891, `alert.custom_details`: unset, an update sends `{}`.
#[test]
fn removed_custom_details_are_sent_empty_on_update_only() {
    let (update, create) = both(&minimal("", ""));
    let path = ["detectionAction", "alertTemplate", "customDetails"];
    assert_eq!(at(&update, &path), Some("{}".into()));
    assert_eq!(at(&create, &path), None);
    let set = minimal(
        "",
        "    alert:\n      custom_details:\n        Name: DeviceName\n",
    );
    let (update, create) = both(&set);
    assert_eq!(at(&update, &path), Some(r#"{"Name":"DeviceName"}"#.into()));
    assert_eq!(at(&create, &path), Some(r#"{"Name":"DeviceName"}"#.into()));
}

/// RFC 0024 §11.2 item 2, `alert.recommendation`: unset, an update sends `""`
/// (Graph keeps a property the body leaves out), a create omits it.
#[test]
fn a_removed_recommendation_is_sent_empty_on_update_only() {
    let (update, create) = both(&minimal("", ""));
    let path = ["detectionAction", "alertTemplate", "recommendedActions"];
    assert_eq!(at(&update, &path), Some(r#""""#.into()));
    assert_eq!(at(&create, &path), None);
    let set = minimal(
        "",
        "    alert:\n      recommendation: Isolate the device.\n",
    );
    let (update, create) = both(&set);
    assert_eq!(at(&update, &path), Some(r#""Isolate the device.""#.into()));
    assert_eq!(at(&create, &path), Some(r#""Isolate the device.""#.into()));
    // Written empty, it is unset.
    let blank = minimal("", "    alert:\n      recommendation: \"\"\n");
    let (update, create) = both(&blank);
    assert_eq!(at(&update, &path), Some(r#""""#.into()));
    assert_eq!(at(&create, &path), None);
}

/// #1891, entity mappings: an update clears every kind the block does not
/// set; a create has only the kinds it sets.
#[test]
fn removed_entity_mappings_are_sent_empty_on_update_only() {
    let path = ["detectionAction", "alertTemplate", "entityMappings"];
    let (update, create) = both(&minimal("", ""));
    assert_eq!(at(&update, &path), Some(empty_kinds(&ENTITY_KINDS)));
    assert_eq!(at(&create, &path), None);
    let set = minimal("", "    entities:\n      files:\n        - sha1: SHA1\n");
    let (update, create) = both(&set);
    let files =
        empty_kinds(&ENTITY_KINDS).replace(r#""files":[]"#, r#""files":[{"sha1Column":"SHA1"}]"#);
    assert_eq!(at(&update, &path), Some(files));
    assert_eq!(
        at(&create, &path),
        Some(r#"{"files":[{"sha1Column":"SHA1"}]}"#.into())
    );
}

/// #1891, automated actions: the same as the entity mappings.
#[test]
fn removed_automated_actions_are_sent_empty_on_update_only() {
    let path = ["detectionAction", "automatedActions"];
    let (update, create) = both(&minimal("", ""));
    assert_eq!(at(&update, &path), Some(empty_kinds(&ACTIONS)));
    assert_eq!(at(&create, &path), None);
    let set = minimal(
        "",
        "    actions:\n      run_antivirus_scans:\n        - device_id: DeviceId\n",
    );
    let (update, create) = both(&set);
    let update = at(&update, &path).unwrap();
    assert!(
        update.contains(r#""runAntivirusScans":[{"deviceIdColumn":"DeviceId"}]"#),
        "{update}"
    );
    assert!(update.contains(r#""isolateDevices":[]"#), "{update}");
    assert_eq!(
        at(&create, &path),
        Some(r#"{"runAntivirusScans":[{"deviceIdColumn":"DeviceId"}]}"#.into())
    );
}

/// #1891, `scope.device_groups`: unset, an update sends an empty
/// `deviceGroups`, which Graph reads as every device.
#[test]
fn removed_device_groups_are_sent_empty_on_update_only() {
    let path = ["detectionAction", "organizationalScope"];
    let (update, create) = both(&minimal("", ""));
    assert_eq!(at(&update, &path), Some(r#"{"deviceGroups":[]}"#.into()));
    assert_eq!(at(&create, &path), None);
    let set = minimal("", "    scope:\n      device_groups: [Servers]\n");
    let (update, create) = both(&set);
    assert_eq!(
        at(&update, &path),
        Some(r#"{"deviceGroups":["Servers"]}"#.into())
    );
    assert_eq!(
        at(&create, &path),
        Some(r#"{"deviceGroups":["Servers"]}"#.into())
    );
}

/// The alert's `eventGroupingKind` and the rule's incident correlation
/// setting of the minimal rule with `alert` and `model` appended.
fn graph_defaults(model: &str, alert: &str, extra: &str) -> (Option<String>, Option<String>) {
    let text = format!("{}{extra}", minimal(model, alert));
    let (body, _, _) = compiled(&text, &[], "contoso");
    let action = body.get("detectionAction").unwrap();
    let grouping = action
        .get("alertTemplate")
        .and_then(|template| template.get("eventGroupingKind"))
        .map(Json::to_compact);
    let incident = action.get("incidentConfiguration").map(Json::to_compact);
    (grouping, incident)
}

#[test]
fn a_removed_grouping_and_incident_are_sent_as_graphs_defaults() {
    // #1891: Graph's update keeps what the body leaves out, so a rule that
    // had `single_alert` and an exclusion, and no longer says so, must send
    // the defaults or the tenant keeps the old values.
    let set = graph_defaults(
        "",
        "    alert:\n      grouping: single_alert\n",
        "    incident:\n      exclude_from_correlation: true\n",
    );
    assert_eq!(
        set,
        (
            Some(r#""singleAlert""#.into()),
            Some(r#"{"isExcludedFromIncidentCorrelation":true}"#.into())
        )
    );
    let removed = graph_defaults("", "", "");
    assert_eq!(
        removed,
        (
            Some(r#""alertPerEvent""#.into()),
            Some(r#"{"isExcludedFromIncidentCorrelation":false}"#.into())
        )
    );
    // Written as the default, or as `false`, it is the same body.
    let written = graph_defaults(
        "",
        "    alert:\n      grouping: alert_per_event\n",
        "    incident:\n      exclude_from_correlation: false\n",
    );
    assert_eq!(written, removed);
}

/// The error of compiling `text`'s rule for `contoso`.
fn refused(text: &str) -> opentide_compile::CompileError {
    let workspace = workspace(&[("rules/r.yaml", text)]);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", &uuid_of(text)).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    microsoft_defender::body_with_warnings(&cx, &rule, "contoso").unwrap_err()
}

/// #1951: the block is read by `MicrosoftDefenderConfig`, the model
/// `validate` checks it with. A block whose shape the model refuses fails
/// with `compile_failed` at the field the rule got wrong, where it used to
/// fail without the field (a `schedule` that is missing, a `grouping`
/// outside the two) or deploy with the value dropped (an unknown key, an
/// `incident` that is not a flag).
#[test]
fn a_block_the_model_refuses_fails_at_its_field() {
    for (alert, extra, field, reason) in [
        ("", "    surprise: 1\n", "surprise", "unknown field"),
        (
            "    alert:\n      grouping: merged\n",
            "",
            "alert.grouping",
            "expected",
        ),
        (
            "",
            "    incident:\n      exclude_from_correlation: 'yes'\n",
            "incident.exclude_from_correlation",
            "expected a boolean",
        ),
        (
            "    alert:\n      techniques: T1059\n",
            "",
            "alert.techniques",
            "expected a list",
        ),
    ] {
        let text = format!("{}{extra}", minimal("", alert));
        let error = refused(&text);
        let at: Vec<&str> = ["configurations", "microsoft_defender"]
            .into_iter()
            .chain(field.split('.'))
            .collect();
        assert_eq!(
            error.code,
            opentide_compile::CompileCode::Failed,
            "{field}: {error}"
        );
        assert_eq!(error.field, at, "{field}: {error}");
        assert!(
            error.reason.contains(&format!(
                "configurations.microsoft_defender.{field}: {reason}"
            )),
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
    // No schedule: the model says so, where the compile used to read an empty
    // frequency and fail with "schedule.frequency "" is not a duration".
    let text = minimal("", "").replace("    schedule:\n      frequency: NRT\n", "");
    let error = refused(&text);
    assert_eq!(
        error.field,
        ["configurations", "microsoft_defender", "schedule"]
    );
    assert!(
        error
            .reason
            .contains("configurations.microsoft_defender.schedule: missing required field"),
        "{error}"
    );
}

#[test]
fn durations_are_iso_8601() {
    for (written, sent) in [
        ("1H", "PT1H"),
        ("24H", "PT24H"),
        ("1D", "P1D"),
        ("NRT", "PT0S"),
    ] {
        let text = minimal("", "").replace("frequency: NRT", &format!("frequency: {written}"));
        let (body, _, _) = compiled(&text, &[], "contoso");
        let schedule = body.get("schedule").unwrap();
        assert_eq!(
            schedule.get("frequency").unwrap().to_compact(),
            format!(r#""{sent}""#)
        );
    }
}

#[test]
fn critical_is_sent_as_high_and_the_responses_severity_is_the_default() {
    let text = minimal("response:\n  alert_severity: Critical\n", "");
    let (body, _, _) = compiled(&text, &[], "contoso");
    let severity = body
        .get("detectionAction")
        .and_then(|action| action.get("alertTemplate"))
        .and_then(|template| template.get("severity"))
        .and_then(Json::as_str);
    assert_eq!(severity, Some("high"));
}

const OBJECTIVE: &str = "name: Objective\nmetadata:\n  uuid: 00000000-0000-4000-8002-0000000000e9\n  \
    schema: objective::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  \
    tlp: clear\nobjective:\n  priority: High\n  type: Threat\n  mitre_attack: [{ids}]\n";

fn template_tactics(body: &Json) -> Option<String> {
    body.get("detectionAction")
        .and_then(|action| action.get("alertTemplate"))
        .and_then(|template| template.get("tactics"))
        .map(Json::to_compact)
}

#[test]
fn the_objectives_techniques_are_used_when_the_block_sets_none() {
    let objective = OBJECTIVE.replace("{ids}", "T1059.001");
    let text = minimal(
        "detection_model: 00000000-0000-4000-8002-0000000000e9\n",
        "",
    );
    let (body, warnings, _) = compiled(&text, &[("objectives/o.yaml", &objective)], "contoso");
    assert!(warnings.is_empty(), "{warnings:?}");
    assert_eq!(
        template_tactics(&body).as_deref(),
        Some(
            r#"[{"tactic":"Execution","techniques":[{"technique":"T1059","subTechniques":["T1059.001"]}]}]"#
        )
    );
    // The block's own list wins; the two are never merged.
    let own = minimal(
        "detection_model: 00000000-0000-4000-8002-0000000000e9\n",
        "    alert:\n      techniques: [T1071]\n",
    );
    let (body, _, _) = compiled(&own, &[("objectives/o.yaml", &objective)], "contoso");
    assert_eq!(
        template_tactics(&body).as_deref(),
        Some(r#"[{"tactic":"CommandAndControl","techniques":[{"technique":"T1071"}]}]"#)
    );
}

#[test]
fn unknown_and_non_enterprise_techniques_are_left_out_with_a_warning() {
    let text = minimal("", "    alert:\n      techniques: [T9999, T0800]\n");
    let (body, warnings, _) = compiled(&text, &[], "contoso");
    assert_eq!(
        template_tactics(&body),
        None,
        "no technique left: no tactics"
    );
    assert_eq!(warnings.len(), 2, "{warnings:?}");
    assert!(warnings[0].1.contains("T9999"), "{warnings:?}");
    assert!(warnings[1].1.contains("T0800"), "{warnings:?}");
}

#[test]
fn a_parent_and_its_sub_technique_share_one_entry() {
    let text = minimal(
        "",
        "    alert:\n      techniques: [T1059.003, T1059, T1059.001]\n",
    );
    let (body, _, _) = compiled(&text, &[], "contoso");
    assert_eq!(
        template_tactics(&body).as_deref(),
        Some(
            r#"[{"tactic":"Execution","techniques":[{"technique":"T1059","subTechniques":["T1059.001","T1059.003"]}]}]"#
        )
    );
}

#[test]
fn a_dry_run_shows_the_first_call() {
    let workspace = |text: &str| workspace(&[("rules/r.yaml", text)]);
    for (status, method) in [
        ("STAGING", Some("PATCH")),
        ("DISABLED", Some("PATCH")),
        ("REMOVED", Some("DELETE")),
        ("DESIGN", None),
    ] {
        let text = minimal("", "").replace("status: STAGING", &format!("status: {status}"));
        let workspace = workspace(&text);
        let owned = Owned::new(
            &Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap();
        let index = workspace.index().clone();
        let cx = owned.context(&index);
        let object = index.get("rule", &uuid_of(&text)).unwrap();
        let rule = Rule::new(object.root().unwrap(), None);
        let writes = microsoft_defender::compile(&cx, &rule, "contoso").unwrap();
        assert_eq!(writes.first().map(|write| write.method), method, "{status}");
        if let Some(write) = writes.first() {
            // #1886: the uuid begins with a digit, which Graph refuses as an
            // id; the request names `opentide-<uuid>`.
            assert_eq!(
                write.url,
                rule_url("opentide-00000000-0000-4000-8003-0000000000e9")
            );
            assert!(
                write
                    .url
                    .ends_with("/detectionRules/opentide-00000000-0000-4000-8003-0000000000e9"),
                "{}",
                write.url
            );
        }
    }
}

#[test]
fn the_graph_status_is_enabled_unless_the_status_is_a_disablement() {
    for (status, graph) in [
        ("STAGING", "enabled"),
        ("DISABLED", "disabled"),
        ("REMOVED", "enabled"),
    ] {
        let text = minimal("", "").replace("status: STAGING", &format!("status: {status}"));
        let workspace = workspace(&[("rules/r.yaml", &text)]);
        let owned = Owned::new(
            &Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap();
        let index = workspace.index().clone();
        let cx = owned.context(&index);
        let object = index.get("rule", &uuid_of(&text)).unwrap();
        let rule = Rule::new(object.root().unwrap(), None);
        let block = rule.block("microsoft_defender").unwrap();
        assert_eq!(
            microsoft_defender::status(&cx, block).unwrap(),
            graph,
            "{status}"
        );
    }
}
