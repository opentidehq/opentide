//! Drift's write-back toward the repository: the plan over the tide corpus
//! workspace, byte for byte, the object versions, the validate gate and the
//! compare-and-swap write.
#![expect(
    clippy::unwrap_used,
    clippy::string_slice,
    reason = "test helpers: the corpus reads, every workspace here opens, and the fixtures' text is ASCII"
)]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::Json;
use opentide_compile::write_back::{
    Finding, GateOptions, Kind, Options, State, apply, apply_to_copy, compiles_exclusions,
    expressible, plan,
};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::{FileSystem, MemoryFs, Options as WsOptions, RootOptions, Workspace};

const SENTINEL: &str = "/ws/objects/rules/rule-0001-sentinel-kql.yaml";
const SENTINEL_UUID: &str = "00000000-0000-4000-8003-000000000001";
const CROWDSTRIKE: &str = "/ws/objects/rules/rule-0006-crowdstrike-deploy-only.yaml";
const CROWDSTRIKE_UUID: &str = "00000000-0000-4000-8003-000000000006";
const SPLUNK: &str = "/ws/objects/rules/rule-0003-splunk-spl.yaml";
const ELASTIC_UUID: &str = "00000000-0000-4000-8003-000000000009";
const SPLUNK_UUID: &str = "00000000-0000-4000-8003-000000000003";
const SYSDIG_FILE: &str = "/ws/.opentide/configurations/platforms/sysdig.toml";
const SYSDIG_UUID: &str = "00000000-0000-4000-8003-0000005d1a90";

fn files(dir: &Path, prefix: &Path, out: &mut Vec<(PathBuf, String)>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let relative = prefix.join(path.file_name().unwrap());
        if path.is_dir() {
            files(&path, &relative, out);
        } else {
            out.push((relative, std::fs::read_to_string(&path).unwrap()));
        }
    }
}

/// The tide corpus under `/ws`, with each of `edits` (path, text to find
/// once, replacement) applied and each of `extra` (path, text) added.
fn workspace_with(
    edits: &[(&str, &str, &str)],
    extra: &[(&str, &str)],
) -> (Workspace, Arc<MemoryFs>) {
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/tide_corpus/current");
    let fs = Arc::new(MemoryFs::new());
    for top in [
        ".opentide/configurations",
        "objects/threats",
        "objects/objectives",
        "objects/rules",
    ] {
        let mut found = Vec::new();
        files(&source.join(top), Path::new(""), &mut found);
        let base = Path::new("/ws").join(top);
        fs.create_dir(&base);
        for (relative, mut text) in found {
            let path = base.join(relative);
            for (file, find, replace) in edits {
                if path == Path::new(file) {
                    assert_eq!(text.matches(find).count(), 1, "{find:?} in {file}");
                    text = text.replace(find, replace);
                }
            }
            fs.write(&path, text);
        }
    }
    for (path, text) in extra {
        fs.write(Path::new(path), (*text).to_owned());
    }
    let workspace = Workspace::open(
        Arc::clone(&fs) as Arc<dyn FileSystem>,
        WsOptions {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    (workspace, fs)
}

fn workspace() -> (Workspace, Arc<MemoryFs>) {
    workspace_with(&[], &[])
}

/// The proof that `write_back` passed the gate.
fn proof(
    ws: &Workspace,
    write_back: &opentide_compile::write_back::WriteBack,
) -> opentide_compile::write_back::Validated {
    apply_to_copy(write_back, ws, &GateOptions::default())
        .proof
        .unwrap()
}

fn text(path: &str) -> String {
    String::from_utf8(
        std::fs::read(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../..")
                .join(path),
        )
        .unwrap(),
    )
    .unwrap()
}

fn options() -> Options {
    Options {
        date: "2026-12-13".to_owned(),
        delete: false,
    }
}

fn json(text: &str) -> Json {
    Json::parse(text).unwrap()
}

fn rule(platform: &str, uuid: &str, state: State, held: Json, paths: &[&str]) -> Finding {
    Finding {
        kind: Kind::Rule,
        platform: platform.to_owned(),
        tenant: "prod".to_owned(),
        uuid: Some(uuid.to_owned()),
        key: Json::Null,
        state,
        held,
        paths: paths.iter().map(|path| (*path).to_owned()).collect(),
    }
}

fn sentinel(held: &str, paths: &[&str]) -> Finding {
    rule("sentinel", SENTINEL_UUID, State::Drifted, json(held), paths)
}

const CORPUS_SENTINEL: &str =
    "tests/fixtures/tide_corpus/current/objects/rules/rule-0001-sentinel-kql.yaml";

#[test]
fn a_sentinel_query_is_written_back_with_the_object_version_bumped() {
    let (ws, _) = workspace();
    let held = r#"{"properties":{"query":"SecurityEvent\n| where EventID == 4624\n| take 5\n"}}"#;
    let write_back = plan(&ws, &[sentinel(held, &["properties.query"])], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    assert_eq!(write_back.files().len(), 1);
    let file = &write_back.files()[0];
    assert_eq!(file.path, Path::new(SENTINEL));
    assert_eq!(file.object.as_deref(), Some(SENTINEL_UUID));
    assert_eq!(
        file.paths,
        [
            "configurations.sentinel.query",
            "metadata.modified",
            "metadata.version"
        ]
    );
    assert_eq!(file.findings, [0]);
    let before = text(CORPUS_SENTINEL);
    assert_eq!(file.before, before);
    let expected = before
        .replace(
            "EventID == 4688\n      | take 1",
            "EventID == 4624\n      | take 5",
        )
        .replace("version: 1\n", "version: 2\n")
        .replace("modified: 2026-01-02", "modified: 2026-12-13");
    assert_eq!(file.after, expected);
    assert_eq!(
        file.after,
        text("crates/opentide-compile/tests/fixtures/write_back/sentinel_query/after.yaml")
    );
}

#[test]
fn a_semantic_version_is_bumped_in_its_patch_part_and_a_quoted_date_keeps_its_quotes() {
    let (ws, _) = workspace_with(
        &[(
            SENTINEL,
            "version: 1\n  created: 2026-01-01\n  modified: 2026-01-02",
            "version: \"1.4.9\"\n  created: 2026-01-01\n  modified: \"2026-01-02\"",
        )],
        &[],
    );
    let held = r#"{"properties":{"query":"SecurityEvent | take 2"}}"#;
    let write_back = plan(&ws, &[sentinel(held, &["properties.query"])], &options());
    let after = &write_back.files()[0].after;
    assert!(after.contains("version: \"1.4.10\"\n"), "{after}");
    assert!(after.contains("modified: \"2026-12-13\"\n"), "{after}");
    // The query was a block scalar: it stays one.
    assert!(
        after.contains("query: |-\n      SecurityEvent | take 2\n"),
        "{after}"
    );
}

#[test]
fn an_object_whose_version_cannot_rise_is_not_written() {
    let (ws, _) = workspace_with(&[(SENTINEL, "version: 1\n", "version: \"v1\"\n")], &[]);
    let held = r#"{"properties":{"query":"SecurityEvent | take 2"}}"#;
    let write_back = plan(&ws, &[sentinel(held, &["properties.query"])], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible.len(), 1);
    assert_eq!(write_back.not_expressible[0].code, "edit_failed");
    assert!(
        write_back.not_expressible[0]
            .reason
            .contains("metadata.version")
    );
}

#[test]
fn a_field_opentide_does_not_send_is_not_expressible_and_the_rest_is_written() {
    let (ws, _) = workspace();
    let held = r#"{"properties":{"query":"SecurityEvent | take 2","queryFrequency":"PT2H","severity":"Critical"}}"#;
    let write_back = plan(
        &ws,
        &[sentinel(
            held,
            &[
                "properties.queryFrequency",
                "properties.query",
                "properties.severity",
            ],
        )],
        &options(),
    );
    let codes: Vec<(&str, Option<&str>)> = write_back
        .not_expressible
        .iter()
        .map(|entry| (entry.code, entry.field.as_deref()))
        .collect();
    assert_eq!(
        codes,
        [
            ("no_reverse_mapping", Some("properties.queryFrequency")),
            ("outside_schema", Some("properties.severity")),
        ]
    );
    assert_eq!(write_back.files().len(), 1);
    assert_eq!(
        write_back.files()[0].paths[0],
        "configurations.sentinel.query"
    );
}

#[test]
fn a_query_compiled_from_parts_is_never_written() {
    let (ws, _) = workspace_with(
        &[(
            SENTINEL,
            "    scheduling:\n",
            "    exclusions:\n      - name: noise\n        owner: soc\n        raw: \"| where x == 1\"\n        reason: noise\n    scheduling:\n",
        )],
        &[],
    );
    let held = r#"{"properties":{"query":"SecurityEvent | take 2"}}"#;
    let write_back = plan(&ws, &[sentinel(held, &["properties.query"])], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "compiled_from_parts");
}

#[test]
fn a_severity_is_written_to_the_shared_field_only_where_one_block_reads_it() {
    let (ws, _) = workspace();
    let held = r#"{"properties":{"severity":"Low"}}"#;
    let write_back = plan(&ws, &[sentinel(held, &["properties.severity"])], &options());
    assert_eq!(write_back.files()[0].paths[0], "response.alert_severity");
    assert!(
        write_back.files()[0]
            .after
            .contains("response:\n  alert_severity: Low\n")
    );
    // A rule with two blocks: the shared field feeds the other too.
    let (ws, _) = workspace_with(
        &[(
            SENTINEL,
            "configurations:\n",
            "configurations:\n  splunk:\n    enabled: true\n    name: S\n    status: STAGING\n    query: index=main\n    scheduling:\n      schedule:\n        cron: \"0 * * * *\"\n",
        )],
        &[],
    );
    let write_back = plan(&ws, &[sentinel(held, &["properties.severity"])], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "shared_field");
}

#[test]
fn a_severity_number_is_written_as_the_name_the_forward_table_maps_to_it() {
    let (ws, _) = with_tenant();
    let held = r#"{"severity":90}"#;
    let finding = rule(
        "crowdstrike",
        CROWDSTRIKE_UUID,
        State::Drifted,
        json(held),
        &["severity"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    assert_eq!(write_back.files()[0].path, Path::new(CROWDSTRIKE));
    assert!(
        write_back.files()[0]
            .after
            .contains("response:\n  alert_severity: Critical\n"),
        "{}",
        write_back.files()[0].after
    );
}

#[test]
fn a_splunk_search_is_written_back() {
    let (ws, _) = workspace();
    let held = r#"{"search":"index=main | head 5"}"#;
    let finding = rule(
        "splunk",
        SPLUNK_UUID,
        State::Drifted,
        json(held),
        &["search"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    let file = &write_back.files()[0];
    assert_eq!(file.path, Path::new(SPLUNK));
    assert!(
        file.after.contains("    query: index=main | head 5\n"),
        "{}",
        file.after
    );
    assert_eq!(
        file.after,
        text("crates/opentide-compile/tests/fixtures/write_back/splunk_search/after.yaml")
    );
}

#[test]
fn a_text_the_rule_does_not_compile_back_to_is_refused() {
    // A Splunk search is trimmed on the way out: a held text that differs
    // inside is written and compiles to itself, so it is kept; a field whose
    // forward mapping changes the text (here a Sentinel query with a tenant
    // exclusion) is the `compiled_from_parts` case above. This one: the held
    // body shape names no field the rule compiles.
    let (ws, _) = workspace();
    let held = r#"{"properties":{"query":"x"}}"#;
    let finding = rule(
        "splunk",
        SPLUNK_UUID,
        State::Drifted,
        json(held),
        &["properties.query"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "no_reverse_mapping");
    // The reason says why, and does not claim the field is the platform's
    // own: a field the block sets can have no 1:1 mapping too.
    let reason = &write_back.not_expressible[0].reason;
    assert!(
        reason.contains("only the fields with a 1:1 mapping"),
        "{reason}"
    );
    assert!(!reason.contains("platform's own"), "{reason}");
}

#[test]
fn only_drifted_rules_are_written_the_other_states_are_reported() {
    let (ws, _) = workspace();
    let findings = [
        rule("sentinel", SENTINEL_UUID, State::Lingering, Json::Null, &[]),
        rule(
            "sentinel",
            SENTINEL_UUID,
            State::NotDeployed,
            Json::Null,
            &[],
        ),
        rule("sentinel", SENTINEL_UUID, State::Missing, Json::Null, &[]),
    ];
    let write_back = plan(&ws, &findings, &options());
    assert!(write_back.files().is_empty());
    let codes: Vec<&str> = write_back.reported.iter().map(|entry| entry.code).collect();
    assert_eq!(codes, ["lingering", "not_deployed", "missing"]);
}

#[test]
fn a_drifted_rule_that_names_no_field_is_not_expressible() {
    let (ws, _) = workspace();
    let write_back = plan(&ws, &[sentinel("{}", &[])], &options());
    assert_eq!(write_back.not_expressible[0].code, "no_field_identified");
}

#[test]
fn two_findings_that_write_one_field_differently_write_neither_in_any_order() {
    let (ws, _) = workspace();
    let held = |query: &str| {
        sentinel(
            &format!(r#"{{"properties":{{"query":"{query} | take 1"}}}}"#),
            &["properties.query"],
        )
    };
    // The same value twice and another once: all three are contested.
    for order in [["A", "B", "A"], ["B", "A", "A"], ["A", "A", "B"]] {
        let findings: Vec<_> = order.iter().map(|q| held(q)).collect();
        let write_back = plan(&ws, &findings, &options());
        let mut refused: Vec<usize> = write_back
            .not_expressible
            .iter()
            .map(|n| n.finding)
            .collect();
        refused.sort_unstable();
        assert_eq!(refused, [0, 1, 2], "{order:?}");
        assert!(
            write_back
                .not_expressible
                .iter()
                .all(|n| n.code == "two_findings_one_field"),
            "{order:?}"
        );
        assert!(write_back.files().is_empty(), "{order:?}");
    }
    // Two findings with one value are still one edit.
    let write_back = plan(&ws, &[held("A"), held("A")], &options());
    assert!(write_back.not_expressible.is_empty());
    assert_eq!(write_back.files()[0].findings, [0, 1]);
}

#[test]
fn a_finding_in_two_contested_groups_has_one_entry_naming_both() {
    let (ws, _) = workspace();
    let both = |query: &str, severity: &str| {
        sentinel(
            &format!(r#"{{"properties":{{"query":"{query} | take 1","severity":"{severity}"}}}}"#),
            &["properties.query", "properties.severity"],
        )
    };
    let write_back = plan(
        &ws,
        &[both("A", "High"), both("B", "Low"), both("A", "High")],
        &options(),
    );
    let mut per_finding = [0usize; 3];
    for entry in &write_back.not_expressible {
        per_finding[entry.finding] += 1;
    }
    assert_eq!(per_finding, [1, 1, 1], "{:?}", write_back.not_expressible);
    let reason = &write_back.not_expressible[0].reason;
    assert!(
        reason.matches("different values").count() >= 2,
        "names every contested field: {reason}"
    );
}

#[test]
fn a_bad_date_writes_nothing() {
    let (ws, _) = workspace();
    let mut bad = options();
    bad.date = "13/12/2026".to_owned();
    let held = r#"{"properties":{"query":"x"}}"#;
    let write_back = plan(&ws, &[sentinel(held, &["properties.query"])], &bad);
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "bad_date");
}

// --- --delete -------------------------------------------------------------

const TWO_BLOCKS: &str = "\
name: Two Blocks

metadata:
  uuid: 00000000-0000-4000-8003-0000000000aa
  schema: rule::1.0
  version: 3
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear

description: |
  Two platforms.
status: STAGING
severity: High
techniques:
  - T1059
detection_model: 00000000-0000-4000-8002-000000000001

response:
  alert_severity: High

configurations:
  crowdstrike:
    # the CrowdStrike block
    enabled: true
    name: Two Blocks
    status: STAGING
    query: index=main
    details:
      trigger: verbose
      outcome: detection
    schedule:
      frequency: 1h
      lookback: 2h
  splunk:
    enabled: true
    name: Two Blocks
    status: STAGING
    query: index=main | head 1
    scheduling:
      schedule:
        cron: \"0 * * * *\"
";
const TWO_PATH: &str = "/ws/objects/rules/rule-00aa-two-blocks.yaml";
const TWO_UUID: &str = "00000000-0000-4000-8003-0000000000aa";
const CS_TENANT: &str = "\n[[tenants]]\nname = \"prod\"\n[tenants.setup]\nssl = true\ncustomer_id = \"ABCDEF-01\"\napi = \"US-1\"\n";
const CS_CONFIG: &str = "/ws/.opentide/configurations/platforms/crowdstrike.toml";

fn state(uuid: &str) -> String {
    format!(
        "{{\"schema\":\"deployment.state::1.0\",\"object_uuid\":\"{uuid}\",\"platforms\":{{\"crowdstrike\":{{\"prod\":\"cs-1\"}}}}}}"
    )
}

fn with_tenant() -> (Workspace, Arc<MemoryFs>) {
    let config = format!(
        "{}{CS_TENANT}",
        text(
            "tests/fixtures/tide_corpus/current/.opentide/configurations/platforms/crowdstrike.toml"
        )
    );
    let state_path = format!("/ws/.opentide/states/deployment/{TWO_UUID}.json");
    workspace_with(
        &[],
        &[
            (TWO_PATH, TWO_BLOCKS),
            (CS_CONFIG, &config),
            (&state_path, &state(TWO_UUID)),
        ],
    )
}

#[test]
fn a_missing_rule_loses_its_block_only_with_delete_and_a_recorded_object() {
    let (ws, _) = with_tenant();
    let missing = rule("crowdstrike", TWO_UUID, State::Missing, Json::Null, &[]);
    // Without the flag: reported.
    let write_back = plan(&ws, std::slice::from_ref(&missing), &options());
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.reported[0].code, "missing");
    // With it, and the state recording the object: the block goes, the rest
    // of the object stays, and the object's version rises.
    let mut delete = options();
    delete.delete = true;
    let write_back = plan(&ws, &[missing], &delete);
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    let file = &write_back.files()[0];
    let expected = TWO_BLOCKS
        .replace("version: 3\n", "version: 4\n")
        .replace("modified: 2026-01-02", "modified: 2026-12-13")
        .replace(
            &TWO_BLOCKS
                [TWO_BLOCKS.find("  crowdstrike:").unwrap()..TWO_BLOCKS.find("  splunk:").unwrap()],
            "",
        );
    assert_eq!(file.after, expected);
    assert_eq!(
        file.paths,
        [
            "configurations.crowdstrike",
            "metadata.modified",
            "metadata.version"
        ]
    );
}

#[test]
fn a_missing_rule_deployment_state_does_not_record_is_reported() {
    let (ws, _) = workspace_with(&[], &[(TWO_PATH, TWO_BLOCKS)]);
    let mut delete = options();
    delete.delete = true;
    let missing = rule("crowdstrike", TWO_UUID, State::Missing, Json::Null, &[]);
    let write_back = plan(&ws, &[missing], &delete);
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.reported[0].code, "not_recorded");
}

#[test]
fn a_block_that_is_the_rules_only_one_or_serves_several_tenants_is_not_removed() {
    let mut delete = options();
    delete.delete = true;
    // The only block of the rule.
    let (ws, _) = {
        let config = format!(
            "{}{CS_TENANT}",
            text(
                "tests/fixtures/tide_corpus/current/.opentide/configurations/platforms/crowdstrike.toml"
            )
        );
        let state_path = format!("/ws/.opentide/states/deployment/{CROWDSTRIKE_UUID}.json");
        workspace_with(
            &[],
            &[
                (CS_CONFIG, &config),
                (&state_path, &state(CROWDSTRIKE_UUID)),
            ],
        )
    };
    let missing = rule(
        "crowdstrike",
        CROWDSTRIKE_UUID,
        State::Missing,
        Json::Null,
        &[],
    );
    let write_back = plan(&ws, &[missing], &delete);
    assert_eq!(write_back.not_expressible[0].code, "only_block");
    // Two tenants.
    let config = format!(
        "{}{CS_TENANT}\n[[tenants]]\nname = \"other\"\n[tenants.setup]\nssl = true\ncustomer_id = \"ABCDEF-02\"\napi = \"US-1\"\n",
        text(
            "tests/fixtures/tide_corpus/current/.opentide/configurations/platforms/crowdstrike.toml"
        )
    );
    let state_path = format!("/ws/.opentide/states/deployment/{TWO_UUID}.json");
    let (ws, _) = workspace_with(
        &[],
        &[
            (TWO_PATH, TWO_BLOCKS),
            (CS_CONFIG, &config),
            (&state_path, &state(TWO_UUID)),
        ],
    );
    let missing = rule("crowdstrike", TWO_UUID, State::Missing, Json::Null, &[]);
    let write_back = plan(&ws, &[missing], &delete);
    assert_eq!(write_back.not_expressible[0].code, "shared_block");
}

// --- Sysdig ---------------------------------------------------------------

const SYSDIG_TOML: &str = "\
[platform]
enabled = true
name = \"Sysdig Secure\"

[[tenants]]
name = \"staging\"
strategies = [\"PREVIEW\"]
[tenants.setup]
ssl = true
url = \"https://eu1.app.sysdig.example\"
api_token = \"$SYSDIG_SECURE_API_TOKEN\"

[[tenants.setup.policies]]
id = 7
name = \"opentide managed detections\"   # label

[[tenants.setup.policies]]
id = 8

[[tenants]]
name = \"prod\"
[tenants.setup]
ssl = true
url = \"https://us2.app.sysdig.example\"
api_token = \"$SYSDIG_SECURE_API_TOKEN_PROD\"

[[tenants.setup.policies]]
id = 7

# Organisation macros.
[[macros]]
name = \"user_known_shells\"
condition = \"proc.name in (bash, sh)\"  # base
tenants = [\"staging\"]

[[macros]]
name = \"shared_macro\"
condition = \"a\"
tenants = [\"staging\", \"prod\"]

[[lists]]
name = \"corpus_list\"
items = [\"a\", \"b\"]
tenants = [\"staging\"]
";

fn sysdig_workspace() -> (Workspace, Arc<MemoryFs>) {
    workspace_with(&[], &[(SYSDIG_FILE, SYSDIG_TOML)])
}

/// `sysdig.toml` with the one tenant, `staging`: a block's `policies` serve
/// every tenant of the platform.
fn one_tenant() -> String {
    let from = SYSDIG_TOML.find("[[tenants]]\nname = \"prod\"").unwrap();
    let to = SYSDIG_TOML.find("# Organisation macros.").unwrap();
    format!("{}{}", &SYSDIG_TOML[..from], &SYSDIG_TOML[to..])
}

fn sysdig_finding(kind: Kind, key: &str, held: &str) -> Finding {
    Finding {
        kind,
        platform: "sysdig".to_owned(),
        tenant: "staging".to_owned(),
        uuid: (kind == Kind::SysdigPolicyMembership).then(|| SYSDIG_UUID.to_owned()),
        key: json(key),
        state: State::Drifted,
        held: json(held),
        paths: Vec::new(),
    }
}

#[test]
fn a_falco_macro_and_list_are_written_to_the_entry_for_the_tenant_and_no_object_changes() {
    let (ws, _) = sysdig_workspace();
    let macro_ = sysdig_finding(
        Kind::SysdigFalcoDefinition,
        r#"{"kind":"macro","name":"user_known_shells","append":false}"#,
        r#"{"condition":"proc.name in (bash, sh, zsh)"}"#,
    );
    let list = sysdig_finding(
        Kind::SysdigFalcoDefinition,
        r#"{"kind":"list","name":"corpus_list","append":false}"#,
        r#"{"items":["a","b","c"]}"#,
    );
    let write_back = plan(&ws, &[macro_, list], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    assert_eq!(write_back.files().len(), 1);
    let file = &write_back.files()[0];
    assert_eq!(file.path, Path::new(SYSDIG_FILE));
    assert_eq!(file.object, None, "a configuration file is no object");
    assert_eq!(file.paths, ["macros[0].condition", "lists[0].items"]);
    let expected = SYSDIG_TOML
        .replace(
            "proc.name in (bash, sh)\"  # base",
            "proc.name in (bash, sh, zsh)\"  # base",
        )
        .replace("items = [\"a\", \"b\"]", "items = [\"a\", \"b\", \"c\"]");
    assert_eq!(file.after, expected);
}

#[test]
fn an_entry_shared_by_several_tenants_is_not_written_back_for_one() {
    let (ws, _) = sysdig_workspace();
    let shared = sysdig_finding(
        Kind::SysdigFalcoDefinition,
        r#"{"kind":"macro","name":"shared_macro","append":false}"#,
        r#"{"condition":"b"}"#,
    );
    let write_back = plan(&ws, &[shared], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "shared_entry");
}

#[test]
fn a_policy_name_is_written_to_its_label_when_the_table_has_one() {
    let (ws, _) = sysdig_workspace();
    let renamed = sysdig_finding(
        Kind::SysdigPolicyName,
        r#"{"policy_id":7}"#,
        r#"{"name":"renamed in the console"}"#,
    );
    let unlabelled = sysdig_finding(
        Kind::SysdigPolicyName,
        r#"{"policy_id":8}"#,
        r#"{"name":"x"}"#,
    );
    let write_back = plan(&ws, &[renamed, unlabelled], &options());
    assert_eq!(write_back.files().len(), 1);
    assert_eq!(
        write_back.files()[0].after,
        SYSDIG_TOML.replace(
            "\"opentide managed detections\"   # label",
            "\"renamed in the console\"   # label"
        )
    );
    assert_eq!(write_back.not_expressible.len(), 1);
    assert_eq!(write_back.not_expressible[0].finding, 1);
    assert_eq!(write_back.not_expressible[0].code, "label_unset");
    assert_eq!(
        write_back.files()[0].after,
        text("crates/opentide-compile/tests/fixtures/write_back/sysdig_policy_name/after.toml")
    );
}

const POLICIES: &str = "    schema: platform::sysdig::1.0\n    status: STAGING\n";

#[test]
fn a_membership_is_written_to_the_blocks_policies_when_it_sets_them() {
    let (ws, _) = workspace_with(
        &[(
            "/ws/objects/rules/rule-0013-sysdig-falco.yaml",
            POLICIES,
            "    schema: platform::sysdig::1.0\n    status: STAGING\n    policies: [7, 9]  # runtime\n",
        )],
        &[(SYSDIG_FILE, &one_tenant())],
    );
    let joined = sysdig_finding(
        Kind::SysdigPolicyMembership,
        r#"{"policy_id":11}"#,
        r#"{"holds":true}"#,
    );
    let left = sysdig_finding(
        Kind::SysdigPolicyMembership,
        r#"{"policy_id":9}"#,
        r#"{"holds":false}"#,
    );
    let write_back = plan(&ws, &[joined, left], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    let file = &write_back.files()[0];
    assert_eq!(file.object.as_deref(), Some(SYSDIG_UUID));
    assert!(
        file.after.contains("    policies: [7, 11]  # runtime\n"),
        "{}",
        file.after
    );
    assert!(file.after.contains("version: 2\n") && file.after.contains("modified: 2026-12-13"));
    assert_eq!(file.findings, [0, 1]);
}

#[test]
fn a_membership_the_tenant_chose_by_type_is_not_expressible() {
    let (ws, _) = workspace_with(&[], &[(SYSDIG_FILE, &one_tenant())]);
    let joined = sysdig_finding(
        Kind::SysdigPolicyMembership,
        r#"{"policy_id":11}"#,
        r#"{"holds":true}"#,
    );
    let write_back = plan(&ws, &[joined], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "membership_by_type");
}

#[test]
fn a_rule_the_tenant_holds_in_no_policy_cannot_leave_its_block_without_policies() {
    let (ws, _) = workspace_with(
        &[(
            "/ws/objects/rules/rule-0013-sysdig-falco.yaml",
            POLICIES,
            "    schema: platform::sysdig::1.0\n    status: STAGING\n    policies: [7]\n",
        )],
        &[(SYSDIG_FILE, &one_tenant())],
    );
    let left = sysdig_finding(
        Kind::SysdigPolicyMembership,
        r#"{"policy_id":7}"#,
        r#"{"holds":false}"#,
    );
    let write_back = plan(&ws, &[left], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "policy_required");
}

#[test]
fn a_sysdig_rule_is_never_written_from_its_expanded_body() {
    let (ws, _) = workspace();
    let finding = rule(
        "sysdig",
        SYSDIG_UUID,
        State::Drifted,
        json(r#"{"details":{"condition":{"condition":"x"}}}"#),
        &["details.condition.condition"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "compiled_from_parts");
}

// --- the validate gate and the write -----------------------------------------

#[test]
fn the_gate_passes_a_write_back_the_workspace_still_validates_with() {
    let (ws, _) = workspace();
    let held = r#"{"properties":{"query":"SecurityEvent | take 2"}}"#;
    let write_back = plan(&ws, &[sentinel(held, &["properties.query"])], &options());
    let verdict = apply_to_copy(&write_back, &ws, &GateOptions::default());
    assert!(verdict.valid, "{:?}", verdict.diagnostics);
    assert!(verdict.broke.is_empty());
}

#[test]
fn the_gate_fails_a_write_back_that_breaks_validation_and_names_the_finding() {
    // An append whose condition does not start with `and` or `or` is refused
    // by `falco_append_condition`.
    let toml = format!(
        "{SYSDIG_TOML}\n[[macros]]\nname = \"user_known_x\"\nappend = true\ncondition = \"and proc.name = x\"\ntenants = [\"staging\"]\n"
    );
    let (ws, _) = workspace_with(&[], &[(SYSDIG_FILE, &toml)]);
    let fine = sysdig_finding(
        Kind::SysdigFalcoDefinition,
        r#"{"kind":"macro","name":"user_known_shells","append":false}"#,
        r#"{"condition":"proc.name in (bash)"}"#,
    );
    let breaking = sysdig_finding(
        Kind::SysdigFalcoDefinition,
        r#"{"kind":"macro","name":"user_known_x","append":true}"#,
        r#"{"condition":"proc.name = y"}"#,
    );
    let write_back = plan(&ws, &[fine, breaking], &options());
    assert_eq!(
        write_back.files().len(),
        1,
        "{:?}",
        write_back.not_expressible
    );
    let verdict = apply_to_copy(&write_back, &ws, &GateOptions::default());
    assert!(!verdict.valid);
    assert!(
        verdict
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "falco_append_condition"),
        "{:?}",
        verdict
            .diagnostics
            .iter()
            .map(|d| &d.code)
            .collect::<Vec<_>>()
    );
    assert_eq!(verdict.broke, [1]);
}

#[test]
fn apply_writes_each_file_only_while_it_holds_what_the_plan_read() {
    let (ws, fs) = workspace();
    let held = r#"{"properties":{"query":"SecurityEvent | take 2"}}"#;
    let write_back = plan(&ws, &[sentinel(held, &["properties.query"])], &options());
    // Someone edited the file since: nothing is written.
    fs.write(
        SENTINEL,
        format!("{}# edited\n", write_back.files()[0].before),
    );
    let error = apply(&write_back, fs.as_ref(), &proof(&ws, &write_back)).unwrap_err();
    assert!(
        error.to_string().contains("changed since the plan"),
        "{error}"
    );
    assert_eq!(
        String::from_utf8(fs.read(Path::new(SENTINEL)).unwrap()).unwrap(),
        format!("{}# edited\n", write_back.files()[0].before)
    );
    // Put it back: the write lands.
    fs.write(SENTINEL, write_back.files()[0].before.clone());
    let applied = apply(&write_back, fs.as_ref(), &proof(&ws, &write_back)).unwrap();
    assert_eq!(applied.written, [PathBuf::from(SENTINEL)]);
    assert_eq!(
        String::from_utf8(fs.read(Path::new(SENTINEL)).unwrap()).unwrap(),
        write_back.files()[0].after
    );
}

#[test]
fn a_platforms_own_disable_and_the_enabled_state_are_never_written() {
    let (ws, _) = workspace();
    let findings = [
        rule(
            "microsoft_defender",
            "00000000-0000-4000-8003-000000000002",
            State::Drifted,
            json(r#"{"status":"autoDisabled"}"#),
            &["status"],
        ),
        rule(
            "microsoft_defender",
            "00000000-0000-4000-8003-000000000002",
            State::Drifted,
            json(r#"{"autoDisabled":true}"#),
            &["autoDisabled"],
        ),
        sentinel(
            r#"{"properties":{"enabled":false}}"#,
            &["properties.enabled"],
        ),
        rule(
            "elastic",
            "00000000-0000-4000-8003-000000000009",
            State::Drifted,
            json(r#"{"enabled":false}"#),
            &["enabled"],
        ),
    ];
    let write_back = plan(&ws, &findings, &options());
    assert!(write_back.files().is_empty());
    let codes: Vec<&str> = write_back
        .not_expressible
        .iter()
        .map(|entry| entry.code)
        .collect();
    assert_eq!(
        codes,
        [
            "platform_disabled",
            "platform_disabled",
            "enabled_state",
            "enabled_state"
        ]
    );
}

#[test]
fn a_workspace_that_failed_validate_before_blames_no_finding() {
    // `prod` is not a Sysdig tenant, so `sysdig_falco_tenant` fails the
    // workspace as it stands.
    let toml = format!(
        "{SYSDIG_TOML}\n[[macros]]\nname = \"stray\"\ncondition = \"a\"\ntenants = [\"nowhere\"]\n"
    );
    let (ws, _) = workspace_with(&[], &[(SYSDIG_FILE, &toml)]);
    let fine = sysdig_finding(
        Kind::SysdigFalcoDefinition,
        r#"{"kind":"macro","name":"user_known_shells","append":false}"#,
        r#"{"condition":"proc.name in (bash)"}"#,
    );
    let write_back = plan(&ws, &[fine], &options());
    assert_eq!(write_back.files().len(), 1);
    let verdict = apply_to_copy(&write_back, &ws, &GateOptions::default());
    assert!(!verdict.valid);
    assert!(verdict.baseline_failed);
    assert!(verdict.broke.is_empty());
}

#[test]
fn a_write_back_with_nothing_to_write_is_valid() {
    let (ws, _) = workspace();
    let write_back = plan(&ws, &[], &options());
    assert!(write_back.is_empty());
    assert!(apply_to_copy(&write_back, &ws, &GateOptions::default()).valid);
}

// --- the rest of the planner's refusals -----------------------------------

fn codes(write_back: &opentide_compile::write_back::WriteBack) -> Vec<&'static str> {
    write_back
        .not_expressible
        .iter()
        .map(|entry| entry.code)
        .collect()
}

#[test]
fn the_kinds_have_the_names_a_report_uses() {
    for (kind, name) in [
        (Kind::Rule, "rule"),
        (Kind::SysdigFalcoDefinition, "sysdig_falco_definition"),
        (Kind::SysdigPolicyMembership, "sysdig_policy_membership"),
        (Kind::SysdigPolicyName, "sysdig_policy_name"),
    ] {
        assert_eq!(kind.name(), name);
        assert_eq!(Kind::parse(name), Some(kind));
    }
    assert_eq!(Kind::parse("rules"), None);
    assert_eq!(Kind::parse(""), None);
}

#[test]
fn the_plan_says_which_findings_it_resolves() {
    let (ws, _) = workspace();
    let findings = [
        sentinel(
            r#"{"properties":{"query":"A | take 1"}}"#,
            &["properties.query"],
        ),
        sentinel(
            r#"{"properties":{"queryFrequency":"PT2H"}}"#,
            &["properties.queryFrequency"],
        ),
    ];
    let write_back = plan(&ws, &findings, &options());
    assert!(!write_back.is_empty());
    assert_eq!(write_back.findings(), 2);
    assert_eq!(write_back.resolved().into_iter().collect::<Vec<_>>(), [0]);
    assert_eq!(write_back.files_of(0).len(), 1);
    assert!(write_back.files_of(1).is_empty());
    let nothing = plan(&ws, &[], &options());
    assert!(nothing.is_empty());
    assert_eq!(nothing.findings(), 0);
    assert!(nothing.resolved().is_empty());
}

#[test]
fn a_finding_with_no_rule_or_an_unknown_one_is_refused() {
    let (ws, _) = workspace();
    let mut nameless = sentinel("{}", &["properties.query"]);
    nameless.uuid = None;
    let unknown = rule(
        "sentinel",
        "00000000-0000-4000-8003-0000000000ff",
        State::Drifted,
        json("{}"),
        &["properties.query"],
    );
    let no_block = rule(
        "splunk",
        SENTINEL_UUID,
        State::Drifted,
        json("{}"),
        &["search"],
    );
    let write_back = plan(&ws, &[nameless, unknown, no_block], &options());
    assert_eq!(codes(&write_back), ["no_object", "no_object", "no_block"]);
}

#[test]
fn a_path_the_tenant_does_not_hold_is_not_written() {
    let (ws, _) = workspace();
    let write_back = plan(
        &ws,
        &[sentinel(r#"{"properties":{}}"#, &["properties.query"])],
        &options(),
    );
    assert_eq!(codes(&write_back), ["not_held"]);
    let write_back = plan(
        &ws,
        &[sentinel(
            r#"{"properties":{"query":5}}"#,
            &["properties.query"],
        )],
        &options(),
    );
    assert_eq!(codes(&write_back), ["outside_schema"]);
    let write_back = plan(
        &ws,
        &[sentinel(
            r#"{"properties":{"query":"x"}}"#,
            &["properties..query"],
        )],
        &options(),
    );
    assert_eq!(codes(&write_back), ["no_reverse_mapping"]);
}

#[test]
fn a_block_s_own_severity_is_written_where_it_is_even_beside_other_blocks() {
    let (ws, _) = workspace_with(
        &[
            (
                SENTINEL,
                "      title: Sentinel KQL Rule\n",
                "      title: Sentinel KQL Rule\n      severity: Medium\n",
            ),
            (
                SENTINEL,
                "configurations:\n",
                "configurations:\n  splunk:\n    enabled: true\n    name: S\n    status: STAGING\n    query: index=main\n    scheduling:\n      schedule:\n        cron: \"0 * * * *\"\n",
            ),
        ],
        &[],
    );
    let held = r#"{"properties":{"severity":"High"}}"#;
    let write_back = plan(&ws, &[sentinel(held, &["properties.severity"])], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    assert_eq!(
        write_back.files()[0].paths[0],
        "configurations.sentinel.alert.severity"
    );
    assert!(
        write_back.files()[0]
            .after
            .contains("      severity: High\n")
    );
    assert!(
        write_back.files()[0]
            .after
            .contains("response:\n  alert_severity: High\n")
    );
}

#[test]
fn a_shared_field_the_rule_does_not_set_is_not_added() {
    let (ws, _) = workspace_with(
        &[(
            SENTINEL,
            "response:\n  alert_severity: High\n",
            "response:\n  other: 1\n",
        )],
        &[],
    );
    let write_back = plan(
        &ws,
        &[sentinel(
            r#"{"properties":{"severity":"Low"}}"#,
            &["properties.severity"],
        )],
        &options(),
    );
    assert_eq!(codes(&write_back), ["field_unset"]);
}

#[test]
fn a_held_text_that_does_not_compile_back_to_itself_is_refused() {
    // Splunk trims the query it sends: leading white space never comes back.
    let (ws, _) = workspace();
    let finding = rule(
        "splunk",
        SPLUNK_UUID,
        State::Drifted,
        json(r#"{"search":"  index=main"}"#),
        &["search"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(codes(&write_back), ["forward_normalises"]);
    // Trailing white space too: Splunk trims both ends, and nothing is
    // written that would not compile back.
    let finding = rule(
        "splunk",
        SPLUNK_UUID,
        State::Drifted,
        json(r#"{"search":"index=main  "}"#),
        &["search"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(codes(&write_back), ["forward_normalises"]);
}

#[test]
fn an_object_without_its_metadata_cannot_be_bumped() {
    for (edit, needle) in [
        ("  modified: 2026-01-02\n", "metadata.modified"),
        ("  version: 1\n", "metadata.version"),
    ] {
        let (ws, _) = workspace_with(&[(SENTINEL, edit, "")], &[]);
        let held = r#"{"properties":{"query":"x | take 1"}}"#;
        let write_back = plan(&ws, &[sentinel(held, &["properties.query"])], &options());
        assert!(write_back.files().is_empty());
        assert_eq!(codes(&write_back), ["edit_failed"]);
        assert!(
            write_back.not_expressible[0].reason.contains(needle),
            "{:?}",
            write_back.not_expressible
        );
    }
    let (ws, _) = workspace_with(&[(SENTINEL, "version: 1\n", "version: 1.5\n")], &[]);
    let write_back = plan(
        &ws,
        &[sentinel(
            r#"{"properties":{"query":"x | take 1"}}"#,
            &["properties.query"],
        )],
        &options(),
    );
    assert!(
        write_back.not_expressible[0]
            .reason
            .contains("neither an integer nor a semantic version")
    );
}

#[test]
fn a_rule_without_a_deployment_record_on_this_tenant_keeps_its_block() {
    let mut delete = options();
    delete.delete = true;
    // The state records the rule on another tenant only.
    let config = format!(
        "{}{CS_TENANT}",
        text(
            "tests/fixtures/tide_corpus/current/.opentide/configurations/platforms/crowdstrike.toml"
        )
    );
    let state_path = format!("/ws/.opentide/states/deployment/{TWO_UUID}.json");
    let other = state(TWO_UUID).replace("\"prod\"", "\"dev\"");
    let (ws, _) = workspace_with(
        &[],
        &[
            (TWO_PATH, TWO_BLOCKS),
            (CS_CONFIG, &config),
            (&state_path, &other),
        ],
    );
    let missing = rule("crowdstrike", TWO_UUID, State::Missing, Json::Null, &[]);
    let write_back = plan(&ws, &[missing], &delete);
    assert_eq!(write_back.reported[0].code, "not_recorded");
    // No tenant is configured: the block serves no one tenant.
    let state_path = format!("/ws/.opentide/states/deployment/{TWO_UUID}.json");
    let (ws, _) = workspace_with(
        &[],
        &[(TWO_PATH, TWO_BLOCKS), (&state_path, &state(TWO_UUID))],
    );
    let missing = rule("crowdstrike", TWO_UUID, State::Missing, Json::Null, &[]);
    let write_back = plan(&ws, &[missing], &delete);
    assert_eq!(codes(&write_back), ["shared_block"]);
    assert!(write_back.not_expressible[0].reason.contains("0 tenants"));
    // A block the rule does not have, though the state records one.
    let state_path = format!("/ws/.opentide/states/deployment/{SENTINEL_UUID}.json");
    let (ws, _) = workspace_with(&[], &[(&state_path, &state(SENTINEL_UUID))]);
    let missing = rule(
        "crowdstrike",
        SENTINEL_UUID,
        State::Missing,
        Json::Null,
        &[],
    );
    let write_back = plan(&ws, &[missing], &delete);
    assert_eq!(codes(&write_back), ["no_block"]);
}

// --- Sysdig's refusals -----------------------------------------------------

#[test]
fn a_sysdig_object_that_is_not_drifted_is_reported() {
    let (ws, _) = sysdig_workspace();
    let mut findings = Vec::new();
    for state in [State::Missing, State::Lingering, State::NotDeployed] {
        let mut finding = sysdig_finding(
            Kind::SysdigPolicyName,
            r#"{"policy_id":7}"#,
            r#"{"name":"x"}"#,
        );
        finding.state = state;
        findings.push(finding);
    }
    let write_back = plan(&ws, &findings, &options());
    let reported: Vec<&str> = write_back.reported.iter().map(|entry| entry.code).collect();
    assert_eq!(reported, ["missing", "lingering", "not_deployed"]);
    assert!(write_back.files().is_empty() && write_back.not_expressible.is_empty());
}

#[test]
fn a_falco_definition_that_cannot_be_matched_or_written_is_refused() {
    let (ws, _) = sysdig_workspace();
    let definition = |key: &str, held: &str| sysdig_finding(Kind::SysdigFalcoDefinition, key, held);
    let toml = format!(
        "{SYSDIG_TOML}\n[[macros]]\nname = \"user_known_shells\"\ncondition = \"again\"\ntenants = [\"staging\"]\n\n[[macros]]\nname = \"off\"\nenabled = false\ncondition = \"c\"\ntenants = [\"staging\"]\n"
    );
    let (dup, _) = workspace_with(&[], &[(SYSDIG_FILE, &toml)]);
    let cases = [
        (&ws, definition(r#"{"name":"m"}"#, r#"{}"#), "bad_key"),
        (
            &ws,
            definition(r#"{"kind":"table","name":"m"}"#, r#"{}"#),
            "bad_key",
        ),
        (
            &ws,
            definition(
                r#"{"kind":"macro","name":"nope","append":false}"#,
                r#"{"condition":"x"}"#,
            ),
            "no_entry",
        ),
        (
            &ws,
            definition(
                r#"{"kind":"macro","name":"user_known_shells","append":true}"#,
                r#"{"condition":"x"}"#,
            ),
            "no_entry",
        ),
        (
            &dup,
            definition(
                r#"{"kind":"macro","name":"user_known_shells","append":false}"#,
                r#"{"condition":"x"}"#,
            ),
            "duplicate_entry",
        ),
        (
            &dup,
            definition(
                r#"{"kind":"macro","name":"off","append":false}"#,
                r#"{"condition":"x"}"#,
            ),
            "no_entry",
        ),
        (
            &ws,
            definition(
                r#"{"kind":"macro","name":"user_known_shells","append":false}"#,
                r#"{"condition":"a\nb"}"#,
            ),
            "outside_schema",
        ),
        (
            &ws,
            definition(
                r#"{"kind":"macro","name":"user_known_shells","append":false}"#,
                r#"{}"#,
            ),
            "not_held",
        ),
        (
            &ws,
            definition(
                r#"{"kind":"list","name":"corpus_list","append":false}"#,
                r#"{}"#,
            ),
            "not_held",
        ),
        (
            &ws,
            definition(
                r#"{"kind":"list","name":"corpus_list","append":false}"#,
                r#"{"items":["a",1]}"#,
            ),
            "outside_schema",
        ),
    ];
    for (workspace, finding, code) in cases {
        let write_back = plan(workspace, std::slice::from_ref(&finding), &options());
        assert_eq!(codes(&write_back), [code], "{:?}", finding.key);
        assert!(write_back.files().is_empty());
    }
    // No file at all.
    let (bare, fs) = workspace();
    fs.remove(SYSDIG_FILE);
    let write_back = plan(
        &bare,
        &[definition(
            r#"{"kind":"macro","name":"m"}"#,
            r#"{"condition":"x"}"#,
        )],
        &options(),
    );
    assert_eq!(codes(&write_back), ["no_file"]);
}

#[test]
fn a_policy_name_that_cannot_be_matched_is_refused() {
    let (ws, _) = sysdig_workspace();
    let name = |key: &str, held: &str| sysdig_finding(Kind::SysdigPolicyName, key, held);
    let mut other_tenant = name(r#"{"policy_id":7}"#, r#"{"name":"x"}"#);
    other_tenant.tenant = "elsewhere".to_owned();
    let cases = [
        (name(r#"{}"#, r#"{"name":"x"}"#), "bad_key"),
        (name(r#"{"policy_id":7}"#, r#"{}"#), "not_held"),
        (other_tenant, "no_tenant"),
        (name(r#"{"policy_id":99}"#, r#"{"name":"x"}"#), "no_policy"),
        (name(r#"{"policy_id":8}"#, r#"{"name":"x"}"#), "label_unset"),
    ];
    for (finding, code) in cases {
        let write_back = plan(&ws, &[finding], &options());
        assert_eq!(codes(&write_back), [code]);
    }
    // The id as digits is the same id.
    let write_back = plan(
        &ws,
        &[name(r#"{"policy_id":"7"}"#, r#"{"name":"by digits"}"#)],
        &options(),
    );
    assert_eq!(write_back.files().len(), 1);
    // No file at all.
    let (bare, fs) = workspace();
    fs.remove(SYSDIG_FILE);
    let write_back = plan(
        &bare,
        &[name(r#"{"policy_id":7}"#, r#"{"name":"x"}"#)],
        &options(),
    );
    assert_eq!(codes(&write_back), ["no_file"]);
}

#[test]
fn a_membership_that_cannot_be_written_is_refused_or_changes_nothing() {
    let listed = |policies: &str| {
        workspace_with(
            &[(
                "/ws/objects/rules/rule-0013-sysdig-falco.yaml",
                POLICIES,
                &format!("    schema: platform::sysdig::1.0\n    status: STAGING\n    policies: {policies}\n"),
            )],
            &[(SYSDIG_FILE, &one_tenant())],
        )
        .0
    };
    let membership =
        |key: &str, held: &str| sysdig_finding(Kind::SysdigPolicyMembership, key, held);
    let (ws, listed_nothing) = (
        listed("[7]"),
        membership(r#"{"policy_id":7}"#, r#"{"holds":true}"#),
    );
    // Already listed: nothing to write.
    assert_eq!(
        codes(&plan(&ws, &[listed_nothing], &options())),
        ["no_change"]
    );
    // Bad keys and answers.
    for (finding, code) in [
        (membership(r#"{}"#, r#"{"holds":true}"#), "bad_key"),
        (membership(r#"{"policy_id":7}"#, r#"{}"#), "not_held"),
        (
            membership(r#"{"policy_id":7}"#, r#"{"holds":"yes"}"#),
            "not_held",
        ),
    ] {
        assert_eq!(codes(&plan(&ws, &[finding], &options())), [code]);
    }
    let mut nameless = membership(r#"{"policy_id":7}"#, r#"{"holds":true}"#);
    nameless.uuid = None;
    assert_eq!(codes(&plan(&ws, &[nameless], &options())), ["bad_key"]);
    let mut unknown = membership(r#"{"policy_id":7}"#, r#"{"holds":true}"#);
    unknown.uuid = Some("00000000-0000-4000-8003-0000000000ff".to_owned());
    assert_eq!(codes(&plan(&ws, &[unknown], &options())), ["no_object"]);
    let mut no_block = membership(r#"{"policy_id":7}"#, r#"{"holds":true}"#);
    no_block.uuid = Some(SENTINEL_UUID.to_owned());
    assert_eq!(codes(&plan(&ws, &[no_block], &options())), ["no_block"]);
    // A list that is not integers.
    let words = listed("[seven]");
    let finding = membership(r#"{"policy_id":7}"#, r#"{"holds":false}"#);
    assert_eq!(
        codes(&plan(&words, &[finding], &options())),
        ["outside_schema"]
    );
    // Two Sysdig tenants: the ids differ per tenant.
    let (two, _) = workspace_with(
        &[(
            "/ws/objects/rules/rule-0013-sysdig-falco.yaml",
            POLICIES,
            "    schema: platform::sysdig::1.0\n    status: STAGING\n    policies: [7]\n",
        )],
        &[(SYSDIG_FILE, SYSDIG_TOML)],
    );
    let finding = membership(r#"{"policy_id":9}"#, r#"{"holds":true}"#);
    assert_eq!(codes(&plan(&two, &[finding], &options())), ["shared_block"]);
}

// --- apply ---------------------------------------------------------------

/// A filesystem whose `n`th replace fails.
struct Flaky {
    inner: Arc<MemoryFs>,
    fails: Vec<usize>,
    seen: std::sync::atomic::AtomicUsize,
}

impl FileSystem for Flaky {
    fn read(&self, path: &Path) -> std::io::Result<Vec<u8>> {
        self.inner.read(path)
    }
    fn kind(&self, path: &Path) -> std::io::Result<opentide_workspace::fs::EntryKind> {
        self.inner.kind(path)
    }
    fn read_dir(&self, path: &Path) -> std::io::Result<Vec<opentide_workspace::fs::DirEntry>> {
        self.inner.read_dir(path)
    }
    fn resolve(&self, path: &Path) -> PathBuf {
        self.inner.resolve(path)
    }
}

impl opentide_workspace::WriteFs for Flaky {
    fn replace(
        &self,
        path: &Path,
        before: &[u8],
        after: &[u8],
    ) -> Result<(), opentide_workspace::WriteError> {
        let nth = self.seen.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        if self.fails.contains(&nth) {
            return Err(opentide_workspace::WriteError::Io(std::io::Error::other(
                "disk full",
            )));
        }
        self.inner.replace(path, before, after)
    }
    fn rename_file(&self, from: &Path, to: &Path) -> std::io::Result<()> {
        self.inner.rename_file(from, to)
    }
    fn same_file(&self, a: &Path, b: &Path) -> bool {
        self.inner.same_file(a, b)
    }
    fn write_durable(&self, path: &Path, bytes: &[u8]) -> std::io::Result<()> {
        self.inner.write_durable(path, bytes)
    }
    fn remove_durable(&self, path: &Path) -> std::io::Result<()> {
        self.inner.remove_durable(path)
    }
}

#[test]
fn a_write_that_fails_puts_back_the_files_written_before_it() {
    let (ws, fs) = workspace();
    let findings = [
        sentinel(
            r#"{"properties":{"query":"A | take 1"}}"#,
            &["properties.query"],
        ),
        rule(
            "splunk",
            SPLUNK_UUID,
            State::Drifted,
            json(r#"{"search":"index=x"}"#),
            &["search"],
        ),
    ];
    let write_back = plan(&ws, &findings, &options());
    assert_eq!(write_back.files().len(), 2);
    let flaky = Flaky {
        inner: Arc::clone(&fs),
        fails: vec![1],
        seen: std::sync::atomic::AtomicUsize::new(0),
    };
    let error = apply(&write_back, &flaky, &proof(&ws, &write_back)).unwrap_err();
    assert!(
        matches!(&error, opentide_compile::write_back::ApplyError::Io { not_restored, .. } if not_restored.is_empty()),
        "{error:?}"
    );
    let message = error.to_string();
    assert!(message.contains("put back"), "{message}");
    // The workspace's own path and the OS's text are not in it: the file is
    // named by its place in the workspace, the failure by its kind.
    assert!(!message.contains("/ws/"), "{message}");
    assert!(!message.contains("disk full"), "{message}");
    assert!(message.contains("other error"), "{message}");
    for file in write_back.files() {
        assert_eq!(
            String::from_utf8(fs.read(&file.path).unwrap()).unwrap(),
            file.before
        );
    }
}

#[test]
fn a_failed_restore_does_not_stop_the_others_and_is_named() {
    let (ws, fs) = workspace();
    let findings = [
        sentinel(
            r#"{"properties":{"query":"A | take 1"}}"#,
            &["properties.query"],
        ),
        rule(
            "splunk",
            SPLUNK_UUID,
            State::Drifted,
            json(r#"{"search":"index=x"}"#),
            &["search"],
        ),
        rule(
            "elastic",
            ELASTIC_UUID,
            State::Drifted,
            json(r#"{"query":"process.name: y"}"#),
            &["query"],
        ),
    ];
    let write_back = plan(&ws, &findings, &options());
    assert_eq!(
        write_back.files().len(),
        3,
        "{:?}",
        write_back.not_expressible
    );
    // The third write fails; putting back the first (call 3) fails too.
    let flaky = Flaky {
        inner: Arc::clone(&fs),
        fails: vec![2, 3],
        seen: std::sync::atomic::AtomicUsize::new(0),
    };
    let error = apply(&write_back, &flaky, &proof(&ws, &write_back)).unwrap_err();
    let opentide_compile::write_back::ApplyError::Io { not_restored, .. } = &error else {
        panic!("{error:?}");
    };
    let first = write_back.files()[0].path.clone();
    assert_eq!(
        not_restored,
        &[first.strip_prefix("/ws").unwrap().to_path_buf()]
    );
    assert!(
        error.to_string().contains("could not be put back"),
        "{error}"
    );
    // The second file was put back all the same.
    assert_eq!(
        String::from_utf8(fs.read(&write_back.files()[1].path).unwrap()).unwrap(),
        write_back.files()[1].before
    );
    assert_eq!(
        String::from_utf8(fs.read(&write_back.files()[0].path).unwrap()).unwrap(),
        write_back.files()[0].after
    );
}

#[test]
fn nothing_is_written_without_the_proof_of_this_write_back() {
    let (ws, fs) = workspace();
    let held = r#"{"properties":{"query":"A | take 1"}}"#;
    let one = plan(&ws, &[sentinel(held, &["properties.query"])], &options());
    let other = plan(
        &ws,
        &[rule(
            "splunk",
            SPLUNK_UUID,
            State::Drifted,
            json(r#"{"search":"index=x"}"#),
            &["search"],
        )],
        &options(),
    );
    let wrong = proof(&ws, &other);
    let error = apply(&one, fs.as_ref(), &wrong).unwrap_err();
    assert!(matches!(
        error,
        opentide_compile::write_back::ApplyError::NotValidated
    ));
    assert!(error.to_string().contains("did not pass"));
    assert_eq!(
        String::from_utf8(fs.read(Path::new(SENTINEL)).unwrap()).unwrap(),
        one.files()[0].before
    );
    // An invalid write-back yields no proof.
    let toml = format!(
        "{SYSDIG_TOML}\n[[macros]]\nname = \"user_known_x\"\nappend = true\ncondition = \"and a\"\ntenants = [\"staging\"]\n"
    );
    let (ws, _) = workspace_with(&[], &[(SYSDIG_FILE, &toml)]);
    let breaking = sysdig_finding(
        Kind::SysdigFalcoDefinition,
        r#"{"kind":"macro","name":"user_known_x","append":true}"#,
        r#"{"condition":"b"}"#,
    );
    let write_back = plan(&ws, &[breaking], &options());
    let verdict = apply_to_copy(&write_back, &ws, &GateOptions::default());
    assert!(!verdict.valid && verdict.proof.is_none());
    assert!(
        apply_to_copy(&write_back, &ws, &GateOptions::default())
            .proof
            .is_none()
    );
}

// --- one value into a block several tenants share ------------------------------

fn two_tenants() -> (Workspace, Arc<MemoryFs>) {
    let config = format!(
        "{}{CS_TENANT}\n[[tenants]]\nname = \"other\"\n[tenants.setup]\nssl = true\ncustomer_id = \"ABCDEF-02\"\napi = \"US-1\"\n",
        text(
            "tests/fixtures/tide_corpus/current/.opentide/configurations/platforms/crowdstrike.toml"
        )
    );
    workspace_with(&[], &[(CS_CONFIG, &config)])
}

fn filter(tenant: &str, value: &str) -> Finding {
    let mut finding = rule(
        "crowdstrike",
        CROWDSTRIKE_UUID,
        State::Drifted,
        json(&format!(r#"{{"search":{{"filter":"{value}"}}}}"#)),
        &["search.filter"],
    );
    tenant.clone_into(&mut finding.tenant);
    finding
}

#[test]
fn a_rule_field_of_a_block_that_serves_several_tenants_is_written_only_when_every_tenant_holds_it()
{
    let (ws, _) = two_tenants();
    let alone = plan(&ws, &[filter("prod", "index=new")], &options());
    assert!(alone.files().is_empty());
    assert_eq!(codes(&alone), ["shared_block"]);
    assert!(alone.not_expressible[0].reason.contains("2 tenants"));
    // Both tenants hold the same value: one edit resolves both findings.
    let both = plan(
        &ws,
        &[filter("prod", "index=new"), filter("other", "index=new")],
        &options(),
    );
    assert!(
        both.not_expressible.is_empty(),
        "{:?}",
        both.not_expressible
    );
    assert_eq!(both.files()[0].findings, [0, 1]);
    // Different values conflict; a tenant that holds another value than the
    // one written is not covered.
    let differ = plan(
        &ws,
        &[filter("prod", "index=a"), filter("other", "index=b")],
        &options(),
    );
    assert!(differ.files().is_empty());
    assert_eq!(codes(&differ).len(), 2);
}

// --- every finding ends in one outcome -------------------------------------------

#[test]
fn every_finding_ends_in_exactly_one_outcome() {
    use opentide_compile::write_back::Outcome;
    let (ws, _) = sysdig_workspace();
    let findings = vec![
        // Resolved.
        sentinel(
            r#"{"properties":{"query":"A | take 1"}}"#,
            &["properties.query"],
        ),
        // Not expressible.
        sentinel(
            r#"{"properties":{"queryFrequency":"PT2H"}}"#,
            &["properties.queryFrequency"],
        ),
        // Reported.
        rule("sentinel", SENTINEL_UUID, State::Lingering, Json::Null, &[]),
        // No change: the file already holds what the tenant holds.
        sysdig_finding(
            Kind::SysdigFalcoDefinition,
            r#"{"kind":"macro","name":"user_known_shells","append":false}"#,
            r#"{"condition":"proc.name in (bash, sh)"}"#,
        ),
        // A finding with one field written and one that does not round-trip.
        rule(
            "splunk",
            SPLUNK_UUID,
            State::Drifted,
            json(r#"{"search":"  index=main"}"#),
            &["search"],
        ),
        // Resolved, in a configuration file.
        sysdig_finding(
            Kind::SysdigPolicyName,
            r#"{"policy_id":7}"#,
            r#"{"name":"renamed"}"#,
        ),
    ];
    let write_back = plan(&ws, &findings, &options());
    let outcomes: Vec<Outcome> = (0..findings.len())
        .map(|index| write_back.outcome(index))
        .collect();
    assert_eq!(
        outcomes,
        [
            Outcome::Resolved,
            Outcome::NotExpressible { written: false },
            Outcome::Reported,
            Outcome::NotExpressible { written: false },
            Outcome::NotExpressible { written: false },
            Outcome::Resolved,
        ],
        "{:?} {:?}",
        write_back.not_expressible,
        write_back.reported
    );
    let no_change = write_back
        .not_expressible
        .iter()
        .find(|entry| entry.finding == 3)
        .unwrap();
    assert_eq!(no_change.code, "no_change");
    for index in 0..findings.len() {
        let places = [
            write_back
                .files()
                .iter()
                .any(|file| file.findings.contains(&index)),
            write_back
                .not_expressible
                .iter()
                .any(|entry| entry.finding == index),
            write_back
                .reported
                .iter()
                .any(|entry| entry.finding == index),
        ];
        assert!(
            places.iter().any(|place| *place),
            "finding {index} vanished"
        );
    }
}

#[test]
fn one_field_that_does_not_round_trip_leaves_the_findings_other_fields_planned() {
    use opentide_compile::write_back::Outcome;
    let (ws, _) = workspace();
    // A Sentinel finding with a query that is fine and a severity outside the schema.
    let held = r#"{"properties":{"query":"A | take 3","severity":"Critical"}}"#;
    let write_back = plan(
        &ws,
        &[sentinel(held, &["properties.query", "properties.severity"])],
        &options(),
    );
    assert_eq!(write_back.files().len(), 1);
    assert_eq!(
        write_back.files()[0].paths[0],
        "configurations.sentinel.query"
    );
    assert_eq!(codes(&write_back), ["outside_schema"]);
    assert_eq!(
        write_back.outcome(0),
        Outcome::NotExpressible { written: true }
    );
}

#[test]
fn a_crlf_sysdig_file_is_written_back_with_crlf_and_only_the_edited_values_change() {
    let crlf = SYSDIG_TOML.replace('\n', "\r\n");
    let (ws, _) = workspace_with(&[], &[(SYSDIG_FILE, &crlf)]);
    let macro_ = sysdig_finding(
        Kind::SysdigFalcoDefinition,
        r#"{"kind":"macro","name":"user_known_shells","append":false}"#,
        r#"{"condition":"proc.name in (bash, sh, zsh)"}"#,
    );
    let list = sysdig_finding(
        Kind::SysdigFalcoDefinition,
        r#"{"kind":"list","name":"corpus_list","append":false}"#,
        r#"{"items":["a","b","c"]}"#,
    );
    let write_back = plan(&ws, &[macro_, list], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    let after = &write_back.files()[0].after;
    assert_eq!(
        *after,
        crlf.replace(
            "proc.name in (bash, sh)\"",
            "proc.name in (bash, sh, zsh)\""
        )
        .replace("items = [\"a\", \"b\"]", "items = [\"a\", \"b\", \"c\"]")
    );
    assert!(!after.replace("\r\n", "").contains('\n'));
}

#[test]
fn a_rule_field_is_not_written_when_the_platforms_tenants_cannot_be_read() {
    // A tenant whose name is no string: the configuration opens, its tenants do not read.
    let config = format!(
        "{}\n[[tenants]]\nname = 5\n",
        text(
            "tests/fixtures/tide_corpus/current/.opentide/configurations/platforms/crowdstrike.toml"
        )
    );
    let (ws, _) = workspace_with(&[], &[(CS_CONFIG, &config)]);
    let write_back = plan(&ws, &[filter("prod", "index=new")], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(codes(&write_back), ["config_unreadable"]);
}

// --- the platforms written back after the first six ---------------------------

const S1_UUID: &str = "00000000-0000-4000-8003-000000000004";
const CBC_UUID: &str = "00000000-0000-4000-8003-000000000005";
const DEFENDER_UUID: &str = "00000000-0000-4000-8003-000000000002";
const HARFANGLAB_UUID: &str = "00000000-0000-4000-8003-000000000007";

fn setup(platform: &str, lines: &str) -> (String, String) {
    (
        format!("/ws/.opentide/configurations/platforms/{platform}.toml"),
        format!(
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n[tenants.setup]\n{lines}"
        ),
    )
}

#[test]
fn a_correlation_sub_query_is_written_to_its_own_index_and_the_severity_to_the_shared_level() {
    let (path, config) = setup("sentinel_one", "site_id = \"123\"\n");
    let two =
        "          - query: event.type = 'Process Creation'\n            matches_required: 1\n";
    let (ws, _) = workspace_with(
        &[(
            "/ws/objects/rules/rule-0004-sentinel-one-s1ql.yaml",
            two,
            "          - query: event.type = 'Process Creation'\n            matches_required: 1\n          - query: A = 1\n            matches_required: 2\n",
        )],
        &[(&path, &config)],
    );
    let held = r#"{"severity":"Critical","correlationParams":{"subQueries":[{"subQuery":"event.type = 'Process Creation'"},{"subQuery":"B = 2"}]}}"#;
    let finding = rule(
        "sentinel_one",
        S1_UUID,
        State::Drifted,
        json(held),
        &["correlationParams.subQueries[1].subQuery", "severity"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    let after = &write_back.files()[0].after;
    assert!(
        after.contains("          - query: B = 2\n            matches_required: 2\n"),
        "{after}"
    );
    assert!(
        after.contains("response:\n  alert_severity: Critical\n"),
        "{after}"
    );
    assert!(
        after.contains("query: event.type = 'Process Creation'\n"),
        "{after}"
    );
}

#[test]
fn a_single_event_query_is_not_written_into_a_correlation() {
    let (path, config) = setup("sentinel_one", "site_id = \"123\"\n");
    let (ws, _) = workspace_with(&[], &[(&path, &config)]);
    let finding = rule(
        "sentinel_one",
        S1_UUID,
        State::Drifted,
        json(r#"{"s1ql":"A = 1"}"#),
        &["s1ql"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert_eq!(codes(&write_back), ["field_unset"]);
}

#[test]
fn a_carbon_black_report_s_query_and_severity_are_written_back() {
    let (path, config) = setup(
        "carbon_black_cloud",
        "url = \"https://cbc.example/\"\norg_key = \"ORG\"\nwatchlist = \"Tenant List\"\n",
    );
    let (ws, _) = workspace_with(&[], &[(&path, &config)]);
    let held = r#"{"iocs_v2":{"00000000-0000-4000-8003-000000000005":{"values":["process_name:powershell.exe"]}},"severity":3}"#;
    let finding = rule(
        "carbon_black_cloud",
        CBC_UUID,
        State::Drifted,
        json(held),
        &[
            "iocs_v2.00000000-0000-4000-8003-000000000005.values[0]",
            "severity",
        ],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    let after = &write_back.files()[0].after;
    assert!(after.contains("process_name:powershell.exe"), "{after}");
    assert!(
        after.contains("response:\n  alert_severity: Low\n"),
        "{after}"
    );
}

#[test]
fn a_sysdig_priority_is_written_and_the_condition_never_is() {
    let (ws, _) = workspace();
    let held = r#"{"details":{"priority":"error","condition":{"condition":"x"}}}"#;
    let finding = rule(
        "sysdig",
        SYSDIG_UUID,
        State::Drifted,
        json(held),
        &["details.condition.condition", "details.priority"],
    );
    let write_back = plan(&ws, &[finding], &options());
    // The rule's tenant `staging` is the corpus's own: the round trip runs.
    assert_eq!(codes(&write_back), ["compiled_from_parts"]);
    assert_eq!(
        write_back.not_expressible[0].field.as_deref(),
        Some("details.condition.condition")
    );
    let after = &write_back.files()[0].after;
    assert!(
        after.contains("response:\n  alert_severity: High\n"),
        "{after}"
    );
}

#[test]
fn a_defender_severity_name_is_written_and_a_level_two_names_share_is_still_one_name() {
    let (ws, _) = workspace();
    let held = r#"{"detectionAction":{"alertTemplate":{"severity":"low"}}}"#;
    let finding = rule(
        "microsoft_defender",
        DEFENDER_UUID,
        State::Drifted,
        json(held),
        &["detectionAction.alertTemplate.severity"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    assert!(
        write_back.files()[0]
            .after
            .contains("response:\n  alert_severity: Low\n")
    );
}

#[test]
fn what_a_platform_derives_or_assembles_is_refused_with_its_own_code() {
    let (ws, _) = workspace();
    let cases = [
        (
            "elastic",
            ELASTIC_UUID,
            r#"{"severity":"high"}"#,
            "severity",
            "derived_field",
        ),
        (
            "elastic",
            ELASTIC_UUID,
            r#"{"risk_score":73}"#,
            "risk_score",
            "derived_field",
        ),
        (
            "google_secops",
            ELASTIC_UUID,
            r#"{"text":"rule r {}"}"#,
            "text",
            "compiled_from_parts",
        ),
        (
            "exabeam",
            ELASTIC_UUID,
            r#"{}"#,
            "sequencesConfig.sequences[0].condition.value",
            "compiled_from_parts",
        ),
        (
            "bitdefender",
            ELASTIC_UUID,
            r#"{}"#,
            "settings.criteriaList[0]",
            "compiled_from_parts",
        ),
    ];
    for (platform, uuid, held, path, code) in cases {
        let finding = rule(platform, uuid, State::Drifted, json(held), &[path]);
        let write_back = plan(&ws, &[finding], &options());
        assert_eq!(codes(&write_back), [code], "{platform} {path}");
        assert!(write_back.not_expressible[0].reason.len() > 20);
    }
}

#[test]
fn a_harfanglab_sigma_rule_is_not_written_back_from_its_yaml() {
    let (ws, _) = workspace();
    let finding = rule(
        "harfanglab",
        HARFANGLAB_UUID,
        State::Drifted,
        json(r#"{"content":"title: x\n"}"#),
        &["content"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert_eq!(codes(&write_back), ["compiled_from_parts"]);
    assert!(write_back.not_expressible[0].reason.contains("Sigma"));
}

/// The HarfangLab configuration with a tenant `prod` that has a source of each kind: a rule of a
/// kind its tenant has no source for does not compile (#4207), so its write-back has no baseline.
fn harfanglab_config() -> (&'static str, String) {
    (
        "/ws/.opentide/configurations/platforms/harfanglab.toml",
        format!(
            "{}\n[[tenants]]\nname = \"prod\"\n[tenants.setup]\nurl = \"https://hl.example/\"\nsigma_source_id = \"sig-1\"\nyara_source_id = \"yar-1\"\n",
            text(
                "tests/fixtures/tide_corpus/current/.opentide/configurations/platforms/harfanglab.toml"
            )
        ),
    )
}

#[test]
fn a_harfanglab_sigma_rule_takes_its_action_back_but_not_a_level_its_document_carries() {
    let (path, config) = harfanglab_config();
    let (ws, _) = workspace_with(&[], &[(path, &config)]);
    // The action is the body's alone: written, with the flags it compiles to.
    let finding = rule(
        "harfanglab",
        HARFANGLAB_UUID,
        State::Drifted,
        json(r#"{"global_state":"block","block_on_agent":true,"quarantine_on_agent":false}"#),
        &["global_state", "block_on_agent"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert_eq!(codes(&write_back), Vec::<&str>::new());
    assert!(
        write_back.files()[0]
            .after
            .contains("    action: Alert & Block\n"),
        "{}",
        write_back.files()[0].after
    );
    // An action whose other flag the tenant kept: refused once, though checked at two members.
    let finding = rule(
        "harfanglab",
        HARFANGLAB_UUID,
        State::Drifted,
        json(r#"{"global_state":"quarantine","block_on_agent":true,"quarantine_on_agent":false}"#),
        &["global_state", "block_on_agent"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert_eq!(codes(&write_back), ["derived_field"]);
    assert!(write_back.files().is_empty());
    // The severity is also the Sigma document's `level`: writing it changes the content the
    // tenant is not reported to differ in.
    let finding = rule(
        "harfanglab",
        HARFANGLAB_UUID,
        State::Drifted,
        json(r#"{"rule_level_override":"low"}"#),
        &["rule_level_override"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert_eq!(codes(&write_back), ["derived_field"]);
    assert!(write_back.files().is_empty());
}

/// A decomposed HarfangLab YARA rule, whose meta carries `metadata.modified`.
/// The decomposed YARA rule's uuid.
const YARA_UUID: &str = "00000000-0000-4000-8003-000000000099";

const HARFANGLAB_YARA: &str = "name: HarfangLab YARA Loader\n\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000099\n  \
     schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\n\
     description: A decomposed YARA rule.\nstatus: STAGING\nseverity: High\ntechniques:\n  - T1059\n\
     detection_model: 00000000-0000-4000-8002-000000000001\n\nresponse:\n  alert_severity: High\n\n\
     configurations:\n  harfanglab:\n    enabled: true\n    status: STAGING\n    action: Alert\n    \
     maturity: Experimental\n    confidence: Moderate\n    yara:\n      strings: |\n        $a = \"loader\" ascii\n      \
     condition: |\n        $a\n";

/// A write-back case: the rule's uuid and file, what the tenant holds, its paths, and the line
/// written (none: refused as `derived_field`).
type Case<'a> = (&'a str, &'a str, &'a str, &'a [&'a str], Option<&'a str>);

/// A write-back bumps `metadata.modified`, which a decomposed YARA rule's meta and a Sigma
/// document carry: the round trip compares with the rule so bumped, so a setting the content does
/// not carry is still written back (the review of #4286 and #4317). A setting it does carry (a
/// YARA meta's `confidence`, a Sigma document's `status`) changes the content too: refused.
#[test]
fn a_harfanglab_setting_is_written_back_although_the_content_carries_the_modified_date() {
    let yara = "/ws/objects/rules/harfanglab-yara-decomposed.yaml";
    let sigma = "/ws/objects/rules/rule-0007-harfanglab-deploy-only.yaml";
    let (path, config) = harfanglab_config();
    let (ws, _) = workspace_with(
        &[(
            sigma,
            "    action: Alert\n",
            "    action: Alert\n    maturity: Experimental\n    confidence: Moderate\n",
        )],
        &[(yara, HARFANGLAB_YARA), (path, &config)],
    );
    let action =
        r#"{"global_state":"quarantine","block_on_agent":true,"quarantine_on_agent":true}"#;
    let action_paths: &[&str] = &["global_state", "block_on_agent", "quarantine_on_agent"];
    let cases: [Case; 6] = [
        (
            YARA_UUID,
            yara,
            action,
            action_paths,
            Some("    action: \"Alert, Block & Quarantine\"\n"),
        ),
        (
            YARA_UUID,
            yara,
            r#"{"hl_status":"stable"}"#,
            &["hl_status"],
            Some("    maturity: Stable\n"),
        ),
        (
            YARA_UUID,
            yara,
            r#"{"rule_confidence_override":"strong"}"#,
            &["rule_confidence_override"],
            None,
        ),
        (
            HARFANGLAB_UUID,
            sigma,
            action,
            action_paths,
            Some("    action: \"Alert, Block & Quarantine\"\n"),
        ),
        (
            HARFANGLAB_UUID,
            sigma,
            r#"{"rule_confidence_override":"strong"}"#,
            &["rule_confidence_override"],
            Some("    confidence: Strong\n"),
        ),
        (
            HARFANGLAB_UUID,
            sigma,
            r#"{"hl_status":"stable"}"#,
            &["hl_status"],
            None,
        ),
    ];
    for (uuid, file, held, paths, written) in cases {
        let finding = rule("harfanglab", uuid, State::Drifted, json(held), paths);
        let write_back = plan(&ws, &[finding], &options());
        let Some(written) = written else {
            assert_eq!(codes(&write_back), ["derived_field"], "{file}: {held}");
            continue;
        };
        assert_eq!(
            codes(&write_back),
            Vec::<&str>::new(),
            "{file}: {held}: {:?}",
            write_back.not_expressible
        );
        let after = &write_back.files()[0].after;
        assert_eq!(write_back.files()[0].path, Path::new(file));
        assert!(after.contains(written), "{after}");
        assert!(!after.contains("modified: 2026-01-02\n"), "{after}");
    }
}

#[test]
fn harfanglab_settings_are_expressible_and_the_flags_and_enabled_are_not() {
    for path in [
        "global_state",
        "hl_status",
        "rule_confidence_override",
        "rule_level_override",
        "content",
    ] {
        assert!(expressible(Kind::Rule, "harfanglab", path), "{path}");
    }
    for path in [
        "block_on_agent",
        "quarantine_on_agent",
        "enabled",
        "source_id",
        "name",
    ] {
        assert!(!expressible(Kind::Rule, "harfanglab", path), "{path}");
    }
}

#[test]
fn an_empty_or_null_block_field_is_unset_and_the_shared_level_is_written_instead() {
    for unset in ["\"\"", "null"] {
        let (ws, _) = workspace_with(
            &[(
                SENTINEL,
                "      title: Sentinel KQL Rule\n",
                &format!("      title: Sentinel KQL Rule\n      severity: {unset}\n"),
            )],
            &[],
        );
        let held = r#"{"properties":{"severity":"Low"}}"#;
        let write_back = plan(&ws, &[sentinel(held, &["properties.severity"])], &options());
        assert!(
            write_back.not_expressible.is_empty(),
            "{unset}: {:?}",
            write_back.not_expressible
        );
        assert_eq!(
            write_back.files()[0].paths[0],
            "response.alert_severity",
            "{unset}"
        );
        assert!(
            write_back.files()[0]
                .after
                .contains(&format!("severity: {unset}\n")),
            "{unset}"
        );
    }
}

#[test]
fn a_defender_query_with_exclusions_is_compiled_from_parts() {
    let (ws, _) = workspace_with(
        &[(
            "/ws/objects/rules/rule-0002-defender-kql.yaml",
            "    status: STAGING\n",
            "    status: STAGING\n    exclusions:\n      - name: noise\n        owner: soc\n        raw: \"| where x == 1\"\n        reason: noise\n",
        )],
        &[],
    );
    let held = r#"{"queryCondition":{"queryText":"DeviceProcessEvents | take 2"}}"#;
    let finding = rule(
        "microsoft_defender",
        DEFENDER_UUID,
        State::Drifted,
        json(held),
        &["queryCondition.queryText"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert_eq!(codes(&write_back), ["compiled_from_parts"]);
    assert!(write_back.files().is_empty());
}

/// Every platform whose exclusions compile into its query never writes a held
/// query back over a rule that may have them: the compiled text would become
/// the rule's.
#[test]
fn no_platform_writes_a_query_with_compiled_exclusions_back() {
    let held = [
        ("sentinel", "properties.query"),
        ("microsoft_defender", "queryCondition.queryText"),
        ("splunk", "search"),
        ("carbon_black_cloud", "iocs_v2.default.values[0]"),
        ("graylog", "config.query"),
        ("datadog", "queries[0].query"),
        ("elastic", "query"),
        ("crowdstrike", "search.filter"),
        ("sentinel_one", "s1ql"),
        ("sentinel_one", "correlationParams.subQueries[0].subQuery"),
        ("exabeam", "sequencesConfig.sequences[0].query"),
    ];
    for platform in PlatformId::ALL {
        if !opentide_compile::exclusions::compiles(platform) {
            continue;
        }
        // Google SecOps holds one assembled text, never written back.
        if platform == PlatformId::GoogleSecops {
            assert!(!expressible(Kind::Rule, "google_secops", "text"));
            continue;
        }
        // Sysdig's are exceptions of the rule, which no write-back writes.
        if platform == PlatformId::Sysdig {
            assert!(!expressible(Kind::Rule, "sysdig", "details.exceptions"));
            continue;
        }
        // HarfangLab holds an assembled document, never written back
        // (`a_harfanglab_sigma_rule_is_not_written_back_from_its_yaml`).
        if platform == PlatformId::Harfanglab {
            continue;
        }
        let name = platform.as_str();
        let paths: Vec<&str> = held
            .iter()
            .filter(|(held, _)| *held == name)
            .map(|(_, path)| *path)
            .collect();
        assert!(!paths.is_empty(), "{name}: its held query is not listed");
        for path in paths {
            assert!(compiles_exclusions(name, path), "{name}: {path}");
        }
    }
}

#[test]
fn a_defender_severity_the_block_sets_is_written_there_by_name() {
    let (ws, _) = workspace_with(
        &[(
            "/ws/objects/rules/rule-0002-defender-kql.yaml",
            "      title: Defender KQL Rule\n",
            "      title: Defender KQL Rule\n      severity: Low\n",
        )],
        &[],
    );
    let held = r#"{"detectionAction":{"alertTemplate":{"severity":"informational"}}}"#;
    let finding = rule(
        "microsoft_defender",
        DEFENDER_UUID,
        State::Drifted,
        json(held),
        &["detectionAction.alertTemplate.severity"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    let after = &write_back.files()[0].after;
    assert!(after.contains("      severity: Informational\n"), "{after}");
    assert!(
        after.contains("response:\n  alert_severity: High\n"),
        "the shared level stays: {after}"
    );
    assert_eq!(
        write_back.files()[0].paths[0],
        "configurations.microsoft_defender.alert.severity"
    );
}

#[test]
fn a_carbon_black_entry_of_another_rule_is_not_written_and_the_severity_is() {
    let (path, config) = carbon_black_setup();
    let (ws, _) = workspace_with(&[], &[(&path, &config)]);
    // Another rule's IOC in the rule's report.
    let held = r#"{"iocs_v2":{"99999999-2222-4333-8444-555555555555":{"values":["a"]}}}"#;
    let finding = rule(
        "carbon_black_cloud",
        CBC_UUID,
        State::Drifted,
        json(held),
        &["iocs_v2.99999999-2222-4333-8444-555555555555.values[0]"],
    );
    let write_back = plan(&ws, &[finding], &options());
    assert!(write_back.files().is_empty());
    assert_eq!(codes(&write_back), ["not_own_entry"]);
    // #3619: the report is the rule's alone, so its severity is the rule's:
    // a tenant modifier no longer puts it in a report other rules share.
    assert!(carbon_black_severity(&path, &config, None).is_empty());
    let modified = format!(
        "{config}\n[[modifiers]]\nconditions = {{ tenants = [\"prod\"] }}\nset = {{ tags = [\"x\"] }}\n"
    );
    assert!(carbon_black_severity(&path, &modified, None).is_empty());
}

fn carbon_black_setup() -> (String, String) {
    setup(
        "carbon_black_cloud",
        "url = \"https://cbc.example/\"\norg_key = \"ORG\"\nwatchlist = \"Tenant List\"\n",
    )
}

fn carbon_black_severity(path: &str, config: &str, rule_edit: Option<&str>) -> Vec<&'static str> {
    let edits: Vec<(&str, &str, &str)> = rule_edit
        .map(|block| {
            (
                "/ws/objects/rules/rule-0005-carbon-black-lucene.yaml",
                "    status: STAGING\n",
                block,
            )
        })
        .into_iter()
        .collect();
    let (ws, _) = workspace_with(&edits, &[(path, config)]);
    let finding = rule(
        "carbon_black_cloud",
        CBC_UUID,
        State::Drifted,
        json(r#"{"severity":3}"#),
        &["severity"],
    );
    codes(&plan(&ws, &[finding], &options()))
}

#[test]
fn a_configuration_that_does_not_load_refuses_the_carbon_black_severity() {
    let (path, config) = carbon_black_setup();
    // A `prefix` on a list: the configuration does not load, so whether the
    // block is shared between tenants is not known.
    let broken = format!(
        "{config}\n[[modifiers]]\nconditions = {{ tenants = [\"prod\"] }}\n[modifiers.prefix]\ntags = \"x\"\n"
    );
    let codes = carbon_black_severity(&path, &broken, Some("    status: STAGING\n    tags: [a]\n"));
    assert_eq!(codes, ["config_unreadable"]);
}

/// A drift policy check that finds `drift.toml` wrong.
struct BadPolicy;

impl opentide_workspace::validate::DriftPolicyCheck for BadPolicy {
    fn check(
        &self,
        _: &dyn opentide_workspace::FileSystem,
        _: &[std::path::PathBuf],
        _: &[String],
    ) -> Vec<opentide_workspace::validate::DriftPolicyFault> {
        vec![opentide_workspace::validate::DriftPolicyFault::new(
            "mode is no key",
        )]
    }

    fn check_text(
        &self,
        _: &str,
        _: &[String],
    ) -> Vec<opentide_workspace::validate::DriftPolicyFault> {
        Vec::new()
    }
}

#[test]
fn the_gate_runs_the_drift_policy_check_it_is_given() {
    let (ws, _) = workspace_with(&[], &[(SYSDIG_FILE, SYSDIG_TOML)]);
    let finding = sysdig_finding(
        Kind::SysdigFalcoDefinition,
        r#"{"kind":"macro","name":"user_known_shells","append":false}"#,
        r#"{"condition":"proc.name in (bash)"}"#,
    );
    let write_back = plan(&ws, &[finding], &options());
    assert_eq!(write_back.files().len(), 1);
    // Without a check the gate passes; with one, it runs what `validate` runs.
    assert!(apply_to_copy(&write_back, &ws, &GateOptions::default()).valid);
    let verdict = apply_to_copy(
        &write_back,
        &ws,
        &GateOptions {
            drift_policy: Some(&BadPolicy),
            ..GateOptions::default()
        },
    );
    assert!(!verdict.valid);
    assert!(verdict.proof.is_none());
    assert!(
        verdict
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "drift_policy_invalid"),
        "{:?}",
        verdict.diagnostics
    );
}

// Elastic's `severity` and `risk_score`: Kibana keeps them independent, and
// the compiler derives the score from the alert level unless the block sets
// `risk`.

const ELASTIC: &str = "/ws/objects/rules/rule-0009-elastic-kql.yaml";
const ELASTIC_STATUS: &str = "    status: STAGING\n";

/// The Elastic rule of the corpus with `block` lines added after its status,
/// and its plan for a tenant holding `held`, differing at `paths`.
fn elastic_level_plan(
    block: &str,
    held: &str,
    paths: &[&str],
) -> (opentide_compile::write_back::WriteBack, String) {
    let replaced = format!("{ELASTIC_STATUS}{block}");
    let edits: Vec<(&str, &str, &str)> = if block.is_empty() {
        Vec::new()
    } else {
        vec![(ELASTIC, ELASTIC_STATUS, replaced.as_str())]
    };
    let (ws, _) = workspace_with(&edits, &[]);
    let finding = rule("elastic", ELASTIC_UUID, State::Drifted, json(held), paths);
    let plan = plan(&ws, &[finding], &options());
    let text = plan
        .files()
        .first()
        .map(|file| file.after.clone())
        .unwrap_or_default();
    (plan, text)
}

fn field_codes(plan: &opentide_compile::write_back::WriteBack) -> Vec<(Option<&str>, &str)> {
    plan.not_expressible
        .iter()
        .map(|entry| (entry.field.as_deref(), entry.code))
        .collect()
}

#[test]
fn a_block_that_sets_risk_writes_the_severity_and_the_risk_score_each() {
    // Both are 1:1 fields: the level to `response.alert_severity`, the score to `risk`.
    let (plan, text) = elastic_level_plan(
        "    risk: 50\n",
        r#"{"severity":"critical","risk_score":80}"#,
        &["severity", "risk_score"],
    );
    assert_eq!(field_codes(&plan), [], "{:?}", plan.not_expressible);
    assert!(text.contains("alert_severity: Critical"), "{text}");
    assert!(text.contains("    risk: 80\n"), "{text}");
}

#[test]
fn a_block_that_sets_risk_writes_a_severity_alone() {
    let (plan, text) = elastic_level_plan(
        "    risk: 50\n",
        r#"{"severity":"medium","risk_score":50}"#,
        &["severity"],
    );
    assert_eq!(field_codes(&plan), [], "{:?}", plan.not_expressible);
    assert!(text.contains("alert_severity: Medium"), "{text}");
    assert!(text.contains("    risk: 50\n"), "{text}");
}

#[test]
fn a_held_low_is_written_as_low_when_the_block_sets_risk() {
    // `Informational` and `Low` both compile to `low`.
    let (plan, text) = elastic_level_plan(
        "    risk: 50\n",
        r#"{"severity":"low","risk_score":50}"#,
        &["severity"],
    );
    assert_eq!(field_codes(&plan), [], "{:?}", plan.not_expressible);
    assert!(text.contains("alert_severity: Low"), "{text}");
}

#[test]
fn a_risk_score_the_block_holds_as_a_table_is_written_to_its_score() {
    let (plan, text) = elastic_level_plan(
        "    risk:\n      score: 30\n      mapping:\n        - field: event.risk_score\n",
        r#"{"severity":"high","risk_score":64}"#,
        &["risk_score"],
    );
    assert_eq!(field_codes(&plan), [], "{:?}", plan.not_expressible);
    assert!(text.contains("      score: 64\n"), "{text}");
    assert!(text.contains("- field: event.risk_score"), "{text}");
}

#[test]
fn a_severity_the_block_holds_as_a_table_is_written_to_its_default() {
    let (plan, text) = elastic_level_plan(
        "    risk: 50\n    severity:\n      default: Low\n      mapping:\n        - severity: high\n          value: admin\n          field: user.name\n",
        r#"{"severity":"medium","risk_score":50}"#,
        &["severity"],
    );
    assert_eq!(field_codes(&plan), [], "{:?}", plan.not_expressible);
    assert!(text.contains("      default: Medium\n"), "{text}");
    assert!(text.contains("          value: admin\n"), "{text}");
}

#[test]
fn a_severity_the_block_holds_as_a_name_is_written_over_it() {
    let (plan, text) = elastic_level_plan(
        "    risk: 50\n    severity: Low\n",
        r#"{"severity":"critical","risk_score":50}"#,
        &["severity"],
    );
    assert_eq!(field_codes(&plan), [], "{:?}", plan.not_expressible);
    assert!(text.contains("    severity: Critical\n"), "{text}");
    assert!(
        text.contains("alert_severity: High"),
        "the shared level stays: {text}"
    );
}

#[test]
fn without_risk_a_severity_is_written_when_the_score_is_the_one_it_derives() {
    // The tenant holds critical with its derived 99: one write reproduces both.
    let (plan, text) = elastic_level_plan(
        "",
        r#"{"severity":"critical","risk_score":99}"#,
        &["severity", "risk_score"],
    );
    assert_eq!(field_codes(&plan), [], "{:?}", plan.not_expressible);
    assert!(text.contains("alert_severity: Critical"), "{text}");
    assert!(!text.contains("risk:"), "no `risk` key is added: {text}");
}

#[test]
fn without_risk_a_held_low_with_the_score_1_is_informational() {
    let (plan, text) = elastic_level_plan(
        "",
        r#"{"severity":"low","risk_score":1}"#,
        &["severity", "risk_score"],
    );
    assert_eq!(field_codes(&plan), [], "{:?}", plan.not_expressible);
    assert!(text.contains("alert_severity: Informational"), "{text}");
    let (plan, text) = elastic_level_plan(
        "",
        r#"{"severity":"low","risk_score":21}"#,
        &["severity", "risk_score"],
    );
    assert_eq!(field_codes(&plan), [], "{:?}", plan.not_expressible);
    assert!(text.contains("alert_severity: Low"), "{text}");
}

#[test]
fn without_risk_a_score_the_new_severity_does_not_derive_is_not_written() {
    // Critical would derive 99, and the tenant holds 73: no level gives both.
    let (plan, _) = elastic_level_plan(
        "",
        r#"{"severity":"critical","risk_score":73}"#,
        &["severity", "risk_score"],
    );
    assert!(plan.files().is_empty());
    assert_eq!(
        field_codes(&plan),
        [
            (Some("severity"), "derived_field"),
            (Some("risk_score"), "derived_field")
        ]
    );
    let reason = &plan.not_expressible[0].reason;
    assert!(reason.contains("derives 99"), "{reason}");
    assert!(reason.contains("risk_score 73"), "{reason}");
    // A severity alone, with the score of the old level, is the same refusal.
    let (plan, _) = elastic_level_plan(
        "",
        r#"{"severity":"critical","risk_score":73}"#,
        &["severity"],
    );
    assert!(plan.files().is_empty());
    assert_eq!(field_codes(&plan), [(Some("severity"), "derived_field")]);
}

#[test]
fn without_risk_a_score_alone_is_not_written() {
    let (plan, _) = elastic_level_plan(
        "",
        r#"{"severity":"high","risk_score":90}"#,
        &["risk_score"],
    );
    assert!(plan.files().is_empty());
    assert_eq!(field_codes(&plan), [(Some("risk_score"), "derived_field")]);
    assert!(plan.not_expressible[0].reason.contains("never does"));
}

#[test]
fn a_severity_no_level_derives_is_not_written_without_risk() {
    let (plan, _) = elastic_level_plan(
        "",
        r#"{"severity":"unknown","risk_score":10}"#,
        &["severity", "risk_score"],
    );
    assert!(plan.files().is_empty());
    assert_eq!(
        field_codes(&plan),
        [
            (Some("severity"), "derived_field"),
            (Some("risk_score"), "derived_field")
        ]
    );
}

// --- Splunk search macros ---------------------------------------------------

const SPLUNK_FILE: &str = "/ws/.opentide/configurations/platforms/splunk.toml";

const SPLUNK_TOML: &str = "\
[platform]
enabled = true

[[tenants]]
name = \"splunk-prod\"
[tenants.setup]
url = \"https://splunk.example.com\"
port = 8089
app = \"search\"

[[macros]]
name = \"corp_by_user\"
args = [\"user\"]
definition = 'index=main user=\"$user$\"'
tenants = [\"splunk-prod\"]
";

fn macro_finding() -> Finding {
    Finding {
        kind: Kind::SplunkSearchMacro,
        platform: "splunk".to_owned(),
        tenant: "splunk-prod".to_owned(),
        uuid: None,
        key: json(r#"{"app":"search","name":"corp_by_user","arity":1}"#),
        state: State::Drifted,
        held: json(r#"{"definition":"index=main user=\"$user$\" host=a"}"#),
        paths: vec!["definition".to_owned()],
    }
}

#[test]
fn a_splunk_macro_is_written_into_its_entry_when_no_layer_replaces_the_macros() {
    let (ws, _) = workspace_with(&[], &[(SPLUNK_FILE, SPLUNK_TOML)]);
    let write_back = plan(&ws, &[macro_finding()], &options());
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    assert_eq!(write_back.files().len(), 1);
    let file = &write_back.files()[0];
    assert_eq!(file.path, Path::new(SPLUNK_FILE));
    assert_eq!(
        file.after,
        SPLUNK_TOML.replace(
            "definition = 'index=main user=\"$user$\"'",
            "definition = 'index=main user=\"$user$\" host=a'"
        )
    );
}

#[test]
fn a_splunk_macro_a_configuration_layer_replaces_is_not_written() {
    // A parent instance's `splunk.toml` sets `[[macros]]`, which replace the
    // workspace file's: an edit there would not be what applies.
    let (_, fs) = workspace_with(&[], &[(SPLUNK_FILE, SPLUNK_TOML)]);
    fs.create_dir("/p/.opentide/configurations/platforms");
    fs.create_dir("/p/ws/.opentide/configurations/platforms");
    fs.write(
        "/p/.opentide/configurations/platforms/splunk.toml",
        "[[macros]]\nname = \"parent_only\"\ndefinition = 'index=p'\ntenants = [\"splunk-prod\"]\n"
            .to_owned(),
    );
    fs.write(
        "/p/ws/.opentide/configurations/platforms/splunk.toml",
        SPLUNK_TOML.to_owned(),
    );
    let layered = Workspace::open(
        fs as Arc<dyn FileSystem>,
        WsOptions {
            roots: RootOptions {
                repo: Some(PathBuf::from("/p/ws")),
                cwd: PathBuf::from("/p/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let write_back = plan(&layered, &[macro_finding()], &options());
    assert!(write_back.files().is_empty(), "{write_back:?}");
    assert_eq!(write_back.not_expressible[0].code, "layered_entry");
}

#[test]
fn a_splunk_macro_entry_without_an_app_is_in_the_tenants_app() {
    let with_key = |key: &str| Finding {
        key: json(key),
        ..macro_finding()
    };
    let custom = SPLUNK_TOML.replace("app = \"search\"", "app = \"custom\"");
    let (ws, _) = workspace_with(&[], &[(SPLUNK_FILE, custom.as_str())]);
    // The entry names no app: it is the tenant's, `custom`.
    let write_back = plan(
        &ws,
        &[with_key(
            r#"{"app":"custom","name":"corp_by_user","arity":1}"#,
        )],
        &options(),
    );
    assert_eq!(write_back.files().len(), 1, "{write_back:?}");
    // Not the app a tenant without one has, nor another.
    for key in [
        r#"{"app":"search","name":"corp_by_user","arity":1}"#,
        r#"{"app":"other","name":"corp_by_user","arity":1}"#,
        r#"{"app":"custom","name":"nope","arity":1}"#,
    ] {
        let write_back = plan(&ws, &[with_key(key)], &options());
        assert!(write_back.files().is_empty(), "{key}");
        assert_eq!(codes(&write_back), ["no_entry"], "{key}");
    }
}

#[test]
fn a_query_that_may_hold_a_compiled_exclusion_is_not_written_back() {
    let file = format!(
        "[[exclusions]]\nname = \"noise\"\nreason = \"r\"\nowner = \"soc\"\nexpires = 2001-01-01\n\
         [exclusions.conditions]\nrules = [\"{DEFENDER_UUID}\"]\n\
         [[exclusions.match.microsoft_defender]]\nfield = \"DeviceName\"\nis = \"a\"\n"
    );
    let record = format!(
        "{{\"object_uuid\": \"{DEFENDER_UUID}\", \"platforms\": {{\"microsoft_defender\": \
         {{\"prod\": [{{\"digest\": \"sha256:{}\", \"expires\": \"2001-01-01\", \
         \"name\": \"gone\", \"source\": \"rule\"}}]}}}}, \"schema\": \"exclusions.state::1.0\"}}\n",
        "0".repeat(64)
    );
    let record_path = format!("/ws/.opentide/states/exclusions/{DEFENDER_UUID}.json");
    let held = r#"{"queryCondition":{"queryText":"DeviceProcessEvents | take 2"}}"#;
    // An entry of the file, expired and so compiled no more; then an entry the
    // rule no longer has, which only the record says the tenant was sent.
    for extra in [
        (
            "/ws/.opentide/configurations/exclusions.toml",
            file.as_str(),
        ),
        (record_path.as_str(), record.as_str()),
    ] {
        let (ws, _) = workspace_with(&[], &[extra]);
        let mut finding = rule(
            "microsoft_defender",
            DEFENDER_UUID,
            State::Drifted,
            json(held),
            &["queryCondition.queryText"],
        );
        "prod".clone_into(&mut finding.tenant);
        let write_back = plan(&ws, &[finding], &options());
        assert_eq!(codes(&write_back), ["compiled_from_parts"], "{}", extra.0);
        assert!(write_back.files().is_empty(), "{}", extra.0);
    }
}
