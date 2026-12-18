//! The kind `splunk_search_macro` of `opentide drift` (drift 1.15,
//! splunk-macros-1.0 "Drift"), held against the specifications' fixtures
//! (`tests/fixtures/drift/splunk_search_macro/`, a copy of
//! `fixtures/drift/splunk_search_macro/`, synthetic):
//!
//! - **forward**: on every case the verdict is the deploy's own unchanged
//!   check ([`macros::unchanged`]), and the differences are those the
//!   fixture expects;
//! - **reverse**: for every reverse case, the held value maps to the text the
//!   fixture names (or is refused with its code), and the text written into
//!   the entry, read as deploy reads the file and mapped forward again
//!   (`Macro::from_entry`, deploy's own mapping), is what the tenant holds:
//!   the forward mapping of the reverse mapping is the identity;
//! - **write-back**: the engine writes a drifted macro's fields into its own
//!   entry of `splunk.toml` and nothing else, and refuses what the file
//!   cannot say.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::Json;
use opentide_compile::write_back::splunk::reverse;
use opentide_compile::write_back::toml::{self as toml_edit_ops, New, Op, Seg};
use opentide_compile::write_back::{self, Finding, Kind, Options, Outcome, State};
use opentide_connectors::connector::AuditState;
use opentide_connectors::splunk::kinds::{self, FIELDS, SEARCH_MACRO};
use opentide_connectors::splunk::macros::{self, HeldMacro, Macro};
use opentide_core::splunk_macros::Tenant;
use opentide_workspace::{FileSystem, MemoryFs, Options as WsOptions, RootOptions, Workspace};

fn dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/drift/splunk_search_macro")
}

fn read(path: &Path) -> serde_json::Value {
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

/// The macro a compiled fixture says the entry sends.
fn wanted(compiled: &serde_json::Value) -> Macro {
    let text = |key: &str| compiled[key].as_str().unwrap().to_owned();
    let macro_ = Macro::new(text("app"), text("name"), text("definition"))
        .with_args(
            compiled["args"]
                .as_array()
                .unwrap()
                .iter()
                .map(|arg| arg.as_str().unwrap().to_owned()),
        )
        .with_iseval(compiled["iseval"].as_bool().unwrap())
        .with_validation(text("validation"), text("errormsg"))
        .with_description(text("description"))
        .with_sharing(macros::Sharing::parse(&text("sharing")).unwrap());
    assert_eq!(
        macro_.arity(),
        usize::try_from(compiled["arity"].as_u64().unwrap()).unwrap()
    );
    macro_
}

fn compiled_of(case: &str) -> serde_json::Value {
    let meta = read(&dir().join("cases.json"));
    match meta[case]["compiled"].as_str() {
        Some(variant) => read(&dir().join(format!("compiled/{variant}.json"))),
        None => read(&dir().join("compiled.json")),
    }
}

fn case_names() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(dir().join("held"))
        .unwrap()
        .map(|entry| {
            let name = entry.unwrap().file_name().into_string().unwrap();
            name.strip_suffix(".json").unwrap().to_owned()
        })
        .collect();
    names.sort();
    names
}

/// The four members of a difference, as the fixtures hold it.
fn four(difference: &opentide_connectors::drift::Difference) -> serde_json::Value {
    let value = |json: &Option<Json>| {
        json.as_ref().map_or(serde_json::Value::Null, |json| {
            serde_json::from_str(&json.to_compact()).unwrap()
        })
    };
    serde_json::json!({
        "path": difference.path,
        "kind": difference.kind.name(),
        "expected": value(&difference.expected),
        "observed": value(&difference.observed),
    })
}

#[test]
fn splunk_search_macro_drift_is_the_deploys_check_and_explains_it() {
    let names = case_names();
    assert!(names.len() >= 14, "{} cases", names.len());
    for name in names {
        let wanted = wanted(&compiled_of(&name));
        let held = read(&dir().join(format!("held/{name}.json")));
        let answer = (!held.is_null()).then_some(&held);
        // The request carries the macro, and is read back as it.
        let request = kinds::macro_request(&wanted);
        assert_eq!(request.kind, SEARCH_MACRO);
        assert_eq!(kinds::wanted_of(&request.input).as_ref(), Some(&wanted));
        let audit = kinds::macro_audit_answer(&wanted, answer);
        // Drifted exactly when differences are listed.
        assert_eq!(
            audit.state == AuditState::Drifted,
            !audit.differences.is_empty(),
            "{name}"
        );
        // The deploy's own check, called directly beside it: drifted exactly
        // when deploy would write.
        if let Some(stanza) = answer.and_then(|answer| HeldMacro::of(answer, &wanted.identity())) {
            assert_eq!(
                audit.state == AuditState::Drifted,
                !macros::unchanged(&wanted, &stanza),
                "{name}"
            );
        } else {
            assert_eq!(audit.state, AuditState::Missing, "{name}");
        }
        let found = serde_json::json!({
            "state": audit.state.name(),
            "differences": audit.differences.iter().map(four).collect::<Vec<_>>(),
        });
        let expected = read(&dir().join(format!("expected/{name}.json")));
        assert_eq!(found, expected, "{name}");
    }
}

/// The `in_sync` answer, with *field* set to *held* where Splunk answers it.
fn answer_with(field: &str, held: &serde_json::Value) -> serde_json::Value {
    let mut answer = read(&dir().join("held/in_sync.json"));
    let entry = &mut answer["entry"][0];
    match field {
        "sharing" | "owner" => entry["acl"][field] = held.clone(),
        _ => entry["content"][field] = held.clone(),
    }
    answer
}

/// The entry of `compiled.json` as `splunk.toml` states it, for the tenant
/// `splunk-prod`, with the tenant itself.
const FILE: &str = r#"[platform]
enabled = true

[[tenants]]
name = "splunk-prod"
[tenants.setup]
url = "https://splunk.example.com"
port = 8089
app = "search"

# The organisation's macros.
[[macros]]
name = "corp_windows_process"
definition = 'index=wineventlog sourcetype="XmlWinEventLog:Security" EventCode=4688'
sharing = "global"
description = "Windows process creation events. Owner: detection engineering."
tenants = ["splunk-prod"]

[[macros]]
name = "corp_process_by_user"
args = ["user", "process"]  # call order
definition = '`corp_windows_process` user="$user$" process_name="$process$"'
validation = 'len("$process$") > 0'
errormsg = "process must not be empty"
description = "Process creations by one user on the corporate Windows hosts."
tenants = ["splunk-prod"]
"#;

fn tenants() -> Vec<Tenant> {
    vec![Tenant {
        name: "splunk-prod".to_owned(),
        app: "search".to_owned(),
    }]
}

/// The macro the entry `corp_process_by_user` of *text* sends: deploy's own
/// forward mapping of the file.
fn forward(text: &str) -> Macro {
    let read = opentide_workspace::splunk_macros::parse(text, &tenants());
    assert!(read.issues.is_empty(), "{:?}", read.issues);
    let entry = read
        .entries
        .iter()
        .find(|entry| entry.name == "corp_process_by_user")
        .unwrap();
    Macro::from_entry(entry, "search")
}

#[test]
fn the_file_sends_what_the_fixture_compiles() {
    assert_eq!(forward(FILE), wanted(&compiled_of("in_sync")));
}

#[test]
fn each_reverse_case_writes_its_text_and_compiles_back_to_what_the_tenant_holds() {
    let mut cases = 0;
    for entry in std::fs::read_dir(dir().join("reverse")).unwrap() {
        let path = entry.unwrap().path();
        let case = read(&path);
        let name = path.file_stem().unwrap().to_string_lossy().into_owned();
        let field = case["field"].as_str().unwrap();
        let answer = answer_with(field, &case["held"]);
        let wanted_before = forward(FILE);
        let stanza = HeldMacro::of(&answer, &wanted_before.identity()).unwrap();
        // What the read-back holds for the field, in the form drift reports.
        let held = kinds::held_json(&stanza);
        let mapped = reverse(field, held.get(field));
        if let Some(refused) = case["refused"].as_str() {
            assert_eq!(mapped.unwrap_err().0, refused, "{name}");
            cases += 1;
            continue;
        }
        let value = mapped.unwrap_or_else(|error| panic!("{name}: {error:?}"));
        let text = case["text"].as_str().unwrap();
        // The text the fixture names, as the entry states it.
        match &value {
            New::Text(written) => assert_eq!(written, text, "{name}"),
            New::Texts(_) | New::Bool(_) => {
                let parsed: Json = ::toml::from_str(&format!("v = {text}")).unwrap();
                let written = match &value {
                    New::Texts(items) => Json::Array(items.iter().map(Json::str).collect()),
                    New::Bool(flag) => Json::Bool(*flag),
                    New::Text(_) => unreachable!(),
                };
                assert_eq!(Some(&written), parsed.get("v"), "{name}");
            }
        }
        // Written into the entry and read as deploy reads it, the entry sends
        // what the tenant holds: no difference is left.
        let op = Op::set_or_add(
            vec![Seg::key("macros"), Seg::Index(1), Seg::key(field)],
            value,
        );
        let after = toml_edit_ops::apply(FILE, &[op]).unwrap();
        let wanted_after = forward(&after);
        assert_eq!(
            macros::differences(&wanted_after, &stanza),
            Vec::<&str>::new(),
            "{name}: {after}"
        );
        cases += 1;
    }
    assert!(cases >= 14, "{cases} cases");
}

/// Every field a difference can name has a reverse mapping or a refusal of
/// its own: none falls to `no_reverse_mapping`.
#[test]
fn every_field_a_difference_names_is_mapped_or_refused_by_name() {
    let stanza = HeldMacro::of(
        &read(&dir().join("held/in_sync.json")),
        &forward(FILE).identity(),
    )
    .unwrap();
    let held = kinds::held_json(&stanza);
    for field in FIELDS {
        if let Err((code, _)) = reverse(field, held.get(field)) {
            assert!(
                matches!(code, "follows_enabled" | "not_managed"),
                "{field}: {code}"
            );
        }
    }
}

// ---- the write-back engine ------------------------------------------------

const ROOT: &str = "/ws";
const SPLUNK: &str = "/ws/.opentide/configurations/platforms/splunk.toml";

fn workspace(text: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write(SPLUNK, text.to_owned());
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        WsOptions {
            roots: RootOptions {
                repo: Some(PathBuf::from(ROOT)),
                cwd: PathBuf::from(ROOT),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

/// The finding drift reports for the fixture case *name*, as the write-back
/// engine reads it.
fn finding(name: &str) -> Finding {
    let wanted = wanted(&compiled_of(name));
    let held = read(&dir().join(format!("held/{name}.json")));
    let audit = kinds::macro_audit_answer(&wanted, (!held.is_null()).then_some(&held));
    Finding {
        kind: Kind::parse(SEARCH_MACRO).unwrap(),
        platform: "splunk".to_owned(),
        tenant: "splunk-prod".to_owned(),
        uuid: None,
        key: kinds::macro_key(&wanted.identity()),
        state: match audit.state {
            AuditState::Drifted => State::Drifted,
            AuditState::Missing => State::Missing,
            other => panic!("{name}: {other:?}"),
        },
        held: audit.held.map_or(Json::Null, |held| held.json().clone()),
        paths: audit
            .differences
            .iter()
            .map(|difference| difference.path.clone())
            .collect(),
    }
}

fn options() -> Options {
    Options {
        date: "2026-12-17".to_owned(),
        delete: false,
    }
}

#[test]
fn a_drifted_macro_writes_its_fields_into_its_own_entry_only() {
    let ws = workspace(FILE);
    for (name, expect) in [
        (
            "definition_edited_by_hand",
            "definition = '`corp_windows_process` user=\"$user$\"'",
        ),
        ("description_edited", "description = \"Process creations.\""),
        ("args_renamed", "args = [\"user\", \"proc\"]  # call order"),
        ("iseval_turned_on", "iseval = true"),
    ] {
        let plan = write_back::plan(&ws, &[finding(name)], &options());
        assert_eq!(plan.outcome(0), Outcome::Resolved, "{name}: {plan:?}");
        let files = plan.files();
        assert_eq!(files.len(), 1, "{name}");
        assert_eq!(files[0].path, Path::new(SPLUNK));
        // A configuration file is no object: no version is bumped.
        assert_eq!(files[0].object, None);
        assert!(
            files[0].after.contains(expect),
            "{name}: {}",
            files[0].after
        );
        // The other entry, the tenant and the comments stay byte for byte.
        let before_lines: Vec<&str> = FILE.lines().collect();
        let after_lines: Vec<&str> = files[0].after.lines().collect();
        let changed = before_lines
            .iter()
            .zip(&after_lines)
            .filter(|(before, after)| before != after)
            .count()
            + before_lines.len().abs_diff(after_lines.len());
        assert_eq!(changed, 1, "{name}: {}", files[0].after);
    }
}

#[test]
fn a_cleared_validation_writes_both_fields_and_a_global_macro_its_sharing() {
    let ws = workspace(FILE);
    let plan = write_back::plan(&ws, &[finding("validation_cleared")], &options());
    assert_eq!(plan.outcome(0), Outcome::Resolved, "{plan:?}");
    let after = &plan.files()[0].after;
    assert!(after.contains("validation = ''\n"), "{after}");
    assert!(after.contains("errormsg = \"\"\n"), "{after}");
    assert_eq!(
        plan.files()[0].paths,
        ["macros[1].validation", "macros[1].errormsg"]
    );
    let plan = write_back::plan(&ws, &[finding("global_narrowed_to_app")], &options());
    assert_eq!(plan.outcome(0), Outcome::Resolved, "{plan:?}");
    assert!(plan.files()[0].after.contains("sharing = \"app\""));
}

#[test]
fn what_the_file_cannot_say_is_not_written() {
    let ws = workspace(FILE);
    // A stanza disabled by hand: the entry's `enabled` is a person's decision.
    let plan = write_back::plan(&ws, &[finding("disabled_by_hand")], &options());
    assert_eq!(plan.outcome(0), Outcome::NotExpressible { written: false });
    assert_eq!(plan.not_expressible[0].code, "follows_enabled");
    assert!(plan.files().is_empty());
    // A stanza gone from the tenant is reported, never removed.
    let plan = write_back::plan(&ws, &[finding("stanza_absent")], &options());
    assert_eq!(plan.outcome(0), Outcome::Reported);
    assert_eq!(plan.reported[0].code, "missing");
    // A private sharing and an owner other than nobody are refused, and the
    // finding's other fields are still written.
    let mut odd = finding("description_edited");
    odd.paths.extend(["sharing".to_owned(), "owner".to_owned()]);
    if let Json::Object(held) = &mut odd.held {
        held.insert("sharing".into(), Json::str("user"));
        held.insert("owner".into(), Json::str("admin"));
    }
    let plan = write_back::plan(&ws, &[odd], &options());
    assert_eq!(plan.outcome(0), Outcome::NotExpressible { written: true });
    let codes: Vec<&str> = plan
        .not_expressible
        .iter()
        .map(|entry| entry.code)
        .collect();
    assert_eq!(codes, ["outside_schema", "not_managed"]);
    assert!(plan.files()[0].after.contains("Process creations.\""));
}

#[test]
fn an_entry_shared_by_tenants_or_not_in_the_file_is_not_split_or_invented() {
    let shared = FILE.replace(
        "[[tenants]]\nname = \"splunk-prod\"",
        "[[tenants]]\nname = \"splunk-dev\"\n[tenants.setup]\nurl = \"https://dev.example.com\"\n\n[[tenants]]\nname = \"splunk-prod\"",
    )
    .replacen(
        "Process creations by one user on the corporate Windows hosts.\"\ntenants = [\"splunk-prod\"]",
        "Process creations by one user on the corporate Windows hosts.\"\ntenants = [\"splunk-prod\", \"splunk-dev\"]",
        1,
    );
    let plan = write_back::plan(
        &workspace(&shared),
        &[finding("description_edited")],
        &options(),
    );
    assert_eq!(plan.not_expressible[0].code, "shared_entry", "{plan:?}");
    assert!(plan.files().is_empty());
    // No entry of the identity: the arity is part of it.
    let other = FILE.replace("args = [\"user\", \"process\"]  # call order\n", "");
    let plan = write_back::plan(
        &workspace(&other),
        &[finding("description_edited")],
        &options(),
    );
    assert_eq!(plan.not_expressible[0].code, "no_entry", "{plan:?}");
    // An entry disabled in the file is not the one deploy sends.
    let disabled = FILE.replace(
        "errormsg = \"process must not be empty\"\n",
        "errormsg = \"process must not be empty\"\nenabled = false\n",
    );
    let plan = write_back::plan(
        &workspace(&disabled),
        &[finding("description_edited")],
        &options(),
    );
    assert_eq!(plan.not_expressible[0].code, "no_entry", "{plan:?}");
    // Two entries of one identity.
    let twice = format!(
        "{FILE}\n[[macros]]\nname = \"corp_process_by_user\"\nargs = [\"a\", \"b\"]\ndefinition = \"x\"\ntenants = [\"splunk-prod\"]\n"
    );
    let plan = write_back::plan(
        &workspace(&twice),
        &[finding("description_edited")],
        &options(),
    );
    assert_eq!(plan.not_expressible[0].code, "duplicate_entry", "{plan:?}");
    // An entry in another app is another identity.
    let elsewhere = FILE.replace(
        "errormsg = \"process must not be empty\"\n",
        "errormsg = \"process must not be empty\"\napp = \"corp_soc\"\n",
    );
    let plan = write_back::plan(
        &workspace(&elsewhere),
        &[finding("description_edited")],
        &options(),
    );
    assert_eq!(plan.not_expressible[0].code, "no_entry", "{plan:?}");
    // A key that is not `{app, name, arity}`.
    let mut bad = finding("description_edited");
    bad.key = Json::Null;
    let plan = write_back::plan(&workspace(FILE), &[bad], &options());
    assert_eq!(plan.not_expressible[0].code, "bad_key", "{plan:?}");
}

#[test]
fn a_key_the_entry_does_not_set_is_added_to_it() {
    // `corp_windows_process` sets no `iseval`: the tenant's is added.
    let global = wanted(&compiled_of("global_in_sync"));
    let mut found = finding("iseval_turned_on");
    found.key = kinds::macro_key(&global.identity());
    let plan = write_back::plan(&workspace(FILE), &[found], &options());
    assert_eq!(plan.outcome(0), Outcome::Resolved, "{plan:?}");
    let after = &plan.files()[0].after;
    assert!(
        after.contains("tenants = [\"splunk-prod\"]\niseval = true\n\n[[macros]]"),
        "{after}"
    );
    // And the entry, read as deploy reads it, now sends it.
    let read = opentide_workspace::splunk_macros::parse(after, &tenants());
    assert!(read.entries[0].iseval);
}

#[test]
fn an_entry_a_configuration_layer_replaces_is_not_written() {
    // A parent instance's `splunk.toml` sets `[[macros]]`, which replace the
    // workspace file's: an edit there would not be what applies.
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/p/.opentide/configurations/platforms");
    fs.create_dir("/p/ws/.opentide/configurations/platforms");
    fs.create_dir("/p/ws/objects/rules");
    fs.write(
        "/p/.opentide/configurations/platforms/splunk.toml",
        "[[macros]]\nname = \"parent_only\"\ndefinition = 'index=p'\ntenants = [\"splunk-prod\"]\n"
            .to_owned(),
    );
    fs.write(
        "/p/ws/.opentide/configurations/platforms/splunk.toml",
        FILE.to_owned(),
    );
    let ws = Workspace::open(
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
    let plan = write_back::plan(&ws, &[finding("definition_edited_by_hand")], &options());
    assert!(plan.files().is_empty(), "{plan:?}");
    assert_eq!(plan.not_expressible[0].code, "layered_entry", "{plan:?}");
}
