//! The name-keyed inflight records: the specification's fixtures, each rule
//! of the schemas and of the fixture script, and the records' own operations.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use serde_json::{Value, json};

use super::super::Forge;
use super::*;
use crate::fs::{DirEntry, EntryKind, MemoryFs, WriteError};

const WS: &str = "/ws";
const FALCO_FILE: &str = "sysdig-eu3.json";
const MACROS_FILE: &str = "splunk-prod.json";
const SHAPE: &str = "deployment_state_shape";

fn fixtures(platform: &str, sub: &str) -> Vec<(String, String)> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance")
        .join(format!("specifications-inflight-{platform}"))
        .join(sub);
    let mut out: Vec<(String, String)> = std::fs::read_dir(&folder)
        .expect("the fixtures folder")
        .map(|entry| {
            let path = entry.expect("an entry").path();
            (
                path.file_name()
                    .expect("a name")
                    .to_string_lossy()
                    .into_owned(),
                std::fs::read_to_string(&path).expect("a fixture"),
            )
        })
        .collect();
    out.sort();
    out
}

fn valid_text(platform: &str) -> String {
    let mut valid = fixtures(platform, "valid");
    assert_eq!(valid.len(), 1, "{platform}: one valid fixture");
    valid.remove(0).1
}

/// The valid fixture of *platform* with *edit* applied, as JSON text.
fn edited(platform: &str, edit: impl FnOnce(&mut Value)) -> String {
    let mut value: Value = serde_json::from_str(&valid_text(platform)).expect("json");
    edit(&mut value);
    serde_json::to_string_pretty(&value).expect("serialises")
}

/// *value*'s member *name*, removed.
fn remove(value: &mut Value, name: &str) {
    value.as_object_mut().expect("an object").remove(name);
}

fn falco_path(file: &str) -> PathBuf {
    falco_record_dir(Path::new(WS)).join(file)
}

fn macros_path(file: &str) -> PathBuf {
    macros_record_dir(Path::new(WS)).join(file)
}

fn falco_error(file: &str, text: &str) -> StateError {
    FalcoRecord::from_file(&falco_path(file), text).expect_err(text)
}

fn macros_error(file: &str, text: &str) -> StateError {
    MacrosRecord::from_file(&macros_path(file), text).expect_err(text)
}

fn pr(number: u64) -> Change {
    Change {
        forge: Forge::GitHub,
        number,
        url: format!("https://example.test/{number}"),
        version: None,
        recorded_at: "2026-12-21T10:00:00+00:00".to_owned(),
        merged: false,
    }
}

fn key(kind: Kind, name: &str, append: bool) -> Key {
    Key {
        kind,
        name: name.to_owned(),
        append,
    }
}

fn mkey(app: &str, name: &str, arity: u64) -> MacroKey {
    MacroKey {
        app: app.to_owned(),
        name: name.to_owned(),
        arity,
    }
}

/// A filesystem that remembers what was written and removed, and how.
struct Recording {
    inner: MemoryFs,
    calls: Mutex<Vec<String>>,
}

impl Recording {
    fn new() -> Self {
        Self {
            inner: MemoryFs::new(),
            calls: Mutex::new(Vec::new()),
        }
    }

    fn calls(&self) -> Vec<String> {
        self.calls.lock().expect("lock").clone()
    }

    fn note(&self, call: String) {
        self.calls.lock().expect("lock").push(call);
    }
}

impl FileSystem for Recording {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.inner.read(path)
    }
    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        self.inner.kind(path)
    }
    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        self.inner.read_dir(path)
    }
    fn resolve(&self, path: &Path) -> PathBuf {
        self.inner.resolve(path)
    }
}

impl WriteFs for Recording {
    fn replace(&self, path: &Path, before: &[u8], after: &[u8]) -> Result<(), WriteError> {
        self.note(format!("replace {}", path.display()));
        self.inner.replace(path, before, after)
    }
    fn write_durable(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.note(format!("write_durable {}", path.display()));
        self.inner.write_durable(path, bytes)
    }
    fn remove_durable(&self, path: &Path) -> io::Result<()> {
        self.note(format!("remove_durable {}", path.display()));
        self.inner.remove_durable(path)
    }
    fn rename_file(&self, from: &Path, to: &Path) -> io::Result<()> {
        self.note(format!("rename {}", from.display()));
        self.inner.rename_file(from, to)
    }
    fn same_file(&self, a: &Path, b: &Path) -> bool {
        self.inner.same_file(a, b)
    }
}

// ---- The fixtures. ----

#[test]
fn the_falco_fixture_loads_and_renders_back_byte_for_byte() {
    let text = valid_text("sysdig-falco");
    let fs = MemoryFs::new();
    fs.write(falco_path(FALCO_FILE), text.as_str());
    let record = FalcoRecord::load(&fs, Path::new(WS), "sysdig-eu3").expect("loads");
    assert!(record.exists);
    assert_eq!(record.tenant, "sysdig-eu3");
    assert_eq!(record.path, falco_path(FALCO_FILE));
    assert_eq!(record.render().expect("renders"), text);
    assert_eq!(
        FalcoRecord::from_file(&falco_path(FALCO_FILE), &text).expect("parses"),
        record
    );
    assert!(record.extra.is_empty());
    assert!(!record.is_empty());
}

#[test]
fn the_falco_fixture_holds_what_it_says() {
    let record =
        FalcoRecord::from_file(&falco_path(FALCO_FILE), &valid_text("sysdig-falco")).expect("ok");
    let keys: Vec<(&str, &str, bool)> = record
        .entries
        .iter()
        .map(|entry| {
            (
                entry.key.kind.as_str(),
                entry.key.name.as_str(),
                entry.key.append,
            )
        })
        .collect();
    assert_eq!(
        keys,
        [
            ("list", "ci_runners", false),
            ("macro", "ci_build_container", false),
            (
                "macro",
                "user_expected_terminal_shell_in_container_conditions",
                true
            ),
        ]
    );
    let ids: Vec<(&str, Option<u64>)> = record
        .entries
        .iter()
        .map(|entry| (entry.id.as_str(), entry.version))
        .collect();
    assert_eq!(ids, [("7311", Some(2)), ("7320", None), ("7302", Some(1))]);
    let first = &record.entries[0].changes;
    assert_eq!(
        first
            .iter()
            .map(|change| (change.forge, change.number, change.merged))
            .collect::<Vec<_>>(),
        [(Forge::GitHub, 41, false), (Forge::GitLab, 7, false)]
    );
    assert!(first.iter().all(|change| change.version.is_none()));
    assert!(record.entries[2].changes[0].merged);
    assert_eq!(
        record.duplicates,
        [FalcoId::new(
            key(Kind::Macro, "ci_build_container", false),
            "7299"
        )]
    );
    assert_eq!(
        record.displaced,
        [FalcoId::new(key(Kind::List, "ci_runners", false), "7090")]
    );
}

#[test]
fn the_macros_fixture_loads_and_renders_back_byte_for_byte() {
    let text = valid_text("splunk-macros");
    let fs = MemoryFs::new();
    fs.write(macros_path(MACROS_FILE), text.as_str());
    let record = MacrosRecord::load(&fs, Path::new(WS), "splunk-prod").expect("loads");
    assert!(record.exists);
    assert_eq!(record.tenant, "splunk-prod");
    assert_eq!(record.path, macros_path(MACROS_FILE));
    assert_eq!(record.render().expect("renders"), text);
    assert_eq!(
        MacrosRecord::from_file(&macros_path(MACROS_FILE), &text).expect("parses"),
        record
    );
    assert!(record.extra.is_empty());
}

#[test]
fn the_macros_fixture_holds_what_it_says() {
    let record = MacrosRecord::from_file(&macros_path(MACROS_FILE), &valid_text("splunk-macros"))
        .expect("ok");
    assert_eq!(record.entries.len(), 2);
    let first = &record.entries[0];
    assert_eq!(first.key, mkey("search", "corp_process_by_user", 2));
    assert_eq!(first.owner, "nobody");
    assert_eq!(first.sharing, Sharing::App);
    assert_eq!(first.updated.as_deref(), Some("2026-12-21T10:15:00+00:00"));
    assert_eq!(
        first
            .changes
            .iter()
            .map(|change| (change.forge, change.number, change.merged))
            .collect::<Vec<_>>(),
        [(Forge::GitHub, 41, false), (Forge::GitLab, 7, false)]
    );
    let second = &record.entries[1];
    assert_eq!(second.key, mkey("search", "corp_windows_process", 0));
    assert_eq!(second.sharing, Sharing::Global);
    assert!(second.changes[0].merged);
    assert!(second.changes.iter().all(|change| change.version.is_none()));
}

/// What the specification's fixture script expects of each invalid Falco
/// file (`EXPECTED_INVALID["sysdig-falco"]`): the file name it is checked
/// under, and a fragment of the message of its own defect. Every one fails
/// `deployment_state_shape`, so the code alone would not tell a file that
/// fails for another fault.
fn falco_expected(name: &str) -> (&'static str, &'static str) {
    match name {
        "bad-change-platform.json" => (FALCO_FILE, "entries[0].changes[0].platform"),
        "bad-schema.json" => (FALCO_FILE, "has schema \"sysdig.falco.state::1.0\""),
        "change-with-version.json" => (
            FALCO_FILE,
            "entries[0].changes[0] has the unknown key \"version\"",
        ),
        "duplicate-change.json" => (FALCO_FILE, "entries[0].changes[1] repeats a change"),
        "duplicate-key.json" => (FALCO_FILE, "entries[3] is out of order"),
        "duplicates-holds-entry-id.json" => (FALCO_FILE, "duplicates[0] is the id of an entry"),
        "empty-displaced.json" => (FALCO_FILE, "displaced is an empty list"),
        "entry-empty-changes.json" => (FALCO_FILE, "entries[2].changes is an empty list"),
        "entry-missing-id.json" => (FALCO_FILE, "entries[1] has no id"),
        "entry-without-changes.json" => (FALCO_FILE, "entries[2] has no changes"),
        "id-under-two-keys.json" => (FALCO_FILE, "entries[1] binds the id of entries[0]"),
        "merged-false.json" => (
            FALCO_FILE,
            "entries[2].changes[0].merged is only written as true",
        ),
        "tenant-mismatch.json" => ("sysdig-us2.json", "records tenant \"sysdig-eu3\""),
        "unsorted-changes.json" => (FALCO_FILE, "entries[0].changes[1] is out of order"),
        "unsorted-duplicates.json" => (FALCO_FILE, "duplicates[1] is out of order"),
        "unsorted-entries.json" => (FALCO_FILE, "entries[1] is out of order"),
        other => panic!("{other}: no expected defect in the specification's script"),
    }
}

/// The same for the Splunk macros files (`EXPECTED_INVALID["splunk-macros"]`).
fn macros_expected(name: &str) -> (&'static str, &'static str) {
    match name {
        "bad-change-platform.json" => (MACROS_FILE, "entries[0].changes[0].platform"),
        "bad-schema.json" => (MACROS_FILE, "has schema \"splunk.macros.state::1.0\""),
        "change-with-version.json" => (
            MACROS_FILE,
            "entries[0].changes[0] has the unknown key \"version\"",
        ),
        "duplicate-change.json" => (MACROS_FILE, "entries[0].changes[1] repeats a change"),
        "duplicate-key.json" => (MACROS_FILE, "entries[2] repeats an identity"),
        "duplicates-key.json" => (MACROS_FILE, "has duplicates, which a macro has none of"),
        "entry-empty-changes.json" => (MACROS_FILE, "entries[1].changes is an empty list"),
        "entry-without-changes.json" => (MACROS_FILE, "entries[1] has no changes"),
        "merged-false.json" => (
            MACROS_FILE,
            "entries[1].changes[0].merged is only written as true",
        ),
        "tenant-mismatch.json" => ("splunk-es.json", "records tenant \"splunk-prod\""),
        "unsorted-changes.json" => (MACROS_FILE, "entries[0].changes[1] is out of order"),
        "unsorted-entries.json" => (MACROS_FILE, "entries[1] is out of order"),
        other => panic!("{other}: no expected defect in the specification's script"),
    }
}

#[test]
fn every_invalid_falco_fixture_fails_with_its_code_and_names_the_file() {
    let invalid = fixtures("sysdig-falco", "invalid");
    assert_eq!(invalid.len(), 16);
    for (name, text) in invalid {
        let (file, fragment) = falco_expected(&name);
        let fs = MemoryFs::new();
        fs.write(falco_path(file), text.as_str());
        let tenant = file.trim_end_matches(".json");
        for error in [
            FalcoRecord::load(&fs, Path::new(WS), tenant).expect_err(&name),
            falco_error(file, &text),
        ] {
            assert_eq!(error.code, SHAPE, "{name}: {error}");
            assert!(error.message.contains(file), "{name}: {}", error.message);
            // Its own defect, not a second fault the file carries.
            assert!(
                error.message.contains(fragment),
                "{name}: {fragment:?} not in {:?}",
                error.message
            );
        }
    }
}

#[test]
fn every_invalid_macros_fixture_fails_with_its_code_and_names_the_file() {
    let invalid = fixtures("splunk-macros", "invalid");
    assert_eq!(invalid.len(), 12);
    for (name, text) in invalid {
        let (file, fragment) = macros_expected(&name);
        let fs = MemoryFs::new();
        fs.write(macros_path(file), text.as_str());
        let tenant = file.trim_end_matches(".json");
        for error in [
            MacrosRecord::load(&fs, Path::new(WS), tenant).expect_err(&name),
            macros_error(file, &text),
        ] {
            assert_eq!(error.code, SHAPE, "{name}: {error}");
            assert!(error.message.contains(file), "{name}: {}", error.message);
            // Its own defect, not a second fault the file carries.
            assert!(
                error.message.contains(fragment),
                "{name}: {fragment:?} not in {:?}",
                error.message
            );
        }
    }
}

/// A rule broken in a record: what it is, the text, and what the message says.
type Case = (&'static str, String, &'static str);

/// Each case fails with `deployment_state_shape` and its fragment.
fn assert_rejected(cases: Vec<Case>, error_of: impl Fn(&str) -> StateError) {
    for (what, text, fragment) in cases {
        let error = error_of(&text);
        assert_eq!(error.code, SHAPE, "{what}");
        assert!(
            error.message.contains(fragment),
            "{what}: {fragment:?} not in {:?}",
            error.message
        );
    }
}

// Each rule is also held on its own, on the valid file edited: the
// specification's invalid files reach only the first defect the reader meets.
#[test]
#[expect(clippy::too_many_lines, reason = "a table of cases")]
fn a_falco_record_that_breaks_one_rule_fails_with_that_rule_in_the_message() {
    let falco = |edit: fn(&mut Value)| edited("sysdig-falco", edit);
    let cases: Vec<Case> = vec![
        (
            "bad schema",
            falco(|v| v["schema"] = json!("sysdig.falco.state::1.0")),
            "has schema \"sysdig.falco.state::1.0\", expected \"sysdig.falco.inflight::1.0\"",
        ),
        (
            "no schema",
            falco(|v| remove(v, "schema")),
            "has schema null",
        ),
        (
            "a change with a version",
            falco(|v| v["entries"][0]["changes"][0]["version"] = json!(2)),
            "unknown key \"version\"",
        ),
        (
            "an unknown platform of a change",
            falco(|v| v["entries"][0]["changes"][0]["platform"] = json!("bitbucket")),
            "not github, gitlab or azure",
        ),
        (
            "merged false",
            falco(|v| v["entries"][2]["changes"][0]["merged"] = json!(false)),
            "merged is only written as true",
        ),
        (
            "changes out of order",
            falco(|v| {
                v["entries"][0]["changes"]
                    .as_array_mut()
                    .expect("list")
                    .reverse();
            }),
            "entries[0].changes[1] is out of order",
        ),
        (
            "a repeated change",
            falco(|v| {
                let first = v["entries"][0]["changes"][0].clone();
                v["entries"][0]["changes"][1] = first;
            }),
            "entries[0].changes[1] repeats a change",
        ),
        (
            "an empty changes list",
            falco(|v| v["entries"][1]["changes"] = json!([])),
            "entries[1].changes is an empty list",
        ),
        (
            "no changes",
            falco(|v| remove(&mut v["entries"][1], "changes")),
            "entries[1] has no changes",
        ),
        (
            "no id",
            falco(|v| remove(&mut v["entries"][1], "id")),
            "entries[1] has no id",
        ),
        (
            "an id that is a number",
            falco(|v| v["entries"][1]["id"] = json!(7320)),
            "entries[1].id is a number, not a string",
        ),
        (
            "an id with a leading zero",
            falco(|v| v["entries"][1]["id"] = json!("07320")),
            "entries[1] has id \"07320\"",
        ),
        (
            "a name that is no Falco name",
            falco(|v| v["entries"][1]["name"] = json!("9lives")),
            "no Falco name",
        ),
        (
            "an unknown kind",
            falco(|v| v["entries"][1]["kind"] = json!("rule")),
            "neither \"macro\" nor \"list\"",
        ),
        (
            "append that is not a boolean",
            falco(|v| v["entries"][1]["append"] = json!("no")),
            "entries[1].append is a string, not a boolean",
        ),
        (
            "version 0",
            falco(|v| v["entries"][0]["version"] = json!(0)),
            "entries[0].version is not an integer of at least 1",
        ),
        (
            "a negative version",
            falco(|v| v["entries"][0]["version"] = json!(-1)),
            "entries[0].version is not a non-negative integer",
        ),
        (
            "an unknown key of an entry",
            falco(|v| v["entries"][0]["extra"] = json!(1)),
            "entries[0] has the unknown key \"extra\"",
        ),
        (
            "an entry that is not an object",
            falco(|v| v["entries"][0] = json!("x")),
            "entries[0] is a string, not an object",
        ),
        (
            "entries out of order",
            falco(|v| v["entries"].as_array_mut().expect("list").swap(0, 1)),
            "entries[1] is out of order",
        ),
        (
            "an append before its base",
            falco(|v| {
                let mut base = v["entries"][2].clone();
                base["append"] = json!(false);
                v["entries"].as_array_mut().expect("list").push(base);
            }),
            "entries[3] is out of order",
        ),
        (
            "a repeated key",
            falco(|v| {
                let mut twin = v["entries"][1].clone();
                twin["id"] = json!("7321");
                v["entries"].as_array_mut().expect("list").insert(2, twin);
            }),
            "entries[2] repeats a key",
        ),
        (
            "entries that are not a list",
            falco(|v| v["entries"] = json!({})),
            "entries is an object, not a list",
        ),
        (
            "no entries",
            falco(|v| remove(v, "entries")),
            "has no entries list",
        ),
        (
            "an empty displaced",
            falco(|v| v["displaced"] = json!([])),
            "displaced is an empty list",
        ),
        (
            "an empty duplicates",
            falco(|v| v["duplicates"] = json!([])),
            "duplicates is an empty list",
        ),
        (
            "duplicates that is not a list",
            falco(|v| v["duplicates"] = json!("x")),
            "duplicates is a string, not a list",
        ),
        (
            "duplicates out of order",
            falco(|v| {
                v["duplicates"] = json!([
                    {"append": false, "id": "7100", "kind": "macro", "name": "b"},
                    {"append": false, "id": "7101", "kind": "list", "name": "z"}
                ]);
            }),
            "duplicates[1] is out of order",
        ),
        (
            "duplicates ordered by id as text",
            falco(|v| {
                v["duplicates"] = json!([
                    {"append": false, "id": "9", "kind": "macro", "name": "b"},
                    {"append": false, "id": "10", "kind": "macro", "name": "b"}
                ]);
            }),
            "duplicates[1] is out of order",
        ),
        (
            "a repeated displaced id",
            falco(|v| {
                let item = v["displaced"][0].clone();
                v["displaced"].as_array_mut().expect("list").push(item);
            }),
            "displaced[1] repeats an id",
        ),
        (
            "a duplicate that is an entry's id",
            falco(|v| v["duplicates"][0]["id"] = json!("7320")),
            "duplicates[0] is the id of an entry",
        ),
        (
            "a displaced id that is an entry's id",
            falco(|v| v["displaced"][0]["id"] = json!("7311")),
            "displaced[0] is the id of an entry",
        ),
        (
            "a displaced item with a bad id",
            falco(|v| v["displaced"][0]["id"] = json!("x")),
            "displaced[0] has id \"x\"",
        ),
        (
            "a displaced item with an unknown key",
            falco(|v| v["displaced"][0]["version"] = json!(1)),
            "displaced[0] has the unknown key \"version\"",
        ),
        (
            "a displaced item with no kind",
            falco(|v| remove(&mut v["displaced"][0], "kind")),
            "displaced[0] has no kind",
        ),
        (
            "a record that holds nothing",
            falco(|v| {
                remove(v, "displaced");
                remove(v, "duplicates");
                v["entries"] = json!([]);
            }),
            "holds no entry, duplicate or displaced id",
        ),
        (
            "a tenant that is not a string",
            falco(|v| v["tenant"] = json!(3)),
            "tenant is a number, not a string",
        ),
        ("no tenant", falco(|v| remove(v, "tenant")), "has no tenant"),
        (
            "text that is not JSON",
            "{".to_owned(),
            "cannot be read as JSON",
        ),
        (
            "JSON that is not an object",
            "[]".to_owned(),
            "is not a JSON object",
        ),
    ];
    assert_rejected(cases, |text| falco_error(FALCO_FILE, text));
    // The tenant is the file's stem.
    let error = falco_error("sysdig-us2.json", &valid_text("sysdig-falco"));
    assert!(
        error
            .message
            .contains("records tenant \"sysdig-eu3\", but its file name is \"sysdig-us2\"")
    );
    // The file is named <tenant>.json.
    let error = falco_error("sysdig-eu3.txt", &valid_text("sysdig-falco"));
    assert!(error.message.contains("is not named <tenant>.json"));
    // A tenant is a name, trimmed.
    let padded = edited("sysdig-falco", |v| v["tenant"] = json!(" sysdig-eu3"));
    let error = falco_error(" sysdig-eu3.json", &padded);
    assert!(error.message.contains("surrounding white space"));
}

#[test]
#[expect(clippy::too_many_lines, reason = "a table of cases")]
fn a_macros_record_that_breaks_one_rule_fails_with_that_rule_in_the_message() {
    let macros = |edit: fn(&mut Value)| edited("splunk-macros", edit);
    let cases: Vec<Case> = vec![
        (
            "bad schema",
            macros(|v| v["schema"] = json!("splunk.macros.state::1.0")),
            "has schema \"splunk.macros.state::1.0\", expected \"splunk.macros.inflight::1.0\"",
        ),
        (
            "a change with a version",
            macros(|v| v["entries"][0]["changes"][0]["version"] = json!(1)),
            "unknown key \"version\"",
        ),
        (
            "an unknown platform of a change",
            macros(|v| v["entries"][0]["changes"][0]["platform"] = json!("bitbucket")),
            "not github, gitlab or azure",
        ),
        (
            "merged false",
            macros(|v| v["entries"][1]["changes"][0]["merged"] = json!(false)),
            "merged is only written as true",
        ),
        (
            "changes out of order",
            macros(|v| {
                v["entries"][0]["changes"]
                    .as_array_mut()
                    .expect("list")
                    .reverse();
            }),
            "entries[0].changes[1] is out of order",
        ),
        (
            "a repeated change",
            macros(|v| {
                let first = v["entries"][0]["changes"][0].clone();
                v["entries"][0]["changes"][1] = first;
            }),
            "entries[0].changes[1] repeats a change",
        ),
        (
            "an empty changes list",
            macros(|v| v["entries"][1]["changes"] = json!([])),
            "entries[1].changes is an empty list",
        ),
        (
            "no changes",
            macros(|v| remove(&mut v["entries"][1], "changes")),
            "entries[1] has no changes",
        ),
        (
            "an app with white space",
            macros(|v| v["entries"][1]["app"] = json!("my app")),
            "entries[1].app \"my app\" is not a non-empty string without white space",
        ),
        (
            "an empty app",
            macros(|v| v["entries"][1]["app"] = json!("")),
            "entries[1].app \"\" is not a non-empty string",
        ),
        (
            "no app",
            macros(|v| remove(&mut v["entries"][1], "app")),
            "entries[1] has no app",
        ),
        (
            "a name with a dot",
            macros(|v| v["entries"][1]["name"] = json!("a.b")),
            "entries[1].name \"a.b\" is not a macro name",
        ),
        (
            "an empty name",
            macros(|v| v["entries"][1]["name"] = json!("")),
            "entries[1].name \"\" is not a macro name",
        ),
        (
            "a negative arity",
            macros(|v| v["entries"][1]["arity"] = json!(-1)),
            "entries[1].arity is not a non-negative integer",
        ),
        (
            "an arity that is a string",
            macros(|v| v["entries"][1]["arity"] = json!("0")),
            "entries[1].arity is not a non-negative integer",
        ),
        (
            "no arity",
            macros(|v| remove(&mut v["entries"][1], "arity")),
            "entries[1] has no arity",
        ),
        (
            "an owner other than nobody",
            macros(|v| v["entries"][1]["owner"] = json!("admin")),
            "entries[1].owner \"admin\" is not \"nobody\"",
        ),
        (
            "no owner",
            macros(|v| remove(&mut v["entries"][1], "owner")),
            "entries[1] has no owner",
        ),
        (
            "a private sharing",
            macros(|v| v["entries"][1]["sharing"] = json!("user")),
            "entries[1].sharing \"user\" is neither \"app\" nor \"global\"",
        ),
        (
            "an empty updated",
            macros(|v| v["entries"][1]["updated"] = json!("")),
            "entries[1].updated is not a non-empty string",
        ),
        (
            "an updated that is a number",
            macros(|v| v["entries"][1]["updated"] = json!(5)),
            "entries[1].updated is a number, not a string",
        ),
        (
            "an unknown key of an entry",
            macros(|v| v["entries"][0]["extra"] = json!(1)),
            "entries[0] has the unknown key \"extra\"",
        ),
        (
            "entries out of order by name",
            macros(|v| v["entries"].as_array_mut().expect("list").reverse()),
            "entries[1] is out of order (sorted by app, name, then arity)",
        ),
        (
            "entries out of order by app",
            macros(|v| v["entries"][0]["app"] = json!("zzz")),
            "entries[1] is out of order",
        ),
        (
            "entries out of order by arity",
            macros(|v| {
                let mut higher = v["entries"][1].clone();
                higher["arity"] = json!(3);
                let mut lower = v["entries"][1].clone();
                lower["arity"] = json!(1);
                let list = v["entries"].as_array_mut().expect("list");
                list.truncate(1);
                list.push(higher);
                list.push(lower);
            }),
            "entries[2] is out of order",
        ),
        (
            "a repeated identity",
            macros(|v| {
                let twin = v["entries"][1].clone();
                v["entries"].as_array_mut().expect("list").push(twin);
            }),
            "entries[2] repeats an identity",
        ),
        (
            "a duplicates list",
            macros(|v| {
                v["duplicates"] = json!([{"app": "search", "arity": 0, "name": "x"}]);
            }),
            "has duplicates",
        ),
        (
            "a displaced list",
            macros(|v| v["displaced"] = json!([])),
            "has displaced",
        ),
        (
            "no entries",
            macros(|v| v["entries"] = json!([])),
            "holds no entry",
        ),
        (
            "entries that are not a list",
            macros(|v| v["entries"] = json!(null)),
            "entries is null, not a list",
        ),
    ];
    assert_rejected(cases, |text| macros_error(MACROS_FILE, text));
    let error = macros_error("splunk-es.json", &valid_text("splunk-macros"));
    assert!(
        error
            .message
            .contains("records tenant \"splunk-prod\", but its file name is \"splunk-es\"")
    );
}

#[test]
fn a_record_with_only_a_displaced_or_duplicate_id_is_valid() {
    for member in ["displaced", "duplicates"] {
        let text = edited("sysdig-falco", |v| {
            let kept = v[member].clone();
            remove(v, "displaced");
            remove(v, "duplicates");
            v["entries"] = json!([]);
            v[member] = kept;
        });
        let record = FalcoRecord::from_file(&falco_path(FALCO_FILE), &text).expect(member);
        assert!(record.entries.is_empty(), "{member}");
        assert!(!record.is_empty(), "{member}");
        let rendered = record.render().expect("renders");
        assert!(rendered.contains("\"entries\": []"), "{member}");
        assert_eq!(
            FalcoRecord::from_file(&falco_path(FALCO_FILE), &rendered).expect("again"),
            record,
            "{member}"
        );
    }
}

#[test]
fn an_id_may_repeat_under_another_key_or_beside_an_entry_of_another_id() {
    // Only the same key and the same id as an entry is refused.
    let text = edited("sysdig-falco", |v| v["duplicates"][0]["id"] = json!("7311"));
    let record = FalcoRecord::from_file(&falco_path(FALCO_FILE), &text).expect("valid");
    assert_eq!(record.duplicates[0].id, "7311");
    let text = edited("sysdig-falco", |v| {
        v["displaced"][0]["append"] = json!(true);
        v["displaced"][0]["id"] = json!("7311");
    });
    FalcoRecord::from_file(&falco_path(FALCO_FILE), &text).expect("valid");
}

#[test]
fn unknown_root_keys_are_kept_as_written_in_both_records() {
    let text = edited("sysdig-falco", |v| v["note"] = json!({"b": 1, "a": [2]}));
    let record = FalcoRecord::from_file(&falco_path(FALCO_FILE), &text).expect("valid");
    assert_eq!(record.extra["note"], json!({"a": [2], "b": 1}));
    assert_eq!(record.extra.len(), 1);
    let rendered = record.render().expect("renders");
    assert!(rendered.contains("\"note\": {\n    \"a\": ["));
    let back = FalcoRecord::from_file(&falco_path(FALCO_FILE), &rendered).expect("again");
    assert_eq!(back.extra, record.extra);
    let text = edited("splunk-macros", |v| v["note"] = json!("kept"));
    let record = MacrosRecord::from_file(&macros_path(MACROS_FILE), &text).expect("valid");
    assert_eq!(record.extra["note"], json!("kept"));
    assert_eq!(record.extra.len(), 1);
    let rendered = record.render().expect("renders");
    assert!(rendered.contains("\"note\": \"kept\""));
}

// ---- Loading. ----

#[test]
fn a_missing_file_is_an_empty_record_and_a_bad_tenant_names_no_file() {
    let fs = MemoryFs::new();
    let record = FalcoRecord::load(&fs, Path::new(WS), "sysdig-eu3").expect("empty");
    assert!(!record.exists);
    assert!(record.is_empty());
    assert_eq!(record.path, falco_path(FALCO_FILE));
    assert_eq!(record.tenant, "sysdig-eu3");
    assert!(record.entries.is_empty() && record.duplicates.is_empty());
    assert!(record.displaced.is_empty() && record.extra.is_empty());
    let record = MacrosRecord::load(&fs, Path::new(WS), "splunk-prod").expect("empty");
    assert!(!record.exists);
    assert!(record.is_empty());
    assert_eq!(record.path, macros_path(MACROS_FILE));
    assert!(record.entries.is_empty() && record.extra.is_empty());
    for tenant in ["", " a", "a ", "a/b", "..", ".", "a\\b", "../x", "a\0b"] {
        let error = FalcoRecord::load(&fs, Path::new(WS), tenant).expect_err(tenant);
        assert_eq!(error.code, SHAPE, "{tenant:?}");
        let error = MacrosRecord::load(&fs, Path::new(WS), tenant).expect_err(tenant);
        assert_eq!(error.code, SHAPE, "{tenant:?}");
    }
    // Dots, dashes and spaces inside a name are a name.
    for tenant in ["a.b", "a b", "a-b_c", "..a"] {
        assert!(
            FalcoRecord::load(&fs, Path::new(WS), tenant).is_ok(),
            "{tenant}"
        );
        assert!(
            MacrosRecord::load(&fs, Path::new(WS), tenant).is_ok(),
            "{tenant}"
        );
    }
}

#[test]
fn a_directory_in_place_of_the_file_is_not_a_record() {
    let fs = MemoryFs::new();
    fs.create_dir(falco_path(FALCO_FILE));
    let record = FalcoRecord::load(&fs, Path::new(WS), "sysdig-eu3").expect("not a file");
    assert!(!record.exists);
}

#[test]
fn a_file_that_cannot_be_read_as_text_is_a_shape_error() {
    let fs = MemoryFs::new();
    fs.write(falco_path(FALCO_FILE), vec![0xff, 0xfe, 0xfd]);
    let error = FalcoRecord::load(&fs, Path::new(WS), "sysdig-eu3").expect_err("not utf-8");
    assert_eq!(error.code, SHAPE);
    assert!(error.message.contains("cannot be read as JSON"));
    fs.write(macros_path(MACROS_FILE), vec![0xff]);
    let error = MacrosRecord::load(&fs, Path::new(WS), "splunk-prod").expect_err("not utf-8");
    assert_eq!(error.code, SHAPE);
    assert!(error.message.contains("cannot be read as JSON"));
}

// ---- The Falco record's operations. ----

fn empty_falco() -> FalcoRecord {
    FalcoRecord::load(&MemoryFs::new(), Path::new(WS), "sysdig-eu3").expect("empty")
}

fn falco_keys(record: &FalcoRecord) -> Vec<(Kind, &str, bool)> {
    record
        .entries
        .iter()
        .map(|entry| (entry.key.kind, entry.key.name.as_str(), entry.key.append))
        .collect()
}

#[test]
fn falco_bind_keeps_the_entries_sorted_whatever_the_order_it_is_called_in() {
    let mut record = empty_falco();
    let bound = [
        (Kind::Macro, "b", true),
        (Kind::List, "z", false),
        (Kind::Macro, "b", false),
        (Kind::Macro, "a", false),
        (Kind::List, "a", true),
        (Kind::Macro, "c", false),
    ];
    for (index, (kind, name, append)) in bound.iter().enumerate() {
        record
            .bind(&key(*kind, name, *append), &index.to_string(), None, pr(1))
            .expect("binds");
    }
    assert_eq!(
        falco_keys(&record),
        [
            (Kind::List, "a", true),
            (Kind::List, "z", false),
            (Kind::Macro, "a", false),
            (Kind::Macro, "b", false),
            (Kind::Macro, "b", true),
            (Kind::Macro, "c", false),
        ]
    );
    assert!(record.validate().is_ok());
    // Each is found by its key, and only by its key.
    for (index, (kind, name, append)) in bound.iter().enumerate() {
        let found = record.get(&key(*kind, name, *append)).expect("found");
        assert_eq!(found.id, index.to_string());
    }
    assert!(record.get(&key(Kind::List, "b", true)).is_none());
    assert!(record.get(&key(Kind::Macro, "d", false)).is_none());
    assert!(record.get(&key(Kind::Macro, "", false)).is_none());
    assert!(record.get(&key(Kind::List, "a", false)).is_none());
}

#[test]
fn falco_bind_replaces_the_id_and_keeps_the_other_changes() {
    let mut record = empty_falco();
    let k = key(Kind::Macro, "m", false);
    record.bind(&k, "10", Some(1), pr(3)).expect("binds");
    let mut again = pr(5);
    again.merged = true;
    record.bind(&k, "11", Some(2), again).expect("rebinds");
    assert_eq!(record.entries.len(), 1);
    let entry = record.get(&k).expect("held");
    assert_eq!(entry.id, "11");
    // The id it replaced is not kept: `duplicates` holds only conflicts a
    // replay found.
    assert!(record.duplicates.is_empty());
    assert!(record.validate().is_ok());
    assert_eq!(entry.version, Some(2));
    assert_eq!(
        entry
            .changes
            .iter()
            .map(|change| (change.number, change.merged))
            .collect::<Vec<_>>(),
        [(3, false), (5, true)]
    );
    // A change already held is refreshed in place and stays merged.
    let mut refreshed = pr(5);
    refreshed.url = "https://example.test/new".to_owned();
    record.bind(&k, "11", None, refreshed).expect("rebinds");
    let entry = record.get(&k).expect("held");
    assert_eq!(entry.version, None, "the version is the latest bind's");
    assert_eq!(entry.changes.len(), 2);
    assert_eq!(entry.changes[1].url, "https://example.test/new");
    assert!(entry.changes[1].merged);
    // Another key does not touch it.
    record
        .bind(&key(Kind::Macro, "m", true), "20", None, pr(9))
        .expect("another key");
    assert_eq!(record.get(&k).expect("held").changes.len(), 2);
}

#[test]
#[expect(clippy::too_many_lines, reason = "a table of cases")]
fn falco_bind_refuses_what_a_reader_would_and_leaves_the_record_as_it_was() {
    let mut record = empty_falco();
    let k = key(Kind::Macro, "m", false);
    record.bind(&k, "10", Some(1), pr(3)).expect("binds");
    record
        .set_duplicates(vec![FalcoId::new(k.clone(), "77")])
        .expect("sets");
    record
        .set_displaced(vec![FalcoId::new(k.clone(), "88")])
        .expect("sets");
    let before = record.clone();
    let mut with_version = pr(4);
    with_version.version = Some(1);
    let mut no_number = pr(4);
    no_number.number = 0;
    let mut no_url = pr(4);
    no_url.url.clear();
    let mut no_time = pr(4);
    no_time.recorded_at.clear();
    type Attempt<'a> = (&'a str, Key, &'a str, Option<u64>, Change, &'a str);
    let attempts: Vec<Attempt> = vec![
        (
            "a change with a version",
            k.clone(),
            "10",
            None,
            with_version,
            "has a version",
        ),
        (
            "a change numbered 0",
            k.clone(),
            "10",
            None,
            no_number,
            "number is not an integer",
        ),
        (
            "a change with no url",
            k.clone(),
            "10",
            None,
            no_url,
            "url is not a non-empty",
        ),
        (
            "a change with no time",
            k.clone(),
            "10",
            None,
            no_time,
            "recorded_at is not a non-empty",
        ),
        (
            "an id with a leading zero",
            k.clone(),
            "010",
            None,
            pr(4),
            "canonical decimal",
        ),
        (
            "an empty id",
            k.clone(),
            "",
            None,
            pr(4),
            "canonical decimal",
        ),
        (
            "an id that is not a number",
            k.clone(),
            "x1",
            None,
            pr(4),
            "canonical decimal",
        ),
        (
            "a name that is no Falco name",
            key(Kind::Macro, "a-b", false),
            "1",
            None,
            pr(4),
            "no Falco name",
        ),
        (
            "an empty name",
            key(Kind::Macro, "", false),
            "1",
            None,
            pr(4),
            "no Falco name",
        ),
        ("version 0", k.clone(), "10", Some(0), pr(4), "at least 1"),
        (
            "a duplicate's id",
            k.clone(),
            "77",
            None,
            pr(4),
            "held under duplicates",
        ),
        (
            "a displaced id",
            k.clone(),
            "88",
            None,
            pr(4),
            "held under displaced",
        ),
        (
            "the id another key's entry binds",
            key(Kind::Macro, "m", true),
            "10",
            None,
            pr(4),
            "is bound under",
        ),
    ];
    for (what, key, id, version, change, fragment) in attempts {
        let error = record.bind(&key, id, version, change).expect_err(what);
        assert_eq!(error.code, SHAPE, "{what}");
        assert!(
            error.message.contains(fragment),
            "{what}: {}",
            error.message
        );
        assert_eq!(record, before, "{what}: the record is as it was");
    }
    // A duplicate's or displaced id is refused under another key too.
    for (id, name) in [
        ("77", "held under duplicates"),
        ("88", "held under displaced"),
    ] {
        let error = record
            .bind(&key(Kind::List, "m", false), id, Some(1), pr(4))
            .expect_err(name);
        assert!(error.message.contains(name), "{}", error.message);
        assert_eq!(record, before, "{name}: the record is as it was");
    }
    // The limits themselves are not refused.
    record
        .bind(&key(Kind::Macro, "_", false), "0", Some(u64::MAX), pr(1))
        .expect("0 is an id; the number may be 1");
}

#[test]
fn falco_unbind_removes_the_entry_and_returns_it() {
    let mut record = empty_falco();
    let a = key(Kind::List, "a", false);
    let b = key(Kind::Macro, "b", false);
    let c = key(Kind::Macro, "c", true);
    for (k, id) in [(&a, "1"), (&b, "2"), (&c, "3")] {
        record.bind(k, id, Some(7), pr(1)).expect("binds");
    }
    let removed = record.unbind(&b).expect("held");
    assert_eq!(removed.key, b);
    assert_eq!(removed.id, "2");
    assert_eq!(removed.version, Some(7));
    assert_eq!(removed.changes, [pr(1)]);
    assert_eq!(record.unbind(&b), None);
    assert_eq!(
        falco_keys(&record),
        [(Kind::List, "a", false), (Kind::Macro, "c", true)]
    );
    assert_eq!(record.unbind(&key(Kind::Macro, "c", false)), None);
    assert_eq!(record.unbind(&key(Kind::List, "c", true)), None);
    assert!(record.get(&a).is_some() && record.get(&c).is_some());
    assert_eq!(record.unbind(&a).map(|e| e.id), Some("1".to_owned()));
    assert_eq!(record.unbind(&c).map(|e| e.id), Some("3".to_owned()));
    assert!(record.is_empty());
}

#[test]
fn falco_duplicates_and_displaced_are_set_checked_and_cleared() {
    let mut record = empty_falco();
    let a = key(Kind::List, "a", false);
    let b = key(Kind::Macro, "b", false);
    record.bind(&a, "10", None, pr(1)).expect("binds");
    // "11" before "9": ids sort as text.
    let ids = vec![
        FalcoId::new(a.clone(), "11"),
        FalcoId::new(a.clone(), "9"),
        FalcoId::new(b.clone(), "5"),
    ];
    record.set_duplicates(ids.clone()).expect("sorted as text");
    assert_eq!(record.duplicates, ids);
    assert!(record.displaced.is_empty());
    record
        .set_displaced(vec![FalcoId::new(b.clone(), "6")])
        .expect("sets");
    assert_eq!(record.displaced, [FalcoId::new(b.clone(), "6")]);
    assert_eq!(record.duplicates, ids, "the other list is not touched");
    let held = record.clone();
    type Rejected<'a> = (&'a str, Vec<FalcoId>, &'a str);
    let rejected: Vec<Rejected> = vec![
        (
            "unsorted",
            vec![FalcoId::new(a.clone(), "9"), FalcoId::new(a.clone(), "11")],
            "out of order",
        ),
        (
            "unsorted by key",
            vec![FalcoId::new(b.clone(), "1"), FalcoId::new(a.clone(), "1")],
            "out of order",
        ),
        (
            "repeated",
            vec![FalcoId::new(a.clone(), "11"), FalcoId::new(a.clone(), "11")],
            "repeats an id",
        ),
        (
            "an entry's id",
            vec![FalcoId::new(a.clone(), "10")],
            "is the id of an entry",
        ),
        (
            "a bad id",
            vec![FalcoId::new(a.clone(), "01")],
            "canonical decimal",
        ),
        (
            "a bad name",
            vec![FalcoId::new(key(Kind::List, "1a", false), "1")],
            "no Falco name",
        ),
    ];
    for (what, ids, fragment) in rejected {
        for result in [
            record.set_duplicates(ids.clone()),
            record.set_displaced(ids.clone()),
        ] {
            let error = result.expect_err(what);
            assert_eq!(error.code, SHAPE, "{what}");
            assert!(
                error.message.contains(fragment),
                "{what}: {}",
                error.message
            );
        }
        assert_eq!(record, held, "{what}: the record is as it was");
    }
    // The same id under another key, or another id under the key, is fine.
    record
        .set_duplicates(vec![
            FalcoId::new(a.clone(), "12"),
            FalcoId::new(b.clone(), "10"),
        ])
        .expect("not an entry's id");
    record.set_duplicates(Vec::new()).expect("clears");
    record.set_displaced(Vec::new()).expect("clears");
    assert!(record.duplicates.is_empty() && record.displaced.is_empty());
    assert!(!record.is_empty());
}

#[test]
fn falco_is_empty_means_no_entry_no_duplicate_and_no_displaced_id() {
    let mut record = empty_falco();
    let a = key(Kind::List, "a", false);
    assert!(record.is_empty());
    record
        .set_duplicates(vec![FalcoId::new(a.clone(), "1")])
        .expect("sets");
    assert!(!record.is_empty());
    record.set_duplicates(Vec::new()).expect("clears");
    assert!(record.is_empty());
    record
        .set_displaced(vec![FalcoId::new(a.clone(), "1")])
        .expect("sets");
    assert!(!record.is_empty());
    record.set_displaced(Vec::new()).expect("clears");
    assert!(record.is_empty());
    record.bind(&a, "1", None, pr(1)).expect("binds");
    assert!(!record.is_empty());
}

#[test]
fn falco_save_writes_atomically_what_load_reads_back_and_deletes_an_empty_record() {
    let fs = Recording::new();
    let mut record = FalcoRecord::load(&fs, Path::new(WS), "sysdig-eu3").expect("empty");
    let a = key(Kind::List, "ci_runners", false);
    let b = key(Kind::Macro, "ci_build_container", true);
    record.bind(&b, "7320", None, pr(41)).expect("binds");
    record.bind(&a, "7311", Some(2), pr(41)).expect("binds");
    record
        .set_displaced(vec![FalcoId::new(a.clone(), "7090")])
        .expect("sets");
    assert!(!record.exists);
    record.save(&fs).expect("saves");
    assert!(record.exists);
    assert_eq!(
        fs.calls(),
        [format!(
            "write_durable {}",
            falco_path(FALCO_FILE).display()
        )]
    );
    let text =
        String::from_utf8(fs.read(&falco_path(FALCO_FILE)).expect("written")).expect("utf-8");
    assert_eq!(text, record.render().expect("renders"));
    assert!(text.ends_with("}\n") && !text.ends_with("\n\n"));
    assert!(text.starts_with("{\n  \"displaced\": ["));
    assert!(!text.contains("duplicates"));
    let back = FalcoRecord::load(&fs, Path::new(WS), "sysdig-eu3").expect("loads");
    assert!(back.exists);
    assert_eq!(back.entries, record.entries);
    assert_eq!(back.displaced, record.displaced);
    assert_eq!(back.render().expect("again"), text);
    // Emptied of entries, the record keeps its displaced id, then its file goes.
    let mut back = back;
    back.unbind(&a).expect("held");
    back.unbind(&b).expect("held");
    back.save(&fs).expect("keeps the displaced id");
    assert!(back.exists && fs.is_file(&back.path));
    back.set_displaced(Vec::new()).expect("clears");
    assert!(back.is_empty());
    back.save(&fs).expect("deletes");
    assert!(!back.exists);
    assert!(!fs.is_file(&back.path));
    let calls = fs.calls();
    assert_eq!(
        calls.last().map(String::as_str),
        Some(format!("remove_durable {}", falco_path(FALCO_FILE).display()).as_str())
    );
    assert_eq!(calls.len(), 3);
    // Saving an empty record that has no file is not an error.
    back.save(&fs).expect("nothing to delete");
    assert!(!back.exists);
    assert!(
        !FalcoRecord::load(&fs, Path::new(WS), "sysdig-eu3")
            .expect("loads")
            .exists
    );
}

#[test]
fn falco_save_refuses_a_record_a_reader_would_refuse_and_writes_nothing() {
    type Build = fn(&mut FalcoRecord);
    let build: Vec<(&str, Build)> = vec![
        ("entries out of order", |r| r.entries.swap(0, 1)),
        ("a repeated key", |r| {
            let twin = r.entries[0].clone();
            r.entries.insert(1, twin);
        }),
        ("an empty changes list", |r| r.entries[0].changes.clear()),
        ("a change with a version", |r| {
            r.entries[0].changes[0].version = Some(1);
        }),
        ("version 0", |r| r.entries[0].version = Some(0)),
        ("a bad id", |r| r.entries[0].id = "01".to_owned()),
        ("a bad name", |r| r.entries[0].key.name = "a b".to_owned()),
        ("a padded tenant", |r| r.tenant = " sysdig-eu3".to_owned()),
        ("a tenant that is not the file's", |r| {
            r.tenant = "other".to_owned();
        }),
        ("a path that is not the tenant's", |r| {
            r.path = falco_path("other.json");
        }),
        ("a duplicate that is an entry's id", |r| {
            r.duplicates = vec![FalcoId::new(
                r.entries[0].key.clone(),
                r.entries[0].id.clone(),
            )];
        }),
        ("displaced out of order", |r| {
            r.displaced = vec![
                FalcoId::new(key(Kind::Macro, "x", false), "2"),
                FalcoId::new(key(Kind::Macro, "x", false), "1"),
            ];
        }),
    ];
    for (what, build) in build {
        let fs = Recording::new();
        let mut record = empty_falco();
        record
            .bind(&key(Kind::List, "a", false), "1", None, pr(1))
            .expect("binds");
        record
            .bind(&key(Kind::Macro, "b", false), "2", None, pr(1))
            .expect("binds");
        build(&mut record);
        let error = record.save(&fs).expect_err(what);
        assert_eq!(error.kind(), io::ErrorKind::InvalidData, "{what}");
        assert!(error.to_string().contains(SHAPE), "{what}: {error}");
        assert!(fs.calls().is_empty(), "{what}: nothing is written");
        assert!(!record.exists, "{what}");
        assert!(record.render().is_err(), "{what}");
        assert!(record.validate().is_err(), "{what}");
    }
}

#[test]
fn falco_render_refuses_a_record_that_holds_nothing() {
    let error = empty_falco().render().expect_err("nothing to write");
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert!(error.to_string().contains("holds no entry"));
}

/// A filesystem that refuses every write and removal.
struct Refusing;

impl FileSystem for Refusing {
    fn read(&self, _: &Path) -> io::Result<Vec<u8>> {
        Err(io::ErrorKind::NotFound.into())
    }
    fn kind(&self, _: &Path) -> io::Result<EntryKind> {
        Err(io::ErrorKind::NotFound.into())
    }
    fn read_dir(&self, _: &Path) -> io::Result<Vec<DirEntry>> {
        Err(io::ErrorKind::NotFound.into())
    }
    fn resolve(&self, path: &Path) -> PathBuf {
        path.to_path_buf()
    }
}

impl WriteFs for Refusing {
    fn replace(&self, _: &Path, _: &[u8], _: &[u8]) -> Result<(), WriteError> {
        Err(io::Error::other("full").into())
    }
    fn write_durable(&self, _: &Path, _: &[u8]) -> io::Result<()> {
        Err(io::Error::other("full"))
    }
    fn remove_durable(&self, _: &Path) -> io::Result<()> {
        Err(io::Error::other("busy"))
    }
    fn rename_file(&self, _: &Path, _: &Path) -> io::Result<()> {
        Err(io::Error::other("no"))
    }
    fn same_file(&self, _: &Path, _: &Path) -> bool {
        false
    }
}

#[test]
fn a_failed_write_or_removal_does_not_change_whether_the_file_exists() {
    let a = key(Kind::List, "a", false);
    let mut record = empty_falco();
    record.bind(&a, "1", None, pr(1)).expect("binds");
    assert_eq!(
        record.save(&Refusing).expect_err("full").to_string(),
        "full"
    );
    assert!(!record.exists);
    record.exists = true;
    record.unbind(&a).expect("held");
    assert_eq!(
        record.save(&Refusing).expect_err("busy").to_string(),
        "busy"
    );
    assert!(record.exists, "the file is still there");

    let m = mkey("search", "m", 0);
    let mut record = empty_macros();
    record.bind(&m, Sharing::App, None, pr(1)).expect("binds");
    assert_eq!(
        record.save(&Refusing).expect_err("full").to_string(),
        "full"
    );
    assert!(!record.exists);
    record.exists = true;
    record.unbind(&m).expect("held");
    assert_eq!(
        record.save(&Refusing).expect_err("busy").to_string(),
        "busy"
    );
    assert!(record.exists, "the file is still there");
}

// ---- The macros record's operations. ----

fn empty_macros() -> MacrosRecord {
    MacrosRecord::load(&MemoryFs::new(), Path::new(WS), "splunk-prod").expect("empty")
}

fn macro_keys(record: &MacrosRecord) -> Vec<(&str, &str, u64)> {
    record
        .entries
        .iter()
        .map(|entry| {
            (
                entry.key.app.as_str(),
                entry.key.name.as_str(),
                entry.key.arity,
            )
        })
        .collect()
}

#[test]
fn macros_bind_keeps_the_entries_sorted_by_app_name_and_arity() {
    let mut record = empty_macros();
    let bound = [
        ("search", "b", 2),
        ("search", "a", 10),
        ("search", "a", 9),
        ("search", "b", 0),
        ("alpha", "z", 5),
        ("search", "a", 0),
        ("zeta", "a", 0),
    ];
    let sharing_of = |index: usize| {
        if index.is_multiple_of(2) {
            Sharing::App
        } else {
            Sharing::Global
        }
    };
    for (index, (app, name, arity)) in bound.iter().enumerate() {
        record
            .bind(
                &mkey(app, name, *arity),
                sharing_of(index),
                Some("t"),
                pr(1),
            )
            .expect("binds");
    }
    assert_eq!(
        macro_keys(&record),
        [
            ("alpha", "z", 5),
            ("search", "a", 0),
            ("search", "a", 9),
            ("search", "a", 10),
            ("search", "b", 0),
            ("search", "b", 2),
            ("zeta", "a", 0),
        ]
    );
    assert!(record.validate().is_ok());
    for (index, (app, name, arity)) in bound.iter().enumerate() {
        let found = record.get(&mkey(app, name, *arity)).expect("found");
        assert_eq!(found.sharing, sharing_of(index));
        assert_eq!(found.owner, "nobody");
    }
    assert!(record.get(&mkey("search", "a", 1)).is_none());
    assert!(record.get(&mkey("other", "a", 0)).is_none());
    assert!(record.get(&mkey("search", "c", 0)).is_none());
}

#[test]
fn macros_bind_replaces_sharing_and_updated_and_keeps_the_other_changes() {
    let mut record = empty_macros();
    let k = mkey("search", "m", 1);
    record
        .bind(&k, Sharing::App, Some("t1"), pr(3))
        .expect("binds");
    record
        .bind(&k, Sharing::Global, None, pr(5))
        .expect("rebinds");
    assert_eq!(record.entries.len(), 1);
    let entry = record.get(&k).expect("held");
    assert_eq!(entry.sharing, Sharing::Global);
    assert_eq!(entry.updated, None);
    assert_eq!(
        entry
            .changes
            .iter()
            .map(|change| change.number)
            .collect::<Vec<_>>(),
        [3, 5]
    );
    record
        .bind(&k, Sharing::Global, Some("t2"), pr(3))
        .expect("rebinds");
    let entry = record.get(&k).expect("held");
    assert_eq!(entry.updated.as_deref(), Some("t2"));
    assert_eq!(entry.changes.len(), 2);
}

#[test]
fn macros_bind_refuses_what_a_reader_would_and_leaves_the_record_as_it_was() {
    let mut record = empty_macros();
    let k = mkey("search", "m", 1);
    record
        .bind(&k, Sharing::App, Some("t"), pr(3))
        .expect("binds");
    let before = record.clone();
    let mut with_version = pr(4);
    with_version.version = Some(1);
    let mut no_number = pr(4);
    no_number.number = 0;
    type Attempt<'a> = (&'a str, MacroKey, Option<&'a str>, Change, &'a str);
    let attempts: Vec<Attempt> = vec![
        (
            "a change with a version",
            k.clone(),
            None,
            with_version,
            "has a version",
        ),
        (
            "a change numbered 0",
            k.clone(),
            None,
            no_number,
            "number is not an integer",
        ),
        (
            "an empty updated",
            k.clone(),
            Some(""),
            pr(4),
            "updated is not a non-empty",
        ),
        (
            "an empty app",
            mkey("", "m", 1),
            None,
            pr(4),
            "without white space",
        ),
        (
            "an app with a space",
            mkey("a b", "m", 1),
            None,
            pr(4),
            "without white space",
        ),
        (
            "an app with a tab",
            mkey("a\tb", "m", 1),
            None,
            pr(4),
            "without white space",
        ),
        (
            "an empty name",
            mkey("search", "", 1),
            None,
            pr(4),
            "is not a macro name",
        ),
        (
            "a name with a paren",
            mkey("search", "m(1)", 1),
            None,
            pr(4),
            "is not a macro name",
        ),
    ];
    for (what, key, updated, change, fragment) in attempts {
        let error = record
            .bind(&key, Sharing::App, updated, change)
            .expect_err(what);
        assert_eq!(error.code, SHAPE, "{what}");
        assert!(
            error.message.contains(fragment),
            "{what}: {}",
            error.message
        );
        assert_eq!(record, before, "{what}: the record is as it was");
    }
    record
        .bind(
            &mkey("s", "A-b_9", u64::MAX),
            Sharing::Global,
            Some("x"),
            pr(1),
        )
        .expect("the limits themselves");
}

#[test]
fn macros_unbind_removes_the_entry_and_returns_it() {
    let mut record = empty_macros();
    let a = mkey("search", "a", 0);
    let b = mkey("search", "b", 1);
    let c = mkey("search", "b", 2);
    for k in [&a, &b, &c] {
        record
            .bind(k, Sharing::Global, Some("u"), pr(2))
            .expect("binds");
    }
    let removed = record.unbind(&b).expect("held");
    assert_eq!(removed.key, b);
    assert_eq!(removed.sharing, Sharing::Global);
    assert_eq!(removed.updated.as_deref(), Some("u"));
    assert_eq!(removed.changes, [pr(2)]);
    assert_eq!(record.unbind(&b), None);
    assert_eq!(
        macro_keys(&record),
        [("search", "a", 0), ("search", "b", 2)]
    );
    assert_eq!(record.unbind(&mkey("search", "b", 3)), None);
    assert_eq!(record.unbind(&mkey("other", "a", 0)), None);
    assert!(record.get(&a).is_some() && record.get(&c).is_some());
    assert!(!record.is_empty());
    record.unbind(&a).expect("held");
    record.unbind(&c).expect("held");
    assert!(record.is_empty());
}

#[test]
fn macros_save_writes_atomically_what_load_reads_back_and_deletes_an_empty_record() {
    let fs = Recording::new();
    let mut record = MacrosRecord::load(&fs, Path::new(WS), "splunk-prod").expect("empty");
    let a = mkey("search", "corp_process_by_user", 2);
    let b = mkey("search", "corp_windows_process", 0);
    record
        .bind(
            &b,
            Sharing::Global,
            Some("2026-12-16T14:02:09+00:00"),
            pr(41),
        )
        .expect("binds");
    record.bind(&a, Sharing::App, None, pr(41)).expect("binds");
    assert!(!record.exists);
    record.save(&fs).expect("saves");
    assert!(record.exists);
    assert_eq!(
        fs.calls(),
        [format!(
            "write_durable {}",
            macros_path(MACROS_FILE).display()
        )]
    );
    let text =
        String::from_utf8(fs.read(&macros_path(MACROS_FILE)).expect("written")).expect("utf-8");
    assert_eq!(text, record.render().expect("renders"));
    assert!(text.ends_with("}\n") && !text.ends_with("\n\n"));
    assert!(text.starts_with("{\n  \"entries\": ["));
    // `updated` is written only when held.
    assert_eq!(text.matches("\"updated\"").count(), 1);
    let mut back = MacrosRecord::load(&fs, Path::new(WS), "splunk-prod").expect("loads");
    assert!(back.exists);
    assert_eq!(back.entries, record.entries);
    back.unbind(&a).expect("held");
    back.save(&fs).expect("saves");
    assert!(back.exists && fs.is_file(&back.path));
    back.unbind(&b).expect("held");
    back.save(&fs).expect("deletes");
    assert!(!back.exists);
    assert!(!fs.is_file(&back.path));
    let calls = fs.calls();
    assert_eq!(
        calls.last().map(String::as_str),
        Some(format!("remove_durable {}", macros_path(MACROS_FILE).display()).as_str())
    );
    assert_eq!(calls.len(), 3);
    back.save(&fs).expect("nothing to delete");
    assert!(!back.exists);
}

#[test]
fn macros_save_refuses_a_record_a_reader_would_refuse_and_writes_nothing() {
    type Build = fn(&mut MacrosRecord);
    let build: Vec<(&str, Build)> = vec![
        ("entries out of order", |r| r.entries.swap(0, 1)),
        ("a repeated identity", |r| {
            let twin = r.entries[0].clone();
            r.entries.insert(1, twin);
        }),
        ("an empty changes list", |r| r.entries[0].changes.clear()),
        ("a change with a version", |r| {
            r.entries[0].changes[0].version = Some(1);
        }),
        ("an owner", |r| r.entries[0].owner = "admin".to_owned()),
        ("an empty updated", |r| {
            r.entries[0].updated = Some(String::new());
        }),
        ("an app with white space", |r| {
            r.entries[0].key.app = "a b".to_owned();
        }),
        ("a bad name", |r| r.entries[0].key.name = "a.b".to_owned()),
        ("a padded tenant", |r| r.tenant = "splunk-prod ".to_owned()),
        ("a tenant that is not the file's", |r| {
            r.tenant = "other".to_owned();
        }),
        ("a path that is not the tenant's", |r| {
            r.path = macros_path("other.json");
        }),
    ];
    for (what, build) in build {
        let fs = Recording::new();
        let mut record = empty_macros();
        record
            .bind(&mkey("search", "a", 0), Sharing::App, None, pr(1))
            .expect("binds");
        record
            .bind(&mkey("search", "b", 0), Sharing::App, None, pr(1))
            .expect("binds");
        build(&mut record);
        let error = record.save(&fs).expect_err(what);
        assert_eq!(error.kind(), io::ErrorKind::InvalidData, "{what}");
        assert!(error.to_string().contains(SHAPE), "{what}: {error}");
        assert!(fs.calls().is_empty(), "{what}: nothing is written");
        assert!(!record.exists, "{what}");
        assert!(record.render().is_err(), "{what}");
        assert!(record.validate().is_err(), "{what}");
    }
}

#[test]
fn macros_render_refuses_a_record_that_holds_nothing() {
    let error = empty_macros().render().expect_err("nothing to write");
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert!(error.to_string().contains("holds no entry"));
}

#[test]
fn macros_validate_refuses_duplicates_or_displaced_among_the_kept_keys() {
    let (_, text) = fixtures("splunk-macros", "valid").remove(0);
    let record = MacrosRecord::from_file(&macros_path(MACROS_FILE), &text).expect("valid");
    assert!(record.validate().is_ok());
    for name in ["duplicates", "displaced"] {
        let mut edited = record.clone();
        edited.extra.insert(name.into(), Value::Array(Vec::new()));
        let error = edited.validate().expect_err(name);
        assert_eq!(error.code, SHAPE, "{name}");
        assert!(
            error
                .message
                .contains(&format!("has {name}, which a macro has none of")),
            "{name}: {}",
            error.message
        );
        // So render never writes what load refuses.
        assert!(edited.render().is_err(), "{name}");
    }
}

#[test]
fn the_record_directories_are_under_the_inflight_folder() {
    assert_eq!(
        falco_record_dir(Path::new("/w")),
        Path::new("/w/.opentide/inflight/sysdig-falco")
    );
    assert_eq!(
        macros_record_dir(Path::new("/w")),
        Path::new("/w/.opentide/inflight/splunk-macros")
    );
}

#[test]
fn changes_are_kept_sorted_by_forge_then_number() {
    let mut record = empty_falco();
    let k = key(Kind::Macro, "m", false);
    for (forge, number) in [
        (Forge::GitLab, 1),
        (Forge::Azure, 9),
        (Forge::GitHub, 5),
        (Forge::GitHub, 2),
    ] {
        let mut change = pr(number);
        change.forge = forge;
        record.bind(&k, "1", None, change).expect("binds");
    }
    let order: Vec<(Forge, u64)> = record
        .get(&k)
        .expect("held")
        .changes
        .iter()
        .map(|change| (change.forge, change.number))
        .collect();
    assert_eq!(
        order,
        [
            (Forge::Azure, 9),
            (Forge::GitHub, 2),
            (Forge::GitHub, 5),
            (Forge::GitLab, 1)
        ]
    );
    assert!(record.validate().is_ok());
}
