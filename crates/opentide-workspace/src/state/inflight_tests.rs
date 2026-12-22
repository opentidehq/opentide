//! The inflight id record: the specification's fixtures, the change lists
//! and the record's own operations.

use std::path::Path;

use serde_json::json;

use super::*;
use crate::fs::{FileSystem, MemoryFs};

const UUID: &str = "00000000-0000-4000-8003-000000000041";
const OTHER: &str = "00000000-0000-4000-8003-000000000042";
const WS: &str = "/ws";

fn fixtures(sub: &str) -> Vec<(String, String)> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-inflight-deployment")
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

fn put(fs: &MemoryFs, name: &str, text: &str) -> std::path::PathBuf {
    let path = record_dir(Path::new(WS)).join(name);
    fs.write(&path, text);
    path
}

fn change(forge: Forge, number: u64, version: u64, at: &str) -> Change {
    Change {
        forge,
        number,
        url: format!("https://example.test/{number}"),
        version: Some(version),
        recorded_at: at.to_owned(),
        merged: false,
    }
}

fn pr(number: u64) -> Change {
    change(Forge::GitHub, number, 1, "2026-12-21T10:00:00+00:00")
}

#[test]
fn every_valid_fixture_loads_and_renders_back_byte_for_byte() {
    let valid = fixtures("valid");
    assert_eq!(valid.len(), 2);
    for (name, text) in valid {
        let fs = MemoryFs::new();
        put(&fs, &name, &text);
        let uuid = name.trim_end_matches(".json");
        let record = DeploymentRecord::load(&fs, Path::new(WS), uuid).expect(&name);
        assert!(record.exists, "{name}");
        assert_eq!(record.object_uuid, uuid);
        assert_eq!(record.render().expect("renders"), text, "{name}");
    }
}

#[test]
fn the_first_valid_fixture_binds_every_platform_with_its_change() {
    let fs = MemoryFs::new();
    let (name, text) = fixtures("valid").remove(0);
    put(&fs, &name, &text);
    let record = DeploymentRecord::load(&fs, Path::new(WS), UUID).expect("loads");
    assert_eq!(record.platforms.len(), 14);
    assert_eq!(record.get("sentinel_one", "s1-staging"), Some("4241"));
    assert_eq!(record.get("sentinel_one", " s1-staging "), Some("4241"));
    assert_eq!(record.get("sentinel_one", "other"), None);
    assert_eq!(record.get("graylog", "s1-staging"), None);
    assert_eq!(
        record.get("splunk", "splunk-staging"),
        Some("Suspicious shell spawned by web server")
    );
    assert_eq!(
        record.get("microsoft_defender", "defender-staging"),
        Some("opentide-00000000-0000-4000-8003-000000000041")
    );
    assert_eq!(record.get("sysdig", "sysdig-staging"), Some("20541"));
    assert!(record.sysdig.contains_key("sysdig-staging"));
    let changes = record.changes_of("sentinel_one", "s1-staging");
    assert_eq!(
        changes.iter().map(|c| c.number).collect::<Vec<_>>(),
        [41, 57]
    );
    assert_eq!(changes[1].version, Some(3));
    assert_eq!(changes[1].forge, Forge::GitHub);
    assert!(!changes[0].merged);
    assert!(record.changes_of("sentinel_one", "nobody").is_empty());
    assert!(record.changes_of("nobody", "s1-staging").is_empty());
}

#[test]
fn the_second_valid_fixture_keeps_its_merged_change_and_displaced_id() {
    let fs = MemoryFs::new();
    let (name, text) = fixtures("valid").remove(1);
    put(&fs, &name, &text);
    let record = DeploymentRecord::load(&fs, Path::new(WS), OTHER).expect("loads");
    assert!(record.changes_of("sentinel_one", "s1-staging")[0].merged);
    assert_eq!(
        record.displaced["sentinel_one"]["s1-staging"],
        [json!("4199")]
    );
    assert!(record.duplicates.is_empty());
    assert!(!record.is_empty());
}

/// What the specification's fixture script expects of each invalid file:
/// the file name it is checked under, and the code.
fn expected(name: &str) -> (&'static str, &'static str) {
    let valid = "00000000-0000-4000-8003-000000000041.json";
    match name {
        "uuid-mismatch.json" => (
            "00000000-0000-4000-8003-000000000042.json",
            "deployment_state_uuid_mismatch",
        ),
        "unsupported-platform.json" => (valid, "deployment_state_platform"),
        _ => (valid, "deployment_state_shape"),
    }
}

#[test]
fn every_invalid_fixture_fails_with_its_code_and_names_the_file() {
    let invalid = fixtures("invalid");
    assert_eq!(invalid.len(), 16);
    for (name, text) in invalid {
        let (file, code) = expected(&name);
        let fs = MemoryFs::new();
        let path = put(&fs, file, &text);
        let uuid = file.trim_end_matches(".json");
        for error in [
            DeploymentRecord::load(&fs, Path::new(WS), uuid).expect_err(&name),
            DeploymentRecord::from_file(&fs, &path, None).expect_err(&name),
        ] {
            assert_eq!(error.code, code, "{name}: {error}");
            assert!(error.message.contains(file), "{name}: {}", error.message);
        }
    }
}

#[test]
fn a_missing_file_is_an_empty_record() {
    let fs = MemoryFs::new();
    let record = DeploymentRecord::load(&fs, Path::new(WS), &UUID.to_uppercase()).expect("loads");
    assert!(!record.exists);
    assert!(record.is_empty());
    assert_eq!(record.object_uuid, UUID);
    assert_eq!(
        record.path,
        Path::new("/ws/.opentide/inflight/deployment").join(format!("{UUID}.json"))
    );
    assert_eq!(
        DeploymentRecord::load(&fs, Path::new(WS), "nope")
            .expect_err("not a uuid")
            .code,
        "deployment_state_shape"
    );
}

#[test]
fn a_file_whose_name_differs_only_by_case_fails_closed() {
    // Alone in the folder, so a filesystem that folds case holds the same
    // folder as one that does not.
    let uuid = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
    let dir = tempfile::tempdir().expect("a folder");
    let folder = record_dir(dir.path());
    std::fs::create_dir_all(&folder).expect("the folder");
    std::fs::write(folder.join(format!("{}.json", uuid.to_uppercase())), "{}").expect("a file");
    let error = DeploymentRecord::load(&crate::fs::OsFs, dir.path(), uuid).expect_err("two names");
    assert_eq!(error.code, "deployment_state_uuid_mismatch");
    assert!(error.message.contains("the only valid name is"), "{error}");
    assert!(error.message.contains(&uuid.to_uppercase()), "{error}");
}

fn record_text(mutate: impl FnOnce(&mut serde_json::Value)) -> String {
    let mut doc = json!({
        "schema": DEPLOYMENT_SCHEMA,
        "object_uuid": UUID,
        "platforms": {"sentinel_one": {"t": "7"}},
        "changes": {"sentinel_one": {"t": [{
            "platform": "github", "number": 3, "url": "u", "version": 1,
            "recorded_at": "2026-12-21T10:00:00+00:00"
        }]}}
    });
    mutate(&mut doc);
    doc.to_string()
}

fn read(text: &str) -> Result<DeploymentRecord, StateError> {
    let fs = MemoryFs::new();
    let path = put(&fs, &format!("{UUID}.json"), text);
    DeploymentRecord::from_file(&fs, &path, Some(UUID))
}

type Case = (
    &'static str,
    &'static str,
    Box<dyn FnOnce(&mut serde_json::Value)>,
);

#[test]
#[expect(clippy::too_many_lines, reason = "a table of cases")]
fn the_reader_refuses_each_part_alone() {
    assert!(read(&record_text(|_| {})).is_ok());
    let cases: Vec<Case> = vec![
        ("not json", "deployment_state_shape", Box::new(|_| {})),
        (
            "schema",
            "deployment_state_shape",
            Box::new(|d| d["schema"] = json!("inflight.deployment::2.0")),
        ),
        (
            "no schema",
            "deployment_state_shape",
            Box::new(|d| {
                d.as_object_mut().expect("object").remove("schema");
            }),
        ),
        (
            "no uuid",
            "deployment_state_shape",
            Box::new(|d| {
                d.as_object_mut().expect("object").remove("object_uuid");
            }),
        ),
        (
            "other uuid",
            "deployment_state_uuid_mismatch",
            Box::new(|d| d["object_uuid"] = json!(OTHER)),
        ),
        (
            "no platforms",
            "deployment_state_shape",
            Box::new(|d| {
                d.as_object_mut().expect("object").remove("platforms");
            }),
        ),
        (
            "no changes",
            "deployment_state_shape",
            Box::new(|d| {
                d.as_object_mut().expect("object").remove("changes");
            }),
        ),
        (
            "platforms a list",
            "deployment_state_shape",
            Box::new(|d| d["platforms"] = json!([])),
        ),
        (
            "tenants a list",
            "deployment_state_shape",
            Box::new(|d| d["platforms"]["sentinel_one"] = json!([])),
        ),
        (
            "padded tenant",
            "deployment_state_shape",
            Box::new(|d| {
                d["platforms"] = json!({"sentinel_one": {" t": "7"}});
                d["changes"]["sentinel_one"] = json!({" t": d["changes"]["sentinel_one"]["t"]});
            }),
        ),
        (
            "empty tenant",
            "deployment_state_shape",
            Box::new(|d| {
                d["platforms"] = json!({"splunk": {"": "x"}});
                d["changes"] = json!({"splunk": {"": d["changes"]["sentinel_one"]["t"]}});
            }),
        ),
        (
            "padded derived tenant",
            "deployment_state_shape",
            Box::new(|d| {
                d["platforms"] = json!({"splunk": {"t ": "x"}});
                d["changes"] = json!({"splunk": {"t ": d["changes"]["sentinel_one"]["t"]}});
            }),
        ),
        (
            "derived address a number",
            "deployment_state_shape",
            Box::new(|d| {
                d["platforms"] = json!({"splunk": {"t": 5}});
                d["changes"] = json!({"splunk": {"t": d["changes"]["sentinel_one"]["t"]}});
            }),
        ),
        (
            "stored id a number",
            "deployment_state_shape",
            Box::new(|d| d["platforms"]["sentinel_one"]["t"] = json!(7)),
        ),
        (
            "platform outside",
            "deployment_state_platform",
            Box::new(|d| d["displaced"] = json!({"acme": {"t": ["1"]}})),
        ),
        (
            "platform outside in changes",
            "deployment_state_platform",
            Box::new(|d| d["changes"]["acme"] = json!({})),
        ),
        (
            "platform outside in duplicates",
            "deployment_state_platform",
            Box::new(|d| d["duplicates"] = json!({"acme": {}})),
        ),
        (
            "displaced a list",
            "deployment_state_shape",
            Box::new(|d| d["displaced"] = json!([])),
        ),
        (
            "displaced tenants a list",
            "deployment_state_shape",
            Box::new(|d| d["displaced"] = json!({"sentinel_one": []})),
        ),
        (
            "displaced tenant padded",
            "deployment_state_shape",
            Box::new(|d| d["displaced"] = json!({"sentinel_one": {" t": ["1"]}})),
        ),
        (
            "displaced not a list",
            "deployment_state_shape",
            Box::new(|d| d["displaced"] = json!({"sentinel_one": {"t": "1"}})),
        ),
        (
            "displaced misshaped id",
            "deployment_state_shape",
            Box::new(|d| d["displaced"] = json!({"sentinel_one": {"t": ["01"]}})),
        ),
        (
            "displaced not a string",
            "deployment_state_shape",
            Box::new(|d| d["displaced"] = json!({"sentinel_one": {"t": [1]}})),
        ),
        (
            "displaced repeats",
            "deployment_state_shape",
            Box::new(|d| d["displaced"] = json!({"sentinel_one": {"t": ["1", "1"]}})),
        ),
        (
            "displaced blank address",
            "deployment_state_shape",
            Box::new(|d| d["displaced"] = json!({"splunk": {"t": [" "]}})),
        ),
        (
            "displaced sysdig bare id",
            "deployment_state_shape",
            Box::new(|d| d["displaced"] = json!({"sysdig": {"t": ["1"]}})),
        ),
        (
            "no binding at all",
            "deployment_state_shape",
            Box::new(|d| {
                d["platforms"] = json!({});
                d["changes"] = json!({});
            }),
        ),
        (
            "changes not a list",
            "deployment_state_shape",
            Box::new(|d| d["changes"]["sentinel_one"]["t"] = json!({})),
        ),
        (
            "changes tenants not an object",
            "deployment_state_shape",
            Box::new(|d| d["changes"]["sentinel_one"] = json!([])),
        ),
        (
            "changes not an object",
            "deployment_state_shape",
            Box::new(|d| d["changes"] = json!([])),
        ),
    ];
    for (name, code, mutate) in cases {
        let text = if name == "not json" {
            "{".to_owned()
        } else {
            record_text(mutate)
        };
        let error = read(&text).expect_err(name);
        assert_eq!(error.code, code, "{name}: {error}");
        assert!(
            error.message.contains(&format!("{UUID}.json")),
            "{name}: {}",
            error.message
        );
    }
    let array = read("[]").expect_err("an array");
    assert_eq!(array.code, "deployment_state_shape");
}

#[test]
fn a_record_with_only_displaced_ids_reads_and_one_with_nothing_does_not() {
    let kept = read(&record_text(|d| {
        d["platforms"] = json!({});
        d["changes"] = json!({});
        d["duplicates"] = json!({"sentinel_one": {"t": ["8", "9"]}});
    }))
    .expect("reads");
    assert!(kept.platforms.is_empty());
    assert!(!kept.is_empty());
    assert_eq!(kept.duplicates["sentinel_one"]["t"].len(), 2);
}

#[test]
fn unknown_root_keys_survive_and_the_text_is_canonical() {
    let record = read(&record_text(|d| d["zeta"] = json!({"b": 1, "a": [true]}))).expect("reads");
    assert_eq!(record.extra["zeta"], json!({"b": 1, "a": [true]}));
    let text = record.render().expect("renders");
    assert!(text.ends_with("}\n") && !text.ends_with("\n\n"));
    assert!(text.contains("\n  \"zeta\": {\n    \"a\": [\n      true\n    ],\n    \"b\": 1\n  }"));
    let keys: Vec<&str> = ["changes", "object_uuid", "platforms", "schema", "zeta"].to_vec();
    let found: Vec<usize> = keys
        .iter()
        .map(|key| text.find(&format!("\n  \"{key}\"")).expect("key"))
        .collect();
    assert!(found.windows(2).all(|pair| pair[0] < pair[1]));
    // `displaced` and `duplicates` are left out while empty.
    assert!(!text.contains("displaced") && !text.contains("duplicates"));
    assert_eq!(read(&text).expect("reads back"), {
        let mut again = record.clone();
        again.exists = true;
        again
    });
}

#[test]
fn displaced_and_duplicates_render_when_they_hold_something() {
    let mut record = read(&record_text(|_| {})).expect("reads");
    record
        .displaced
        .entry("sentinel_one".into())
        .or_default()
        .insert("t".into(), vec![json!("2"), json!("3")]);
    record
        .duplicates
        .entry("splunk".into())
        .or_default()
        .insert("t".into(), vec![json!("a")]);
    let back = read(&record.render().expect("renders")).expect("reads back");
    assert_eq!(back.displaced, record.displaced);
    assert_eq!(back.duplicates, record.duplicates);
}

#[test]
fn a_sysdig_binding_without_its_object_is_not_written() {
    let mut record = read(&record_text(|_| {})).expect("reads");
    record
        .platforms
        .entry("sysdig".into())
        .or_default()
        .insert("t".into(), "5".into());
    let error = record.render().expect_err("no object");
    assert_eq!(error.kind(), std::io::ErrorKind::InvalidData);
    assert!(error.to_string().contains("sysdig"));
}

// ---- Forge ----

#[test]
fn a_forge_sorts_as_its_name_does() {
    let all = [Forge::GitHub, Forge::GitLab, Forge::Azure];
    for forge in all {
        assert_eq!(Forge::parse(forge.as_str()), Some(forge));
    }
    assert_eq!(
        [
            Forge::Azure.as_str(),
            Forge::GitHub.as_str(),
            Forge::GitLab.as_str()
        ],
        ["azure", "github", "gitlab"]
    );
    for a in all {
        for b in all {
            assert_eq!(a.cmp(&b), a.as_str().cmp(b.as_str()));
        }
    }
    for name in ["", "GitHub", "bitbucket", " github"] {
        assert_eq!(Forge::parse(name), None, "{name:?}");
    }
}

// ---- Change lists ----

fn item(extra: serde_json::Value) -> serde_json::Value {
    let mut base = json!({
        "platform": "gitlab", "number": 9, "url": "https://x/9", "version": 4,
        "recorded_at": "2026-12-21T10:15:00+00:00"
    });
    for (key, value) in extra.as_object().expect("object") {
        if value.is_null() {
            base.as_object_mut().expect("object").remove(key);
        } else {
            base[key] = value.clone();
        }
    }
    base
}

fn parse(value: &serde_json::Value, with_version: bool) -> Result<Vec<Change>, StateError> {
    parse_changes(Path::new("/ws/r.json"), value, with_version)
}

#[test]
fn a_change_list_reads_and_renders_back_with_and_without_a_version() {
    let list = parse(&json!([item(json!({"merged": true}))]), true).expect("reads");
    assert_eq!(
        list,
        [Change {
            forge: Forge::GitLab,
            number: 9,
            url: "https://x/9".into(),
            version: Some(4),
            recorded_at: "2026-12-21T10:15:00+00:00".into(),
            merged: true,
        }]
    );
    assert_eq!(
        render_changes(&list, true),
        json!([item(json!({"merged": true}))])
    );
    // Without a version the key is unknown, and rendering leaves it out.
    let bare = parse(&json!([item(json!({"version": null}))]), false).expect("reads");
    assert_eq!(bare[0].version, None);
    assert!(!bare[0].merged);
    assert_eq!(
        render_changes(&bare, false),
        json!([item(json!({"version": null}))])
    );
    let mut with = bare.clone();
    with[0].version = Some(2);
    assert_eq!(
        render_changes(&with, false),
        json!([item(json!({"version": null}))])
    );
    assert_eq!(render_changes(&with, true)[0]["version"], 2);
    // A version absent from a deployment record is out of shape too.
    assert!(parse(&json!([item(json!({"version": null}))]), true).is_err());
}

#[test]
fn a_change_list_out_of_shape_is_refused_naming_the_file() {
    let cases: Vec<(&str, serde_json::Value, bool)> = vec![
        ("not a list", json!({}), true),
        ("empty", json!([]), true),
        ("item not an object", json!(["x"]), true),
        ("unknown key", json!([item(json!({"extra": 1}))]), true),
        ("version unknown without", json!([item(json!({}))]), false),
        (
            "no platform",
            json!([item(json!({"platform": null}))]),
            true,
        ),
        (
            "platform not text",
            json!([item(json!({"platform": 1}))]),
            true,
        ),
        (
            "bad platform",
            json!([item(json!({"platform": "bitbucket"}))]),
            true,
        ),
        ("no number", json!([item(json!({"number": null}))]), true),
        ("number 0", json!([item(json!({"number": 0}))]), true),
        (
            "number fractional",
            json!([item(json!({"number": 1.5}))]),
            true,
        ),
        (
            "number negative",
            json!([item(json!({"number": -1}))]),
            true,
        ),
        ("number text", json!([item(json!({"number": "1"}))]), true),
        ("no version", json!([item(json!({"version": null}))]), true),
        ("version 0", json!([item(json!({"version": 0}))]), true),
        ("no url", json!([item(json!({"url": null}))]), true),
        ("empty url", json!([item(json!({"url": ""}))]), true),
        (
            "no recorded_at",
            json!([item(json!({"recorded_at": null}))]),
            true,
        ),
        (
            "merged false",
            json!([item(json!({"merged": false}))]),
            true,
        ),
        (
            "merged text",
            json!([item(json!({"merged": "true"}))]),
            true,
        ),
        (
            "out of order by number",
            json!([item(json!({"number": 9})), item(json!({"number": 3}))]),
            true,
        ),
        (
            "out of order by forge",
            json!([
                item(json!({})),
                item(json!({"platform": "github", "number": 99}))
            ]),
            true,
        ),
        (
            "repeated",
            json!([item(json!({})), item(json!({"version": 5}))]),
            true,
        ),
    ];
    for (name, value, with_version) in cases {
        let error = parse(&value, with_version).expect_err(name);
        assert_eq!(error.code, "deployment_state_shape", "{name}");
        assert!(error.message.contains("/ws/r.json"), "{name}: {error}");
    }
    let order = parse(
        &json!([item(json!({"number": 9})), item(json!({"number": 3}))]),
        true,
    )
    .expect_err("order");
    assert!(order.message.contains("out of order"), "{order}");
    let repeat = parse(&json!([item(json!({})), item(json!({}))]), true).expect_err("repeat");
    assert!(repeat.message.contains("repeats"), "{repeat}");
    // Sorted by forge name, then number.
    let sorted = parse(
        &json!([
            item(json!({"platform": "azure", "number": 50})),
            item(json!({"platform": "github", "number": 1})),
            item(json!({"platform": "github", "number": 2})),
            item(json!({"platform": "gitlab", "number": 1})),
        ]),
        true,
    )
    .expect("sorted");
    assert_eq!(sorted.len(), 4);
}

#[test]
fn add_inserts_in_order_and_refreshes_a_change_already_there() {
    let mut list = Vec::new();
    add(&mut list, pr(5));
    add(&mut list, pr(2));
    add(&mut list, change(Forge::Azure, 9, 1, "t"));
    add(&mut list, change(Forge::GitLab, 1, 1, "t"));
    add(&mut list, pr(7));
    let order: Vec<(Forge, u64)> = list.iter().map(|c| (c.forge, c.number)).collect();
    assert_eq!(
        order,
        [
            (Forge::Azure, 9),
            (Forge::GitHub, 2),
            (Forge::GitHub, 5),
            (Forge::GitHub, 7),
            (Forge::GitLab, 1)
        ]
    );
    // The same change again: url, version and time refresh; nothing is added.
    let mut again = change(Forge::GitHub, 5, 8, "2027-01-01T00:00:00+00:00");
    again.url = "https://elsewhere/5".into();
    add(&mut list, again);
    assert_eq!(list.len(), 5);
    let held = &list[2];
    assert_eq!(held.url, "https://elsewhere/5");
    assert_eq!(held.version, Some(8));
    assert_eq!(held.recorded_at, "2027-01-01T00:00:00+00:00");
    assert!(!held.merged);
    // Merged is sticky both ways.
    let mut merged = pr(5);
    merged.merged = true;
    add(&mut list, merged);
    assert!(list[2].merged);
    add(&mut list, pr(5));
    assert!(
        list[2].merged,
        "a later run of the open change keeps merged"
    );
    assert_eq!(list[2].version, Some(1), "and still refreshes the rest");
    // A refresh with an older version still overwrites: the run is newest.
}

#[test]
fn union_is_sorted_and_keeps_the_newer_change() {
    let a = vec![pr(1), pr(3)];
    let b = vec![pr(2), change(Forge::Azure, 4, 1, "t")];
    let both = union(&a, &b);
    let order: Vec<(Forge, u64)> = both.iter().map(|c| (c.forge, c.number)).collect();
    assert_eq!(
        order,
        [
            (Forge::Azure, 4),
            (Forge::GitHub, 1),
            (Forge::GitHub, 2),
            (Forge::GitHub, 3)
        ]
    );
    assert_eq!(union(&a, &[]), a);
    assert_eq!(union(&[], &a), a);
    // The higher version wins, whichever side holds it.
    let old = change(Forge::GitHub, 1, 2, "2026-12-30T00:00:00+00:00");
    let new = change(Forge::GitHub, 1, 3, "2026-12-01T00:00:00+00:00");
    let one = |a: &Change, b: &Change| union(std::slice::from_ref(a), std::slice::from_ref(b));
    assert_eq!(one(&old, &new), vec![new.clone()]);
    assert_eq!(one(&new, &old), vec![new.clone()]);
    // On an equal version the later `recorded_at` wins.
    let early = change(Forge::GitHub, 1, 3, "2026-12-01T00:00:00+00:00");
    let late = change(Forge::GitHub, 1, 3, "2026-12-02T00:00:00+00:00");
    assert_eq!(one(&early, &late), vec![late.clone()]);
    assert_eq!(one(&late, &early), vec![late.clone()]);
    // Merged is sticky: the newer side may be the open one.
    let mut merged = old.clone();
    merged.merged = true;
    assert!(one(&merged, &new)[0].merged);
    assert!(one(&new, &merged)[0].merged);
    assert_eq!(one(&new, &merged)[0].version, Some(3));
    assert!(!one(&old, &new)[0].merged);
}

// ---- Bind, unbind and save ----

fn empty_record(fs: &MemoryFs) -> DeploymentRecord {
    DeploymentRecord::load(fs, Path::new(WS), UUID).expect("empty")
}

fn text(id: &str) -> ExternalId {
    ExternalId::Text(id.to_owned())
}

#[test]
fn bind_unbind_and_save_round_trip_through_the_file() {
    let fs = MemoryFs::new();
    let mut record = empty_record(&fs);
    assert_eq!(
        record.bind("sentinel_one", " s1 ", &ExternalId::Int(12), pr(4)),
        Ok("12".to_owned())
    );
    record
        .bind("sentinel_one", "s1", &text("13"), pr(3))
        .expect("rebinds");
    record
        .bind("splunk", "sp", &text("The search"), pr(4))
        .expect("derived");
    record
        .bind("sentinel_one", "other", &text("20"), pr(4))
        .expect("another tenant");
    assert_eq!(record.get("sentinel_one", "s1"), Some("13"));
    assert_eq!(record.get("splunk", "sp"), Some("The search"));
    let numbers: Vec<u64> = record
        .changes_of("sentinel_one", "s1")
        .iter()
        .map(|c| c.number)
        .collect();
    assert_eq!(numbers, [3, 4]);
    assert!(!record.exists);
    record.save(&fs).expect("saves");
    assert!(record.exists);
    assert!(fs.is_file(&record.path));
    let mut back = empty_record(&fs);
    assert!(back.exists);
    assert_eq!(back.platforms, record.platforms);
    assert_eq!(back.changes, record.changes);
    assert_eq!(back.render().expect("text"), record.render().expect("text"));

    // Unbinding takes the binding and its changes, and an empty platform.
    assert_eq!(back.unbind("sentinel_one", " s1 "), Some("13".to_owned()));
    assert_eq!(back.unbind("sentinel_one", "s1"), None);
    assert_eq!(back.unbind("nobody", "s1"), None);
    assert!(back.changes_of("sentinel_one", "s1").is_empty());
    assert!(back.platforms.contains_key("sentinel_one"));
    assert_eq!(back.unbind("sentinel_one", "other"), Some("20".to_owned()));
    assert!(!back.platforms.contains_key("sentinel_one"));
    assert!(!back.changes.contains_key("sentinel_one"));
    assert!(!back.is_empty());
    back.save(&fs).expect("saves");
    assert!(fs.is_file(&back.path));
    // The last binding goes, and the file with it.
    assert_eq!(back.unbind("splunk", "sp"), Some("The search".to_owned()));
    assert!(back.platforms.is_empty() && back.changes.is_empty());
    assert!(back.is_empty());
    back.save(&fs).expect("deletes");
    assert!(!back.exists);
    assert!(!fs.is_file(&back.path));
    assert!(!empty_record(&fs).exists);
}

#[test]
fn a_record_with_a_displaced_id_is_not_empty_and_is_kept() {
    let fs = MemoryFs::new();
    let mut record = empty_record(&fs);
    record
        .displaced
        .entry("sentinel_one".into())
        .or_default()
        .insert("t".into(), vec![json!("1")]);
    assert!(!record.is_empty());
    record.save(&fs).expect("saves");
    assert!(fs.is_file(&record.path));
    let mut duplicates = empty_record(&fs);
    duplicates.displaced.clear();
    duplicates
        .duplicates
        .entry("sentinel_one".into())
        .or_default()
        .insert("t".into(), vec![json!("1")]);
    assert!(!duplicates.is_empty());
}

#[test]
fn bind_refuses_what_a_record_does_not_take_and_changes_nothing() {
    let fs = MemoryFs::new();
    let mut record = empty_record(&fs);
    let before = record.clone();
    let cases: Vec<(&str, &str, ExternalId, &str)> = vec![
        ("acme", "t", text("1"), "deployment_state_platform"),
        ("sentinel_one", "t", text("01"), "external_id_shape"),
        (
            "sentinel_one",
            "t",
            ExternalId::Int(-1),
            "external_id_shape",
        ),
        ("sentinel_one", "  ", text("1"), "external_id_shape"),
        ("crowdstrike", "t", text(" "), "external_id_shape"),
        ("sysdig", "t", text("1"), "deployment_state_shape"),
        ("splunk", "t", text("  "), "deployment_state_shape"),
        ("splunk", "t", ExternalId::Int(5), "deployment_state_shape"),
        ("splunk", " ", text("x"), "deployment_state_shape"),
    ];
    for (platform, tenant, id, code) in cases {
        let error = record
            .bind(platform, tenant, &id, pr(1))
            .expect_err(platform);
        assert_eq!(error.code, code, "{platform} {tenant:?} {id:?}: {error}");
    }
    assert_eq!(record, before);
}

#[test]
fn a_sysdig_binding_is_an_object_and_leaves_with_its_object() {
    let fs = MemoryFs::new();
    let mut record = empty_record(&fs);
    let binding = SysdigBinding::new("20541", sysdig::Recorded::new("Shell", vec![104]));
    assert_eq!(
        record.bind_sysdig(" sd ", &binding, pr(2)),
        Ok("20541".to_owned())
    );
    assert_eq!(record.get("sysdig", "sd"), Some("20541"));
    assert_eq!(record.changes_of("sysdig", "sd").len(), 1);
    record.save(&fs).expect("saves");
    let again = empty_record(&fs);
    assert_eq!(again.sysdig, record.sysdig);
    let object = &again.sysdig["sd"];
    assert_eq!(object["name"], "Shell");
    assert_eq!(object["policies"], json!([104]));
    let before = record.clone();
    let blank = SysdigBinding::new("5", sysdig::Recorded::new(" ", vec![]));
    let error = record
        .bind_sysdig("sd", &blank, pr(9))
        .expect_err("blank name");
    assert_eq!(error.code, "deployment_state_shape");
    assert_eq!(record, before);
    assert_eq!(record.unbind("sysdig", "sd"), Some("20541".to_owned()));
    assert!(record.sysdig.is_empty());
    assert!(record.is_empty());
}

#[test]
fn a_changed_binding_keeps_its_place_and_extra_keys_survive_a_save() {
    let fs = MemoryFs::new();
    put(
        &fs,
        &format!("{UUID}.json"),
        &record_text(|d| d["zeta"] = json!(1)),
    );
    let mut record = empty_record(&fs);
    record
        .bind("sentinel_one", "t", &text("8"), pr(1))
        .expect("rebinds");
    record.save(&fs).expect("saves");
    let back = empty_record(&fs);
    assert_eq!(back.get("sentinel_one", "t"), Some("8"));
    assert_eq!(back.extra["zeta"], json!(1));
    let numbers: Vec<u64> = back
        .changes_of("sentinel_one", "t")
        .iter()
        .map(|c| c.number)
        .collect();
    assert_eq!(numbers, [1, 3]);
}

#[test]
fn the_constants_and_the_folder() {
    assert_eq!(DEPLOYMENT_SCHEMA, "inflight.deployment::1.0");
    assert_eq!(
        record_dir(Path::new("/w")),
        Path::new("/w/.opentide/inflight/deployment")
    );
}
