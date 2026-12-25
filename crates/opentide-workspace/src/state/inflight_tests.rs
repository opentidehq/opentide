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
    assert_eq!(valid.len(), 5);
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

/// Production deployed a rule whole (#4781): no entry of the tenant names a
/// policy it left any more, and another rule's entries stay as they are.
#[test]
fn a_settled_sysdig_rule_is_in_no_policy_production_left() {
    let held = |id: &str, policies: &[i64]| json!({"id": id, "name": "A", "policies": policies});
    let mut record =
        DeploymentRecord::load(&crate::MemoryFs::new(), Path::new("/ws"), UUID).expect("empty");
    let lists = vec![held("42", &[7, 8]), held("43", &[8])];
    record.set_displaced("sysdig", "t", lists.clone()).unwrap();
    record.set_duplicates("sysdig", "t", lists.clone()).unwrap();
    record.set_joined("t", lists).unwrap();
    record.set_joined("other", vec![held("42", &[8])]).unwrap();
    assert!(record.settle_sysdig(" t ", "42", &[7]).unwrap());
    let left = [held("42", &[7]), held("43", &[8])];
    assert_eq!(record.displaced["sysdig"]["t"], left);
    assert_eq!(record.duplicates["sysdig"]["t"], left);
    assert_eq!(record.joined["sysdig"]["t"], [held("43", &[8])]);
    assert_eq!(record.joined["sysdig"]["other"], [held("42", &[8])]);
    assert!(!record.settle_sysdig("t", "42", &[7]).unwrap());
}

/// `joined` (#4780): a record may hold nothing else, what it says of a rule
/// is known with the rest, and clearing it empties the record.
#[test]
fn the_fifth_valid_fixture_holds_only_the_policies_joined_beside_the_shard() {
    const JOINED: &str = "00000000-0000-4000-8003-000000000045";
    let fs = MemoryFs::new();
    let (name, text) = fixtures("valid").remove(4);
    put(&fs, &name, &text);
    let mut record = DeploymentRecord::load(&fs, Path::new(WS), JOINED).expect("loads");
    assert!(record.platforms.is_empty() && !record.is_empty());
    let known = record.sysdig_known(" sysdig-lab ");
    assert_eq!(known.len(), 1);
    assert_eq!(known[0].0, "20541");
    assert_eq!(known[0].1.policies, [7, 12]);
    assert!(record.sysdig_known("other").is_empty());
    let before = record.clone();
    let none = json!({"id": "1", "name": "A", "policies": []});
    let error = record
        .set_joined("sysdig-lab", vec![none])
        .expect_err("no policy");
    assert_eq!(error.code, "deployment_state_shape");
    assert!(error.message.contains("names no policy"), "{error}");
    assert_eq!(record, before);
    record
        .set_joined(" sysdig-lab ", Vec::new())
        .expect("clears");
    assert!(record.is_empty());
}

/// All the record says of a tenant's Sysdig rules, the binding first.
#[test]
fn every_section_says_which_policies_a_sysdig_rule_is_in() {
    let entry = |id: &str, policy: i64| json!({"id": id, "name": "A", "policies": [policy]});
    let mut record = read(&record_text(|_| {})).expect("reads");
    let bound = sysdig::SysdigBinding::new("1", sysdig::Recorded::new("A", vec![1]));
    record.bind_sysdig("t", &bound, pr(1)).expect("binds");
    record
        .set_displaced("sysdig", "t", vec![entry("2", 2)])
        .expect("sets");
    record
        .set_duplicates("sysdig", "t", vec![entry("3", 3)])
        .expect("sets");
    record.set_joined("t", vec![entry("4", 4)]).expect("sets");
    let known: Vec<_> = (record.sysdig_known("t").into_iter())
        .map(|(id, recorded)| (id, recorded.policies))
        .collect();
    let of = |id: &str, policy: i64| (id.to_owned(), vec![policy]);
    assert_eq!(known, [of("1", 1), of("2", 2), of("3", 3), of("4", 4)]);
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
        // Checked under the derived fixture's name (deployment-state 1.25).
        "derived-duplicates-unsorted.json"
        | "derived-duplicates-bound.json"
        | "derived-displaced.json" => (
            "00000000-0000-4000-8003-000000000044.json",
            "deployment_state_shape",
        ),
        _ => (valid, "deployment_state_shape"),
    }
}

#[test]
fn every_invalid_fixture_fails_with_its_code_and_names_the_file() {
    let invalid = fixtures("invalid");
    assert_eq!(invalid.len(), 24);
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
        .entry("datadog".into())
        .or_default()
        .insert("t".into(), vec![json!("x4k-9qa-m2p")]);
    let back = read(&record.render().expect("renders")).expect("reads back");
    assert_eq!(back.displaced, record.displaced);
    assert_eq!(back.duplicates, record.duplicates);
}

#[test]
fn displaced_takes_only_the_platforms_that_keep_an_id_and_duplicates_every_one() {
    const DERIVED: [&str; 5] = [
        "splunk",
        "sentinel",
        "elastic",
        "microsoft_defender",
        "carbon_black_cloud",
    ];
    for platform in DERIVED {
        let error = read(&record_text(|d| {
            d["displaced"] = json!({platform: {"t": ["x"]}});
        }))
        .expect_err(platform);
        assert_eq!(error.code, "deployment_state_shape", "displaced {platform}");
        assert!(error.message.contains("keeps no id"), "{error}");
        // A derived address a later run replaced is listed under
        // `duplicates` (deployment-state 1.25): sorted, distinct, non-blank.
        let record = read(&record_text(|d| {
            d["duplicates"] = json!({platform: {"t": ["a b", "x"]}});
        }))
        .expect(platform);
        assert_eq!(
            record.duplicates[platform]["t"],
            [json!("a b"), json!("x")],
            "{platform}"
        );
        for (list, says) in [
            (json!(["x", "a"]), "out of order"),
            (json!(["x", "x"]), "repeats an id"),
            (json!([" "]), "blank address"),
            (json!([]), "empty list"),
        ] {
            let error = read(&record_text(|d| {
                d["duplicates"] = json!({platform: {"t": list.clone()}});
            }))
            .expect_err(platform);
            assert!(error.message.contains(says), "{platform} {list}: {error}");
        }
    }
    for name in ["displaced", "duplicates"] {
        for platform in [
            "sentinel_one",
            "crowdstrike",
            "harfanglab",
            "bitdefender",
            "graylog",
            "exabeam",
            "google_secops",
            "datadog",
        ] {
            let kept = IndexMap::from([("t".to_owned(), vec![json!("1")])]);
            let mut record = read(&record_text(|_| {})).expect("reads");
            let held = if name == "displaced" {
                &mut record.displaced
            } else {
                &mut record.duplicates
            };
            held.insert(platform.to_owned(), kept);
            // Whether the id is in the platform's shape is another rule: only
            // the platform's admission is under test, so a refusal names it.
            if let Err(error) = record.validate() {
                assert!(
                    !error.message.contains("keeps no id"),
                    "{platform}: {error}"
                );
            }
        }
    }
    // The writer refuses `displaced` on a derived platform, and changes
    // nothing; `duplicates` it takes.
    let mut record = read(&record_text(|_| {})).expect("reads");
    let before = record.clone();
    assert_eq!(
        record
            .set_displaced("splunk", "t", vec![json!("a")])
            .expect_err("derived")
            .code,
        "deployment_state_shape"
    );
    assert_eq!(record, before);
    record
        .set_duplicates("splunk", "t", vec![json!("a")])
        .expect("derived duplicates");
    // A record that holds a displaced one directly is not written.
    record
        .displaced
        .entry("splunk".into())
        .or_default()
        .insert("t".into(), vec![json!("a")]);
    let error = record.render().expect_err("refused");
    assert_eq!(error.kind(), std::io::ErrorKind::InvalidData);
    assert!(
        error.to_string().contains("deployment_state_shape"),
        "{error}"
    );
}

#[test]
fn an_empty_displaced_or_duplicates_object_is_refused_on_load() {
    for name in ["displaced", "duplicates"] {
        for value in [json!({}), json!({"sentinel_one": {}})] {
            let error = read(&record_text(|d| d[name] = value.clone())).expect_err(name);
            assert_eq!(error.code, "deployment_state_shape", "{name} {value}");
            assert!(error.message.contains("empty object"), "{error}");
        }
    }
}

#[test]
fn the_set_methods_check_what_they_keep_and_an_empty_list_clears() {
    let mut record = read(&record_text(|_| {})).expect("reads");
    record
        .set_displaced("sentinel_one", " t ", vec![json!("2"), json!("3")])
        .expect("sets");
    record
        .set_duplicates("sentinel_one", "t", vec![json!("4")])
        .expect("sets");
    assert_eq!(record.displaced["sentinel_one"]["t"].len(), 2);
    let before = record.clone();
    let bad: Vec<Vec<serde_json::Value>> = vec![
        vec![json!("3"), json!("2")],
        vec![json!("2"), json!("2")],
        vec![json!("01")],
        vec![json!(5)],
    ];
    for list in bad {
        let error = record
            .set_displaced("sentinel_one", "t", list.clone())
            .expect_err("refused");
        assert_eq!(error.code, "deployment_state_shape", "{list:?}");
        assert_eq!(record, before);
    }
    assert!(
        record
            .set_displaced("sentinel_one", " ", vec![json!("2")])
            .is_err()
    );
    assert_eq!(
        record
            .set_displaced("acme", "t", vec![json!("2")])
            .expect_err("unknown")
            .code,
        "deployment_state_platform"
    );
    assert_eq!(record, before);
    record
        .set_displaced("sentinel_one", "t", vec![])
        .expect("clears");
    assert!(record.displaced.is_empty());
    assert_eq!(record.duplicates["sentinel_one"]["t"], [json!("4")]);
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

#[test]
fn union_compares_recorded_at_as_instants() {
    let one = |a: &Change, b: &Change| union(std::slice::from_ref(a), std::slice::from_ref(b));
    let zulu = change(Forge::GitHub, 1, 1, "2026-01-01T00:00:00Z");
    let numeric = change(Forge::GitHub, 1, 1, "2026-01-01T00:00:00+00:00");
    // The same instant is no newer: the tie goes to the later text, so the
    // union is the same whichever side came first.
    assert_eq!(one(&zulu, &numeric), vec![zulu.clone()]);
    assert_eq!(one(&numeric, &zulu), vec![zulu.clone()]);
    // Then to the greater url.
    let mut elsewhere = zulu.clone();
    elsewhere.url.push_str("/again");
    assert_eq!(one(&zulu, &elsewhere), vec![elsewhere.clone()]);
    assert_eq!(one(&elsewhere, &zulu), vec![elsewhere.clone()]);
    // 01:00 at +02:00 is 23:00 the day before: earlier than midnight Z, which
    // is later as text.
    let offset = change(Forge::GitHub, 1, 1, "2026-01-01T01:00:00+02:00");
    assert_eq!(one(&offset, &zulu), vec![zulu.clone()]);
    assert_eq!(one(&zulu, &offset), vec![zulu.clone()]);
    // `Z` sorts after `+` as text, so the text order said the other thing.
    let later = change(Forge::GitHub, 1, 1, "2026-01-01T00:00:01+00:00");
    assert_eq!(one(&zulu, &later), vec![later.clone()]);
    assert_eq!(one(&later, &zulu), vec![later.clone()]);
    // Text that is no instant falls back to a text comparison.
    let a = change(Forge::GitHub, 1, 1, "a");
    let b = change(Forge::GitHub, 1, 1, "b");
    assert_eq!(one(&a, &b), vec![b.clone()]);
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

// ---- Writers never write what `load` refuses ----

fn invalid_changes() -> Vec<(&'static str, Change)> {
    let mut no_version = pr(1);
    no_version.version = None;
    let mut zero_version = pr(1);
    zero_version.version = Some(0);
    let mut zero_number = pr(1);
    zero_number.number = 0;
    let mut no_url = pr(1);
    no_url.url.clear();
    let mut no_time = pr(1);
    no_time.recorded_at.clear();
    vec![
        ("version None", no_version),
        ("version 0", zero_version),
        ("number 0", zero_number),
        ("empty url", no_url),
        ("empty recorded_at", no_time),
    ]
}

#[test]
fn bind_and_bind_sysdig_refuse_a_change_load_would_refuse_and_change_nothing() {
    let fs = MemoryFs::new();
    let mut record = empty_record(&fs);
    record
        .bind("sentinel_one", "t", &text("7"), pr(3))
        .expect("binds");
    let before = record.clone();
    let binding = SysdigBinding::new("20541", sysdig::Recorded::new("Shell", vec![104]));
    for (what, bad) in invalid_changes() {
        let error = record
            .bind("sentinel_one", "t", &text("8"), bad.clone())
            .expect_err(what);
        assert_eq!(error.code, "deployment_state_shape", "{what}");
        let error = record
            .bind("splunk", "t", &text("a"), bad.clone())
            .expect_err(what);
        assert_eq!(error.code, "deployment_state_shape", "{what}");
        let error = record.bind_sysdig("t", &binding, bad).expect_err(what);
        assert_eq!(error.code, "deployment_state_shape", "{what}");
        assert_eq!(record, before, "{what}");
    }
}

type Build = Box<dyn Fn(&mut DeploymentRecord)>;

fn base(fs: &MemoryFs) -> DeploymentRecord {
    let mut record = empty_record(fs);
    record
        .bind("sentinel_one", "t", &text("7"), pr(3))
        .expect("binds");
    record
}

fn put_displaced(record: &mut DeploymentRecord, platform: &str, list: Vec<serde_json::Value>) {
    record
        .displaced
        .entry(platform.into())
        .or_default()
        .insert("t".into(), list);
}

/// A list out of order and one that repeats a change are told apart, at the change after the
/// one it is compared with.
#[test]
fn a_change_list_says_whether_it_repeats_or_is_out_of_order() {
    let problem = |list: &[Change]| {
        check_change_list(Path::new("/ws/r.json"), "changes.p.t", list, true)
            .map_err(|error| error.message)
    };
    assert_eq!(problem(&[pr(1), pr(3), pr(4)]), Ok(()));
    let unsorted = problem(&[pr(1), pr(3), pr(2)]).expect_err("out of order");
    assert!(
        unsorted.contains("changes.p.t[2] is out of order (sorted by platform, then number)"),
        "{unsorted}"
    );
    let repeated = problem(&[pr(1), pr(3), pr(3)]).expect_err("repeated");
    assert!(
        repeated.contains("changes.p.t[2] repeats a change"),
        "{repeated}"
    );
}

#[test]
#[expect(clippy::too_many_lines, reason = "a table of cases")]
fn save_writes_what_load_reads_back_and_refuses_the_rest_before_writing() {
    let valid: Vec<(&str, Build)> = vec![
        ("one binding", Box::new(|_| {})),
        (
            "several platforms and changes",
            Box::new(|r| {
                r.bind("sentinel_one", "t", &text("8"), pr(1))
                    .expect("binds");
                r.bind("splunk", "s", &text("A rule"), pr(2))
                    .expect("binds");
                r.bind(
                    "crowdstrike",
                    "c",
                    &text("c5e1b2a0e4c84f0a9d3b7e6a1c8f0d41"),
                    pr(2),
                )
                .expect("binds");
                r.bind(
                    "sentinel_one",
                    "u",
                    &ExternalId::Int(9),
                    change(Forge::GitLab, 4, 2, "2026-01-01T00:00:00Z"),
                )
                .expect("binds");
            }),
        ),
        (
            "a sysdig binding",
            Box::new(|r| {
                let binding =
                    SysdigBinding::new("20541", sysdig::Recorded::new("Shell", vec![104]));
                r.bind_sysdig("sd", &binding, pr(5)).expect("binds");
            }),
        ),
        (
            "displaced and duplicates",
            Box::new(|r| {
                r.set_displaced("sentinel_one", "t", vec![json!("2"), json!("3")])
                    .expect("sets");
                r.set_duplicates("datadog", "d", vec![json!("a-b-c")])
                    .expect("sets");
            }),
        ),
        (
            "a merged change",
            Box::new(|r| {
                let mut merged = pr(3);
                merged.merged = true;
                r.bind("sentinel_one", "t", &text("7"), merged)
                    .expect("binds");
            }),
        ),
        (
            "displaced only",
            Box::new(|r| {
                r.unbind("sentinel_one", "t");
                r.set_displaced("sentinel_one", "t", vec![json!("2")])
                    .expect("sets");
            }),
        ),
    ];
    let invalid: Vec<(&str, Build)> = vec![
        (
            "version None",
            Box::new(|r| r.changes["sentinel_one"]["t"][0].version = None),
        ),
        (
            "version 0",
            Box::new(|r| r.changes["sentinel_one"]["t"][0].version = Some(0)),
        ),
        (
            "number 0",
            Box::new(|r| r.changes["sentinel_one"]["t"][0].number = 0),
        ),
        (
            "empty url",
            Box::new(|r| r.changes["sentinel_one"]["t"][0].url.clear()),
        ),
        (
            "empty recorded_at",
            Box::new(|r| r.changes["sentinel_one"]["t"][0].recorded_at.clear()),
        ),
        ("no changes at all", Box::new(|r| r.changes.clear())),
        (
            "a change with no binding",
            Box::new(|r| {
                r.changes
                    .entry("splunk".into())
                    .or_default()
                    .insert("x".into(), vec![pr(1)]);
            }),
        ),
        (
            "an empty change list",
            Box::new(|r| r.changes["sentinel_one"]["t"].clear()),
        ),
        (
            "changes out of order",
            Box::new(|r| r.changes["sentinel_one"]["t"].push(pr(1))),
        ),
        (
            "a repeated change",
            Box::new(|r| r.changes["sentinel_one"]["t"].push(pr(3))),
        ),
        (
            "an empty platform map",
            Box::new(|r| {
                r.platforms.insert("splunk".into(), IndexMap::new());
            }),
        ),
        (
            "a padded tenant name",
            Box::new(|r| {
                r.platforms["sentinel_one"].insert(" u".into(), "1".into());
            }),
        ),
        (
            "an id not in its stored form",
            Box::new(|r| r.platforms["sentinel_one"]["t"] = "07".into()),
        ),
        (
            "a blank derived address",
            Box::new(|r| {
                r.platforms
                    .entry("splunk".into())
                    .or_default()
                    .insert("s".into(), " ".into());
            }),
        ),
        (
            "a derived duplicate the record binds",
            Box::new(|r| {
                let bound = r.get("elastic", "t").map(str::to_owned);
                let address = bound.unwrap_or_else(|| "x".to_owned());
                r.platforms
                    .entry("elastic".into())
                    .or_default()
                    .insert("t".into(), address.clone());
                r.changes
                    .entry("elastic".into())
                    .or_default()
                    .insert("t".into(), vec![pr(41)]);
                r.duplicates
                    .entry("elastic".into())
                    .or_default()
                    .insert("t".into(), vec![json!(address)]);
            }),
        ),
        (
            "displaced on a derived platform",
            Box::new(|r| put_displaced(r, "splunk", vec![json!("a")])),
        ),
        (
            "displaced on a derived platform",
            Box::new(|r| {
                r.displaced
                    .entry("elastic".into())
                    .or_default()
                    .insert("t".into(), vec![json!("a")]);
            }),
        ),
        (
            "displaced out of order",
            Box::new(|r| put_displaced(r, "sentinel_one", vec![json!("3"), json!("2")])),
        ),
        (
            "displaced repeating an id",
            Box::new(|r| put_displaced(r, "sentinel_one", vec![json!("2"), json!("2")])),
        ),
        (
            "displaced empty list",
            Box::new(|r| put_displaced(r, "sentinel_one", vec![])),
        ),
        (
            "displaced bad id",
            Box::new(|r| put_displaced(r, "sentinel_one", vec![json!("abc")])),
        ),
        (
            "displaced empty platform map",
            Box::new(|r| {
                r.displaced.insert("sentinel_one".into(), IndexMap::new());
            }),
        ),
        (
            "a sysdig id with no object",
            Box::new(|r| {
                r.platforms
                    .entry("sysdig".into())
                    .or_default()
                    .insert("sd".into(), "5".into());
                r.changes
                    .entry("sysdig".into())
                    .or_default()
                    .insert("sd".into(), vec![pr(1)]);
            }),
        ),
    ];
    for (what, build) in &valid {
        let fs = MemoryFs::new();
        let mut record = base(&fs);
        build(&mut record);
        record
            .save(&fs)
            .unwrap_or_else(|error| panic!("{what}: {error}"));
        let back = empty_record(&fs);
        assert!(back.exists, "{what}");
        assert_eq!(back.platforms, record.platforms, "{what}");
        assert_eq!(back.changes, record.changes, "{what}");
        assert_eq!(back.displaced, record.displaced, "{what}");
        assert_eq!(back.duplicates, record.duplicates, "{what}");
        assert_eq!(back.sysdig, record.sysdig, "{what}");
        assert_eq!(
            back.render().expect("text"),
            record.render().expect("text"),
            "{what}"
        );
    }
    for (what, build) in &invalid {
        let fs = MemoryFs::new();
        let mut record = base(&fs);
        build(&mut record);
        let error = record.save(&fs).expect_err(what);
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidData, "{what}");
        assert!(
            error.to_string().contains("deployment_state_shape"),
            "{what}: {error}"
        );
        assert!(!fs.is_file(&record.path), "{what}: nothing is written");
        assert!(!record.exists, "{what}");
        assert!(record.render().is_err(), "{what}");
    }
}

/// A Sysdig binding of *id*, recording *policies* and nothing else.
fn sysdig_bound(id: &str, policies: Vec<i64>) -> sysdig::SysdigBinding {
    sysdig::SysdigBinding::new(
        id,
        sysdig::Recorded {
            name: "Rule".to_owned(),
            policies,
            replaces: None,
            tuning: false,
        },
    )
}

/// The binding a run sees: the shard's; the record's only when the run
/// records and the shard has none, for an id and a whole Sysdig binding.
#[test]
fn a_run_sees_the_shards_binding_then_the_records_when_it_records() {
    let fs = MemoryFs::new();
    let ws = Path::new(WS);
    let mut record = DeploymentRecord::load(&fs, ws, UUID).unwrap();
    record
        .bind("sentinel_one", "lab", &ExternalId::Int(41), pr(9))
        .unwrap();
    record
        .bind_sysdig("lab", &sysdig_bound("10", vec![3]), pr(9))
        .unwrap();
    record.save(&fs).unwrap();
    let seen = |platform, records| seen_id(&fs, ws, UUID, platform, "lab", records).unwrap();
    assert_eq!(seen("sentinel_one", true).as_deref(), Some("41"));
    assert_eq!(seen("sentinel_one", false), None);
    assert_eq!(seen("crowdstrike", true), None);
    let sysdig = |records| seen_sysdig(&fs, ws, UUID, "lab", records).unwrap();
    assert_eq!(sysdig(true), Some(sysdig_bound("10", vec![3])));
    assert_eq!(sysdig(false), None);
    // The shard's binding wins, whole: the record's policies are not mixed in.
    let mut shard = Shard::load(&fs, ws, UUID).unwrap();
    shard
        .set("sentinel_one", "lab", &ExternalId::Int(7))
        .unwrap();
    shard
        .set_sysdig("lab", &sysdig_bound("20", vec![]))
        .unwrap();
    shard.save(&fs).unwrap();
    assert_eq!(seen("sentinel_one", true).as_deref(), Some("7"));
    assert_eq!(seen("sentinel_one", false).as_deref(), Some("7"));
    assert_eq!(sysdig(true), Some(sysdig_bound("20", vec![])));
}

/// A run that records sees the record's Sysdig binding over the shard's where
/// it replaces the shard's id (a kept rename's new rule), and only then.
#[test]
fn a_record_that_replaces_the_shards_sysdig_rule_wins_for_a_run_that_records() {
    let replacing = |replaced: Option<&str>| {
        let mut binding = sysdig_bound("43", vec![3]);
        binding.recorded.replaces = replaced.map(|id| sysdig::Replaced::new(id, "Old"));
        binding
    };
    let committed = sysdig_bound("42", vec![7]);
    for (replaced, record_wins) in [(Some("42"), true), (Some("41"), false), (None, false)] {
        let fs = MemoryFs::new();
        let ws = Path::new(WS);
        let mut shard = Shard::load(&fs, ws, UUID).unwrap();
        shard.set_sysdig("lab", &committed).unwrap();
        shard.save(&fs).unwrap();
        let mut record = DeploymentRecord::load(&fs, ws, UUID).unwrap();
        record
            .bind_sysdig("lab", &replacing(replaced), pr(9))
            .unwrap();
        record.save(&fs).unwrap();
        let (binding, id) = if record_wins {
            (replacing(replaced), "43")
        } else {
            (committed.clone(), "42")
        };
        let seen = |records| seen_sysdig(&fs, ws, UUID, "lab", records).unwrap();
        let seen_as = |records| seen_id(&fs, ws, UUID, "sysdig", "lab", records).unwrap();
        assert_eq!(seen(true), Some(binding), "{replaced:?}");
        assert_eq!(seen_as(true).as_deref(), Some(id), "{replaced:?}");
        assert_eq!(seen(false), Some(committed.clone()), "{replaced:?}");
        assert_eq!(seen_as(false).as_deref(), Some("42"), "{replaced:?}");
    }
}

/// A run that records reads the record first: one that does not read is an
/// error even where the shard binds the tenant. A run that does not record
/// never reads it.
#[test]
fn an_unreadable_record_is_an_error_only_for_a_run_that_records() {
    let fs = MemoryFs::new();
    let ws = Path::new(WS);
    let mut shard = Shard::load(&fs, ws, UUID).unwrap();
    shard
        .set("sentinel_one", "lab", &ExternalId::Int(7))
        .unwrap();
    shard.save(&fs).unwrap();
    put(&fs, &format!("{UUID}.json"), "{ not json");
    assert!(seen_id(&fs, ws, UUID, "sentinel_one", "lab", true).is_err());
    assert!(seen_sysdig(&fs, ws, UUID, "lab", true).is_err());
    assert_eq!(
        seen_id(&fs, ws, UUID, "sentinel_one", "lab", false)
            .unwrap()
            .as_deref(),
        Some("7")
    );
    assert!(seen_sysdig(&fs, ws, UUID, "lab", false).unwrap().is_none());
}

/// A record's Sysdig binding says whether it names a tuning (sysdig-1.1,
/// line 591); a `duplicates` entry is no binding, whatever it says, and no
/// other platform's binding is one.
#[test]
fn record_bindings_flag_a_sysdig_tuning_binding_only() {
    let fs = MemoryFs::new();
    let ws = Path::new(WS);
    let mut record = DeploymentRecord::load(&fs, ws, UUID).unwrap();
    record
        .bind("sentinel_one", "lab", &ExternalId::Int(41), pr(9))
        .unwrap();
    let mut tuning = sysdig_bound("10", vec![]);
    tuning.recorded.tuning = true;
    record.bind_sysdig("lab", &tuning, pr(9)).unwrap();
    record
        .bind_sysdig("dev", &sysdig_bound("11", vec![]), pr(9))
        .unwrap();
    record
        .duplicates
        .entry("sysdig".to_owned())
        .or_default()
        .insert(
            "lab".to_owned(),
            vec![
                json!({"id": "12", "name": "Old", "policies": [], "tuning": true}),
                json!({"id": "13", "name": "Another", "policies": []}),
            ],
        );
    record.save(&fs).unwrap();
    let (ids, unusable) = record_bindings(&fs, ws);
    let found: Vec<(&str, &str, bool)> = ids
        .iter()
        .map(|bound| (bound.platform.as_str(), bound.id.as_str(), bound.tuning))
        .collect();
    assert_eq!(
        found,
        [
            ("sentinel_one", "41", false),
            ("sysdig", "11", false),
            ("sysdig", "10", true),
            ("sysdig", "12", false),
            ("sysdig", "13", false),
        ]
    );
    // Only the Sysdig duplicates may be taken back, by their own rule, and
    // only the tuning by its name.
    let back: Vec<Option<&str>> = ids.iter().map(|bound| bound.listed_by.as_deref()).collect();
    assert_eq!(back, [None, None, None, Some(UUID), Some(UUID)]);
    let named: Vec<_> = ids.iter().map(|b| b.listed_tuning.as_deref()).collect();
    assert_eq!(named, [None, None, None, Some("Old"), None]);
    assert!(unusable.is_empty());
}

/// The rule whose record lists a HarfangLab YARA file under `duplicates` may
/// take it back while the record binds no file there: nothing, or the rule's
/// Sigma address (#4852). Never that address, a displaced file, or a file
/// beside the one the record binds.
#[test]
fn a_rule_takes_back_its_own_listed_yara_file_only() {
    use super::super::write::inflight_derived;
    let held = [(None, true), (Some(UUID), true), (Some("src-B"), false)];
    for (binding, back) in held {
        let (fs, ws) = (MemoryFs::new(), Path::new(WS));
        let mut record = DeploymentRecord::load(&fs, ws, UUID).expect("writes");
        if let Some(id) = binding.filter(|id| *id != UUID) {
            record
                .bind("harfanglab", "lab", &text(id), pr(7))
                .expect("writes");
        }
        record
            .set_duplicates("harfanglab", "lab", vec![json!(UUID), json!("src-A")])
            .expect("writes");
        record
            .set_displaced("harfanglab", "lab", vec![json!("src-C")])
            .expect("writes");
        record.save(&fs).expect("writes");
        if binding == Some(UUID) {
            inflight_derived(&fs, ws, UUID, "harfanglab", "lab", UUID, &pr(7)).expect("writes");
        }
        let (ids, unusable) = record_bindings(&fs, ws);
        assert!(unusable.is_empty());
        let taken: Vec<_> = ids
            .iter()
            .filter_map(|bound| Some((bound.id.as_str(), bound.listed_by.as_deref()?)))
            .collect();
        let expected = [("src-A", UUID)];
        assert_eq!(taken, if back { &expected[..] } else { &[] }, "{binding:?}");
    }
}

/// Every id a record binds, with who binds it: a rule's bindings, Sysdig's
/// included, and the ids under `displaced` and `duplicates`, as text or a
/// Sysdig object's `id`, which no rule owns; an unreadable record is named.
#[test]
fn record_bindings_lists_each_bound_and_retiring_id() {
    let fs = MemoryFs::new();
    let ws = Path::new(WS);
    let mut record = DeploymentRecord::load(&fs, ws, UUID).unwrap();
    record
        .bind("sentinel_one", "lab", &ExternalId::Int(41), pr(9))
        .unwrap();
    record
        .bind_sysdig("lab", &sysdig_bound("10", vec![]), pr(9))
        .unwrap();
    record
        .duplicates
        .entry("sentinel_one".to_owned())
        .or_default()
        .insert("lab".to_owned(), vec![json!("43")]);
    record
        .displaced
        .entry("sysdig".to_owned())
        .or_default()
        .insert(
            "lab".to_owned(),
            vec![json!({"id": "12", "name": "Old", "policies": [9]})],
        );
    record.save(&fs).unwrap();
    put(&fs, &format!("{OTHER}.json"), "{ not json");
    let (ids, unusable) = record_bindings(&fs, ws);
    let found: Vec<(&str, &str, &RecordOwner)> = ids
        .iter()
        .map(|bound| (bound.platform.as_str(), bound.id.as_str(), &bound.owner))
        .collect();
    let rule = RecordOwner::Rule(UUID.to_owned());
    assert_eq!(
        found,
        [
            ("sentinel_one", "41", &rule),
            ("sysdig", "10", &rule),
            ("sysdig", "12", &RecordOwner::Retiring),
            ("sentinel_one", "43", &RecordOwner::Retiring),
        ]
    );
    assert!(ids.iter().all(|bound| bound.tenant == "lab"));
    // Another platform's duplicate is never taken back; a displaced Sysdig
    // rule is, by its own rule and by its name, unless the record binds a rule
    // of that name.
    let back = |ids: &[RecordBinding]| -> Vec<_> {
        ids.iter()
            .map(|bound| {
                (
                    bound.listed_by.clone(),
                    bound.listed_tuning.clone(),
                    bound.displaced_rule.clone(),
                    bound.displaced,
                )
            })
            .collect()
    };
    let none = |displaced| (None, None, None, displaced);
    let own = |tuning: Option<&str>, rule: Option<&str>| {
        let text = |name: Option<&str>| name.map(str::to_owned);
        let rule = rule.map(|name| sysdig::Recorded::new(name, vec![9]));
        (Some(UUID.to_owned()), text(tuning), rule, true)
    };
    let rules = [
        none(false),
        none(false),
        own(None, Some("Old")),
        none(false),
    ];
    assert_eq!(back(&ids), rules);
    for (entry, expected) in [
        (
            json!({"id": "12", "name": "Old", "policies": [], "tuning": true}),
            own(Some("Old"), None),
        ),
        (
            json!({"id": "12", "name": "Rule", "policies": []}),
            none(true),
        ),
    ] {
        record.set_displaced("sysdig", "lab", vec![entry]).unwrap();
        record.save(&fs).unwrap();
        assert_eq!(back(&record_bindings(&fs, ws).0)[2], expected);
    }
    assert_eq!(unusable, [format!("{OTHER}.json")]);
}

#[test]
fn a_record_that_is_not_utf8_cannot_be_read() {
    let fs = MemoryFs::new();
    let path = record_dir(Path::new(WS)).join(format!("{UUID}.json"));
    fs.write(&path, vec![0xff_u8, 0xfe]);
    let error = DeploymentRecord::from_file(&fs, &path, Some(UUID)).expect_err("not text");
    assert_eq!(error.code, "deployment_state_shape");
    assert!(
        error
            .message
            .contains("cannot be read as JSON: invalid utf-8"),
        "{error}"
    );
}

/// The `changes` of a record in memory are held to the rules of the file.
#[test]
fn a_change_map_out_of_shape_is_refused_in_memory() {
    let base = read(&record_text(|_| {})).expect("reads");
    let refused = |edit: &dyn Fn(&mut DeploymentRecord)| {
        let mut record = base.clone();
        edit(&mut record);
        record.validate().expect_err("refused").message
    };
    let message = refused(&|record| {
        record.changes.insert("splunk".into(), IndexMap::new());
    });
    assert!(
        message.contains("changes.splunk has no tenant"),
        "{message}"
    );
    for (tenant, why) in [
        (" ", "changes.sentinel_one has an empty tenant name"),
        (
            "u ",
            "changes.sentinel_one tenant \"u \" has surrounding whitespace",
        ),
    ] {
        let message = refused(&|record| {
            let list = record.changes["sentinel_one"]["t"].clone();
            record.changes["sentinel_one"].insert(tenant.into(), list);
        });
        assert!(message.contains(why), "{message}");
    }
}

/// A Sysdig entry not in the form the record keeps (policies out of order) is
/// refused, both in memory and when it is set.
#[test]
fn a_listed_sysdig_entry_not_in_its_kept_form_is_refused() {
    let entry = json!({"id": "5", "name": "Shell", "policies": [9, 7]});
    let why = "displaced.sysdig.t is not in the form the record keeps";
    let mut record = read(&record_text(|_| {})).expect("reads");
    let before = record.clone();
    let error = record
        .set_displaced("sysdig", "t", vec![entry.clone()])
        .expect_err("refused");
    assert_eq!(error.code, "deployment_state_shape");
    assert!(error.message.contains(why), "{error}");
    assert_eq!(record, before);
    put_displaced(&mut record, "sysdig", vec![entry]);
    let error = record.validate().expect_err("refused");
    assert!(error.message.contains(why), "{error}");
}

/// A record that writes `platforms` twice cannot be read again in the file's
/// own order. Every binding it holds is still read, by tenant name.
#[test]
fn derived_bindings_are_read_when_the_files_order_is_not() {
    let platforms = r#""platforms": {"splunk": {"b": "Rule", "a": "Rule"}}"#;
    let change = r#"[{"platform": "github", "number": 3, "url": "u", "version": 1, "recorded_at": "2026-12-21T10:00:00+00:00"}]"#;
    let text = format!(
        r#"{{"schema": "{DEPLOYMENT_SCHEMA}", "object_uuid": "{UUID}", {platforms}, {platforms}, "changes": {{"splunk": {{"a": {change}, "b": {change}}}}}}}"#
    );
    let record = read(&text).expect("reads");
    assert_eq!(
        record.platforms["splunk"].keys().collect::<Vec<_>>(),
        ["a", "b"]
    );
}
