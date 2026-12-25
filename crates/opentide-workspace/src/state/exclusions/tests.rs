//! The record against the specification's fixtures
//! (`specifications/fixtures/exclusions/state/`, copied under
//! `tests/fixtures`), and its writer.

use std::path::{Path, PathBuf};

use super::{Applied, Record, Source, WriteFs, path, write};
use crate::fs::{FileSystem as _, MemoryFs};

const UUID: &str = "00000000-0000-4000-8003-000000000010";

fn fixtures(kind: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/exclusions/state")
        .join(kind)
}

fn valid() -> String {
    std::fs::read_to_string(fixtures("valid").join(format!("{UUID}.json"))).unwrap()
}

fn applied(name: &str, expires: Option<&str>, digest: char) -> Applied {
    Applied {
        digest: format!("sha256:{}", digest.to_string().repeat(64)),
        expires: expires.map(str::to_owned),
        name: name.to_owned(),
        source: Source::Rule,
    }
}

#[test]
fn the_valid_fixture_reads_and_renders_to_its_own_bytes() {
    let text = valid();
    let record = Record::parse(text.as_bytes(), UUID).unwrap();
    assert_eq!(record.get("sentinel", " fabrikam ").len(), 2);
    assert_eq!(record.render().unwrap(), text);
}

#[test]
fn every_invalid_fixture_is_refused() {
    let mut seen = 0;
    for case in std::fs::read_dir(fixtures("invalid")).unwrap() {
        for file in std::fs::read_dir(case.unwrap().path()).unwrap() {
            let file = file.unwrap().path();
            let stem = file.file_stem().unwrap().to_string_lossy().into_owned();
            let parsed = Record::parse(&std::fs::read(&file).unwrap(), &stem);
            assert!(parsed.is_err(), "{}", file.display());
            seen += 1;
        }
    }
    assert_eq!(seen, 7);
}

#[test]
fn a_record_without_expires_or_of_a_bad_value_is_refused() {
    let text = valid();
    for (from, to) in [
        ("\"expires\": \"2027-06-30\",\n          ", ""),
        ("2027-06-30", "2027-13-30"),
        ("build-agents", "Build_agents"),
        ("exclusions.state::1.0", "exclusions.state::2.0"),
        ("\"fabrikam\": [", "\" fabrikam\": ["),
        ("\"fabrikam-qualys-scanner\"", "\"build-agents\""),
    ] {
        let changed = text.replacen(from, to, 1);
        assert_ne!(changed, text, "{from}");
        assert!(
            Record::parse(changed.as_bytes(), UUID).is_err(),
            "{from} -> {to}"
        );
    }
}

fn read(fs: &MemoryFs, root: &Path) -> Option<String> {
    fs.read(&path(root, UUID))
        .ok()
        .map(|bytes| String::from_utf8(bytes).unwrap())
}

#[test]
fn the_writer_reproduces_the_fixture_and_removes_what_no_longer_applies() {
    let fs = MemoryFs::default();
    let root = Path::new("/ws");
    let fixture = Record::parse(valid().as_bytes(), UUID).unwrap();
    let mut entries = fixture.get("sentinel", "fabrikam").to_vec();
    // Written in name order, whatever order they came in; the uuid is read
    // without case.
    entries.reverse();
    let upper = UUID.to_uppercase();
    assert_eq!(
        write(&fs, root, &upper, "sentinel", "fabrikam", entries).unwrap(),
        None
    );
    assert_eq!(read(&fs, root), Some(valid()));

    // Another tenant and platform are kept beside it.
    let other = vec![applied("other", None, 'a')];
    write(
        &fs,
        root,
        UUID,
        "microsoft_defender",
        "contoso",
        other.clone(),
    )
    .unwrap();
    write(&fs, root, UUID, "sentinel", "fabrikam", Vec::new()).unwrap();
    let held = Record::parse(read(&fs, root).unwrap().as_bytes(), UUID).unwrap();
    assert_eq!(
        held.platforms.keys().collect::<Vec<_>>(),
        ["microsoft_defender"]
    );
    assert_eq!(held.get("microsoft_defender", "contoso"), other);

    // Nothing left: no file.
    write(&fs, root, UUID, "microsoft_defender", "contoso", Vec::new()).unwrap();
    assert_eq!(read(&fs, root), None);
    // And nothing to apply makes none.
    write(&fs, root, UUID, "sentinel", "fabrikam", Vec::new()).unwrap();
    assert_eq!(read(&fs, root), None);
}

#[test]
fn a_file_that_does_not_read_is_replaced_and_said() {
    let fs = MemoryFs::default();
    let root = Path::new("/ws");
    fs.write_durable(&path(root, UUID), b"not json").unwrap();
    let why = write(
        &fs,
        root,
        UUID,
        "sentinel",
        "t",
        vec![applied("a", None, 'b')],
    )
    .unwrap();
    assert!(why.is_some());
    let held = Record::parse(read(&fs, root).unwrap().as_bytes(), UUID).unwrap();
    assert_eq!(held.get("sentinel", "t"), [applied("a", None, 'b')]);
}

#[test]
fn a_rule_without_a_uuid_has_no_record() {
    let fs = MemoryFs::default();
    let root = Path::new("/ws");
    write(
        &fs,
        root,
        "../escape",
        "sentinel",
        "t",
        vec![applied("a", None, 'b')],
    )
    .unwrap();
    assert!(!fs.is_file(&root.join(".opentide/states/escape.json")));
}

#[test]
fn a_record_that_records_nothing_is_refused() {
    for (platforms, why) in [
        ("{}", "`platforms` is empty"),
        (r#"{"sentinel": {}}"#, "`sentinel` has no tenant"),
    ] {
        let text = format!(
            r#"{{"schema": "exclusions.state::1.0", "object_uuid": "{UUID}", "platforms": {platforms}}}"#
        );
        assert_eq!(
            Record::parse(text.as_bytes(), UUID).unwrap_err(),
            why,
            "{platforms}"
        );
    }
}

/// A record that is there and cannot be read is not an absent one, also when
/// there is nothing to write. The error names the file.
#[test]
fn a_record_that_cannot_be_read_is_an_error_naming_it() {
    let dir = tempfile::tempdir().unwrap();
    let at = path(dir.path(), UUID);
    std::fs::create_dir_all(&at).unwrap();
    let error = write(
        &crate::fs::OsFs,
        dir.path(),
        UUID,
        "sentinel",
        "t",
        Vec::new(),
    )
    .unwrap_err();
    assert_eq!(error.path, at);
    assert_ne!(error.error.kind(), std::io::ErrorKind::NotFound);
    assert!(at.is_dir());
}
