//! The fixtures of `specs/platforms/sysdig-falco-1.0.md` (opentidehq/
//! specifications#158, d905947), against the one reader of the file
//! (`opentide_workspace::sysdig_falco::read`): each valid fixture reads with
//! no issue, each invalid one raises the code its first comment names.

#![expect(clippy::expect_used, reason = "a test: a panic fails it")]

use std::path::Path;

use opentide_workspace::MemoryFs;
use opentide_workspace::sysdig_falco::{FILE, read};

fn fixtures(folder: &str) -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-sysdig-falco")
        .join(folder);
    let mut out: Vec<(String, String)> = std::fs::read_dir(dir)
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

fn codes_of(text: &str) -> Vec<&'static str> {
    let fs = MemoryFs::new();
    fs.write(format!("/ws/{FILE}"), text);
    let tenants = ["sysdig-eu3".to_owned(), "sysdig-us2".to_owned()];
    read(&fs, Path::new("/ws"), &tenants)
        .issues
        .iter()
        .map(|issue| issue.code)
        .collect()
}

#[test]
fn the_specs_valid_fixtures_read() {
    let valid = fixtures("valid");
    assert_eq!(valid.len(), 4);
    for (name, text) in valid {
        assert_eq!(codes_of(&text), Vec::<&str>::new(), "{name}");
    }
}

#[test]
fn the_specs_invalid_fixtures_raise_their_code() {
    let invalid = fixtures("invalid");
    assert_eq!(invalid.len(), 11);
    for (name, text) in invalid {
        let code = text
            .lines()
            .next()
            .and_then(|line| line.strip_prefix("# "))
            .and_then(|line| line.split(':').next())
            .expect("a code in the first comment");
        assert_eq!(codes_of(&text), [code], "{name}");
    }
}
