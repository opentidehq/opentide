//! The fixtures of `specs/platforms/splunk-macros-1.0.md` (opentidehq/
//! specifications#209, 5169565), against the one reader of the entries
//! (`opentide_workspace::splunk_macros::read`). Each fixture is the
//! `[[macros]]` tables of a `platforms/splunk.toml` whose `[[tenants]]` are
//! the fixtures' `tenant.toml`: each valid one reads with no issue, and the
//! platform file's model finds nothing in it; each invalid one raises the
//! code its first comment names, and only that code.

#![expect(clippy::expect_used, reason = "a test: a panic fails it")]

use std::path::{Path, PathBuf};

use opentide_schema::configuration::checks::{Layers, text_issues};
use opentide_workspace::MemoryFs;
use opentide_workspace::config;
use opentide_workspace::root::Roots;
use opentide_workspace::splunk_macros::{FILE, configured_tenants, read};

fn folder() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-splunk-macros")
}

fn fixtures(sub: &str) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = std::fs::read_dir(folder().join(sub))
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

/// The `splunk.toml` of a fixture: the fixtures' tenants, then its tables.
fn platform_file(fixture: &str) -> String {
    let tenants = std::fs::read_to_string(folder().join("tenant.toml")).expect("tenant.toml");
    format!("{tenants}\n{fixture}")
}

fn codes_of(fixture: &str) -> Vec<&'static str> {
    let fs = MemoryFs::new();
    fs.write(format!("/ws/{FILE}"), platform_file(fixture));
    let root = Path::new("/ws");
    let roots = Roots {
        repo: root.to_path_buf(),
        workspace: root.to_path_buf(),
        tide_workspace: false,
        ceilings: Vec::new(),
    };
    let configuration = config::load(&fs, &roots).expect("a configuration");
    let tenants = configured_tenants(configuration.resolved.tree.node());
    let apps: Vec<(&str, &str)> = tenants
        .iter()
        .map(|t| (t.name.as_str(), t.app.as_str()))
        .collect();
    assert_eq!(
        apps,
        [
            ("splunk-prod", "search"),
            ("splunk-es", "SplunkEnterpriseSecuritySuite")
        ]
    );
    read(&fs, root, &tenants)
        .issues
        .iter()
        .map(|issue| issue.code)
        .collect()
}

#[test]
fn the_specs_valid_fixtures_read() {
    let valid = fixtures("valid");
    assert_eq!(valid.len(), 3);
    for (name, text) in valid {
        assert_eq!(codes_of(&text), Vec::<&str>::new(), "{name}");
        // The platform file's model takes the tables: nothing of its own.
        let model = text_issues(FILE, &platform_file(&text), &Layers::default());
        assert!(model.is_empty(), "{name}: {model:?}");
    }
}

#[test]
fn the_specs_invalid_fixtures_raise_their_code() {
    let invalid = fixtures("invalid");
    assert_eq!(invalid.len(), 12);
    for (name, text) in invalid {
        let code = text
            .lines()
            .next()
            .and_then(|line| line.strip_prefix("# "))
            .and_then(|line| line.split(':').next())
            .expect("a code in the first comment");
        assert_eq!(codes_of(&text), [code], "{name}");
        // The model leaves the tables to their reader.
        let model = text_issues(FILE, &platform_file(&text), &Layers::default());
        assert!(model.is_empty(), "{name}: {model:?}");
    }
}
