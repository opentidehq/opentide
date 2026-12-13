//! The fixtures of `specs/platforms/sysdig-falco-1.0.md` (opentidehq/
//! specifications#158, d905947; rev. 3), against the one reader of the
//! entries (`opentide_workspace::sysdig_falco::read`). Each fixture is the
//! `[[macros]]` and `[[lists]]` tables of a `platforms/sysdig.toml` whose
//! `[[tenants]]` are `sysdig-eu3` and `sysdig-us2` (#3560): each valid one
//! reads with no issue, and the platform file's model finds nothing in it;
//! each invalid one raises the code its first comment names.

#![expect(clippy::expect_used, reason = "a test: a panic fails it")]

use std::path::Path;

use opentide_schema::configuration::checks::{Layers, configured_sysdig_tenants, text_issues};
use opentide_workspace::MemoryFs;
use opentide_workspace::config;
use opentide_workspace::root::Roots;
use opentide_workspace::sysdig_falco::{FILE, read};

/// The platform file a fixture's tables are appended to: the two tenants
/// the fixtures name.
const TENANTS: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"sysdig-eu3\"\n[tenants.setup]\nurl = \"https://eu3.app.sysdig.com\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n\n[[tenants]]\nname = \"sysdig-us2\"\n[tenants.setup]\nurl = \"https://us2.app.sysdig.com\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n\n";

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

/// The `sysdig.toml` of a fixture: [`TENANTS`], then its tables.
fn platform_file(fixture: &str) -> String {
    format!("{TENANTS}{fixture}")
}

/// The codes the reader raises for a fixture, with the tenants the
/// workspace's configuration reads from the same file.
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
    let tenants = configured_sysdig_tenants(configuration.resolved.tree.node());
    assert_eq!(tenants, ["sysdig-eu3", "sysdig-us2"]);
    read(&fs, root, &tenants)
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
        // The platform file's model takes the tables: nothing of its own.
        let model = text_issues(FILE, &platform_file(&text), &Layers::default());
        assert!(model.is_empty(), "{name}: {model:?}");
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
