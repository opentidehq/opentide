//! A file or folder that is there and cannot be read is never taken for one
//! that is not there (#4682): `deploy --prune` retires nothing, a platform is
//! not read as disabled, a configuration is not called valid and a ledger
//! does not read as empty.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

#[path = "../../testdata/skip.rs"]
mod skip;

use std::os::unix::fs::{PermissionsExt as _, symlink};
use std::path::Path;
use std::process::{Command, Output};

const PRUNE: &[&str] = &[
    "deploy",
    "--strategy",
    "RELEASE",
    "--all",
    "--prune",
    "--dry-run",
    "--platform",
    "crowdstrike",
    "--json",
];

/// A copy of the golden fixture `name`.
fn fixture(name: &str) -> tempfile::TempDir {
    fn copy(from: &Path, to: &Path) {
        std::fs::create_dir_all(to).unwrap();
        for entry in std::fs::read_dir(from).unwrap() {
            let entry = entry.unwrap();
            let target = to.join(entry.file_name());
            if entry.file_type().unwrap().is_dir() {
                copy(&entry.path(), &target);
            } else {
                std::fs::copy(entry.path(), target).unwrap();
            }
        }
    }
    let dir = tempfile::tempdir().unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/golden/fixtures")
        .join(name);
    copy(&source, dir.path());
    dir
}

fn opentide(ws: &Path, args: &[&str]) -> Output {
    isolate::command(&mut Command::new(env!("CARGO_BIN_EXE_opentide-cli")))
        .args(args)
        .current_dir(ws)
        .env_remove("OPENTIDE_REPO_ROOT")
        .env_remove("OPENTIDE_TIDE_WORKSPACE")
        .env("MISP_API_KEY", "secret")
        .output()
        .unwrap()
}

fn said(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// Replaces `path` with a symbolic link to a file that is not there.
fn dangle(path: &Path) {
    if path.is_dir() {
        std::fs::remove_dir_all(path).unwrap();
    } else if path.exists() {
        std::fs::remove_file(path).unwrap();
    }
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    symlink("/nonexistent/opentide-unreadable", path).unwrap();
}

/// Takes every permission from `path`; `false` when the user can read it
/// all the same (root).
fn forbid(path: &Path) -> bool {
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o000)).unwrap();
    let refused = if path.is_dir() {
        std::fs::read_dir(path).is_err()
    } else {
        std::fs::read(path).is_err()
    };
    skip::run(
        refused,
        &["ci.yml:rust-tests"],
        "a user a mode 000 path refuses (not root)",
    )
}

fn allow(path: &Path) {
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).unwrap();
}

/// The run refused: it failed, planned no delete and named `named`.
fn assert_no_delete(output: &Output, named: &str) {
    let text = said(output);
    assert!(!output.status.success(), "{text}");
    assert!(
        !text.contains("to delete") && !text.contains("\"delete\""),
        "{text}"
    );
    assert!(
        text.contains(named) || text.contains("could not be read"),
        "{text}"
    );
}

#[test]
fn prune_with_a_rule_file_that_is_a_link_to_nothing_refuses() {
    let ws = fixture("deploy-tenants");
    let intact = opentide(ws.path(), PRUNE);
    assert!(intact.status.success(), "{}", said(&intact));

    dangle(&ws.path().join("objects/rules/crowdstrike-b-update.yaml"));
    assert_no_delete(&opentide(ws.path(), PRUNE), "crowdstrike-b-update.yaml");

    let validate = opentide(ws.path(), &["validate", "--json"]);
    let text = said(&validate);
    assert!(!validate.status.success(), "{text}");
    assert!(
        text.contains("crowdstrike-b-update.yaml") && text.contains("symbolic link"),
        "{text}"
    );
}

#[test]
fn prune_with_a_rules_folder_that_is_a_link_to_nothing_refuses() {
    let ws = fixture("deploy-tenants");
    dangle(&ws.path().join("objects/rules"));
    assert_no_delete(&opentide(ws.path(), PRUNE), "objects/rules");
    let validate = opentide(ws.path(), &["validate", "--json"]);
    assert!(!validate.status.success(), "{}", said(&validate));
}

#[test]
fn prune_with_a_rules_folder_that_cannot_be_listed_refuses() {
    let ws = fixture("deploy-tenants");
    let rules = ws.path().join("objects/rules");
    if !forbid(&rules) {
        allow(&rules);
        return;
    }
    let prune = opentide(ws.path(), PRUNE);
    let validate = opentide(ws.path(), &["validate", "--json"]);
    allow(&rules);
    assert_no_delete(&prune, "objects/rules");
    assert!(!validate.status.success(), "{}", said(&validate));
}

#[test]
fn a_platform_file_that_is_a_link_to_nothing_is_a_configuration_error() {
    let ws = fixture("deploy-tenants");
    dangle(
        &ws.path()
            .join(".opentide/configurations/platforms/crowdstrike.toml"),
    );
    for args in [PRUNE, &["validate", "--json"]] {
        let output = opentide(ws.path(), args);
        let text = said(&output);
        assert!(!output.status.success(), "{args:?}: {text}");
        assert!(text.contains("crowdstrike.toml"), "{args:?}: {text}");
    }
}

/// Docker makes a folder where a file it mounts is not there.
#[test]
fn a_folder_in_place_of_a_platform_file_is_a_configuration_error() {
    let ws = fixture("deploy-tenants");
    let file = ws
        .path()
        .join(".opentide/configurations/platforms/crowdstrike.toml");
    std::fs::remove_file(&file).unwrap();
    std::fs::create_dir(&file).unwrap();
    for args in [PRUNE, &["validate", "--json"]] {
        let output = opentide(ws.path(), args);
        let text = said(&output);
        assert!(!output.status.success(), "{args:?}: {text}");
        assert!(
            text.contains("it is a folder, not a file"),
            "{args:?}: {text}"
        );
    }
}

/// A file opentide does not read may link to nothing.
#[test]
fn a_link_to_nothing_that_is_no_object_is_ignored() {
    let ws = fixture("share-misp");
    let intact = opentide(ws.path(), &["validate", "--json"]);
    for name in [
        "objects/rules/README.md",
        "objects/rules/notes.txt",
        "objects/rules/.#rule.yaml",
        ".opentide/configurations/platforms/.#splunk.toml",
        ".opentide/configurations/notes.md",
    ] {
        dangle(&ws.path().join(name));
    }
    let after = opentide(ws.path(), &["validate", "--json"]);
    assert_eq!(
        after.status.code(),
        intact.status.code(),
        "{}",
        said(&after)
    );
    assert!(!said(&after).contains(".#"), "{}", said(&after));
}

/// `validate --check sharing-config` and `share` refuse a `sharing.toml`
/// that is there and cannot be read.
fn assert_sharing_refused(ws: &Path) {
    for args in [
        &["validate", "--check", "sharing-config", "--json"][..],
        &["share", "targets", "--json"],
    ] {
        let output = opentide(ws, args);
        let text = said(&output);
        assert!(!output.status.success(), "{args:?}: {text}");
        assert!(text.contains("sharing.toml"), "{args:?}: {text}");
    }
}

#[test]
fn a_sharing_file_that_cannot_be_read_is_refused() {
    let ws = fixture("share-misp");
    let file = ws.path().join(".opentide/configurations/sharing.toml");
    dangle(&file);
    assert_sharing_refused(ws.path());

    let ws = fixture("share-misp");
    let file = ws.path().join(".opentide/configurations/sharing.toml");
    if forbid(&file) {
        assert_sharing_refused(ws.path());
    }
}

#[test]
fn a_backtest_file_that_cannot_be_read_is_refused() {
    let ws = fixture("share-misp");
    dangle(&ws.path().join(".opentide/configurations/backtest.toml"));
    let output = opentide(
        ws.path(),
        &["validate", "--check", "configuration", "--json"],
    );
    let text = said(&output);
    assert!(!output.status.success(), "{text}");
    assert!(text.contains("backtest.toml"), "{text}");
}

#[test]
fn a_sharing_ledger_that_cannot_be_read_stops_the_run() {
    let ws = fixture("share-misp");
    let ledger = ws.path().join(".opentide/states/sharing.jsonl");
    dangle(&ledger);
    for command in ["preview", "status"] {
        let output = opentide(ws.path(), &["share", command, "--json"]);
        let text = said(&output);
        assert!(!output.status.success(), "{command}: {text}");
        assert!(text.contains("sharing.jsonl"), "{command}: {text}");
    }
    // Still the link: nothing was written over it.
    assert!(ledger.symlink_metadata().unwrap().is_symlink());
}

#[test]
fn a_deployment_shard_that_cannot_be_read_is_not_an_absent_one() {
    let ws = fixture("deploy-tenants");
    let shard = ws
        .path()
        .join(".opentide/states/deployment/00000000-0000-4000-8047-000000000022.json");
    dangle(&shard);
    let output = opentide(ws.path(), &["validate", "--json"]);
    let text = said(&output);
    assert!(!output.status.success(), "{text}");
    assert!(text.contains("deployment_state_shape"), "{text}");
}
