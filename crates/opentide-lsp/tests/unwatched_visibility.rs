//! A client that pulls diagnostics and watches no files (#2314): the server
//! is told nothing when `visibility.toml` changes on disk, so each batch
//! reads it again, and the findings that depend on the declared datasets
//! follow it.
//!
//! The declared datasets are process-wide, so this is its own test binary
//! with one test: no other test runs beside it.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;
#[path = "common/session.rs"]
mod session;

use common::{Scratch, file_uri, repo_root};
use session::{Capabilities, Client};
use std::path::Path;

/// A server on `root` whose client pulls and watches nothing.
fn start(root: &Path) -> Client {
    Client::start(root, Capabilities::PULL)
}

/// The codes a workspace pull reports for the file at `uri`.
fn workspace_codes(client: &mut Client, uri: &str) -> Vec<String> {
    client
        .workspace_diagnostics(uri)
        .iter()
        .filter_map(|d| d["code"].as_str().map(str::to_owned))
        .collect()
}

/// The rule of the fixtures reads `SecurityEvent`.
fn rule() -> String {
    std::fs::read_to_string(repo_root().join("crates/testdata/objects/rules/rule-1.0.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
}

#[test]
fn a_visibility_toml_written_while_the_server_runs_declares_its_tables_with_no_watcher() {
    let scratch = Scratch::new("unwatched-visibility");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    let file = root.join("objects/rules/c.yaml");
    std::fs::write(&file, rule()).unwrap();
    let uri = file_uri(&file);

    let mut client = start(root);
    // Nothing is declared: every table may be read.
    let before = workspace_codes(&mut client, &uri);
    assert!(
        !before.contains(&"kql_table_not_declared".to_owned()),
        "{before:?}"
    );

    // `Other_CL` alone is declared from now on, and nothing says so.
    std::fs::write(
        root.join(".opentide/configurations/visibility.toml"),
        "[[logsources]]\nname = \"Other_CL\"\ndescription = \"Other\"\nsystem = \"sentinel\"\n",
    )
    .unwrap();
    let after = workspace_codes(&mut client, &uri);
    assert!(
        after.contains(&"kql_table_not_declared".to_owned()),
        "{after:?}"
    );

    // Deleted again, it declares nothing.
    std::fs::remove_file(root.join(".opentide/configurations/visibility.toml")).unwrap();
    let removed = workspace_codes(&mut client, &uri);
    assert!(
        !removed.contains(&"kql_table_not_declared".to_owned()),
        "{removed:?}"
    );
}
