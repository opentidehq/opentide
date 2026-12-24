//! A client that pulls diagnostics and watches no files (#2320): the
//! workspace loads on a thread of its own when the server starts, and nothing
//! tells such a client of what changes on disk after the load read it.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;
#[path = "common/session.rs"]
mod session;

use common::{Scratch, repo_root};
use session::{Capabilities, Client};
use std::path::Path;

/// A server on `root` whose client pulls and watches nothing.
fn start(root: &Path) -> Client {
    Client::start(root, Capabilities::PULL)
}

fn rule() -> String {
    std::fs::read_to_string(repo_root().join("crates/testdata/objects/rules/rule-1.0.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
}

/// The load runs on a thread of its own, and the disk changes after it read
/// and before the first pull: the pull is what a server that starts on the
/// disk as it is reports.
#[test]
fn a_change_made_after_the_load_and_before_the_first_pull_is_seen_with_no_watcher() {
    let scratch = Scratch::new("unwatched-start");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let (a, b) = (
        root.join("objects/rules/a.yaml"),
        root.join("objects/rules/b.yaml"),
    );
    std::fs::write(&a, rule()).unwrap();
    std::fs::write(&b, "name: broken\n").unwrap();
    let mut kept = start(root);
    // The load of two files is done long before this; nothing was pulled yet.
    std::thread::sleep(std::time::Duration::from_millis(500));
    std::fs::write(&b, rule()).unwrap();
    std::fs::remove_file(&a).unwrap();
    assert_eq!(kept.workspace_codes(), start(root).workspace_codes());
}

/// A file below a family's folder (`nested_object_file`) made after the load
/// listed the folders, with no watcher to say so: the first pull reports it,
/// as a server that starts on the disk as it is does (#2565).
#[test]
fn a_nested_file_made_after_the_load_is_seen_with_no_watcher() {
    let scratch = Scratch::new("unwatched-start-nested");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules/team")).unwrap();
    std::fs::write(root.join("objects/rules/a.yaml"), rule()).unwrap();
    let mut kept = start(root);
    std::thread::sleep(std::time::Duration::from_millis(500));
    std::fs::write(root.join("objects/rules/team/d.yaml"), rule()).unwrap();
    let codes = kept.workspace_codes();
    assert_eq!(codes, start(root).workspace_codes());
    assert!(
        codes
            .get("d.yaml")
            .is_some_and(|codes| codes.iter().any(|code| code == "nested_object_file")),
        "{codes:?}"
    );
}

/// An object file that became a symbolic link to another after the load read
/// it, its text the same: the first pull reports what a server that starts
/// on the disk as it is does (#2565).
#[cfg(unix)]
#[test]
fn a_file_that_became_a_link_after_the_load_is_seen_with_no_watcher() {
    let scratch = Scratch::new("unwatched-start-link");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let (a, b) = (
        root.join("objects/rules/a.yaml"),
        root.join("objects/rules/b.yaml"),
    );
    std::fs::write(&a, rule()).unwrap();
    std::fs::write(&b, rule()).unwrap();
    let mut kept = start(root);
    std::thread::sleep(std::time::Duration::from_millis(500));
    std::fs::remove_file(&b).unwrap();
    std::os::unix::fs::symlink(&a, &b).unwrap();
    assert_eq!(kept.workspace_codes(), start(root).workspace_codes());
}
