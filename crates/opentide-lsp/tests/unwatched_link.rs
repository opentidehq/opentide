//! A client that pulls diagnostics and watches no files (#2316): each batch
//! reads the disk again, and a file that stops being a symbolic link to
//! another object file is a file of its own, though its text is what the link
//! read: what the server reports is what one that starts on the same disk
//! reports.

#![cfg(unix)]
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

/// `rules/c.yaml` is a link to `rules/a.yaml`, then a file with a's text (two
/// files with one UUID), then a link again: each time the text of the file
/// is what it was, and what the server reports is what a fresh one does.
#[test]
fn a_link_that_becomes_a_file_with_its_targets_text_and_back_is_read_again_with_no_watcher() {
    let scratch = Scratch::new("unwatched-link");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let (a, c) = (
        root.join("objects/rules/a.yaml"),
        root.join("objects/rules/c.yaml"),
    );
    std::fs::write(&a, rule()).unwrap();
    std::os::unix::fs::symlink(&a, &c).unwrap();

    let mut kept = start(root);
    assert_eq!(kept.workspace_codes(), start(root).workspace_codes());

    std::fs::remove_file(&c).unwrap();
    std::fs::write(&c, rule()).unwrap();
    let file = kept.workspace_codes();
    assert!(
        file["c.yaml"].contains(&"duplicate_id".to_owned()),
        "{file:?}"
    );
    assert_eq!(file, start(root).workspace_codes());

    std::fs::remove_file(&c).unwrap();
    std::os::unix::fs::symlink(&a, &c).unwrap();
    assert_eq!(kept.workspace_codes(), start(root).workspace_codes());
}
