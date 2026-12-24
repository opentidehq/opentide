//! A file open in the editor that a link names (#2315, #2267): the link is no
//! open document, so the workspace reads it from the disk, and a watcher's
//! event for the open file is one for the link too. What the server was told
//! of is what a server that starts on the same disk, with the same document
//! open, reports for each file.

#![cfg(unix)]
#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;
#[path = "common/session.rs"]
mod session;

use common::{Scratch, file_uri, repo_root};
use serde_json::json;
use session::{Capabilities, Client};
use std::path::Path;

/// A server on `root` whose client pulls and watches files.
fn start(root: &Path) -> Client {
    Client::start(root, Capabilities::PULL_AND_WATCH)
}

/// The fixture rule, as rule `n`: its own UUID and name.
fn rule(n: u32) -> String {
    std::fs::read_to_string(repo_root().join("crates/testdata/objects/rules/rule-1.0.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
        .replace(
            "00000000-0000-4000-8003-000000000001",
            &format!("00000000-0000-4000-8003-{n:012}"),
        )
        .replace("name: ", &format!("name: Rule {n} "))
}

/// Tell the server of what happened to `path`: 1 created, 2 changed, 3 deleted.
fn watched(client: &mut Client, path: &Path, kind: u32) {
    client.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(path), "type": kind }] }),
    );
}

/// What the kept server reports for the open `document` and every other file,
/// and what one that starts on the disk as it is, with `document` open as it
/// was, does.
fn same_as_fresh(kept: &mut Client, root: &Path, document: &Path, text: &str) {
    let found = (kept.pull(document), kept.workspace());
    let mut fresh = start(root);
    fresh.open(document, text);
    assert_eq!((fresh.pull(document), fresh.workspace()), found);
}

/// `rules/b.yaml` is a link to `rules/a.yaml`, which is open. `a.yaml` is
/// written on disk (a watcher reports it): the buffer is still what the
/// editor holds, and the link reads the new text.
#[test]
fn a_file_open_in_the_editor_written_on_disk_is_read_again_through_the_link_to_it() {
    let scratch = Scratch::new("open-file-link-write");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let (a, b) = (
        root.join("objects/rules/a.yaml"),
        root.join("objects/rules/b.yaml"),
    );
    std::fs::write(&a, rule(1)).unwrap();
    std::os::unix::fs::symlink(&a, &b).unwrap();

    let mut kept = start(root);
    kept.open(&a, &rule(1));
    kept.workspace();
    std::fs::write(&a, rule(2)).unwrap();
    watched(&mut kept, &a, 2);
    same_as_fresh(&mut kept, root, &a, &rule(1));
}

/// `rules/c.yaml` is open, a link `rules/a.yaml` is made to it, and `c.yaml`
/// is deleted on disk: the link leads nowhere, and the document is a buffer
/// with no file.
#[test]
fn a_file_open_in_the_editor_deleted_on_disk_leaves_the_link_to_it_with_no_file() {
    let scratch = Scratch::new("open-file-link-delete");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let (a, c) = (
        root.join("objects/rules/a.yaml"),
        root.join("objects/rules/c.yaml"),
    );
    std::fs::write(&c, rule(1)).unwrap();

    let mut kept = start(root);
    kept.open(&c, &rule(1));
    kept.workspace();
    std::os::unix::fs::symlink(&c, &a).unwrap();
    watched(&mut kept, &a, 1);
    kept.workspace();
    std::fs::remove_file(&c).unwrap();
    watched(&mut kept, &c, 3);
    same_as_fresh(&mut kept, root, &c, &rule(1));
}
