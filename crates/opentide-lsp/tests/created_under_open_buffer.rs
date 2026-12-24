//! A file created on disk under an open buffer of the same path: the workspace
//! reads the path through the buffer, so the kept server's workspace-wide
//! answers (a duplicate uuid) stay those of a server started on the final
//! disk and buffers, while the buffer is open and after it closes (#2856).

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
use std::collections::BTreeMap;
use std::path::Path;

/// A server on `root` whose client pulls and watches files.
fn start(root: &Path) -> Client {
    Client::start(root, Capabilities::PULL_AND_WATCH)
}

fn close(client: &mut Client, uri: &str) {
    client.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": uri } }),
    );
}

fn created(client: &mut Client, uri: &str) {
    client.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": uri, "type": 1 }] }),
    );
}

/// The codes a workspace pull reports for each file, by file name, sorted.
fn codes(client: &mut Client) -> BTreeMap<String, Vec<String>> {
    let mut codes = client.workspace_codes();
    for found in codes.values_mut() {
        found.sort();
    }
    codes
}

fn rule() -> String {
    std::fs::read_to_string(repo_root().join("crates/testdata/objects/rules/rule-1.0.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
}

#[test]
fn a_file_created_under_an_open_buffer_changes_no_workspace_answer_while_open_or_after_closing() {
    for round in 0..5 {
        let scratch = Scratch::new(&format!("created-open-{round}"));
        let root = &scratch.0;
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        let (q, p) = (
            root.join("objects/rules/q.yaml"),
            root.join("objects/rules/p.yaml"),
        );
        // `q` is on disk; the buffer for `p` (not on disk) repeats its uuid.
        std::fs::write(&q, rule()).unwrap();
        let other = rule().replace(
            "00000000-0000-4000-8003-000000000001",
            "00000000-0000-4000-8003-0000000000aa",
        );
        let buffer = rule();
        let uri = file_uri(&p);

        let mut kept = start(root);
        kept.open(&p, &buffer);
        let before = codes(&mut kept);
        // Created on disk with another uuid, and reported; the buffer stays.
        std::fs::write(&p, &other).unwrap();
        created(&mut kept, &uri);
        let open_kept = codes(&mut kept);
        let mut fresh = start(root);
        fresh.open(&p, &buffer);
        let open_fresh = codes(&mut fresh);
        assert_eq!(
            open_kept, open_fresh,
            "round {round}: open (before: {before:?})"
        );
        // The buffer's uuid repeats `q`'s: the answer the test is about.
        assert!(
            open_kept["q.yaml"]
                .iter()
                .any(|code| code == "duplicate_id"),
            "round {round}: {open_kept:?}"
        );

        // Closed: the disk is the object.
        close(&mut kept, &uri);
        let closed_kept = codes(&mut kept);
        let closed_fresh = codes(&mut start(root));
        assert_eq!(closed_kept, closed_fresh, "round {round}: closed");
        // The disk's `p` is its own object now, and the duplicate is gone.
        assert!(
            closed_kept.contains_key("p.yaml")
                && !closed_kept["q.yaml"]
                    .iter()
                    .any(|code| code == "duplicate_id"),
            "round {round}: {closed_kept:?}"
        );
    }
}
