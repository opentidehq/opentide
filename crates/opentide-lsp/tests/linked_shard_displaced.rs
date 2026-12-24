//! A rule open in the editor whose file a link to it displaces in the index
//! (#2315): the deployment state shard's finding is on the open rule, as
//! `validate --file` files it, whether the server kept the findings of every
//! object or checks the open file alone.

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

/// The fixture rule, as rule `n`: its own UUID.
fn rule(n: u32) -> String {
    std::fs::read_to_string(repo_root().join("crates/testdata/objects/rules/rule-1.0.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
        .replace(
            "00000000-0000-4000-8003-000000000001",
            &format!("00000000-0000-4000-8003-{n:012}"),
        )
}

/// `a.yaml` has a shard that names another object; `b.yaml` becomes a link to
/// `a.yaml`, so the index has the rule of a's UUID at `b.yaml`. With `a.yaml`
/// open, its pull has the shard's finding, kept or fresh.
#[test]
fn an_open_rule_has_its_shard_finding_when_a_link_to_it_stands_for_the_rule() {
    let scratch = Scratch::new("shard-displaced");
    let root = &scratch.0;
    for folder in ["objects/rules", ".opentide/states/deployment"] {
        std::fs::create_dir_all(root.join(folder)).unwrap();
    }
    let (a, b) = (
        root.join("objects/rules/a.yaml"),
        root.join("objects/rules/b.yaml"),
    );
    std::fs::write(&a, rule(1)).unwrap();
    std::fs::write(&b, rule(2)).unwrap();
    std::fs::write(
        root.join(".opentide/states/deployment/00000000-0000-4000-8003-000000000001.json"),
        r#"{"schema":"deployment.state::1.0","object_uuid":"00000000-0000-4000-8003-000000000002","platforms":{}}"#,
    )
    .unwrap();

    let has = |found: &[String]| {
        found
            .iter()
            .any(|d| d.starts_with("\"deployment_state_uuid_mismatch\""))
    };
    let mut kept = start(root);
    kept.workspace();
    std::fs::remove_file(&b).unwrap();
    std::os::unix::fs::symlink(&a, &b).unwrap();
    kept.notify(
        "workspace/didChangeWatchedFiles",
        json!({ "changes": [{ "uri": file_uri(&b), "type": 2 }] }),
    );
    kept.open(&a, &rule(1));
    let found = kept.pull(&a);
    let mut fresh = start(root);
    fresh.open(&a, &rule(1));
    let expected = fresh.pull(&a);
    assert!(has(&expected), "{expected:?}");
    assert!(has(&found), "{found:?}");
}
