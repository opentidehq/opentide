//! Two rule files with one UUID (#2317): `b.yaml` is the first, and `c.yaml`
//! displaces it. The Exabeam name check is the UUID's, filed on its first
//! file, so the document pull of `b.yaml` reports it whether the server kept
//! the findings of every object (a workspace pull made them) or checks the
//! open file alone, as a server that starts on the same files does.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;
#[path = "common/session.rs"]
mod session;

use common::{Scratch, file_uri};
use serde_json::json;
use session::{Capabilities, Client};
use std::path::Path;

/// A server on `root` whose client pulls and, with `watch`, watches files.
fn start(root: &Path, watch: bool) -> Client {
    Client::start(root, Capabilities { pull: true, watch })
}

/// A rule with `uuid`, an enabled Exabeam block, and `name` for its name.
fn rule(uuid: u32, name: &str) -> String {
    format!(
        "name: {name}\nmetadata:\n  uuid: 00000000-0000-4000-8003-{uuid:012}\n  schema: rule::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
         description: d\nstatus: STAGING\nconfigurations:\n  exabeam:\n    enabled: true\n"
    )
}

fn codes(found: &[String]) -> Vec<&str> {
    found.iter().map(|d| d.split(' ').next().unwrap()).collect()
}

/// `a.yaml` and `b.yaml` have one Exabeam name; `c.yaml` takes `b.yaml`'s
/// UUID, which `c.yaml` displaces. Opened, `b.yaml` has the duplicate, for a
/// client that watches files and for one that does not.
#[test]
fn a_displaced_rule_file_has_the_exabeam_duplicate_in_a_kept_server() {
    for watch in [false, true] {
        let scratch = Scratch::new(&format!("exabeam-displaced-{watch}"));
        let root = &scratch.0;
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        let rules = root.join("objects/rules");
        let (a, b, c) = (
            rules.join("a.yaml"),
            rules.join("b.yaml"),
            rules.join("c.yaml"),
        );
        std::fs::write(&a, rule(1, "Same")).unwrap();
        std::fs::write(&b, rule(2, "Same")).unwrap();
        let mut kept = start(root, watch);
        kept.workspace();
        // `c.yaml` comes with `b.yaml`'s UUID.
        std::fs::write(&c, rule(2, "Other")).unwrap();
        if watch {
            kept.notify(
                "workspace/didChangeWatchedFiles",
                json!({ "changes": [{ "uri": file_uri(&c), "type": 1 }] }),
            );
        }
        kept.workspace();
        kept.open_file(&b);
        let found = kept.pull(&b);

        let mut fresh = start(root, watch);
        fresh.open_file(&b);
        let expected = fresh.pull(&b);
        assert_eq!(found, expected, "watch {watch}");
        assert!(
            codes(&found).contains(&"\"exabeam_name_duplicate\""),
            "watch {watch}: {found:?}"
        );
    }
}
