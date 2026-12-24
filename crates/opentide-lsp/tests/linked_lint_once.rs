//! One file that two paths name (#2315): `objects/rules/b.yaml` is a symbolic
//! link to `objects/rules/a.yaml`. A server that was told of the link
//! reports lint's findings on the file once, as one that starts on the same
//! disk does, whichever of the two is open and whether or not the client
//! watches files.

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

/// A server on `root` whose client pulls and, with `watch`, watches files.
fn start(root: &Path, watch: bool) -> Client {
    Client::start(root, Capabilities { pull: true, watch })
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

fn lint(found: &[String]) -> Vec<&String> {
    found
        .iter()
        .filter(|d| {
            d.starts_with("\"metadata_recommended\"") || d.starts_with("\"filename_mismatch\"")
        })
        .collect()
}

/// `link` is a file, then a link to `a.yaml`; `document` is open in the
/// editor (before the link, or after it).
fn scene(name: &str, watch: bool, link: &str, document: &str, open_first: bool) {
    let scratch = Scratch::new(&format!("linked-lint-{name}"));
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let rules = root.join("objects/rules");
    let (a, linked, open) = (rules.join("a.yaml"), rules.join(link), rules.join(document));
    std::fs::write(&a, rule(1)).unwrap();
    std::fs::write(&linked, rule(2)).unwrap();

    let mut kept = start(root, watch);
    kept.workspace();
    if open_first {
        kept.open_file(&open);
        kept.pull(&open);
        kept.workspace();
    }
    std::fs::remove_file(&linked).unwrap();
    std::os::unix::fs::symlink(&a, &linked).unwrap();
    if watch {
        kept.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": file_uri(&linked), "type": 2 }] }),
        );
    }
    if !open_first {
        kept.open_file(&open);
    }
    let found = kept.pull(&open);
    let closed = kept.workspace();

    let mut fresh = start(root, watch);
    fresh.open_file(&open);
    let expected = fresh.pull(&open);
    assert_eq!(found, expected, "{name}");
    assert_eq!(lint(&found).len(), 2, "{name}: each once: {found:?}");
    // The workspace pull lists the link's file under both names, each with
    // lint's findings once.
    for (file, found) in closed {
        let found: Vec<String> = found;
        assert!(lint(&found).len() <= 2, "{name}: {file}: {found:?}");
    }
}

#[test]
fn a_file_that_two_paths_name_lists_lint_s_findings_once_in_a_kept_server() {
    // Seed 7 of the differential test: the file is open, then the link is made.
    scene("open-then-link", true, "b.yaml", "a.yaml", true);
    // Seed 62: the link is made, then it is opened, and the client watches nothing.
    scene("link-then-open", false, "b.yaml", "b.yaml", false);
    scene("unwatched-open-then-link", false, "b.yaml", "a.yaml", true);
    // A link that sorts before the file it names.
    scene("first-link", true, "0.yaml", "a.yaml", true);
}

/// The file is named as lint expects and has every recommended field, so lint
/// has nothing to say of it under its own name: the link's name, which is
/// not the file's, is not shown on the file either (a rename quick fix would
/// rename the target).
#[test]
fn a_link_s_lint_findings_are_not_the_findings_of_a_file_with_none_of_its_own() {
    let clean = rule(1).replace(
        "  tlp: clear\n",
        "  tlp: clear\n  author: A\n  organisation: O\n",
    );
    for watch in [true, false] {
        let scratch = Scratch::new(&format!("linted-clean-{watch}"));
        let root = &scratch.0;
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        let rules = root.join("objects/rules");
        let (a, b) = (
            rules.join("sentinel-kql-rule.yaml"),
            rules.join("zz-link.yaml"),
        );
        std::fs::write(&a, &clean).unwrap();
        std::fs::write(&b, rule(2)).unwrap();
        let mut kept = start(root, watch);
        kept.workspace();
        kept.open(&a, &clean);
        kept.pull(&a);
        std::fs::remove_file(&b).unwrap();
        std::os::unix::fs::symlink(&a, &b).unwrap();
        if watch {
            kept.notify(
                "workspace/didChangeWatchedFiles",
                json!({ "changes": [{ "uri": file_uri(&b), "type": 2 }] }),
            );
        }
        let found = kept.pull(&a);
        let mut fresh = start(root, watch);
        fresh.open(&a, &clean);
        let expected = fresh.pull(&a);
        assert_eq!(found, expected, "watch {watch}");
        assert!(lint(&found).is_empty(), "watch {watch}: {found:?}");
    }
}

/// `rules/c.yaml` is a link to `rules/d.yaml` and open; `d.yaml` is deleted,
/// so the link leads to nothing (it resolves to itself); then `c.yaml` is
/// written as a file again. Lint's findings of the file are its own, as for
/// a server that starts on the disk as it is (seeds 1560, 2265, 3568 of the
/// differential test with its restrictions lifted).
#[test]
fn a_link_that_led_to_nothing_and_is_a_file_again_has_lint_s_findings() {
    let scratch = Scratch::new("linked-lint-self");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    let rules = root.join("objects/rules");
    let (c, d) = (rules.join("c.yaml"), rules.join("d.yaml"));
    std::fs::write(&d, rule(1)).unwrap();
    std::fs::write(&c, rule(2)).unwrap();
    let watched = |kept: &mut Client, path: &Path, kind: u32| {
        kept.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": file_uri(path), "type": kind }] }),
        );
    };

    let mut kept = start(root, true);
    kept.workspace();
    std::fs::remove_file(&c).unwrap();
    std::os::unix::fs::symlink(&d, &c).unwrap();
    watched(&mut kept, &c, 2);
    let buffer = rule(1);
    kept.open(&c, &buffer);
    kept.pull(&c);
    kept.workspace();
    std::fs::remove_file(&d).unwrap();
    watched(&mut kept, &d, 3);
    kept.pull(&c);
    std::fs::remove_file(&c).unwrap();
    std::fs::write(&c, rule(3)).unwrap();
    watched(&mut kept, &c, 2);
    let found = kept.pull(&c);

    let mut fresh = start(root, true);
    fresh.open(&c, &buffer);
    let expected = fresh.pull(&c);
    assert_eq!(found, expected);
    assert_eq!(lint(&found).len(), 2, "{found:?}");
}
