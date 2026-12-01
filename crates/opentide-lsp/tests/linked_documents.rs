//! Open documents whose files are symbolic links (#2267): what a server that
//! was told of the disk's changes publishes is what one that starts on the
//! disk as it is now publishes, with the same documents open.

// Every test here makes symbolic links, which a Windows runner cannot without
// privileges.
#![cfg(unix)]
#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::*;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const RULE: &str = "crates/testdata/objects/rules/rule-1.0.yaml";

/// The fixture rule, as another rule: its own UUID and name.
fn rule(n: u32) -> String {
    let text = std::fs::read_to_string(repo_root().join(RULE)).unwrap();
    if n == 1 {
        return text;
    }
    text.replace(
        "00000000-0000-4000-8003-000000000001",
        &format!("00000000-0000-4000-8003-{n:012}"),
    )
    .replace("name: ", &format!("name: Rule {n} "))
}

/// What was last published for each document: its codes, and the message of
/// `filename_mismatch`, which names the name of the text it was read from.
type Published = BTreeMap<String, Vec<String>>;

/// Read what the server publishes for the batches sent so far into
/// `published`; how many times it published. A batch's diagnostics follow its
/// replies, so a second round trip is behind them.
fn settle(lsp: &mut Lsp, published: &mut Published) -> usize {
    let mut count = 0;
    for _ in 0..2 {
        let id = lsp.next_id;
        lsp.next_id += 1;
        lsp.write(&json!({
            "jsonrpc": "2.0", "id": id, "method": "workspace/symbol", "params": { "query": "" }
        }));
        loop {
            let message = lsp.read();
            if message.get("id") == Some(&json!(id)) && message.get("method").is_none() {
                break;
            }
            if message["method"] == "textDocument/publishDiagnostics" {
                let uri = message["params"]["uri"].as_str().unwrap().to_string();
                let diagnostics = message["params"]["diagnostics"].as_array().unwrap();
                let found = diagnostics
                    .iter()
                    .filter_map(|d| {
                        let code = d["code"].as_str()?;
                        Some(match code {
                            "filename_mismatch" => format!("{code}: {}", d["message"]),
                            _ => code.to_string(),
                        })
                    })
                    .collect();
                published.insert(uri, found);
                count += 1;
            }
        }
    }
    count
}

/// A server on `root` whose client watches files.
fn start(root: &Path) -> Lsp {
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({
            "capabilities": { "workspace": { "didChangeWatchedFiles": {
                "dynamicRegistration": true, "relativePatternSupport": true
            } } },
            "rootUri": file_uri(root),
        }),
    );
    lsp.notify("initialized", json!({}));
    lsp
}

fn open(lsp: &mut Lsp, path: &Path, text: &str) {
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": {
            "uri": file_uri(path), "languageId": "opentide-yaml", "version": 1, "text": text
        } }),
    );
}

/// What a watcher reports: `(path, 2 changed | 3 deleted)`.
type Event = (PathBuf, u32);

/// A workspace laid out by `setup`, with `documents` (path, buffer) open in
/// that order on a server that is then told of what `change` did to the
/// disk through `events`, and on one that starts after it.
struct Scene {
    name: &'static str,
    setup: fn(&Path),
    documents: fn(&Path) -> Vec<(PathBuf, String)>,
    change: fn(&Path) -> Vec<Event>,
}

impl Scene {
    /// What the kept server published before and after the change, what a
    /// fresh server publishes after it, and how many times the kept one
    /// published for the change.
    fn run(&self) -> (Published, Published, Published, usize) {
        let scratch = Scratch::new(self.name);
        let root = &scratch.0;
        for folder in ["objects/rules/team", "objects/linked"] {
            std::fs::create_dir_all(root.join(folder)).unwrap();
        }
        (self.setup)(root);
        let documents = (self.documents)(root);
        let mut kept = start(root);
        let mut before = Published::new();
        for (path, text) in &documents {
            open(&mut kept, path, text);
            settle(&mut kept, &mut before);
        }
        let mut after = before.clone();
        let events: Vec<Value> = (self.change)(root)
            .into_iter()
            .map(|(path, kind)| json!({ "uri": file_uri(&path), "type": kind }))
            .collect();
        kept.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": events }),
        );
        let publishes = settle(&mut kept, &mut after);
        let mut fresh = start(root);
        let mut found = Published::new();
        for (path, text) in &documents {
            open(&mut fresh, path, text);
        }
        settle(&mut fresh, &mut found);
        (before, after, found, publishes)
    }

    /// The server told of the change publishes what a fresh one does, and
    /// the change was one the diagnostics show.
    fn kept_equals_fresh(&self) {
        let (before, after, fresh, _) = self.run();
        assert_ne!(before, after, "{}: the change shows nothing", self.name);
        assert_eq!(after, fresh, "{}", self.name);
    }
}

#[cfg(unix)]
fn link(target: &Path, at: &Path) {
    let _ = std::fs::remove_file(at);
    std::os::unix::fs::symlink(target, at).unwrap();
}

/// The issue's sequence: `team/r3.yaml` is a link to `linked/target.yaml`
/// and open, then `rules/r0.yaml` is open, then r3 is renamed onto r0 on
/// disk, so r0 is the link. The watcher reports both paths; each is an open
/// document's.
#[cfg(unix)]
#[test]
fn an_open_document_whose_file_is_replaced_by_a_link_reads_the_files_it_names() {
    Scene {
        name: "linked-docs-rename",
        setup: |root| {
            std::fs::write(root.join("objects/rules/r0.yaml"), rule(1)).unwrap();
            std::fs::write(root.join("objects/linked/target.yaml"), rule(2)).unwrap();
            link(
                &root.join("objects/linked/target.yaml"),
                &root.join("objects/rules/team/r3.yaml"),
            );
        },
        documents: |root| {
            vec![
                (root.join("objects/rules/team/r3.yaml"), rule(2)),
                (root.join("objects/rules/r0.yaml"), rule(1)),
            ]
        },
        change: |root| {
            let (r0, r3) = (
                root.join("objects/rules/r0.yaml"),
                root.join("objects/rules/team/r3.yaml"),
            );
            std::fs::rename(&r3, &r0).unwrap();
            vec![(r3, 3), (r0, 2)]
        },
    }
    .kept_equals_fresh();
}

/// A plain file open in the editor is replaced by a link to a file another
/// open document already names (here through its own link): the buffer then
/// stands in place of a file that is already a key of the buffers.
#[cfg(unix)]
#[test]
fn an_open_file_replaced_by_a_link_to_a_file_another_open_document_names_is_read_again() {
    Scene {
        name: "linked-docs-onto-open",
        setup: |root| {
            std::fs::write(root.join("objects/rules/r0.yaml"), rule(1)).unwrap();
            std::fs::write(root.join("objects/linked/target.yaml"), rule(2)).unwrap();
            link(
                &root.join("objects/linked/target.yaml"),
                &root.join("objects/rules/team/r3.yaml"),
            );
        },
        documents: |root| {
            vec![
                (root.join("objects/rules/team/r3.yaml"), rule(2)),
                (root.join("objects/rules/r0.yaml"), rule(1)),
            ]
        },
        change: |root| {
            let r0 = root.join("objects/rules/r0.yaml");
            link(&root.join("objects/linked/target.yaml"), &r0);
            vec![(r0, 2)]
        },
    }
    .kept_equals_fresh();
}

/// A link an open document stands on is pointed at the file another open
/// document holds.
#[cfg(unix)]
#[test]
fn an_open_link_pointed_at_a_file_another_open_document_holds_is_read_again() {
    Scene {
        name: "linked-docs-retarget-onto-open",
        setup: |root| {
            std::fs::write(root.join("objects/linked/one.yaml"), rule(2)).unwrap();
            std::fs::write(root.join("objects/rules/other.yaml"), rule(3)).unwrap();
            link(
                &root.join("objects/linked/one.yaml"),
                &root.join("objects/rules/r0.yaml"),
            );
        },
        documents: |root| {
            vec![
                (root.join("objects/rules/r0.yaml"), rule(2)),
                (root.join("objects/rules/other.yaml"), rule(3)),
            ]
        },
        change: |root| {
            let r0 = root.join("objects/rules/r0.yaml");
            link(&root.join("objects/rules/other.yaml"), &r0);
            vec![(r0, 2)]
        },
    }
    .kept_equals_fresh();
}

/// Saving an open document that is no link, or a link that stays one, is no
/// change to the workspace: its event costs no analysis, and nothing is
/// published again.
#[cfg(unix)]
#[test]
fn saving_an_open_document_publishes_nothing_again() {
    for (what, linked) in [("a file", false), ("a link", true)] {
        let scene = Scene {
            name: if linked {
                "linked-docs-save-link"
            } else {
                "linked-docs-save-file"
            },
            setup: if linked {
                |root| {
                    std::fs::write(root.join("objects/linked/one.yaml"), rule(2)).unwrap();
                    link(
                        &root.join("objects/linked/one.yaml"),
                        &root.join("objects/rules/r0.yaml"),
                    );
                }
            } else {
                |root| std::fs::write(root.join("objects/rules/r0.yaml"), rule(2)).unwrap()
            },
            documents: |root| vec![(root.join("objects/rules/r0.yaml"), rule(2))],
            change: |root| vec![(root.join("objects/rules/r0.yaml"), 2)],
        };
        let (before, after, fresh, publishes) = scene.run();
        assert_eq!(publishes, 0, "{what}: published again");
        assert_eq!(before, after, "{what}");
        assert_eq!(after, fresh, "{what}");
    }
}

/// Two open documents that name one file (a link and the file it names): the
/// workspace reads the buffer of the one whose path sorts first, under both
/// names, whichever was opened first; when that one closes the other's is
/// read. A server that started on the documents publishes the same.
#[cfg(unix)]
#[test]
fn of_two_open_documents_naming_one_file_the_first_path_is_read() {
    let scratch = Scratch::new("linked-docs-two");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    std::fs::create_dir_all(root.join("objects/linked")).unwrap();
    // `linked/target.yaml` sorts before `rules/alias.yaml`.
    let (target, alias) = (
        root.join("objects/linked/target.yaml"),
        root.join("objects/rules/alias.yaml"),
    );
    std::fs::write(&target, rule(2)).unwrap();
    link(&target, &alias);
    // Their buffers differ in name, which `filename_mismatch` shows.
    let documents = [(&alias, rule(3)), (&target, rule(4))];
    let names = |published: &Published| -> Vec<String> {
        [&alias, &target]
            .into_iter()
            .map(|path| {
                published[&file_uri(path)]
                    .iter()
                    .find(|found| found.starts_with("filename_mismatch"))
                    .cloned()
                    .unwrap_or_default()
            })
            .collect()
    };
    let mut seen = Vec::new();
    for order in [[0, 1], [1, 0]] {
        let mut lsp = start(root);
        let mut published = Published::new();
        for i in order {
            open(&mut lsp, documents[i].0, &documents[i].1);
            settle(&mut lsp, &mut published);
        }
        for found in names(&published) {
            assert!(found.contains("rule-4-"), "{order:?}: {found}");
        }
        seen.push(published.clone());
        // The first path closes: the other's buffer is the file's.
        lsp.notify(
            "textDocument/didClose",
            json!({ "textDocument": { "uri": file_uri(&target) } }),
        );
        settle(&mut lsp, &mut published);
        assert!(
            published[&file_uri(&alias)]
                .iter()
                .any(|found| found.contains("rule-3-")),
            "{order:?}: {published:?}"
        );
        // And a server that starts with only that one open agrees.
        let mut fresh = start(root);
        let mut alone = Published::new();
        open(&mut fresh, &alias, &documents[0].1);
        settle(&mut fresh, &mut alone);
        assert_eq!(
            published[&file_uri(&alias)],
            alone[&file_uri(&alias)],
            "{order:?}"
        );
    }
    assert_eq!(seen[0], seen[1]);
}
