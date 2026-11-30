//! A file open in the editor that becomes a link while another link names it,
//! or that an open link names and the disk deletes (#2345). What the server
//! was told of is what a server that starts on the same disk, with the same
//! documents open, reports.

#![cfg(unix)]
#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{Scratch, file_uri, repo_root};
use opentide_lsp::MessageSession;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::Path;

/// A session of a client that pulls, or one that is sent what is published.
struct Client {
    session: MessageSession,
    next_id: u64,
    /// The last diagnostics published for each document: a push client's view.
    published: BTreeMap<String, Vec<String>>,
}

impl Client {
    fn start(root: &Path) -> Self {
        Self::start_as(root, true)
    }

    fn start_as(root: &Path, pull: bool) -> Self {
        let mut client = Self {
            session: MessageSession::new(),
            next_id: 1,
            published: BTreeMap::new(),
        };
        let mut capabilities = json!({
            "workspace": { "didChangeWatchedFiles": { "dynamicRegistration": true } },
        });
        if pull {
            capabilities["textDocument"]["diagnostic"] = json!({ "dynamicRegistration": false });
            capabilities["workspace"]["diagnostics"] = json!({ "refreshSupport": true });
        }
        client.request(
            "initialize",
            json!({ "processId": null, "rootUri": file_uri(root), "capabilities": capabilities }),
        );
        client.notify("initialized", json!({}));
        // The field catalogs are generated on a thread of their own, and an
        // analysis made before they arrive differs from one made after
        // (#2164): the debug build answers this once they have.
        client.request("opentide/__catalogs", json!({}));
        client
    }

    fn send(&mut self, message: &Value) -> Vec<Value> {
        let replies: Vec<Value> = self
            .session
            .handle(&message.to_string())
            .iter()
            .map(|text| serde_json::from_str(text).unwrap())
            .collect();
        for reply in &replies {
            if reply["method"] == "textDocument/publishDiagnostics" {
                let found = reply["params"]["diagnostics"].as_array().unwrap();
                self.published.insert(
                    reply["params"]["uri"].as_str().unwrap().to_owned(),
                    found
                        .iter()
                        .map(|d| format!("{} {}", d["code"], d["message"]))
                        .collect(),
                );
            }
        }
        replies
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.send(&json!({ "jsonrpc": "2.0", "method": method, "params": params }));
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let replies =
            self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        let reply = replies
            .into_iter()
            .find(|m| m["id"] == id && m.get("method").is_none())
            .unwrap_or_else(|| panic!("{method}: no answer"));
        reply["result"].clone()
    }

    fn open(&mut self, path: &Path, text: &str) {
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": {
                "uri": file_uri(path), "languageId": "opentide-yaml", "version": 1, "text": text
            } }),
        );
    }

    /// What the document's pull reports: each diagnostic's code and message.
    fn pull(&mut self, path: &Path) -> Vec<String> {
        let report = self.request(
            "textDocument/diagnostic",
            json!({ "textDocument": { "uri": file_uri(path) } }),
        );
        report["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|d| format!("{} {}", d["code"], d["message"]))
            .collect()
    }

    /// What the workspace pull reports for each file, by file name: each
    /// diagnostic's code and message.
    fn workspace(&mut self) -> std::collections::BTreeMap<String, Vec<String>> {
        let report = self.request("workspace/diagnostic", json!({ "previousResultIds": [] }));
        report["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| {
                let uri = item["uri"].as_str().unwrap();
                let found = item["items"].as_array().unwrap().iter();
                (
                    uri.rsplit('/').next().unwrap().to_owned(),
                    found
                        .map(|d| format!("{} {}", d["code"], d["message"]))
                        .collect(),
                )
            })
            .collect()
    }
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

/// What the kept server reports for each of the open `documents` and every
/// other file, and what one that starts on the disk as it is, with the
/// documents open as they were, does.
fn same_as_fresh(kept: &mut Client, root: &Path, documents: &[(&Path, &str)]) {
    let found: (Vec<Vec<String>>, _) = (
        documents.iter().map(|(path, _)| kept.pull(path)).collect(),
        kept.workspace(),
    );
    let mut fresh = Client::start(root);
    for (path, text) in documents {
        fresh.open(path, text);
    }
    let again = (
        documents.iter().map(|(path, _)| fresh.pull(path)).collect(),
        fresh.workspace(),
    );
    assert_eq!(again, found);
}

/// What the kept server has published for the open `documents`, and what
/// one that starts on the disk as it is, with them open as they were, does.
fn same_published_as_fresh(kept: &Client, root: &Path, documents: &[(&Path, &str)]) {
    let mut fresh = Client::start_as(root, false);
    for (path, text) in documents {
        fresh.open(path, text);
    }
    let shown = |client: &Client| -> BTreeMap<String, Vec<String>> {
        client
            .published
            .iter()
            .filter(|(_, found)| !found.is_empty())
            .map(|(uri, found)| (uri.clone(), found.clone()))
            .collect()
    };
    assert_eq!(shown(kept), shown(&fresh));
}

/// `rules/team/d.yaml` is a link to `linked/t.yaml`, which is open; then
/// `t.yaml` is made a link to `rules/b.yaml`: `d.yaml` leads to `b.yaml`
/// through `t.yaml`.
#[test]
fn a_link_to_an_open_file_that_becomes_a_link_still_has_its_findings() {
    let scratch = Scratch::new("open-file-becomes-link");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules/team")).unwrap();
    std::fs::create_dir_all(root.join("objects/linked")).unwrap();
    let (b, d, t) = (
        root.join("objects/rules/b.yaml"),
        root.join("objects/rules/team/d.yaml"),
        root.join("objects/linked/t.yaml"),
    );
    std::fs::write(&b, rule(2)).unwrap();
    std::fs::write(&t, rule(1)).unwrap();

    let mut kept = Client::start(root);
    kept.open(&t, &rule(1));
    kept.workspace();
    std::os::unix::fs::symlink(&t, &d).unwrap();
    watched(&mut kept, &d, 1);
    kept.workspace();
    std::fs::remove_file(&t).unwrap();
    std::os::unix::fs::symlink(&b, &t).unwrap();
    watched(&mut kept, &t, 2);
    same_as_fresh(&mut kept, root, &[(&t, &rule(1))]);
}

/// `rules/team/d.yaml` and `rules/c.yaml` are open, and `d.yaml` is made a
/// link to `c.yaml`: then `c.yaml` is deleted. `d.yaml` leads to no file, as
/// it does for a server that starts now, and is no longer the file `c.yaml`
/// was.
#[test]
fn an_open_link_to_an_open_file_that_is_deleted_names_no_file() {
    let scratch = Scratch::new("open-link-open-target-deleted");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules/team")).unwrap();
    let (c, d) = (
        root.join("objects/rules/c.yaml"),
        root.join("objects/rules/team/d.yaml"),
    );
    std::fs::write(&d, rule(1)).unwrap();
    std::fs::write(&c, rule(2)).unwrap();

    let mut kept = Client::start_as(root, false);
    kept.open(&d, &rule(1));
    std::fs::remove_file(&d).unwrap();
    std::os::unix::fs::symlink(&c, &d).unwrap();
    watched(&mut kept, &d, 2);
    kept.open(&c, &rule(2));
    std::fs::remove_file(&c).unwrap();
    watched(&mut kept, &c, 3);
    same_published_as_fresh(&kept, root, &[(&d, &rule(1)), (&c, &rule(2))]);
}

/// A kept server of a client that watches files, over files in `objects/rules`
/// and `objects/linked`, and the documents open in it: each step is made on
/// the disk and reported as a watcher does, then the server is compared with
/// one that starts on the disk as it is.
struct Scene {
    root: std::path::PathBuf,
    kept: Client,
    pull: bool,
    open: Vec<(std::path::PathBuf, String)>,
    _scratch: Scratch,
}

impl Scene {
    fn new(name: &str, pull: bool, files: &[(&str, u32)]) -> Self {
        let scratch = Scratch::new(&format!("{name}-{pull}"));
        let root = scratch.0.clone();
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::create_dir_all(root.join("objects/linked")).unwrap();
        for (file, n) in files {
            std::fs::write(root.join("objects").join(file), rule(*n)).unwrap();
        }
        let mut kept = Client::start_as(&root, pull);
        if pull {
            kept.workspace();
        }
        Self {
            root,
            kept,
            pull,
            open: Vec::new(),
            _scratch: scratch,
        }
    }

    fn path(&self, file: &str) -> std::path::PathBuf {
        self.root.join("objects").join(file)
    }

    /// The editor opens `file`, with what the disk holds of it now.
    fn open(&mut self, file: &str) {
        let path = self.path(file);
        let text = std::fs::read_to_string(&path).unwrap();
        self.kept.open(&path, &text);
        self.open.push((path, text));
    }

    /// `file` is a link to `target` now (created or changed).
    fn link(&mut self, file: &str, target: &str) {
        let path = self.path(file);
        let kind = if path.symlink_metadata().is_ok() {
            2
        } else {
            1
        };
        let _ = std::fs::remove_file(&path);
        std::os::unix::fs::symlink(self.path(target), &path).unwrap();
        watched(&mut self.kept, &path, kind);
    }

    /// `file` is written as a file (created, or replacing what was there).
    fn write(&mut self, file: &str, n: u32) {
        let path = self.path(file);
        let kind = if path.symlink_metadata().is_ok() {
            2
        } else {
            1
        };
        let _ = std::fs::remove_file(&path);
        std::fs::write(&path, rule(n)).unwrap();
        watched(&mut self.kept, &path, kind);
    }

    fn delete(&mut self, file: &str) {
        let path = self.path(file);
        std::fs::remove_file(&path).unwrap();
        watched(&mut self.kept, &path, 3);
    }

    fn rename(&mut self, from: &str, to: &str) {
        let (a, b) = (self.path(from), self.path(to));
        let kind = if b.symlink_metadata().is_ok() { 2 } else { 1 };
        std::fs::rename(&a, &b).unwrap();
        watched(&mut self.kept, &a, 3);
        watched(&mut self.kept, &b, kind);
    }

    /// The editor saves the open `file`: its buffer is written on disk.
    fn save(&mut self, file: &str) {
        let path = self.path(file);
        let text = self
            .open
            .iter()
            .find(|(open, _)| *open == path)
            .unwrap()
            .1
            .clone();
        let kind = if path.symlink_metadata().is_ok() {
            2
        } else {
            1
        };
        std::fs::write(&path, text).unwrap();
        watched(&mut self.kept, &path, kind);
    }

    /// The kept server reports what a fresh one does, after `step`.
    fn agrees(&mut self, step: &str) {
        let documents: Vec<(&Path, &str)> = self
            .open
            .iter()
            .map(|(path, text)| (path.as_path(), text.as_str()))
            .collect();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            if self.pull {
                same_as_fresh(&mut self.kept, &self.root, &documents);
            } else {
                same_published_as_fresh(&self.kept, &self.root, &documents);
            }
        }));
        assert!(
            result.is_ok(),
            "{step} (pull client: {}): the kept server differs from a fresh one",
            self.pull
        );
    }
}

/// Seed 7071 of the differential test (a push client that watches), as it
/// shrank: `rules/b.yaml` is a link to `linked/t.yaml`, both are open, `t.yaml`
/// is renamed away and the editor saves it again: the link is the file once more.
#[test]
fn an_open_link_to_an_open_file_that_is_renamed_away_and_saved_again() {
    for pull in [false, true] {
        let mut scene = Scene::new(
            "open-link-rename-save",
            pull,
            &[("linked/t.yaml", 1), ("rules/b.yaml", 2)],
        );
        scene.link("rules/b.yaml", "linked/t.yaml");
        scene.open("linked/t.yaml");
        scene.open("rules/b.yaml");
        scene.rename("linked/t.yaml", "rules/a.yaml");
        scene.agrees("renamed away");
        scene.save("linked/t.yaml");
        scene.agrees("saved again");
    }
}

/// An open link to an open file, which is deleted and written again.
#[test]
fn an_open_link_to_an_open_file_that_is_deleted_and_written_again() {
    for pull in [false, true] {
        let mut scene = Scene::new(
            "open-link-delete-write",
            pull,
            &[("rules/c.yaml", 2), ("rules/d.yaml", 1)],
        );
        scene.link("rules/c.yaml", "rules/d.yaml");
        scene.open("rules/c.yaml");
        scene.open("rules/d.yaml");
        scene.agrees("opened");
        scene.delete("rules/d.yaml");
        scene.agrees("deleted");
        scene.write("rules/d.yaml", 1);
        scene.agrees("written again");
    }
}

/// Two open links that lead to each other (a loop), broken by writing one of
/// them as a file.
#[test]
fn two_open_links_that_lead_to_each_other_and_one_is_a_file_again() {
    for pull in [false, true] {
        let mut scene = Scene::new(
            "open-links-cycle",
            pull,
            &[("rules/c.yaml", 2), ("rules/d.yaml", 1)],
        );
        scene.link("rules/c.yaml", "rules/d.yaml");
        scene.open("rules/c.yaml");
        scene.open("rules/d.yaml");
        scene.link("rules/d.yaml", "rules/c.yaml");
        scene.agrees("a loop");
        scene.write("rules/d.yaml", 1);
        scene.agrees("the loop broken");
    }
}

/// A chain of three open files, `c.yaml` to `d.yaml` to `a.yaml`: the end is
/// deleted, made a link back to the start (a loop), then written as a file.
#[test]
fn a_chain_of_three_open_links_whose_end_goes_and_returns() {
    for pull in [false, true] {
        let mut scene = Scene::new(
            "open-chain-three",
            pull,
            &[
                ("rules/c.yaml", 2),
                ("rules/d.yaml", 1),
                ("rules/a.yaml", 3),
            ],
        );
        scene.link("rules/d.yaml", "rules/a.yaml");
        scene.link("rules/c.yaml", "rules/d.yaml");
        scene.open("rules/c.yaml");
        scene.open("rules/d.yaml");
        scene.open("rules/a.yaml");
        scene.agrees("opened");
        scene.delete("rules/a.yaml");
        scene.agrees("the end deleted");
        scene.link("rules/a.yaml", "rules/c.yaml");
        scene.agrees("the end a link back");
        scene.write("rules/a.yaml", 3);
        scene.agrees("the end a file again");
    }
}
