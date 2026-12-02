//! The texts the tree is held to: every `.exabeam` file of `crates/testdata` and every query of
//! the reference checker's recorded verdicts, each with its neighbours.

// `allow`, not `expect`: each test binary uses only part of the module.
#![allow(dead_code)]
#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::path::{Path, PathBuf};

pub fn testdata() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata")
}

/// The `.exabeam` files under `dir`, subdirectories too, a corpus fixture's `prod:` tag line
/// left out: `(name, text)`.
fn exabeam_files(dir: &Path, out: &mut Vec<(String, String)>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            exabeam_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "exabeam") {
            let name = path.to_string_lossy().replace('\\', "/");
            let text = std::fs::read_to_string(&path).unwrap();
            let text = if name.contains("/corpus/exabeam/") {
                text.lines().skip(1).collect::<Vec<_>>().join("\n")
            } else {
                text
            };
            out.push((name, text));
        }
    }
}

/// The queries of the corpora: every `.exabeam` file of `crates/testdata`, then every query of
/// `reference.json`.
pub fn queries() -> Vec<String> {
    let mut files = Vec::new();
    exabeam_files(&testdata(), &mut files);
    files.sort();
    let mut out: Vec<String> = files.into_iter().map(|(_, t)| t).collect();
    let doc: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(testdata().join("conformance/exabeam/reference.json")).unwrap(),
    )
    .unwrap();
    for q in doc["queries"].as_array().unwrap() {
        out.push(q["text"].as_str().unwrap().to_owned());
    }
    out
}

/// `text`, every prefix of it, and every text one character away from it (deleted, or one of
/// the characters the grammar turns on inserted).
pub fn neighbours(text: &str) -> Vec<String> {
    const INSERTED: [&str; 10] = [" ", "(", ")", "\"", ":", "|", "[", ",", "\\", "-"];
    let mut out = vec![text.to_owned()];
    for (i, c) in text.char_indices() {
        let (before, after) = text.split_at(i);
        let rest = after.get(c.len_utf8()..).unwrap_or_default();
        out.push(before.to_owned());
        out.push(format!("{before}{rest}"));
        for inserted in INSERTED {
            out.push(format!("{before}{inserted}{after}"));
        }
    }
    out
}

/// Every text the agreement tests read: the queries and their neighbours, each once, and a
/// few nested past the limit.
pub fn all_texts() -> Vec<String> {
    let mut texts: Vec<String> = queries().iter().flat_map(|q| neighbours(q)).collect();
    texts.push("a:b | ".to_owned() + &"FOREACH a [".repeat(300));
    texts.push(format!("{}a{}", "(".repeat(300), ")".repeat(300)));
    texts.push(format!("{}a", "NOT ".repeat(300)));
    texts.sort();
    texts.dedup();
    texts
}
