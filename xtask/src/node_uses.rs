//! `cargo xtask check-node-uses`: how many lines still read the YAML node tree through its old
//! storage (`Arc<Node>`, `Value::Map`, `Node { .. }` and the like, #1595, ADR 0019), per crate,
//! against the counts in `xtask/node_uses.txt`.
//!
//! The migration to `opentide_core::tree` is a count that only falls: a crate whose count is
//! above its line fails (new code must use the handles), and one below it fails too, so the
//! lower number is committed and cannot creep back. The file's last line is the total; the
//! check is deleted with the old API in the last slice.
//!
//! The scan is lexical over `crates/*/src`, `crates/*/tests` and `bindings/*/src`, and counts a
//! line only in a file that names the old storage's types (`node::Node`, `node::{Value, ..}`,
//! `node::*`), so another `Value`, `tree::Value` and `from_node::` are not counted. The old
//! storage's own files (`opentide-core`'s `node.rs`, `node/`, `tree.rs`) and generated code are
//! left out.

use anyhow::{Context, Result};
use regex::Regex;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

/// The counts the repository records, one `crate count` per line.
pub const RECORD: &str = "xtask/node_uses.txt";

/// The uses per crate under `root`.
///
/// # Errors
///
/// A directory or file that cannot be read.
pub fn count(root: &Path) -> Result<BTreeMap<String, usize>> {
    let uses = Uses {
        line: Regex::new(
            r"Arc<Node>|\bValue::(Map|Seq|Str|Int|Float|Bool|Null|Datetime)\b|\bNode \{|Node::null_at|\bEntry \{",
        )?,
        file: Regex::new(r"\bnode::(\*|(Node|Value|Entry)\b|\{[^}]*\b(Node|Value|Entry)\b)")?,
    };
    let mut counts = BTreeMap::new();
    for group in ["crates", "bindings"] {
        let dir = root.join(group);
        if !dir.is_dir() {
            continue;
        }
        for member in sorted(&dir)? {
            let name = member
                .file_name()
                .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
            let mut total = 0;
            for sub in ["src", "tests"] {
                total += scan(root, &member.join(sub), &uses)?;
            }
            if total > 0 {
                counts.insert(name, total);
            }
        }
    }
    Ok(counts)
}

fn sorted(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .with_context(|| format!("read {}", dir.display()))?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect::<Result<_, _>>()
        .with_context(|| format!("read {}", dir.display()))?;
    entries.sort();
    Ok(entries)
}

/// What the scan matches: a line that reads the old storage, in a file that imports it.
struct Uses {
    line: Regex,
    file: Regex,
}

fn scan(root: &Path, dir: &Path, uses: &Uses) -> Result<usize> {
    if !dir.is_dir() {
        return Ok(0);
    }
    let mut total = 0;
    for path in sorted(dir)? {
        let shown = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        if path.is_dir() {
            if path.file_name().is_some_and(|n| n == "generated") {
                continue;
            }
            total += scan(root, &path, uses)?;
        } else if path.extension().is_some_and(|e| e == "rs")
            && shown != "crates/opentide-core/src/node.rs"
            && shown != "crates/opentide-core/src/tree.rs"
            && !shown.starts_with("crates/opentide-core/src/node/")
        {
            let text = fs::read_to_string(&path).with_context(|| format!("read {shown}"))?;
            if uses.file.is_match(&text) {
                total += text.lines().filter(|line| uses.line.is_match(line)).count();
            }
        }
    }
    Ok(total)
}

/// The recorded counts.
///
/// # Errors
///
/// A line that is not `crate count`.
pub fn parse(record: &str) -> Result<BTreeMap<String, usize>> {
    record
        .lines()
        .filter(|line| !line.trim().is_empty() && !line.starts_with('#'))
        .map(|line| {
            let (name, n) = line
                .split_once(' ')
                .with_context(|| format!("not `crate count`: {line}"))?;
            Ok((name.to_owned(), n.trim().parse()?))
        })
        .collect()
}

/// What differs between the recorded counts and the current ones, one message each.
#[must_use]
pub fn differences(
    recorded: &BTreeMap<String, usize>,
    now: &BTreeMap<String, usize>,
) -> Vec<String> {
    let mut out = Vec::new();
    for name in recorded
        .keys()
        .chain(now.keys())
        .collect::<std::collections::BTreeSet<_>>()
    {
        let (was, is) = (
            recorded.get(name).copied().unwrap_or(0),
            now.get(name).copied().unwrap_or(0),
        );
        if is > was {
            out.push(format!(
                "{name}: {is} uses of the old node tree, {was} recorded: read it through opentide_core::tree (ADR 0019)"
            ));
        } else if is < was {
            out.push(format!(
                "{name}: {is} uses, {was} recorded: lower it in {RECORD}"
            ));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_count_that_rises_or_falls_is_reported() {
        let record = parse("a 3\nb 2\n").unwrap();
        let now = BTreeMap::from([("a".to_owned(), 4), ("c".to_owned(), 1)]);
        let found = differences(&record, &now);
        assert_eq!(found.len(), 3);
        assert!(found[0].starts_with("a: 4"));
        assert!(found[1].starts_with("b: 0"));
        assert!(found[2].starts_with("c: 1"));
        assert!(differences(&record, &record).is_empty());
    }

    #[test]
    fn only_files_that_name_node_are_counted() {
        let dir = std::env::temp_dir().join(format!("node-uses-{}", std::process::id()));
        let src = dir.join("crates/x/src");
        fs::create_dir_all(&src).unwrap();
        fs::write(
            src.join("a.rs"),
            "use o::node::Node;\nfn f(n: Arc<Node>) { Value::Map(x) }\n",
        )
        .unwrap();
        fs::write(src.join("b.rs"), "fn f() { Value::Map(x) }\n").unwrap();
        fs::write(
            src.join("c.rs"),
            "use o::tree::{Node, Value};\nuse o::from_node::FromNode;\nfn f() { Value::Map(x) }\n",
        )
        .unwrap();
        fs::write(
            src.join("d.rs"),
            "use o::node::{\n    Mark,\n    Value,\n};\nfn f() { Value::Seq(x) }\n",
        )
        .unwrap();
        let counts = count(&dir).unwrap();
        fs::remove_dir_all(&dir).unwrap();
        assert_eq!(counts.get("x"), Some(&2));
    }
}
