//! The texts the tree is held to: libs' parser and compiler tests, the corpus
//! and the public Falco rules, each with its neighbours.

#![allow(
    dead_code,
    reason = "each test binary that includes this module uses a part of it"
)]
#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use serde_json::Value;
use std::path::{Path, PathBuf};

pub fn testdata() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata")
}

pub fn json(path: &Path) -> Value {
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

/// A libs test input, and the padded variants libs' `test_accept` parses too.
pub struct Fixture {
    pub input: String,
    pub variants: Vec<String>,
}

/// libs' parser and compiler test inputs.
pub fn libs() -> Vec<Fixture> {
    let conformance = testdata().join("conformance/libsinsp");
    let mut out = Vec::new();
    for fx in json(&conformance.join("parser.json"))["fixtures"]
        .as_array()
        .unwrap()
    {
        let input = fx["input"].as_str().unwrap();
        let padded = format!(" {input} ");
        out.push(Fixture {
            input: input.to_owned(),
            variants: vec![padded.replace(' ', "\n"), padded.replace(' ', "\t"), padded],
        });
    }
    for fx in json(&conformance.join("compiler.json"))["fixtures"]
        .as_array()
        .unwrap()
    {
        out.push(Fixture {
            input: fx["filter"].as_str().unwrap().to_owned(),
            variants: Vec::new(),
        });
    }
    out
}

/// The `.falco` files under `dir`, subdirectories too, the corpus's
/// `# prod:` tag line left out.
pub fn falco_files(dir: &Path, out: &mut Vec<(String, String)>) {
    // In the order of their names: what a directory lists first depends on
    // the file system, and the recorded digests on the order.
    let mut paths: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            falco_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "falco") {
            let text = std::fs::read_to_string(&path).unwrap();
            let text = match text.strip_prefix("# prod:") {
                Some(rest) => rest.split_once('\n').map_or("", |(_, t)| t).to_owned(),
                None => text,
            };
            out.push((path.display().to_string(), text));
        }
    }
}

/// `text`, every prefix of it, and every text one character away from it
/// (deleted, or one of the characters libsinsp's lexer turns on inserted).
/// A wider set (twelve characters inserted, libs' padded variants too: two
/// million texts) agreed when the lowering was written; this one keeps the
/// test to seconds.
pub fn neighbours(text: &str) -> Vec<String> {
    // A backslash and a `'` reach the escapes `unescape_str` refuses; a
    // backspace is a blank of libsinsp's but no POSIX space, a vertical tab
    // and a form feed POSIX spaces but no blanks of its.
    const INSERTED: [&str; 9] = [" ", "(", "\"", "=", "\\", "'", "\u{8}", "\u{b}", "\u{c}"];
    let mut out = vec![text.to_owned()];
    for (i, c) in text.char_indices() {
        // `i` is a character's start.
        let (before, after) = text.split_at(i);
        let rest: String = after.chars().skip(1).collect();
        debug_assert_eq!(after.len(), rest.len() + c.len_utf8());
        out.push(before.to_owned());
        out.push(format!("{before}{rest}"));
        for inserted in INSERTED {
            out.push(format!("{before}{inserted}{after}"));
        }
    }
    out
}

/// Every text the verdict tests read: libs' fixtures with their padded
/// variants, then the corpus and the public rules, each with its neighbours.
pub fn all_texts() -> Vec<String> {
    texts_by_source()
        .into_iter()
        .flat_map(|(_, texts)| texts)
        .collect()
}

/// [`all_texts`] by where they come from: libs' fixtures, the corpus, the
/// public rules.
pub fn texts_by_source() -> [(&'static str, Vec<String>); 3] {
    let mut libs_texts = Vec::new();
    for fx in libs() {
        libs_texts.extend(neighbours(&fx.input));
        libs_texts.extend(fx.variants);
    }
    let around = |dir: &str| {
        let mut files = Vec::new();
        falco_files(&testdata().join(dir), &mut files);
        files
            .iter()
            .flat_map(|(_, text)| neighbours(text))
            .collect::<Vec<_>>()
    };
    [
        ("libs", libs_texts),
        ("corpus", around("corpus/falco")),
        ("external", around("conformance/external/falco")),
    ]
}

/// A digest of `lines`, in order: how many, and their FNV-1a hash. What a
/// differential test against libsinsp's parser recorded once the parser had
/// agreed with the tree on every line (#1612): the parser is gone, and the
/// snapshot of the digest holds the tree to what it agreed on. A change to
/// it is a change of behaviour, to explain as libsinsp's.
#[allow(
    dead_code,
    reason = "used by some of the test binaries that include this module"
)]
pub fn digest(lines: impl IntoIterator<Item = String>) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    let mut count = 0usize;
    for line in lines {
        count += 1;
        for b in line.bytes().chain([0]) {
            hash ^= u64::from(b);
            hash = hash.wrapping_mul(0x0100_0000_01b3);
        }
    }
    format!("{count} texts, FNV-1a {hash:016x}")
}
