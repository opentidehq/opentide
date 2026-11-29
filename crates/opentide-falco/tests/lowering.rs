//! The analysis reads libsinsp's AST off the tree (`debug_lower`, #1612) and
//! runs libsinsp's parser only where the tree cannot stand for it. Held here,
//! over libs' parser and compiler tests, the corpus and the public Falco
//! rules, each text with every prefix and every one-character deletion and
//! insertion: what the lowering reads is the parser's AST, spans and values
//! included, and it reads every public condition.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_falco::{debug_lower, parser::parse};
use serde_json::Value;
use std::path::{Path, PathBuf};

fn testdata() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata")
}

fn json(path: &Path) -> Value {
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

/// A libs test input, and the padded variants libs' `test_accept` parses too.
struct Fixture {
    input: String,
    variants: Vec<String>,
}

/// libs' parser and compiler test inputs.
fn libs() -> Vec<Fixture> {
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
fn falco_files(dir: &Path, out: &mut Vec<(String, String)>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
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
fn neighbours(text: &str) -> Vec<String> {
    const INSERTED: [&str; 4] = [" ", "(", "\"", "="];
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

/// `(texts read, failures)`: each text the tree stands for, against the parse.
fn agree(texts: &[String]) -> (usize, Vec<String>) {
    let mut read = 0;
    let mut failures = Vec::new();
    for text in texts {
        let Some(lowered) = debug_lower(text) else {
            continue;
        };
        read += 1;
        match parse(text) {
            Ok(ast) if ast == lowered => {}
            parsed => failures.push(format!(
                "{text:?}\n  tree:   {lowered:?}\n  parser: {parsed:?}"
            )),
        }
    }
    (read, failures)
}

#[test]
fn what_the_tree_stands_for_is_the_parse() {
    let mut texts = Vec::new();
    for fx in libs() {
        texts.extend(neighbours(&fx.input));
        texts.extend(fx.variants);
    }
    let mut files = Vec::new();
    falco_files(&testdata().join("corpus/falco"), &mut files);
    falco_files(&testdata().join("conformance/external/falco"), &mut files);
    for (_, text) in files {
        texts.extend(neighbours(&text));
    }
    let chunk = texts.len().div_ceil(4);
    let results: Vec<(usize, Vec<String>)> = std::thread::scope(|s| {
        let runs: Vec<_> = texts.chunks(chunk).map(|c| s.spawn(|| agree(c))).collect();
        runs.into_iter().map(|r| r.join().unwrap()).collect()
    });
    let read: usize = results.iter().map(|(n, _)| n).sum();
    let failures: Vec<&String> = results.iter().flat_map(|(_, f)| f).collect();
    assert!(
        failures.is_empty(),
        "{} of {read} texts read otherwise:\n{}",
        failures.len(),
        failures
            .iter()
            .take(20)
            .map(|f| f.as_str())
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(
        texts.len() > 200_000 && read > 40_000,
        "{read} of {}",
        texts.len()
    );
}

#[test]
fn the_tree_stands_for_every_public_condition() {
    let mut files = Vec::new();
    falco_files(&testdata().join("conformance/external/falco"), &mut files);
    files.retain(|(path, _)| !path.contains(".broken."));
    assert!(files.len() >= 200, "{}", files.len());
    let missed: Vec<&str> = files
        .iter()
        .filter(|(_, text)| debug_lower(text).is_none())
        .map(|(path, _)| path.as_str())
        .collect();
    assert!(missed.is_empty(), "{missed:?}");
}

/// Where libsinsp lexes the text otherwise than the tree, the tree does not
/// stand for it, whatever the parser says of it.
#[test]
fn the_parser_decides_where_libsinsp_lexes_otherwise() {
    for text in [
        // A word operator touching its value; a modifier libsinsp does not
        // read, or reads as a value.
        r#"proc.name contains"x""#,
        "proc.name =anyof (a)",
        "proc.name = anyof(a)",
        "proc.name = some (a)",
        "proc.name = anyof not",
        "proc.name = anyof or_list",
        // Blanks inside a field's brackets.
        r#"proc.aname[ 2] = x"#,
        r#"proc.aname["x" ] = x"#,
        // libsinsp's `or` loop does not read an `and` after `or(...)`.
        "a or(b) and c",
        // A number operator's value that is not one number.
        "proc.pid > 1e5",
        r#"proc.pid > "5""#,
        // An escape libsinsp refuses; a first list item it drops.
        r#"proc.name = "\q""#,
        r#"proc.name in ("\q")"#,
        // libsinsp's blanks are not the tree's.
        "proc.name = a\x0cand b",
        "not\x08(a)",
        // A vertical tab ends libsinsp's field argument, not the tree's.
        "evt.arg[a\x0bb] exists",
        "proc.aname[2\x0b] = x",
        // A tuning's fragment; deeper than the lowering goes.
        "and proc.name = a",
        &format!("{}a{}", "(".repeat(13), ")".repeat(13)),
    ] {
        assert_eq!(debug_lower(text), None, "{text:?}");
    }
    assert!(debug_lower(&format!("{}a{}", "(".repeat(12), ")".repeat(12))).is_some());
}
