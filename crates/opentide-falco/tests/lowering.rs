//! The analysis reads libsinsp's AST off the tree (`debug_lower`, #1612) and
//! runs libsinsp's parser only where the tree cannot stand for it. Held here,
//! over libs' parser and compiler tests, the corpus and the public Falco
//! rules, each text with every prefix and every one-character deletion and
//! insertion: what the lowering reads is the parser's AST, spans and values
//! included, and it reads every public condition.

mod common;

use common::{all_texts, falco_files, testdata};
use opentide_falco::{debug_lower, parser::parse};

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
    let texts = all_texts();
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
        // An escape libsinsp refuses.
        r#"proc.name = "\q""#,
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

/// A list's first item with an escape libsinsp refuses is dropped: libsinsp
/// catches the failure past the string, and the list is empty (#1612).
#[test]
fn a_first_list_item_libsinsp_drops_is_an_empty_list() {
    for text in [r#"proc.name in ("\q")"#, r"proc.name = anyof ('a\x4')"] {
        let lowered = debug_lower(text);
        assert!(lowered.is_some(), "{text:?}");
        assert_eq!(lowered, parse(text).ok(), "{text:?}");
    }
}
