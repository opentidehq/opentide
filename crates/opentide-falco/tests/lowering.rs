//! The analysis reads libsinsp's AST off the tree (`debug_lower`, #1612),
//! and libsinsp's refusal where it refuses the text: no second parse. Held
//! here to libsinsp's parser, over libs' parser and compiler tests, the
//! corpus and the public Falco rules, each text with every prefix and every
//! one-character deletion and insertion, read as a rule's condition (a
//! tuning's fragment after the tuned rule's) and as a condition of its own:
//! the same AST, spans and values included, or the same message and cursor.

mod common;

use common::{all_texts, falco_files, testdata};
use opentide_falco::{debug_lower, parser::parse};

/// What `check.rs` puts before a tuning's fragment.
const TUNED: &str = "tuned_rule_condition ";

/// Whether `check.rs` reads `text` as a tuning's fragment (`leading_bool_op`).
fn is_fragment(text: &str) -> bool {
    let head = text.trim_start();
    ["and", "or"].iter().any(|kw| {
        head.strip_prefix(kw)
            .is_some_and(|rest| rest.starts_with([' ', '\t', '\n', '\r', '(']))
    })
}

/// libsinsp's parse of `text`, a fragment after the tuned rule's condition
/// unless `plain`: the AST (spans in the text libsinsp reads), or the
/// message and the cursor in `text`.
fn libsinsp(text: &str, plain: bool) -> Result<opentide_falco::parser::Expr, (String, usize)> {
    if !plain && is_fragment(text) {
        parse(&format!("{TUNED}{text}")).map_err(|e| (e.message, e.offset - TUNED.len()))
    } else {
        parse(text).map_err(|e| (e.message, e.offset))
    }
}

/// `(texts read off the tree, failures)` over `texts`.
fn agree(texts: &[String]) -> (usize, Vec<String>) {
    let mut read = 0;
    let mut failures = Vec::new();
    for text in texts {
        // Read alone, only a fragment reads otherwise.
        for plain in [false, true]
            .into_iter()
            .take(1 + usize::from(is_fragment(text)))
        {
            let lowered = debug_lower(text, plain);
            read += usize::from(lowered.is_ok());
            let parsed = libsinsp(text, plain);
            if lowered != parsed {
                failures.push(format!(
                    "{text:?} (plain: {plain})\n  tree:   {lowered:?}\n  parser: {parsed:?}"
                ));
            }
        }
    }
    (read, failures)
}

#[test]
fn what_the_tree_reads_is_the_parse() {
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
        "{} texts read otherwise:\n{}",
        failures.len(),
        failures
            .iter()
            .take(20)
            .map(|f| f.as_str())
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(
        texts.len() > 800_000 && read > 100_000,
        "{read} of {}",
        texts.len()
    );
}

#[test]
fn the_tree_reads_every_public_condition() {
    let mut files = Vec::new();
    falco_files(&testdata().join("conformance/external/falco"), &mut files);
    files.retain(|(path, _)| !path.contains(".broken."));
    assert!(files.len() >= 200, "{}", files.len());
    let missed: Vec<&str> = files
        .iter()
        .filter(|(_, text)| debug_lower(text, false).is_err())
        .map(|(path, _)| path.as_str())
        .collect();
    assert!(missed.is_empty(), "{missed:?}");
}

/// Where libsinsp lexes otherwise than the context-free lexer, the tree reads
/// what libsinsp reads: blanks, spaces and backspaces, a tuning's fragment,
/// nesting near the depth limit.
#[test]
fn the_tree_reads_where_libsinsp_lexes_otherwise() {
    let mut texts: Vec<String> = [
        r#"proc.name contains"x""#,
        "proc.name =anyof (a)",
        "proc.name = anyof(a)",
        "proc.name = some (a)",
        "proc.name = anyof not",
        "proc.name = anyof or_list",
        r#"proc.aname[ 2] = x"#,
        r#"proc.aname["x" ] = x"#,
        "a or(b) and c",
        "a and(b) or c",
        "not(a) and not (b)",
        "proc.pid > 1e5",
        r#"proc.pid > "5""#,
        r#"proc.name = "\q""#,
        "proc.name = a\x0cand b",
        "not\x08(a)",
        "not\x0b(a)",
        "not\x0c a",
        "proc.name = a\x08b and c",
        "proc.name = a\x08 and c",
        "evt.arg[a\x0bb] exists",
        "evt.arg[a\x08b] exists",
        "evt.arg[\x08] exists",
        "proc.aname[2\x0b] = x",
        "and proc.name = a",
        "and proc.name = a or b and c",
        "or a and b or c",
        "and(a) or b",
        "or(a) and b",
        "  and a and b",
    ]
    .map(str::to_owned)
    .to_vec();
    for depth in [12, 13, 19, 20, 24, 25] {
        texts.push(format!("{}a{}", "(".repeat(depth), ")".repeat(depth)));
        texts.push(format!(
            "{}proc.name in (a){}",
            "not(".repeat(depth),
            ")".repeat(depth)
        ));
    }
    let (read, failures) = agree(&texts);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(read >= 20, "{read}");
}

/// A list's first item with an escape libsinsp refuses is dropped: libsinsp
/// catches the failure past the string, and the list is empty (#1612).
#[test]
fn a_first_list_item_libsinsp_drops_is_an_empty_list() {
    for text in [r#"proc.name in ("\q")"#, r"proc.name = anyof ('a\x4')"] {
        let lowered = debug_lower(text, false);
        assert!(lowered.is_ok(), "{text:?}");
        assert_eq!(lowered, libsinsp(text, false), "{text:?}");
    }
}
