//! The tree's verdict is libsinsp's (#1612): the parse of a text records
//! libsinsp's refusal, its message and its cursor byte for byte, exactly when
//! `parser::parse` refuses it. Held over libs' parser and compiler tests, the
//! corpus and the public Falco rules, each text with every prefix and every
//! one-character deletion and insertion (more than 800,000 texts), and over
//! nesting around libsinsp's depth limit. A tuning's fragment is judged as
//! `check.rs` judges it: after the tuned rule's condition. The tree's own
//! errors, which place the broken pieces for the editor, are there exactly
//! when libsinsp refuses but for what the grammar reads as trivia.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::all_texts;
use opentide_falco::{debug_refusal, parser::parse, tree_has_error};

/// What `check.rs` puts before a tuning's fragment.
const TUNED: &str = "tuned_rule_condition ";

/// Whether `check.rs` reads `text` as a tuning's fragment (`leading_bool_op`):
/// `and` or `or` first, then a blank or a `(`.
fn is_fragment(text: &str) -> bool {
    let head = text.trim_start();
    ["and", "or"].iter().any(|kw| {
        head.strip_prefix(kw)
            .is_some_and(|rest| rest.starts_with([' ', '\t', '\n', '\r', '(']))
    })
}

/// libsinsp's refusal of `text` as the analysis parses it: its message and
/// its offset in `text`.
fn libsinsp(text: &str) -> Option<(String, usize)> {
    if is_fragment(text) {
        parse(&format!("{TUNED}{text}"))
            .err()
            .map(|e| (e.message, e.offset - TUNED.len()))
    } else {
        parse(text).err().map(|e| (e.message, e.offset))
    }
}

/// The texts of `texts` whose refusal is not libsinsp's, each with both;
/// and those whose tree has an error where libsinsp accepts them, or none
/// where it refuses them, but for what the grammar reads as trivia: an empty
/// or blank text, a tuning's fragment, and the vertical tab and the form
/// feed, where libsinsp's cursor stops.
fn disagreements(texts: &[String]) -> Vec<String> {
    texts
        .iter()
        .filter_map(|text| {
            let (tree, libs) = (debug_refusal(text), libsinsp(text));
            if tree != libs {
                return Some(format!("{text:?}\n  tree: {tree:?}\n  libs: {libs:?}"));
            }
            let trivia = text.trim().is_empty()
                || is_fragment(text)
                || text.bytes().any(|b| matches!(b, 11 | 12));
            (!trivia && tree_has_error(text) != libs.is_some())
                .then(|| format!("{text:?}: the tree's error is not libsinsp's verdict"))
        })
        .collect()
}

/// `check` over `texts` on four threads.
fn in_parallel(texts: &[String], check: fn(&[String]) -> Vec<String>) -> Vec<String> {
    let chunk = texts.len().div_ceil(4).max(1);
    std::thread::scope(|s| {
        let runs: Vec<_> = texts.chunks(chunk).map(|c| s.spawn(|| check(c))).collect();
        runs.into_iter()
            // A worker that panicked fails the test.
            .flat_map(|r| r.join().unwrap())
            .collect()
    })
}

fn assert_none(wrong: &[String]) {
    assert!(
        wrong.is_empty(),
        "{} texts:\n{}",
        wrong.len(),
        wrong[..wrong.len().min(10)].join("\n")
    );
}

#[test]
fn the_tree_refuses_as_libsinsp_refuses() {
    let texts = all_texts();
    assert!(texts.len() > 800_000, "{}", texts.len());
    assert_none(&in_parallel(&texts, disagreements));
}

/// libsinsp fails at 100 frames of its descent, which a level of
/// parentheses, `not(`, `or(`, `and(` and a transformer each take a
/// different number of; the first item of a list catches that failure.
#[test]
fn the_depth_limit_is_libsinsps() {
    let opens = [
        ("(", ")"),
        ("not(", ")"),
        ("not (", ")"),
        ("a or(", ")"),
        ("a and(", ")"),
        ("((", ") or b)"),
        ("not not (", ")"),
    ];
    let inners = [
        "a",
        "proc.name = x",
        "tolower(proc.name) = x",
        r#"proc.name in (a, "b")"#,
        r#"proc.name in ("\q")"#,
        "proc.pid > val(proc.ppid)",
        r#"join(",", (proc.name, tolower(fd.name))) = x"#,
        "proc.name = anyof (a)",
        "proc.name in tolower(fd.name)",
        "b64(proc.name) exists",
    ];
    let mut texts = Vec::new();
    for (open, close) in opens {
        for inner in inners {
            for depth in 10..40 {
                texts.push(format!(
                    "{}{inner}{}",
                    open.repeat(depth),
                    close.repeat(depth)
                ));
                texts.push(format!(
                    "{}{inner}{}",
                    open.repeat(depth),
                    close.repeat(depth - 1)
                ));
            }
        }
    }
    for depth in 30..110 {
        let calls = "tolower(".repeat(depth);
        let closes = ")".repeat(depth);
        texts.push(format!("{calls}proc.name{closes} = x"));
        texts.push(format!("proc.name = {calls}fd.name{closes}"));
        texts.push(format!("concat(({calls}proc.name{closes})) exists"));
    }
    assert!(
        texts
            .iter()
            .any(|t| libsinsp(t).is_some_and(|(m, _)| m.contains("depth")))
    );
    // The tree's own nesting limit is its own (`MAX_DEPTH`): the refusal
    // alone is libsinsp's.
    let wrong: Vec<String> = texts
        .iter()
        .filter(|text| debug_refusal(text) != libsinsp(text))
        .cloned()
        .collect();
    assert_none(&wrong);
}
