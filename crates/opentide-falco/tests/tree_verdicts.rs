//! The tree's verdict is libsinsp's (#1612): the parse of a text records
//! libsinsp's refusal, its message and its cursor byte for byte, exactly
//! where libsinsp's parser refuses it. Held to the port of that parser over
//! libs' parser and compiler tests, the corpus and the public Falco rules,
//! each text with every prefix and every one-character deletion and insertion
//! (more than 800,000 texts), and over nesting around libsinsp's depth
//! limit, until the port was deleted: what they agreed on is recorded, a
//! digest per source of texts (`common::digest`). A tuning's fragment is
//! judged as `check.rs` judges it: after the tuned rule's condition. The
//! tree's own errors, which place the broken pieces for the editor, are there
//! exactly when libsinsp refuses but for what the grammar reads as trivia.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{digest, texts_by_source};
use opentide_falco::{debug_refusal, tree_has_error};

/// Whether `check.rs` reads `text` as a tuning's fragment (`leading_bool_op`):
/// `and` or `or` first, then a blank or a `(`.
fn is_fragment(text: &str) -> bool {
    let head = text.trim_start_matches(|c: char| c.is_whitespace() || c == '\u{8}');
    ["and", "or"].iter().any(|kw| {
        head.strip_prefix(kw)
            .is_some_and(|rest| rest.starts_with([' ', '\t', '\u{8}', '\n', '\r', '(']))
    })
}

/// Each text's refusal, a line each; and the texts whose tree has an error
/// where libsinsp accepts them, or none where it refuses them, but for what
/// the grammar reads as trivia: an empty or blank text, a tuning's fragment,
/// and the vertical tab and the form feed, where libsinsp's cursor stops.
fn read(texts: &[String]) -> (Vec<String>, Vec<String>) {
    let mut lines = Vec::with_capacity(texts.len());
    let mut wrong = Vec::new();
    for text in texts {
        let refusal = debug_refusal(text);
        let trivia = text.trim().is_empty()
            || is_fragment(text)
            || text.bytes().any(|b| matches!(b, 11 | 12));
        if !trivia && tree_has_error(text) != refusal.is_some() {
            wrong.push(format!("{text:?}: {refusal:?}"));
        }
        lines.push(format!("{refusal:?}"));
    }
    (lines, wrong)
}

/// [`read`] over `texts` on four threads, the lines in order.
fn read_in_parallel(texts: &[String]) -> (Vec<String>, Vec<String>) {
    let chunk = texts.len().div_ceil(4).max(1);
    let parts: Vec<(Vec<String>, Vec<String>)> = std::thread::scope(|s| {
        let runs: Vec<_> = texts.chunks(chunk).map(|c| s.spawn(|| read(c))).collect();
        runs.into_iter()
            // A worker that panicked fails the test.
            .map(|r| r.join().unwrap())
            .collect()
    });
    let mut out = (Vec::new(), Vec::new());
    for (lines, wrong) in parts {
        out.0.extend(lines);
        out.1.extend(wrong);
    }
    out
}

#[test]
fn the_tree_refuses_as_libsinsp_refuses() {
    let mut total = 0;
    for (source, texts) in texts_by_source() {
        total += texts.len();
        let (lines, wrong) = read_in_parallel(&texts);
        assert!(
            wrong.is_empty(),
            "{} texts:\n{}",
            wrong.len(),
            wrong[..wrong.len().min(10)].join("\n")
        );
        insta::assert_snapshot!(format!("refusals_{source}"), digest(lines));
    }
    assert!(total > 800_000, "{total}");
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
        "proc.name in ()",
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
    let refusals: Vec<Option<(String, usize)>> = texts.iter().map(|t| debug_refusal(t)).collect();
    assert!(
        refusals
            .iter()
            .flatten()
            .any(|(m, _)| m == "exceeded max depth limit of 100")
    );
    // The tree's own nesting limit is its own (`MAX_DEPTH`): the refusal
    // alone is libsinsp's.
    insta::assert_snapshot!(
        "refusals_nesting",
        digest(refusals.iter().map(|r| format!("{r:?}")))
    );
}
