//! The tree's verdict against libsinsp's: whether a text is refused. Over
//! libs' parser and compiler tests, the corpus and the public Falco rules,
//! each text with every prefix and every one-character deletion and
//! insertion, the texts the two disagree on fall into the classes below. The
//! list is a ratchet: a class is deleted from it when the grammar learns it
//! (#1612), and a text in a class not listed fails the test, so the
//! disagreement can only shrink. When it is empty, `parser.rs`'s verdict is
//! the tree's.

mod common;

use common::all_texts;
use opentide_falco::{parser::parse, tree_has_error};
use std::collections::BTreeMap;

/// libsinsp refuses, the tree accepts: libsinsp's first message, its quoted
/// parts left out.
const TREE_ACCEPTS: &[&str] = &[
    "expected a '_' token",
    "expected a number value or a field with a valid transformer: '_', '_', '_', '_', '_', '_', '_', '_', '_'",
    "expected a valid check operator",
    "expected a valid field argument: a quoted string or a bare string",
    "invalid \\\" escape in '_'",
    "invalid \\'_'",
    "unexpected token after '_', expecting '_', '_'",
    "unsupported string escape sequence",
];

/// libsinsp accepts, the tree refuses.
const TREE_REFUSES: &[&str] = &[
    "a trailing `not`",
    "an operator libsinsp lexes as a prefix of a longer word",
    "other",
];

fn message_class(message: &str) -> String {
    let message = message.split(": \\").next().unwrap_or(message);
    let message = message.split(": one of").next().unwrap_or(message);
    let mut out = String::new();
    let mut quoted = false;
    for c in message.chars() {
        if c == '\'' {
            quoted = !quoted;
            if quoted {
                out.push_str("'_'");
            }
        } else if !quoted {
            out.push(c);
        }
    }
    out
}

fn refuses_class(text: &str) -> &'static str {
    let trimmed = text.trim_end();
    if trimmed == "not" || trimmed.ends_with(" not") || trimmed.ends_with("\nnot") {
        return "a trailing `not`";
    }
    let prefixed = text.split_ascii_whitespace().any(|w| {
        ["exists", "intersects", "pmatch", "in"]
            .iter()
            .any(|op| w.len() > op.len() && w.starts_with(op))
    });
    if prefixed {
        "an operator libsinsp lexes as a prefix of a longer word"
    } else {
        "other"
    }
}

type Disagreements = BTreeMap<String, Vec<String>>;

fn classify(texts: &[String]) -> (Disagreements, Disagreements) {
    let (mut accepts, mut refuses) = (Disagreements::new(), Disagreements::new());
    for text in texts {
        // An empty condition and a tuning's fragment are decided before the
        // parser (`check.rs`).
        let head = text.trim_start();
        if head.is_empty() || head.starts_with("and") || head.starts_with("or") {
            continue;
        }
        match (parse(text), tree_has_error(text)) {
            (Err(e), false) => accepts
                .entry(message_class(&e.message))
                .or_default()
                .push(text.clone()),
            (Ok(_), true) => refuses
                .entry(refuses_class(text).to_owned())
                .or_default()
                .push(text.clone()),
            _ => {}
        }
    }
    (accepts, refuses)
}

#[test]
fn the_tree_disagrees_with_libsinsp_in_known_classes_only() {
    let texts = all_texts();
    assert!(texts.len() > 500_000, "{}", texts.len());
    let chunk = texts.len().div_ceil(4);
    let parts: Vec<_> = std::thread::scope(|s| {
        let runs: Vec<_> = texts
            .chunks(chunk)
            .map(|c| s.spawn(|| classify(c)))
            .collect();
        runs.into_iter()
            .map(|r| r.join().unwrap_or_default())
            .collect()
    });
    let (mut accepts, mut refuses) = (Disagreements::new(), Disagreements::new());
    for (a, r) in parts {
        for (class, mut texts) in a {
            accepts.entry(class).or_default().append(&mut texts);
        }
        for (class, mut texts) in r {
            refuses.entry(class).or_default().append(&mut texts);
        }
    }
    for (found, known, what) in [
        (&accepts, TREE_ACCEPTS, "the tree accepts, libsinsp refuses"),
        (&refuses, TREE_REFUSES, "the tree refuses, libsinsp accepts"),
    ] {
        let seen: Vec<&str> = found.keys().map(String::as_str).collect();
        let unknown: Vec<_> = seen.iter().filter(|c| !known.contains(c)).collect();
        assert!(
            unknown.is_empty(),
            "{what}: new classes {unknown:?}, e.g. {:?}",
            unknown
                .iter()
                .map(|c| &found[**c][..found[**c].len().min(3)])
                .collect::<Vec<_>>()
        );
        let stale: Vec<_> = known.iter().filter(|c| !seen.contains(c)).collect();
        assert!(
            stale.is_empty(),
            "{what}: classes that no longer occur, delete them: {stale:?}"
        );
    }
}
