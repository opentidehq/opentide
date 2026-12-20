//! The parser over every fixture of the Sigma corpus: the tree holds every byte, no toolkit guard
//! fires on these small inputs (an error is the grammar's), a valid fixture parses without an
//! error and has a node of the production it names, and an invalid one is rejected, in the
//! production it names where that production has errors of its own. The corpus gate of
//! `opentide-analysis` reads the same fixtures.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::collections::BTreeSet;

use opentide_parse::ErrorKind;
use opentide_sigma::{
    debug_error_kinds, debug_errors, debug_kinds, debug_node_kinds, debug_roundtrip,
};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../testdata");

/// Productions whose invalid fixture is rejected by the enclosing production, because the node
/// itself has no error of its own: a scalar or a key is whatever its token is, and the block
/// that finds a line it cannot place wraps it in an error, not in the node.
const UNLOCATED: &[(&str, &str)] = &[
    (
        "block_scalar",
        "a body line less indented than its header is the mapping's error",
    ),
    (
        "field_key",
        "an unclosed quote in a key is the scalar's, the key is then no field key",
    ),
    ("key", "an explicit key (`? `) is the document's error"),
    ("name_ref", "two names in a row are the condition's error"),
    (
        "scalar",
        "an unusable character is an error node of its mapping",
    ),
    (
        "sequence_entry",
        "a line the entry cannot hold is the sequence's error",
    ),
];

struct Fixture {
    name: String,
    production: String,
    valid: bool,
    body: String,
}

/// The corpus fixtures: the first line is the `prod:` tag.
fn fixtures() -> Vec<Fixture> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(format!("{ROOT}/corpus/sigma")).expect("the corpus") {
        let path = entry.expect("an entry").path();
        let text = std::fs::read_to_string(&path).expect("a file");
        let (tag, body) = text.split_once('\n').expect("a tag line");
        let mut words = tag.split_whitespace();
        assert_eq!(words.next(), Some("#"), "{}", path.display());
        let production = words
            .next()
            .and_then(|w| w.strip_prefix("prod:"))
            .expect("a prod: tag")
            .to_owned();
        let valid = match words.next() {
            Some("valid") => true,
            Some("invalid") => false,
            other => panic!("{}: {other:?}", path.display()),
        };
        out.push(Fixture {
            name: path.display().to_string(),
            production,
            valid,
            body: body.to_owned(),
        });
    }
    out.sort_by(|a, b| a.name.cmp(&b.name));
    out
}

#[test]
fn the_tree_holds_every_byte_of_every_fixture() {
    let repairs = opentide_parse::repairs();
    for f in fixtures() {
        let (text, _) = debug_roundtrip(&f.body);
        assert_eq!(text, f.body, "{}", f.name);
    }
    assert_eq!(opentide_parse::repairs(), repairs, "a parse took a repair");
}

#[test]
fn no_guard_fires_on_the_corpus() {
    for f in fixtures() {
        let errors = debug_errors(&f.body);
        assert!(
            errors.iter().all(|e| e.kind == ErrorKind::Syntax),
            "{}: {errors:?}",
            f.name
        );
    }
}

#[test]
fn a_valid_fixture_parses_and_has_its_production() {
    for f in fixtures().iter().filter(|f| f.valid) {
        let (has_error, kinds) = debug_kinds(&f.body);
        assert!(!has_error, "{}: {:?}", f.name, debug_errors(&f.body));
        assert!(
            kinds.contains(&f.production),
            "{}: no `{}`",
            f.name,
            f.production
        );
    }
}

#[test]
fn an_invalid_fixture_is_rejected_where_it_says() {
    for f in fixtures().iter().filter(|f| !f.valid) {
        let within = debug_error_kinds(&f.body);
        assert!(!within.is_empty(), "{} is not rejected", f.name);
        let unlocated = UNLOCATED.iter().any(|(p, _)| *p == f.production);
        assert!(
            unlocated || within.iter().any(|w| w.contains(&f.production)),
            "{}: no error in `{}`: {within:?}",
            f.name,
            f.production
        );
    }
}

#[test]
fn every_production_has_a_valid_and_an_invalid_fixture() {
    let all = fixtures();
    for kind in debug_node_kinds() {
        for valid in [true, false] {
            assert!(
                all.iter().any(|f| f.production == kind && f.valid == valid),
                "no {} fixture for `{kind}`",
                if valid { "valid" } else { "invalid" }
            );
        }
    }
    let known: BTreeSet<String> = debug_node_kinds().into_iter().collect();
    for f in &all {
        assert!(
            known.contains(&f.production),
            "{}: an unknown production",
            f.name
        );
    }
}
