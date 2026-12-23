//! A hunt (profile `search`) on text nobody wrote on purpose: every prefix and suffix of the
//! fixtures, and random strings of a pipeline's pieces. Nothing panics, the tree holds every byte,
//! a hunt that does not parse gets exactly one finding, and an assist answers at every offset.
//! `adversarial.rs` holds a rule body's.

#![expect(
    clippy::string_slice,
    reason = "a test: the offsets are char boundaries, and a slice off one panics, a failed test"
)]

use opentide_highlight::{Profile, QueryEngine as _, Setting};
use opentide_s1ql::{Context, Engine, analyze_with, debug_roundtrip_as};

const PIECES: &[&str] = &[
    "a",
    "a.b",
    "total-min",
    "$a",
    "$",
    "'x'",
    "\"a[0]\"",
    "'",
    "r'x",
    "1",
    "7z",
    "*",
    "(",
    ")",
    ",",
    "=",
    "==",
    "=:cidr",
    "=:anycase",
    "+",
    "-",
    "->",
    ".len()",
    ".",
    ".b",
    ".\"k\"",
    "[*]",
    "[0]",
    "!",
    "not",
    "and",
    "or",
    "||",
    "|",
    "|",
    "|",
    "?",
    ":",
    "in",
    "in (",
    "contains",
    "null",
    "#h",
    "// c\n",
    "\n",
    "é",
    "filter",
    "where",
    "columns",
    "let",
    "group",
    "sort",
    "limit",
    "nolimit",
    "parse",
    "lookup",
    "dataset",
    "savelookup",
    "datasource",
    "join",
    "union",
    "transpose",
    "compare",
    "top",
    "head",
    "by",
    "from",
    "on",
    "with_totals",
    "desc",
    "left",
    "sql",
    "inner",
    "func(",
    "func(x) ->",
    "count(",
    "first(",
    "any(",
    "lower(",
];

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(self.0 >> 33).unwrap_or(0) % n
    }
}

#[track_caller]
fn holds(source: &str) {
    let (text, errors) = debug_roundtrip_as(source, true);
    assert!(text == source, "the tree lost bytes of {source:?}");
    let diagnostics = analyze_with(source, &Context::SEARCH).diagnostics;
    if errors > 0 {
        assert_eq!(diagnostics.len(), 1, "{source:?}: {diagnostics:?}");
        assert_eq!(diagnostics[0].code, "s1ql_parse_error", "{source:?}");
    } else {
        assert!(
            diagnostics.iter().all(|d| d.code != "s1ql_parse_error"),
            "{source:?}"
        );
    }
}

/// The assists at every offset of `source`, a character boundary or not.
fn assists(source: &str) {
    let setting = Setting {
        platform: "sentinel_one",
        profile: Profile::Search,
        stack: None,
    };
    for offset in 0..=source.len() + 1 {
        let _ = Engine.hover(source, offset, &setting);
        let _ = Engine.completions(source, offset, &setting);
        let _ = Engine.signature_help(source, offset, &setting);
    }
}

#[test]
fn every_prefix_and_suffix_of_the_fixtures() {
    let corpus = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../testdata/corpus/s1ql-search"
    );
    let mut seen = 0;
    for entry in std::fs::read_dir(corpus).expect("the corpus") {
        let text = std::fs::read_to_string(entry.expect("an entry").path()).expect("a fixture");
        let (_, query) = text.split_once('\n').expect("a tag line");
        for (at, _) in query.char_indices() {
            holds(&query[..at]);
            holds(&query[at..]);
        }
        assists(query);
        seen += 1;
    }
    assert!(seen > 60, "{seen}");
}

#[test]
fn random_pipelines() {
    let mut rng = Lcg(0x5eed_4106);
    for round in 0..30_000 {
        let n = 1 + rng.below(24);
        let pieces: Vec<&str> = (0..n).map(|_| PIECES[rng.below(PIECES.len())]).collect();
        // Most pieces are words, which run together without a space.
        let glue = if round % 4 == 0 { "" } else { " " };
        let source = pieces.join(glue);
        holds(&source);
        if round % 100 == 0 {
            assists(&source);
        }
    }
}
