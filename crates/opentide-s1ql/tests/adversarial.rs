//! The engine on text nobody wrote on purpose: every prefix and every suffix of the shared
//! queries, random strings of the language's pieces, and random bytes. Nothing panics, the tree
//! holds every byte, and a query that does not parse gets exactly one diagnostic.

#![expect(
    clippy::string_slice,
    reason = "a test: the offsets are char boundaries, and a slice off one panics, a failed test"
)]

use opentide_core::Severity;
use opentide_s1ql::{Context, analyze_with, debug_roundtrip};

#[path = "support/queries.rs"]
mod queries;

/// The pieces the random queries are made of: every token class, and the pieces that make
/// recovery work hardest (a quote that never closes, a lone backslash, a pipe).
const PIECES: &[&str] = &[
    "a",
    "a.b",
    "a.b-c.d",
    "src.process.name",
    "event.type",
    "x\\ y",
    "1",
    "1.5",
    "1_000",
    "7z",
    "'x'",
    "\"y\"",
    "'",
    "\"",
    "\"\"\"",
    "\"\"\"z\"\"\"",
    "r'",
    "r'\\d'",
    "$\"",
    "$\"\\d\"",
    "\\",
    "`",
    "`q`",
    "#h",
    "#",
    "*",
    "[",
    "]",
    "[*]",
    "[0]",
    "['k']",
    "(",
    ")",
    ",",
    "and",
    "AND",
    "or",
    "&&",
    "||",
    "|",
    "->",
    "not",
    "!",
    "!=",
    "=",
    "==",
    "=:anycase",
    "<",
    "<=",
    ">",
    ">=",
    "+",
    "-",
    "/",
    "%",
    "?",
    ":",
    "in",
    "in:anycase",
    "contains",
    "contains:matchcase",
    "matches:anycase",
    "ContainsCIS",
    "In",
    "Contains",
    "any(",
    "all(",
    "lower(",
    "f(",
    ".len(",
    "true",
    "null",
    "// c\n",
    "\n",
    " ",
    "\t",
    "\u{feff}",
    "é",
    "\u{0}",
];

/// A tiny deterministic generator: a test needs no entropy source and a failure must repeat.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }

    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next()).unwrap_or(0) % n
    }
}

/// The text is the tree, the analysis runs, and a syntax error is one diagnostic and nothing else.
#[track_caller]
fn holds(source: &str) {
    let (text, errors) = debug_roundtrip(source);
    assert!(text == source, "the tree lost bytes of {source:?}");
    let diagnostics = analyze_with(source, &Context::RULE).diagnostics;
    if errors > 0 {
        assert_eq!(diagnostics.len(), 1, "{source:?}: {diagnostics:?}");
        assert_eq!(diagnostics[0].severity, Severity::Error, "{source:?}");
        assert!(
            diagnostics[0].code == "s1ql_parse_error" || diagnostics[0].code == "s1ql_pipe_in_rule",
            "{source:?}: {}",
            diagnostics[0].code
        );
    }
    let _ = analyze_with(source, &Context::SUB_QUERY);
}

#[test]
fn every_prefix_and_suffix_of_the_shared_queries() {
    for query in queries::VALID.iter().chain(queries::BROKEN) {
        for (at, _) in query.char_indices().chain([(query.len(), ' ')]) {
            holds(&query[..at]);
            holds(&query[at..]);
        }
    }
}

#[test]
fn random_strings_of_the_languages_pieces() {
    let mut rng = Lcg(0x5eed_5eed_1234_5678);
    for _ in 0..20_000 {
        let n = 1 + rng.below(24);
        let source: String = (0..n).map(|_| PIECES[rng.below(PIECES.len())]).collect();
        holds(&source);
        // The same pieces with a space between them, which the glued form cannot reach.
        let spaced = (0..n)
            .map(|_| PIECES[rng.below(PIECES.len())])
            .collect::<Vec<_>>()
            .join(" ");
        holds(&spaced);
    }
}

#[test]
fn random_characters() {
    let mut rng = Lcg(42);
    let alphabet: Vec<char> = "ab.-_:#\\'\"`$|&!=<>+*/%?,()[] \n\t\u{feff}é0r1"
        .chars()
        .collect();
    for _ in 0..20_000 {
        let n = rng.below(40);
        let source: String = (0..n)
            .map(|_| alphabet[rng.below(alphabet.len())])
            .collect();
        holds(&source);
    }
}

#[test]
fn the_pieces_are_each_one_diagnostic_at_most_alone_and_repeated() {
    for piece in PIECES {
        holds(piece);
        holds(&piece.repeat(50));
        holds(&format!("a = {piece}"));
        holds(&format!("a = 1 {piece} b = 2"));
    }
}
