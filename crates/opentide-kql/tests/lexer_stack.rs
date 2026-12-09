//! A logos regex with a repeated group over alternatives can make the
//! generated code recurse once per repetition: a long enough token aborts
//! the process on a small stack. Every token shape with such a group is
//! lexed here at a million repeats on a 1 MB stack, and an unclosed string
//! must stay linear (it takes the rest of the input as one error token).
//! The work bound itself is proved: every scan past a match adds what it
//! reads to a ghost count, at most four reads a byte over a whole source
//! (`lex_reads_linear` in `src/lexer.rs`, #2711); the tests here are the
//! counter-free cross-check on hostile text.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_kql::inspect::lex_spans;

/// Lexes `source` on a 1 MB stack thread; the process aborts on an overflow.
fn lex_on_small_stack(source: String) -> Vec<(usize, usize, bool)> {
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || lex_spans(&source))
        .expect("spawn")
        .join()
        .expect("the lexer panicked")
}

const N: usize = 1_000_000;

#[test]
fn long_tokens_do_not_recurse_per_repetition() {
    let cases: Vec<(&str, String)> = vec![
        ("double-quoted", format!("\"{}\"", "a".repeat(N))),
        ("double-quoted escapes", format!("\"{}\"", "\\\"".repeat(N))),
        ("single-quoted", format!("'{}'", "a".repeat(N))),
        ("single-quoted escapes", format!("'{}'", "\\'".repeat(N))),
        ("verbatim", format!("@\"{}\"", "a".repeat(N))),
        ("verbatim doubled", format!("@\"{}\"", "\"\"".repeat(N))),
        ("verbatim single", format!("@'{}'", "''".repeat(N))),
        ("backtick fence", format!("```{}```", "`a".repeat(N))),
        ("tilde fence", format!("~~~{}~~~", "~a".repeat(N))),
        ("quoted ident", format!("['{}']", "a".repeat(N))),
        (
            "quoted ident escapes",
            format!("[\"{}\"]", "\\\"".repeat(N)),
        ),
        ("word", "a".repeat(N)),
        ("hint", format!("hint.{}", "a".repeat(N))),
        ("number", "1".repeat(N)),
        ("timespan", format!("{}m", "1".repeat(N))),
        ("typed literal", format!("datetime({})", "1".repeat(N))),
        ("comment", format!("//{}", "a".repeat(N))),
        ("white space", " ".repeat(N)),
        ("bang word", format!("!{}", "a".repeat(N))),
        ("unclosed string", format!("\"{}", "a".repeat(N))),
        // The review's probes (#1314): an escape, a doubled quote and a
        // near-fence repeated inside each form of string and quoted name.
        ("double-quoted \\a", format!("\"{}\"", "\\a".repeat(N))),
        ("single-quoted \\a", format!("'{}'", "\\a".repeat(N))),
        ("verbatim \"\"", format!("@\"{}\"", "\"\"".repeat(N))),
        ("verbatim ''", format!("@'{}'", "''".repeat(N))),
        ("backtick `a", format!("```{}```", "`a".repeat(N))),
        ("tilde ~~a", format!("~~~{}~~~", "~~a".repeat(N))),
        ("quoted name ['\\a']", format!("['{}']", "\\a".repeat(N))),
        (
            "quoted name [\"\\a\"]",
            format!("[\"{}\"]", "\\a".repeat(N)),
        ),
        ("unclosed escapes", format!("\"{}", "\\\"".repeat(N))),
        ("unclosed fences", "`` ".repeat(N)),
    ];
    for (name, source) in cases {
        let len = source.len();
        let started = std::time::Instant::now();
        let spans = lex_on_small_stack(source);
        // Linear: a scan per broken string, not one per character after it.
        assert!(
            started.elapsed().as_secs() < 10,
            "{name}: {:?}",
            started.elapsed()
        );
        let end = spans.last().map_or(0, |s| s.1);
        assert_eq!(end, len, "{name}: lexemes tile the source");
    }
}

/// Lexes `source` and checks the lexemes tile it within a time no linear
/// lexer comes near (the work is proved linear, #2711: this is the
/// cross-check, an absolute bound with a wide margin, not a ratio, #1694).
fn lexes_in_linear_time(name: &str, source: String) -> Vec<(usize, usize, bool)> {
    let len = source.len();
    let started = std::time::Instant::now();
    let spans = lex_on_small_stack(source);
    assert!(
        started.elapsed().as_secs() < 10,
        "{name}: {:?} for {len} bytes: a scan per token",
        started.elapsed()
    );
    assert_eq!(
        spans.last().map_or(0, |s| s.1),
        len,
        "{name}: lexemes tile the source"
    );
    spans
}

/// Found by review (#1314): an unclosed typed literal scanned to the end of
/// its line at every `datetime(`, so 20,000 of them on one line (220 KB)
/// took 22.8 s. Each line is scanned once now (the memo of `typed_scan`,
/// whose reads are proved linear, #2711); 80,000 of them on one line would
/// take minutes scanned once each.
#[test]
fn unclosed_typed_literals_are_linear() {
    let n = 80_000;
    let spans = lexes_in_linear_time("one line", "datetime(a ".repeat(n));
    // `datetime`, `(`, `a`, ` ` each time: none is a literal.
    assert_eq!(spans.len(), 4 * n);
    let lines = "datetime(a datetime(b\n".repeat(n / 2);
    lexes_in_linear_time("two a line", lines);
    // A closed one on a later line is still a literal.
    let spans = lexes_in_linear_time(
        "closed after",
        format!("{}\ndatetime(2024-01-01)", "datetime(a ".repeat(n)),
    );
    assert_eq!(
        spans.last().map(|s| s.1 - s.0),
        Some("datetime(2024-01-01)".len())
    );
}

/// Found by review (#2639): a character no token takes (`#`) restarted logos
/// with fresh `extras`, so the memo of unclosed typed literals was dropped at
/// every such character, and `datetime(a #` repeated on one line read the
/// rest of the line once per literal. The memo now outlives the restart.
#[test]
fn an_error_token_keeps_the_typed_literal_memo() {
    lexes_in_linear_time("error tokens", "datetime(a #".repeat(80_000));
}

/// Each scan past a match, and the fix-ups after, on text built to make a
/// rescanning lexer quadratic: an opener repeated with no closer, a probe
/// that fails at the end, a near-keyword that falls back to a shorter token.
#[test]
fn hostile_repeats_lex_in_linear_time() {
    let n = 100_000;
    let cases: Vec<(&str, String)> = vec![
        ("verbatim openers", "@'a'' ".repeat(n)),
        ("verbatim doubled", format!("@\"{}", "\"\"a".repeat(n))),
        ("fence openers", "```a`` ".repeat(n)),
        ("escaped line ends", "'a\\\n".repeat(n)),
        ("white space then not", "\u{3000}\u{2000}x".repeat(n)),
        ("near white space", "\u{2000}\u{2010}".repeat(n)),
        ("bracketed strings", "[\"a b\" ".repeat(n)),
        ("bracketed names", "['a']".repeat(n)),
        ("split words", "x = a-b-project-away ".repeat(n)),
        ("near hyphen keywords", "graph-mark-component ".repeat(n)),
        ("near timespans", "1.5millisecon ".repeat(n)),
        ("near exponents", "1.5e+ ".repeat(n)),
        ("typed literals", "int(1) long(".repeat(n)),
    ];
    for (name, source) in cases {
        lexes_in_linear_time(name, source);
    }
}
