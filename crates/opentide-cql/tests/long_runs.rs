//! The lexer on one huge token and on huge runs of unterminated openers: no stack overflow (a
//! logos `#[regex]` with a repeated group of alternatives recurses once per repetition and
//! aborts the process), and no quadratic rescanning. Every case runs on a 1 MB stack, in a
//! debug build, with a time budget.

use opentide_cql::{lexer, syntax};

use std::time::{Duration, Instant};
use syntax::SyntaxKind as K;

const N: usize = 1_000_000;

/// Lexes `source` on a 1 MB stack and checks the lexemes tile it.
fn lex_on_small_stack(name: &'static str, source: String) -> Vec<K> {
    let started = Instant::now();
    let kinds = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            let lexemes = lexer::lex(&source);
            let tiled: usize = lexemes
                .iter()
                .map(|l| usize::from(l.range.end()) - usize::from(l.range.start()))
                .sum();
            assert_eq!(tiled, source.len(), "{name}: the lexemes tile the source");
            lexemes.iter().map(|l| K::from_raw(l.kind)).collect()
        })
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .join()
        .unwrap_or_else(|_| panic!("{name}: the lexer panicked or overflowed"));
    assert!(
        started.elapsed() < Duration::from_secs(20),
        "{name}: took {:?}",
        started.elapsed()
    );
    kinds
}

#[test]
fn one_token_of_a_million_characters() {
    let one = |name, source: String, kind: K| {
        let kinds = lex_on_small_stack(name, source);
        assert!(kinds.contains(&kind), "{name}: {kinds:?}");
    };
    one("word", "a".repeat(N), K::WORD);
    one("word with indexes", "a[0]".repeat(N / 4), K::WORD);
    one("word of escapes", "\\".repeat(N), K::WORD);
    one("tag", format!("#{}", "a".repeat(N)), K::TAG_TOKEN);
    one("pattern", "*".repeat(N), K::PATTERN);
    one("pattern with colons", "a:".repeat(N / 2), K::PATTERN);
    one("string", format!("\"{}\"", "a".repeat(N)), K::STRING_TOKEN);
    one(
        "string of escapes",
        format!("\"{}\"", "\\\"".repeat(N / 2)),
        K::STRING_TOKEN,
    );
    one(
        "regex",
        format!("/{}/i", "a".repeat(N)),
        K::REGEX_PATTERN_TOKEN,
    );
    one(
        "regex of classes",
        format!("/{}/", "[a]".repeat(N / 3)),
        K::REGEX_PATTERN_TOKEN,
    );
    one(
        "regex of escapes",
        format!("/{}/", "\\/".repeat(N / 2)),
        K::REGEX_PATTERN_TOKEN,
    );
    one(
        "line comment",
        format!("//{}", "a".repeat(N)),
        K::LINE_COMMENT,
    );
    one(
        "block comment",
        format!("/*{}*/", "a".repeat(N)),
        K::BLOCK_COMMENT,
    );
    one(
        "number",
        format!("x < 1.{}", "1".repeat(N)),
        K::NUMBER_TOKEN,
    );
    one(
        "expression pattern",
        format!("x := {}", "*".repeat(N)),
        K::PATTERN,
    );
    one("whitespace", " ".repeat(N), K::WHITESPACE);
}

#[test]
fn a_million_openers_that_never_close() {
    for (name, source) in [
        ("block comments", "/*".repeat(N / 2)),
        ("strings", "\"\\".repeat(N / 2)),
        ("strings in a row", "\"a ".repeat(N / 3)),
        ("regex classes", format!("/{}", "[".repeat(N))),
        ("regexes with classes", "/[a".repeat(N / 3)),
        ("brackets", "(".repeat(N)),
        ("braces and parameters", "?{".repeat(N / 2)),
        ("saved queries", "$a(".repeat(N / 3)),
        ("calls", "f(".repeat(N / 2)),
        ("assignments", "x:=".repeat(N / 3)),
        ("pipes", "|".repeat(N)),
    ] {
        lex_on_small_stack(name, source);
    }
}

/// The scans that look past their token (#1231, #2711), on sources made to
/// rescan: a run of characters above U+FFFF, colon segments after `:=`, the
/// blanks after a word that could be an assignment's field, a `[` no `]`
/// closes after a word or a regex's flags, a regex class whose `]` first is a
/// member, a saved query's name that a comment outruns. The work bound is
/// proved (`lexer::WORK_C`); these check it holds of the code that runs.
#[test]
fn sources_made_to_rescan() {
    let n = N / 4;
    for (name, source) in [
        ("characters above U+FFFF", "\u{1F600}".repeat(n)),
        ("Latin-1 then above U+FFFF", "\u{e9}\u{1F600}".repeat(n / 2)),
        ("a word of them", "a\u{1F600}".repeat(n / 2)),
        ("them and blanks", "\u{1F600} ".repeat(n / 2)),
        ("filters on them", "x=\u{1F600} | ".repeat(n / 8)),
        ("words", "a ".repeat(n)),
        ("filters", "a=b | ".repeat(n / 6)),
        ("tags", "#t=a* ".repeat(n / 6)),
        ("calls", "f(x) ".repeat(n / 5)),
        (
            "colons after an assignment",
            format!("x := {}", "a:".repeat(n)),
        ),
        (
            "colons in a call",
            format!("x := f({}", "a:b:".repeat(n / 4)),
        ),
        (
            "wide colons",
            format!("x := {}", "\u{1F600}:".repeat(n / 4)),
        ),
        ("blanks after a field", format!("x := a{}", " ".repeat(n))),
        ("fields and blanks", "a     ".repeat(n / 6)),
        ("indexes no `]` closes", "a[1".repeat(n / 3)),
        ("long indexes no `]` closes", format!("a[{}", "1".repeat(n))),
        (
            "indexes after a call",
            format!("x := f({}", "a[12".repeat(n / 4)),
        ),
        ("regex flags and indexes", "/x/ab[0]".repeat(n / 8)),
        ("regex flags and open indexes", "/x/ab[1".repeat(n / 7)),
        (
            "regex flags before a word",
            format!("/x/a{}", "1".repeat(n)),
        ),
        (
            "regex flags before blanks",
            format!("/x/a{}", " ".repeat(n)),
        ),
        (
            "classes with a `]` first",
            format!("/{}", "[]a".repeat(n / 3)),
        ),
        (
            "classes with a `]` first, then open",
            "/[]a[b".repeat(n / 6),
        ),
        ("saved queries outrun by comments", "$//x\n".repeat(n / 5)),
        (
            "saved queries outrun by block comments",
            "$/*x*/".repeat(n / 6),
        ),
    ] {
        lex_on_small_stack(name, source);
    }
}
