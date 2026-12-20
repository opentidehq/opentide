//! The lexer over every fixture of the Sigma corpus and a set of hand-made documents: its
//! lexemes tile the text, and a valid fixture has no error token. The million-character tokens on
//! a 1 MB stack are `parser_depth.rs`'s.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_sigma::{SyntaxKind as K, debug_lex};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../testdata");

/// `(name, document)` of each corpus fixture: its first line is its `prod:` tag, a comment.
fn fixtures() -> Vec<(String, String)> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(format!("{ROOT}/corpus/sigma")).expect("the corpus") {
        let path = entry.expect("an entry").path();
        let text = std::fs::read_to_string(&path).expect("a file");
        out.push((path.display().to_string(), text));
    }
    out.sort();
    out
}

/// Asserts that the lexemes of `source` tile it: each starts where the last ended, and together
/// they are its text. The number of error tokens.
fn tiles(source: &str, what: &str) -> usize {
    let lexemes = debug_lex(source);
    let mut at = 0;
    let mut errors = 0;
    for (kind, range) in &lexemes {
        assert_eq!(range.start, at, "{what}: a gap or an overlap at byte {at}");
        assert!(
            range.end > range.start,
            "{what}: an empty lexeme at byte {at}"
        );
        at = range.end;
        if *kind == K::ERROR_TOKEN {
            errors += 1;
        }
    }
    assert_eq!(at, source.len(), "{what}: the lexemes stop at byte {at}");
    errors
}

#[test]
fn lexemes_tile_every_fixture_and_a_valid_one_has_no_error_token() {
    let fixtures = fixtures();
    assert!(fixtures.len() >= 50, "found {} fixtures", fixtures.len());
    for (name, text) in fixtures {
        let errors = tiles(&text, &name);
        assert!(
            name.contains("__invalid") || errors == 0,
            "{name}: {errors} error tokens"
        );
    }
}

#[test]
fn lexemes_tile_awkward_documents() {
    for source in [
        "",
        "\n",
        "\u{feff}title: a\n",
        "title: a\r\nlevel: low\r\n",
        "title: a\r\n\r\n",
        "a: 'it''s'\nb: \"say \\\"hi\\\"\"\n",
        "a: 'C:\\'\nb: c\n",
        "a: |\n  x\n\n  y\n\nb: >-\n  z\n",
        "a: |2\n    x\n",
        "- a\n-\n  - b\n",
        "{a: [1, {b: c}], d}\n",
        "a: &x [1]\nb: *x\n",
        "a: !!str 1\n",
        "%YAML 1.2\n---\na: 1\n...\n",
        "a: 'unclosed\nb: c",
        "\tindented: a\n",
        "a:\n\t- b\n",
        "a: é\u{a0}x\n",
        "# only a comment",
        "a: b # trailing\n",
        "a: b#not a comment\n",
        "key with spaces: and value\n",
        "a: plain\n  continued\n   more\nb: c\n",
        "'|re': x\n\"a|b\": y\n",
    ] {
        tiles(source, &format!("{source:?}"));
    }
}

#[test]
fn the_first_lexing_leaves_scalars_whole() {
    // The lexer reads YAML only: a field key and a condition are one scalar until the parser
    // knows where it stands (it cuts them in a second pass).
    let lexemes = debug_lex("a|contains: b\ncondition: x and not y\n");
    let kinds: Vec<K> = lexemes.iter().map(|(k, _)| *k).collect();
    assert!(kinds.contains(&K::PLAIN));
    for kind in [
        K::PIPE,
        K::MODIFIER,
        K::AND_KW,
        K::NOT_KW,
        K::NAME,
        K::FIELD_NAME,
    ] {
        assert!(!kinds.contains(&kind), "{kind:?} before the second pass");
    }
}

#[test]
fn a_tab_in_the_indentation_is_an_error_token() {
    let lexemes = debug_lex("a:\n\tb: 1\n");
    assert!(lexemes.iter().any(|(k, _)| *k == K::ERROR_TOKEN));
    let lexemes = debug_lex("a: 1\t# tab before a comment\n");
    assert!(lexemes.iter().all(|(k, _)| *k != K::ERROR_TOKEN));
}

#[test]
fn quotes_follow_yaml() {
    let one = |source: &str, kind: K| {
        let lexemes = debug_lex(source);
        let scalars: Vec<_> = lexemes.iter().filter(|(k, _)| *k == kind).collect();
        assert_eq!(scalars.len(), 1, "{source:?}: {lexemes:?}");
    };
    // A single-quoted string has no backslash escape; only `''` is one.
    one("a: 'C:\\'\n", K::SQUOTED);
    one("a: 'it''s'\n", K::SQUOTED);
    // A double-quoted one has.
    one("a: \"x\\\"y\"\n", K::DQUOTED);
    one("a: 'open\n", K::UNCLOSED_QUOTED);
    one("a: \"open\\\"\n", K::UNCLOSED_QUOTED);
}
