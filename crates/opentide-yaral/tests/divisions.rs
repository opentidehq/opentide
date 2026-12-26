//! Whether a `/` after an operand is a division or opens a regular expression.

use opentide_yaral::SyntaxKind;
use opentide_yaral::lexer::lex;

/// How many divisions `source` lexes, and the texts of its regular expressions.
fn slashes(source: &str) -> (usize, Vec<&str>) {
    let mut divisions = 0;
    let mut regexes = Vec::new();
    for lexeme in lex(source) {
        match SyntaxKind::from_raw(lexeme.kind) {
            SyntaxKind::SLASH => divisions += 1,
            SyntaxKind::REGEX_LIT => regexes.push(
                source
                    .get(usize::from(lexeme.range.start())..usize::from(lexeme.range.end()))
                    .unwrap_or(""),
            ),
            _ => {}
        }
    }
    (divisions, regexes)
}

/// `in`, `and` or `or` after the second `/` of a line starts a comparison, but
/// not a longer word that begins with one.
#[test]
fn a_word_that_only_begins_like_a_comparison_leaves_two_divisions() {
    for word in ["in_x", "and_x", "or_x", "inx"] {
        let source = format!("$x = $a / 2 / {word}");
        assert_eq!(slashes(&source), (2, vec![]), "{source}");
    }
    let source = "$x = $a / 2 / in $b";
    assert_eq!(slashes(source), (0, vec!["/ 2 /"]), "{source}");
}

/// A divisor and what follows it, up to the `/` that opens a regular expression
/// after `=`, stays a division: whether the divisor starts with a blank, a
/// digit, a variable or a parenthesis.
#[test]
fn a_division_before_a_later_regex_is_not_read_as_one() {
    for divisor in [" 1024", "1024", "$e.m", "($e.m)"] {
        let source = format!("$e.n /{divisor} > 10 and $e.url = / > y/");
        assert_eq!(slashes(&source), (1, vec!["/ > y/"]), "{source}");
    }
}
