//! A comment whose closing run of backticks is against a macro's opening one
//! (#2828): the lexer ends a comment after its whole closing run, and the text
//! scanners of the lints ended it after the first three backticks, so the two
//! disagreed on where the macro began. A comment is trivia: gluing one to a
//! query never changes its findings, the macro case of #2803's
//! `comment_trivia.rs` included.

use opentide_spl::analyze;

fn codes(source: &str) -> Vec<String> {
    let mut codes: Vec<String> = analyze(source)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect();
    codes.sort();
    codes
}

/// Where a closing run of four or more is glued to a macro, the lints see what the lexer
/// sees: `m` is a word after the comment, so the indexed constraint a macro would give
/// (which silences `spl_wildcard`) is not assumed.
#[test]
fn the_lints_do_not_read_a_macro_out_of_a_comments_closing_run() {
    let wild = "*foo*";
    let with_macro = format!("```note``` `m` {wild}");
    let glued = format!("```note````m {wild}");
    assert!(
        !codes(&with_macro).contains(&"spl_wildcard".to_owned()),
        "a macro narrows the read: {:?}",
        codes(&with_macro)
    );
    assert!(
        codes(&glued).contains(&"spl_wildcard".to_owned()),
        "no macro here, so the wildcard is a finding: {:?}",
        codes(&glued)
    );
}

/// A comment's closing run takes in the backtick that would open a macro, whatever its
/// length: `{run}c{run}` + `` `m *foo* `` is the comment (closed by `run + 1` backticks), then
/// the words `m` and `*foo*`, the same as the comment closed by `run + 1` backticks and a blank
/// before them. The old scan ended the comment after three and read the next backtick as a
/// macro's, which hid `m *foo*` and its wildcard.
#[test]
fn a_comments_closing_run_never_leaks_into_the_next_term() {
    for run in 3..=8 {
        let tick = "`".repeat(run);
        for tail in ["m *foo*", "m index=a *foo*", "m user=* *foo*"] {
            let glued = format!("{tick}c{tick}`{tail}");
            let spaced = format!("{tick}c{tick}` {tail}");
            assert_eq!(codes(&glued), codes(&spaced), "{glued:?}");
        }
        // Not vacuous: the wildcard is a finding in both.
        let glued = format!("{tick}c{tick}`m *foo*");
        assert!(
            codes(&glued).contains(&"spl_wildcard".to_owned()),
            "{glued:?}"
        );
    }
}

/// A backtick that opens no comment and no macro is a stray character to the lexer (#2840): the
/// scanners hid text from it to the next backtick (a "macro" `` `a b` ``) or to the end of the
/// text (an unclosed comment), and read it as a macro's indexed constraint.
fn has(text: &str, code: &str) -> bool {
    codes(text).iter().any(|c| c == code)
}

/// A wildcard before stray backticks stays a finding; a pair that is no macro is no indexed
/// constraint, so a wildcard beside it is one too.
#[test]
fn stray_backticks_hide_nothing_and_narrow_nothing() {
    for text in [
        "*foo* ```",
        "*foo* `a b` x",
        "*foo* `g(` x",
        "*foo* `a-b`",
        "*foo* `` x",
    ] {
        assert!(has(text, "spl_wildcard"), "{text:?}: {:?}", codes(text));
    }
    // A real macro does narrow the read (and a name with arguments is one).
    for text in ["*foo* `m`", "*foo* `m(1 2)`"] {
        assert!(!has(text, "spl_wildcard"), "{text:?}: {:?}", codes(text));
    }
}

/// What follows an unclosed comment's backticks is read as the lexer reads it: the constraint it
/// holds is seen, so a wildcard before it is no longer a full scan.
#[test]
fn what_follows_an_unclosed_comment_is_live() {
    for text in ["*foo* ``` sourcetype=x", "*foo* ``` `m`"] {
        assert!(!has(text, "spl_wildcard"), "{text:?}: {:?}", codes(text));
    }
    // A `join` after a stray backtick is a stage, not the inside of a macro that starts at it.
    let text = "| x ` join a [ search b ] | join a [ search b ] \n `n` *bar* ";
    assert!(has(text, "spl_subsearch_truncation"), "{:?}", codes(text));
}

/// The note on unbalanced parentheses reads backticks as the lexer does (#2868): the `)` after a
/// stray backtick closes the `(` before it, so the `(` is not reported as never closed (the note
/// read the "macro" from the stray backtick to the next one and hid the `)`).
#[test]
fn a_stray_backtick_does_not_hide_the_parenthesis_that_closes_another() {
    for text in ["( ` ) a b `", "x ( ``` ) y"] {
        let messages: Vec<String> = analyze(text)
            .diagnostics
            .into_iter()
            .map(|d| d.message)
            .collect();
        assert!(
            !messages
                .iter()
                .any(|m| m.contains("never closed") && m.starts_with("unbalanced")),
            "{text:?}: {messages:?}"
        );
    }
    // An unclosed parenthesis is still reported as such, past a real macro or a closed comment.
    for text in ["( `m(1)` x", "( ```c``` x"] {
        let messages: Vec<String> = analyze(text)
            .diagnostics
            .into_iter()
            .map(|d| d.message)
            .collect();
        assert!(
            messages
                .iter()
                .any(|m| m.starts_with("unbalanced parentheses")),
            "{text:?}: {messages:?}"
        );
    }
}
