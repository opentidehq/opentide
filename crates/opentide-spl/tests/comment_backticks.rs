//! A comment whose closing backticks are against a macro's opening one (#2828): the lexer and the
//! text scanners of the lints must agree on where the macro begins. Both end a comment at the
//! first three backticks, as Splunk does (#5018). A comment is trivia: gluing one to a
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

/// A macro may touch the comment before it: Splunk ends the comment at the first three backticks,
/// so the fourth opens the macro (#5018), which may give the indexed constraint that silences
/// `spl_wildcard`. The lexer and the text scanners agree on it.
#[test]
fn the_lints_read_a_macro_glued_to_a_comment() {
    for text in ["```note``` `m` *foo*", "```note````m` *foo*"] {
        assert_eq!(codes(text), Vec::<String>::new(), "{text:?}");
    }
    // Not vacuous: without the macro, the wildcard is a finding.
    let found = codes("```note``` *foo*");
    assert!(found.contains(&"spl_wildcard".to_owned()), "{found:?}");
}

/// Comments side by side are each a comment: gluing any number of them to a query changes none of
/// its findings.
#[test]
fn comments_side_by_side_are_trivia() {
    for query in ["m *foo*", "index=a *foo*", "index=a | eval x=1"] {
        for count in 1..=4 {
            let glued = format!("{}{query}", "```c```".repeat(count));
            assert_eq!(codes(&glued), codes(query), "{glued:?}");
        }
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
