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

/// Comments of every closing-run length around and against terms and macros: the codes
/// are those of the query read with the comment taken out, wherever the lexer put the
/// comment's end.
#[test]
fn a_comments_closing_run_never_leaks_into_the_next_term() {
    for run in 3..=8 {
        let tick = "`".repeat(run);
        for (before, after) in [
            ("", "index=a *foo*"),
            ("", "*foo*"),
            ("index=a ", "*foo*"),
            ("", "user=x | stats count"),
        ] {
            let comment = format!("{tick}c{tick}");
            let glued = format!("{before}{comment}{after}");
            let spaced = format!("{before}{comment} {after}");
            assert_eq!(codes(&glued), codes(&spaced), "{glued:?}");
        }
    }
}
