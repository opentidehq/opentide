//! A comment is trivia: its presence anywhere in an SPL query never changes
//! which findings the query has (#2803). The text scanners of the lints (the
//! wildcard, the data model and the declared-dataset checks) read quotes by
//! the bytes, and an unclosed quote read to the end of the text took a
//! trailing comment into the term (`'v*` plus a comment was a mid-token
//! wildcard); the lexer reads that quote as a plain character.

use opentide_spl::analyze;

const COMMENT: &str = "```note```";

fn codes(source: &str) -> Vec<String> {
    let mut codes: Vec<String> = analyze(source)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect();
    codes.sort();
    codes
}

/// The fuzz target's reproducer: no finding without the comment, none with it.
#[test]
fn a_comment_after_an_unclosed_quote_adds_no_wildcard_finding() {
    let bare = "\\'v*";
    let with = format!("{bare}\n{COMMENT}");
    assert!(!codes(bare).contains(&"spl_wildcard".to_owned()));
    assert_eq!(codes(&with), codes(bare), "{with:?}");
}

/// A comment before, after, inside (between terms and stages) and around each
/// query leaves its codes as they were.
#[test]
fn comments_anywhere_never_change_the_findings() {
    let queries = [
        "\\'v*",
        "'v*",
        "\"v*",
        "user='a*b",
        "user=\"*x",
        "*fail",
        "f*il user=x",
        "index=main *foo*",
        "index=a sourcetype=b user=*adm* | stats count by host",
        "NOT user=x",
        "search NOT user=x | table user",
        "index=a | join user [ search *foo* | fields user ]",
        "index=a | append [ search index=b | head 1 ]",
        "| tstats count from datamodel=Authentication where nodename=Authentication.x by host",
        "| from datamodel:Authentication | stats count",
        "| datamodel Bogus search | head 1",
        "index=a | foo bar | stats count",
        "`macro` *foo*",
        "index=a | eval x=\"unclosed",
        "index=a | eval x='unclosed* | stats count",
        "index=a user=\"a\\",
        "index=a [ search *x",
    ];
    for query in queries {
        let base = codes(query);
        // A macro's backtick right against a comment's makes four backticks in a row, a
        // boundary of its own: a blank separates them.
        let glue = if query.starts_with('`') || query.ends_with('`') {
            " "
        } else {
            ""
        };
        let mut variants = vec![
            format!("{COMMENT}{glue}{query}"),
            format!("{COMMENT}\n{query}"),
            format!("{query}{glue}{COMMENT}"),
            format!("{query}\n{COMMENT}"),
            format!("{query} {COMMENT}"),
            format!("{COMMENT}{glue}{query}\n{COMMENT}"),
        ];
        // Between every two tokens' worth of text: at each blank and each pipe.
        for (at, c) in query.char_indices() {
            if c == ' ' || c == '|' {
                let mut inside = query.to_owned();
                inside.insert_str(at, &format!(" {COMMENT} "));
                variants.push(inside);
            }
        }
        for variant in variants {
            assert_eq!(codes(&variant), base, "{query:?} became {variant:?}");
        }
    }
}

/// A comment before a stage's command word did not hide the command's own
/// finding from the lints that read it (`join`'s silent truncation).
#[test]
fn a_comment_before_a_command_keeps_its_finding() {
    let bare = "index=a | join user [ search index=b ]";
    let with = format!("index=a | {COMMENT} join user [ search index=b ]");
    assert!(codes(bare).contains(&"spl_subsearch_truncation".to_owned()));
    assert_eq!(codes(&with), codes(bare));
}
