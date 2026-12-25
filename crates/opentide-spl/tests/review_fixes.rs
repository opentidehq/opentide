//! Findings of the independent review of the first PRs: `(text, the parser
//! accepts it)`, each the verdict tree-sitter gave the same text when the
//! parser replaced it.

mod support;

use opentide_spl::syntax::parse;
use support::render;

fn same_verdict(queries: &[(&str, bool)]) {
    let mut wrong = Vec::new();
    for &(query, accepted) in queries {
        let ours = parse(query).1.errors.is_empty();
        if ours != accepted {
            wrong.push(format!(
                "{query:?}: the parser {}, expected {}\n{}",
                if ours { "accepts" } else { "rejects" },
                if accepted { "accepted" } else { "rejected" },
                render(query)
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_subsearch_that_starts_with_a_macro_and_has_terms_is_a_search() {
    same_verdict(&[
        ("a [ `m` earliest=-1d ]", true),
        ("a [ `m` \"foo\" ]", true),
        ("a [ `m` host=x ]", true),
        ("a [ `m` NOT b ]", true),
        ("a [ `m` ]", true),
        ("a [ `m` | head 1 ]", true),
        ("a [ | `m` x=1 ]", true),
    ]);
}

#[test]
fn value_lists_take_one_comma_between_values() {
    same_verdict(&[
        // A search's list may end in a comma: Splunk 10.6 parses ESCU's
        // `x IN ("a*", "b*", )` (#4030), where tree-sitter refused it.
        ("x IN (1,2,)", true),
        ("x IN (1,2,,)", false),
        ("x IN (,)", false),
        // and start with one (ESCU's certify search, #4030); `where` takes neither.
        ("x IN (,1)", true),
        ("x IN (,,1)", false),
        ("| where x IN (,1)", false),
        ("| where x IN (1,)", false),
        ("x IN (1,,2)", false),
        ("x IN (1,2)", true),
        ("x IN (1 2)", true),
        ("x IN ()", false),
        ("x IN (1,", false),
    ]);
}

#[test]
fn in_is_a_keyword_after_a_field() {
    same_verdict(&[
        ("a IN b", false),
        ("a IN", false),
        ("IN IN", false),
        ("a IN 1", false),
        ("IN", false),
        ("IN (1)", false),
        ("NOT IN", false),
        ("x=IN", false),
        ("x>IN", false),
        ("x* IN a", false),
        ("x* IN (a)", true),
        ("5 IN (a)", true),
        ("x=in", true),
        ("in", true),
        ("\"IN\"", true),
        ("x=\"IN\"", true),
        ("a IN (1)", true),
        ("x=1 IN (2)", false),
    ]);
}

#[test]
fn reserved_words_are_no_command_names() {
    same_verdict(&[
        ("| AND", false),
        ("| OR", false),
        ("| NOT", false),
        ("[ AND ]", false),
        ("a [ OR ]", false),
        ("a | AND b", false),
        ("| and", true),
        ("| or x", true),
    ]);
}

#[test]
fn an_unknown_command_may_be_a_field_word() {
    same_verdict(&[
        ("| a-b", true),
        ("| a*", true),
        ("[ | a-b ]", true),
        ("a | b-c x=1", true),
        ("| a-b | head 1", true),
        ("| {x}", false),
        ("| 1a", false),
    ]);
}

#[test]
fn a_directive_after_an_operator_or_a_loose_operator() {
    same_verdict(&[
        ("a=TERM(x)", true),
        ("== TERM(x)", true),
        ("a == TERM(x)", true),
        ("TERM( (", true),
        ("TERM(x) y", true),
        ("a=CASE(x) b", true),
        ("a!=TERM(x)", true),
        ("TERM(", true),
        ("TERM((", true),
    ]);
}

#[test]
fn command_words_glue_like_tree_sitter() {
    same_verdict(&[
        ("| fiel-ds", true),
        ("| st*ats", true),
        ("| head-x", true),
        ("| table-a b", true),
        ("| a.b c", true),
        ("| a:b", true),
    ]);
}

/// Fails unless `run(4 * n)` takes less than 8 times `run(n)`: linear work
/// takes 4 times as long, quadratic 16 times. Each is the best of three runs,
/// the sizes alternated, so a busy machine slows both alike; a run under 50 ms passes whatever the
/// ratio, its noise being larger than it. A growth over the bound is measured again, up to three
/// times, as `opentide-parse`'s `token_cache` test does: quadratic work exceeds it every time, one
/// burst of load on a shared runner does not.
fn assert_linear(name: &str, n: usize, run: impl Fn(usize)) {
    let time = |k: usize| {
        let started = std::time::Instant::now();
        run(k);
        started.elapsed()
    };
    let mut seen = Vec::new();
    for _ in 0..3 {
        // Alternated, so that a busy spell slows both sizes alike.
        let (mut small, mut large) = (std::time::Duration::MAX, std::time::Duration::MAX);
        for _ in 0..3 {
            small = small.min(time(n));
            large = large.min(time(4 * n));
        }
        if large < std::time::Duration::from_millis(50) || large < small * 8 {
            return;
        }
        seen.push((small, large));
    }
    panic!(
        "{name}: not linear from {n} to {} in any of 3 measurements: {seen:?}",
        4 * n
    );
}

#[test]
fn a_run_of_equals_after_a_command_is_linear() {
    assert_linear("a run of equals", 5_000, |n| {
        let _ = parse(&format!("| stats {}", "a=".repeat(n)));
    });
}

/// Each macro asked how long the raw text of a directive would be, which read
/// to the end of a text with no space in it: a run of macros took the square
/// of its length (4.6 s for 8,000 of them in a debug build, #2384).
#[test]
fn a_run_of_macros_is_linear() {
    assert_linear("a run of macros", 2_000, |n| {
        let _ = opentide_spl::analyze(&format!("a = {}", "`x`".repeat(n)));
    });
    assert_linear("a run of macros after a pipe", 2_000, |n| {
        let _ = opentide_spl::analyze(&format!("| table {}", "`x`".repeat(n)));
    });
    assert_linear("a run of unclosed macros", 2_000, |n| {
        let _ = opentide_spl::analyze(&format!("a = {}", "`x".repeat(n)));
    });
    // The text of a directive, which is read to its end once, then the macros.
    assert_linear("a run of macros after a directive", 2_000, |n| {
        let _ = opentide_spl::analyze(&format!("TERM({}", "`x`".repeat(n)));
    });
}

/// Each empty `where` asks whether its pipeline is broken: that walked the
/// whole query once per stage (2.2 s for 4,000 stages, 9.0 s for 8,000).
#[test]
fn many_empty_commands_are_linear() {
    assert_linear("empty where stages", 1_000, |n| {
        let _ = opentide_spl::analyze(&"| where ".repeat(n));
    });
    assert_linear("empty where stages in a subsearch", 1_000, |n| {
        let _ = opentide_spl::analyze(&format!("a [{}]", "| where ".repeat(n)));
    });
    // The error at the end: a walk from the start found it last.
    assert_linear("empty where stages before an error", 1_000, |n| {
        let _ = opentide_spl::analyze(&format!("{} ]", "| where ".repeat(n)));
    });
}

#[test]
fn second_review_comparisons_do_not_chain_after_and_or() {
    same_verdict(&[
        ("| where a and b = c = d", false),
        ("| where a or b < c > d", false),
        ("| where a<b and c<d<e", false),
        ("| where a<b or c<d<e", false),
        ("| eval x=a and b == c != d", false),
        ("| where (a and b = c = d)", false),
        ("| where a<b and c<d", true),
        ("| where a + b = c and d", true),
        ("| where a * b = c or d = e", true),
    ]);
}

#[test]
fn second_review_a_dedup_option_takes_a_name_a_number_or_a_text() {
    same_verdict(&[
        ("| dedup keepevents=1 a", true),
        ("| dedup keepevents=a-b a", false),
        ("| dedup keepevents=true() a", false),
        ("| dedup keepevents=true a", true),
        ("| dedup keepevents=x a", true),
    ]);
}

/// Whether the engine reports a syntax error.
fn reports(query: &str, code: &str) -> bool {
    opentide_spl::analyze(query)
        .diagnostics
        .iter()
        .any(|d| d.code == code)
}

fn refused(query: &str) -> bool {
    reports(query, "spl_parse_error")
}

fn unknown_command(query: &str) -> bool {
    reports(query, "spl_unknown_command")
}

/// What Splunk 10.6.1's parser takes and refuses, asked of `/services/search/parser` (#5018), with
/// the macros `m` (`x=1`) and `f(1)` defined.
#[test]
fn macros_strings_comments_and_blanks_are_read_as_splunk_reads_them() {
    for query in [
        // A macro may stand for an assignment of `eval`.
        "| makeresults | eval `m`",
        "| makeresults | eval y=2, `m`",
        "| makeresults | eval `m`, y=2",
        "| makeresults | eval `m`, `m`",
        "| makeresults | eval `m` + 1",
        "| makeresults | eval `f(\n1\n)`",
        // Spaces and tabs inside a macro's backticks.
        "| makeresults | eval ` m `",
        "| makeresults | where ` m `",
        "| makeresults | eval `f(1) `",
        "index=a `\tm`",
        "index=a ` m`",
        // A backslash takes a line feed.
        "| makeresults | eval x=\"a\\\nb\"",
        "| makeresults | eval x=\"a\\\n\"",
        "| makeresults | eval x='a\\\nb'",
        "index=a \"a\\\nb\"",
        // A comment ends at the first three backticks.
        "index=a ```x``````y``` b",
        "index=a ```x````m` b",
        "| makeresults ```x``````y``` | eval x=1",
        // No-break space and the like are text, in a search and in a string.
        "index=a foo\u{a0}bar",
        "| makeresults | eval x=\"a\u{a0}b\"",
    ] {
        assert!(!refused(query), "{query:?}");
    }
    for query in [
        "| makeresults | eval `m` y=2",
        "| makeresults | eval x=1 `m`",
        "index=a `m\n`",
        "index=a `\nm`",
        "index=a `f (1)`",
        "index=a `f(1) b`",
        "index=a ` `",
        "index=a `(1)`",
        "index=a ```x````` b",
        "index=a ```x````m``` b",
        "| makeresults | eval x=1\u{a0}+\u{a0}1",
        "| makeresults | where x=1\u{3000}AND\u{3000}y=2",
        "| makeresults |\u{a0}eval x=1",
    ] {
        assert!(refused(query), "{query:?}");
    }
}

/// A backslash keeps a backtick as text in a search and in a macro's arguments, and a second
/// backslash gives it back its meaning (#5020). Each verdict is Splunk 10.6's.
#[test]
fn an_escaped_backtick_is_read_as_splunk_reads_it() {
    for query in [
        "index=a b\\`c",
        "index=a \\` b",
        "index=\\`a",
        "index=a a\\`b=c",
        "index=a (b\\`)",
        "index=a NOT \\`b",
        "index=a [search b\\`c]",
        "index=a \\`b | stats count",
        "index=a \\``m`",
        "index=a `f(\\`)` b",
        "index=a `f(1\\`,2)`",
        "index=a `f(\"\\`\")`",
        // Three backticks are a comment's, whatever stands before them.
        "index=a \\```c``` b",
        "index=a x\\```c``` b",
        "index=a \\\\```c``` b",
    ] {
        assert!(!refused(query), "{query:?}");
    }
    for query in [
        "index=a \\\\`b",
        "index=a \\``",
        "index=a \\```",
        "index=a \\````m`",
        "index=a `f(\\\\`)`",
        "index=a `f(\\``)`",
        "index=a `m\\`",
        "index=a `\\`m`",
        "| makeresults | eval x=\\`m`",
        "| makeresults | where \\`f(1)`",
    ] {
        assert!(refused(query), "{query:?}");
    }
}

/// The text scans of the lints read an escaped quote or backtick as the lexer does: it hides
/// nothing after it (#5020).
#[test]
fn an_escaped_quote_or_backtick_hides_no_command() {
    for query in [
        "index=a \\\"b | nosuchcommand c\\\"",
        "index=a \\`f(1) | nosuchcommand x\\`",
        "index=a \\'b | nosuchcommand c\\'",
    ] {
        assert!(unknown_command(query), "{query:?}");
    }
    assert!(!unknown_command("index=a \"b | nosuchcommand c\""));
}

/// A backslash takes a parenthesis, a bracket, a `|`, a comma or an operator into its word, and a
/// second backslash gives it back its meaning (#5099). Each verdict is Splunk 10.6's.
#[test]
fn a_backslash_takes_punctuation_into_its_word() {
    for c in ["(", ")", "[", "]", "|", ",", "=", "<", ">", "!"] {
        for query in [
            format!("index=a \\{c}"),
            format!("index=a x\\{c}y"),
            format!("index=a x=a\\{c}b"),
            format!("index=a x\\{c}y=1"),
            format!("index=a x IN (a\\{c}b, c)"),
            format!("index=a [search x\\{c}y]"),
            format!("index=a x\\\\\\{c}y"),
        ] {
            assert!(!refused(&query), "{query:?}");
        }
    }
    for query in [
        "index=a (path=C:\\dir\\\\)",
        "index=a path IN (C:\\a\\\\, C:\\b\\\\)",
        "index=a [search path=C:\\a\\\\]",
        "index=a path=C:\\dir\\ OR b=1",
        "index=a | table x\\|y",
        "index=a | stats count by a\\|b",
        "index=a | rename x\\)y as b",
    ] {
        assert!(!refused(query), "{query:?}");
    }
    for query in [
        "index=a (path=C:\\dir\\)",
        "index=a path IN (C:\\a\\, C:\\b\\)",
        "index=a [search path=C:\\a\\]",
        "index=a x\\\\)y",
        "index=a x\\\\]y",
        "index=a | where a\\=1",
        "index=a | eval b=a\\|c",
    ] {
        assert!(refused(query), "{query:?}");
    }
}

/// A comma between two terms is skipped (#5106, #5116). Splunk 10.6 says the same, but for a word
/// glued to a comparison by a comma, which it reads as a term of its own (`in_a_word`).
#[test]
fn a_comma_between_terms_is_skipped() {
    for query in [
        "index=a, sourcetype=b",
        "index=a , b",
        "index=a ,b",
        "a,, b",
        "a, | stats count",
        "a, NOT b",
        "a, OR b",
        "a,(b)",
        "a,\"b\"",
        "a, [search b]",
        "x=\"a\", y=\"b\"",
        "error,fatal",
        "a,b*",
        "a,b=c",
        "\"a\",\"b\"",
        "a IN (1),b=c",
        "(a=1),b=c",
        "a=x,OR b",
        "a=x, b,c",
        // The quote ends the value: two comparisons.
        "a=\"x\",b=\"y\"",
        "| search a=b, c=d",
        "| tstats count where index=a, b=c by x",
        "| stats , count by a",
        "| chart ,, count by a",
    ] {
        assert!(!refused(query), "{query:?}");
    }
    for query in ["a=x,b=y", "a=x,b", "a=\"x\",b", "a,b=y,c=d", "a=1,2"] {
        assert!(refused(query), "{query:?}");
    }
    // It says what its author meant.
    let (_, parsed) = parse("user=a,b");
    let errors = &parsed.errors;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].message.contains("IN (a, b)"), "{errors:?}");
}

/// The field of a comparison may hold a wildcard (#5106).
#[test]
fn a_comparison_takes_a_wildcard_field() {
    for query in [
        "x*=a",
        "x* = \"a b\"",
        "*=a",
        "*x* != 1",
        "a OR x*>=1",
        "NOT x*<3",
        "5 = a",
        "1.5>=2",
        "| search x*=a",
    ] {
        assert!(!refused(query), "{query:?}");
        assert!(render(query).contains("FIELD_VALUE@"), "{query:?}");
    }
}

/// A query that ends in a backslash no pair took is refused, blanks after it or not: what is
/// deployed is the query trimmed (#5106).
#[test]
fn a_backslash_that_ends_the_query_is_refused() {
    for query in [
        "path=C:\\dir\\",
        "path=C:\\dir\\ \n",
        "path=C:\\dir\\\\\\",
        "index=a | table x\\",
        "index=a | rename a as b\\",
        "index=a x*\\",
    ] {
        assert!(refused(query), "{query:?}");
    }
    for query in [
        "path=C:\\dir\\\\",
        "path=C:\\dir\\ OR a=1",
        "path=C:\\dir\\ | stats count",
        "path=\"C:\\dir\\\\\"",
        "index=a ```c\\```",
        "index=a | regex x=\"\\\\\"",
        "",
    ] {
        assert!(!refused(query) || query.is_empty(), "{query:?}");
    }
}

/// An escaped `|` starts no command, and a `|` after two backslashes does (#5099).
#[test]
fn an_escaped_pipe_starts_no_command() {
    assert!(!unknown_command("index=a path=C:\\dir\\| nosuchcommand b"));
    assert!(unknown_command("index=a path=C:\\dir\\\\| nosuchcommand b"));
}

/// Splunk takes every word of a command's arguments for a field name, whatever its characters
/// (#5043). Asked of Splunk 10.6 for each command and each word.
#[test]
fn a_field_name_may_hold_any_character_of_a_word() {
    let words = [
        "größe", "é", "a字b", "a\\b", "\\a", "a\\`b", "a%b", "a;b", "a#b", "a&b", "a?b", "a^b",
        "a~b", "#a", "$a", ".a", "/a", ":a", "}a", "a\u{a0}b", "user's", "'a", ".1a",
    ];
    for word in words {
        for query in [
            format!("fields {word}"),
            format!("fields - {word}"),
            format!("table {word}, x"),
            format!("stats count by {word}"),
            format!("stats sum({word}) as {word}"),
            format!("eventstats count by x {word}"),
            format!("chart count over {word} by x"),
            format!("rename {word} as x, x as {word}"),
            format!("sort {word}"),
            format!("sort - {word}"),
            format!("dedup {word}"),
            format!("rex field={word} \"(?<x>.)\""),
            format!("mvexpand {word}"),
            format!("fillnull value=0 {word}"),
            format!("lookup t {word} OUTPUT x"),
        ] {
            let query = format!("| makeresults | {query}");
            assert!(!refused(&query), "{query:?}");
        }
    }
    // A sign is a name's own where the command reads none.
    for word in ["-a.b", "-a-b", "-", "+a"] {
        let query = format!("| makeresults | stats sum({word}) by {word}");
        assert!(!refused(&query), "{query:?}");
    }
}
