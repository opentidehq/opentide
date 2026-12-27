//! The unit tests of the checks, the highlight and the assists, in every
//! dialect.

use super::*;
use opentide_core::{CompletionKind, Diagnostic, Severity, codes};

fn codes_of(src: &str) -> Vec<String> {
    analyze(src)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

#[test]
fn classic_syntax_is_clean() {
    let src = "event.category:process AND process.name:(cmd.exe OR \"power shell.exe\"^2) -user.name:SYSTEM AND bytes:[100 TO *} AND name:jo?n*";
    let r = analyze(src);
    assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
    assert!(r.tokens.iter().any(|t| t.capture == "property"));
}

#[test]
fn lowercase_operators_are_terms() {
    let r = analyze("process.name:cmd.exe and user.name:root");
    let d = r
        .diagnostics
        .iter()
        .find(|d| d.code == codes::LUCENE_LOWERCASE_OPERATOR)
        .expect("lowercase and");
    assert_eq!(d.suggestion.as_deref(), Some("AND"));
    assert!(
        codes_of("title:and").is_empty(),
        "a value is not an operator"
    );
}

/// A bound that ends in a lone backslash is flagged on that backslash alone.
#[test]
fn a_lone_backslash_is_flagged_on_its_byte() {
    let d = analyze("x:[a\\ TO b]").diagnostics;
    let d: Vec<_> = d
        .iter()
        .filter(|d| d.code == codes::LUCENE_ESCAPE)
        .collect();
    assert_eq!(d.len(), 1, "{d:#?}");
    assert_eq!(d[0].range.start.character, 4);
    assert_eq!(d[0].range.end.character, 5);
}

/// A bad `\u` and a dropped backslash are each flagged on the backslash and
/// the byte after it, at offsets that are neither 0 nor 2.
#[test]
fn a_bad_unicode_and_a_dropped_backslash_are_flagged_on_two_bytes() {
    for (src, start, error) in [("x:abc\\u12", 5, true), ("x:\"ab\\q\"", 5, false)] {
        let d = analyze(src).diagnostics;
        let d: Vec<_> = d
            .iter()
            .filter(|d| d.code == codes::LUCENE_ESCAPE)
            .collect();
        assert_eq!(d.len(), 1, "{src:?}: {d:#?}");
        assert_eq!(d[0].severity == Severity::Error, error, "{src:?}");
        assert_eq!(d[0].range.start.character, start, "{src:?}");
        assert_eq!(d[0].range.end.character, start + 2, "{src:?}");
    }
}

#[test]
fn parse_errors_are_reported() {
    assert!(codes_of("name:(a OR b").contains(&codes::LUCENE_PARSE_ERROR.to_string()));
    assert!(codes_of("bytes:[1 TO]").contains(&codes::LUCENE_PARSE_ERROR.to_string()));
}

#[test]
fn behaviour_checks_from_the_lucene_parser() {
    assert!(codes_of("a OR b AND c").contains(&codes::LUCENE_MIXED_OPERATORS.to_string()));
    assert!(codes_of("(a OR b) AND c").is_empty());
    assert!(codes_of("book.*:x").contains(&codes::LUCENE_PARSE_ERROR.to_string()));
    assert!(codes_of("book.\\*:x").is_empty());
    assert!(codes_of("x:[1 TO\n5]").contains(&codes::LUCENE_PARSE_ERROR.to_string()));
    assert!(codes_of("path:\"c:\\users\\bob\"").contains(&codes::LUCENE_ESCAPE.to_string()));
    assert!(codes_of("path:\"C:\\Windows\"").contains(&codes::LUCENE_ESCAPE.to_string()));
    assert!(codes_of("path:\"C:\\\\Windows\"").is_empty());
    assert!(codes_of("bytes >= 10").contains(&codes::LUCENE_KUERY_SYNTAX.to_string()));
    assert!(codes_of("foo:AND").contains(&codes::LUCENE_PARSE_ERROR.to_string()));
    assert!(codes_of("*").is_empty());
    assert!(codes_of("-foo*").is_empty());
}

fn find(src: &str, code: &str) -> Option<Diagnostic> {
    analyze(src)
        .diagnostics
        .into_iter()
        .find(|d| d.code == code)
}

/// #3053: Lucene's QueryParser refuses a `/regexp/` that `RegExp` cannot read,
/// and so does Elasticsearch for a term with a field. With no field,
/// `query_string` searches every field (`*`) leniently, so the term matches
/// nothing and the query runs (live Elasticsearch 8.19 to 9.x, `lucene/
/// regexp_unclosed_class_default_field`): a warning that says so. The weekly
/// differential found both bodies and listed them in `exceptions.toml`.
#[test]
fn a_regexp_lucene_refuses_is_a_warning_with_no_field_and_an_error_with_one() {
    const LENIENT: &str = "; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing";
    // `RegExp`: "unexpected end-of-string" (a backslash ends the body), and
    // "expected ')'" (a group is never closed).
    for (body, refusal) in [
        (
            r"/@++[+++++o\/",
            "invalid Lucene regular expression: the expression ends too early",
        ),
        (
            "/(a/",
            "invalid Lucene regular expression: the group opened at position 0 is never closed",
        ),
    ] {
        let bare = find(body, codes::LUCENE_REGEXP).expect(body);
        assert_eq!(bare.severity, Severity::Warning, "{body}");
        assert_eq!(bare.message, format!("{refusal}{LENIENT}"), "{body}");
        let fielded = format!("f:{body}");
        let d = find(&fielded, codes::LUCENE_REGEXP).expect(&fielded);
        assert_eq!(d.severity, Severity::Error, "{fielded}");
        assert_eq!(d.message, refusal, "{fielded}");
        // One finding each, and the regexp term is its range: the field is not.
        for (src, d) in [(body, &bare), (fielded.as_str(), &d)] {
            let found = analyze(src)
                .diagnostics
                .iter()
                .filter(|d| d.code == codes::LUCENE_REGEXP)
                .count();
            assert_eq!(found, 1, "{src}");
            assert_eq!(d.range.start.line, 0, "{src}");
            let start = src.chars().count() - body.chars().count();
            assert_eq!(d.range.start.character as usize, start, "{src}");
            assert_eq!(d.range.end.character as usize, src.chars().count(), "{src}");
        }
    }
}

#[test]
fn regexp_bodies_follow_lucene() {
    // Rejected by RegExp: PCRE escapes, an unclosed quote, `<` intervals.
    for src in [
        r"CommandLine:/\bnet\b/",
        r#"x:/set.*"/"#,
        r"x:/\s-\s*</",
        r"x:/(a|)/",
    ] {
        let d = find(src, codes::LUCENE_REGEXP).expect(src);
        assert_eq!(d.severity, Severity::Error, "{src}");
    }
    let d = find(
        r"x:/(Copy-Item|cpi) .{2,128} -Destination .{1,32}\\Windows\\(System32|SysWOW64)/",
        codes::LUCENE_REGEXP,
    )
    .expect("too complex");
    assert_eq!(d.severity, Severity::Error);
    // Valid, but PCRE habits that change the meaning.
    for src in ["x:/(?i)cmd.*/", "x:/^cmd.*/", "x:/cmd.*$/"] {
        let d = find(src, codes::LUCENE_REGEXP).expect(src);
        assert_eq!(d.severity, Severity::Warning, "{src}");
    }
    // Lucene 9 and 10 disagree on `[\x-y]`: a warning naming the stack.
    for src in [r"x:/[\.-z-]x/", r"x:/[\~-!]x/"] {
        let d = find(src, codes::LUCENE_REGEXP).expect(src);
        assert_eq!(d.severity, Severity::Warning, "{src}");
    }
    for src in [
        r"x:/cmd\.exe/",
        r"x:/[^a-z]+\d{2,4}/",
        r"x:/a\$b/",
        "x:/[$^]/",
    ] {
        assert!(codes_of(src).is_empty(), "{src}");
    }
}

#[test]
fn fuzziness_follows_elasticsearch() {
    // Elasticsearch 9.5.5 rejects every NaN and Infinity spelling.
    for q in ["a:b~nan", "a:b~NaN", "a:b~Infinity", "a:b~-INFINITY"] {
        assert!(
            codes_of(q).contains(&codes::LUCENE_FUZZY.to_string()),
            "{q}"
        );
    }
    for ok in [
        "f:foo~",
        "f:foo~0",
        "f:foo~2",
        "f:foo~AUTO",
        "f:foo~2.0",
        "\"a b\"~5",
        "\"a b\"~abc",
    ] {
        assert!(codes_of(ok).is_empty(), "{ok}");
    }
    for bad in ["f:foo~3", "f:foo~0.5", "f:foo~1.5", "f:foo~abc", "f:foo~-1"] {
        let d = find(bad, codes::LUCENE_FUZZY).expect(bad);
        assert_eq!(d.severity, Severity::Error, "{bad}");
    }
    // Lucene itself clamps `~3`; Carbon Black gets a warning.
    let r = analyze_with("f:foo~3", Dialect::CarbonBlack);
    assert!(
        r.diagnostics
            .iter()
            .all(|d| d.severity == Severity::Warning)
    );
    assert!(r.diagnostics.iter().any(|d| d.code == codes::LUCENE_FUZZY));
}

#[test]
fn range_operator_needs_its_value() {
    let d = find("bytes:> 10", codes::LUCENE_RANGE_OPERATOR).expect("space");
    assert_eq!(d.suggestion.as_deref(), Some(">10"));
    assert!(codes_of("bytes:>10 AND bytes:<=20").is_empty());
}

#[test]
fn unescaped_slashes() {
    let r = analyze("ip:10.0.0.0/8 AND x:1");
    let d = r
        .diagnostics
        .iter()
        .find(|d| d.code == codes::LUCENE_PARSE_ERROR)
        .expect("lexical error");
    assert!(d.message.contains("regular expression"), "{}", d.message);
    assert!(find("path:/var/log AND x:1", codes::LUCENE_UNESCAPED_SLASH).is_some());
    assert!(find("a/b/c", codes::LUCENE_UNESCAPED_SLASH).is_some());
    assert!(find("path:\\/var\\/log", codes::LUCENE_UNESCAPED_SLASH).is_none());
    assert!(find("path:/var/ AND x:1", codes::LUCENE_UNESCAPED_SLASH).is_none());
}

#[test]
fn bare_term_after_a_field() {
    let d = find("user.name:alice bob", codes::LUCENE_BARE_TERM).expect("bare");
    assert_eq!(d.severity, Severity::Hint);
    assert!(find("user.name:alice AND bob", codes::LUCENE_BARE_TERM).is_none());
    assert!(find("user.name:alice host.name:x", codes::LUCENE_BARE_TERM).is_none());
    let r = analyze_with("process_name:cmd.exe powershell", Dialect::CarbonBlack);
    let d = r
        .diagnostics
        .iter()
        .find(|d| d.code == codes::LUCENE_BARE_TERM)
        .expect("cb bare");
    assert_eq!(d.severity, Severity::Warning);
}

#[test]
fn kql_text_in_a_lucene_rule() {
    let d = find(
        "process.name:cmd.exe and event.code >= 4624",
        codes::LUCENE_LOOKS_LIKE_KUERY,
    )
    .expect("two signals");
    assert_eq!(d.severity, Severity::Warning);
    // One signal alone is not enough.
    assert!(
        find(
            "process.name:cmd.exe and user.name:x",
            codes::LUCENE_LOOKS_LIKE_KUERY
        )
        .is_none()
    );
    assert!(
        find(
            "not user.name:x and host.name:y",
            codes::LUCENE_LOOKS_LIKE_KUERY
        )
        .is_some()
    );
}

#[test]
fn carbon_black_dialect() {
    let cb = |src: &str| -> Vec<(String, Severity)> {
        analyze_with(src, Dialect::CarbonBlack)
            .diagnostics
            .into_iter()
            .map(|d| (d.code, d.severity))
            .collect()
    };
    // Deploy joins lines with spaces, so a newline in a range is fine.
    assert!(cb("x:[1 TO\n5]").is_empty());
    assert!(!codes_of("x:[1 TO\n5]").is_empty());
    for src in ["_exists_:process_name", "netconn_count:>5", "proc\\*:x"] {
        assert!(
            cb(src)
                .iter()
                .any(|(c, s)| c == codes::LUCENE_ELASTICSEARCH_ONLY && *s == Severity::Warning),
            "{src}"
        );
    }
    // The upper-case hint is for a tokenized field (`process_cmdline`) only.
    let hinted = |src: &str| {
        cb(src)
            .iter()
            .any(|(c, s)| c == codes::LUCENE_REGEXP && *s == Severity::Hint)
    };
    assert!(hinted("process_cmdline:/.*CMD.*/"));
    assert!(hinted("process_name:/CMD.*/"));
    assert!(!hinted("process_guid:/CMD.*/"), "an untokenized field");
    assert!(!hinted("not_a_catalog_field:/CMD.*/"), "an unknown field");
    assert!(!hinted("/CMD.*/"), "no field");
    // Diagnostics stay on the source line they belong to.
    let found = analyze_with(
        "process_name:cmd.exe\n  AND\n  _exists_:x",
        Dialect::CarbonBlack,
    )
    .diagnostics;
    let d = found
        .iter()
        .find(|d| d.code == codes::LUCENE_ELASTICSEARCH_ONLY)
        .expect("_exists_ warning");
    assert_eq!((d.range.start.line, d.range.start.character), (2, 2));
    // No Elastic language advice for Carbon Black.
    assert!(
        cb("a:1 and b >= 2")
            .iter()
            .all(|(c, _)| c != codes::LUCENE_LOOKS_LIKE_KUERY)
    );
}

/// #5399: following the advice of `lucene_kuery_syntax` gives no new finding, on any platform.
#[test]
fn the_advice_on_a_kql_range_is_clean_where_it_is_given() {
    for (dialect, field, op, advice) in [
        (Dialect::Elastic, "a", ">=", "a:>=value"),
        (Dialect::Elastic, "a", "<", "a:<value"),
        (Dialect::Graylog, "a", ">=", "a:>=value"),
        (Dialect::Graylog, "a", "<", "a:<value"),
        (
            Dialect::CarbonBlack,
            "netconn_count",
            ">=",
            "netconn_count:[5 TO *]",
        ),
        (
            Dialect::CarbonBlack,
            "netconn_count",
            ">",
            "netconn_count:{5 TO *}",
        ),
        (
            Dialect::CarbonBlack,
            "netconn_count",
            "<=",
            "netconn_count:[* TO 5]",
        ),
        (
            Dialect::CarbonBlack,
            "netconn_count",
            "<",
            "netconn_count:{* TO 5}",
        ),
    ] {
        let found =
            analyze_with(&format!("process_name:cmd.exe AND {field} {op} 5"), dialect).diagnostics;
        let message = &found
            .iter()
            .find(|d| d.code == codes::LUCENE_KUERY_SYNTAX)
            .expect("a KQL range")
            .message;
        assert!(
            message.ends_with(&format!("Write `{advice}`")),
            "{dialect:?}: {message}"
        );
        let followed = format!("process_name:cmd.exe AND {}", advice.replace("value", "5"));
        assert_eq!(
            analyze_with(&followed, dialect).diagnostics,
            [],
            "{dialect:?}: {followed}"
        );
    }
    // No value to quote: the operator ends the query, or a phrase follows it.
    for src in ["netconn_count >=", "netconn_count >= \"5\""] {
        let found = analyze_with(src, Dialect::CarbonBlack).diagnostics;
        assert!(
            found
                .iter()
                .any(|d| d.message.ends_with("Write `netconn_count:[value TO *]`")),
            "{src}: {found:?}"
        );
    }
}

/// #5399: `not` before the first field is as much a term as one between two.
#[test]
fn a_leading_lower_case_not_is_a_term() {
    for (src, word) in [
        ("not status:error", "not"),
        ("Not status:error", "Not"),
        ("a:1 OR (not status:error)", "not"),
    ] {
        let d = find(src, codes::LUCENE_LOWERCASE_OPERATOR).expect(src);
        assert!(d.message.starts_with(&format!("`{word}` is")), "{src}");
        // One word is one sign of KQL, not two.
        assert!(find(src, codes::LUCENE_LOOKS_LIKE_KUERY).is_none(), "{src}");
    }
    for src in [
        "NOT status:error",
        "not found",
        "or status:error",
        "x status:error",
        "\"not\" status:error",
    ] {
        assert!(
            find(src, codes::LUCENE_LOWERCASE_OPERATOR).is_none(),
            "{src}"
        );
    }
}

fn gl(src: &str) -> Vec<Diagnostic> {
    analyze_with(src, Dialect::Graylog).diagnostics
}

fn gl_codes(src: &str) -> Vec<(String, Severity)> {
    gl(src).into_iter().map(|d| (d.code, d.severity)).collect()
}

fn only(src: &str, code: &str) -> Vec<Diagnostic> {
    gl(src).into_iter().filter(|d| d.code == code).collect()
}

#[test]
fn dialect_for_platform() {
    assert_eq!(Dialect::for_platform("graylog"), Dialect::Graylog);
    assert_eq!(
        Dialect::for_platform("carbon_black_cloud"),
        Dialect::CarbonBlack
    );
    assert_eq!(Dialect::for_platform("elastic"), Dialect::Elastic);
    assert_eq!(Dialect::for_platform(""), Dialect::Elastic);
}

#[test]
fn graylog_spec_queries_are_clean() {
    for src in [
        r"EventID:1 AND image_lc:/.*\\mshta\.exe/",
        r"EventID:1 AND image_lc:/.*\\mshta\.exe/ AND command_line_lc:/.*https?:\/\/.*/",
        "EventID:1\nAND parent_image_lc:/.*\\\\(winword|excel|powerpnt|outlook)\\.exe/\nAND image_lc:/.*\\\\(powershell|pwsh)\\.exe/\nAND command_line_lc:/.*( -enc | -encodedcommand |frombase64string|iex\\().*/\nAND NOT command_line_lc:/.*\\\\program files\\\\contoso\\\\admintools\\\\.*/",
        r"x:/\d{2,4}\s\w+/ AND y:/<16-31>/ AND z:/(a|b)c/",
        "_exists_:CommandLine AND source:dc01 AND x:abc* AND x:a?c",
    ] {
        assert!(gl(src).is_empty(), "{src}: {:?}", gl(src));
    }
}

#[test]
fn graylog_leading_wildcard() {
    for src in [
        "Image:*cmd.exe",
        "x:?abc",
        "*",
        "x:*",
        "x:(a OR *b)",
        "-*",
        "x:*~",
    ] {
        let found = only(src, codes::GRAYLOG_LEADING_WILDCARD);
        assert_eq!(found.len(), 1, "{src}");
        assert_eq!(found[0].severity, Severity::Error, "{src}");
    }
    let d = &only("Image:*cmd.exe", codes::GRAYLOG_LEADING_WILDCARD)[0];
    assert!(d.message.contains(r"Image:/.*cmd\.exe/"), "{}", d.message);
    assert_eq!((d.range.start.character, d.range.end.character), (6, 14));
    assert!(
        only("x:*", codes::GRAYLOG_LEADING_WILDCARD)[0]
            .message
            .contains("_exists_:x")
    );
    for src in ["*", "*:*"] {
        assert!(
            only(src, codes::GRAYLOG_LEADING_WILDCARD)[0]
                .message
                .contains("_exists_:<field>"),
            "{src}"
        );
    }
    for src in [
        "x:abc*",
        "x:a*b",
        "x:\\*abc",
        "x:\"*abc\"",
        "x:[*a TO b]",
        "x:\\\\*",
    ] {
        assert!(
            only(src, codes::GRAYLOG_LEADING_WILDCARD).is_empty(),
            "{src}"
        );
    }
    // Not a Graylog code elsewhere.
    assert!(codes_of("Image:*cmd.exe").is_empty());
}

#[test]
fn graylog_regex_unsupported_replaces_the_pcre_habit_warning() {
    for src in [
        "x:/(?i)cmd.*/",
        "x:/(?:a|b)/",
        "x:/(?=a)b/",
        "x:/(?<!a)b/",
        r"x:/(a)\1/",
        r"x:/\bnet\b/",
        r"x:/a\B/",
    ] {
        let found = gl_codes(src);
        assert!(
            found
                .iter()
                .any(|(c, s)| c == codes::GRAYLOG_REGEX_UNSUPPORTED && *s == Severity::Error),
            "{src}: {found:?}"
        );
        assert!(
            found.iter().all(|(c, _)| c != codes::LUCENE_REGEXP),
            "{src}: reported twice {found:?}"
        );
    }
    // Elastic keeps its own advice.
    assert!(codes_of("x:/(?i)cmd.*/").contains(&codes::LUCENE_REGEXP.to_string()));
    // An anchor is still Lucene advice; another Lucene error still counts.
    assert!(
        gl_codes("x:/^cmd/")
            .iter()
            .any(|(c, _)| c == codes::LUCENE_REGEXP)
    );
    let found = gl_codes("x:/(?i)[a/");
    assert!(
        found
            .iter()
            .any(|(c, _)| c == codes::GRAYLOG_REGEX_UNSUPPORTED)
    );
    assert!(
        found
            .iter()
            .any(|(c, s)| c == codes::LUCENE_REGEXP && *s == Severity::Error)
    );
    // UTF-8: the range is the `\b`, after a two-byte character.
    let d = &only(r"x:/é\b/", codes::GRAYLOG_REGEX_UNSUPPORTED)[0];
    assert_eq!((d.range.start.character, d.range.end.character), (4, 6));
}

/// The nesting limit is worded like the other languages' (the parser's
/// message, one diagnostic) and never dumps the query it stopped on (#1706).
#[test]
fn nesting_past_the_limit_names_the_limit_not_the_query() {
    let source = "(".repeat(6_000);
    let found = analyze(&source).diagnostics;
    let errors: Vec<_> = found
        .iter()
        .filter(|d| d.code == codes::LUCENE_PARSE_ERROR && d.severity == Severity::Error)
        .filter(|d| d.message.contains("nesting"))
        .collect();
    assert_eq!(errors.len(), 1, "{found:?}");
    let message = &errors[0].message;
    assert!(
        message.starts_with("Lucene syntax error: nesting deeper than ")
            && message.ends_with(" levels"),
        "{message}"
    );
    assert!(message.len() < 80, "{} chars", message.len());
}

#[test]
fn graylog_regex_operators_and_quotes() {
    let d = only("x:/.*f~g.*/", codes::GRAYLOG_REGEX_OPERATOR);
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].severity, Severity::Warning);
    assert_eq!(
        (d[0].range.start.character, d[0].range.end.character),
        (6, 7)
    );
    for src in ["x:/a#b/", "x:/a&b/", "x:/a>b/"] {
        assert_eq!(only(src, codes::GRAYLOG_REGEX_OPERATOR).len(), 1, "{src}");
    }
    for src in [r"x:/a\~b/", "x:/[~#&<>]/", "x:/<1-5>/"] {
        assert!(only(src, codes::GRAYLOG_REGEX_OPERATOR).is_empty(), "{src}");
    }
    // `<` alone is a Lucene syntax error: an error, not also a warning.
    let found = gl_codes("x:/a<b/");
    assert!(
        found
            .iter()
            .any(|(c, s)| c == codes::LUCENE_REGEXP && *s == Severity::Error)
    );
    assert!(
        found
            .iter()
            .all(|(c, _)| c != codes::GRAYLOG_REGEX_OPERATOR)
    );
    let q = only("x:/a\"b\"c/", codes::GRAYLOG_REGEX_QUOTE);
    assert_eq!(q.len(), 1);
    assert_eq!(
        (q[0].range.start.character, q[0].range.end.character),
        (4, 7)
    );
    assert!(only(r#"x:/a\"b/"#, codes::GRAYLOG_REGEX_QUOTE).is_empty());
    // Unpaired: Lucene refuses it, which is the error.
    let found = gl_codes("x:/a\"b/");
    assert!(
        found
            .iter()
            .any(|(c, s)| c == codes::LUCENE_REGEXP && *s == Severity::Error)
    );
    assert!(found.iter().all(|(c, _)| c != codes::GRAYLOG_REGEX_QUOTE));
    // Unfielded regex errors are errors on Graylog (its validator
    // compiles every regex).
    assert!(
        gl_codes("/[a/")
            .iter()
            .any(|(c, s)| c == codes::LUCENE_REGEXP && *s == Severity::Error)
    );
}

#[test]
fn graylog_double_backslash() {
    let d = only(
        r"x:a\\\\b AND y:/c\\\\\\d/",
        codes::GRAYLOG_DOUBLE_BACKSLASH,
    );
    assert_eq!(d.len(), 2);
    assert_eq!(
        (d[0].range.start.character, d[0].range.end.character),
        (3, 7)
    );
    assert_eq!(
        (d[1].range.start.character, d[1].range.end.character),
        (17, 23)
    );
    assert!(only(r"x:a\\b", codes::GRAYLOG_DOUBLE_BACKSLASH).is_empty());
    // Multibyte text before the run.
    let d = only(r"x:ü\\\\", codes::GRAYLOG_DOUBLE_BACKSLASH);
    assert_eq!(
        (d[0].range.start.character, d[0].range.end.character),
        (3, 7)
    );
}

#[test]
fn graylog_analyzed_field() {
    for src in [
        "message:/foo.*/",
        "full_message:foo*",
        "message:[a TO b]",
        "message:>5",
        "message:(foo* OR bar)",
    ] {
        let d = only(src, codes::GRAYLOG_ANALYZED_FIELD);
        assert_eq!(d.len(), 1, "{src}");
        assert_eq!(d[0].severity, Severity::Warning);
    }
    for src in ["message:foo", "message_lc:/foo.*/", "source:dc*", "/foo.*/"] {
        assert!(only(src, codes::GRAYLOG_ANALYZED_FIELD).is_empty(), "{src}");
    }
}

#[test]
fn graylog_analyzed_field_covers_the_schemas_tokenised_fields() {
    for src in [
        "http_url_analyzed:/foo.*/",
        "http_user_agent_analyzed:mozi*",
    ] {
        assert_eq!(only(src, codes::GRAYLOG_ANALYZED_FIELD).len(), 1, "{src}");
    }
    // A keyword field, even a `loweronly` one, is matched whole.
    for src in [
        "http_url:/foo.*/",
        "user_name:adm*",
        "http_url_analyzed:foo",
    ] {
        assert!(only(src, codes::GRAYLOG_ANALYZED_FIELD).is_empty(), "{src}");
    }
}

#[test]
fn graylog_schema_field_suggests_the_schema_field() {
    let d = only("soruce_ip:10.0.0.1", codes::GRAYLOG_SCHEMA_FIELD);
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].severity, Severity::Warning);
    assert_eq!(d[0].suggestion.as_deref(), Some("source_ip"));
    assert_eq!(
        (d[0].range.start.character, d[0].range.end.character),
        (0, 9)
    );
    assert!(d[0].message.contains("`soruce_ip`") && d[0].message.contains("`source_ip`"));
    // Each misspelt name is reported where it stands.
    let d = only(
        "user_nmae:a AND (destinaton_ip:1.1.1.1 OR NOT user_name:b)",
        codes::GRAYLOG_SCHEMA_FIELD,
    );
    assert_eq!(
        d.iter()
            .map(|d| d.suggestion.as_deref())
            .collect::<Vec<_>>(),
        [Some("user_name"), Some("destination_ip")]
    );
}

#[test]
fn graylog_schema_field_leaves_valid_and_custom_fields_alone() {
    for src in [
        // Schema fields, derived and vendor ones, and expanded sub-fields.
        "source_ip:1.1.1.1 AND user_name:a AND host_as_number:1 AND pan_dev_group_level_2:x",
        // The built-in message fields and `_exists_`.
        "message:a AND full_message:b AND source:c AND gl2_message_id:d AND streams:e",
        "_exists_:soruce_ip AND timestamp:[2024-01-01 TO 2024-02-01]",
        // Custom fields, far from every schema field.
        "my_custom_field:a AND EventID:4624 AND winlogbeat_winlog_event_id:1",
        // Custom fields one edit from a schema field that name something else.
        "event_id:4624 AND username:admin AND source_ips:1.1.1.1 AND http_referer:x",
        "user_sid:S-1-5-18 AND process_guid:x AND destination_ipv6:1 AND gl2_event_category:x",
        // A wildcard in the name is a pattern, not a misspelling.
        "source_i*:1 AND soruce_?p:1",
        // Bare terms and phrases have no field.
        "soruce_ip \"soruce_ip\"",
    ] {
        assert!(only(src, codes::GRAYLOG_SCHEMA_FIELD).is_empty(), "{src}");
    }
}

/// A `visibility.toml` that declares `columns` (`name`, `type`, optional
/// description) of one log source of `system`.
fn visibility(system: &str, columns: &[(&str, &str, Option<&str>)]) -> String {
    let mut text = format!(
        "[[logsources]]\nname = \"Firewall\"\ndescription = \"d\"\nsystem = \"{system}\"\n\n[logsources.columns]\n"
    );
    for (name, kind, description) in columns {
        match description {
            Some(d) => text.push_str(&format!(
                "{name} = {{ type = \"{kind}\", description = \"{d}\" }}\n"
            )),
            None => text.push_str(&format!("{name} = {{ type = \"{kind}\" }}\n")),
        }
    }
    text
}

fn declare(
    system: &str,
    columns: &[(&str, &str, Option<&str>)],
) -> opentide_core::datasets::ThreadScope {
    opentide_core::datasets::scope_thread(Some(
        opentide_core::datasets::DeclaredDatasets::from_visibility(&visibility(system, columns))
            .unwrap(),
    ))
}

const SCHEMA_MESSAGE: &str = "`soruce_ip` is not a field of the Graylog Schema; did you mean `source_ip`? A field the schema lacks matches nothing unless the messages hold it";

#[test]
fn graylog_schema_field_still_warns_with_nothing_declared() {
    let _scope = opentide_core::datasets::scope_thread(None);
    let d = only("soruce_ip:10.0.0.1", codes::GRAYLOG_SCHEMA_FIELD);
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].message, SCHEMA_MESSAGE);
    assert_eq!(
        (d[0].range.start.character, d[0].range.end.character),
        (0, 9)
    );
    assert_eq!(d[0].suggestion.as_deref(), Some("source_ip"));
}

#[test]
fn a_declared_graylog_field_is_not_a_near_miss() {
    let _scope = declare("graylog", &[("soruce_ip", "keyword", None)]);
    assert!(only("soruce_ip:10.0.0.1", codes::GRAYLOG_SCHEMA_FIELD).is_empty());
    // Only the declared name: another near miss still warns, so does the same
    // name in another case.
    let d = only(
        "soruce_ip:1 AND user_nmae:a AND Soruce_IP:1",
        codes::GRAYLOG_SCHEMA_FIELD,
    );
    assert_eq!(
        d.iter()
            .map(|d| d.suggestion.as_deref())
            .collect::<Vec<_>>(),
        [Some("user_name"), Some("source_ip")]
    );
    assert_eq!(
        d.iter()
            .map(|d| d.range.start.character)
            .collect::<Vec<_>>(),
        [16, 32]
    );
}

#[test]
fn a_declaration_matches_the_name_case_sensitively() {
    let scope = declare("graylog", &[("Source_IP", "ip", None)]);
    // `source_ip` is a schema field and `Source_IP` is declared: both quiet.
    assert!(only("Source_IP:1 AND source_ip:1", codes::GRAYLOG_SCHEMA_FIELD).is_empty());
    // Another case of it is a near miss of the schema field, declared or not.
    let d = only("SOURCE_IP:1", codes::GRAYLOG_SCHEMA_FIELD);
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].suggestion.as_deref(), Some("source_ip"));
    drop(scope);
    let _scope = declare("graylog", &[("soruce_ip", "ip", None)]);
    assert_eq!(only("Soruce_IP:1", codes::GRAYLOG_SCHEMA_FIELD).len(), 1);
}

#[test]
fn a_declaration_of_another_platform_does_not_silence_the_warning() {
    let _scope = declare("sentinel", &[("soruce_ip", "string", None)]);
    let d = only("soruce_ip:10.0.0.1", codes::GRAYLOG_SCHEMA_FIELD);
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].message, SCHEMA_MESSAGE);
}

#[test]
fn a_declared_type_decides_whether_a_graylog_field_is_analysed() {
    let analysed = |src: &str| only(src, codes::GRAYLOG_ANALYZED_FIELD);
    // Undeclared: the schema's marker, as before.
    {
        let _scope = opentide_core::datasets::scope_thread(None);
        assert_eq!(analysed("http_url_analyzed:/foo.*/").len(), 1);
        assert!(analysed("fw_note:/foo.*/").is_empty());
        assert!(analysed("user_name:adm*").is_empty());
    }
    let _scope = declare(
        "graylog",
        &[
            ("fw_note", "text", None),
            ("http_url_analyzed", "keyword", None),
            ("user_name", "text", None),
            ("message", "keyword", None),
            ("source_ip", "ip", None),
        ],
    );
    // A declared `text` field is analysed, schema or not.
    let d = analysed("fw_note:/foo.*/");
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].severity, Severity::Warning);
    assert_eq!(
        d[0].message,
        "`fw_note` is analysed (tokenised and lower-cased), so a regex on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes"
    );
    assert_eq!(
        (d[0].range.start.character, d[0].range.end.character),
        (8, 15)
    );
    assert_eq!(analysed("fw_note:foo*").len(), 1);
    assert_eq!(analysed("user_name:adm*").len(), 1);
    // Any other declared type is not, even over a schema `text/standard` field.
    assert!(analysed("http_url_analyzed:/foo.*/").is_empty());
    assert!(analysed("source_ip:1*").is_empty());
    // The built-in message fields stay analysed whatever is declared.
    assert_eq!(analysed("message:/foo.*/").len(), 1);
    assert_eq!(analysed("full_message:foo*").len(), 1);
}

#[test]
fn a_declared_column_without_a_type_leaves_the_schemas_analyser() {
    let text = "[[logsources]]\nname = \"n\"\ndescription = \"d\"\nsystem = \"graylog\"\n\n[logsources.columns]\nhttp_url_analyzed = { description = \"x\" }\n";
    let _scope = opentide_core::datasets::scope_thread(Some(
        opentide_core::datasets::DeclaredDatasets::from_visibility(text).unwrap(),
    ));
    assert_eq!(
        only("http_url_analyzed:/foo.*/", codes::GRAYLOG_ANALYZED_FIELD).len(),
        1
    );
}

#[test]
fn hover_documents_a_declared_graylog_field() {
    let scope = declare(
        "graylog",
        &[
            ("fw_zone", "keyword", Some("Zone of the rule")),
            ("fw_bare", "long", None),
            ("source_ip", "keyword", Some("Overridden")),
            ("message", "keyword", Some("Not the message")),
        ],
    );
    let hover = |src: &str| hover_dialect(src, 2, Dialect::Graylog).expect("hover");
    assert_eq!(
        hover("fw_zone:a"),
        "**`fw_zone`** `keyword` (declared in visibility.toml, log source `Firewall`)\n\nZone of the rule"
    );
    assert_eq!(
        hover("fw_bare:1"),
        "**`fw_bare`** `long` (declared in visibility.toml, log source `Firewall`)"
    );
    // A declared field wins over the schema's; the built-in message fields do not lose.
    assert_eq!(
        hover("source_ip:a"),
        "**`source_ip`** `keyword` (declared in visibility.toml, log source `Firewall`)\n\nOverridden"
    );
    assert!(hover("message:a").contains("(Graylog message field)"));
    assert!(hover("_exists_:a").contains("`_exists_`"));
    // Another platform's declaration documents nothing.
    drop(scope);
    let _scope = declare("sentinel", &[("fw_zone", "string", None)]);
    assert_eq!(hover_dialect("fw_zone:a", 2, Dialect::Graylog), None);
}

#[test]
fn completion_offers_declared_graylog_fields_once() {
    let scope = declare(
        "graylog",
        &[
            ("fw_zone", "keyword", Some("Zone of the rule")),
            ("source_ip", "keyword", None),
            ("message", "text", None),
        ],
    );
    let items = completions_dialect("", 0, Dialect::Graylog);
    let named = |label: &str| {
        items
            .iter()
            .filter(|i| i.label == label)
            .collect::<Vec<_>>()
    };
    let zone = named("fw_zone");
    assert_eq!(zone.len(), 1);
    assert_eq!(zone[0].kind, CompletionKind::Property);
    assert_eq!(zone[0].detail.as_deref(), Some("keyword (visibility.toml)"));
    assert_eq!(
        zone[0].documentation.as_deref(),
        Some(
            "**`fw_zone`** `keyword` (declared in visibility.toml, log source `Firewall`)\n\nZone of the rule"
        )
    );
    // The declared field replaces the schema's, once.
    let ip = named("source_ip");
    assert_eq!(ip.len(), 1);
    assert_eq!(ip[0].detail.as_deref(), Some("keyword (visibility.toml)"));
    // A built-in message field keeps its own entry.
    let message = named("message");
    assert_eq!(message.len(), 1);
    assert_eq!(message[0].detail.as_deref(), Some("Graylog message field"));
    drop(scope);
    let none = completions_dialect("", 0, Dialect::Graylog);
    assert_eq!(items.len(), none.len() + 1);
    assert!(none.iter().all(|i| i.label != "fw_zone"));
    let ip = none.iter().find(|i| i.label == "source_ip").unwrap();
    assert_eq!(ip.detail.as_deref(), Some("ip (Graylog Schema)"));
}

/// Two `graylog` log sources, `A` then `B`, each declaring `fw_zone`.
fn two_sources(a: &str, b: &str) -> opentide_core::datasets::ThreadScope {
    let text = format!(
        "[[logsources]]\nname = \"A\"\ndescription = \"d\"\nsystem = \"graylog\"\n\n[logsources.columns]\nfw_zone = {{ {a} }}\n\n\
         [[logsources]]\nname = \"B\"\ndescription = \"d\"\nsystem = \"graylog\"\n\n[logsources.columns]\nfw_zone = {{ {b} }}\n"
    );
    opentide_core::datasets::scope_thread(Some(
        opentide_core::datasets::DeclaredDatasets::from_visibility(&text).unwrap(),
    ))
}

#[test]
fn the_first_log_source_that_declares_a_graylog_field_wins() {
    let _scope = two_sources(
        "type = \"keyword\", description = \"A\"",
        "type = \"text\", description = \"B\"",
    );
    let items = completions_dialect("", 0, Dialect::Graylog);
    let zone: Vec<_> = items.iter().filter(|i| i.label == "fw_zone").collect();
    assert_eq!(zone.len(), 1);
    assert_eq!(zone[0].detail.as_deref(), Some("keyword (visibility.toml)"));
    assert_eq!(
        zone[0].documentation.as_deref(),
        Some("**`fw_zone`** `keyword` (declared in visibility.toml, log source `A`)\n\nA")
    );
    assert_eq!(
        hover_dialect("fw_zone:a", 2, Dialect::Graylog).unwrap(),
        "**`fw_zone`** `keyword` (declared in visibility.toml, log source `A`)\n\nA"
    );
    // A's `keyword` decides: B's `text` does not make it analysed.
    assert!(only("fw_zone:/a.*/", codes::GRAYLOG_ANALYZED_FIELD).is_empty());
}

#[test]
fn a_first_declaration_without_a_type_still_wins_over_a_later_typed_one() {
    let _scope = two_sources("description = \"A\"", "type = \"text\"");
    assert_eq!(
        hover_dialect("fw_zone:a", 2, Dialect::Graylog).unwrap(),
        "**`fw_zone`** (declared in visibility.toml, log source `A`)\n\nA"
    );
    // No type from A: the schema decides, and it has no such field.
    assert!(only("fw_zone:/a.*/", codes::GRAYLOG_ANALYZED_FIELD).is_empty());
    let items = completions_dialect("", 0, Dialect::Graylog);
    let zone: Vec<_> = items.iter().filter(|i| i.label == "fw_zone").collect();
    assert_eq!(zone.len(), 1);
    assert_eq!(zone[0].detail.as_deref(), Some("visibility.toml"));
}

#[test]
fn graylog_schema_field_is_graylogs_alone() {
    for dialect in [Dialect::Elastic, Dialect::CarbonBlack] {
        let found = analyze_with("soruce_ip:1.1.1.1 AND user_nmae:a", dialect).diagnostics;
        assert!(
            found.iter().all(|d| d.code != codes::GRAYLOG_SCHEMA_FIELD),
            "{dialect:?}"
        );
    }
}

#[test]
fn graylog_hover_and_completion_know_the_schema() {
    let h = hover_dialect("user_name:a", 3, Dialect::Graylog).expect("hover");
    assert!(h.contains("`keyword`") && h.contains("`user` entity") && h.contains("loweronly"));
    let h = hover_dialect("source_ip:a", 3, Dialect::Graylog).expect("hover");
    assert!(h.contains("`ip`") && !h.contains("loweronly"), "{h}");
    // Elastic and Carbon Black do not document a schema field.
    for dialect in [Dialect::Elastic, Dialect::CarbonBlack] {
        assert_eq!(
            hover_dialect("user_name:a", 3, dialect),
            None,
            "{dialect:?}"
        );
    }
    let items = completions_dialect("", 0, Dialect::Graylog);
    for want in ["source_ip", "user_name", "pan_dev_group_level_1", "message"] {
        assert!(items.iter().any(|i| i.label == want), "{want}");
    }
    let item = items.iter().find(|i| i.label == "source_ip").unwrap();
    assert!(item.detail.as_deref().is_some_and(|d| d.contains("ip")));
    for dialect in [Dialect::Elastic, Dialect::CarbonBlack] {
        let items = completions_dialect("", 0, dialect);
        assert!(items.iter().all(|i| i.label != "source_ip"), "{dialect:?}");
    }
}

#[test]
fn graylog_follows_elastic_elsewhere() {
    let found = gl_codes("x:a and y:b");
    assert!(
        found
            .iter()
            .any(|(c, _)| c == codes::LUCENE_LOWERCASE_OPERATOR)
    );
    assert!(
        gl_codes("x:(a")
            .iter()
            .any(|(c, _)| c == codes::LUCENE_PARSE_ERROR)
    );
    assert!(
        gl_codes("x:b~1.5")
            .iter()
            .any(|(c, s)| c == codes::LUCENE_FUZZY && *s == Severity::Error)
    );
    assert!(
        gl_codes("x:\\u12")
            .iter()
            .any(|(c, _)| c == codes::LUCENE_ESCAPE)
    );
    // No Kibana KQL or Carbon Black advice.
    assert!(
        gl_codes("a:1 and b >= 2")
            .iter()
            .all(|(c, _)| c != codes::LUCENE_LOOKS_LIKE_KUERY)
    );
    assert!(gl_codes("_exists_:x").is_empty());
    let d = only("user:alice bob", codes::LUCENE_BARE_TERM);
    assert!(d[0].message.contains("Graylog"), "{}", d[0].message);
}

#[test]
fn graylog_hover_and_completion() {
    let h = hover_dialect("message:x", 2, Dialect::Graylog).expect("hover");
    assert!(h.contains("Analysed"), "{h}");
    assert!(hover_dialect("a:1 AND b:2", 5, Dialect::Graylog).is_some());
    let items = completions_dialect("EventID:1 AND ", 14, Dialect::Graylog);
    let labels: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
    for want in ["AND", "EventID", "source", "full_message", "_exists_"] {
        assert!(labels.contains(&want), "{want}: {labels:?}");
    }
}

#[test]
fn hover_and_completion() {
    let h = hover("a:1 AND b:2", 5).expect("hover");
    assert!(h.contains("AND"));
    assert!(completions("a:1 ", 4).iter().any(|i| i.label == "AND"));
}

#[test]
fn an_offset_inside_a_character_is_answered_empty() {
    // A cursor inside a decoded escape (`\u00e9` in a double-quoted Tide
    // query) can reach the engine as the second byte of `\u{e9}`.
    let src = "user.name:\u{e9} AND host.name:x";
    let inside = src.find('\u{e9}').unwrap() + 1;
    assert!(completions(src, inside).is_empty());
    assert_eq!(hover(src, inside), None);
    for dialect in [Dialect::Elastic, Dialect::Graylog, Dialect::CarbonBlack] {
        assert!(completions_dialect(src, inside, dialect).is_empty());
        assert_eq!(hover_dialect(src, inside, dialect), None);
    }
}

/// Queries with multi-byte text in every place the crate cuts: parse
/// errors (a missing `)`, `TO`, bracket, bound or clause, an unclosed
/// phrase or regexp), fuzziness, range operators, regexps and their
/// intervals, the lexer's terms and operators. The ranges are checked in
/// debug builds (`cut`).
const MULTI_BYTE: &[&str] = &[
    "é😀:(é OR 😀 AND (é😀 NOT x) é:[é TO 😀] é:{😀 TO *} é:[é 😀] é:[é TO",
    "é:\"😀 é\"~é😀 é~😀 😀~2 é:>😀 é:>= 😀 é:/é😀\\/[é-😀]<1-é>/ /😀",
    "é😀:AND 😀: é:\"😀 +é -😀 !é é^😀 😀\\ é😀:/<é😀>/ é:/(é)<-😀/ é:[😀 TO é}",
    "(é😀 😀:é\\😀* é😀? \"é😀",
];

#[test]
fn multi_byte_text_is_read_whole_everywhere() {
    for query in MULTI_BYTE {
        for dialect in [Dialect::Elastic, Dialect::CarbonBlack, Dialect::Graylog] {
            let result = analyze_with(query, dialect);
            for token in &result.tokens {
                assert!(
                    query.get(token.span.start..token.span.end).is_some(),
                    "{query}"
                );
            }
            for (offset, _) in query.char_indices().chain([(query.len(), ' ')]) {
                let _ = hover_dialect(query, offset, dialect);
                let _ = completions_dialect(query, offset, dialect);
                let _ = analyze_with(query.get(..offset).unwrap(), dialect);
            }
        }
        let _ = fields(query);
    }
}

#[test]
fn cut_reads_a_range_on_char_boundaries() {
    assert_eq!(cut("é😀x", 0, 2), "é");
    assert_eq!(cut("é😀x", 2, 7), "😀x");
    assert_eq!(cut("é😀x", 7, 7), "");
}

#[test]
fn a_missing_bracket_after_multi_byte_text_is_named() {
    let message = |query: &str| {
        analyze(query)
            .diagnostics
            .into_iter()
            .map(|d| d.message)
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert!(
        message("é:[é😀 TO 😀").contains("missing `]`"),
        "{}",
        message("é:[é😀 TO 😀")
    );
    assert!(
        message("é:{é😀 TO 😀").contains("missing `}`"),
        "{}",
        message("é:{é😀 TO 😀")
    );
}

fn shown(src: &str, dialect: Dialect) -> Vec<String> {
    analyze_with(src, dialect)
        .diagnostics
        .iter()
        .map(|d| {
            format!(
                "{} {:?} {}:{}-{}:{} {}{}",
                d.code,
                d.severity,
                d.range.start.line,
                d.range.start.character,
                d.range.end.line,
                d.range.end.character,
                d.message,
                d.suggestion
                    .as_ref()
                    .map_or(String::new(), |s| format!(" => {s}"))
            )
        })
        .collect()
}

type Case = (&'static str, Dialect, &'static [&'static str]);

fn check_all(cases: &[Case]) {
    for (src, dialect, expected) in cases {
        assert_eq!(shown(src, *dialect), *expected, "{src:?} in {dialect:?}");
    }
}

const PARSE_ERRORS_SAY_WHAT_IS_MISSING_AND_WHERE: &[Case] = &[
    (
        "ab:(cd",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:6-0:6 Lucene syntax error: missing `)`"],
    ),
    (
        "ab:(cd   ",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:6-0:6 Lucene syntax error: missing `)`"],
    ),
    (
        "ab:[1 2]",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:5-0:6 Lucene syntax error: missing `TO`",
            "lucene_bare_term Hint 0:6-0:7 `2` has no field, so Elasticsearch searches it in every field; to search `ab` for both, write `ab:([1 2)`",
        ],
    ),
    (
        "ab:[10 TO 50",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:12-0:12 Lucene syntax error: missing `]`"],
    ),
    (
        "ab:{10 TO 50",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:12-0:12 Lucene syntax error: missing `}`"],
    ),
    (
        "ab:[10 TO] x",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:9-0:10 Lucene syntax error: a range bound is missing (`[a TO b]`; `*` for an open end)",
            "lucene_bare_term Hint 0:11-0:12 `x` has no field, so Elasticsearch searches it in every field; to search `ab` for both, write `ab:([10 TO] x)`",
        ],
    ),
    (
        "ab:AND",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:3-0:6 Lucene syntax error: `AND` is an operator, so a clause is missing after `ab:`; quote it (`\"AND\"`) to search the word",
        ],
    ),
    (
        "ab:(AND) x",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:4-0:7 Lucene syntax error near `AND`",
            "lucene_bare_term Hint 0:9-0:10 `x` has no field, so Elasticsearch searches it in every field; to search `ab` for both, write `ab:((AND) x)`",
        ],
    ),
    (
        "xy:  OR zz",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:5-0:7 Lucene syntax error: `OR` is an operator, so a clause is missing after `xy:`; quote it (`\"OR\"`) to search the word",
        ],
    ),
    (
        "ab AND",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:6-0:6 Lucene syntax error: a clause is missing after `AND`"],
    ),
    (
        "ab AND NOT",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:10-0:10 Lucene syntax error: a clause is missing after `NOT`",
        ],
    ),
    (
        "AND",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:0-0:3 Lucene syntax error near `AND`"],
    ),
    (
        "ab )",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:3-0:4 Lucene syntax error near `)`"],
    ),
    (
        "ab ) cd",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:3-0:4 Lucene syntax error near `)`"],
    ),
    (
        "a:b ^ c",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:4-0:5 Lucene syntax error near `^`"],
    ),
    (
        "ab \"cd",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:3-0:6 Lucene syntax error: a quoted phrase is never closed"],
    ),
    (
        "ab:\"cd ef",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:3-0:9 Lucene syntax error: a quoted phrase is never closed"],
    ),
    (
        "ab /cd ef",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:3-0:9 `/` starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value",
        ],
    ),
    (
        "ab:/cd ef",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:3-0:9 `/` starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value",
        ],
    ),
    (
        "ab(/cd ef",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:3-0:9 `/` starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value",
        ],
    ),
    (
        "ab/cd ef",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:2-0:8 `/` inside a value starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value",
        ],
    ),
    (
        "é /cd",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:2-0:5 `/` starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value",
        ],
    ),
    (
        "é:(cd",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:5-0:5 Lucene syntax error: missing `)`"],
    ),
    (
        "ab:(cd\nef:(gh",
        Dialect::Elastic,
        &["lucene_parse_error Error 1:6-1:6 Lucene syntax error: missing `)`"],
    ),
    (
        "(((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:192-0:192 Lucene syntax error: missing `)`"],
    ),
    (
        "ab\ncd:(ef",
        Dialect::CarbonBlack,
        &["lucene_parse_error Error 1:6-1:6 Lucene syntax error: missing `)`"],
    ),
    (
        "ab\ncd:(ef",
        Dialect::Graylog,
        &["lucene_parse_error Error 1:6-1:6 Lucene syntax error: missing `)`"],
    ),
];

#[test]
fn parse_errors_say_what_is_missing_and_where() {
    check_all(PARSE_ERRORS_SAY_WHAT_IS_MISSING_AND_WHERE);
}

const A_LOWERCASE_OPERATOR_BETWEEN_TWO_CLAUSES_IS_A_TERM: &[Case] = &[
    (
        "ab and cd",
        Dialect::Elastic,
        &[
            "lucene_lowercase_operator Warning 0:3-0:6 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
        ],
    ),
    (
        "ab or NOT cd",
        Dialect::Elastic,
        &[
            "lucene_lowercase_operator Warning 0:3-0:5 `or` is a search term in Lucene, not an operator; operators are upper case (`OR`) => OR",
        ],
    ),
    ("ab and", Dialect::Elastic, &[]),
    ("not ab", Dialect::Elastic, &[]),
    (
        "ab Or cd aNd ef",
        Dialect::Elastic,
        &[
            "lucene_lowercase_operator Warning 0:3-0:5 `Or` is a search term in Lucene, not an operator; operators are upper case (`OR`) => OR",
            "lucene_lowercase_operator Warning 0:9-0:12 `aNd` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
        ],
    ),
];

#[test]
fn a_lowercase_operator_between_two_clauses_is_a_term() {
    check_all(A_LOWERCASE_OPERATOR_BETWEEN_TWO_CLAUSES_IS_A_TERM);
}

const AND_WITH_OR_AT_ONE_LEVEL_IS_REPORTED_AT_THE_FIRST_OR: &[Case] = &[
    (
        "a OR b AND c",
        Dialect::Elastic,
        &[
            "lucene_mixed_operators Warning 0:2-0:4 Lucene has no AND/OR precedence (`a OR b AND c` means `a +b +c`); add parentheses",
        ],
    ),
    (
        "a AND b OR c OR d",
        Dialect::Elastic,
        &[
            "lucene_mixed_operators Warning 0:8-0:10 Lucene has no AND/OR precedence (`a OR b AND c` means `a +b +c`); add parentheses",
        ],
    ),
    (
        "xx yy AND zz OR ww",
        Dialect::Elastic,
        &[
            "lucene_mixed_operators Warning 0:13-0:15 Lucene has no AND/OR precedence (`a OR b AND c` means `a +b +c`); add parentheses",
        ],
    ),
];

#[test]
fn and_with_or_at_one_level_is_reported_at_the_first_or() {
    check_all(AND_WITH_OR_AT_ONE_LEVEL_IS_REPORTED_AT_THE_FIRST_OR);
}

const A_KQL_COMPARISON_IS_THREE_TERMS: &[Case] = &[
    (
        "size >= 10",
        Dialect::Elastic,
        &[
            "lucene_kuery_syntax Warning 0:5-0:7 `size >=` is KQL; Lucene searches `>=` as a term. Write `size:>=value`",
        ],
    ),
    (
        "size > 10 AND len < 5 AND k <= 1",
        Dialect::Elastic,
        &[
            "lucene_kuery_syntax Warning 0:5-0:6 `size >` is KQL; Lucene searches `>` as a term. Write `size:>value`",
            "lucene_kuery_syntax Warning 0:18-0:19 `len <` is KQL; Lucene searches `<` as a term. Write `len:<value`",
            "lucene_kuery_syntax Warning 0:28-0:30 `k <=` is KQL; Lucene searches `<=` as a term. Write `k:<=value`",
        ],
    ),
    ("size ab 10", Dialect::Elastic, &[]),
];

#[test]
fn a_kql_comparison_is_three_terms() {
    check_all(A_KQL_COMPARISON_IS_THREE_TERMS);
}

const WHITESPACE_OTHER_THAN_A_SPACE_IN_A_RANGE_IS_AN_ERROR: &[Case] = &[
    (
        "x:[1 TO\n5]",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:7-1:0 Lucene allows only spaces inside a range; a tab or newline joins `TO` to a bound",
        ],
    ),
    (
        "x:[1\tTO 5]",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:7-0:8 Lucene syntax error: missing `TO`",
            "lucene_bare_term Hint 0:8-0:9 `5` has no field, so Elasticsearch searches it in every field; to search `x` for both, write `x:([1\tTO 5)`",
            "lucene_parse_error Error 0:4-0:5 Lucene allows only spaces inside a range; a tab or newline joins `TO` to a bound",
        ],
    ),
    ("x:[\"a\nb\" TO 5]", Dialect::Elastic, &[]),
    (
        "x:[\"a b\" TO\r5]",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:11-1:0 Lucene allows only spaces inside a range; a tab or newline joins `TO` to a bound",
        ],
    ),
    (
        "zz x:[1 TO\n5]",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:10-1:0 Lucene allows only spaces inside a range; a tab or newline joins `TO` to a bound",
        ],
    ),
];

#[test]
fn whitespace_other_than_a_space_in_a_range_is_an_error() {
    check_all(WHITESPACE_OTHER_THAN_A_SPACE_IN_A_RANGE_IS_AN_ERROR);
}

const A_TERM_AFTER_A_FIELD_CLAUSE_HAS_NO_FIELD: &[Case] = &[
    (
        "size:>= 10",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:8-0:10 `10` has no field, so Elasticsearch searches it in every field; to search `size` for both, write `size:(>= 10)`",
            "lucene_range_operator Warning 0:5-0:10 `size:>=` needs its value without a space (`size:>=10`); as written, Elasticsearch searches `size` for the text `>=` and the next word in every field => >=10",
        ],
    ),
    (
        "a:b c",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:4-0:5 `c` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(b c)`",
        ],
    ),
    (
        "a:b c",
        Dialect::CarbonBlack,
        &[
            "lucene_bare_term Warning 0:4-0:5 `c` has no field, so Carbon Black searches its default fields and requires it; to search `a` for both, write `a:(b c)`",
        ],
    ),
    (
        "a:b c",
        Dialect::Graylog,
        &[
            "lucene_bare_term Hint 0:4-0:5 `c` has no field, so Graylog searches it in every field; to search `a` for both, write `a:(b c)`",
        ],
    ),
    ("a:b AND c", Dialect::Elastic, &[]),
    (
        "a:b and c",
        Dialect::Elastic,
        &[
            "lucene_lowercase_operator Warning 0:4-0:7 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
        ],
    ),
    ("a:b >= c", Dialect::Elastic, &[]),
    (
        "a:b \"c d\"",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:4-0:9 `\"c d\"` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(b \"c d\")`",
        ],
    ),
    ("a:b OR c", Dialect::Elastic, &[]),
    ("a:b NOT c", Dialect::Elastic, &[]),
    ("a:b <= c", Dialect::Elastic, &[]),
    ("a:b < c", Dialect::Elastic, &[]),
    ("a:b > c", Dialect::Elastic, &[]),
];

#[test]
fn a_term_after_a_field_clause_has_no_field() {
    check_all(A_TERM_AFTER_A_FIELD_CLAUSE_HAS_NO_FIELD);
}

const A_SLASH_GLUED_TO_A_TERM_STARTS_A_REGEXP: &[Case] = &[
    (
        "a/b/c",
        Dialect::Elastic,
        &[
            "lucene_unescaped_slash Warning 0:1-0:4 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value",
        ],
    ),
    ("a /b/ c", Dialect::Elastic, &[]),
    (
        "path:/var/log",
        Dialect::Elastic,
        &[
            "lucene_unescaped_slash Warning 0:5-0:10 `/var/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value",
        ],
    ),
    (
        "x /b/c",
        Dialect::Elastic,
        &[
            "lucene_unescaped_slash Warning 0:2-0:5 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value",
        ],
    ),
    ("/b/ c", Dialect::Elastic, &[]),
    (
        "/b/c",
        Dialect::Elastic,
        &[
            "lucene_unescaped_slash Warning 0:0-0:3 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value",
        ],
    ),
    (
        "a:/b/ c",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:6-0:7 `c` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(/b/ c)`",
        ],
    ),
    (
        "a:/b/c",
        Dialect::Elastic,
        &[
            "lucene_unescaped_slash Warning 0:2-0:5 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value",
        ],
    ),
    (
        "zz a:/b/c",
        Dialect::Elastic,
        &[
            "lucene_unescaped_slash Warning 0:5-0:8 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value",
        ],
    ),
    (
        "zz/b/",
        Dialect::Elastic,
        &[
            "lucene_unescaped_slash Warning 0:2-0:5 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value",
        ],
    ),
    (
        "a:b/c/",
        Dialect::Elastic,
        &[
            "lucene_unescaped_slash Warning 0:3-0:6 `/c/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value",
        ],
    ),
    (
        "zz a:/b/ x",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:9-0:10 `x` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(/b/ x)`",
        ],
    ),
    (
        "a:b c:/d/ e",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:10-0:11 `e` has no field, so Elasticsearch searches it in every field; to search `c` for both, write `c:(/d/ e)`",
        ],
    ),
    ("a:b c:/d/", Dialect::Elastic, &[]),
    (
        "a:b c:/d/e",
        Dialect::Elastic,
        &[
            "lucene_unescaped_slash Warning 0:6-0:9 `/d/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value",
        ],
    ),
];

#[test]
fn a_slash_glued_to_a_term_starts_a_regexp() {
    check_all(A_SLASH_GLUED_TO_A_TERM_STARTS_A_REGEXP);
}

const A_WILDCARD_IN_A_FIELD_NAME_IS_AN_ERROR_WITH_ITS_ESCAPE_AS_THE_FIX: &[Case] = &[
    (
        "book.*:x",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:0-0:6 Lucene rejects `*` or `?` in a field name; escape it (`book.\\*:`) => book.\\*",
        ],
    ),
    (
        "bo?k:x",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:0-0:4 Lucene rejects `*` or `?` in a field name; escape it (`book.\\*:`) => bo\\?k",
        ],
    ),
    (
        "a*b?:x",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:0-0:4 Lucene rejects `*` or `?` in a field name; escape it (`book.\\*:`) => a\\*b\\?",
        ],
    ),
    ("book.\\*:x", Dialect::Elastic, &[]),
    ("ab:cd*", Dialect::Elastic, &[]),
    ("*:x", Dialect::Elastic, &[]),
];

#[test]
fn a_wildcard_in_a_field_name_is_an_error_with_its_escape_as_the_fix() {
    check_all(A_WILDCARD_IN_A_FIELD_NAME_IS_AN_ERROR_WITH_ITS_ESCAPE_AS_THE_FIX);
}

const A_ONE_SIDED_RANGE_WITH_A_SPACE_IS_SEARCHED_AS_TEXT: &[Case] = &[
    ("size:>10", Dialect::Elastic, &[]),
    ("size:>10", Dialect::Graylog, &[]),
    (
        "size:> 10",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:7-0:9 `10` has no field, so Elasticsearch searches it in every field; to search `size` for both, write `size:(> 10)`",
            "lucene_range_operator Warning 0:5-0:9 `size:>` needs its value without a space (`size:>10`); as written, Elasticsearch searches `size` for the text `>` and the next word in every field => >10",
        ],
    ),
    (
        "size:> 10",
        Dialect::Graylog,
        &[
            "lucene_bare_term Hint 0:7-0:9 `10` has no field, so Graylog searches it in every field; to search `size` for both, write `size:(> 10)`",
            "lucene_range_operator Warning 0:5-0:9 `size:>` needs its value without a space (`size:>10`); as written, Elasticsearch searches `size` for the text `>` and the next word in every field => >10",
        ],
    ),
    (
        "size:>= 10 x",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:8-0:10 `10` has no field, so Elasticsearch searches it in every field; to search `size` for both, write `size:(>= 10)`",
            "lucene_range_operator Warning 0:5-0:10 `size:>=` needs its value without a space (`size:>=10`); as written, Elasticsearch searches `size` for the text `>=` and the next word in every field => >=10",
        ],
    ),
    (
        "size:>= 10 x",
        Dialect::Graylog,
        &[
            "lucene_bare_term Hint 0:8-0:10 `10` has no field, so Graylog searches it in every field; to search `size` for both, write `size:(>= 10)`",
            "lucene_range_operator Warning 0:5-0:10 `size:>=` needs its value without a space (`size:>=10`); as written, Elasticsearch searches `size` for the text `>=` and the next word in every field => >=10",
        ],
    ),
    (
        "a:<  10",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:5-0:7 `10` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(< 10)`",
            "lucene_range_operator Warning 0:2-0:7 `a:<` needs its value without a space (`a:<10`); as written, Elasticsearch searches `a` for the text `<` and the next word in every field => <10",
        ],
    ),
    (
        "a:<  10",
        Dialect::Graylog,
        &[
            "lucene_bare_term Hint 0:5-0:7 `10` has no field, so Graylog searches it in every field; to search `a` for both, write `a:(< 10)`",
            "lucene_range_operator Warning 0:2-0:7 `a:<` needs its value without a space (`a:<10`); as written, Elasticsearch searches `a` for the text `<` and the next word in every field => <10",
        ],
    ),
    (
        "a:< 10",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:4-0:6 `10` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(< 10)`",
            "lucene_range_operator Warning 0:2-0:6 `a:<` needs its value without a space (`a:<10`); as written, Elasticsearch searches `a` for the text `<` and the next word in every field => <10",
        ],
    ),
    (
        "a:< 10",
        Dialect::Graylog,
        &[
            "lucene_bare_term Hint 0:4-0:6 `10` has no field, so Graylog searches it in every field; to search `a` for both, write `a:(< 10)`",
            "lucene_range_operator Warning 0:2-0:6 `a:<` needs its value without a space (`a:<10`); as written, Elasticsearch searches `a` for the text `<` and the next word in every field => <10",
        ],
    ),
    (
        "a:<=\n10",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 1:0-1:2 `10` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(<= 10)`",
            "lucene_range_operator Warning 0:2-1:2 `a:<=` needs its value without a space (`a:<=10`); as written, Elasticsearch searches `a` for the text `<=` and the next word in every field => <=10",
        ],
    ),
    (
        "a:<=\n10",
        Dialect::Graylog,
        &[
            "lucene_bare_term Hint 1:0-1:2 `10` has no field, so Graylog searches it in every field; to search `a` for both, write `a:(<= 10)`",
            "lucene_range_operator Warning 0:2-1:2 `a:<=` needs its value without a space (`a:<=10`); as written, Elasticsearch searches `a` for the text `<=` and the next word in every field => <=10",
        ],
    ),
    (
        "a:> (b)",
        Dialect::Elastic,
        &[
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`",
        ],
    ),
    (
        "a:> (b)",
        Dialect::Graylog,
        &[
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`",
        ],
    ),
    (
        "a:> b:c",
        Dialect::Elastic,
        &[
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`",
        ],
    ),
    (
        "a:> b:c",
        Dialect::Graylog,
        &[
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`",
        ],
    ),
    ("a:b", Dialect::Elastic, &[]),
    ("a:b", Dialect::Graylog, &[]),
    ("a:\"x\"", Dialect::Elastic, &[]),
    ("a:\"x\"", Dialect::Graylog, &[]),
    (
        "a:>",
        Dialect::Elastic,
        &[
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`",
        ],
    ),
    (
        "a:>",
        Dialect::Graylog,
        &[
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`",
        ],
    ),
    (
        "zz a:>= 10 AND b:1",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:8-0:10 `10` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(>= 10)`",
            "lucene_range_operator Warning 0:5-0:10 `a:>=` needs its value without a space (`a:>=10`); as written, Elasticsearch searches `a` for the text `>=` and the next word in every field => >=10",
        ],
    ),
    (
        "zz a:>= 10 AND b:1",
        Dialect::Graylog,
        &[
            "lucene_bare_term Hint 0:8-0:10 `10` has no field, so Graylog searches it in every field; to search `a` for both, write `a:(>= 10)`",
            "lucene_range_operator Warning 0:5-0:10 `a:>=` needs its value without a space (`a:>=10`); as written, Elasticsearch searches `a` for the text `>=` and the next word in every field => >=10",
        ],
    ),
    (
        "a:>10",
        Dialect::CarbonBlack,
        &[
            "lucene_elasticsearch_only Warning 0:2-0:5 `a:>10` is Elasticsearch's one-sided range; Carbon Black searches `>10` as text. Use `{10 TO *}`",
        ],
    ),
    ("a:>", Dialect::CarbonBlack, &[]),
    (
        "a:<=5",
        Dialect::CarbonBlack,
        &[
            "lucene_elasticsearch_only Warning 0:2-0:5 `a:<=5` is Elasticsearch's one-sided range; Carbon Black searches `<=5` as text. Use `[* TO 5]`",
        ],
    ),
    ("a:5", Dialect::CarbonBlack, &[]),
    ("a:x>y", Dialect::CarbonBlack, &[]),
    (
        "a:>= 10",
        Dialect::CarbonBlack,
        &[
            "lucene_bare_term Warning 0:5-0:7 `10` has no field, so Carbon Black searches its default fields and requires it; to search `a` for both, write `a:(>= 10)`",
            "lucene_elasticsearch_only Warning 0:2-0:4 `a:>=` is Elasticsearch's one-sided range; Carbon Black searches `>=` as text. Use `[value TO *]`",
        ],
    ),
    (
        "a:<5 b",
        Dialect::CarbonBlack,
        &[
            "lucene_bare_term Warning 0:5-0:6 `b` has no field, so Carbon Black searches its default fields and requires it; to search `a` for both, write `a:(<5 b)`",
            "lucene_elasticsearch_only Warning 0:2-0:4 `a:<5` is Elasticsearch's one-sided range; Carbon Black searches `<5` as text. Use `{* TO 5}`",
        ],
    ),
];

#[test]
fn a_one_sided_range_with_a_space_is_searched_as_text() {
    check_all(A_ONE_SIDED_RANGE_WITH_A_SPACE_IS_SEARCHED_AS_TEXT);
}

const CARBON_BLACK_READS_ELASTICSEARCH_FIELD_SYNTAX_LITERALLY: &[Case] = &[
    (
        "_exists_:x",
        Dialect::CarbonBlack,
        &[
            "lucene_elasticsearch_only Warning 0:0-0:8 `_exists_:field` is Elasticsearch syntax; Carbon Black searches a field named `_exists_`. Use `field:*`",
        ],
    ),
    (
        "a\\*b:x",
        Dialect::CarbonBlack,
        &[
            "lucene_elasticsearch_only Warning 0:0-0:4 `\\*` in a field name is an Elasticsearch field pattern; Carbon Black reads a literal field name",
        ],
    ),
    (
        "a\\?b:x",
        Dialect::CarbonBlack,
        &[
            "lucene_elasticsearch_only Warning 0:0-0:4 `\\*` in a field name is an Elasticsearch field pattern; Carbon Black reads a literal field name",
        ],
    ),
    ("ab:x", Dialect::CarbonBlack, &[]),
    ("_exists_x:y", Dialect::CarbonBlack, &[]),
    (
        "a*:x",
        Dialect::CarbonBlack,
        &[
            "lucene_parse_error Error 0:0-0:2 Lucene rejects `*` or `?` in a field name; escape it (`book.\\*:`) => a\\*",
        ],
    ),
    ("_exists_:x", Dialect::Elastic, &[]),
    ("_exists_:x", Dialect::Graylog, &[]),
    ("a\\*b:x", Dialect::Elastic, &[]),
    ("a\\*b:x", Dialect::Graylog, &[]),
];

#[test]
fn carbon_black_reads_elasticsearch_field_syntax_literally() {
    check_all(CARBON_BLACK_READS_ELASTICSEARCH_FIELD_SYNTAX_LITERALLY);
}

const ELASTICSEARCH_FUZZINESS_IS_ZERO_ONE_TWO_OR_AUTO: &[Case] = &[
    ("ab~", Dialect::Elastic, &[]),
    ("ab~0", Dialect::Elastic, &[]),
    ("ab~1", Dialect::Elastic, &[]),
    ("ab~2", Dialect::Elastic, &[]),
    (
        "ab~3",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:4 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~3`; use `~2` or `~AUTO`",
        ],
    ),
    (
        "ab~-1",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~-1`; use `~2` or `~AUTO`",
        ],
    ),
    (
        "ab~0.5",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects a fractional fuzziness (`~0.5`); use `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    ("ab~1.0", Dialect::Elastic, &[]),
    ("ab~2.0", Dialect::Elastic, &[]),
    (
        "ab~1.5",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects a fractional fuzziness (`~1.5`); use `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    ("ab~AUTO", Dialect::Elastic, &[]),
    ("ab~auto", Dialect::Elastic, &[]),
    (
        "ab~x",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:4 Elasticsearch rejects the fuzziness `x`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    ("ab~+1", Dialect::Elastic, &[]),
    ("ab~1f", Dialect::Elastic, &[]),
    ("ab~1D", Dialect::Elastic, &[]),
    ("ab~1e0", Dialect::Elastic, &[]),
    (
        "ab~1e1",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~1e1`; use `~2` or `~AUTO`",
        ],
    ),
    (
        "ab~1E-1",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:7 Elasticsearch rejects a fractional fuzziness (`~1E-1`); use `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    (
        "ab~.5",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch rejects a fractional fuzziness (`~.5`); use `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    (
        "ab~5.",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~5.`; use `~2` or `~AUTO`",
        ],
    ),
    (
        "ab~.",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:4 Elasticsearch rejects the fuzziness `.`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    (
        "ab~1e",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch rejects the fuzziness `1e`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    (
        "ab~1e+",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects the fuzziness `1e+`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    (
        "ab~e1",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch rejects the fuzziness `e1`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    (
        "ab~1.2.3",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:8 Elasticsearch rejects the fuzziness `1.2.3`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    (
        "ab~NaN",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects the fuzziness `NaN`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    ("ab~0x1", Dialect::Elastic, &[]),
    ("ab~-0x1", Dialect::Elastic, &[]),
    (
        "ab~-F",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch rejects the fuzziness `-F`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    (
        "ab~1ff",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects the fuzziness `1ff`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    (
        "ab~1e1x",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:7 Elasticsearch rejects the fuzziness `1e1x`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    ("ab~00001", Dialect::Elastic, &[]),
    ("ab~-0.5", Dialect::Elastic, &[]),
    ("ab~1.000", Dialect::Elastic, &[]),
    (
        "ab~2.5e0",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:2-0:8 Elasticsearch rejects a fractional fuzziness (`~2.5e0`); use `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    ("\"a b\"~3", Dialect::Elastic, &[]),
    (
        "ab~2 cd~9",
        Dialect::Elastic,
        &[
            "lucene_fuzzy Error 0:7-0:9 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~9`; use `~2` or `~AUTO`",
        ],
    ),
    (
        "ab~3",
        Dialect::Graylog,
        &[
            "lucene_fuzzy Error 0:2-0:4 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~3`; use `~2` or `~AUTO`",
        ],
    ),
    (
        "ab~x",
        Dialect::Graylog,
        &[
            "lucene_fuzzy Error 0:2-0:4 Elasticsearch rejects the fuzziness `x`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
    (
        "ab~0.5",
        Dialect::Graylog,
        &[
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects a fractional fuzziness (`~0.5`); use `~0`, `~1`, `~2`, or `~AUTO`",
        ],
    ),
];

#[test]
fn elasticsearch_fuzziness_is_zero_one_two_or_auto() {
    check_all(ELASTICSEARCH_FUZZINESS_IS_ZERO_ONE_TWO_OR_AUTO);
}

const CARBON_BLACK_FUZZINESS_IS_A_LUCENE_EDIT_DISTANCE: &[Case] = &[
    ("ab~", Dialect::CarbonBlack, &[]),
    ("ab~0", Dialect::CarbonBlack, &[]),
    ("ab~1", Dialect::CarbonBlack, &[]),
    ("ab~2", Dialect::CarbonBlack, &[]),
    ("ab~2.0", Dialect::CarbonBlack, &[]),
    (
        "ab~3",
        Dialect::CarbonBlack,
        &["lucene_fuzzy Warning 0:2-0:4 Lucene allows at most 2 edits; `~3` is searched as `~2`"],
    ),
    (
        "ab~2.5",
        Dialect::CarbonBlack,
        &[
            "lucene_fuzzy Warning 0:2-0:6 Lucene rejects a fractional edit distance; use `~1` or `~2`",
        ],
    ),
    (
        "ab~1.5",
        Dialect::CarbonBlack,
        &[
            "lucene_fuzzy Warning 0:2-0:6 Lucene rejects a fractional edit distance; use `~1` or `~2`",
        ],
    ),
    ("ab~1.0", Dialect::CarbonBlack, &[]),
    ("ab~0.5", Dialect::CarbonBlack, &[]),
    ("ab~0.0", Dialect::CarbonBlack, &[]),
    (
        "ab~-1",
        Dialect::CarbonBlack,
        &[
            "lucene_fuzzy Warning 0:2-0:5 a fuzzy edit distance cannot be negative; Lucene rejects the query",
        ],
    ),
    ("ab~-0", Dialect::CarbonBlack, &[]),
    (
        "ab~-0.5",
        Dialect::CarbonBlack,
        &[
            "lucene_fuzzy Warning 0:2-0:7 a fuzzy edit distance cannot be negative; Lucene rejects the query",
        ],
    ),
    ("ab~x", Dialect::CarbonBlack, &[]),
    (
        "ab~100",
        Dialect::CarbonBlack,
        &["lucene_fuzzy Warning 0:2-0:6 Lucene allows at most 2 edits; `~100` is searched as `~2`"],
    ),
    ("\"a b\"~3", Dialect::CarbonBlack, &[]),
];

#[test]
fn carbon_black_fuzziness_is_a_lucene_edit_distance() {
    check_all(CARBON_BLACK_FUZZINESS_IS_A_LUCENE_EDIT_DISTANCE);
}

const A_REGEXP_PROBLEM_IS_A_WARNING_WITHOUT_A_FIELD: &[Case] = &[
    (
        "a:/(ab/",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
    (
        "a:/(ab/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
    (
        "a:/(ab/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:2-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
    (
        "/(ab/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:0-0:5 invalid Lucene regular expression: the group opened at position 0 is never closed; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing",
        ],
    ),
    (
        "/(ab/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:0-0:5 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
    (
        "/(ab/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:0-0:5 invalid Lucene regular expression: the group opened at position 0 is never closed; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing",
        ],
    ),
    (
        "a:/ab)/",
        Dialect::Elastic,
        &["lucene_regexp Error 0:5-0:6 invalid Lucene regular expression: unexpected `)`"],
    ),
    (
        "a:/ab)/",
        Dialect::Graylog,
        &["lucene_regexp Error 0:5-0:6 invalid Lucene regular expression: unexpected `)`"],
    ),
    (
        "a:/ab)/",
        Dialect::CarbonBlack,
        &["lucene_regexp Warning 0:5-0:6 invalid Lucene regular expression: unexpected `)`"],
    ),
    (
        "/ab)/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:3-0:4 invalid Lucene regular expression: unexpected `)`; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing",
        ],
    ),
    (
        "/ab)/",
        Dialect::Graylog,
        &["lucene_regexp Error 0:3-0:4 invalid Lucene regular expression: unexpected `)`"],
    ),
    (
        "/ab)/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:3-0:4 invalid Lucene regular expression: unexpected `)`; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing",
        ],
    ),
    (
        "a:/é(/",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:2-0:6 invalid Lucene regular expression: the expression ends too early",
        ],
    ),
    (
        "a:/é(/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:2-0:6 invalid Lucene regular expression: the expression ends too early",
        ],
    ),
    (
        "a:/é(/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:2-0:6 invalid Lucene regular expression: the expression ends too early",
        ],
    ),
    (
        "éé:/ab{/",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:3-0:8 invalid Lucene regular expression: `{` must be followed by a number (`{n}`, `{n,}`, or `{n,m}`)",
        ],
    ),
    (
        "éé:/ab{/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:3-0:8 invalid Lucene regular expression: `{` must be followed by a number (`{n}`, `{n,}`, or `{n,m}`)",
        ],
    ),
    (
        "éé:/ab{/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:3-0:8 invalid Lucene regular expression: `{` must be followed by a number (`{n}`, `{n,}`, or `{n,m}`)",
        ],
    ),
    (
        "a:/[ab/",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: expected `]` to close the character class",
        ],
    ),
    (
        "a:/[ab/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: expected `]` to close the character class",
        ],
    ),
    (
        "a:/[ab/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:2-0:7 invalid Lucene regular expression: expected `]` to close the character class",
        ],
    ),
    (
        "a:/a{2,1}/",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:2-0:10 invalid Lucene regular expression: repetition `{2,1}` is out of order",
        ],
    ),
    (
        "a:/a{2,1}/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:2-0:10 invalid Lucene regular expression: repetition `{2,1}` is out of order",
        ],
    ),
    (
        "a:/a{2,1}/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:2-0:10 invalid Lucene regular expression: repetition `{2,1}` is out of order",
        ],
    ),
    (
        "a:/<1-/",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:3-0:4 invalid Lucene regular expression: `<` starts a numeric interval `<n-m>` that is never closed; escape it as `\\<`",
        ],
    ),
    (
        "a:/<1-/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:3-0:4 invalid Lucene regular expression: `<` starts a numeric interval `<n-m>` that is never closed; escape it as `\\<`",
        ],
    ),
    (
        "a:/<1-/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:3-0:4 invalid Lucene regular expression: `<` starts a numeric interval `<n-m>` that is never closed; escape it as `\\<`",
        ],
    ),
    (
        "a:/ab~/",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: the expression ends too early",
        ],
    ),
    (
        "a:/ab~/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: the expression ends too early",
        ],
    ),
    (
        "a:/ab~/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:2-0:7 invalid Lucene regular expression: the expression ends too early",
        ],
    ),
    ("a:/a&b/", Dialect::Elastic, &[]),
    (
        "a:/a&b/",
        Dialect::Graylog,
        &[
            "graylog_regex_operator Warning 0:4-0:5 `&` is intersection in a Lucene regular expression, not the character, and Graylog's validator does not say so; escape it as `\\&`",
        ],
    ),
    ("a:/a&b/", Dialect::CarbonBlack, &[]),
    ("a:/#/", Dialect::Elastic, &[]),
    (
        "a:/#/",
        Dialect::Graylog,
        &[
            "graylog_regex_operator Warning 0:3-0:4 `#` is the empty language (it matches nothing) in a Lucene regular expression, not the character, and Graylog's validator does not say so; escape it as `\\#`",
        ],
    ),
    ("a:/#/", Dialect::CarbonBlack, &[]),
    ("a:/@/", Dialect::Elastic, &[]),
    (
        "a:/@/",
        Dialect::Graylog,
        &[
            "graylog_regex_operator Warning 0:3-0:4 `@` is any string in a Lucene regular expression, not the character, and Graylog's validator does not say so; escape it as `\\@`",
        ],
    ),
    ("a:/@/", Dialect::CarbonBlack, &[]),
    (
        "a:/a|/",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:2-0:6 invalid Lucene regular expression: the expression ends too early",
        ],
    ),
    (
        "a:/a|/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:2-0:6 invalid Lucene regular expression: the expression ends too early",
        ],
    ),
    (
        "a:/a|/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:2-0:6 invalid Lucene regular expression: the expression ends too early",
        ],
    ),
    ("a:/a**/", Dialect::Elastic, &[]),
    ("a:/a**/", Dialect::Graylog, &[]),
    ("a:/a**/", Dialect::CarbonBlack, &[]),
    (
        "a:/[z-a]/",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:7-0:8 invalid Lucene regular expression: character range `z-a` is out of order",
        ],
    ),
    (
        "a:/[z-a]/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:7-0:8 invalid Lucene regular expression: character range `z-a` is out of order",
        ],
    ),
    (
        "a:/[z-a]/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:7-0:8 invalid Lucene regular expression: character range `z-a` is out of order",
        ],
    ),
    ("a:/a(b)c/", Dialect::Elastic, &[]),
    ("a:/a(b)c/", Dialect::Graylog, &[]),
    ("a:/a(b)c/", Dialect::CarbonBlack, &[]),
    (
        "(a:/(b/ OR /(c/)",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
            "lucene_regexp Warning 0:11-0:15 invalid Lucene regular expression: the group opened at position 0 is never closed; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing",
        ],
    ),
    (
        "(a:/(b/ OR /(c/)",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
            "lucene_regexp Error 0:11-0:15 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
    (
        "(a:/(b/ OR /(c/)",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
            "lucene_regexp Warning 0:11-0:15 invalid Lucene regular expression: the group opened at position 0 is never closed; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing",
        ],
    ),
    (
        "a:(/(b/)",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
    (
        "a:(/(b/)",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
    (
        "a:(/(b/)",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
    (
        "a:b AND c:/(d/ x",
        Dialect::Elastic,
        &[
            "lucene_bare_term Hint 0:15-0:16 `x` has no field, so Elasticsearch searches it in every field; to search `c` for both, write `c:(/(d/ x)`",
            "lucene_regexp Error 0:10-0:14 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
    (
        "a:b AND c:/(d/ x",
        Dialect::Graylog,
        &[
            "lucene_bare_term Hint 0:15-0:16 `x` has no field, so Graylog searches it in every field; to search `c` for both, write `c:(/(d/ x)`",
            "lucene_regexp Error 0:10-0:14 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
    (
        "a:b AND c:/(d/ x",
        Dialect::CarbonBlack,
        &[
            "lucene_bare_term Warning 0:15-0:16 `x` has no field, so Carbon Black searches its default fields and requires it; to search `c` for both, write `c:(/(d/ x)`",
            "lucene_regexp Warning 0:10-0:14 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
];

#[test]
fn a_regexp_problem_is_a_warning_without_a_field() {
    check_all(A_REGEXP_PROBLEM_IS_A_WARNING_WITHOUT_A_FIELD);
}

const REGEXP_HABITS_FROM_OTHER_ENGINES_ARE_LITERAL_TEXT_IN_LUCENE: &[Case] = &[
    (
        "a:/(?:ab)/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:3-0:5 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part",
        ],
    ),
    (
        "a:/(?:ab)/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:3-0:5 `(?:ab…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same",
        ],
    ),
    (
        "a:/(?:ab)/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:3-0:5 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part",
        ],
    ),
    (
        "a:/(?i)ab/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:3-0:5 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part",
        ],
    ),
    (
        "a:/(?i)ab/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:3-0:5 `(?i…` is an inline flag, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text",
        ],
    ),
    (
        "a:/(?i)ab/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:3-0:5 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part",
        ],
    ),
    (
        "/(?:ab)/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:1-0:3 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part",
        ],
    ),
    (
        "/(?:ab)/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:1-0:3 `(?:ab…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same",
        ],
    ),
    (
        "/(?:ab)/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:1-0:3 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part",
        ],
    ),
    (
        "a:/^ab/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)",
        ],
    ),
    (
        "a:/^ab/",
        Dialect::Graylog,
        &[
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)",
        ],
    ),
    (
        "a:/^ab/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)",
        ],
    ),
    (
        "a:/ab$/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)",
        ],
    ),
    (
        "a:/ab$/",
        Dialect::Graylog,
        &[
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)",
        ],
    ),
    (
        "a:/ab$/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)",
        ],
    ),
    (
        "a:/^ab$/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)",
        ],
    ),
    (
        "a:/^ab$/",
        Dialect::Graylog,
        &[
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)",
        ],
    ),
    (
        "a:/^ab$/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)",
        ],
    ),
    ("a:/a\\^b/", Dialect::Elastic, &[]),
    ("a:/a\\^b/", Dialect::Graylog, &[]),
    ("a:/a\\^b/", Dialect::CarbonBlack, &[]),
    (
        "a:/a(?:b)(?i)/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:4-0:6 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part",
        ],
    ),
    (
        "a:/a(?:b)(?i)/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:4-0:6 `(?:b…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same",
            "graylog_regex_unsupported Error 0:9-0:11 `(?i…` is an inline flag, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text",
        ],
    ),
    (
        "a:/a(?:b)(?i)/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:4-0:6 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part",
        ],
    ),
    (
        "a:/ab(?:/",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:2-0:9 invalid Lucene regular expression: the group opened at position 2 is never closed",
        ],
    ),
    (
        "a:/ab(?:/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:5-0:7 `(?:…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same",
            "lucene_regexp Error 0:2-0:9 invalid Lucene regular expression: the group opened at position 2 is never closed",
        ],
    ),
    (
        "a:/ab(?:/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:2-0:9 invalid Lucene regular expression: the group opened at position 2 is never closed",
        ],
    ),
    (
        "a:/é(?:b/",
        Dialect::Elastic,
        &[
            "lucene_regexp Error 0:2-0:9 invalid Lucene regular expression: the group opened at position 1 is never closed",
        ],
    ),
    (
        "a:/é(?:b/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:4-0:6 `(?:b…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same",
            "lucene_regexp Error 0:2-0:9 invalid Lucene regular expression: the group opened at position 1 is never closed",
        ],
    ),
    (
        "a:/é(?:b/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:2-0:9 invalid Lucene regular expression: the group opened at position 1 is never closed",
        ],
    ),
    (
        "a:/éé^/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)",
        ],
    ),
    (
        "a:/éé^/",
        Dialect::Graylog,
        &[
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)",
        ],
    ),
    (
        "a:/éé^/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)",
        ],
    ),
    (
        "a:/a\\$ $/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:7-0:8 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)",
        ],
    ),
    (
        "a:/a\\$ $/",
        Dialect::Graylog,
        &[
            "lucene_regexp Warning 0:7-0:8 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)",
        ],
    ),
    (
        "a:/a\\$ $/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:7-0:8 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)",
        ],
    ),
];

#[test]
fn regexp_habits_from_other_engines_are_literal_text_in_lucene() {
    check_all(REGEXP_HABITS_FROM_OTHER_ENGINES_ARE_LITERAL_TEXT_IN_LUCENE);
}

const CARBON_BLACK_LOWERCASES_THE_TOKENS_OF_A_TOKENIZED_FIELD: &[Case] = &[
    (
        "process_cmdline:/Ab/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Hint 0:17-0:18 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
        ],
    ),
    ("process_cmdline:/ab/", Dialect::CarbonBlack, &[]),
    ("process_cmdline:/a\\Db/", Dialect::CarbonBlack, &[]),
    ("process_cmdline:/a\\Sb/", Dialect::CarbonBlack, &[]),
    ("process_cmdline:/\\Wb/", Dialect::CarbonBlack, &[]),
    (
        "process_cmdline:/a\"B\"c/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Hint 0:19-0:20 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
        ],
    ),
    ("process_cmdline:/a\"b\"c/", Dialect::CarbonBlack, &[]),
    ("process_cmdline:/[A]/", Dialect::CarbonBlack, &[]),
    ("process_cmdline:/[^A]/", Dialect::CarbonBlack, &[]),
    (
        "process_cmdline:/[]A]/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Hint 0:19-0:20 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
        ],
    ),
    (
        "process_cmdline:/[a\\]A]/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Hint 0:21-0:22 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
        ],
    ),
    ("process_cmdline:/[a-z]/", Dialect::CarbonBlack, &[]),
    (
        "process_cmdline:/[^]A]/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Hint 0:20-0:21 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
        ],
    ),
    (
        "process_cmdline:/aB(?:c/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:16-0:24 invalid Lucene regular expression: the group opened at position 2 is never closed",
        ],
    ),
    (
        "process_cmdline:/a\\.B/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Hint 0:20-0:21 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
        ],
    ),
    (
        "process_name:/Ab/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Hint 0:14-0:15 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
        ],
    ),
    ("process_guid:/Ab/", Dialect::CarbonBlack, &[]),
    ("/Ab/", Dialect::CarbonBlack, &[]),
    (
        "process_cmdline:(/Ab/)",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Hint 0:18-0:19 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
        ],
    ),
    (
        "process_name:(process_cmdline:/Ab/)",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Hint 0:31-0:32 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
        ],
    ),
    (
        "process_cmdline:(a OR process_guid:/Ab/)",
        Dialect::CarbonBlack,
        &[],
    ),
    (
        "process_cmdline:/é^Ab/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:18-0:19 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)",
            "lucene_regexp Hint 0:19-0:20 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
        ],
    ),
    (
        "process_cmdline:/aÉ/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Hint 0:18-0:18 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
        ],
    ),
    (
        "process_cmdline:/\"a/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:17-0:18 invalid Lucene regular expression: `\"` starts a quoted literal that is never closed; escape it as `\\\"`",
        ],
    ),
    (
        "process_cmdline:/[a/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:16-0:20 invalid Lucene regular expression: expected `]` to close the character class",
        ],
    ),
    ("process_cmdline:/Ab/", Dialect::Elastic, &[]),
    ("process_cmdline:/Ab/", Dialect::Graylog, &[]),
    (
        "process_cmdline:/(?:Ab)/",
        Dialect::Elastic,
        &[
            "lucene_regexp Warning 0:17-0:19 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part",
        ],
    ),
    (
        "process_cmdline:/(?:Ab)/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:17-0:19 `(?:Ab…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same",
        ],
    ),
];

#[test]
fn carbon_black_lowercases_the_tokens_of_a_tokenized_field() {
    check_all(CARBON_BLACK_LOWERCASES_THE_TOKENS_OF_A_TOKENIZED_FIELD);
}

const A_REGEXP_IN_GRAYLOG_IS_CHECKED_FOR_PCRE_ONLY_SYNTAX: &[Case] = &[
    (
        "a:/(?i)b/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:3-0:5 `(?i…` is an inline flag, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text",
        ],
    ),
    ("a:/\\d+/", Dialect::Graylog, &[]),
    ("a:/b+?/", Dialect::Graylog, &[]),
    (
        "a:/b\"c/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:4-0:5 invalid Lucene regular expression: `\"` starts a quoted literal that is never closed; escape it as `\\\"`",
        ],
    ),
    ("a:/b*+/", Dialect::Graylog, &[]),
    (
        "/(?i)b/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:1-0:3 `(?i…` is an inline flag, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text",
        ],
    ),
    (
        "a:/é(?i)/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:4-0:6 `(?i…` is an inline flag, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text",
        ],
    ),
    (
        "a:/(?:b/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:3-0:5 `(?:b…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same",
            "lucene_regexp Error 0:2-0:8 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
    (
        "a:/b(/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:2-0:6 invalid Lucene regular expression: the expression ends too early",
        ],
    ),
    (
        "a:/b\\p{L}/",
        Dialect::Graylog,
        &[
            "lucene_regexp Error 0:5-0:6 invalid Lucene regular expression: `\\p` is not a Lucene regexp escape; only `\\d \\D \\s \\S \\w \\W` and escaped punctuation are",
        ],
    ),
    ("a:/[[:alpha:]]/", Dialect::Graylog, &[]),
    (
        "a:/a(?=b)/",
        Dialect::Graylog,
        &[
            "graylog_regex_unsupported Error 0:4-0:6 `(?=b…` is a lookahead, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing",
        ],
    ),
];

#[test]
fn a_regexp_in_graylog_is_checked_for_pcre_only_syntax() {
    check_all(A_REGEXP_IN_GRAYLOG_IS_CHECKED_FOR_PCRE_ONLY_SYNTAX);
}

const A_QUERY_THAT_READS_LIKE_KQL_IS_FLAGGED_ON_TWO_SIGNS: &[Case] = &[
    (
        "a and b",
        Dialect::Elastic,
        &[
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
        ],
    ),
    (
        "a and b AND c >= 1",
        Dialect::Elastic,
        &[
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:14-0:16 `c >=` is KQL; Lucene searches `>=` as a term. Write `c:>=value`",
            "lucene_looks_like_kuery Warning 0:0-0:18 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, `field >= value` ranges); if it is an Elastic rule, set `language: kuery`",
        ],
    ),
    (
        "size >= 1",
        Dialect::Elastic,
        &[
            "lucene_kuery_syntax Warning 0:5-0:7 `size >=` is KQL; Lucene searches `>=` as a term. Write `size:>=value`",
        ],
    ),
    ("not a b", Dialect::Elastic, &[]),
    ("not a", Dialect::Elastic, &[]),
    ("NOT a b", Dialect::Elastic, &[]),
    (
        "not a and b",
        Dialect::Elastic,
        &[
            "lucene_lowercase_operator Warning 0:6-0:9 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_looks_like_kuery Warning 0:0-0:11 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, a leading `not`); if it is an Elastic rule, set `language: kuery`",
        ],
    ),
    (
        "a and b >= 1 x",
        Dialect::Elastic,
        &[
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:8-0:10 `b >=` is KQL; Lucene searches `>=` as a term. Write `b:>=value`",
            "lucene_looks_like_kuery Warning 0:0-0:14 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, `field >= value` ranges); if it is an Elastic rule, set `language: kuery`",
        ],
    ),
    (
        "(not a) and b",
        Dialect::Elastic,
        &[
            "lucene_lowercase_operator Warning 0:8-0:11 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
        ],
    ),
    (
        "a:(b",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"],
    ),
    (
        "a:b and (c",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:10-0:10 Lucene syntax error: missing `)`",
            "lucene_lowercase_operator Warning 0:4-0:7 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
        ],
    ),
    (
        "a and (b",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:8-0:8 Lucene syntax error: missing `)`",
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
        ],
    ),
    (
        "x >= 1 and (c",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:13-0:13 Lucene syntax error: missing `)`",
            "lucene_lowercase_operator Warning 0:7-0:10 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:2-0:4 `x >=` is KQL; Lucene searches `>=` as a term. Write `x:>=value`",
            "lucene_looks_like_kuery Warning 0:0-0:13 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, `field >= value` ranges); if it is an Elastic rule, set `language: kuery`",
        ],
    ),
    (
        "not a and b >= 1",
        Dialect::Elastic,
        &[
            "lucene_lowercase_operator Warning 0:6-0:9 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:12-0:14 `b >=` is KQL; Lucene searches `>=` as a term. Write `b:>=value`",
            "lucene_looks_like_kuery Warning 0:0-0:16 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, `field >= value` ranges, a leading `not`); if it is an Elastic rule, set `language: kuery`",
        ],
    ),
    (
        "not a and b >= 1 AND (c",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:23-0:23 Lucene syntax error: missing `)`",
            "lucene_lowercase_operator Warning 0:6-0:9 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:12-0:14 `b >=` is KQL; Lucene searches `>=` as a term. Write `b:>=value`",
            "lucene_looks_like_kuery Warning 0:0-0:23 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, `field >= value` ranges, a leading `not`); if it is an Elastic rule, set `language: kuery`",
        ],
    ),
    ("f:a or", Dialect::Elastic, &[]),
    (
        "a or (b",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:7-0:7 Lucene syntax error: missing `)`",
            "lucene_lowercase_operator Warning 0:2-0:4 `or` is a search term in Lucene, not an operator; operators are upper case (`OR`) => OR",
        ],
    ),
    (
        "not (a",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:6-0:6 Lucene syntax error: missing `)`"],
    ),
    (
        "a and b >= 1",
        Dialect::CarbonBlack,
        &[
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:8-0:10 `b >=` is KQL; Lucene searches `>=` as a term. Write `b:[1 TO *]`",
        ],
    ),
    (
        "a and b >= 1",
        Dialect::Graylog,
        &[
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:8-0:10 `b >=` is KQL; Lucene searches `>=` as a term. Write `b:>=value`",
        ],
    ),
    (
        "not a and b",
        Dialect::CarbonBlack,
        &[
            "lucene_lowercase_operator Warning 0:6-0:9 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
        ],
    ),
    (
        "not a and b",
        Dialect::Graylog,
        &[
            "lucene_lowercase_operator Warning 0:6-0:9 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
        ],
    ),
];

#[test]
fn a_query_that_reads_like_kql_is_flagged_on_two_signs() {
    check_all(A_QUERY_THAT_READS_LIKE_KQL_IS_FLAGGED_ON_TWO_SIGNS);
}

const A_GRAYLOG_QUERY_IS_CHECKED_FOR_ANALYZED_FIELDS_AND_LEADING_WILDCARDS: &[Case] = &[
    (
        "message:/a/",
        Dialect::Graylog,
        &[
            "graylog_analyzed_field Warning 0:8-0:11 `message` is analysed (tokenised and lower-cased), so a regex on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes",
        ],
    ),
    ("message:/a/", Dialect::Elastic, &[]),
    (
        "full_message:/a/",
        Dialect::Graylog,
        &[
            "graylog_analyzed_field Warning 0:13-0:16 `full_message` is analysed (tokenised and lower-cased), so a regex on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes",
        ],
    ),
    ("full_message:/a/", Dialect::Elastic, &[]),
    ("other:/a/", Dialect::Graylog, &[]),
    ("other:/a/", Dialect::Elastic, &[]),
    (
        "message:/a/ AND x:1",
        Dialect::Graylog,
        &[
            "graylog_analyzed_field Warning 0:8-0:11 `message` is analysed (tokenised and lower-cased), so a regex on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes",
        ],
    ),
    ("message:/a/ AND x:1", Dialect::Elastic, &[]),
    (
        "message:*a",
        Dialect::Graylog,
        &[
            "graylog_leading_wildcard Error 0:8-0:10 `*a` starts with `*`: Graylog refuses a leading wildcard (\"'*' or '?' not allowed as first character\") unless the server sets `allow_leading_wildcard_searches`; a regex with a leading `.*` is the portable form (`message:/.*a/`)",
            "graylog_analyzed_field Warning 0:8-0:10 `message` is analysed (tokenised and lower-cased), so a wildcard on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes",
        ],
    ),
    ("message:*a", Dialect::Elastic, &[]),
    (
        "message:a*",
        Dialect::Graylog,
        &[
            "graylog_analyzed_field Warning 0:8-0:10 `message` is analysed (tokenised and lower-cased), so a wildcard on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes",
        ],
    ),
    ("message:a*", Dialect::Elastic, &[]),
    (
        "message:>5",
        Dialect::Graylog,
        &[
            "graylog_analyzed_field Warning 0:8-0:10 `message` is analysed (tokenised and lower-cased), so a range on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes",
        ],
    ),
    ("message:>5", Dialect::Elastic, &[]),
    (
        "message:[1 TO 5]",
        Dialect::Graylog,
        &[
            "graylog_analyzed_field Warning 0:8-0:16 `message` is analysed (tokenised and lower-cased), so a range on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes",
        ],
    ),
    ("message:[1 TO 5]", Dialect::Elastic, &[]),
    (
        "other:*a",
        Dialect::Graylog,
        &[
            "graylog_leading_wildcard Error 0:6-0:8 `*a` starts with `*`: Graylog refuses a leading wildcard (\"'*' or '?' not allowed as first character\") unless the server sets `allow_leading_wildcard_searches`; a regex with a leading `.*` is the portable form (`other:/.*a/`)",
        ],
    ),
    ("other:*a", Dialect::Elastic, &[]),
    (
        "*a",
        Dialect::Graylog,
        &[
            "graylog_leading_wildcard Error 0:0-0:2 `*a` starts with `*`: Graylog refuses a leading wildcard (\"'*' or '?' not allowed as first character\") unless the server sets `allow_leading_wildcard_searches`; a regex with a leading `.*` on a field is the portable form",
        ],
    ),
    ("*a", Dialect::Elastic, &[]),
    ("a\\\\b", Dialect::Graylog, &[]),
    ("a\\\\b", Dialect::Elastic, &[]),
    (
        "x:[1 TO *]",
        Dialect::Graylog,
        &[
            "graylog_open_range Error 0:8-0:9 Graylog's query validator refuses `*` as a range bound, so deploy cannot save the definition; write `x:>=1`",
        ],
    ),
    ("x:[1 TO *]", Dialect::Elastic, &[]),
    ("x:[1 TO 5]", Dialect::Graylog, &[]),
    ("x:[1 TO 5]", Dialect::Elastic, &[]),
    ("x:{1 TO 5}", Dialect::Graylog, &[]),
    ("x:{1 TO 5}", Dialect::Elastic, &[]),
    ("x:[1 TO 5}", Dialect::Graylog, &[]),
    ("x:[1 TO 5}", Dialect::Elastic, &[]),
    (
        "x:[1 TO 5] OR y:{*",
        Dialect::Graylog,
        &["lucene_parse_error Error 0:18-0:18 Lucene syntax error: missing `TO`"],
    ),
    (
        "x:[1 TO 5] OR y:{*",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:18-0:18 Lucene syntax error: missing `TO`"],
    ),
    (
        "x:*",
        Dialect::Graylog,
        &[
            "graylog_leading_wildcard Error 0:2-0:3 `*` starts with `*`: Graylog refuses a leading wildcard (\"'*' or '?' not allowed as first character\") unless the server sets `allow_leading_wildcard_searches`; to match any value, write `_exists_:x`",
        ],
    ),
    ("x:*", Dialect::Elastic, &[]),
];

#[test]
fn a_graylog_query_is_checked_for_analyzed_fields_and_leading_wildcards() {
    check_all(A_GRAYLOG_QUERY_IS_CHECKED_FOR_ANALYZED_FIELDS_AND_LEADING_WILDCARDS);
}

const A_BLANK_TAIL_AFTER_THE_ERROR_IS_NOT_PART_OF_ITS_SPAN: &[Case] = &[
    (
        "a:(b",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"],
    ),
    (
        "a:(b  ",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"],
    ),
    (
        "a:(b \n ",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"],
    ),
    (
        "a ) ",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:2-0:3 Lucene syntax error near `)`"],
    ),
    (
        "a ) b",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:2-0:3 Lucene syntax error near `)`"],
    ),
    (
        "\"abc",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:0-0:4 Lucene syntax error: a quoted phrase is never closed"],
    ),
    (
        "\"abc  ",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:0-0:6 Lucene syntax error: a quoted phrase is never closed"],
    ),
    (
        "a:(b \t",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"],
    ),
    (
        "é:(b  ",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"],
    ),
    (
        "x\ny:(b\nz",
        Dialect::CarbonBlack,
        &["lucene_parse_error Error 2:1-2:1 Lucene syntax error: missing `)`"],
    ),
    (
        "x\ny:(b\nz",
        Dialect::Graylog,
        &["lucene_parse_error Error 2:1-2:1 Lucene syntax error: missing `)`"],
    ),
];

#[test]
fn a_blank_tail_after_the_error_is_not_part_of_its_span() {
    check_all(A_BLANK_TAIL_AFTER_THE_ERROR_IS_NOT_PART_OF_ITS_SPAN);
}

const THE_CARBON_BLACK_CHECKS_SEE_A_QUERY_WITH_ITS_NEWLINES_AS_SPACES: &[Case] = &[
    (
        "a:b\nc",
        Dialect::CarbonBlack,
        &[
            "lucene_bare_term Warning 1:0-1:1 `c` has no field, so Carbon Black searches its default fields and requires it; to search `a` for both, write `a:(b c)`",
        ],
    ),
    (
        "a:b\n c AND d:e or f",
        Dialect::CarbonBlack,
        &[
            "lucene_lowercase_operator Warning 1:11-1:13 `or` is a search term in Lucene, not an operator; operators are upper case (`OR`) => OR",
            "lucene_bare_term Warning 1:1-1:2 `c` has no field, so Carbon Black searches its default fields and requires it; to search `a` for both, write `a:(b c)`",
        ],
    ),
    (
        "a:(b\n  c",
        Dialect::CarbonBlack,
        &["lucene_parse_error Error 1:3-1:3 Lucene syntax error: missing `)`"],
    ),
    (
        "x\nand y",
        Dialect::CarbonBlack,
        &[
            "lucene_lowercase_operator Warning 1:0-1:3 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
        ],
    ),
    (
        "a\n AND b OR c",
        Dialect::CarbonBlack,
        &[
            "lucene_mixed_operators Warning 1:7-1:9 Lucene has no AND/OR precedence (`a OR b AND c` means `a +b +c`); add parentheses",
        ],
    ),
    ("a:[1 TO\n5]", Dialect::CarbonBlack, &[]),
    (
        "p:/(\nab/",
        Dialect::CarbonBlack,
        &[
            "lucene_regexp Warning 0:2-1:3 invalid Lucene regular expression: the group opened at position 0 is never closed",
        ],
    ),
];

#[test]
fn the_carbon_black_checks_see_a_query_with_its_newlines_as_spaces() {
    check_all(THE_CARBON_BLACK_CHECKS_SEE_A_QUERY_WITH_ITS_NEWLINES_AS_SPACES);
}

const PARSE_ERRORS_WHERE_A_BLANK_PRECEDES_OR_AN_ERROR_NODE_FOLLOWS: &[Case] = &[
    (
        "ab: \"cd",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:4-0:7 Lucene syntax error: a quoted phrase is never closed"],
    ),
    (
        "ab:  /cd",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:5-0:8 `/` starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value",
        ],
    ),
    (
        "a AND  \"b",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:7-0:9 Lucene syntax error: a quoted phrase is never closed"],
    ),
    (
        "a:\n\"b",
        Dialect::Elastic,
        &["lucene_parse_error Error 1:0-1:2 Lucene syntax error: a quoted phrase is never closed"],
    ),
    (
        "AND b",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:0-0:3 Lucene syntax error near `AND`"],
    ),
    (
        ") b",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:0-0:1 Lucene syntax error near `)`"],
    ),
    (
        "a: )",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:2-0:3 Lucene syntax error: a clause is missing after `a:`"],
    ),
    (
        "/",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:0-0:1 `/` starts a Lucene regular expression that is never closed (`/`); escape it as `\\/` or quote the value",
        ],
    ),
    (
        "a:b/",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:3-0:4 `/` inside a value starts a Lucene regular expression that is never closed (`/`); escape it as `\\/` or quote the value",
        ],
    ),
    (
        "a:b\"",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:3-0:4 Lucene syntax error: a quoted phrase is never closed"],
    ),
    (
        "a:}",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:2-0:3 Lucene syntax error: a clause is missing after `a:`"],
    ),
    (
        "!",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:1-0:1 Lucene syntax error: a clause is missing after `!`"],
    ),
    (
        "a:(b OR",
        Dialect::Elastic,
        &["lucene_parse_error Error 0:7-0:7 Lucene syntax error: a clause is missing after `OR`"],
    ),
    (
        "a:[ TO 5]",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:6-0:7 Lucene syntax error: missing `TO`",
            "lucene_bare_term Hint 0:7-0:8 `5` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:([ TO 5)`",
        ],
    ),
    (
        "a:[1 TO ",
        Dialect::Elastic,
        &[
            "lucene_parse_error Error 0:7-0:7 Lucene syntax error: a range bound is missing (`[a TO b]`; `*` for an open end)",
        ],
    ),
];

#[test]
fn parse_errors_where_a_blank_precedes_or_an_error_node_follows() {
    check_all(PARSE_ERRORS_WHERE_A_BLANK_PRECEDES_OR_AN_ERROR_NODE_FOLLOWS);
}

#[test]
fn a_carbon_black_query_keeps_its_highlight_on_the_source_lines() {
    let tokens = analyze_with("a:b\nc", Dialect::CarbonBlack).tokens;
    let seen: Vec<_> = tokens
        .iter()
        .map(|t| {
            (
                t.span.start,
                t.span.end,
                t.range.start.line,
                t.range.start.character,
                t.capture.as_str(),
            )
        })
        .collect();
    assert_eq!(
        seen,
        [
            (0, 1, 0, 0, "property"),
            (1, 2, 0, 1, "operator"),
            (2, 3, 0, 2, "string"),
            (4, 5, 1, 0, "string"),
        ]
    );
}

#[test]
fn java_floats_that_rust_parses_and_java_does_not_are_rejected() {
    for slop in [
        "inf", "Infinity", "nan", "1e", "1e+", "1e-x", "1e5e3", "1e+-5",
    ] {
        let found = shown(&format!("ab~{slop}"), Dialect::Elastic);
        assert_eq!(found.len(), 1, "{slop}: {found:?}");
        assert!(
            found[0].contains(&format!("rejects the fuzziness `{slop}`")),
            "{slop}: {found:?}"
        );
    }
    assert_eq!(shown("ab~1e+0", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~1E-0", Dialect::Elastic), Vec::<String>::new());
}

#[test]
fn an_empty_regexp_has_nothing_to_report() {
    for dialect in [Dialect::Elastic, Dialect::CarbonBlack, Dialect::Graylog] {
        assert_eq!(shown("a://", dialect), Vec::<String>::new());
        assert_eq!(shown("//", dialect), Vec::<String>::new());
    }
}

#[test]
fn a_quoted_run_inside_a_regexp_hides_its_pcre_habits_and_shows_its_capitals() {
    let cb = |body: &str| shown(&format!("process_cmdline:/{body}/"), Dialect::CarbonBlack);
    // Inside quotes `^`, `$` and `(?` are text.
    assert_eq!(cb("\"a^$(?b\""), Vec::<String>::new());
    assert_eq!(cb("\"a\"^").len(), 1);
    assert!(cb("\"a\"^")[0].contains("`^` is a literal character"));
    assert!(cb("\"a\"^")[0].starts_with("lucene_regexp Warning 0:20-0:21 "));
    // A capital inside quotes, and one after them, at its own offset.
    assert!(cb("x\"y\"Z")[0].starts_with("lucene_regexp Hint 0:21-0:22 "));
    assert!(cb("x\"yY\"z")[0].starts_with("lucene_regexp Hint 0:20-0:21 "));
    // The first character after `[` or `[^` is a member, `]` included.
    assert!(cb("[]A]")[0].starts_with("lucene_regexp Hint 0:19-0:20 "));
    assert!(cb("[^]A]")[0].starts_with("lucene_regexp Hint 0:20-0:21 "));
    assert!(cb("[a\\]A]")[0].starts_with("lucene_regexp Hint 0:21-0:22 "));
    // An escaped capital in a class is a class escape, not a letter.
    assert_eq!(cb("[a\\D]"), Vec::<String>::new());
}

#[test]
fn a_regexp_that_matches_every_text_is_told_from_one_that_does_not() {
    use crate::regexp::matches_everything;
    for every in [".*", "(.*)", ".*(foo)?.*", ".{0,}", "(.*|a)", "@", ".*.*"] {
        assert_eq!(matches_everything(every), Some(true), "{every}");
    }
    for some in ["", ".+", "a.*", ".*a", "(a|b)*", "[^a]*", "#"] {
        assert_eq!(matches_everything(some), Some(false), "{some}");
    }
    assert_eq!(matches_everything("(a"), None);
}

#[test]
fn a_regexp_of_one_text_is_that_text() {
    use crate::regexp::the_one_text;
    for (body, text) in [
        ("", ""),
        ("abc", "abc"),
        (r"a\.c", "a.c"),
        ("^a$", "^a$"),
        ("a[b]c", "abc"),
        ("(abc)", "abc"),
        ("(a|a)", "a"),
        ("a{2}", "aa"),
        ("\"a*b\"", "a*b"),
    ] {
        assert_eq!(the_one_text(body).as_deref(), Some(text), "{body}");
    }
    for several in ["a.", "a|b", "[ab]", "a*", "a?", "#", "(a"] {
        assert_eq!(the_one_text(several), None, "{several}");
    }
}

/// #4790: Elasticsearch 9.5.5 and Lucene 10.5.2 fail an empty group wherever it is.
#[test]
fn an_empty_group_is_an_error() {
    for src in [
        "()",
        "( )",
        "f:( )",
        "a AND ( )",
        "(( ))",
        "+( ) a",
        "a OR (b ( ))",
    ] {
        assert_eq!(codes_of(src), [codes::LUCENE_PARSE_ERROR], "{src}");
    }
    // What is in the group is the error, once.
    assert_eq!(codes_of("( AND )"), [codes::LUCENE_PARSE_ERROR]);
    assert!(codes_of("(a)").is_empty());
}

/// #4860: a `~` after a wildcard term is read and ignored, whatever follows it: Elasticsearch
/// 9.5.5 runs each of these. A wildcard in the field name, or in another term, changes nothing.
#[test]
fn fuzziness_after_a_wildcard_is_a_warning() {
    for src in ["a*~x", "*~x", "a?b~0.5", "f:a*~", "f:*~9", "*:*~x", "a*~1"] {
        let found = analyze(src).diagnostics;
        assert_eq!(found.len(), 1, "{src}: {found:?}");
        assert_eq!(found[0].code, codes::LUCENE_FUZZY, "{src}");
        assert_eq!(found[0].severity, Severity::Warning, "{src}");
        assert!(found[0].message.contains("after a wildcard term"), "{src}");
    }
    for src in ["*:a~x", "a* b~x", r"a\*~x"] {
        let found = analyze(src).diagnostics;
        assert_eq!(found.len(), 1, "{src}: {found:?}");
        assert_eq!(found[0].severity, Severity::Error, "{src}");
    }
}

/// #4790: a `~` after a regular expression is read and ignored, whatever its number.
#[test]
fn fuzziness_after_a_regexp_is_a_warning() {
    for src in ["/r/~", "f:/r/~2", "f:/r/~22", "/r/^2~", "/r/~1^2"] {
        let found = analyze(src).diagnostics;
        assert_eq!(found.len(), 1, "{src}: {found:?}");
        assert_eq!(found[0].code, codes::LUCENE_FUZZY, "{src}");
        assert_eq!(found[0].severity, Severity::Warning, "{src}");
    }
    assert!(codes_of("/r/^2").is_empty());
    assert_eq!(
        codes_of("/r/~1~1"),
        [codes::LUCENE_PARSE_ERROR, codes::LUCENE_FUZZY]
    );
}

/// Carbon Black Cloud writes a network with a bare `/` on a netconn IPv4 field;
/// Lucene's grammar would read a regular expression there.
#[test]
fn a_carbon_black_network_is_a_value() {
    for query in [
        "netconn_ipv4:10.20.0.0/24",
        "a:b AND NOT ((netconn_ipv4:10.20.0.0/24 OR netconn_ipv4:192.0.2.16/28))",
        "-netconn_remote_ipv4:10.0.0.0/8 netconn_local_ipv4:192.168.0.0/16^2",
        "netconn_proxy_ipv4:0.0.0.0/32",
        "a:b\n  netconn_ipv4:10.0.0.0/8",
    ] {
        let found = analyze_with(query, Dialect::CarbonBlack).diagnostics;
        assert!(found.is_empty(), "{query:?}: {found:?}");
        assert!(parses_dialect(query, Dialect::CarbonBlack), "{query:?}");
    }
    // Only that form, on that dialect: every other `/` is still Lucene's.
    for query in [
        "netconn_ipv4:10.20.0.0/33",
        "netconn_ipv4:10.20.0.0/+4",
        "netconn_ipv4:10.20.0/24",
        "xnetconn_ipv4:10.20.0.0/24",
        "device_internal_ip:10.20.0.0/24",
    ] {
        let found = analyze_with(query, Dialect::CarbonBlack).diagnostics;
        assert!(
            found
                .iter()
                .any(|d| d.severity == opentide_core::Severity::Error),
            "{query:?}: {found:?}"
        );
        assert!(!parses_dialect(query, Dialect::CarbonBlack), "{query:?}");
    }
    let elastic = analyze_with("netconn_ipv4:10.20.0.0/24", Dialect::Elastic);
    assert!(!elastic.diagnostics.is_empty());
    assert!(!parses_dialect(
        "netconn_ipv4:10.20.0.0/24",
        Dialect::Elastic
    ));
    // The highlight reads the network as the checks do, on one line or two.
    for query in [
        "netconn_ipv4:10.0.0.0/8 a:b",
        "netconn_ipv4:10.0.0.0/8\na:b",
    ] {
        let found = analyze_with(query, Dialect::CarbonBlack);
        let plain = analyze_with("netconn_ipv4:10.0.0.0_8 a:b", Dialect::CarbonBlack);
        assert_eq!(found.tokens.len(), plain.tokens.len(), "{query:?}");
    }
}

/// The leaf the parser reads for each value, and the queries no dialect but Carbon Black's takes.
#[test]
fn a_carbon_black_network_is_one_term_with_its_own_text() {
    let terms = |query: &str| -> Vec<String> {
        syntax_tree_in(query, Dialect::CarbonBlack)
            .unwrap_or_else(|| panic!("{query:?} parses"))
            .descendants_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .filter(|t| matches!(t.kind(), SyntaxKind::Term | SyntaxKind::Phrase))
            .map(|t| t.text().to_owned())
            .collect()
    };
    assert_eq!(
        terms("netconn_ipv4:192.168.0.0/24"),
        ["netconn_ipv4", "192.168.0.0/24"]
    );
    assert_eq!(
        terms("(a:b OR -netconn_local_ipv4:10.0.0.0/8^2)"),
        ["a", "b", "netconn_local_ipv4", "10.0.0.0/8"]
    );
    // The vendor's other examples.
    assert_eq!(
        terms("netconn_ipv4:192.168.0.10"),
        ["netconn_ipv4", "192.168.0.10"]
    );
    for network in ["\"2001:db8::/127\"", "\"192.168.0.0/24\""] {
        assert_eq!(
            terms(&format!("netconn_ipv6:{network}")),
            ["netconn_ipv6", network]
        );
    }
    let found = analyze_with("netconn_ipv6:\"2001:db8::/127\"", Dialect::CarbonBlack).diagnostics;
    assert!(found.is_empty(), "{found:?}");
    for dialect in [
        Dialect::Elastic,
        Dialect::Graylog,
        Dialect::Esql { lenient: true },
    ] {
        assert!(syntax_tree_in("netconn_ipv4:192.168.0.0/24", dialect).is_none());
    }
}

/// A `/` outside a network is a regular expression's, in this dialect too.
#[test]
fn a_network_in_a_regexp_or_a_phrase_is_its_text() {
    for query in [
        "a:/ netconn_ipv4:10.0.0.0/",
        "a:\"x netconn_ipv4:10.0.0.0/8 y\"",
        "netconn_ipv4:/10.*/",
        // `/8/` is a regular expression.
        "netconn_ipv4:10.0.0.0/8/9",
    ] {
        let green = |tree: Option<SyntaxNode>| tree.expect("parses").green().to_owned();
        assert_eq!(
            green(syntax_tree_in(query, Dialect::CarbonBlack)),
            green(syntax_tree(query)),
            "{query:?}"
        );
    }
    for query in [
        "netconn_ipv4:10.0.0.0/",
        "netconn_ipv4:10.0.0.0/256",
        "netconn_ipv4:10.0.0.0/8a",
        "netconn_ipv4: 10.0.0.0/8",
        // A no-break space is a term's character.
        "netconn_ipv4:10.0.0.0/8\u{a0}AND a:b",
        "netconn_ipv4:x:10.0.0.0/8",
        "netconn_ipv4:10.0.0.0 /8",
        "10.0.0.0/8",
        ":10.0.0.0/8",
    ] {
        assert!(!parses_dialect(query, Dialect::CarbonBlack), "{query:?}");
    }
    assert!(parses_dialect(
        "netconn_ipv4:10.0.0.0/32",
        Dialect::CarbonBlack
    ));
}

/// The dialect changes nothing but a network: every short text of these pieces reads as
/// Elasticsearch's, once the `/` of each network is another character.
#[test]
fn the_carbon_black_dialect_differs_only_in_networks() {
    const PIECES: [&str; 12] = [
        "netconn_ipv4:",
        ":",
        "10.0.0.0",
        "/8",
        "/",
        "a",
        " ",
        "(",
        ")",
        "^2",
        "\"",
        "[",
    ];
    let mut layer = vec![String::new()];
    let mut networks = 0;
    for _ in 0..5 {
        layer = layer
            .iter()
            .flat_map(|s| PIECES.iter().map(move |p| format!("{s}{p}")))
            .collect();
        for text in &layer {
            if let Some(elastic) = syntax_tree(text) {
                // What Elasticsearch takes, Carbon Black takes, unless a network was read
                // where a regular expression stood.
                let same = syntax_tree_in(text, Dialect::CarbonBlack)
                    .is_some_and(|tree| tree.green() == elastic.green());
                assert!(same || text.contains(":10.0.0.0/8"), "{text:?}");
            } else if parses_dialect(text, Dialect::CarbonBlack) {
                networks += 1;
                assert!(text.contains("netconn_ipv4:10.0.0.0/8"), "{text:?}");
                assert!(
                    parses(&text.replace("netconn_ipv4:10.0.0.0/8", "netconn_ipv4:10.0.0.0_8")),
                    "{text:?}"
                );
            }
        }
    }
    assert!(networks > 20, "{networks}");
}

/// Elasticsearch reads one regular expression from the first `/` to the second.
#[test]
fn hover_reads_a_query_with_two_carbon_black_networks() {
    let query = "netconn_ipv4:10.0.0.0/8 OR netconn_ipv4:192.168.0.0/16";
    let hovered = |part: &str| {
        let offset = query.rfind(part).expect("in the query");
        hover_dialect(query, offset, Dialect::CarbonBlack)
    };
    assert!(hovered("OR").is_some_and(|text| text.contains("`OR`")));
    assert!(hovered("netconn_ipv4").is_some_and(|text| text.contains("netconn_ipv4")));
    assert_eq!(
        hover_dialect(query, query.find("OR").expect("OR"), Dialect::Elastic),
        None
    );
}
