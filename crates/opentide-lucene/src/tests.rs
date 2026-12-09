//! The unit tests of the checks, the highlight and the assists, in every
//! dialect.

use super::*;
use opentide_core::{Diagnostic, Severity, codes};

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
    assert!(!hinted("process_name:/CMD.*/"), "an untokenized field");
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

#[test]
fn parse_errors_say_what_is_missing_and_where() {
    assert_eq!(
        shown("ab:(cd", Dialect::Elastic),
        ["lucene_parse_error Error 0:6-0:6 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("ab:(cd   ", Dialect::Elastic),
        ["lucene_parse_error Error 0:6-0:6 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("ab:[1 2]", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:5-0:6 Lucene syntax error: missing `TO`",
            "lucene_bare_term Hint 0:6-0:7 `2` has no field, so Elasticsearch searches it in every field; to search `ab` for both, write `ab:([1 2)`"
        ]
    );
    assert_eq!(
        shown("ab:[10 TO 50", Dialect::Elastic),
        ["lucene_parse_error Error 0:12-0:12 Lucene syntax error: missing `]`"]
    );
    assert_eq!(
        shown("ab:{10 TO 50", Dialect::Elastic),
        ["lucene_parse_error Error 0:12-0:12 Lucene syntax error: missing `}`"]
    );
    assert_eq!(
        shown("ab:[10 TO] x", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:9-0:10 Lucene syntax error: a range bound is missing (`[a TO b]`; `*` for an open end)",
            "lucene_bare_term Hint 0:11-0:12 `x` has no field, so Elasticsearch searches it in every field; to search `ab` for both, write `ab:([10 TO] x)`"
        ]
    );
    assert_eq!(
        shown("ab:AND", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:3-0:6 Lucene syntax error: `AND` is an operator, so a clause is missing after `ab:`; quote it (`\"AND\"`) to search the word"
        ]
    );
    assert_eq!(
        shown("ab:(AND) x", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:4-0:7 Lucene syntax error near `AND`",
            "lucene_bare_term Hint 0:9-0:10 `x` has no field, so Elasticsearch searches it in every field; to search `ab` for both, write `ab:((AND) x)`"
        ]
    );
    assert_eq!(
        shown("xy:  OR zz", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:5-0:7 Lucene syntax error: `OR` is an operator, so a clause is missing after `xy:`; quote it (`\"OR\"`) to search the word"
        ]
    );
    assert_eq!(
        shown("ab AND", Dialect::Elastic),
        ["lucene_parse_error Error 0:6-0:6 Lucene syntax error: a clause is missing after `AND`"]
    );
    assert_eq!(
        shown("ab AND NOT", Dialect::Elastic),
        ["lucene_parse_error Error 0:10-0:10 Lucene syntax error: a clause is missing after `NOT`"]
    );
    assert_eq!(
        shown("AND", Dialect::Elastic),
        ["lucene_parse_error Error 0:0-0:3 Lucene syntax error near `AND`"]
    );
    assert_eq!(
        shown("ab )", Dialect::Elastic),
        ["lucene_parse_error Error 0:3-0:4 Lucene syntax error near `)`"]
    );
    assert_eq!(
        shown("ab ) cd", Dialect::Elastic),
        ["lucene_parse_error Error 0:3-0:4 Lucene syntax error near `)`"]
    );
    assert_eq!(
        shown("a:b ^ c", Dialect::Elastic),
        ["lucene_parse_error Error 0:4-0:5 Lucene syntax error near `^`"]
    );
    assert_eq!(
        shown("ab \"cd", Dialect::Elastic),
        ["lucene_parse_error Error 0:3-0:6 Lucene syntax error: a quoted phrase is never closed"]
    );
    assert_eq!(
        shown("ab:\"cd ef", Dialect::Elastic),
        ["lucene_parse_error Error 0:3-0:9 Lucene syntax error: a quoted phrase is never closed"]
    );
    assert_eq!(
        shown("ab /cd ef", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:3-0:9 `/` starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value"
        ]
    );
    assert_eq!(
        shown("ab:/cd ef", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:3-0:9 `/` starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value"
        ]
    );
    assert_eq!(
        shown("ab(/cd ef", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:3-0:9 `/` starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value"
        ]
    );
    assert_eq!(
        shown("ab/cd ef", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:2-0:8 `/` inside a value starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value"
        ]
    );
    assert_eq!(
        shown("é /cd", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:2-0:5 `/` starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value"
        ]
    );
    assert_eq!(
        shown("é:(cd", Dialect::Elastic),
        ["lucene_parse_error Error 0:5-0:5 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("ab:(cd\nef:(gh", Dialect::Elastic),
        ["lucene_parse_error Error 1:6-1:6 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown(
            "(((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a",
            Dialect::Elastic
        ),
        ["lucene_parse_error Error 0:192-0:192 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("ab\ncd:(ef", Dialect::CarbonBlack),
        ["lucene_parse_error Error 1:6-1:6 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("ab\ncd:(ef", Dialect::Graylog),
        ["lucene_parse_error Error 1:6-1:6 Lucene syntax error: missing `)`"]
    );
}

#[test]
fn a_lowercase_operator_between_two_clauses_is_a_term() {
    assert_eq!(
        shown("ab and cd", Dialect::Elastic),
        [
            "lucene_lowercase_operator Warning 0:3-0:6 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND"
        ]
    );
    assert_eq!(
        shown("ab or NOT cd", Dialect::Elastic),
        [
            "lucene_lowercase_operator Warning 0:3-0:5 `or` is a search term in Lucene, not an operator; operators are upper case (`OR`) => OR"
        ]
    );
    assert_eq!(shown("ab and", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("not ab", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("ab Or cd aNd ef", Dialect::Elastic),
        [
            "lucene_lowercase_operator Warning 0:3-0:5 `Or` is a search term in Lucene, not an operator; operators are upper case (`OR`) => OR",
            "lucene_lowercase_operator Warning 0:9-0:12 `aNd` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND"
        ]
    );
}

#[test]
fn and_with_or_at_one_level_is_reported_at_the_first_or() {
    assert_eq!(
        shown("a OR b AND c", Dialect::Elastic),
        [
            "lucene_mixed_operators Warning 0:2-0:4 Lucene has no AND/OR precedence (`a OR b AND c` means `a +b +c`); add parentheses"
        ]
    );
    assert_eq!(
        shown("a AND b OR c OR d", Dialect::Elastic),
        [
            "lucene_mixed_operators Warning 0:8-0:10 Lucene has no AND/OR precedence (`a OR b AND c` means `a +b +c`); add parentheses"
        ]
    );
    assert_eq!(
        shown("xx yy AND zz OR ww", Dialect::Elastic),
        [
            "lucene_mixed_operators Warning 0:13-0:15 Lucene has no AND/OR precedence (`a OR b AND c` means `a +b +c`); add parentheses"
        ]
    );
}

#[test]
fn a_kql_comparison_is_three_terms() {
    assert_eq!(
        shown("size >= 10", Dialect::Elastic),
        [
            "lucene_kuery_syntax Warning 0:5-0:7 `size >=` is KQL; Lucene searches `>=` as a term. Write `size:>=value`"
        ]
    );
    assert_eq!(
        shown("size > 10 AND len < 5 AND k <= 1", Dialect::Elastic),
        [
            "lucene_kuery_syntax Warning 0:5-0:6 `size >` is KQL; Lucene searches `>` as a term. Write `size:>value`",
            "lucene_kuery_syntax Warning 0:18-0:19 `len <` is KQL; Lucene searches `<` as a term. Write `len:<value`",
            "lucene_kuery_syntax Warning 0:28-0:30 `k <=` is KQL; Lucene searches `<=` as a term. Write `k:<=value`"
        ]
    );
    assert_eq!(shown("size ab 10", Dialect::Elastic), Vec::<String>::new());
}

#[test]
fn whitespace_other_than_a_space_in_a_range_is_an_error() {
    assert_eq!(
        shown("x:[1 TO\n5]", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:7-1:0 Lucene allows only spaces inside a range; a tab or newline joins `TO` to a bound"
        ]
    );
    assert_eq!(
        shown("x:[1\tTO 5]", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:7-0:8 Lucene syntax error: missing `TO`",
            "lucene_bare_term Hint 0:8-0:9 `5` has no field, so Elasticsearch searches it in every field; to search `x` for both, write `x:([1\tTO 5)`",
            "lucene_parse_error Error 0:4-0:5 Lucene allows only spaces inside a range; a tab or newline joins `TO` to a bound"
        ]
    );
    assert_eq!(
        shown("x:[\"a\nb\" TO 5]", Dialect::Elastic),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("x:[\"a b\" TO\r5]", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:11-1:0 Lucene allows only spaces inside a range; a tab or newline joins `TO` to a bound"
        ]
    );
    assert_eq!(
        shown("zz x:[1 TO\n5]", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:10-1:0 Lucene allows only spaces inside a range; a tab or newline joins `TO` to a bound"
        ]
    );
}

#[test]
fn a_term_after_a_field_clause_has_no_field() {
    assert_eq!(
        shown("size:>= 10", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:8-0:10 `10` has no field, so Elasticsearch searches it in every field; to search `size` for both, write `size:(>= 10)`",
            "lucene_range_operator Warning 0:5-0:10 `size:>=` needs its value without a space (`size:>=10`); as written, Elasticsearch searches `size` for the text `>=` and the next word in every field => >=10"
        ]
    );
    assert_eq!(
        shown("a:b c", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:4-0:5 `c` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(b c)`"
        ]
    );
    assert_eq!(
        shown("a:b c", Dialect::CarbonBlack),
        [
            "lucene_bare_term Warning 0:4-0:5 `c` has no field, so Carbon Black searches its default fields and requires it; to search `a` for both, write `a:(b c)`"
        ]
    );
    assert_eq!(
        shown("a:b c", Dialect::Graylog),
        [
            "lucene_bare_term Hint 0:4-0:5 `c` has no field, so Graylog searches it in every field; to search `a` for both, write `a:(b c)`"
        ]
    );
    assert_eq!(shown("a:b AND c", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("a:b and c", Dialect::Elastic),
        [
            "lucene_lowercase_operator Warning 0:4-0:7 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND"
        ]
    );
    assert_eq!(shown("a:b >= c", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("a:b \"c d\"", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:4-0:9 `\"c d\"` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(b \"c d\")`"
        ]
    );
    assert_eq!(shown("a:b OR c", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("a:b NOT c", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("a:b <= c", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("a:b < c", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("a:b > c", Dialect::Elastic), Vec::<String>::new());
}

#[test]
fn a_slash_glued_to_a_term_starts_a_regexp() {
    assert_eq!(
        shown("a/b/c", Dialect::Elastic),
        [
            "lucene_unescaped_slash Warning 0:1-0:4 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value"
        ]
    );
    assert_eq!(shown("a /b/ c", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("path:/var/log", Dialect::Elastic),
        [
            "lucene_unescaped_slash Warning 0:5-0:10 `/var/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value"
        ]
    );
    assert_eq!(
        shown("x /b/c", Dialect::Elastic),
        [
            "lucene_unescaped_slash Warning 0:2-0:5 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value"
        ]
    );
    assert_eq!(shown("/b/ c", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("/b/c", Dialect::Elastic),
        [
            "lucene_unescaped_slash Warning 0:0-0:3 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value"
        ]
    );
    assert_eq!(
        shown("a:/b/ c", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:6-0:7 `c` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(/b/ c)`"
        ]
    );
    assert_eq!(
        shown("a:/b/c", Dialect::Elastic),
        [
            "lucene_unescaped_slash Warning 0:2-0:5 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value"
        ]
    );
    assert_eq!(
        shown("zz a:/b/c", Dialect::Elastic),
        [
            "lucene_unescaped_slash Warning 0:5-0:8 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value"
        ]
    );
    assert_eq!(
        shown("zz/b/", Dialect::Elastic),
        [
            "lucene_unescaped_slash Warning 0:2-0:5 `/b/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value"
        ]
    );
    assert_eq!(
        shown("a:b/c/", Dialect::Elastic),
        [
            "lucene_unescaped_slash Warning 0:3-0:6 `/c/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value"
        ]
    );
    assert_eq!(
        shown("zz a:/b/ x", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:9-0:10 `x` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(/b/ x)`"
        ]
    );
    assert_eq!(
        shown("a:b c:/d/ e", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:10-0:11 `e` has no field, so Elasticsearch searches it in every field; to search `c` for both, write `c:(/d/ e)`"
        ]
    );
    assert_eq!(shown("a:b c:/d/", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("a:b c:/d/e", Dialect::Elastic),
        [
            "lucene_unescaped_slash Warning 0:6-0:9 `/d/` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value"
        ]
    );
}
#[test]
fn a_wildcard_in_a_field_name_is_an_error_with_its_escape_as_the_fix() {
    assert_eq!(
        shown("book.*:x", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:0-0:6 Lucene rejects `*` or `?` in a field name; escape it (`book.\\*:`) => book.\\*"
        ]
    );
    assert_eq!(
        shown("bo?k:x", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:0-0:4 Lucene rejects `*` or `?` in a field name; escape it (`book.\\*:`) => bo\\?k"
        ]
    );
    assert_eq!(
        shown("a*b?:x", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:0-0:4 Lucene rejects `*` or `?` in a field name; escape it (`book.\\*:`) => a\\*b\\?"
        ]
    );
    assert_eq!(shown("book.\\*:x", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab:cd*", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("*:x", Dialect::Elastic), Vec::<String>::new());
}

#[test]
fn a_one_sided_range_with_a_space_is_searched_as_text() {
    assert_eq!(shown("size:>10", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("size:>10", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(
        shown("size:> 10", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:7-0:9 `10` has no field, so Elasticsearch searches it in every field; to search `size` for both, write `size:(> 10)`",
            "lucene_range_operator Warning 0:5-0:9 `size:>` needs its value without a space (`size:>10`); as written, Elasticsearch searches `size` for the text `>` and the next word in every field => >10"
        ]
    );
    assert_eq!(
        shown("size:> 10", Dialect::Graylog),
        [
            "lucene_bare_term Hint 0:7-0:9 `10` has no field, so Graylog searches it in every field; to search `size` for both, write `size:(> 10)`",
            "lucene_range_operator Warning 0:5-0:9 `size:>` needs its value without a space (`size:>10`); as written, Elasticsearch searches `size` for the text `>` and the next word in every field => >10"
        ]
    );
    assert_eq!(
        shown("size:>= 10 x", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:8-0:10 `10` has no field, so Elasticsearch searches it in every field; to search `size` for both, write `size:(>= 10)`",
            "lucene_range_operator Warning 0:5-0:10 `size:>=` needs its value without a space (`size:>=10`); as written, Elasticsearch searches `size` for the text `>=` and the next word in every field => >=10"
        ]
    );
    assert_eq!(
        shown("size:>= 10 x", Dialect::Graylog),
        [
            "lucene_bare_term Hint 0:8-0:10 `10` has no field, so Graylog searches it in every field; to search `size` for both, write `size:(>= 10)`",
            "lucene_range_operator Warning 0:5-0:10 `size:>=` needs its value without a space (`size:>=10`); as written, Elasticsearch searches `size` for the text `>=` and the next word in every field => >=10"
        ]
    );
    assert_eq!(
        shown("a:<  10", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:5-0:7 `10` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(< 10)`",
            "lucene_range_operator Warning 0:2-0:3 `a:<` needs its value without a space (`a:<10`); as written, Elasticsearch searches `a` for the text `<`"
        ]
    );
    assert_eq!(
        shown("a:<  10", Dialect::Graylog),
        [
            "lucene_bare_term Hint 0:5-0:7 `10` has no field, so Graylog searches it in every field; to search `a` for both, write `a:(< 10)`",
            "lucene_range_operator Warning 0:2-0:3 `a:<` needs its value without a space (`a:<10`); as written, Elasticsearch searches `a` for the text `<`"
        ]
    );
    assert_eq!(
        shown("a:< 10", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:4-0:6 `10` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(< 10)`",
            "lucene_range_operator Warning 0:2-0:6 `a:<` needs its value without a space (`a:<10`); as written, Elasticsearch searches `a` for the text `<` and the next word in every field => <10"
        ]
    );
    assert_eq!(
        shown("a:< 10", Dialect::Graylog),
        [
            "lucene_bare_term Hint 0:4-0:6 `10` has no field, so Graylog searches it in every field; to search `a` for both, write `a:(< 10)`",
            "lucene_range_operator Warning 0:2-0:6 `a:<` needs its value without a space (`a:<10`); as written, Elasticsearch searches `a` for the text `<` and the next word in every field => <10"
        ]
    );
    assert_eq!(
        shown("a:<=\n10", Dialect::Elastic),
        [
            "lucene_bare_term Hint 1:0-1:2 `10` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(<= 10)`",
            "lucene_range_operator Warning 0:2-0:4 `a:<=` needs its value without a space (`a:<=10`); as written, Elasticsearch searches `a` for the text `<=`"
        ]
    );
    assert_eq!(
        shown("a:<=\n10", Dialect::Graylog),
        [
            "lucene_bare_term Hint 1:0-1:2 `10` has no field, so Graylog searches it in every field; to search `a` for both, write `a:(<= 10)`",
            "lucene_range_operator Warning 0:2-0:4 `a:<=` needs its value without a space (`a:<=10`); as written, Elasticsearch searches `a` for the text `<=`"
        ]
    );
    assert_eq!(
        shown("a:> (b)", Dialect::Elastic),
        [
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`"
        ]
    );
    assert_eq!(
        shown("a:> (b)", Dialect::Graylog),
        [
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`"
        ]
    );
    assert_eq!(
        shown("a:> b:c", Dialect::Elastic),
        [
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`"
        ]
    );
    assert_eq!(
        shown("a:> b:c", Dialect::Graylog),
        [
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`"
        ]
    );
    assert_eq!(shown("a:b", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("a:b", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(shown("a:\"x\"", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("a:\"x\"", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(
        shown("a:>", Dialect::Elastic),
        [
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`"
        ]
    );
    assert_eq!(
        shown("a:>", Dialect::Graylog),
        [
            "lucene_range_operator Warning 0:2-0:3 `a:>` needs its value without a space (`a:>10`); as written, Elasticsearch searches `a` for the text `>`"
        ]
    );
    assert_eq!(
        shown("zz a:>= 10 AND b:1", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:8-0:10 `10` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:(>= 10)`",
            "lucene_range_operator Warning 0:5-0:10 `a:>=` needs its value without a space (`a:>=10`); as written, Elasticsearch searches `a` for the text `>=` and the next word in every field => >=10"
        ]
    );
    assert_eq!(
        shown("zz a:>= 10 AND b:1", Dialect::Graylog),
        [
            "lucene_bare_term Hint 0:8-0:10 `10` has no field, so Graylog searches it in every field; to search `a` for both, write `a:(>= 10)`",
            "lucene_range_operator Warning 0:5-0:10 `a:>=` needs its value without a space (`a:>=10`); as written, Elasticsearch searches `a` for the text `>=` and the next word in every field => >=10"
        ]
    );
    assert_eq!(
        shown("a:>10", Dialect::CarbonBlack),
        [
            "lucene_elasticsearch_only Warning 0:2-0:5 `a:>10` is Elasticsearch's one-sided range; Carbon Black searches `>10` as text. Use `[a TO *]`"
        ]
    );
    assert_eq!(shown("a:>", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(
        shown("a:<=5", Dialect::CarbonBlack),
        [
            "lucene_elasticsearch_only Warning 0:2-0:5 `a:<=5` is Elasticsearch's one-sided range; Carbon Black searches `<=5` as text. Use `[a TO *]`"
        ]
    );
    assert_eq!(shown("a:5", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(shown("a:x>y", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(
        shown("a:>= 10", Dialect::CarbonBlack),
        [
            "lucene_bare_term Warning 0:5-0:7 `10` has no field, so Carbon Black searches its default fields and requires it; to search `a` for both, write `a:(>= 10)`",
            "lucene_elasticsearch_only Warning 0:2-0:4 `a:>=` is Elasticsearch's one-sided range; Carbon Black searches `>=` as text. Use `[a TO *]`"
        ]
    );
    assert_eq!(
        shown("a:<5 b", Dialect::CarbonBlack),
        [
            "lucene_bare_term Warning 0:5-0:6 `b` has no field, so Carbon Black searches its default fields and requires it; to search `a` for both, write `a:(<5 b)`",
            "lucene_elasticsearch_only Warning 0:2-0:4 `a:<5` is Elasticsearch's one-sided range; Carbon Black searches `<5` as text. Use `[a TO *]`"
        ]
    );
}

#[test]
fn carbon_black_reads_elasticsearch_field_syntax_literally() {
    assert_eq!(
        shown("_exists_:x", Dialect::CarbonBlack),
        [
            "lucene_elasticsearch_only Warning 0:0-0:8 `_exists_:field` is Elasticsearch syntax; Carbon Black searches a field named `_exists_`. Use `field:*`"
        ]
    );
    assert_eq!(
        shown("a\\*b:x", Dialect::CarbonBlack),
        [
            "lucene_elasticsearch_only Warning 0:0-0:4 `\\*` in a field name is an Elasticsearch field pattern; Carbon Black reads a literal field name"
        ]
    );
    assert_eq!(
        shown("a\\?b:x", Dialect::CarbonBlack),
        [
            "lucene_elasticsearch_only Warning 0:0-0:4 `\\*` in a field name is an Elasticsearch field pattern; Carbon Black reads a literal field name"
        ]
    );
    assert_eq!(shown("ab:x", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(
        shown("_exists_x:y", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("a*:x", Dialect::CarbonBlack),
        [
            "lucene_parse_error Error 0:0-0:2 Lucene rejects `*` or `?` in a field name; escape it (`book.\\*:`) => a\\*"
        ]
    );
    assert_eq!(shown("_exists_:x", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("_exists_:x", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(shown("a\\*b:x", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("a\\*b:x", Dialect::Graylog), Vec::<String>::new());
}

#[test]
fn elasticsearch_fuzziness_is_zero_one_two_or_auto() {
    assert_eq!(shown("ab~", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~0", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~1", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~2", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("ab~3", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:4 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~3`; use `~2` or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~-1", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~-1`; use `~2` or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~0.5", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects a fractional fuzziness (`~0.5`); use `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(shown("ab~1.0", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~2.0", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("ab~1.5", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects a fractional fuzziness (`~1.5`); use `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(shown("ab~AUTO", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~auto", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("ab~x", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:4 Elasticsearch rejects the fuzziness `x`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(shown("ab~+1", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~1f", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~1D", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~1e0", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("ab~1e1", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~1e1`; use `~2` or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~1E-1", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:7 Elasticsearch rejects a fractional fuzziness (`~1E-1`); use `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~.5", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch rejects a fractional fuzziness (`~.5`); use `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~5.", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~5.`; use `~2` or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~.", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:4 Elasticsearch rejects the fuzziness `.`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~1e", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch rejects the fuzziness `1e`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~1e+", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects the fuzziness `1e+`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~e1", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch rejects the fuzziness `e1`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~1.2.3", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:8 Elasticsearch rejects the fuzziness `1.2.3`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~NaN", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects the fuzziness `NaN`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(shown("ab~0x1", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~-0x1", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("ab~-F", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:5 Elasticsearch rejects the fuzziness `-F`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~1ff", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects the fuzziness `1ff`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~1e1x", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:7 Elasticsearch rejects the fuzziness `1e1x`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(shown("ab~00001", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~-0.5", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("ab~1.000", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("ab~2.5e0", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:2-0:8 Elasticsearch rejects a fractional fuzziness (`~2.5e0`); use `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(shown("\"a b\"~3", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("ab~2 cd~9", Dialect::Elastic),
        [
            "lucene_fuzzy Error 0:7-0:9 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~9`; use `~2` or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~3", Dialect::Graylog),
        [
            "lucene_fuzzy Error 0:2-0:4 Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~3`; use `~2` or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~x", Dialect::Graylog),
        [
            "lucene_fuzzy Error 0:2-0:4 Elasticsearch rejects the fuzziness `x`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
    assert_eq!(
        shown("ab~0.5", Dialect::Graylog),
        [
            "lucene_fuzzy Error 0:2-0:6 Elasticsearch rejects a fractional fuzziness (`~0.5`); use `~0`, `~1`, `~2`, or `~AUTO`"
        ]
    );
}

#[test]
fn carbon_black_fuzziness_is_a_lucene_edit_distance() {
    assert_eq!(shown("ab~", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(shown("ab~0", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(shown("ab~1", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(shown("ab~2", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(shown("ab~2.0", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(
        shown("ab~3", Dialect::CarbonBlack),
        ["lucene_fuzzy Warning 0:2-0:4 Lucene allows at most 2 edits; `~3` is searched as `~2`"]
    );
    assert_eq!(
        shown("ab~2.5", Dialect::CarbonBlack),
        [
            "lucene_fuzzy Warning 0:2-0:6 Lucene rejects a fractional edit distance; use `~1` or `~2`"
        ]
    );
    assert_eq!(
        shown("ab~1.5", Dialect::CarbonBlack),
        [
            "lucene_fuzzy Warning 0:2-0:6 Lucene rejects a fractional edit distance; use `~1` or `~2`"
        ]
    );
    assert_eq!(shown("ab~1.0", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(shown("ab~0.5", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(shown("ab~0.0", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(
        shown("ab~-1", Dialect::CarbonBlack),
        [
            "lucene_fuzzy Warning 0:2-0:5 a fuzzy edit distance cannot be negative; Lucene rejects the query"
        ]
    );
    assert_eq!(shown("ab~-0", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(
        shown("ab~-0.5", Dialect::CarbonBlack),
        [
            "lucene_fuzzy Warning 0:2-0:7 a fuzzy edit distance cannot be negative; Lucene rejects the query"
        ]
    );
    assert_eq!(shown("ab~x", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(
        shown("ab~100", Dialect::CarbonBlack),
        ["lucene_fuzzy Warning 0:2-0:6 Lucene allows at most 2 edits; `~100` is searched as `~2`"]
    );
    assert_eq!(
        shown("\"a b\"~3", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
}

#[test]
fn a_regexp_problem_is_a_warning_without_a_field() {
    assert_eq!(
        shown("a:/(ab/", Dialect::Elastic),
        [
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
    assert_eq!(
        shown("a:/(ab/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
    assert_eq!(
        shown("a:/(ab/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:2-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
    assert_eq!(
        shown("/(ab/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:0-0:5 invalid Lucene regular expression: the group opened at position 0 is never closed; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing"
        ]
    );
    assert_eq!(
        shown("/(ab/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:0-0:5 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
    assert_eq!(
        shown("/(ab/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:0-0:5 invalid Lucene regular expression: the group opened at position 0 is never closed; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing"
        ]
    );
    assert_eq!(
        shown("a:/ab)/", Dialect::Elastic),
        ["lucene_regexp Error 0:5-0:6 invalid Lucene regular expression: unexpected `)`"]
    );
    assert_eq!(
        shown("a:/ab)/", Dialect::Graylog),
        ["lucene_regexp Error 0:5-0:6 invalid Lucene regular expression: unexpected `)`"]
    );
    assert_eq!(
        shown("a:/ab)/", Dialect::CarbonBlack),
        ["lucene_regexp Warning 0:5-0:6 invalid Lucene regular expression: unexpected `)`"]
    );
    assert_eq!(
        shown("/ab)/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:3-0:4 invalid Lucene regular expression: unexpected `)`; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing"
        ]
    );
    assert_eq!(
        shown("/ab)/", Dialect::Graylog),
        ["lucene_regexp Error 0:3-0:4 invalid Lucene regular expression: unexpected `)`"]
    );
    assert_eq!(
        shown("/ab)/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:3-0:4 invalid Lucene regular expression: unexpected `)`; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing"
        ]
    );
    assert_eq!(
        shown("a:/é(/", Dialect::Elastic),
        [
            "lucene_regexp Error 0:2-0:6 invalid Lucene regular expression: the expression ends too early"
        ]
    );
    assert_eq!(
        shown("a:/é(/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:2-0:6 invalid Lucene regular expression: the expression ends too early"
        ]
    );
    assert_eq!(
        shown("a:/é(/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:2-0:6 invalid Lucene regular expression: the expression ends too early"
        ]
    );
    assert_eq!(
        shown("éé:/ab{/", Dialect::Elastic),
        [
            "lucene_regexp Error 0:3-0:8 invalid Lucene regular expression: `{` must be followed by a number (`{n}`, `{n,}`, or `{n,m}`)"
        ]
    );
    assert_eq!(
        shown("éé:/ab{/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:3-0:8 invalid Lucene regular expression: `{` must be followed by a number (`{n}`, `{n,}`, or `{n,m}`)"
        ]
    );
    assert_eq!(
        shown("éé:/ab{/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:3-0:8 invalid Lucene regular expression: `{` must be followed by a number (`{n}`, `{n,}`, or `{n,m}`)"
        ]
    );
    assert_eq!(
        shown("a:/[ab/", Dialect::Elastic),
        [
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: expected `]` to close the character class"
        ]
    );
    assert_eq!(
        shown("a:/[ab/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: expected `]` to close the character class"
        ]
    );
    assert_eq!(
        shown("a:/[ab/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:2-0:7 invalid Lucene regular expression: expected `]` to close the character class"
        ]
    );
    assert_eq!(
        shown("a:/a{2,1}/", Dialect::Elastic),
        [
            "lucene_regexp Error 0:2-0:10 invalid Lucene regular expression: repetition `{2,1}` is out of order"
        ]
    );
    assert_eq!(
        shown("a:/a{2,1}/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:2-0:10 invalid Lucene regular expression: repetition `{2,1}` is out of order"
        ]
    );
    assert_eq!(
        shown("a:/a{2,1}/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:2-0:10 invalid Lucene regular expression: repetition `{2,1}` is out of order"
        ]
    );
    assert_eq!(
        shown("a:/<1-/", Dialect::Elastic),
        [
            "lucene_regexp Error 0:3-0:4 invalid Lucene regular expression: `<` starts a numeric interval `<n-m>` that is never closed; escape it as `\\<`"
        ]
    );
    assert_eq!(
        shown("a:/<1-/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:3-0:4 invalid Lucene regular expression: `<` starts a numeric interval `<n-m>` that is never closed; escape it as `\\<`"
        ]
    );
    assert_eq!(
        shown("a:/<1-/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:3-0:4 invalid Lucene regular expression: `<` starts a numeric interval `<n-m>` that is never closed; escape it as `\\<`"
        ]
    );
    assert_eq!(
        shown("a:/ab~/", Dialect::Elastic),
        [
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: the expression ends too early"
        ]
    );
    assert_eq!(
        shown("a:/ab~/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:2-0:7 invalid Lucene regular expression: the expression ends too early"
        ]
    );
    assert_eq!(
        shown("a:/ab~/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:2-0:7 invalid Lucene regular expression: the expression ends too early"
        ]
    );
    assert_eq!(shown("a:/a&b/", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("a:/a&b/", Dialect::Graylog),
        [
            "graylog_regex_operator Warning 0:4-0:5 `&` is intersection in a Lucene regular expression, not the character, and Graylog's validator does not say so; escape it as `\\&`"
        ]
    );
    assert_eq!(shown("a:/a&b/", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(shown("a:/#/", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("a:/#/", Dialect::Graylog),
        [
            "graylog_regex_operator Warning 0:3-0:4 `#` is the empty language (it matches nothing) in a Lucene regular expression, not the character, and Graylog's validator does not say so; escape it as `\\#`"
        ]
    );
    assert_eq!(shown("a:/#/", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(shown("a:/@/", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("a:/@/", Dialect::Graylog),
        [
            "graylog_regex_operator Warning 0:3-0:4 `@` is any string in a Lucene regular expression, not the character, and Graylog's validator does not say so; escape it as `\\@`"
        ]
    );
    assert_eq!(shown("a:/@/", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(
        shown("a:/a|/", Dialect::Elastic),
        [
            "lucene_regexp Error 0:2-0:6 invalid Lucene regular expression: the expression ends too early"
        ]
    );
    assert_eq!(
        shown("a:/a|/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:2-0:6 invalid Lucene regular expression: the expression ends too early"
        ]
    );
    assert_eq!(
        shown("a:/a|/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:2-0:6 invalid Lucene regular expression: the expression ends too early"
        ]
    );
    assert_eq!(shown("a:/a**/", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("a:/a**/", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(shown("a:/a**/", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(
        shown("a:/[z-a]/", Dialect::Elastic),
        [
            "lucene_regexp Error 0:7-0:8 invalid Lucene regular expression: character range `z-a` is out of order"
        ]
    );
    assert_eq!(
        shown("a:/[z-a]/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:7-0:8 invalid Lucene regular expression: character range `z-a` is out of order"
        ]
    );
    assert_eq!(
        shown("a:/[z-a]/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:7-0:8 invalid Lucene regular expression: character range `z-a` is out of order"
        ]
    );
    assert_eq!(shown("a:/a(b)c/", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("a:/a(b)c/", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(
        shown("a:/a(b)c/", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("(a:/(b/ OR /(c/)", Dialect::Elastic),
        [
            "lucene_regexp Error 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
            "lucene_regexp Warning 0:11-0:15 invalid Lucene regular expression: the group opened at position 0 is never closed; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing"
        ]
    );
    assert_eq!(
        shown("(a:/(b/ OR /(c/)", Dialect::Graylog),
        [
            "lucene_regexp Error 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
            "lucene_regexp Error 0:11-0:15 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
    assert_eq!(
        shown("(a:/(b/ OR /(c/)", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed",
            "lucene_regexp Warning 0:11-0:15 invalid Lucene regular expression: the group opened at position 0 is never closed; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing"
        ]
    );
    assert_eq!(
        shown("a:(/(b/)", Dialect::Elastic),
        [
            "lucene_regexp Error 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
    assert_eq!(
        shown("a:(/(b/)", Dialect::Graylog),
        [
            "lucene_regexp Error 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
    assert_eq!(
        shown("a:(/(b/)", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:3-0:7 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
    assert_eq!(
        shown("a:b AND c:/(d/ x", Dialect::Elastic),
        [
            "lucene_bare_term Hint 0:15-0:16 `x` has no field, so Elasticsearch searches it in every field; to search `c` for both, write `c:(/(d/ x)`",
            "lucene_regexp Error 0:10-0:14 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
    assert_eq!(
        shown("a:b AND c:/(d/ x", Dialect::Graylog),
        [
            "lucene_bare_term Hint 0:15-0:16 `x` has no field, so Graylog searches it in every field; to search `c` for both, write `c:(/(d/ x)`",
            "lucene_regexp Error 0:10-0:14 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
    assert_eq!(
        shown("a:b AND c:/(d/ x", Dialect::CarbonBlack),
        [
            "lucene_bare_term Warning 0:15-0:16 `x` has no field, so Carbon Black searches its default fields and requires it; to search `c` for both, write `c:(/(d/ x)`",
            "lucene_regexp Warning 0:10-0:14 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
}

#[test]
fn regexp_habits_from_other_engines_are_literal_text_in_lucene() {
    assert_eq!(
        shown("a:/(?:ab)/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:3-0:5 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part"
        ]
    );
    assert_eq!(
        shown("a:/(?:ab)/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:3-0:5 `(?:ab…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same"
        ]
    );
    assert_eq!(
        shown("a:/(?:ab)/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:3-0:5 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part"
        ]
    );
    assert_eq!(
        shown("a:/(?i)ab/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:3-0:5 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part"
        ]
    );
    assert_eq!(
        shown("a:/(?i)ab/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:3-0:5 `(?i…` is an inline flag, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text"
        ]
    );
    assert_eq!(
        shown("a:/(?i)ab/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:3-0:5 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part"
        ]
    );
    assert_eq!(
        shown("/(?:ab)/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:1-0:3 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part"
        ]
    );
    assert_eq!(
        shown("/(?:ab)/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:1-0:3 `(?:ab…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same"
        ]
    );
    assert_eq!(
        shown("/(?:ab)/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:1-0:3 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part"
        ]
    );
    assert_eq!(
        shown("a:/^ab/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/^ab/", Dialect::Graylog),
        [
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/^ab/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/ab$/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/ab$/", Dialect::Graylog),
        [
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/ab$/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/^ab$/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/^ab$/", Dialect::Graylog),
        [
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/^ab$/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:3-0:4 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)"
        ]
    );
    assert_eq!(shown("a:/a\\^b/", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("a:/a\\^b/", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(
        shown("a:/a\\^b/", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("a:/a(?:b)(?i)/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:4-0:6 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part"
        ]
    );
    assert_eq!(
        shown("a:/a(?:b)(?i)/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:4-0:6 `(?:b…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same",
            "graylog_regex_unsupported Error 0:9-0:11 `(?i…` is an inline flag, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text"
        ]
    );
    assert_eq!(
        shown("a:/a(?:b)(?i)/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:4-0:6 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part"
        ]
    );
    assert_eq!(
        shown("a:/ab(?:/", Dialect::Elastic),
        [
            "lucene_regexp Error 0:2-0:9 invalid Lucene regular expression: the group opened at position 2 is never closed"
        ]
    );
    assert_eq!(
        shown("a:/ab(?:/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:5-0:7 `(?:…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same",
            "lucene_regexp Error 0:2-0:9 invalid Lucene regular expression: the group opened at position 2 is never closed"
        ]
    );
    assert_eq!(
        shown("a:/ab(?:/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:2-0:9 invalid Lucene regular expression: the group opened at position 2 is never closed"
        ]
    );
    assert_eq!(
        shown("a:/é(?:b/", Dialect::Elastic),
        [
            "lucene_regexp Error 0:2-0:9 invalid Lucene regular expression: the group opened at position 1 is never closed"
        ]
    );
    assert_eq!(
        shown("a:/é(?:b/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:4-0:6 `(?:b…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same",
            "lucene_regexp Error 0:2-0:9 invalid Lucene regular expression: the group opened at position 1 is never closed"
        ]
    );
    assert_eq!(
        shown("a:/é(?:b/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:2-0:9 invalid Lucene regular expression: the group opened at position 1 is never closed"
        ]
    );
    assert_eq!(
        shown("a:/éé^/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/éé^/", Dialect::Graylog),
        [
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/éé^/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:5-0:6 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/a\\$ $/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:7-0:8 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/a\\$ $/", Dialect::Graylog),
        [
            "lucene_regexp Warning 0:7-0:8 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)"
        ]
    );
    assert_eq!(
        shown("a:/a\\$ $/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:7-0:8 Lucene regular expressions always match the whole term, so `$` is a literal character, not an anchor; drop it (or escape it as `\\$` to match the character)"
        ]
    );
}

#[test]
fn carbon_black_lowercases_the_tokens_of_a_command_line_field() {
    assert_eq!(
        shown("process_cmdline:/Ab/", Dialect::CarbonBlack),
        [
            "lucene_regexp Hint 0:17-0:18 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there"
        ]
    );
    assert_eq!(
        shown("process_cmdline:/ab/", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("process_cmdline:/a\\Db/", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("process_cmdline:/a\\Sb/", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("process_cmdline:/\\Wb/", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("process_cmdline:/a\"B\"c/", Dialect::CarbonBlack),
        [
            "lucene_regexp Hint 0:19-0:20 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there"
        ]
    );
    assert_eq!(
        shown("process_cmdline:/a\"b\"c/", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("process_cmdline:/[A]/", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("process_cmdline:/[^A]/", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("process_cmdline:/[]A]/", Dialect::CarbonBlack),
        [
            "lucene_regexp Hint 0:19-0:20 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there"
        ]
    );
    assert_eq!(
        shown("process_cmdline:/[a\\]A]/", Dialect::CarbonBlack),
        [
            "lucene_regexp Hint 0:21-0:22 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there"
        ]
    );
    assert_eq!(
        shown("process_cmdline:/[a-z]/", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("process_cmdline:/[^]A]/", Dialect::CarbonBlack),
        [
            "lucene_regexp Hint 0:20-0:21 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there"
        ]
    );
    assert_eq!(
        shown("process_cmdline:/aB(?:c/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:16-0:24 invalid Lucene regular expression: the group opened at position 2 is never closed"
        ]
    );
    assert_eq!(
        shown("process_cmdline:/a\\.B/", Dialect::CarbonBlack),
        [
            "lucene_regexp Hint 0:20-0:21 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there"
        ]
    );
    assert_eq!(
        shown("process_name:/Ab/", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(shown("/Ab/", Dialect::CarbonBlack), Vec::<String>::new());
    assert_eq!(
        shown("process_cmdline:(/Ab/)", Dialect::CarbonBlack),
        [
            "lucene_regexp Hint 0:18-0:19 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there"
        ]
    );
    assert_eq!(
        shown("process_name:(process_cmdline:/Ab/)", Dialect::CarbonBlack),
        [
            "lucene_regexp Hint 0:31-0:32 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there"
        ]
    );
    assert_eq!(
        shown(
            "process_cmdline:(a OR process_name:/Ab/)",
            Dialect::CarbonBlack
        ),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("process_cmdline:/é^Ab/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:18-0:19 Lucene regular expressions always match the whole term, so `^` is a literal character, not an anchor; drop it (or escape it as `\\^` to match the character)",
            "lucene_regexp Hint 0:19-0:20 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there"
        ]
    );
    assert_eq!(
        shown("process_cmdline:/aÉ/", Dialect::CarbonBlack),
        [
            "lucene_regexp Hint 0:18-0:18 Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there"
        ]
    );
    assert_eq!(
        shown("process_cmdline:/\"a/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:17-0:18 invalid Lucene regular expression: `\"` starts a quoted literal that is never closed; escape it as `\\\"`"
        ]
    );
    assert_eq!(
        shown("process_cmdline:/[a/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:16-0:20 invalid Lucene regular expression: expected `]` to close the character class"
        ]
    );
    assert_eq!(
        shown("process_cmdline:/Ab/", Dialect::Elastic),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("process_cmdline:/Ab/", Dialect::Graylog),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("process_cmdline:/(?:Ab)/", Dialect::Elastic),
        [
            "lucene_regexp Warning 0:17-0:19 Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part"
        ]
    );
    assert_eq!(
        shown("process_cmdline:/(?:Ab)/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:17-0:19 `(?:Ab…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same"
        ]
    );
}

#[test]
fn a_regexp_in_graylog_is_checked_for_pcre_only_syntax() {
    assert_eq!(
        shown("a:/(?i)b/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:3-0:5 `(?i…` is an inline flag, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text"
        ]
    );
    assert_eq!(shown("a:/\\d+/", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(shown("a:/b+?/", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(
        shown("a:/b\"c/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:4-0:5 invalid Lucene regular expression: `\"` starts a quoted literal that is never closed; escape it as `\\\"`"
        ]
    );
    assert_eq!(shown("a:/b*+/", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(
        shown("/(?i)b/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:1-0:3 `(?i…` is an inline flag, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text"
        ]
    );
    assert_eq!(
        shown("a:/é(?i)/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:4-0:6 `(?i…` is an inline flag, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text"
        ]
    );
    assert_eq!(
        shown("a:/(?:b/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:3-0:5 `(?:b…` is a non-capturing group, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing; a plain `(…)` group is the same",
            "lucene_regexp Error 0:2-0:8 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
    assert_eq!(
        shown("a:/b(/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:2-0:6 invalid Lucene regular expression: the expression ends too early"
        ]
    );
    assert_eq!(
        shown("a:/b\\p{L}/", Dialect::Graylog),
        [
            "lucene_regexp Error 0:5-0:6 invalid Lucene regular expression: `\\p` is not a Lucene regexp escape; only `\\d \\D \\s \\S \\w \\W` and escaped punctuation are"
        ]
    );
    assert_eq!(
        shown("a:/[[:alpha:]]/", Dialect::Graylog),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("a:/a(?=b)/", Dialect::Graylog),
        [
            "graylog_regex_unsupported Error 0:4-0:6 `(?=b…` is a lookahead, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing"
        ]
    );
}

#[test]
fn a_query_that_reads_like_kql_is_flagged_on_two_signs() {
    assert_eq!(
        shown("a and b", Dialect::Elastic),
        [
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND"
        ]
    );
    assert_eq!(
        shown("a and b AND c >= 1", Dialect::Elastic),
        [
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:14-0:16 `c >=` is KQL; Lucene searches `>=` as a term. Write `c:>=value`",
            "lucene_looks_like_kuery Warning 0:0-0:18 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, `field >= value` ranges); if it is an Elastic rule, set `language: kuery`"
        ]
    );
    assert_eq!(
        shown("size >= 1", Dialect::Elastic),
        [
            "lucene_kuery_syntax Warning 0:5-0:7 `size >=` is KQL; Lucene searches `>=` as a term. Write `size:>=value`"
        ]
    );
    assert_eq!(shown("not a b", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("not a", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("NOT a b", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("not a and b", Dialect::Elastic),
        [
            "lucene_lowercase_operator Warning 0:6-0:9 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_looks_like_kuery Warning 0:0-0:11 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, a leading `not`); if it is an Elastic rule, set `language: kuery`"
        ]
    );
    assert_eq!(
        shown("a and b >= 1 x", Dialect::Elastic),
        [
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:8-0:10 `b >=` is KQL; Lucene searches `>=` as a term. Write `b:>=value`",
            "lucene_looks_like_kuery Warning 0:0-0:14 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, `field >= value` ranges); if it is an Elastic rule, set `language: kuery`"
        ]
    );
    assert_eq!(
        shown("(not a) and b", Dialect::Elastic),
        [
            "lucene_lowercase_operator Warning 0:8-0:11 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND"
        ]
    );
    assert_eq!(
        shown("a:(b", Dialect::Elastic),
        ["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("a:b and (c", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:10-0:10 Lucene syntax error: missing `)`",
            "lucene_lowercase_operator Warning 0:4-0:7 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND"
        ]
    );
    assert_eq!(
        shown("a and (b", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:8-0:8 Lucene syntax error: missing `)`",
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND"
        ]
    );
    assert_eq!(
        shown("x >= 1 and (c", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:13-0:13 Lucene syntax error: missing `)`",
            "lucene_lowercase_operator Warning 0:7-0:10 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:2-0:4 `x >=` is KQL; Lucene searches `>=` as a term. Write `x:>=value`",
            "lucene_looks_like_kuery Warning 0:0-0:13 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, `field >= value` ranges); if it is an Elastic rule, set `language: kuery`"
        ]
    );
    assert_eq!(
        shown("not a and b >= 1", Dialect::Elastic),
        [
            "lucene_lowercase_operator Warning 0:6-0:9 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:12-0:14 `b >=` is KQL; Lucene searches `>=` as a term. Write `b:>=value`",
            "lucene_looks_like_kuery Warning 0:0-0:16 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, `field >= value` ranges, a leading `not`); if it is an Elastic rule, set `language: kuery`"
        ]
    );
    assert_eq!(
        shown("not a and b >= 1 AND (c", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:23-0:23 Lucene syntax error: missing `)`",
            "lucene_lowercase_operator Warning 0:6-0:9 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:12-0:14 `b >=` is KQL; Lucene searches `>=` as a term. Write `b:>=value`",
            "lucene_looks_like_kuery Warning 0:0-0:23 this query reads like Kibana KQL (lower-case `and`/`or`/`not` operators, `field >= value` ranges, a leading `not`); if it is an Elastic rule, set `language: kuery`"
        ]
    );
    assert_eq!(shown("f:a or", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("a or (b", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:7-0:7 Lucene syntax error: missing `)`",
            "lucene_lowercase_operator Warning 0:2-0:4 `or` is a search term in Lucene, not an operator; operators are upper case (`OR`) => OR"
        ]
    );
    assert_eq!(
        shown("not (a", Dialect::Elastic),
        ["lucene_parse_error Error 0:6-0:6 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("a and b >= 1", Dialect::CarbonBlack),
        [
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:8-0:10 `b >=` is KQL; Lucene searches `>=` as a term. Write `b:>=value`"
        ]
    );
    assert_eq!(
        shown("a and b >= 1", Dialect::Graylog),
        [
            "lucene_lowercase_operator Warning 0:2-0:5 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND",
            "lucene_kuery_syntax Warning 0:8-0:10 `b >=` is KQL; Lucene searches `>=` as a term. Write `b:>=value`"
        ]
    );
    assert_eq!(
        shown("not a and b", Dialect::CarbonBlack),
        [
            "lucene_lowercase_operator Warning 0:6-0:9 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND"
        ]
    );
    assert_eq!(
        shown("not a and b", Dialect::Graylog),
        [
            "lucene_lowercase_operator Warning 0:6-0:9 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND"
        ]
    );
}

#[test]
fn a_graylog_query_is_checked_for_analyzed_fields_and_leading_wildcards() {
    assert_eq!(
        shown("message:/a/", Dialect::Graylog),
        [
            "graylog_analyzed_field Warning 0:8-0:11 `message` is analysed (tokenised and lower-cased), so a regex on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes"
        ]
    );
    assert_eq!(shown("message:/a/", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("full_message:/a/", Dialect::Graylog),
        [
            "graylog_analyzed_field Warning 0:13-0:16 `full_message` is analysed (tokenised and lower-cased), so a regex on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes"
        ]
    );
    assert_eq!(
        shown("full_message:/a/", Dialect::Elastic),
        Vec::<String>::new()
    );
    assert_eq!(shown("other:/a/", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(shown("other:/a/", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("message:/a/ AND x:1", Dialect::Graylog),
        [
            "graylog_analyzed_field Warning 0:8-0:11 `message` is analysed (tokenised and lower-cased), so a regex on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes"
        ]
    );
    assert_eq!(
        shown("message:/a/ AND x:1", Dialect::Elastic),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("message:*a", Dialect::Graylog),
        [
            "graylog_leading_wildcard Error 0:8-0:10 `*a` starts with `*`: Graylog refuses a leading wildcard (\"'*' or '?' not allowed as first character\") unless the server sets `allow_leading_wildcard_searches`; a regex with a leading `.*` is the portable form (`message:/.*a/`)",
            "graylog_analyzed_field Warning 0:8-0:10 `message` is analysed (tokenised and lower-cased), so a wildcard on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes"
        ]
    );
    assert_eq!(shown("message:*a", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("message:a*", Dialect::Graylog),
        [
            "graylog_analyzed_field Warning 0:8-0:10 `message` is analysed (tokenised and lower-cased), so a wildcard on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes"
        ]
    );
    assert_eq!(shown("message:a*", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("message:>5", Dialect::Graylog),
        [
            "graylog_analyzed_field Warning 0:8-0:10 `message` is analysed (tokenised and lower-cased), so a range on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes"
        ]
    );
    assert_eq!(shown("message:>5", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("message:[1 TO 5]", Dialect::Graylog),
        [
            "graylog_analyzed_field Warning 0:8-0:16 `message` is analysed (tokenised and lower-cased), so a range on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes"
        ]
    );
    assert_eq!(
        shown("message:[1 TO 5]", Dialect::Elastic),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("other:*a", Dialect::Graylog),
        [
            "graylog_leading_wildcard Error 0:6-0:8 `*a` starts with `*`: Graylog refuses a leading wildcard (\"'*' or '?' not allowed as first character\") unless the server sets `allow_leading_wildcard_searches`; a regex with a leading `.*` is the portable form (`other:/.*a/`)"
        ]
    );
    assert_eq!(shown("other:*a", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("*a", Dialect::Graylog),
        [
            "graylog_leading_wildcard Error 0:0-0:2 `*a` starts with `*`: Graylog refuses a leading wildcard (\"'*' or '?' not allowed as first character\") unless the server sets `allow_leading_wildcard_searches`; a regex with a leading `.*` on a field is the portable form"
        ]
    );
    assert_eq!(shown("*a", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("a\\\\b", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(shown("a\\\\b", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("x:[1 TO *]", Dialect::Graylog),
        [
            "graylog_open_range Error 0:8-0:9 Graylog's query validator refuses `*` as a range bound, so deploy cannot save the definition; write `x:>=1`"
        ]
    );
    assert_eq!(shown("x:[1 TO *]", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("x:[1 TO 5]", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(shown("x:[1 TO 5]", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("x:{1 TO 5}", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(shown("x:{1 TO 5}", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(shown("x:[1 TO 5}", Dialect::Graylog), Vec::<String>::new());
    assert_eq!(shown("x:[1 TO 5}", Dialect::Elastic), Vec::<String>::new());
    assert_eq!(
        shown("x:[1 TO 5] OR y:{*", Dialect::Graylog),
        ["lucene_parse_error Error 0:18-0:18 Lucene syntax error: missing `TO`"]
    );
    assert_eq!(
        shown("x:[1 TO 5] OR y:{*", Dialect::Elastic),
        ["lucene_parse_error Error 0:18-0:18 Lucene syntax error: missing `TO`"]
    );
    assert_eq!(
        shown("x:*", Dialect::Graylog),
        [
            "graylog_leading_wildcard Error 0:2-0:3 `*` starts with `*`: Graylog refuses a leading wildcard (\"'*' or '?' not allowed as first character\") unless the server sets `allow_leading_wildcard_searches`; to match any value, write `_exists_:x`"
        ]
    );
    assert_eq!(shown("x:*", Dialect::Elastic), Vec::<String>::new());
}

#[test]
fn a_blank_tail_after_the_error_is_not_part_of_its_span() {
    assert_eq!(
        shown("a:(b", Dialect::Elastic),
        ["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("a:(b  ", Dialect::Elastic),
        ["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("a:(b \n ", Dialect::Elastic),
        ["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("a ) ", Dialect::Elastic),
        ["lucene_parse_error Error 0:2-0:3 Lucene syntax error near `)`"]
    );
    assert_eq!(
        shown("a ) b", Dialect::Elastic),
        ["lucene_parse_error Error 0:2-0:3 Lucene syntax error near `)`"]
    );
    assert_eq!(
        shown("\"abc", Dialect::Elastic),
        ["lucene_parse_error Error 0:0-0:4 Lucene syntax error: a quoted phrase is never closed"]
    );
    assert_eq!(
        shown("\"abc  ", Dialect::Elastic),
        ["lucene_parse_error Error 0:0-0:6 Lucene syntax error: a quoted phrase is never closed"]
    );
    assert_eq!(
        shown("a:(b \t", Dialect::Elastic),
        ["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("é:(b  ", Dialect::Elastic),
        ["lucene_parse_error Error 0:4-0:4 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("x\ny:(b\nz", Dialect::CarbonBlack),
        ["lucene_parse_error Error 2:1-2:1 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("x\ny:(b\nz", Dialect::Graylog),
        ["lucene_parse_error Error 2:1-2:1 Lucene syntax error: missing `)`"]
    );
}

#[test]
fn the_carbon_black_checks_see_a_query_with_its_newlines_as_spaces() {
    assert_eq!(
        shown("a:b\nc", Dialect::CarbonBlack),
        [
            "lucene_bare_term Warning 1:0-1:1 `c` has no field, so Carbon Black searches its default fields and requires it; to search `a` for both, write `a:(b c)`"
        ]
    );
    assert_eq!(
        shown("a:b\n c AND d:e or f", Dialect::CarbonBlack),
        [
            "lucene_lowercase_operator Warning 1:11-1:13 `or` is a search term in Lucene, not an operator; operators are upper case (`OR`) => OR",
            "lucene_bare_term Warning 1:1-1:2 `c` has no field, so Carbon Black searches its default fields and requires it; to search `a` for both, write `a:(b c)`"
        ]
    );
    assert_eq!(
        shown("a:(b\n  c", Dialect::CarbonBlack),
        ["lucene_parse_error Error 1:3-1:3 Lucene syntax error: missing `)`"]
    );
    assert_eq!(
        shown("x\nand y", Dialect::CarbonBlack),
        [
            "lucene_lowercase_operator Warning 1:0-1:3 `and` is a search term in Lucene, not an operator; operators are upper case (`AND`) => AND"
        ]
    );
    assert_eq!(
        shown("a\n AND b OR c", Dialect::CarbonBlack),
        [
            "lucene_mixed_operators Warning 1:7-1:9 Lucene has no AND/OR precedence (`a OR b AND c` means `a +b +c`); add parentheses"
        ]
    );
    assert_eq!(
        shown("a:[1 TO\n5]", Dialect::CarbonBlack),
        Vec::<String>::new()
    );
    assert_eq!(
        shown("p:/(\nab/", Dialect::CarbonBlack),
        [
            "lucene_regexp Warning 0:2-1:3 invalid Lucene regular expression: the group opened at position 0 is never closed"
        ]
    );
}

#[test]
fn parse_errors_where_a_blank_precedes_or_an_error_node_follows() {
    assert_eq!(
        shown("ab: \"cd", Dialect::Elastic),
        ["lucene_parse_error Error 0:4-0:7 Lucene syntax error: a quoted phrase is never closed"]
    );
    assert_eq!(
        shown("ab:  /cd", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:5-0:8 `/` starts a Lucene regular expression that is never closed (`/cd`); escape it as `\\/` or quote the value"
        ]
    );
    assert_eq!(
        shown("a AND  \"b", Dialect::Elastic),
        ["lucene_parse_error Error 0:7-0:9 Lucene syntax error: a quoted phrase is never closed"]
    );
    assert_eq!(
        shown("a:\n\"b", Dialect::Elastic),
        ["lucene_parse_error Error 1:0-1:2 Lucene syntax error: a quoted phrase is never closed"]
    );
    assert_eq!(
        shown("AND b", Dialect::Elastic),
        ["lucene_parse_error Error 0:0-0:3 Lucene syntax error near `AND`"]
    );
    assert_eq!(
        shown(") b", Dialect::Elastic),
        ["lucene_parse_error Error 0:0-0:1 Lucene syntax error near `)`"]
    );
    assert_eq!(
        shown("a: )", Dialect::Elastic),
        ["lucene_parse_error Error 0:2-0:3 Lucene syntax error: a clause is missing after `a:`"]
    );
    assert_eq!(
        shown("/", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:0-0:1 `/` starts a Lucene regular expression that is never closed (`/`); escape it as `\\/` or quote the value"
        ]
    );
    assert_eq!(
        shown("a:b/", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:3-0:4 `/` inside a value starts a Lucene regular expression that is never closed (`/`); escape it as `\\/` or quote the value"
        ]
    );
    assert_eq!(
        shown("a:b\"", Dialect::Elastic),
        ["lucene_parse_error Error 0:3-0:4 Lucene syntax error: a quoted phrase is never closed"]
    );
    assert_eq!(
        shown("a:}", Dialect::Elastic),
        ["lucene_parse_error Error 0:2-0:3 Lucene syntax error: a clause is missing after `a:`"]
    );
    assert_eq!(
        shown("!", Dialect::Elastic),
        ["lucene_parse_error Error 0:1-0:1 Lucene syntax error: a clause is missing after `!`"]
    );
    assert_eq!(
        shown("a:(b OR", Dialect::Elastic),
        ["lucene_parse_error Error 0:7-0:7 Lucene syntax error: a clause is missing after `OR`"]
    );
    assert_eq!(
        shown("a:[ TO 5]", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:6-0:7 Lucene syntax error: missing `TO`",
            "lucene_bare_term Hint 0:7-0:8 `5` has no field, so Elasticsearch searches it in every field; to search `a` for both, write `a:([ TO 5)`"
        ]
    );
    assert_eq!(
        shown("a:[1 TO ", Dialect::Elastic),
        [
            "lucene_parse_error Error 0:7-0:7 Lucene syntax error: a range bound is missing (`[a TO b]`; `*` for an open end)"
        ]
    );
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
