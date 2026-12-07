//! The unit tests of the checks, the highlight and the assists.

use super::*;
use crate::check::{VISITS, looks_like_regex};
use crate::highlight::CAPTURES;
use opentide_core::{Diagnostic, Severity, codes};

/// [`super::analyze`] with a Lucene grammar that accepts nothing: the
/// Lucene engine depends on this crate, so its verdict is out of reach
/// here. opentide-lucene's `tests/language_hints.rs` runs the two
/// engines together.
fn analyze(source: &str) -> AnalyzeResult {
    super::analyze(source, |_| false)
}

#[test]
fn range_on_an_ecs_text_field_is_a_hint() {
    let hints = |src: &str| -> Vec<String> {
        analyze(src)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::KUERY_RANGE_TYPE)
            .map(|d| d.message)
            .collect()
    };
    assert_eq!(hints("process.name >= 10").len(), 1);
    assert!(hints("source.port >= 1024").is_empty());
    assert!(hints("@timestamp > now-1d").is_empty());
    assert!(hints("my.custom.count > 5").is_empty());
}

fn codes_of(src: &str) -> Vec<String> {
    analyze(src)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

#[test]
fn detection_query_is_clean() {
    let src = "event.category:process and process.name:(\"cmd.exe\" or powershell.exe) and not user.name:SYSTEM and source.port >= 1024";
    let r = analyze(src);
    assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
    assert!(r.tokens.iter().any(|t| t.capture == "property"));
    assert!(r.tokens.iter().any(|t| t.capture == "keyword"));
}

#[test]
fn not_inside_an_unquoted_value_fails_in_kibana() {
    assert!(codes_of("message: cannot run").contains(&codes::KUERY_PARSE_ERROR.to_string()));
    assert!(codes_of("message:knot and x:1").contains(&codes::KUERY_PARSE_ERROR.to_string()));
    assert!(codes_of("message:knot").is_empty());
    assert!(codes_of("message:\"cannot run\"").is_empty());
    // `\not` escapes the keyword, but Kibana reads `\n` first.
    let c = codes_of("message: can\\not run");
    assert!(!c.contains(&codes::KUERY_PARSE_ERROR.to_string()), "{c:?}");
    assert!(c.contains(&codes::KUERY_ESCAPE.to_string()), "{c:?}");
    assert!(codes_of("not message:x").is_empty());
    assert!(codes_of("process.executable:/var/lib/command-not-found/").is_empty());
    assert!(codes_of("file.name:PROGRA~1").is_empty());
}

/// The embedded `not` finding covers the value and suggests it quoted: the
/// quick fix replaces the finding's range, so a range on `not` alone made
/// `message: cannot run` into `message: can"cannot run" run` (#2925).
#[test]
fn the_embedded_not_fix_quotes_the_whole_value() {
    let fix = |src: &str| {
        let d = find(src, codes::KUERY_PARSE_ERROR).unwrap_or_else(|| panic!("{src}"));
        let span = (
            d.range.start.character as usize,
            d.range.end.character as usize,
        );
        (src.get(span.0..span.1).unwrap().to_owned(), d.suggestion)
    };
    let quoted = |s: &str| Some(s.to_owned());
    assert_eq!(
        fix("message: cannot run"),
        ("cannot run".into(), quoted("\"cannot run\""))
    );
    assert_eq!(
        fix("message:cannot "),
        ("cannot".into(), quoted("\"cannot\""))
    );
    // The value is quoted as Kibana reads it unquoted, and escaped for the
    // quotes: `\"`, `\\` and `\t` stay what they were, `\:` is a `:`.
    assert_eq!(
        fix(r#"message: a\"b cannot run"#),
        (r#"a\"b cannot run"#.into(), quoted(r#""a\"b cannot run""#))
    );
    assert_eq!(
        fix(r"message: C\\temp cannot run"),
        (
            r"C\\temp cannot run".into(),
            quoted(r#""C\\temp cannot run""#)
        )
    );
    assert_eq!(
        fix(r"message: a\tb cannot run"),
        (r"a\tb cannot run".into(), quoted(r#""a\tb cannot run""#))
    );
    assert_eq!(
        fix(r"message: a\:b cannot run"),
        (r"a\:b cannot run".into(), quoted(r#""a:b cannot run""#))
    );
    assert_eq!(
        fix(r"message: \*cannot run"),
        (r"\*cannot run".into(), quoted(r#""*cannot run""#))
    );
    // Kibana trims the decoded value, an escaped tab at its end with it.
    assert_eq!(
        fix(r"message: cannot run\t"),
        (r"cannot run\t".into(), quoted(r#""cannot run""#))
    );
    // A wildcard is literal in quotes: no fix, the finding stays.
    assert_eq!(fix("message: can*not run"), ("can*not run".into(), None));
}

/// `check::quoted` reads back, through the parser and Kibana's decoding, as
/// the value it quotes, and is one quoted string: every text of up to three
/// characters drawn from the ones its escaping is about.
#[test]
fn a_quoted_value_reads_back_as_itself() {
    use crate::syntax::SyntaxKind as K;
    // Exactly: control characters as escapes, so the value stays on one line.
    assert_eq!(
        crate::check::quoted("a\t\r\nb\\\"é\u{b}"),
        "\"a\\t\\r\\nb\\\\\\\"é\u{b}\""
    );
    let alphabet = [
        'a', '\\', '"', '\t', '\r', '\n', '*', ' ', 'é', '😀', 'u', '0', '\u{b}',
    ];
    let mut values = vec![String::new()];
    let mut last = values.clone();
    for _ in 0..3 {
        last = last
            .iter()
            .flat_map(|v| alphabet.iter().map(move |c| format!("{v}{c}")))
            .collect();
        values.extend(last.iter().cloned());
    }
    for value in values {
        let text = crate::check::quoted(&value);
        let source = format!("message:{text}");
        let parsed = crate::parser::parse_memo(&source);
        let (root, parse) = &*parsed;
        assert!(parse.errors.is_empty(), "{source:?}: {:?}", parse.errors);
        let strings: Vec<_> = root
            .descendants_with_tokens()
            .filter(|e| e.kind() == K::QuotedString)
            .collect();
        assert_eq!(strings.len(), 1, "{source:?}");
        assert_eq!(
            usize::from(strings[0].text_range().len()),
            text.len(),
            "{source:?}"
        );
        assert_eq!(
            crate::ecs::literal(&strings[0], &source),
            (value.clone(), false),
            "{source:?}"
        );
    }
}

#[test]
fn lucene_constructs_are_flagged() {
    for src in [
        "bytes:[100 TO 200]",
        "_exists_:host.name",
        "name:jon~2",
        "title:/joh?n/",
        "path:/[a-z]+/",
        "-user.name:root",
    ] {
        assert!(
            codes_of(src).contains(&codes::KUERY_LUCENE_SYNTAX.to_string()),
            "{src}"
        );
    }
}

#[test]
fn kibana_whitespace_and_escape_rules() {
    for src in ["not(a:1)", "a:1 and(b:2)", "(a:1)and(b:2)"] {
        assert!(
            codes_of(src).contains(&codes::KUERY_PARSE_ERROR.to_string()),
            "{src}"
        );
    }
    assert!(codes_of("(a:1) and (b:2)").is_empty());
    assert!(codes_of("x:{1 TO 5}").contains(&codes::KUERY_LUCENE_SYNTAX.to_string()));
    assert!(codes_of("path:\"C:\\temp\\x\"").contains(&codes::KUERY_ESCAPE.to_string()));
    assert!(codes_of("path:\"C:\\\\temp\"").is_empty());
    assert!(codes_of("msg:can\\not").contains(&codes::KUERY_ESCAPE.to_string()));
    let r = analyze("process.name:\"cmd*\"");
    let d = r
        .diagnostics
        .iter()
        .find(|d| d.code == codes::KUERY_QUOTED_WILDCARD)
        .expect("quoted wildcard");
    assert_eq!(d.severity, opentide_core::Severity::Hint);
    assert!(codes_of("x:\"*\"").is_empty());
}

#[test]
fn keywords_are_case_insensitive() {
    assert!(codes_of("a:1 AND b:2 Or NOT c:3").is_empty());
}

fn find(src: &str, code: &str) -> Option<Diagnostic> {
    analyze(src)
        .diagnostics
        .into_iter()
        .find(|d| d.code == code)
}

#[test]
fn trailing_keywords_are_values() {
    // Kibana reads a keyword with no whitespace after it as value text.
    for src in [
        "process.name:cmd.exe or",
        "tags:(a and)",
        "host.os.type:(not)",
        "host.os.type:(windows or)",
        "a:(b or) or c:(d and)",
        "f:{a:1 and}",
        "not",
    ] {
        let r = analyze(src);
        assert!(
            r.diagnostics.iter().all(|d| d.severity != Severity::Error),
            "{src}: {:?}",
            r.diagnostics
        );
    }
    // With whitespace after it, it is a keyword again, and the query fails.
    for src in ["response:200 or ", "response:(200 or )", "tags:(a and )"] {
        assert!(
            codes_of(src).contains(&codes::KUERY_PARSE_ERROR.to_string()),
            "{src}"
        );
    }
    let r = analyze("process.name:cmd.exe or");
    assert!(r.tokens.iter().all(|t| t.capture != "keyword"));
}

#[test]
fn parse_errors_say_what_is_wrong() {
    let message = |src: &str| {
        find(src, codes::KUERY_PARSE_ERROR)
            .unwrap_or_else(|| panic!("{src}"))
            .message
    };
    assert!(message("a:1 b:2").contains("no implicit `and`"));
    assert!(message("message:\"failed login").contains("never closed"));
    assert!(message("(a:1 or b:2").contains("`(` is never closed"));
    assert!(message("process.name:").contains("missing after `process.name:`"));
    assert!(message("a:1 or ").contains("missing after `or`"));
    // `not ` at the very end fails in Kibana as well.
    assert!(codes_of("message:cannot ").contains(&codes::KUERY_PARSE_ERROR.to_string()));
}

#[test]
fn recovery_fragments_get_no_advice() {
    // Kibana reads nothing past the first error: one syntax error, no
    // free-text or Lucene advice on what recovery rebuilt after it.
    for src in [
        r"process\-name:cmd.exe",
        "} or x\" and not  and :b}",
        r"\ not  and 1 :ba:",
    ] {
        let codes = codes_of(src);
        for code in [
            codes::KUERY_FREE_TEXT,
            codes::KUERY_LUCENE_SYNTAX,
            codes::KUERY_LOOKS_LIKE_LUCENE,
        ] {
            assert!(!codes.contains(&code.to_string()), "{src}: {codes:?}");
        }
    }
    // Before the error, and on a clean parse, the advice stays.
    assert!(codes_of("powershell and (b:").contains(&codes::KUERY_FREE_TEXT.to_string()));
    assert!(codes_of("a:[1 TO 2] OR b:x~").contains(&codes::KUERY_LUCENE_SYNTAX.to_string()));
}

#[test]
fn an_unclosed_quote_after_the_first_error_is_named() {
    let d = find("\u{e9}:b1not :b or \"x", codes::KUERY_PARSE_ERROR).expect("an error");
    assert!(
        d.message.ends_with("a quoted string is never closed"),
        "{}",
        d.message
    );
    assert_eq!(d.range.start.character, 14);
}

#[test]
fn an_escaped_line_break_leaves_the_quote_open() {
    // The lexer takes no `\` before a line break inside quotes, so the
    // string never closes; the message says so, from its quote.
    let d = find("a:\"x\\\ny\"", codes::KUERY_PARSE_ERROR).expect("an error");
    assert!(
        d.message.ends_with("a quoted string is never closed"),
        "{}",
        d.message
    );
    assert_eq!(d.range.start.character, 2);
    assert!(find("a:\"x\\ny\"", codes::KUERY_PARSE_ERROR).is_none());
}

#[test]
fn a_missing_value_names_the_field_not_the_bracket() {
    let d = find("a and (b:", codes::KUERY_PARSE_ERROR).expect("an error");
    assert_eq!(d.message, "KQL syntax error: a value is missing after `b:`");
}

#[test]
fn many_diagnostics_convert_their_spans_in_linear_time() {
    // Each diagnostic's range used to scan from the start of the text.
    // A non-ASCII line too: its columns came from a scan of the line.
    for src in [
        format!("a:{}", "\"x ".repeat(8_000)),
        "\u{e9}:\"\u{fc} ".repeat(8_000),
    ] {
        let started = std::time::Instant::now();
        let n = analyze(&src).diagnostics.len();
        assert!(n >= 1);
        assert!(
            started.elapsed() < std::time::Duration::from_secs(2),
            "{n} diagnostics took {:?}",
            started.elapsed()
        );
    }
}

/// An analysis visits each element of its tree once: the checks, the
/// error tokens and the highlight read one walk (ADR 0014 §5a), where
/// they walked it two or three times.
#[test]
fn an_analysis_visits_each_element_once() {
    for src in [
        "source.port:80 and process.name:x",
        "a:{ b:c } and not d < 5",
        "process\\-name:x or (a:\"b\" and c:d*",
        "a: (1 or 2) and",
        ")",
        "",
    ] {
        let root = parser::parse_memo(src).0.clone();
        let elements = root.descendants_with_tokens().count();
        let tokens = root
            .descendants_with_tokens()
            .filter(|e| e.as_token().is_some())
            .count();
        VISITS.set(0);
        CAPTURES.set(0);
        let _ = analyze(src);
        // No other walk: the walk visits every element, and the
        // highlight reads each token once, from it.
        assert_eq!(VISITS.get(), elements, "{src:?}");
        assert_eq!(CAPTURES.get(), tokens, "{src:?}");
    }
}

#[test]
fn analyze_fields_and_ecs_share_one_parse() {
    let src = "source.port:80 and process.name:x";
    let first = parser::parse_memo(src);
    let _ = (analyze(src), fields(src), ecs_diagnostics(src));
    assert!(std::rc::Rc::ptr_eq(&first, &parser::parse_memo(src)));
    assert!(!std::rc::Rc::ptr_eq(&first, &parser::parse_memo("a:1")));
    // A text past the cap is parsed but not kept.
    let large = "a:1 or ".repeat(opentide_parse::MEMO_MAX / 7 + 1) + "b:2";
    let once = parser::parse_memo(&large);
    assert!(!std::rc::Rc::ptr_eq(&once, &parser::parse_memo(&large)));
}

#[test]
fn hints_for_kql_literals() {
    let d = find("user.name:jo?n", codes::KUERY_QUESTION_MARK).expect("?");
    assert_eq!(d.severity, Severity::Hint);
    assert!(find("url.original:/a?b=1", codes::KUERY_QUESTION_MARK).is_none());
    assert!(find("uri:/api/v1/secrets?limit*", codes::KUERY_QUESTION_MARK).is_none());
    assert!(find("path:*/GitHub?Copilot/*", codes::KUERY_QUESTION_MARK).is_some());
    assert!(find("user.name:\"jo?n\"", codes::KUERY_QUESTION_MARK).is_none());
    let d = find("powershell", codes::KUERY_FREE_TEXT).expect("free text");
    assert_eq!(d.severity, Severity::Hint);
    let d = find(
        "process.name:cmd.exe and powershell.exe",
        codes::KUERY_FREE_TEXT,
    )
    .expect("free text after a field");
    assert!(
        d.message
            .contains("process.name:(cmd.exe and powershell.exe)"),
        "{}",
        d.message
    );
    assert!(find("*", codes::KUERY_FREE_TEXT).is_none());
    assert!(find("a:1 and b:2", codes::KUERY_FREE_TEXT).is_none());
    assert!(find("user:{ name:x }", codes::KUERY_FREE_TEXT).is_none());
}

#[test]
fn lucene_text_in_a_kuery_rule() {
    let d = find(
        "_exists_:host.name AND bytes:[100 TO 200]",
        codes::KUERY_LOOKS_LIKE_LUCENE,
    )
    .expect("two signals");
    assert_eq!(d.severity, Severity::Warning);
    assert!(d.message.contains("language: lucene"));
    // One signal alone is not enough.
    assert!(find("bytes:[100 TO 200]", codes::KUERY_LOOKS_LIKE_LUCENE).is_none());
}

#[test]
fn hover_and_completion() {
    let h = hover("a:1 and b:2", 5).expect("hover");
    assert!(h.contains("and"));
    let items = completions("host.name:x ", 12);
    assert!(items.iter().any(|i| i.label == "and"));
    assert!(items.iter().any(|i| i.label == "host.name"));
}

#[test]
fn an_offset_inside_a_character_is_answered_empty() {
    // A cursor inside a decoded escape (`\u00e9` in a double-quoted Tide
    // query) can reach the engine as the second byte of `\u{e9}`.
    let src = "user.name:\u{e9} and host.name:x";
    let inside = src.find('\u{e9}').unwrap() + 1;
    assert!(completions(src, inside).is_empty());
    assert_eq!(hover(src, inside), None);
}

/// Queries with multi-byte text in every place the crate cuts: parse
/// errors, keyword spacing, implicit `and`, regex-looking values and the
/// word lexer's escapes. The ranges are checked in debug builds (`cut`).
const MULTI_BYTE: &[&str] = &[
    "é😀:(é or 😀 and(é😀:1) not(😀) é:{😀:é} é😀 😀:é é:/é^😀/ é:/é/😀/",
    "é:\\é\\😀\\u00e9\\:é\\and😀 or é\u{a0}or\u{a0}😀 é:\"😀 é",
    "é😀 é: < é > 😀 é:(é😀 é:\"😀\" é😀:é😀~2 é:é^😀",
    "not é😀:é and",
];

#[test]
fn multi_byte_text_is_read_whole_everywhere() {
    for query in MULTI_BYTE {
        let result = analyze(query);
        for token in &result.tokens {
            assert!(
                query.get(token.span.start..token.span.end).is_some(),
                "{query}"
            );
        }
        let _ = fields(query);
        for (offset, _) in query.char_indices().chain([(query.len(), ' ')]) {
            let _ = hover(query, offset);
            let _ = completions(query, offset);
            let _ = super::analyze(query.get(..offset).unwrap(), |_| true);
        }
    }
}

#[test]
fn a_regex_looking_value_reads_multi_byte_text() {
    assert!(looks_like_regex("/é^😀/"));
    assert!(!looks_like_regex("/é😀/"));
    assert!(!looks_like_regex("/😀"));
    assert!(!looks_like_regex("//"));
    assert!(!looks_like_regex("/"));
}

#[test]
fn cut_reads_a_range_on_char_boundaries() {
    assert_eq!(cut("é😀x", 0, 2), "é");
    assert_eq!(cut("é😀x", 2, 7), "😀x");
}

/// `this query reads like Lucene (...)` names each kind of Lucene syntax the
/// query holds, once, in the order they appear: what the checks found, not
/// the words of their own messages.
#[test]
fn the_lucene_warning_names_each_kind_found_once_in_order() {
    let said = |src: &str| {
        find(src, codes::KUERY_LOOKS_LIKE_LUCENE)
            .map(|d| d.message)
            .unwrap_or_default()
    };
    for (src, kinds) in [
        (
            "_exists_:host.name AND bytes:[100 TO 200]",
            "`_exists_`, ranges",
        ),
        (
            "bytes:[100 TO 200] AND -user.name:root",
            "ranges, `+`/`-` prefixes",
        ),
        ("a:1 and && and b:[1 TO 2]", "`&&`/`||`, ranges"),
        (
            "path:/[a-z]+/ and bytes:[1 TO 2]",
            "a regular expression, ranges",
        ),
        (
            "name:jon~2 and bytes:[1 TO 2]",
            "fuzzy or boost suffixes, ranges",
        ),
        ("bytes:[1 TO 2] and c:[3 TO 4]", ""),
        (
            "a:[1 TO 2] OR b:x~ OR c:[3 TO 4] OR d:y^2",
            "ranges, fuzzy or boost suffixes",
        ),
    ] {
        let message = said(src);
        if kinds.is_empty() {
            assert_eq!(message, "", "{src}");
        } else {
            assert_eq!(
                message,
                format!(
                    "this query reads like Lucene ({kinds}); if it is an Elastic rule, set `language: lucene`"
                ),
                "{src}"
            );
        }
    }
}
