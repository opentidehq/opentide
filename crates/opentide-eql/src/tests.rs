use super::*;

use crate::catalog::{files, functions_toml, pipes_toml};
use crate::catalog_model::{FunctionsFile, PipesFile};
use crate::highlight::highlight;
use opentide_core::{Severity, codes};
use opentide_highlight::HighlightSpec;

/// The item-by-item read is field for field the whole-file parse (ADR 0013).
#[test]
fn the_catalogs_read_item_by_item_are_the_whole_files() {
    let (functions, pipes) = files();
    let whole: FunctionsFile = toml::from_str(functions_toml()).unwrap();
    assert_eq!(format!("{functions:?}"), format!("{whole:?}"));
    let whole: PipesFile = toml::from_str(pipes_toml()).unwrap();
    assert_eq!(format!("{pipes:?}"), format!("{whole:?}"));
}

/// Codes of errors, warnings, and information; hints are left out.
fn codes_of(src: &str) -> Vec<String> {
    analyze(src)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity != Severity::Hint)
        .map(|d| d.code)
        .collect()
}

/// The first syntax error's message, as `analyze` words it.
fn parse_error(src: &str) -> String {
    analyze(src)
        .diagnostics
        .into_iter()
        .find(|d| d.code == codes::EQL_PARSE_ERROR)
        .map(|d| d.message)
        .unwrap_or_default()
}

/// The hints the tree-sitter engine gave stay: `=` for `==`, and upper-case keywords
/// (#1408 review). The parser adds what it expected.
#[test]
fn syntax_errors_keep_their_hints_and_say_what_was_expected() {
    assert_eq!(
        parse_error("process where a = 1"),
        "EQL syntax error: use `==` for equality; `=` is not a comparison"
    );
    assert_eq!(
        parse_error("process where a == 1 AND b == 2"),
        "EQL syntax error near `AND`: keywords are lower case (`and`)"
    );
    assert_eq!(
        parse_error("sequence WITH maxspan=1m [a where true] [b where true]"),
        "EQL syntax error near `WITH`: keywords are lower case (`with`)"
    );
    let early = parse_error("process where a ==");
    assert!(
        early.starts_with("EQL syntax error: the query ends too early; expected "),
        "{early}"
    );
    assert_eq!(
        parse_error("process where /* unterminated true"),
        "EQL syntax error: this `/*` comment is never closed"
    );
    for (unclosed, message) in [
        ("process where a == \"x", "this \" string is never closed"),
        ("process where a == 'x", "this ' string is never closed"),
        (
            "process where a == \"\"\"x",
            "this \" string is never closed",
        ),
        (
            "process where `a == 1",
            "this ` quoted name is never closed",
        ),
    ] {
        assert_eq!(
            parse_error(unclosed),
            format!("EQL syntax error: {message}"),
            "{unclosed}"
        );
    }
    let near = parse_error("process where a == 1)");
    assert!(
        near.starts_with("EQL syntax error near `)`; expected ") && near.contains("`and`"),
        "{near}"
    );
}

/// #180: a backslash before a multi-byte character panicked.
#[test]
fn an_invalid_escape_of_a_multi_byte_character_is_one_error_on_it() {
    for (src, escaped) in [
        (r#"process where a == "x\é""#, "é"),
        (r#"process where a == "D:\日本""#, "日"),
        (r#"process where a == "tab\😀t""#, "😀"),
    ] {
        let found = analyze(src).diagnostics;
        let errors: Vec<_> = found
            .iter()
            .filter(|d| d.code == codes::EQL_PARSE_ERROR)
            .collect();
        assert_eq!(errors.len(), 1, "{src}: {found:?}");
        assert!(
            errors[0].message.contains(&format!("`\\{escaped}`")),
            "{src}: {}",
            errors[0].message
        );
        let line = src.lines().next().unwrap();
        let start = errors[0].range.start.character as usize;
        let end = errors[0].range.end.character as usize;
        let utf16: Vec<u16> = line.encode_utf16().collect();
        assert_eq!(
            String::from_utf16(&utf16[start..end]).unwrap(),
            format!("\\{escaped}")
        );
    }
}

/// #2591: `\u{D800}` and `\u{110000}` passed the check, but they are no character, so
/// the string had no value and its regex checks were skipped. Elasticsearch refuses both.
#[test]
fn a_unicode_escape_that_is_no_character_is_an_error() {
    for escape in [r"\u{D800}", r"\u{dfff}", r"\u{110000}", r"\u{FFFFFFFF}"] {
        let src = format!(r#"process where a regex "x{escape}y""#);
        let found = analyze(&src).diagnostics;
        let errors: Vec<_> = found
            .iter()
            .filter(|d| d.code == codes::EQL_PARSE_ERROR)
            .collect();
        assert_eq!(errors.len(), 1, "{src}: {found:?}");
        assert!(errors[0].message.contains(escape), "{}", errors[0].message);
        let start = errors[0].range.start.character as usize;
        let end = errors[0].range.end.character as usize;
        assert_eq!(src.get(start..end), Some(escape));
    }
    for escape in [r"\u{D7FF}", r"\u{E000}", r"\u{10FFFF}", r"\u{41}"] {
        let src = format!(r#"process where a == "x{escape}y""#);
        assert_eq!(codes_of(&src), Vec::<String>::new(), "{src}");
        assert!(crate::regex::string_value(&format!("\"{escape}\"")).is_some());
    }
}

/// #2670: `string_value` decoded `\u{1}`, `\u{+41}`, nine digits and an unclosed `\u{41`,
/// which the check refuses (and Elasticsearch with it), so the regex checks warned about a
/// value the query cannot have. The decoder fails exactly when the check reports an error.
#[test]
fn a_malformed_unicode_escape_has_no_value() {
    for escape in [r"\u{1}", r"\u{+41}", r"\u{000000041}", r"\u{41"] {
        let src = format!(r#"process where a regex "^x{escape}""#);
        assert_eq!(
            codes_of(&src),
            vec![codes::EQL_PARSE_ERROR.to_string()],
            "{src}"
        );
        assert_eq!(
            crate::regex::string_value(&format!("\"x{escape}\"")),
            None,
            "{escape}"
        );
    }
}

/// #2670: the escape kernels the check and the decoder share. A span ends past the whole
/// escaped character, on a char boundary; a `\u{h}` decodes to the character `h` names.
#[test]
fn the_escape_kernels_read_whole_characters() {
    for (t, end) in [
        ("\"\\é\"", 4),
        ("\"\\日\"", 5),
        ("\"\\😀\"", 6),
        ("\"\\x\"", 3),
    ] {
        assert_eq!(crate::builder::escaped_end(t, 1), end, "{t}");
        assert!(t.is_char_boundary(end));
    }
    assert_eq!(crate::builder::escaped_end("\"x\"", 1), 3);
    assert_eq!(crate::builder::escaped_end("\"x\"", 9), 3);
    let token = br#""\u{1F600}x""#;
    assert_eq!(
        crate::builder::unicode_escape(token, 1),
        Some((9, '\u{1F600}'))
    );
    for bad in [
        &br#""\u{D800}""#[..],
        br#""\u{110000}""#,
        br#""\u{1}""#,
        br#""\x""#,
    ] {
        assert_eq!(crate::builder::unicode_escape(bad, 1), None);
    }
    assert_eq!(
        crate::regex::string_value(r#""a\u{E9}b\u{1F600}""#).as_deref(),
        Some("aéb😀")
    );
}

#[test]
fn cidr_match_on_a_non_ip_ecs_field_is_a_hint() {
    let found = with_severity(r#"network where cidrMatch(host.name, "10.0.0.0/8")"#);
    assert_eq!(
        found,
        vec![(codes::EQL_ARGUMENT_TYPE.to_string(), Severity::Hint)]
    );
    assert!(with_severity(r#"network where cidrMatch(source.ip, "10.0.0.0/8")"#).is_empty());
    assert!(with_severity(r#"network where cidrMatch(my.custom, "10.0.0.0/8")"#).is_empty());
}

fn with_severity(src: &str) -> Vec<(String, Severity)> {
    analyze(src)
        .diagnostics
        .into_iter()
        .map(|d| (d.code, d.severity))
        .collect()
}

#[test]
fn detection_rule_is_clean() {
    let src = "sequence by host.id with maxspan=1m\n  [process where event.type == \"start\" and process.name : \"cmd.exe\"]\n  [network where startsWith~(process.name, \"cmd\")]";
    let r = analyze(src);
    assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
    assert!(r.tokens.iter().any(|t| t.capture == "function.builtin"));
}

#[test]
fn maxspan_units_follow_the_builder() {
    let c = codes_of("sequence with maxspan=5w [process where true] [file where true]");
    assert!(c.contains(&codes::EQL_MAXSPAN_UNIT.to_string()), "{c:?}");
    let c = codes_of("sequence with maxspan=5 [process where true] [file where true]");
    assert!(c.contains(&codes::EQL_MAXSPAN_UNIT.to_string()), "{c:?}");
    assert!(
        codes_of("sequence with maxspan=500ms [process where true] [file where true]").is_empty()
    );
}

/// The units the completion offers are the ones the proved kernel reads,
/// each with its factor (`opentide_core::duration::maxspan_factor`).
#[test]
fn maxspan_units_are_the_kernels() {
    for (name, factor) in MAXSPAN_UNITS {
        assert_eq!(
            opentide_core::duration::maxspan_factor(name),
            Some(*factor),
            "{name}"
        );
    }
    for other in ["", "w", "M", "MS", "sec", "mss", "ms "] {
        assert_eq!(
            opentide_core::duration::maxspan_factor(other),
            None,
            "{other}"
        );
    }
}

/// A value `str::parse::<u64>` reads, the leading `+` and the bound
/// included, is the one the kernel reads.
#[test]
fn maxspan_values_read_as_str_parse_does() {
    for text in [
        "",
        "+",
        "0",
        "+0",
        "00",
        "7",
        "+7",
        "-7",
        "1.5",
        "18446744073709551615",
        "18446744073709551616",
        "99999999999999999999",
        "1 ",
        "٣",
    ] {
        assert_eq!(
            opentide_core::duration::decimal_u64(text),
            text.parse::<u64>().ok(),
            "{text:?}"
        );
    }
}

#[test]
fn maxspans_are_in_milliseconds() {
    let spans = sequence_maxspans("sequence with maxspan=500ms [a where true] [b where true]");
    assert_eq!(spans.len(), 1);
    assert_eq!(spans[0].1, 500);
    let spans = sequence_maxspans("sequence with maxspan=2h [a where true] [b where true]");
    assert_eq!(spans[0].1, 7_200_000);
}

#[test]
fn endgame_syntax_is_unsupported() {
    assert!(
        codes_of("process where process.name == 'cmd.exe'")
            .contains(&codes::EQL_PARSE_ERROR.to_string()),
        "single quotes are a lexer error in Elasticsearch"
    );
    for src in [
        "process where descendant of [process where true]",
        "process where true | unique process.name",
        "join [process where true] [file where true]",
    ] {
        assert!(
            codes_of(src).contains(&codes::EQL_UNSUPPORTED.to_string()),
            "{src}"
        );
    }
}

#[test]
fn functions_resolve_case_insensitively_and_tilde_is_checked() {
    assert!(
        codes_of("process where startsWth(process.name, \"a\")")
            .contains(&codes::EQL_UNKNOWN_FUNCTION.to_string())
    );
    assert!(
        codes_of("process where startswith(process.name, \"a\")").is_empty(),
        "the registry ignores case"
    );
    assert!(
        codes_of("process where add~(1, 2) == 3")
            .contains(&codes::EQL_UNKNOWN_FUNCTION.to_string())
    );
    assert!(codes_of("process where endsWith~(process.name, \".EXE\")").is_empty());
}

/// `in~`, `like~` and `regex~` are tokens of their own in Elasticsearch's grammar, so none names a
/// function (#4821); after an operand they are still operators.
#[test]
fn a_tilde_operator_is_no_function_name() {
    for word in ["in~", "like~", "regex~"] {
        for src in [
            format!("process where {word}(a)"),
            format!("process where {word} ()"),
            format!("process where not {word}(\"x\")"),
        ] {
            assert!(!crate::parser::parse(&src).errors.is_empty(), "{src}");
            let codes = codes_of(&src);
            assert!(codes.contains(&codes::EQL_PARSE_ERROR.to_string()), "{src}");
            assert!(
                !codes.contains(&codes::EQL_UNKNOWN_FUNCTION.to_string()),
                "{src}"
            );
        }
        let operator = format!("process where process.name {word} (\"x\")");
        assert!(codes_of(&operator).is_empty(), "{operator}");
    }
    assert!(
        crate::parser::parse("process where within~(a)")
            .errors
            .is_empty()
    );
}

/// The suggestion of each finding of `code`.
fn suggestions(source: &str, code: &str) -> Vec<Option<String>> {
    analyze(source)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == code)
        .map(|d| d.suggestion)
        .collect()
}

#[test]
fn a_literal_wildcard_suggests_what_keeps_the_operator() {
    for (condition, suggestion) in [
        ("== \"*.exe\"", "like"),
        ("!= \"*.exe\"", "not … like"),
        ("in (\"*.exe\")", ":"),
    ] {
        let source = format!("process where process.name {condition}");
        assert_eq!(
            suggestions(&source, codes::EQL_LITERAL_WILDCARD),
            [Some(suggestion.to_string())],
            "{condition}"
        );
    }
}

#[test]
fn a_misspelled_function_keeps_its_tilde() {
    for (call, suggestion) in [
        ("lenght(a) > 1", "length"),
        ("startswit~(a, \"b\")", "startsWith~"),
    ] {
        assert_eq!(
            suggestions(
                &format!("process where {call}"),
                codes::EQL_UNKNOWN_FUNCTION
            ),
            [Some(suggestion.to_string())],
            "{call}"
        );
    }
}

#[test]
fn sequence_shape_checks() {
    assert!(
        codes_of("sequence [process where true]").contains(&codes::EQL_PARSE_ERROR.to_string())
    );
    assert!(
        codes_of("sequence [process where true] ![file where true]")
            .contains(&codes::EQL_PARSE_ERROR.to_string())
    );
    assert!(codes_of("sequence [process where true] with runs=2").is_empty());
    assert!(
        codes_of("sequence [process where true] with runs=101 [file where true]")
            .contains(&codes::EQL_PARSE_ERROR.to_string())
    );
    assert!(codes_of("process where true | head 5").is_empty());
    // A Java `int`: 2147483647 runs, 2147483648 fails (Elasticsearch 9.5.5).
    assert!(codes_of("process where true | head 2147483647").is_empty());
    assert!(
        codes_of("process where true | head 2147483648")
            .contains(&codes::EQL_PARSE_ERROR.to_string())
    );
    assert!(codes_of("process where true | head").contains(&codes::EQL_PARSE_ERROR.to_string()));
}

#[test]
fn elasticsearch_builder_and_lexer_rules() {
    assert!(
        codes_of("process where cidrmatch(source.ip, \"10.0.0.0/8\")").is_empty(),
        "names resolve case-insensitively"
    );
    assert!(
        codes_of("process where length(a, b) > 1").contains(&codes::EQL_FUNCTION_ARITY.to_string())
    );
    assert!(
        codes_of("process where between(a, \"x\") == \"\"")
            .contains(&codes::EQL_FUNCTION_ARITY.to_string())
    );
    assert!(
        codes_of("process where file.path == \"C:\\Windows\"")
            .contains(&codes::EQL_PARSE_ERROR.to_string())
    );
    assert!(codes_of("process where file.path == \"C:\\\\Windows\"").is_empty());
    assert!(codes_of("process where file.path == \"\"\"C:\\Windows\"\"\"").is_empty());
    assert!(
        codes_of("process where process.args[0] == \"x\"")
            .contains(&codes::EQL_UNSUPPORTED.to_string())
    );
    assert!(codes_of("PROCESS where true").contains(&codes::EQL_CASE_SENSITIVE.to_string()));
    assert!(codes_of("process where x == TRUE").contains(&codes::EQL_CASE_SENSITIVE.to_string()));
    assert!(
        codes_of("process where process.name == \"*.exe\"")
            .contains(&codes::EQL_LITERAL_WILDCARD.to_string())
    );
    assert!(
        codes_of("process where process.name in (\"a\", \"*.exe\")")
            .contains(&codes::EQL_LITERAL_WILDCARD.to_string())
    );
    assert!(codes_of("process where process.name : \"*.exe\"").is_empty());
    assert!(codes_of("process where file.path == \"\\\\*\\\\ADMIN$\"").is_empty());
    assert!(
        codes_of("sequence by a [x where true] by b [y where true]")
            .contains(&codes::EQL_PARSE_ERROR.to_string())
    );
    assert!(
        codes_of("sequence [x where true] by a [y where true]")
            .contains(&codes::EQL_PARSE_ERROR.to_string())
    );
    assert!(codes_of("process where like == 1").contains(&codes::EQL_PARSE_ERROR.to_string()));
}

#[test]
fn keywords_are_case_sensitive() {
    assert!(
        codes_of("SEQUENCE [process where true] [file where true]")
            .contains(&codes::EQL_PARSE_ERROR.to_string())
    );
}

#[test]
fn hover_and_signature_help() {
    let src = "process where startsWith~(process.name, \"a\")";
    let h = hover(src, 16).expect("hover");
    assert!(h.contains("startsWith") && h.contains("elastic.co"), "{h}");
    let partial = "process where between(file.path, \"a\", ";
    let help = signature_help(partial, partial.len()).expect("signature");
    assert_eq!(help.active_parameter, 2);
    let h = hover("sequence [a where true] [b where true]", 2).expect("keyword");
    assert!(h.contains("sequence"));
}

#[test]
fn signature_help_reads_no_string_and_no_comment() {
    // #4635: comments, and the strings that are not between `"`, were code.
    let active = |src: &str| {
        let help = signature_help(src, src.len())?;
        Some((
            help.signatures[0].label.split('(').next()?.to_owned(),
            help.active_parameter,
        ))
    };
    for text in [
        r#""a, (b)""#,
        r#""""a, "(b""""#,
        r"'a, (b'",
        r#"?"a\, b)""#,
        "`a, (b)`",
        "a /* b, (c */",
        "a // b, (c)\n",
    ] {
        assert_eq!(
            active(&format!("process where between({text}, ")),
            Some(("between".to_owned(), 1)),
            "{text}"
        );
    }
    // The cursor in a comment or a string that closes after it.
    for source in [
        "process where between(a, /* b, c| */ x, y)",
        "process where between(a, /* b (c| */ x, y)",
        "process where between(a, /* b) c| */ x, y)",
        r#"process where between(a, """b "c, (d|""", x)"#,
        "process where between(a, b // c, (d|\n)",
    ] {
        let at = source.find('|').unwrap();
        let help = signature_help(&source.replacen('|', "", 1), at).expect(source);
        assert!(help.signatures[0].label.starts_with("between("), "{source}");
        assert_eq!(help.active_parameter, 1, "{source}");
    }
    // A string left open on a line above hides that line only.
    for quote in ["'", "\"", "`"] {
        assert_eq!(
            active(&format!(
                "process where x == {quote}foo, (\nand between(a, "
            )),
            Some(("between".to_owned(), 1)),
            "{quote}"
        );
    }
    // A closed call holds the cursor no longer.
    assert_eq!(active("process where length(a) > 1 and b == "), None);
    // A string still open holds the cursor: its text is no argument.
    assert_eq!(
        active("process where between(a, \"b, c("),
        Some(("between".to_owned(), 1))
    );
}

#[test]
fn completion_contexts() {
    assert!(completions("", 0).iter().any(|i| i.label == "sequence"));
    assert!(
        completions("process where true | ", 21)
            .iter()
            .any(|i| i.label == "head")
    );
    let src = "process where ";
    assert!(
        completions(src, src.len())
            .iter()
            .any(|i| i.label == "stringContains")
    );
}

fn has(src: &str, code: &str, severity: Severity) -> bool {
    with_severity(src)
        .iter()
        .any(|(c, s)| c == code && *s == severity)
}

#[test]
fn nested_comments_follow_elasticsearch() {
    // Elasticsearch accepts this; the grammar alone would stop at the
    // first `*/` and fail on `still comment */`.
    let src = "process where /* outer /* inner */ still comment */ true";
    let found = with_severity(src);
    assert_eq!(
        found,
        vec![(codes::EQL_NESTED_COMMENT.to_string(), Severity::Warning)]
    );
    // Highlighting sees one comment over the whole nested span.
    let r = analyze(src);
    assert!(
        r.tokens
            .iter()
            .any(|t| t.capture == "comment" && t.span == ByteSpan::new(14, 51)),
        "{:?}",
        r.tokens
    );
    // An inner `/*` with no second `*/` ends at the only `*/`, as in
    // Elasticsearch; nothing to report.
    assert!(codes_of("process where /* a /* b */ true").is_empty());
    assert!(codes_of("process where /* a */ true").is_empty());
}

#[test]
fn expression_depth_is_a_versioned_warning() {
    let deep = format!("process where {}true{}", "(".repeat(251), ")".repeat(251));
    let found = with_severity(&deep);
    assert_eq!(
        found,
        vec![(codes::EQL_EXPRESSION_DEPTH.to_string(), Severity::Warning)]
    );
    let ok = format!("process where {}true{}", "(".repeat(250), ")".repeat(250));
    assert!(codes_of(&ok).is_empty());
    // Chains of prefix `not` count; comments between them do not break
    // the chain, other tokens do.
    let nots = format!("process where {}true", "not /* c */ ".repeat(251));
    assert!(codes_of(&nots).contains(&codes::EQL_EXPRESSION_DEPTH.to_string()));
    let reset = format!("process where {}a == 1", "not ".repeat(200));
    assert!(codes_of(&reset).is_empty());
}

#[test]
fn literal_argument_types_follow_the_verifier() {
    for src in [
        "process where cidrMatch(\"10.0.0.1\", \"10.0.0.0/8\")",
        "process where cidrMatch(source.ip, 10)",
        "process where length(1) > 0",
        "process where substring(process.name, \"1\") == \"x\"",
        "process where substring(process.name, 1.5) == \"x\"",
        "process where between(file.path, \"a\", \"b\", \"true\") == \"x\"",
        "process where startsWith(process.name, 1)",
        "process where indexOf(process.name, \"a\", \"0\") == 1",
        "process where number(1) == 1",
        "process where substring(process.name, number(\"1\")) == \"x\"",
        "process where length(length(process.name)) == 1",
    ] {
        assert!(
            has(src, codes::EQL_ARGUMENT_TYPE, Severity::Error),
            "{src}: {:?}",
            with_severity(src)
        );
    }
    // Operator operands: the same Verifier rule. Live clusters 8.19-9.5
    // reject every one, `EventID:4624` included.
    for src in [
        "process where process.name : 1",
        "process where process.name : (\"a\", true)",
        "process where 1 : \"a\"",
        "process where process.name in~ (\"a\", 2)",
        "process where process.name regex 1",
        "process where process.pid + \"1\" == 2",
        "process where -\"a\" == 1",
    ] {
        assert_eq!(
            with_severity(src),
            vec![(codes::EQL_ARGUMENT_TYPE.to_string(), Severity::Error)],
            "{src}"
        );
    }
    // A non-constant CIDR block is rejected.
    assert!(has(
        "process where cidrMatch(source.ip, destination.ip)",
        codes::EQL_ARGUMENT_TYPE,
        Severity::Error
    ));
    for src in [
        "process where cidrMatch(source.ip, \"10.0.0.0/8\", \"192.168.0.0/16\")",
        "process where cidrMatch(null, \"10.0.0.0/8\")",
        "process where length(null) == 0",
        "process where substring(process.name, 1, -1) == \"x\"",
        "process where substring(process.name, length(process.name) - 2) == \"x\"",
        "process where between(file.path, \"a\", \"b\", true) == \"x\"",
        "process where process.name : null",
        "process where process.name like 1",
        "process where process.pid in (1, 2)",
        "process where process.pid + 1.5 > 2",
        "process where +\"a\" == \"a\"",
        "process where concat(1, true, \"a\") == \"1truea\"",
    ] {
        assert!(
            !has(src, codes::EQL_ARGUMENT_TYPE, Severity::Error),
            "{src}: {:?}",
            with_severity(src)
        );
    }
    // A hyphenated field name written bare is a subtraction.
    let d = analyze("any where cs-method:\"GET\"").diagnostics;
    assert!(
        d.iter()
            .any(|d| d.code == codes::EQL_ARGUMENT_TYPE && d.message.contains("`` `cs-method` ``")),
        "{d:?}"
    );
    // An arity error is reported alone.
    assert!(
        !codes_of("process where length(1, 2) > 0").contains(&codes::EQL_ARGUMENT_TYPE.to_string())
    );
}

#[test]
fn field_comparisons_are_rejected_where_elasticsearch_translates_them() {
    for src in [
        "process where process.pid == process.parent.pid",
        "process where a != b",
        "process where a < b and c == 1",
        "process where not (length(a) > length(b))",
        "process where a in~ (\"x\", b)",
        "process where a in (\"x\", b)",
        "process where string(a in (b)) == \"true\"",
        "sequence [a where x == y] [b where true]",
    ] {
        assert!(
            has(src, codes::EQL_FIELD_COMPARISON, Severity::Error),
            "{src}: {:?}",
            with_severity(src)
        );
    }
    for src in [
        "process where a == 1",
        "process where 1 == a",
        "process where length(a) == length(\"abc\")",
        "process where startsWith(a, b)",
        "process where string(a == b) == \"true\"",
        "process where a == b or true",
    ] {
        assert!(
            !codes_of(src).contains(&codes::EQL_FIELD_COMPARISON.to_string()),
            "{src}: {:?}",
            with_severity(src)
        );
    }
    // An optional field reads as null when unmapped, so it is a warning.
    assert!(has(
        "process where a == ?b",
        codes::EQL_FIELD_COMPARISON,
        Severity::Warning
    ));
    assert!(has(
        "process where a in (?b)",
        codes::EQL_FIELD_COMPARISON,
        Severity::Warning
    ));
}

#[test]
fn runs_and_until_warnings() {
    let found = with_severity("sequence [a where true] with runs=2.5 [b where true]");
    assert_eq!(
        found,
        vec![
            (codes::EQL_RUNS_IGNORED.to_string(), Severity::Warning),
            (codes::EQL_MAXSPAN_MISSING.to_string(), Severity::Hint),
        ],
        "a decimal runs is ignored, not an error"
    );
    // `runs=2.5` counts once, so this sequence has one query.
    assert!(
        codes_of("sequence [a where true] with runs=2.5")
            .contains(&codes::EQL_PARSE_ERROR.to_string())
    );
    let src = "sequence [a where true] [b where true] until [c where true] with runs=2";
    assert_eq!(codes_of(src), vec![codes::EQL_UNTIL_TERM.to_string()]);
    // The `until` copies count toward the minimum, as in Elasticsearch.
    assert!(
        !codes_of("sequence [a where true] until [c where true] with runs=3")
            .contains(&codes::EQL_PARSE_ERROR.to_string())
    );
    assert!(
        codes_of("sequence [a where true] until [c where true]")
            .contains(&codes::EQL_PARSE_ERROR.to_string())
    );
    let src = "sequence with maxspan=1m [a where true] [b where true] until ![c where true]";
    assert_eq!(codes_of(src), vec![codes::EQL_UNTIL_TERM.to_string()]);
    assert!(
        codes_of("sequence [a where true] [b where true] until [c where true] with runs=101")
            .contains(&codes::EQL_PARSE_ERROR.to_string())
    );
}

#[test]
fn regex_patterns_are_linted_as_lucene() {
    let src = "process where process.name regex \"^cmd\\\\.exe$\"";
    assert_eq!(codes_of(src), vec![codes::EQL_REGEX.to_string()]);
    let src = "process where process.name regex~ (\"a@b\", \"\"\"x<y\"\"\")";
    assert_eq!(
        codes_of(src),
        vec![codes::EQL_REGEX.to_string(), codes::EQL_REGEX.to_string()]
    );
    assert!(codes_of("process where process.name regex \"\"\"cmd\\.exe\"\"\"").is_empty());
    assert!(codes_of("process where process.name regex \"a\\\\@b[$^]\"").is_empty());
    assert_eq!(
        codes_of("process where process.name regex \"(?i)cmd\""),
        vec![codes::EQL_REGEX.to_string()]
    );
    // `like` patterns are wildcards, not regex.
    assert!(codes_of("process where process.name like \"^a$\"").is_empty());
}

#[test]
fn sequences_report_maxspan_for_tide() {
    let src = "sequence by host.id with maxspan=5m [a where true] [b where true]\n";
    let found = sequences(src);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].span, ByteSpan::new(0, 8));
    assert_eq!(
        found[0].maxspan.as_ref().and_then(|m| m.millis),
        Some(300_000)
    );
    let found = sequences("sequence [a where true] [b where true]");
    assert_eq!(found.len(), 1);
    assert!(found[0].maxspan.is_none());
    let found = sequences("sequence with maxspan=5w [a where true] [b where true]");
    assert_eq!(found[0].maxspan.as_ref().map(|m| m.millis), Some(None));
    assert!(sequence_maxspans("sequence with maxspan=5w [a where true] [b where true]").is_empty());
    assert!(sequences("process where true").is_empty());
    // Without maxspan: a hint, not a warning.
    assert!(has(
        "sequence [a where true] [b where true]",
        codes::EQL_MAXSPAN_MISSING,
        Severity::Hint
    ));
    assert!(!has(
        "sequence with maxspan=1m [a where true] [b where true]",
        codes::EQL_MAXSPAN_MISSING,
        Severity::Hint
    ));
}

#[test]
fn parameter_descriptions_reach_hover_and_signature_help() {
    let src = "process where substring(process.name, 1)";
    let h = hover(src, 16).expect("hover");
    let row = Catalog::cached().function("substring").unwrap();
    for p in &row.parameters {
        assert!(!p.docs.is_empty(), "{} has no description", p.name);
        assert!(h.contains(&p.docs), "{h}");
    }
    let partial = "process where substring(process.name, ";
    let help = signature_help(partial, partial.len()).expect("signature");
    let doc = help.signatures[0].parameters[1]
        .documentation
        .clone()
        .unwrap_or_default();
    assert!(doc.starts_with(&row.parameters[1].docs), "{doc}");
    for f in &Catalog::cached().functions {
        for p in &f.parameters {
            assert!(
                !p.docs.is_empty(),
                "{}.{} has no description",
                f.name,
                p.name
            );
        }
    }
}

#[test]
fn an_offset_inside_a_character_is_answered_empty() {
    // A cursor inside a decoded escape (`\u00e9` in a double-quoted Tide
    // query) can reach the engine as the second byte of `\u{e9}`.
    let src = "process where process.name == \"\u{e9}\" and length(\"\u{e9}\") > 1";
    let inside = src.find('\u{e9}').unwrap() + 1;
    assert!(completions(src, inside).is_empty());
    assert_eq!(hover(src, inside), None);
    assert!(signature_help(src, inside).is_none());
}

/// Queries with multi-byte text in every place the crate cuts: string
/// escapes (`\é`, `\u{…}`), raw strings, quoted names, comments, the
/// regex operators and calls. The ranges are checked in debug builds
/// (`cut`).
const MULTI_BYTE: &[&str] = &[
    "process where `é😀`.`a``😀` == \"é\\é\\😀\\u{é}\\u{1F600}\" and é😀 : \"\"\"é😀\"\"\"\"\" /* é😀 /* */ // 😀\n and startsWith~(é😀, \"😀",
    "process where process.name regex~ (\"é😀.*\", \"\"\"😀[é-😀]\"\"\") and `é😀 ?\"é\" ?'😀' /* é😀",
    "sequence by é😀 [process where `😀` == 'é'] ![network where é😀(\"😀\", ] until [é where \"\"\"é\n\"\"\"",
    "é😀 where true | filter é😀 > 1 | head é | unique `é``",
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
        let _ = ecs_diagnostics(query);
        let _ = sequences(query);
        for (offset, _) in query.char_indices().chain([(query.len(), ' ')]) {
            let _ = hover(query, offset);
            let _ = completions(query, offset);
            let _ = signature_help(query, offset);
            let prefix = query.get(..offset).unwrap();
            let _ = analyze(prefix);
            let _ = lexical::prepare(prefix);
        }
    }
}

#[test]
fn multi_byte_escapes_and_names_are_read_whole() {
    assert_eq!(cut("é😀x", 0, 2), "é");
    assert_eq!(cut("é😀x", 2, 7), "😀x");
    let messages: Vec<String> = analyze("process where a == \"é\\😀\"")
        .diagnostics
        .into_iter()
        .map(|d| d.message)
        .collect();
    assert!(messages.iter().any(|m| m.contains("\\😀")), "{messages:?}");
    let call = "process where é😀 and startsWith(é, ";
    assert_eq!(
        signature_help(call, call.len()).map(|h| h.active_parameter),
        Some(1)
    );
}

#[cfg(test)]
mod walk_tests {
    use super::*;

    /// Queries like the corpus's, written here: an engine crate reads no file
    /// (`check-io-free.sh`).
    const SAMPLES: &[&str] = &[
        "sequence by host.id with maxspan=5m [process where process.name : \"cmd.exe\"] [network where destination.port in (22, 3389)] until [process where event.type == \"end\"]",
        "process where process.name in~ (\"cmd.exe\", \"powershell.exe\") and not process.args : \"*-enc*\" | head 5",
        "sample by host.id [file where file.extension == \"exe\"] [process where true]",
        "process where length(process.args) > 3 and ?process.parent.name == null and `odd field` != \"x\" // c",
        "network where cidrMatch(destination.ip, \"10.0.0.0/8\") and /* block */ startsWith~(process.name, \"svc\")",
        "process where a == 0x10 and b : (\"x\", \"y\") | filter c > 1 | unique d",
        "process where process.pid ==",
        "sequence [a where true] ![b where true] [c where",
    ];

    fn texts() -> Vec<String> {
        let mut out: Vec<String> = SAMPLES.iter().map(|s| (*s).to_owned()).collect();
        let cut: Vec<String> = SAMPLES
            .iter()
            .flat_map(|t| {
                t.char_indices()
                    .map(|(i, _)| t.get(..i).unwrap().to_owned())
            })
            .collect();
        out.extend(cut);
        out
    }

    /// The one walk meets the nodes in the order the checks' preorder did,
    /// and gives the tokens the highlight's walk gave (ADR 0014 §5a).
    #[test]
    fn one_walk_is_the_checks_walk_and_the_highlights() {
        let spec = HighlightSpec::shared().expect("highlight spec");
        for source in texts() {
            let parsed = parsed::parse(&source);
            let preorder: Vec<_> = parsed
                .syntax
                .preorder()
                .filter_map(|e| match e {
                    rowan::WalkEvent::Enter(n) => Some(n),
                    rowan::WalkEvent::Leave(_) => None,
                })
                .collect();
            let nodes: Vec<_> = parsed
                .syntax
                .descendants_with_tokens()
                .filter_map(rowan::NodeOrToken::into_node)
                .collect();
            assert_eq!(nodes, preorder, "{source:?}");
            let tokens = analyze(&source).tokens;
            assert_eq!(
                format!("{tokens:?}"),
                format!("{:?}", highlight(spec, &source, &parsed.syntax)),
                "{source:?}"
            );
        }
    }

    /// An analysis walks every element once (ADR 0014 §7): the checks walked
    /// the nodes and the highlight every element again. Every walk over the
    /// elements counts, the highlight's (`visible_tokens`) and the depth
    /// check's included, so a second walk fails it.
    #[test]
    fn an_analysis_visits_each_element_once() {
        for source in [SAMPLES[0], SAMPLES[6]] {
            let elements = parsed::parse(source)
                .syntax
                .descendants_with_tokens()
                .count();
            let before = visits();
            analyze(source);
            assert_eq!(visits() - before, elements, "{source:?}");
        }
    }
}

/// Sources made to make a scan read what it read before, once for each opener, read at most
/// the proved bound (`scans::lex_reads_linear`: `(WORK_K + WORK_F) * len + WORK_D`, 21 bytes
/// for each byte and 4096) and lex in time linear in their length (a rescan for each of
/// 200 000 openers would not finish). The count is the scans' own (`scans::READS`), so a
/// disabled memo or a wrong offset fails here, not on a clock. The lexemes tile the source.
#[test]
fn hostile_openers_lex_in_linear_time() {
    let n = 200_000;
    let sources = [
        "?\"".repeat(n),
        "?'x".repeat(n),
        format!("?\"{}", "\\\"".repeat(n)),
        "`".repeat(n),
        format!("{}x", "``".repeat(n)),
        "[1 ".repeat(n),
        "[ ".repeat(n),
        "/* ".repeat(n),
        "/*/".repeat(n),
        "/* /* ".repeat(n),
        "\"\"\"".repeat(n),
        "'\\".repeat(n),
        "1e+".repeat(n),
        ".5e".repeat(n),
    ];
    for source in sources {
        crate::lexer::scans::READS.with(|reads| reads.set(0));
        let lexemes = crate::lexer::lex(&source);
        let reads = crate::lexer::scans::READS.with(std::cell::Cell::get);
        let end = lexemes.last().map_or(0, |l| usize::from(l.range.end()));
        assert_eq!(end, source.len(), "{:?}", source.get(..12));
        assert!(
            reads <= 21 * source.len() + 4096,
            "{:?}: {reads} reads, {} bytes",
            source.get(..12),
            source.len()
        );
    }
}

/// The proved scans lex as the scans before them did (`lexer_as_before`): every source of up
/// to five characters of an alphabet that holds each scan's openers, closers and escapes, and a
/// pseudo-random set of longer ones.
#[test]
fn the_proved_scans_are_the_ones_before_them() {
    let alphabet: Vec<char> = "\"'?`[]/*\\1e.+ \nx\r-0é".chars().collect();
    let same = |source: &str| {
        let now = crate::lexer::lex(source);
        let before = crate::lexer_as_before::lex(source);
        let spans = |lexemes: &[opentide_parse::Lexeme]| -> Vec<_> {
            lexemes.iter().map(|l| (l.kind, l.range)).collect()
        };
        assert_eq!(spans(&now), spans(&before), "{source:?}");
    };
    let mut source = String::new();
    let mut counters = vec![0_usize; 0];
    for len in 0..=5_usize {
        counters.clear();
        counters.resize(len, 0);
        loop {
            source.clear();
            source.extend(counters.iter().map(|&i| alphabet[i]));
            same(&source);
            let mut at = 0;
            while at < len {
                counters[at] += 1;
                if counters[at] < alphabet.len() {
                    break;
                }
                counters[at] = 0;
                at += 1;
            }
            if at == len {
                break;
            }
        }
    }
    let mut state = 0x2545_f491_4f6c_dd1d_u64;
    for _ in 0..200_000 {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let len = usize::try_from(state >> 59).unwrap_or(0) + 6;
        source.clear();
        let mut bits = state;
        for _ in 0..len {
            bits = bits.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let index = usize::try_from((bits >> 33) % alphabet.len() as u64).unwrap_or(0);
            source.push(alphabet[index]);
        }
        same(&source);
    }
}

/// Whether `source` is told an `in` list mixes strings and numbers.
fn mixes_in_list(source: &str) -> bool {
    analyze(source)
        .diagnostics
        .iter()
        .any(|d| d.code == codes::EQL_ARGUMENT_TYPE && d.message.contains("mixes strings"))
}

/// A sign on a number leaves it a number, and a sign on a string makes its
/// type unknown; parentheses alone change neither.
#[test]
fn signs_and_parentheses_decide_the_type_an_in_list_value_has() {
    assert!(mixes_in_list(r#"any where x in ("a", 1)"#));
    // Parentheses keep a string a string.
    assert!(mixes_in_list(r#"any where x in (("a"), 1)"#));
    // A signed number is still a number.
    assert!(mixes_in_list(r#"any where x in ("a", -1)"#));
    // A signed string is not known to be a string.
    assert!(!mixes_in_list(r#"any where x in (-"a", 1)"#));
}

/// A cached span is the span: the whole file for the root, trivia around the
/// query included, and the first to the last visible token for every node
/// below it.
#[test]
fn the_cached_span_of_a_node_is_its_span() {
    let source = "  process where true  // note\n";
    let parse = crate::parser::parse(source);
    let root = crate::syntax::SyntaxNode::new_root(parse.green.clone());
    let mut edges = crate::nav::Edges::default();
    assert_eq!(
        edges.span(&root),
        opentide_core::ByteSpan::new(0, source.len())
    );
    let mut nodes = 0;
    for node in root.descendants() {
        assert_eq!(edges.span(&node), crate::nav::span(&node), "{node:?}");
        nodes += 1;
    }
    assert!(nodes > 2, "{nodes}");
    // A node below the root starts at its first token, not at the file's start.
    let query = root.first_child().unwrap();
    assert_eq!(edges.span(&query).start, 2);
    assert_eq!(edges.span(&query).end, "  process where true".len());
}

/// #4808: Elasticsearch 9.5.5 answers "token recognition error" to each.
#[test]
fn a_form_feed_or_a_no_break_space_is_no_white_space() {
    for (src, name) in [
        ("any where\u{c}true", "a form feed (U+000C)"),
        ("any where\u{b}true", "a vertical tab (U+000B)"),
        ("any where\u{a0}true", "a no-break space (U+00A0)"),
    ] {
        assert!(
            parse_error(src).contains(name),
            "{src:?}: {}",
            parse_error(src)
        );
    }
    // `[` with a form feed after it is no index.
    assert!(parse_error("any where a[\u{c}0] == 1").contains("near `[`"));
    assert!(
        analyze("any where \t\r\n process.name == \"a\u{a0}\"")
            .diagnostics
            .is_empty()
    );
}
