//! One test per diagnostic: the finding on the faulty query, and silence on
//! the same query written correctly.

use super::*;
use opentide_core::Severity;

fn codes_of(source: &str) -> Vec<String> {
    analyze(source)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

fn codes_in_rule(source: &str) -> Vec<String> {
    analyze_with(source, &Profile::CORRELATION_RULE)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

#[track_caller]
fn clean(source: &str) {
    let d = analyze(source).diagnostics;
    assert!(d.is_empty(), "{source:?}: {d:#?}");
}

#[track_caller]
fn only(source: &str, code: &str) {
    assert_eq!(codes_of(source), vec![code.to_string()], "{source:?}");
}

#[test]
fn real_detections_are_clean() {
    clean(
        "#event_simpleName=ProcessRollup2 event_platform=Win\n\
         | ImageFileName=/\\\\(powershell|pwsh)\\.exe$/i\n\
         | CommandLine=/-enc(odedcommand)?\\s/i\n\
         | groupBy([aid, ComputerName], function=[count(), collect([CommandLine])], limit=max)",
    );
    clean("#event_simpleName=DnsRequest\n| DomainName=*.onion\n| top(DomainName, limit=10)");
    clean("in(field=\"#event_simpleName\", values=[ProcessRollup2, SyntheticProcessRollup2])");
    clean("ratio := bytes / packets | sort(ratio, order=desc, limit=200)");
    clean("status =~ in(values=[\"500\", \"502\"])");
    clean("case { a=1 | x := \"one\"; a=2 | x := \"two\"; * }");
    clean("kind match { \"a\" => x := 1; /b+/ => x := 2; * => * }");
    clean("ts := formatTime(\"%Y-%m-%d\", field=@timestamp)");
    clean("$falcon/helper:enrich(field=UserIsAdmin)");
    clean("regex(\"(?<user>\\w+)@(?<domain>\\S+)\", field=email)");
    clean("groupby(aid) | selectlast([ComputerName])");
}

#[test]
fn parse_error() {
    only("groupBy(aid", codes::CQL_PARSE_ERROR);
    only("https://", codes::CQL_PARSE_ERROR);
}

#[test]
fn parse_error_names_a_non_breaking_space() {
    let d = analyze("#event_simpleName=ProcessRollup2\u{a0}| count()").diagnostics;
    assert_eq!(d[0].code, codes::CQL_PARSE_ERROR);
    assert!(d[0].message.contains("U+00A0"), "{}", d[0].message);
}

#[test]
fn unknown_function_with_suggestion() {
    let d = analyze("groupBi(aid)").diagnostics;
    assert_eq!(d.len(), 1, "{d:#?}");
    assert_eq!(d[0].code, codes::CQL_UNKNOWN_FUNCTION);
    assert_eq!(d[0].suggestion.as_deref(), Some("groupBy"));
    // Function names are matched without regard to case.
    clean("GroupBy(aid)");
}

#[test]
fn removed_and_deprecated_functions() {
    let d = analyze("rdns(ip)").diagnostics;
    assert_eq!(d[0].code, codes::CQL_REMOVED_FUNCTION);
    assert_eq!(d[0].suggestion.as_deref(), Some("reverseDns"));
    assert!(codes_of("lowercase(field)").contains(&codes::CQL_DEPRECATED_FUNCTION.to_string()));
}

#[test]
fn unknown_parameter() {
    let d = analyze("groupBy(aid, fuction=count())").diagnostics;
    assert_eq!(d.len(), 1, "{d:#?}");
    assert_eq!(d[0].code, codes::CQL_UNKNOWN_PARAMETER);
    assert_eq!(d[0].suggestion.as_deref(), Some("function"));
    // A documented alias: `table` for `file`.
    clean("match(table=\"t\", field=aid)");
}

#[test]
fn unnamed_arguments() {
    only("count(aid, cid)", codes::CQL_UNNAMED_ARGUMENT);
    // An array parameter gathers several, as CrowdStrike's examples write it.
    clean("groupBy(aid, ComputerName)");
    clean("readFile(\"users_2024.csv\", \"users_2025.csv\")");
    clean("table(@timestamp, aid)");
    // `count` has an omittable parameter; `now` has none to take one.
    clean("count(aid)");
    only("eventSize(@rawstring)", codes::CQL_UNNAMED_ARGUMENT);
}

#[test]
fn duplicate_parameter() {
    only("groupBy(aid, field=cid)", codes::CQL_DUPLICATE_PARAMETER);
    only("sort(field=a, field=b)", codes::CQL_DUPLICATE_PARAMETER);
}

#[test]
fn missing_parameter() {
    only("in(values=[a])", codes::CQL_MISSING_PARAMETER);
    // Required in the reference, but with a default: `field=@timestamp`.
    clean("time:dayOfWeek()");
    // The position supplies it: `x =~ f()` gives `field`, `x := f()` gives `as`.
    clean("x =~ in(values=[a])");
    clean("t := formatTime(\"%H\")");
}

#[test]
fn parameter_value() {
    only("sort(x, order=down)", codes::CQL_PARAMETER_VALUE);
    only("head(300000)", codes::CQL_PARAMETER_VALUE);
    clean("head(10)");
    clean("sort(x, order=DESC)");
    clean("groupBy(aid, limit=max)");
}

#[test]
fn assignment_with_as() {
    only("x := count(as=y)", codes::CQL_ASSIGNMENT_AS);
    clean("count(as=y)");
}

#[test]
fn regex_flag() {
    only("CommandLine=/whoami/x", codes::CQL_REGEX_FLAG);
    clean("CommandLine=/whoami/iF");
}

#[test]
fn string_escape() {
    only("x := \"a\\qb\"", codes::CQL_STRING_ESCAPE);
    clean("x := \"a\\\"b\\\\c\\n\\t\"");
}

/// The finding spans the `\` and the character after it, and names that
/// character: the span's offsets are not the node's start alone.
#[test]
fn string_escape_names_and_spans_the_bad_escape() {
    // `x := "a\qb"`: the string starts at byte 5, the `\` is its byte 2.
    let d = analyze("x := \"a\\qb\"").diagnostics;
    assert_eq!(d.len(), 1, "{d:#?}");
    assert!(d[0].message.starts_with("`\\q` is not"), "{}", d[0].message);
    assert_eq!(
        d[0].range,
        opentide_core::Range::new(
            opentide_core::Position::new(0, 7),
            opentide_core::Position::new(0, 9)
        )
    );
    // Two findings, the second after text: each span is its own.
    let d = analyze("x := \"ab\\q\\zc\"").diagnostics;
    let at: Vec<_> = d
        .iter()
        .map(|d| (d.range.start.character, d.range.end.character))
        .collect();
    assert_eq!(at, vec![(8, 10), (10, 12)], "{d:#?}");
    assert!(d[0].message.starts_with("`\\q` is not"), "{}", d[0].message);
    assert!(d[1].message.starts_with("`\\z` is not"), "{}", d[1].message);
}

#[test]
fn free_text_after_aggregate() {
    only("groupBy(aid) | error", codes::CQL_FREE_TEXT_AFTER_AGGREGATE);
    clean("error | groupBy(aid)");
    clean("groupBy(aid) | _count > 5");
}

#[test]
fn link_outside_correlate() {
    only("a <=> b.c", codes::CQL_LINK_OUTSIDE_CORRELATE);
}

#[test]
fn unknown_event() {
    let d = analyze("#event_simpleName=ProcessRollup").diagnostics;
    assert_eq!(d.len(), 1, "{d:#?}");
    assert_eq!(d[0].code, codes::CQL_UNKNOWN_EVENT);
    assert_eq!(d[0].severity, opentide_core::Severity::Warning);
    assert_eq!(d[0].suggestion.as_deref(), Some("ProcessRollup2"));
    // Wildcards and regexes are never judged.
    clean("#event_simpleName=*ProcessRollup*");
    clean("#event_simpleName=/Rollup/");
}

#[test]
fn correlation_rule_correlate_with_aggregate() {
    let query = "correlate(A: { #event_simpleName=UserLogon }, B: { #event_simpleName=ProcessRollup2 | aid <=> A.aid }, within=10m) | groupBy(aid)";
    assert!(
        codes_in_rule(query).contains(&codes::CQL_CORRELATE_AGGREGATE.to_string()),
        "{:?}",
        codes_in_rule(query)
    );
    // Several named subqueries, with attributes, all bind `query`.
    clean("correlate(A: { a=1 } include: [aid], B: { b=1 | aid <=> A.aid }, within=5m)");
    // Plain LogScale allows it; only the correlation rule refuses it.
    assert!(!codes_of(query).contains(&codes::CQL_CORRELATE_AGGREGATE.to_string()));
}

#[test]
fn tokens_mark_builtin_functions() {
    let r = analyze("groupBy(aid) | myFunc(x)");
    let at = |s: &str| {
        let text = "groupBy(aid) | myFunc(x)";
        let i = text.find(s).unwrap();
        r.tokens
            .iter()
            .find(|t| t.span.start == i)
            .map(|t| t.capture.clone())
    };
    assert_eq!(at("groupBy").as_deref(), Some("function.builtin"));
    assert_eq!(at("myFunc").as_deref(), Some("function"));
}

#[test]
fn hover_function_parameter_field_event() {
    let q = "#event_simpleName=ProcessRollup2 | groupBy(aid, limit=max)";
    let h = hover(q, q.find("groupBy").unwrap() + 2).expect("function hover");
    assert!(
        h.contains("groupBy(") && h.contains("library.humio.com"),
        "{h}"
    );
    let h = hover(q, q.find("limit").unwrap() + 1).expect("parameter hover");
    assert!(h.contains("`limit` of `groupBy()`"), "{h}");
    let h = hover(q, 3).expect("tag hover");
    assert!(h.contains("#event_simpleName"), "{h}");
    let h = hover(q, q.find("ProcessRollup2").unwrap() + 2).expect("event hover");
    assert!(h.contains("Falcon sensor event"), "{h}");
}

#[test]
fn completion_contexts() {
    let labels = |q: &str| -> Vec<String> {
        completions(q, q.len())
            .into_iter()
            .map(|i| i.label)
            .collect()
    };
    assert!(labels("#event_simpleName=").contains(&"ProcessRollup2".to_string()));
    let params = labels("groupBy(aid, ");
    assert!(params.contains(&"function".to_string()) && params.contains(&"limit".to_string()));
    assert!(
        !params.contains(&"field".to_string()),
        "field is given: {params:?}"
    );
    assert_eq!(labels("sort(x, order="), vec!["asc", "desc"]);
    assert!(labels("| grou").contains(&"groupBy".to_string()));
}

#[test]
fn signature_help_tracks_the_parameter() {
    let q = "groupBy(aid, limit=";
    let s = signature_help(q, q.len()).expect("signature");
    let active = &s.signatures[0].parameters[s.active_parameter as usize];
    assert_eq!(active.label, "limit");
    let q = "groupBy(";
    let s = signature_help(q, q.len()).expect("signature");
    assert_eq!(
        s.signatures[0].parameters[s.active_parameter as usize].label,
        "field"
    );
    assert!(signature_help("x := 1", 6).is_none());
}

/// A range counts lines from the start of the text, so it is computed only
/// for a finding: 3000 nested calls stay linear.
///
/// The parser nests 1,000 levels (`parser::MAX_DEPTH`): 990 calls are clean, and
/// 3,000 are one syntax error, as fast.
#[test]
fn deep_nesting_stays_fast() {
    for (n, clean) in [(990, true), (3000, false)] {
        let q = format!(
            "{}count(){}",
            "groupBy(a, function=".repeat(n),
            ")".repeat(n)
        );
        let t = std::time::Instant::now();
        let r = analyze(&q);
        if clean {
            assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
        } else {
            let codes: Vec<&str> = r.diagnostics.iter().map(|d| d.code.as_str()).collect();
            assert_eq!(codes, [codes::CQL_PARSE_ERROR], "{n}");
            assert!(r.diagnostics[0].message.contains("1000 levels"));
        }
        // Debug builds are slow; the quadratic version took seconds even in release.
        assert!(
            t.elapsed() < std::time::Duration::from_secs(2),
            "{:?}",
            t.elapsed()
        );
    }
}

/// No check scans the ancestors of each node: an aggregate looked for an
/// enclosing correlate() through all of them, which took seconds at 3,000
/// levels (now past the parser's 1,000). The correlation-rule checks and
/// nested `case` blocks read the same summary of the ancestors.
#[test]
fn deep_nesting_stays_fast_in_every_check() {
    let aggregates = format!(
        "{}count(){}",
        "groupBy(a, function=".repeat(990),
        ")".repeat(990)
    );
    let cases = format!(
        "{}x := 1{}",
        "case { a=1 | ".repeat(990),
        "; * }".repeat(990)
    );
    let linked = format!(
        "correlate(A: {{ a=1 }}, B: {{ {}b=1{} | aid <=> A.aid }}, within=5m)",
        "(".repeat(990),
        " c=1)".repeat(990)
    );
    for q in [&aggregates, &cases, &linked] {
        for ctx in [Profile::default(), Profile::CORRELATION_RULE] {
            let t = std::time::Instant::now();
            let r = analyze_with(q, &ctx);
            assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
            assert!(
                t.elapsed() < std::time::Duration::from_secs(1),
                "{:?} for {}",
                t.elapsed(),
                q.get(..40).unwrap()
            );
        }
    }
}

// Review regressions: each failed before its fix.

#[test]
fn loose_values_still_need_three_letters() {
    // `m`, `h`, ... and `ip_address` are the only values.
    only(
        "formatDuration(x, from=minutes)",
        codes::CQL_PARAMETER_VALUE,
    );
    only("ioc:lookup(field=x, type=ip)", codes::CQL_PARAMETER_VALUE);
    only("sort(x, order=d)", codes::CQL_PARAMETER_VALUE);
    clean("sort(x, order=des)");
    clean("sort(x, order=descending)");
}

#[test]
fn free_text_in_a_branch_after_an_aggregate() {
    only(
        "groupBy(x) | case { a=1 | foo ; * }",
        codes::CQL_FREE_TEXT_AFTER_AGGREGATE,
    );
    only(
        "groupBy(x) | kind match { a => foo ; * => * }",
        codes::CQL_FREE_TEXT_AFTER_AGGREGATE,
    );
    // A subquery reads its own events.
    clean("groupBy(x) | join({ foo }, field=x)");
}

#[test]
fn free_text_check_stays_linear_in_branch_depth() {
    let q = format!(
        "count() | {}a=1{}",
        "case { ".repeat(2000),
        " }".repeat(2000)
    );
    let t = std::time::Instant::now();
    let _ = analyze(&q);
    assert!(
        t.elapsed() < std::time::Duration::from_secs(2),
        "{:?}",
        t.elapsed()
    );
}

#[test]
fn one_correlation_finding_per_aggregate_step() {
    let q = "correlate(A: { a=1 }, B: { b=1 | aid <=> A.aid }, within=5m) | groupBy(x, function=count())";
    let found = codes_in_rule(q);
    assert_eq!(
        found
            .iter()
            .filter(|c| *c == codes::CQL_CORRELATE_AGGREGATE)
            .count(),
        1,
        "{found:?}"
    );
}

#[test]
fn a_backslash_may_end_a_string_line() {
    clean("x := \"foo\\\nbar\"");
}

#[test]
fn events_complete_after_not_equals() {
    let q = "#event_simpleName!=";
    let labels: Vec<String> = completions(q, q.len())
        .into_iter()
        .map(|i| i.label)
        .collect();
    assert!(
        labels.contains(&"ProcessRollup2".to_string()),
        "{:?}",
        &labels[..5]
    );
}

#[test]
fn a_parenthesis_in_a_comment_keeps_the_call_open() {
    let q = "groupBy(aid, // a )\n  limit=";
    let s = signature_help(q, q.len()).expect("still inside groupBy(");
    assert_eq!(
        s.signatures[0].parameters[s.active_parameter as usize].label,
        "limit"
    );
    assert_eq!(
        completions(q, q.len())
            .into_iter()
            .map(|i| i.label)
            .collect::<Vec<_>>(),
        vec!["max"]
    );
}

#[test]
fn a_non_breaking_space_is_blamed_only_where_parsing_stopped() {
    let d = analyze("x=\"a\u{a0}b\" | groupBy(").diagnostics;
    assert_eq!(d[0].code, codes::CQL_PARSE_ERROR);
    assert!(!d[0].message.contains("U+00A0"), "{}", d[0].message);
}

// Adversarial review (spec audit and held-out corpora): each failed before.

#[test]
fn documented_forms_the_tables_left_out() {
    clean("coalesce([host, getField(\"host-name\")])");
    clean("x := 1.0 | math:cosh(x, as=result)");
    clean("remoteTable(name=\"t\", connection=\"c\", query=\"show tables\") | readFile(\"t\")");
    clean("defineTable(query={action=login}, name=B, include=[user], start=30d, end=-1h)");
    clean("x := -1h");
    clean("x := +1");
    clean("message := \"\\x1b[93;41mColor\" | stripAnsiCodes(message)");
    clean("x := \"caf\\u00e9\"");
}

#[test]
fn steps_may_follow_without_a_pipe() {
    // Verbatim from CrowdStrike's math:arctan2() page.
    clean("x := 1.0\ny := 1.0\n| math:arctan2(y=y, x=x, as=angle)");
    clean("ERROR // errors\ngroupBy(host)");
    clean("correlate(query=A: { a=1 }, B: { b=1 | aid <=> A.aid }, within=5m)");
}

#[test]
fn release_note_and_reference_rules() {
    only(
        "tail(200) | /(abra|kadabra)/",
        codes::CQL_FREE_TEXT_AFTER_AGGREGATE,
    );
    only(
        "tail(200) | wildcard(pattern=\"*abra*\")",
        codes::CQL_FREE_TEXT_AFTER_AGGREGATE,
    );
    clean("tail(200) | wildcard(field=x, pattern=\"*abra*\")");
    clean("tail(200) | myField=/(abra|kadabra)/");
    only(
        "groupBy(class) | eventSize()",
        codes::CQL_EVENT_FUNCTION_AFTER_AGGREGATE,
    );
    only(
        "correlate(A: { a=1 | count() }, B: { b=1 | x <=> A.x }, within=5m)",
        codes::CQL_CORRELATE_PLACEMENT,
    );
    only(
        "groupBy(x) | correlate(A: { a=1 }, B: { b=1 | x <=> A.x }, within=5m)",
        codes::CQL_CORRELATE_PLACEMENT,
    );
    only(
        "readFile(\"x.csv\") | correlate(A: { a=1 }, B: { b=1 | x <=> A.x }, within=5m)",
        codes::CQL_CORRELATE_PLACEMENT,
    );
    assert!(
        codes_of("groupBy(x, function=correlate(A: { a=1 }, B: { b=1 | x <=> A.x }, within=5m))")
            .contains(&codes::CQL_CORRELATE_PLACEMENT.to_string())
    );
    clean(
        "defineTable(query={correlate(A: { a=1 }, B: { b=1 | x <=> A.x }, within=5m)}, name=t, include=[x])",
    );
    only("x match { count() => * }", codes::CQL_MATCH_GUARD);
    let warnings = analyze("type=FOO or /disk_free=(?<space>[0-9]+)/").diagnostics;
    assert_eq!(warnings.len(), 1, "{warnings:#?}");
    assert_eq!(warnings[0].code, codes::CQL_REGEX_GROUP_UNDER_OR);
}

/// #5399: a look-behind has no name, and an escaped parenthesis opens no group.
#[test]
fn only_a_named_group_is_ignored_under_or() {
    for pattern in [
        "(?<!foo)bar",
        "(?<=foo)bar",
        r"\(?<foo>",
        "(?:foo)",
        "(?i)foo",
        "foo(bar)",
    ] {
        clean(&format!("type=FOO or /{pattern}/"));
    }
    for pattern in [
        "(?<x>foo)",
        "(?P<x>foo)",
        "(?<!a)(?<x>foo)",
        r"\\(?<x>foo)",
        "((?<x>foo))",
    ] {
        only(
            &format!("type=FOO or /{pattern}/"),
            codes::CQL_REGEX_GROUP_UNDER_OR,
        );
    }
}

#[test]
fn values_are_exact() {
    only(
        "sort(x, order=descending_by_time)",
        codes::CQL_PARAMETER_VALUE,
    );
    only(
        "ioc:lookup(field=x, type=domainname)",
        codes::CQL_PARAMETER_VALUE,
    );
    only("sort(x, type=numberwang)", codes::CQL_PARAMETER_VALUE);
    only("regex(\"x\", repeat=maybe)", codes::CQL_PARAMETER_VALUE);
    // As CrowdStrike's dashboards write them (recorded in the catalog).
    clean("sort(x, order=des)");
    clean("table([a], order=ascending)");
}

#[test]
fn a_syntax_error_does_not_cascade() {
    // The call is unfinished (two `)` missing at its end), and a call with a fault inside.
    for q in ["groupBy(x) | foo(( | bar baz", "foo(a, , b) | bar"] {
        let d = analyze(q).diagnostics;
        assert!(
            d.iter().all(|d| d.code == codes::CQL_PARSE_ERROR),
            "{q}: {d:#?}"
        );
    }
}

/// A call whose only fault is its missing `)` is still checked, as with tree-sitter.
#[test]
fn a_call_missing_only_its_paren_is_still_checked() {
    let d = analyze("rdns(field=ipaddress,as=hostname").diagnostics;
    let codes: Vec<&str> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(
        codes,
        [codes::CQL_PARSE_ERROR, codes::CQL_REMOVED_FUNCTION],
        "{d:#?}"
    );
}

/// A finished node before a stray token is still checked: the fault is not its own.
#[test]
fn a_stray_token_after_a_call_leaves_the_call_checked() {
    let d = analyze("foo() )").diagnostics;
    let codes: Vec<&str> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(
        codes,
        [codes::CQL_PARSE_ERROR, codes::CQL_UNKNOWN_FUNCTION],
        "{d:#?}"
    );
}

#[test]
fn event_suggestions_need_one_edit() {
    let d = analyze("#event_simpleName=XzFileWritten").diagnostics;
    assert_eq!(d[0].code, codes::CQL_UNKNOWN_EVENT);
    assert_eq!(d[0].suggestion, None, "{d:#?}");
}

/// A subquery in an argument whose `}` is missing says so, at the `,` where it was due; and
/// what follows is not misread (no `<=>` reported outside the correlate() it is in).
#[test]
fn a_subquery_missing_its_brace_says_so() {
    let d = analyze("join({ a=1 | b=/x/, field=y, include=z)").diagnostics;
    assert_eq!(d[0].code, codes::CQL_PARSE_ERROR, "{d:#?}");
    assert!(d[0].message.contains("missing `}`"), "{d:#?}");
    let q = "correlate(A: { a=1 | x <=> B.x , B: { b=1 | y <=> A.y }, within=5m)";
    let d = analyze_with(q, &Profile::CORRELATION_RULE).diagnostics;
    assert!(d[0].message.contains("missing `}`"), "{d:#?}");
    assert!(
        d.iter()
            .all(|d| d.code != codes::CQL_LINK_OUTSIDE_CORRELATE),
        "{d:#?}"
    );
}

/// The first error names the fix where there is one, and no wrong one.
#[test]
fn parse_errors_name_the_fault() {
    for (q, message) in [
        ("parseJson( | a=1", "CQL syntax error: missing `)`"),
        (
            "x := lower(\"a\"\n| y := 1",
            "CQL syntax error: missing `)`",
        ),
        ("count(", "CQL syntax error: missing `)`"),
        (
            "case { a=1 | x := (b ; * }",
            "CQL syntax error: missing `)`",
        ),
        ("rdns (field=ip,as=host)", "CQL syntax error near `,`"),
        ("test(a > 1 and b > 2)", "CQL syntax error near `and`"),
        ("test((a, b))", "CQL syntax error near `,`"),
        ("(a=1 | b=2)", "CQL syntax error near `|`"),
        (
            "/* unterminated comment",
            "CQL syntax error: the block comment is never closed",
        ),
        (
            "a=1 /* x",
            "CQL syntax error: the block comment is never closed",
        ),
        (
            "a=/x",
            "CQL syntax error: the regular expression is never closed",
        ),
        (
            "user = \"Alan Turing",
            "CQL syntax error: the string is never closed",
        ),
        ("x := \"abc", "CQL syntax error: the string is never closed"),
        (
            "statuscode >= error",
            "CQL syntax error near `error`: expected a value",
        ),
    ] {
        let d = analyze(q).diagnostics;
        assert_eq!(d[0].message, message, "{q}: {d:#?}");
    }
}

/// Queries with multi-byte text in every place the crate cuts: calls and
/// their named arguments, `=`/`!=` values, numbers and durations, a parse
/// error after U+00A0. The ranges are checked in debug builds (`cut`).
const MULTI_BYTE: &[&str] = &[
    "#event_simpleName=é😀 | é😀 != \"😀\" | groupBy([é😀], function=count(é, as=😀)) | 😀é=5é😀 | x > 1.5é",
    "\"é😀\"!=😀 | head(é😀=1, limit=😀 | case { é😀=1 | x := \"😀\"; * } | é\u{a0}😀 | regex(\"(?<é😀>.*)\", field=é",
    "// é😀\nFileName = /é😀/i | test(é😀 > 3😀) | $é😀(arg=é) | match(file=\"é😀.csv\", field=😀) | é😀(",
];

#[test]
fn multi_byte_text_is_read_whole_everywhere() {
    for query in MULTI_BYTE {
        for profile in [Profile::default(), Profile::CORRELATION_RULE] {
            let result = analyze_with(query, &profile);
            for token in &result.tokens {
                assert!(
                    query.get(token.span.start..token.span.end).is_some(),
                    "{query}"
                );
            }
        }
        for (offset, _) in query.char_indices().chain([(query.len(), ' ')]) {
            let _ = hover(query, offset);
            let _ = completions(query, offset);
            let _ = signature_help(query, offset);
            let _ = analyze(query.get(..offset).unwrap());
        }
    }
}

#[test]
fn helpers_read_multi_byte_text() {
    assert_eq!(cut("é😀x", 0, 2), "é");
    assert_eq!(cut("é😀x", 2, 7), "😀x");
    let call = "groupBy([é😀], function=count(é😀, as=😀";
    let help = signature_help(call, call.len());
    assert!(help.is_some());
    let messages: Vec<String> = analyze("x = é\u{a0}😀")
        .diagnostics
        .into_iter()
        .map(|d| d.message)
        .collect();
    assert!(
        messages.iter().any(|m| m.contains("U+00A0")),
        "{messages:?}"
    );
}

/// What `check` and `describe` read from a parse error: that it says what was expected
/// (`SyntaxError::says_expected`) and that it is a closer that is missing
/// (`parser::is_unclosed`). Over broken queries of every shape, they hold exactly for the
/// errors the old reading of the message text picked out, so no output changes.
#[test]
fn the_flag_and_the_closer_list_pick_out_what_the_message_text_did() {
    let sources = [
        "groupBy(aid",
        "groupBy(",
        "f(a, b",
        "a | ",
        "a | | b",
        "a == ",
        "x := ",
        "case { a=1 | x := 1",
        "case a",
        "kind match { \"a\" => x := 1",
        "kind match { \"a\" x := 1; * => * }",
        "kind match a",
        "$falcon/helper",
        "$falcon/helper (a=1)",
        "$falcon/helper:enrich(field=",
        "$falcon/helper:enrich(=1)",
        "$falcon/helper:enrich(a=)",
        "f(a=1",
        "f(a=)",
        "f(=)",
        "a=/abc",
        "/* a comment",
        "a=/",
        "a=",
        "a=*",
        "[a, b",
        "{ a",
        "foo((",
        "foo(a) | bar(",
        "?name=",
        "a := (b",
        "a := [1, 2",
        "https://",
        "\"unclosed",
        "x match { a }",
    ];
    let (mut expecting, mut closers, mut other) = (0, 0, 0);
    for source in sources {
        for error in parser::parse(source).1.errors {
            let said = error.message.starts_with("expected ");
            assert_eq!(error.says_expected, said, "{source:?}: {error:?}");
            let unclosed =
                error.message.starts_with("missing ") || error.message.ends_with("is never closed");
            assert_eq!(
                parser::is_unclosed(&error.message),
                unclosed,
                "{source:?}: {error:?}"
            );
            match (said, unclosed) {
                (true, _) => expecting += 1,
                (_, true) => closers += 1,
                _ => other += 1,
            }
        }
    }
    assert!(
        expecting > 5 && closers > 3 && other > 0,
        "{expecting} {closers} {other}"
    );
}

/// A grammar site that words "expected ..." itself would escape the flag; they all go
/// through `Parser::expected`.
#[test]
fn no_grammar_site_words_an_expected_error_itself() {
    for (n, line) in include_str!("parser.rs").lines().enumerate() {
        let code = line.split("//").next().unwrap_or_default();
        assert!(!code.contains("\"expected "), "parser.rs:{}: {line}", n + 1);
    }
}

#[test]
fn ending_reads_a_top_level_head_or_tail_stage_from_the_tree() {
    for query in [
        "x | head(5)",
        "x |HEAD(limit=2)",
        "x | tail(3)",
        "x head(5)",
    ] {
        assert!(ending(query).limited, "{query}");
    }
    // Text that only looks like one: a string, a comment, a nested branch, a
    // function argument, a negated call, a space before the parenthesis.
    for query in [
        r#"msg = "a | head(5)""#,
        "x // | head(5)",
        "x /* | tail(1) */",
        "case { a | head(1); * }",
        "groupBy(a, function=head(3))",
        "x | !head(5)",
        "x | head (5)",
        "",
    ] {
        assert!(!ending(query).limited, "{query}");
    }
}

#[test]
fn ending_sees_a_trailing_pipe_through_white_space_and_comments() {
    assert!(ending("x |").trailing_pipe);
    assert!(ending("x | \n").trailing_pipe);
    assert!(ending("x | // c\n").trailing_pipe);
    assert!(!ending("x").trailing_pipe);
    assert!(!ending("x | y").trailing_pipe);
    assert!(!ending("").trailing_pipe);
}

#[test]
fn ending_of_a_query_with_a_syntax_error_is_read_from_what_the_parse_recovered() {
    assert!(ending("x | head(5").limited);
    assert!(ending("x | tail(5) ||").limited);
    assert!(!ending("x | foo(").limited);
    assert!(!ending("x | \"unterminated").limited);
}

/// A `//` that follows a word character with no space is part of the word (a
/// pattern may hold slashes: `%//H`), not a comment, so a pipe after it is
/// the query's own (#2982).
#[test]
fn ending_reads_slashes_inside_a_word_as_the_word() {
    assert!(ending("%//H|").trailing_pipe);
    assert!(ending("x///H|").trailing_pipe);
    assert!(!ending("% //H|").trailing_pipe);
    assert!(!ending("x=1 //H|").trailing_pipe);
}

#[test]
fn a_deprecated_function_says_why() {
    let d = analyze("lowercase(x)").diagnostics;
    assert_eq!(d.len(), 1, "{d:#?}");
    assert_eq!(d[0].code, codes::CQL_DEPRECATED_FUNCTION);
    assert_eq!(
        d[0].message,
        "`lowercase` is deprecated: Deprecated in queries; meant for parsers. Use lower() in a query."
    );
}

#[test]
fn an_aggregate_in_correlate_is_fine_under_aggregation_at_any_depth() {
    clean("x=1 | correlate(a: { y=1 }, aggregation=count())");
    clean("case { * | correlate(a: { y=1 }, aggregation=count()) }");
    clean("case { * | correlate(a: { y=1 }, b: { z=2 }, aggregation=count()) }");
}

#[test]
fn a_parameter_is_judged_for_each_element_only_when_it_takes_several() {
    let found = |source: &str| {
        analyze(source)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::CQL_PARAMETER_VALUE)
            .map(|d| d.message)
            .collect::<Vec<_>>()
    };
    // `order` takes several: each element is judged, a bare word or a string.
    assert_eq!(
        found("sort(x, order=[\"asc\", \"sideways\"])"),
        ["`order` of `sort` is one of `asc`, `desc`, not `sideways`"]
    );
    assert_eq!(
        found("sort(x, order=[asc, up])"),
        ["`order` of `sort` is one of `asc`, `desc`, not `up`"]
    );
    assert_eq!(
        found("sort(x, order=\"sideways\")"),
        ["`order` of `sort` is one of `asc`, `desc`, not `sideways`"]
    );
    assert!(found("sort(x, order=[\"asc\", \"desc\"])").is_empty());
    // `current` takes one: an array is not judged.
    assert!(found("accumulate(sum(x), current=[include, bad])").is_empty());
}

#[test]
fn a_correlate_named_subquery_may_carry_attributes() {
    clean("correlate(a: { y=1 } include: [x], b: { z=2 })");
    // Each one binds `query`, the one with attributes after the one without too.
    clean("correlate(a: { y=1 }, b: { z=2 } include: [x])");
}

#[test]
fn free_text_follows_only_an_aggregate_in_each_shape_of_step() {
    let after = |source: &str| {
        codes_of(source)
            .iter()
            .filter(|c| *c == codes::CQL_FREE_TEXT_AFTER_AGGREGATE)
            .count()
    };
    assert_eq!(after("a=1 | foo"), 0);
    assert_eq!(after("x := lower(y) | foo"), 0);
    for aggregate in [
        "[count()]",
        "count()",
        "!count()",
        "x := count()",
        "a =~ count()",
        "a =~ !count()",
    ] {
        assert_eq!(after(&format!("{aggregate} | foo")), 1, "{aggregate}");
    }
}

#[test]
fn a_negated_call_is_ordered_like_the_call() {
    let found = |source: &str| analyze(source).diagnostics;
    let d = found("groupBy(a) | !wildcard(\"x\")");
    assert_eq!(d.len(), 1, "{d:#?}");
    assert!(
        d[0].message.starts_with("wildcard() without"),
        "{}",
        d[0].message
    );
    let d = found("groupBy(a) | !eventSize()");
    assert_eq!(d.len(), 1, "{d:#?}");
    assert_eq!(d[0].code, codes::CQL_EVENT_FUNCTION_AFTER_AGGREGATE);
}

#[test]
fn correlate_after_a_plain_call_is_fine_and_after_a_source_is_not() {
    clean("lower(x) | correlate(a: { y=1 })");
    only(
        "createEvents([\"a=1\"]) | correlate(a: { y=1 })",
        codes::CQL_CORRELATE_PLACEMENT,
    );
}

#[test]
fn a_string_is_a_pattern_in_a_regex_function_whatever_the_parameter() {
    clean("regex(\"a\\d\")");
    clean("replace(\"a\", with=\"\\1\")");
    only("lower(\"a\\qb\")", codes::CQL_STRING_ESCAPE);
}

/// `regex_argument` reads the function's category alone, which holds only while
/// every `regex` parameter is of a function in it.
#[test]
fn every_regex_parameter_is_in_the_regular_expression_category() {
    let functions: toml::Table =
        toml::from_str(include_str!("../../../data/catalogs/cql/functions.toml")).unwrap();
    let list = functions
        .values()
        .find_map(|v| v.as_array())
        .expect("the catalog's function list");
    let mut regex_parameters = 0;
    for function in list {
        let in_category = function
            .get("category")
            .and_then(|c| c.as_array())
            .is_some_and(|c| c.iter().any(|c| c.as_str() == Some("regular-expression")));
        for parameter in function
            .get("parameters")
            .and_then(|p| p.as_array())
            .into_iter()
            .flatten()
        {
            if parameter["type"].as_str() == Some("regex") {
                regex_parameters += 1;
                assert!(in_category, "{}: {}", function["name"], parameter["name"]);
            }
        }
    }
    assert!(regex_parameters >= 4, "{regex_parameters}");
}

// --- Field near misses: CPS data and Falcon events (cps.rs) -------------------------------

/// The `(code, severity, suggestion)` of every field finding of `source`.
fn field_findings(source: &str) -> Vec<(String, Severity, Option<String>)> {
    analyze(source)
        .diagnostics
        .into_iter()
        .filter(|d| {
            d.code == codes::CQL_UNKNOWN_FIELD || d.code == codes::CQL_EVENT_FIELD_NEAR_MISS
        })
        .map(|d| (d.code, d.severity, d.suggestion))
        .collect()
}

#[track_caller]
fn cps_hit(source: &str, suggestion: &str) {
    assert_eq!(
        field_findings(source),
        vec![(
            codes::CQL_UNKNOWN_FIELD.to_string(),
            Severity::Warning,
            Some(suggestion.to_string())
        )],
        "{source:?}"
    );
}

#[track_caller]
fn no_field_finding(source: &str) {
    assert_eq!(field_findings(source), vec![], "{source:?}");
}

#[test]
fn cps_a_near_miss_of_an_ecs_field_is_a_warning_with_the_field() {
    cps_hit("#Vendor=okta process.nmae=x", "process.name");
    cps_hit(
        "#Vendor=okta | source.adress = \"10.0.0.1\"",
        "source.address",
    );
    cps_hit("#event.module=azure | user.nmae = bob", "user.name");
}

#[test]
fn cps_every_scope_tag_is_read_wherever_it_stands_and_however_quoted() {
    // The reader skips a text that spells no scope tag; each tag of the scopes must open it.
    cps_hit("process.nmae=x | #event.module=azure", "process.name");
    cps_hit("\"#Vendor\"=okta process.nmae=x", "process.name");
    cps_hit("#repo=\"my-parser\" process.nmae=x", "process.name");
    assert_eq!(
        field_findings("#event_simpleName=ProcessRollup2 | CommandLin=x").len(),
        1
    );
    // A tag of another name is no scope, and a text with no tag at all reads nothing.
    no_field_finding("process.nmae=x | #other=1");
    no_field_finding("process.nmae=x");
}

#[test]
fn cps_a_quoted_plain_field_is_a_field_not_a_tag() {
    cps_hit("#Vendor=okta \"process.nmae\"=x", "process.name");
    // Quoted, the FDR field still makes the data Falcon's.
    no_field_finding("#Vendor=okta \"event_simpleName\"=ProcessRollup2 process.nmae=x");
}

#[test]
fn cps_the_finding_is_at_the_field() {
    let source = "#Vendor=okta process.nmae=x";
    let d = analyze(source).diagnostics;
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].range.start.character, 13);
    assert_eq!(d[0].range.end.character, 25);
}

#[test]
fn cps_a_valid_ecs_field_and_a_far_name_are_silent() {
    no_field_finding("#Vendor=okta process.name=x source.ip=1.2.3.4 event.action=login");
    // Not a near miss of anything: ECS allows custom fields.
    no_field_finding("#Vendor=okta process.zzzzzzzz=x");
    no_field_finding("#Vendor=okta myfield=x");
}

#[test]
fn cps_the_scope_is_a_pinned_cps_tag_or_a_foreign_repository() {
    // No pin: not CPS data.
    no_field_finding("process.nmae=x");
    // A Falcon event is sensor data, whichever tag comes with it.
    no_field_finding("#Vendor=okta #event_simpleName=ProcessRollup2 process.nmae=x");
    no_field_finding("#Vendor=okta event_simpleName=ProcessRollup2 process.nmae=x");
    no_field_finding("#Vendor=okta in(field=\"#event_simpleName\", values=[a]) process.nmae=x");
    // A negated pin pins nothing, nor does a different operator.
    no_field_finding("not #Vendor=okta process.nmae=x");
    no_field_finding("#Vendor!=okta process.nmae=x");
    // `#repo`: a repository CrowdStrike manages, a view, a wildcard are not CPS.
    no_field_finding("#repo=base_sensor process.nmae=x");
    no_field_finding("#repo=search-all process.nmae=x");
    no_field_finding("#repo=\"my*\" process.nmae=x");
    cps_hit("#repo=thirdparty process.nmae=x", "process.name");
    cps_hit("#repo=\"third-party\" process.nmae=x", "process.name");
    // Several pins in one query.
    cps_hit("#Vendor=okta or #Vendor=aws process.nmae=x", "process.name");
}

#[test]
fn cps_names_the_query_makes_are_never_reported() {
    no_field_finding("#Vendor=okta | process.nmae := 1 | process.nmae=1");
    no_field_finding("#Vendor=okta | process.nmae=1 | x := 1 | y := 2 | process.nmae := x");
    no_field_finding("#Vendor=okta | format(\"%s\", field=a, as=process.nmae) | process.nmae=1");
    no_field_finding("#Vendor=okta | eval(process.nmae = 1) | process.nmae=1");
    no_field_finding("#Vendor=okta | m=/(?<user_nmae>x)/ | user_nmae=1");
    // A look-behind is not a group.
    cps_hit("#Vendor=okta | m=/(?<=a)b/ process.nmae=1", "process.name");
}

#[test]
fn cps_names_after_a_step_that_makes_fields_are_not_read() {
    cps_hit("#Vendor=okta process.nmae=1 | parseJson()", "process.name");
    no_field_finding("#Vendor=okta | parseJson() | process.nmae=1");
    no_field_finding("#Vendor=okta | kvParse() | groupBy([process.nmae])");
    no_field_finding("#Vendor=okta | $mysearch() | process.nmae=1");
    no_field_finding("#Vendor=okta | join({#repo=x}, field=a, include=[b]) | process.nmae=1");
}

/// A join changes the fields after it, not the ones its subquery reads (#4775).
#[test]
fn a_subquery_s_fields_are_read_in_every_function_that_takes_one() {
    for source in [
        "join({ #Vendor=okta process.nmae=x }, field=aid)",
        "join(query={ #Vendor=okta process.nmae=x }, field=aid)",
        "#event_simpleName=ProcessRollup2 | join({ #Vendor=okta | process.nmae=x }, field=aid)",
        // An anti-join: the `!` negates the join, not the pin in it.
        "#Vendor=aws | !join({ #Vendor=okta process.nmae=x }, field=aid)",
        "join({ #Vendor=okta | join({ #repo=x }, field=a) }, field=b) | join({ #Vendor=okta process.nmae=x }, field=c)",
        "join({ a=1 | join({ #Vendor=okta process.nmae=x }, field=b) }, field=c)",
        "defineTable(query={ #Vendor=okta process.nmae=x }, include=[a], name=\"t\")",
        "correlate(a: { #Vendor=okta process.nmae=x }, b: { #repo=base_sensor process.nmae=x }, within=1h)",
        // The rows of a self-join are the query's.
        "#Vendor=okta | selfJoin(field=[aid], where=[{ process.nmae=x }, { user.name=y }])",
        "selfJoin(field=[aid], where=[{ #Vendor=okta process.nmae=x }, { user.nmae=y }])",
        // What the query pins after the subquery is still its own.
        "#Vendor=okta process.nmae=x | join({ #event_simpleName=DnsRequest }, field=aid)",
    ] {
        cps_hit(source, "process.name");
    }
    for source in [
        "join({ #event_simpleName=DataEgress | size=1 }, field=aid)",
        "#Vendor=okta | join({ #event_simpleName=DataEgress | size=1 }, field=aid)",
        "#event_simpleName=DataEgress | selfJoin(field=[aid], where=[{ size=1 }, { a=2 }])",
    ] {
        let found = field_findings(source);
        assert_eq!(found.len(), 1, "{source}: {found:?}");
        assert_eq!(found[0].0, codes::CQL_EVENT_FIELD_NEAR_MISS, "{source}");
    }
}

/// The `field=` of a call that brings in fields is read from the rows the call
/// is given, before it brings any in.
#[test]
fn the_field_argument_of_a_dynamic_call_is_the_query_s() {
    for source in [
        "#Vendor=okta | join({ a=1 }, field=process.nmae, key=b)",
        "#Vendor=okta | join({ #repo=base_sensor }, field=[process.nmae], key=[b])",
        "#Vendor=okta | parseJson(field=process.nmae)",
        "#Vendor=okta | selfJoin(field=[process.nmae], where=[{ a=1 }, { b=2 }])",
    ] {
        cps_hit(source, "process.name");
    }
    // What the subquery is joined on, and what an earlier step made.
    no_field_finding("#Vendor=okta | join({ a=1 }, field=aid, key=process.nmae)");
    no_field_finding("#Vendor=okta | join({ a=1 }, field=aid, include=[process.nmae])");
    no_field_finding("#Vendor=okta | parseJson() | join({ a=1 }, field=process.nmae)");
    no_field_finding("a=1 | join({ #Vendor=okta }, field=process.nmae)");
}

#[test]
fn a_subquery_is_read_by_its_own_data_and_its_own_steps() {
    // The pins of one query say nothing of the other's data.
    no_field_finding("#Vendor=okta | join({ process.nmae=x }, field=aid)");
    no_field_finding("process.nmae=x | join({ #Vendor=okta }, field=aid)");
    no_field_finding("#Vendor=okta | join({ not #Vendor=okta process.nmae=x }, field=aid)");
    no_field_finding(
        "#Vendor=okta | join({ #event_simpleName=ProcessRollup2 process.nmae=x }, field=aid)",
    );
    // A step of the subquery that brings in fields, and one before a self-join.
    no_field_finding("join({ #Vendor=okta | parseJson() | process.nmae=x }, field=aid)");
    no_field_finding(
        "#Vendor=okta | parseJson() | selfJoin(field=[aid], where=[{ process.nmae=x }, { a=1 }])",
    );
    // After the call the fields are the join's.
    no_field_finding("join({ #Vendor=okta }, field=aid) | #Vendor=okta process.nmae=x");
    // A name one of the queries makes may be the other's.
    no_field_finding("process.nmae := 1 | join({ #Vendor=okta process.nmae=x }, field=aid)");
}

#[test]
fn cps_vendor_tag_metadata_and_custom_names_are_never_reported() {
    no_field_finding("#Vendor=okta Vendor.process.nmae=x");
    no_field_finding("#Vendor=okta @rawstring=x #event.kind=event");
    // CPS names an extension with a capital where it leaves the schema.
    no_field_finding("#Vendor=okta observer.Fictional_fld=x Parser.versoin=1");
    // Even one that is an ECS field in another case.
    no_field_finding("#Vendor=okta process.Name=x");
    // The catalog's own CPS names.
    no_field_finding("#Vendor=okta process.name=x ecs.version=1");
}

#[test]
fn cps_arguments_of_field_parameters_are_read() {
    cps_hit("#Vendor=okta | groupBy([process.nmae])", "process.name");
    cps_hit("#Vendor=okta | groupBy(field=process.nmae)", "process.name");
    cps_hit(
        "#Vendor=okta | groupBy(field=\"process.nmae\")",
        "process.name",
    );
    cps_hit(
        "#Vendor=okta | table([user.name, process.nmae])",
        "process.name",
    );
    cps_hit("#Vendor=okta | top(process.nmae)", "process.name");
    // A string parameter's value is not a field.
    no_field_finding("#Vendor=okta | format(\"%s\", field=a, as=\"process.nmae\")");
    no_field_finding("#Vendor=okta | x := \"process.nmae\"");
    // Free text and field values are not fields.
    no_field_finding("#Vendor=okta process.name=process.nmae");
    no_field_finding("#Vendor=okta \"process.nmae\"");
}

#[test]
fn cps_a_broken_query_reports_no_field() {
    no_field_finding("#Vendor=okta process.nmae=");
}

#[test]
fn cps_the_event_tags_and_wildcards_are_not_fields() {
    no_field_finding("#Vendor=okta #event.kind=alert");
    no_field_finding("#Vendor=okta process.name*=x");
}

#[test]
fn event_a_near_miss_of_a_seen_with_field_is_a_hint() {
    let source = "#event_simpleName=ProcessRollup2 | CommandLin=/x/";
    assert_eq!(
        field_findings(source),
        vec![(
            codes::CQL_EVENT_FIELD_NEAR_MISS.to_string(),
            Severity::Hint,
            Some("CommandLine".to_string())
        )]
    );
    // Case alone is a near miss: field names are case-sensitive.
    let d = field_findings("#event_simpleName=DnsRequest | commandline=x");
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].2.as_deref(), Some("CommandLine"));
    // The common fields count.
    let d = field_findings("#event_simpleName=DnsRequest | ComputerNam=x");
    assert_eq!(d[0].2.as_deref(), Some("ComputerName"));
    // An argument of a field parameter too.
    let d = field_findings("#event_simpleName=ProcessRollup2 | groupBy([ImageFileNam])");
    assert_eq!(d[0].2.as_deref(), Some("ImageFileName"));
}

#[test]
fn event_the_range_is_the_field() {
    let d = analyze("#event_simpleName=ProcessRollup2 | CommandLin=/x/").diagnostics;
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].range.start.character, 35);
    assert_eq!(d[0].range.end.character, 45);
}

#[test]
fn event_a_listed_or_unrelated_field_is_silent() {
    no_field_finding("#event_simpleName=ProcessRollup2 | CommandLine=/x/ ImageFileName=a");
    no_field_finding("#event_simpleName=ProcessRollup2 | ComputerName=x aid=y cid=z");
    // Far from every field.
    no_field_finding("#event_simpleName=ProcessRollup2 | Quokka=x");
    // A field of another event is a field: it may be seen with this one too.
    no_field_finding("#event_simpleName=DnsRequest | ParentProcessId=1");
    // `@` fields and tags are the catalog's.
    no_field_finding("#event_simpleName=ProcessRollup2 | @timestamp>1 #cid=x");
    // A name the query made.
    no_field_finding("#event_simpleName=ProcessRollup2 | CommandLin := 1 | CommandLin=1");
    // A short name is a near miss of too many.
    no_field_finding("#event_simpleName=ProcessRollup2 | Cmd=x");
}

#[test]
fn event_only_pinned_catalogued_events_are_read() {
    no_field_finding("CommandLin=x");
    no_field_finding("#event_simpleName=NoSuchEvent | CommandLin=x");
    no_field_finding("#event_simpleName=Process* | CommandLin=x");
    no_field_finding("#event_simpleName!=ProcessRollup2 | CommandLin=x");
    // One event the catalog lacks makes every field unknown.
    no_field_finding(
        "#event_simpleName=ProcessRollup2 or #event_simpleName=NoSuchEvent | CommandLin=x",
    );
    // Two events: the fields of either.
    let d = field_findings(
        "#event_simpleName=ProcessRollup2 or #event_simpleName=DnsRequest | DomainNam=x",
    );
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].2.as_deref(), Some("DomainName"));
    no_field_finding(
        "#event_simpleName=ProcessRollup2 or #event_simpleName=DnsRequest | DomainName=x CommandLine=y",
    );
}

#[test]
fn event_a_regex_group_makes_a_name() {
    no_field_finding(
        "#event_simpleName=ProcessRollup2 | regex(\"(?<CommandLin>x)\", field=m) | CommandLin=1",
    );
    no_field_finding("#event_simpleName=ProcessRollup2 | m=/(?<CommandLin>x)/ | CommandLin=1");
    // A look-behind is no group.
    assert_eq!(
        field_findings("#event_simpleName=ProcessRollup2 | m=/(?<=a)b/ CommandLin=1").len(),
        1
    );
}

#[test]
fn event_names_after_a_parsing_step_are_not_read() {
    no_field_finding("#event_simpleName=ProcessRollup2 | parseJson(CommandLine) | CommandLin=x");
}

#[test]
fn a_renamed_pair_makes_its_second_name_and_an_array_element_is_not_a_field() {
    // `rename(field=[[old, new]])`: the old name is read, the new one made.
    no_field_finding("#Vendor=okta | rename(field=[[user.name, user.nmae]]) | user.nmae=x");
    cps_hit(
        "#Vendor=okta | rename(field=[[user.nmae, usr]]) | usr=x",
        "user.name",
    );
    cps_hit(
        "#Vendor=okta | rename(field=[[a, b], [user.nmae, c]])",
        "user.name",
    );
    // An array element is read by an index, not by the field's name.
    no_field_finding("#event_simpleName=ProcessRollup2 | CommandLine[0]=x");
    no_field_finding("#event_simpleName=ProcessRollup2 | groupBy([CommandLine[0]])");
    no_field_finding("#Vendor=okta | related.usr[0]=x");
    cps_hit("#Vendor=okta | related.usr=x", "related.user");
}

#[test]
fn a_pin_under_a_not_far_above_is_no_pin() {
    no_field_finding("not (a=1 and (b=2 or (#Vendor=okta))) process.nmae=x");
    cps_hit(
        "(a=1 and (b=2 and (#Vendor=okta))) process.nmae=x",
        "process.name",
    );
}

#[test]
fn event_a_dotted_name_is_one_a_function_made() {
    // `correlate()` names its queries' fields `parent.FileName`; `ipLocation()`
    // writes `RemoteAddressIP4.org`. Falcon sensor fields are flat.
    no_field_finding("#event_simpleName=ProcessRollup2 | parent.FileName=x");
    no_field_finding("#event_simpleName=NetworkConnectIP4 | RemoteAddressIP4.org=x");
    no_field_finding("#event_simpleName=ProcessRollup2 | child.TargetProcessId=1");
}

#[test]
fn a_function_is_found_whatever_its_case_and_a_long_name_is_none() {
    let catalog = catalog::Catalog::cached();
    let group_by = catalog.function("groupBy").expect("groupBy");
    for spelling in ["groupby", "GROUPBY", "GroupBy"] {
        assert_eq!(
            catalog.function(spelling).map(|f| f.name.as_str()),
            Some(group_by.name.as_str()),
            "{spelling}"
        );
    }
    assert!(catalog.function("").is_none());
    assert!(catalog.function("nosuchfunction").is_none());
    // The name is folded in a 64-byte buffer: at its edge, and past it, the answer is the same.
    assert!(catalog.function(&"a".repeat(64)).is_none());
    assert!(catalog.function(&"A".repeat(65)).is_none());
    // Non-ASCII bytes are not folded and need no boundary.
    assert!(catalog.function("groupBy\u{e9}").is_none());
}

#[test]
fn a_call_that_brings_in_fields_is_flagged_by_its_category_its_prefix_or_its_name() {
    let catalog = catalog::Catalog::cached();
    let dynamic = |name: &str| catalog.function_and_dynamic(name);
    // By category (`parsing`), by name, in any case.
    assert!(dynamic("parseJson").1);
    assert!(dynamic("PARSEJSON").1);
    for name in [
        "join",
        "selfJoin",
        "selfJoinFilter",
        "match",
        "correlate",
        "defineTable",
        "readFile",
    ] {
        assert!(dynamic(name).1, "{name}");
    }
    // By a `prefix` parameter.
    let prefixed = catalog
        .functions
        .iter()
        .find(|f| f.parameters.iter().any(|p| p.name == "prefix"))
        .expect("a function with a prefix parameter");
    assert!(dynamic(&prefixed.name).1, "{}", prefixed.name);
    // A function that makes none, and a name that is no function.
    let (found, flagged) = dynamic("groupBy");
    assert!(found.is_some() && !flagged);
    assert_eq!(dynamic("nosuchfunction").0.map(|f| f.name.as_str()), None);
    assert!(!dynamic("nosuchfunction").1);
}

#[test]
fn cps_a_mention_of_event_simple_name_in_unfinished_text_is_not_one() {
    // The unfinished `#event_simpleName` is a guess, not a Falcon event: the CPS check stands.
    cps_hit(
        "#Vendor=okta process.nmae=x | #event_simpleName",
        "process.name",
    );
    // Finished, it is: the data is sensor data and no field is a CPS near miss.
    no_field_finding("#Vendor=okta process.nmae=x #event_simpleName=A");
    no_field_finding("#Vendor=okta process.nmae=x | groupBy(#event_simpleName)");
}

#[test]
fn a_name_the_schema_does_not_own_is_no_field_reference() {
    // `@`, `#`, `$` and `?` names are LogScale's own or the query's; each would be a near miss
    // of an ECS field read as one.
    no_field_finding("#Vendor=okta | @timestam=1");
    no_field_finding("#Vendor=okta | #event.knd=x");
    // An array element is read through a name that is not the field's own.
    no_field_finding("#Vendor=okta | process.nmae[0]=x");
    // One edit from a field seen with the event, each prefix included.
    for name in [
        "#CommandLine",
        "@CommandLine",
        "$CommandLine",
        "?CommandLine",
    ] {
        no_field_finding(&format!("#event_simpleName=ProcessRollup2 | {name}=x"));
    }
}

#[test]
fn the_first_unnamed_argument_of_a_single_field_parameter_is_the_field() {
    cps_hit("#Vendor=okta | lower(process.nmae)", "process.name");
    let d = field_findings("#event_simpleName=ProcessRollup2 | lower(CommandLin)");
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].2.as_deref(), Some("CommandLine"));
}

#[test]
fn a_name_of_four_characters_is_long_enough_for_a_near_miss() {
    // `Size` is seen with `DataEgress`; four characters are the shortest name read.
    let d = field_findings("#event_simpleName=DataEgress | size=1");
    assert_eq!(
        d,
        vec![(
            codes::CQL_EVENT_FIELD_NEAR_MISS.to_string(),
            Severity::Hint,
            Some("Size".to_string())
        )]
    );
}

/// A comment between an assignment's field and its `:=` is a blank (#4668): the query parses, to
/// the tree it has with a blank there.
#[test]
fn a_comment_before_an_assignment_reads_as_a_blank() {
    /// The tree's nodes and tokens but blanks and comments, by kind and text.
    fn shape(query: &str) -> Vec<String> {
        let (root, parse) = crate::parser::parse(query);
        assert!(parse.errors.is_empty(), "{query}: {:?}", parse.errors);
        root.descendants_with_tokens()
            .filter(|e| {
                !matches!(
                    e.kind(),
                    SyntaxKind::WHITESPACE | SyntaxKind::LINE_COMMENT | SyntaxKind::BLOCK_COMMENT
                )
            })
            .map(|e| match e.as_token() {
                Some(t) => format!("{:?} {}", t.kind(), t.text()),
                None => format!("{:?}", e.kind()),
            })
            .collect()
    }
    // The plain text reads its `1` as a name here, so only that both parse is held.
    shape("a like := 1");
    shape("a like /* c */ := 1");
    for query in [
        "groupBy(x, function=[404{c}:= max(y)])",
        "groupBy(x, function=[and{c}:= max(y), z{c}:= min(y)])",
        "[404{c}:= max(y)]",
        "404{c}:= 2",
        "a=1 b{c}:= 2",
        "a=1 404{c}:= 2",
        "a=1 and{c}:= 2",
        "a=1 b or{c}:= 2",
        "a match{c}:= 2",
        "a=1 | b{c}:= 2 | true{c}:= 1",
        "x := 1 404{c}:= 2",
        "case { a=1 | b{c}:= 2 ; * | not{c}:= 3 }",
    ] {
        let plain = shape(&query.replace("{c}", " "));
        for comment in [" /* c */ ", " /* c */", " // c\n", " /* c */ /* d */ "] {
            let commented = query.replace("{c}", comment);
            assert_eq!(shape(&commented), plain, "{commented}");
        }
    }
}

/// Where a filter stops short (here at a stray comma), `:=` starts an assignment
/// only after a plain name: a quoted or an indexed one is more free text.
#[test]
fn an_assignment_after_a_filter_needs_a_plain_field() {
    let assigns = |query: &str| {
        parser::parse(query)
            .0
            .descendants()
            .any(|node| node.kind() == syntax::SyntaxKind::ASSIGNMENT)
    };
    for (query, assignment) in [
        ("x=1 , b := 1", true),
        ("x=1 , \"b\" := 1", false),
        ("x=1 , b[0] := 1", false),
        ("\"b\" := 1", true),
        ("404 := 1", true),
    ] {
        assert_eq!(assigns(query), assignment, "{query}");
    }
}

/// CrowdStrike's grammar takes an unquoted pattern as the name of a saved query's argument and of
/// a parameter, and any field name before the `=` of a function's (#5216).
#[test]
fn an_argument_is_named_by_any_name_the_published_grammar_takes() {
    for query in [
        "$enrich(user-name=x, a:b=y, #host=z, 5=1, a/b=c)",
        "eval(#host = 1, 404 = 2)",
        "ComputerName=?{#host=*}",
    ] {
        assert_eq!(codes_of(query), Vec::<String>::new(), "{query}");
    }
    let (root, _) = crate::parser::parse("$q(user-name=x) | eval(#host = 1)");
    let names: Vec<String> = root
        .descendants()
        .filter(|node| node.kind() == syntax::SyntaxKind::ARGUMENT_NAME)
        .map(|node| node.text().to_string())
        .collect();
    assert_eq!(names, ["user-name", "#host"]);
    // `-5` and `5e+3` are numbers and name no field; `and` is reserved; a pattern starts with no
    // `/` and ends in no `//`.
    for query in [
        "eval(-5 = 1)",
        "eval(5e+3 = 1)",
        "eval(user-name = 1)",
        "$q(and=1)",
        "$q(/a=1)",
        "$q(a//=1)",
    ] {
        assert!(!crate::parses(query), "{query}");
    }
}

/// Each binary operator's place: `*`, `/` and `%` before `+` and `-`, and those before the
/// comparisons.
#[test]
fn each_operator_binds_at_its_level() {
    /// The text of the query's innermost binary expression.
    fn innermost(query: &str) -> String {
        let (root, parse) = parser::parse(query);
        assert!(parse.errors.is_empty(), "{query}: {:?}", parse.errors);
        root.descendants()
            .filter(|node| node.kind() == syntax::SyntaxKind::BINARY_EXPRESSION)
            .last()
            .map(|node| node.text().to_string())
            .unwrap_or_default()
    }
    for tight in ["*", "/", "%"] {
        for loose in ["+", "-"] {
            let query = format!("x := a {loose} b {tight} c");
            assert_eq!(innermost(&query), format!("b {tight} c"), "{query}");
        }
    }
    for add in ["+", "-"] {
        for compare in ["==", "!=", "<", "<=", ">", ">=", "<=>"] {
            let query = format!("x := a {compare} b {add} c");
            assert_eq!(innermost(&query), format!("b {add} c"), "{query}");
        }
    }
}

/// A parameter's name is an unquoted pattern (#5295). In an expression, where `* + /` are
/// operators, it is one only where it starts as no field name does.
#[test]
fn a_parameter_name_is_an_unquoted_pattern() {
    let names = |query: &str| -> Vec<String> {
        let (root, parse) = parser::parse(query);
        assert!(parse.errors.is_empty(), "{query}");
        root.descendants_with_tokens()
            .filter(|n| n.kind() == K::PARAMETER_NAME_TOKEN)
            .map(|n| n.to_string())
            .collect()
    };
    for (query, name) in [
        ("a=?*", "*"),
        ("a=?+a", "+a"),
        ("a=?:a", ":a"),
        ("a=?-a", "-a"),
        ("a=?a/b", "a/b"),
        ("a=?a*b+c:d | b=1", "a*b+c:d"),
        ("a>?a/b", "a/b"),
        ("?a/b", "a/b"),
        ("k match { ?a/b => * }", "a/b"),
        ("$q(x=?a/b)", "a/b"),
        ("x := ?*", "*"),
        ("x := ?+a/b", "+a/b"),
        ("x := ?a-b", "a-b"),
        ("x := ?a*(b)", "a"),
        ("x := ?a/b/c", "a"),
        ("f(x=?a+1)", "a"),
    ] {
        assert_eq!(names(query), [name], "{query}");
    }
    assert!(!crate::parses("a=?/b"));
}

/// An array element assigns a function call, or it is an error that says so (#5296).
#[test]
fn an_array_element_assigns_a_call() {
    for query in [
        "[x := 1]",
        "[count(), x := a+b]",
        "[x := a]",
        "groupBy(a, function=[x := \"b\"])",
    ] {
        let errors = parser::parse(query).1.errors;
        assert_eq!(errors.len(), 1, "{query}: {errors:?}");
        assert!(
            errors[0]
                .message
                .starts_with("`:=` in an array takes a function call"),
            "{query}: {errors:?}"
        );
    }
    for query in [
        "[x := count()]",
        "groupBy(a, function=[x := count(), sum(b)])",
        "x := 1",
    ] {
        assert!(crate::parses(query), "{query}");
    }
}

/// Verdicts that a change to the grammar and the parser together could turn with no proof
/// failing: the proof only says that the two agree.
#[test]
fn verdicts_the_grammar_alone_decides() {
    for (query, parses) in [
        ("x := (a b: c)", true),
        ("x match { !f() => * }", true),
        ("$a(x=/r/)", false),
        ("a=?{and=1}", false),
        ("true <=> a", false),
        // `case` is on CrowdStrike's list of reserved words: quote it.
        ("case = 1", false),
        ("\"case\" = 1", true),
    ] {
        assert_eq!(crate::parses(query), parses, "{query}");
    }
    // A `$` alone lacks its name and its `(`, which is all there is to say.
    assert_eq!(parser::parse("$").1.errors.len(), 2);
}
