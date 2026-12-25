use super::*;
use opentide_core::{Diagnostic, Severity};

fn codes_of(text: &str, profile: Profile) -> Vec<&'static str> {
    check(text, profile)
        .findings
        .iter()
        .map(|f| f.code)
        .collect()
}

#[test]
fn profiles() {
    let query = r#"SELECT user WHERE activity_type:"app-login""#;
    assert_eq!(
        codes_of(query, Profile::Rule),
        [codes::EXABEAM_ADVANCED_IN_RULE]
    );
    assert!(codes_of(query, Profile::Search).is_empty());
    assert!(check(r#"vendor:"a" | SELECT vendor"#, Profile::Search).advanced);
    assert!(!check(r#"vendor:"a" AND NOT b:"c""#, Profile::Search).advanced);
    // An empty search queries every log; an empty sequence is an error.
    assert!(codes_of("", Profile::Search).is_empty());
    assert_eq!(codes_of(" \n", Profile::Rule), [codes::EXABEAM_PARSE_ERROR]);
    // A `.exabeam` file is a search.
    assert!(analyze(query).diagnostics.is_empty());
}

#[test]
fn unknown_fields_are_warnings() {
    let r = analyze_with(
        r#"ScriptBlockText:"Invoke-Mimikatz" AND src_ipp:"10.0.0.1""#,
        &Context::RULE,
    );
    let unknown: Vec<&Diagnostic> = r
        .diagnostics
        .iter()
        .filter(|d| d.code == codes::EXABEAM_UNKNOWN_FIELD)
        .collect();
    assert_eq!(unknown.len(), 2, "{:?}", r.diagnostics);
    assert!(unknown.iter().all(|d| d.severity == Severity::Warning));
    assert!(unknown[1].message.contains("did you mean `src_ip`"));
    assert_eq!(unknown[0].range.start.character, 0);
    assert_eq!(unknown[0].range.end.character, 15);
}

#[test]
fn known_fields_are_case_insensitive_prefixed_platform_or_aliases() {
    for query in [
        r#"SRC_IP:"10.0.0.1""#,
        r#"c_custom:"x" AND m_ingest_host:"y""#,
        "approxLogTime:[1730000000000 TO *] AND ingest_time:[* TO 1730000000000]",
        r#"raw_log_time:[2026-11-01T00:00:00Z TO *] AND rawLogIds:"a""#,
        r#"src_ip.country:"FR""#,
    ] {
        let found: Vec<&str> = codes_of(query, Profile::Rule)
            .into_iter()
            .filter(|c| *c == codes::EXABEAM_UNKNOWN_FIELD)
            .collect();
        assert!(found.is_empty(), "{query}: {found:?}");
    }
    // An `AS` name defined earlier is a field; one defined later is not.
    let query = r#"SELECT user, COUNT(*) AS failures GROUP-BY user ORDER-BY failures DESC"#;
    assert!(codes_of(query, Profile::Search).is_empty());
    let query = r#"SELECT failures WHERE vendor:"a" | SELECT user AS failures"#;
    assert!(
        codes_of(query, Profile::Search).contains(&codes::EXABEAM_UNKNOWN_FIELD),
        "{:?}",
        codes_of(query, Profile::Search)
    );
}

#[test]
fn numbers_on_string_fields() {
    let r = analyze_with("event_code:4625 AND dest_port:445", &Context::RULE);
    let found: Vec<(&str, Severity)> = r
        .diagnostics
        .iter()
        .map(|d| (d.code.as_str(), d.severity))
        .collect();
    assert_eq!(
        found,
        [(codes::EXABEAM_STRING_FIELD_NUMBER, Severity::Warning)]
    );
    assert!(r.diagnostics[0].message.contains("\"4625\""));
    assert!(
        codes_of(r#"event_code:("4625", 4771)"#, Profile::Rule)
            .contains(&codes::EXABEAM_STRING_FIELD_NUMBER)
    );
    // A comparison is numeric: no quote is asked for.
    assert!(codes_of("event_code > 4000", Profile::Rule).is_empty());
}

/// The `exabeam_unknown_value` findings of `query`: (value as written, message).
fn unknown_values(query: &str, profile: Profile) -> Vec<(String, String)> {
    check(query, profile)
        .findings
        .into_iter()
        .filter(|f| f.code == codes::EXABEAM_UNKNOWN_VALUE)
        .map(|f| (query.get(f.start..f.end).unwrap().to_string(), f.message))
        .collect()
}

#[test]
fn unknown_values_are_warnings_with_a_near_miss() {
    let r = analyze_with(r#"activity_type:"proces-create""#, &Context::RULE);
    assert_eq!(r.diagnostics.len(), 1, "{:?}", r.diagnostics);
    let d = &r.diagnostics[0];
    assert_eq!(d.code, codes::EXABEAM_UNKNOWN_VALUE);
    assert_eq!(d.severity, Severity::Warning);
    assert!(
        d.message.contains("did you mean `process-create`"),
        "{}",
        d.message
    );
    // The range is the value, quotes included.
    assert_eq!(d.range.start.character, 14);
    assert_eq!(d.range.end.character, 29);

    let found = unknown_values(r#"subject:"proces""#, Profile::Rule);
    assert!(found[0].1.contains("did you mean `process`"), "{found:?}");
    // No near miss: the subject's activity types, or the outcomes.
    let found = unknown_values(r#"activity_type:"dns-query""#, Profile::Rule);
    assert!(
        found[0]
            .1
            .contains("the `dns` activity types are `dns-request`, `dns-response`, `dns-traffic`"),
        "{found:?}"
    );
    // The subject is named as the catalogue spells it, whatever the query's case.
    let found = unknown_values(r#"activity_type:"DNS-query""#, Profile::Rule);
    assert!(found[0].1.contains("the `dns` activity types"), "{found:?}");
    let found = unknown_values(r#"activity_type:"user-frobnicate""#, Profile::Rule);
    assert!(found[0].1.contains(" and 30 more"), "{found:?}");
    let found = unknown_values(r#"outcome:"failure""#, Profile::Rule);
    assert!(
        found[0].1.contains("the outcomes are `fail`, `success`"),
        "{found:?}"
    );
    // A subject written as an activity type, and the reverse.
    let found = unknown_values(r#"activity_type:"DNS""#, Profile::Rule);
    assert!(
        found[0]
            .1
            .contains("`dns` is a subject: write `subject:\"dns\"`, or one of its activity types"),
        "{found:?}"
    );
    assert!(found[0].1.contains("`dns-request`"), "{found:?}");
    let found = unknown_values(r#"subject:"process-create""#, Profile::Rule);
    assert!(
        found[0].1.contains(
            "`process-create` is an activity type of the subject `process`: write \
             `activity_type:\"process-create\"`, or `subject:\"process\"`"
        ),
        "{found:?}"
    );
    let found = unknown_values(r#"subject:"web""#, Profile::Rule);
    assert!(
        found[0].1.ends_with("a tenant's parsers may still emit it"),
        "{found:?}"
    );
}

#[test]
fn unknown_values_in_every_value_form() {
    for (query, profile, values) in [
        (
            r#"activity_type="dns-query""#,
            Profile::Rule,
            &["\"dns-query\""][..],
        ),
        (
            r#"activity_type == 'dns-query'"#,
            Profile::Rule,
            &["'dns-query'"],
        ),
        (
            r#"NOT activity_type:"dns-query""#,
            Profile::Rule,
            &["\"dns-query\""],
        ),
        (
            r#"activity_type != "dns-query""#,
            Profile::Rule,
            &["\"dns-query\""],
        ),
        (r#"activity_type:dns-query"#, Profile::Rule, &["dns-query"]),
        (r#"outcome:true"#, Profile::Rule, &["true"]),
        (
            r#"activity_type:("process-create", "dns-query", registry-write)"#,
            Profile::Rule,
            &["\"dns-query\"", "registry-write"],
        ),
        (
            r#"subject:"web" OR SUBJECT:"web""#,
            Profile::Rule,
            &["\"web\"", "\"web\""],
        ),
        (
            r#"SELECT user WHERE activity_type:"dns-query""#,
            Profile::Search,
            &["\"dns-query\""],
        ),
        (
            r#"vendor:"a" | FOREACH host [ SELECT user WHERE host: @host AND activity_type:"network-connection" ]"#,
            Profile::Search,
            &["\"network-connection\""],
        ),
    ] {
        let found: Vec<String> = unknown_values(query, profile)
            .into_iter()
            .map(|(v, _)| v)
            .collect();
        assert_eq!(found, values, "{query}");
    }
}

#[test]
fn known_and_unchecked_values_are_silent() {
    for (query, profile) in [
        // Known, in any case.
        (
            r#"Activity_Type:"PROCESS-CREATE" AND subject:"Process""#,
            Profile::Rule,
        ),
        (r#"outcome:("Success", "FAIL")"#, Profile::Rule),
        (
            r#"activity_type:"network-session" AND outcome:"fail""#,
            Profile::Rule,
        ),
        // Wildcards, patterns, slashes, null and empty values.
        (
            r#"activity_type:"process-*" AND subject:"proc?ss""#,
            Profile::Rule,
        ),
        (
            r#"activity_type:WLD("network-*") AND subject:RGXi("^proc")"#,
            Profile::Rule,
        ),
        (r#"activity_type:"/process-.*/""#, Profile::Rule),
        (
            r#"activity_type:null AND NOT outcome:"null" AND subject:"""#,
            Profile::Rule,
        ),
        // A context table, a FOREACH value, a number, a comparison.
        (r#"activity_type IN "Watched Activities""#, Profile::Rule),
        (
            r#"vendor:"a" | FOREACH activity_type [ SELECT user WHERE activity_type: @activity_type ]"#,
            Profile::Search,
        ),
        (r#"outcome:1 AND subject > 2"#, Profile::Rule),
        // Other fields take any value.
        (r#"activity:"frobnicate" AND vendor:"web""#, Profile::Rule),
        // An `AS` name defined earlier is not the CIM field.
        (
            r#"SELECT user AS outcome WHERE vendor:"a" | SELECT outcome WHERE outcome:"many""#,
            Profile::Search,
        ),
    ] {
        let found = unknown_values(query, profile);
        assert!(found.is_empty(), "{query}: {found:?}");
    }
}

#[test]
fn foreign_functions_name_the_exabeam_form() {
    for (query, form) in [
        (r#"cmd: contains("-enc")"#, "WLD(\"*x*\")"),
        (r#"cmd: startswith("ps")"#, "RGX(\"^x\")"),
        (r#"cmd: endswith("ps")"#, "RGX(\"x$\")"),
        (r#"src_ip: cidr("10.0.0.0/8")"#, "[a.b.c.d/n]"),
        ("src_ip: exists()", "NOT field:null"),
    ] {
        let r = analyze_with(query, &Context::RULE);
        let d = r
            .diagnostics
            .iter()
            .find(|d| d.code == codes::EXABEAM_UNKNOWN_FUNCTION)
            .unwrap_or_else(|| panic!("{query}: {:?}", r.diagnostics));
        assert!(d.message.contains(form), "{query}: {}", d.message);
    }
    let r = analyze_with(r#"user != "SYSTEM""#, &Context::RULE);
    assert!(r.diagnostics[0].message.contains("NOT user:value"));
}

/// What the grammar of exabeam-1.0 refuses and the parser took (#5217).
#[test]
fn a_query_the_grammar_refuses_is_an_error() {
    for query in [
        "a: AND b:\"c\"",
        "OR:\"x\"",
        "a AND OR(b)",
        "a:AND(b)",
        "a:to",
        "a:(b, in)",
        "WHERE a:\"b\" AND LIMIT 5",
        "WHERE a:\"b\" OR select c",
        "WHERE SELECT a",
        "SELECT a AS b.c",
        "SELECT a AS b-c",
        "SELECT a AS bé",
        "SELECT a AS GROUP-BY",
        "FROM a.b c:\"d\"",
        "a:RGX(\"x\",)",
        "SELECT RGX_EXTRACT(a \"x\")",
        "SELECT RGX_EXTRACT(a, \"x\",)",
        "SELECT a | FOREACH a [FOREACH b [SELECT c]]",
        "SELECT a | FOREACH a [WHERE b:@]",
        "SELECT a | FOREACH a [WHERE b:@1]",
        "SELECT a | FOREACH a [WHERE b:@and]",
        "time: AND a:\"b\"",
        "count:[1 TOx 5]",
        "SELECT NOT",
        "SELECT a, and",
        "SELECT COUNT(or)",
        "SELECT a GROUP-BY not",
        "WHERE a: LIMIT 5",
        "WHERE a: SELECT b",
        "WHERE a:\"b\" limit:\"5\"",
        "a:\"x\0y\"",
    ] {
        let found = codes_of(query, Profile::Search);
        assert!(
            found.contains(&codes::EXABEAM_PARSE_ERROR),
            "{query}: {found:?}"
        );
    }
    for query in [
        "SELECT RGX_EXTRACT(\"x\", user)",
        "SELECT RGX_EXTRACT(\"x\", \"y\")",
    ] {
        assert_eq!(
            codes_of(query, Profile::Search),
            [codes::EXABEAM_FUNCTION_ARITY],
            "{query}"
        );
    }
    assert_eq!(
        codes_of("src_ip:[10.0.0.0/008]", Profile::Search),
        [codes::EXABEAM_RANGE]
    );
    // A string that does not end hides the pipe after it.
    assert_eq!(
        codes_of("user:\"x\0\" | b", Profile::Rule),
        [codes::EXABEAM_PARSE_ERROR]
    );
    for query in ["*\"x\"", "*| SELECT user"] {
        assert!(
            codes_of(query, Profile::Search).contains(&codes::EXABEAM_BARE_WILDCARD),
            "{query}"
        );
    }
}

/// What the grammar accepts and the parser refused (#5217), and its neighbours.
#[test]
fn a_query_the_grammar_accepts_is_no_error() {
    for query in [
        "from-host:\"x\"",
        "limit-of:\"x\" AND group-by-x:\"y\"",
        "web in-reply:\"x\"",
        "WHERE a:\"b\" AND limit:\"5\"",
        "to:\"joe\" AND in:\"x\"",
        "WHERE (web OR limit)",
        "a IN \"b\" . \"c\"",
        "count:[-10 TO-5]",
        "SELECT from",
        "known as speedlimit zone",
        "SELECT a | FOREACH a [WHERE b < @a AND c:(@a, @a.b)]",
    ] {
        let found: Vec<&str> = codes_of(query, Profile::Search)
            .into_iter()
            .filter(|c| !crate::is_warning(c))
            .collect();
        assert!(found.is_empty(), "{query}: {found:?}");
    }
}

#[test]
fn deep_nesting_is_a_parse_error_not_a_crash() {
    let deep = format!("{}a:\"b\"{}", "(".repeat(5000), ")".repeat(5000));
    let found = codes_of(&deep, Profile::Rule);
    assert!(found.contains(&codes::EXABEAM_PARSE_ERROR), "{found:?}");
    let nots = format!("{}a:\"b\"", "NOT ".repeat(5000));
    assert!(codes_of(&nots, Profile::Rule).contains(&codes::EXABEAM_PARSE_ERROR));
    // FOREACH in a FOREACH's body, which overflowed the stack, is an error at the second.
    let foreach = format!("a:b | {}", "FOREACH a [".repeat(50_000));
    let found = codes_of(&foreach, Profile::Search);
    assert!(found.contains(&codes::EXABEAM_PARSE_ERROR), "{found:?}");
    assert!(!crate::analyze(&foreach).diagnostics.is_empty());
    // A long flat query is fine.
    let wide = vec![r#"process_name:"a.exe""#; 3000].join(" OR ");
    assert!(codes_of(&wide, Profile::Rule).is_empty());
}

#[test]
fn ranges_never_split_a_character() {
    for query in [
        "é",
        "user:\"é",
        "日本 AND",
        "src_ip:[😀 TO 1]",
        "a:RGX(\"\\😀\")",
        "(((",
        "user != é",
    ] {
        for profile in [Profile::Rule, Profile::Search] {
            let r = analyze_with(query, &Context { profile });
            for d in &r.diagnostics {
                assert!(
                    (d.range.start.line, d.range.start.character)
                        <= (d.range.end.line, d.range.end.character),
                    "{query}: {d:?}"
                );
            }
            for f in check(query, profile).findings {
                assert!(
                    query.is_char_boundary(f.start.min(query.len())),
                    "{query}: {f:?}"
                );
                assert!(
                    query.is_char_boundary(f.end.min(query.len())),
                    "{query}: {f:?}"
                );
            }
        }
    }
}

#[test]
fn highlighting_uses_the_spec_captures() {
    let spec = HighlightSpec::load().unwrap();
    let text = r#"user IN "Admins"."Name" AND src_ip:[10.0.0.0/8] AND a:RGXi("x") AND parsed:true AND dest_port:null AND user != "x" | SELECT COUNT(*) AS n"#;
    let caps: Vec<(String, String)> = highlight(&spec, text)
        .into_iter()
        .map(|t| {
            (
                text.get(t.span.start..t.span.end).unwrap().to_string(),
                t.capture,
            )
        })
        .collect();
    for (token, capture) in [
        ("user", "property"),
        ("IN", "keyword"),
        ("\"Admins\"", "type"),
        (".", "punctuation.delimiter"),
        ("10.0.0.0/8", "constant"),
        ("RGXi", "function.builtin"),
        ("true", "boolean"),
        ("null", "constant"),
        ("!=", "error"),
        ("|", "operator.pipe"),
        ("COUNT", "function.builtin"),
        ("*", "operator"),
        ("n", "variable"),
    ] {
        assert!(
            caps.contains(&(token.to_string(), capture.to_string())),
            "{token} {capture}: {caps:?}"
        );
    }
}

#[test]
fn hover_and_completion_from_the_catalogue() {
    let h = hover(r#"src_ip:"10.0.0.1""#, 2).unwrap();
    assert!(h.contains("ipv4/ipv6"), "{h}");
    let h = hover(r#"activity_type:"process-create""#, 18).unwrap();
    assert!(h.contains("process"), "{h}");
    let h = hover(r#"subject:"process""#, 10).unwrap();
    assert!(h.contains("`subject`"), "{h}");
    let h = hover(r#"a:RGXi("x")"#, 3).unwrap();
    assert!(h.contains("case-insensitively"), "{h}");
    let h = hover(r#"a:"x" AND b:"y""#, 7).unwrap();
    assert!(h.starts_with("`AND`"), "{h}");
    let h = hover(r#"approxLogTime:[1 TO *]"#, 3).unwrap();
    assert!(h.contains("platform field"), "{h}");
    assert!(hover(r#"c_my_field:"x""#, 3).unwrap().contains("custom"));
    assert!(
        hover("src_host: @dest_host", 13)
            .unwrap()
            .contains("dest_host")
    );

    let items = completions(r#"activity_type:""#, 15);
    assert!(items.iter().any(|i| i.label == "process-create"));
    let items = completions("outcome:", 8);
    assert_eq!(
        items.iter().map(|i| i.label.as_str()).collect::<Vec<_>>(),
        ["fail", "success"]
    );
    let items = completions("subject:", 8);
    assert_eq!(items.first().map(|i| i.label.as_str()), Some("ai_agent"));
    let items = completions("src", 3);
    assert!(items.iter().any(|i| i.label == "src_ip"));
    assert!(items.iter().any(|i| i.label == "RGXi"));
    assert!(items.iter().any(|i| i.label == "GROUP-BY"));
}

#[test]
fn every_language_code_is_described_and_classified() {
    for code in check::LANGUAGE_CODES {
        assert!(codes::describe(code).is_some(), "{code}");
    }
    assert_eq!(
        WARNINGS
            .iter()
            .filter(|w| check::LANGUAGE_CODES.contains(w))
            .count(),
        WARNINGS.len()
    );
}

#[test]
fn an_offset_inside_a_character_is_answered_empty() {
    // A cursor inside a decoded escape (`\u00e9` in a double-quoted Tide
    // query) can reach the engine as the second byte of `\u{e9}`.
    let src = r#"user:"é" AND src_ip:"10.0.0.1""#;
    let inside = src.find('\u{e9}').unwrap() + 1;
    assert!(completions(src, inside).is_empty());
    assert_eq!(hover(src, inside), None);
}

/// Queries with multi-byte text in every place the checker cuts: words,
/// fields, strings, operators, ranges, functions, statements and the
/// advanced form's clauses. The spans it cuts are checked in debug builds
/// (`check::span`), and every finding and token is a span of the query.
#[test]
fn multi_byte_text_is_read_whole_everywhere() {
    let queries = [
        r#"user:"é😀" AND c-é😀 in ("x") OR é😀 NOT ip:[10.0.0.0/8 ] AND n:[1 TO é😀]"#,
        r#"time:é😀 AND time:"2024-01-02T03:04:05.6é" AND time > 2024-01-02T03:04:05.678+01:00"#,
        r#"a:RGXi("é😀", "😀") AND b:é😀("x") AND c>=é AND d:<=😀 AND e:>é AND f==😀"#,
        r#"WHERE vendor:"é😀" AS é😀 | SELECT é😀, count(é) AS n GROUP-BY é😀 ORDER-BY n LIMIT 5"#,
        r#"vendor:"x" as t é😀 limit 3 AND 😀 limit é"#,
        r#"FOREACH x IN (SELECT é😀 GROUP-BY é😀) | ORDER-BY é limité 😀"#,
        "é😀 \"unterminated é",
    ];
    for query in queries {
        for profile in [Profile::Rule, Profile::Search] {
            let checked = check(query, profile);
            for f in &checked.findings {
                assert!(query.get(f.start..f.end).is_some(), "{query}: {f:?}");
            }
            for t in &checked.tokens {
                assert!(query.get(t.start..t.end).is_some(), "{query}: {t:?}");
            }
        }
        for (offset, _) in query.char_indices().chain([(query.len(), ' ')]) {
            let _ = hover(query, offset);
            let _ = completions(query, offset);
        }
    }
    // A value's field is the run of word characters before its `:`.
    let query = r#"é activity_type:"process-create""#;
    assert!(hover(query, query.find("process").unwrap() + 2).is_some());
    assert_eq!(hover("é😀 x", 2), None);
}

/// One parse per analysis, one walk of it (#1612, ADR 0014 §5a): the checks,
/// the highlight and a second request on the same text share the parse, and
/// the walk visits each element of the tree once.
#[test]
fn one_parse_and_one_walk_per_analysis() {
    for text in [
        r#"vendor:"Microsoft" AND (a:1 OR b IN "T"."C") NOT c:RGX("x") time:[1 TO 5}"#,
        "SELECT count(*) AS n, user WHERE a:b GROUP-BY user | FOREACH user [c:@user] LIMIT 2",
        "a AND (b OR c:(\"x\", 1)",
        "/admin",
        "",
    ] {
        let fresh = format!("{text} ");
        let (parses, visits) = (crate::parser::parses(), crate::check::visits());
        let result = analyze_with(&fresh, &Context::RULE);
        assert_eq!(crate::parser::parses() - parses, 1, "{fresh:?}");
        let elements = crate::parser::parse_memo(&fresh)
            .root
            .descendants_with_tokens()
            .count();
        assert_eq!(crate::check::visits() - visits, elements, "{fresh:?}");
        let _ = analyze_with(&fresh, &Context::SEARCH);
        let _ = check(&fresh, Profile::Search);
        assert_eq!(
            crate::parser::parses() - parses,
            1,
            "{fresh:?}: the memo serves the rest"
        );
        let _ = result;
    }
}
