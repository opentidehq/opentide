//! Unit tests of the grammar and the checks: every code of RFC §6.7 with its example, the
//! constructs of §6.6, the precedence, and the single walk's work count.

use crate::check::{self, Profile};
use crate::{Context, analyze_with, findings, parser, syntax::SyntaxKind as K};
use opentide_core::{Severity, codes};

/// The codes of `source` under `profile`, in order.
fn codes_of(source: &str, profile: Profile) -> Vec<&'static str> {
    findings(source, profile)
        .into_iter()
        .map(|f| f.code)
        .collect()
}

fn search(source: &str) -> Vec<&'static str> {
    codes_of(source, Profile::Search)
}

fn rule(source: &str) -> Vec<&'static str> {
    codes_of(source, Profile::Rule)
}

/// The tree of `source` as nested kinds, trivia left out: `(OR_EXPR TERM (AND_EXPR TERM TERM))`.
fn shape(source: &str) -> String {
    fn node(n: &crate::SyntaxNode, out: &mut String) {
        let children: Vec<_> = n.children().collect();
        if children.is_empty() {
            out.push_str(&format!("{:?}", n.kind()));
            return;
        }
        out.push_str(&format!("({:?}", n.kind()));
        for c in children {
            out.push(' ');
            node(&c, out);
        }
        out.push(')');
    }
    let (root, parse) = parser::parse(source);
    assert!(parse.errors.is_empty(), "{source}: {:?}", parse.errors);
    let mut out = String::new();
    node(&root, &mut out);
    out
}

fn parses(source: &str) -> bool {
    crate::parses(source)
}

// ---- Grammar -------------------------------------------------------------------------------

#[test]
fn the_tree_is_lossless() {
    for source in [
        "",
        "  ",
        "a OR b c",
        "service:(web OR api",
        "@x:[1 TO",
        "\"unclosed",
        "CIDR(@ip, fc00::/7) -@a:* NOT(b)",
        "a\\",
        "\u{feff}a",
    ] {
        let (root, _) = parser::parse(source);
        assert_eq!(root.to_string(), source);
    }
}

#[test]
fn and_binds_tighter_than_or() {
    assert_eq!(
        shape("a OR b c"),
        "(QUERY (OR_EXPR TERM (AND_EXPR TERM TERM)))"
    );
    assert_eq!(
        shape("a b OR c"),
        "(QUERY (OR_EXPR (AND_EXPR TERM TERM) TERM))"
    );
    assert_eq!(
        shape("a AND b OR c AND d"),
        "(QUERY (OR_EXPR (AND_EXPR TERM TERM) (AND_EXPR TERM TERM)))"
    );
    assert_eq!(
        shape("env:(a OR b c)"),
        "(QUERY (FIELD_CLAUSE TAG_KEY (VALUE_GROUP (VALUE_OR_EXPR TERM (VALUE_AND_EXPR TERM TERM)))))"
    );
}

#[test]
fn chains_are_flat() {
    assert_eq!(shape("a b c d"), "(QUERY (AND_EXPR TERM TERM TERM TERM))");
    assert_eq!(shape("a OR b OR c"), "(QUERY (OR_EXPR TERM TERM TERM))");
}

#[test]
fn a_modifier_binds_tightest() {
    assert_eq!(shape("-a b"), "(QUERY (AND_EXPR (NOT_EXPR TERM) TERM))");
    assert_eq!(
        shape("NOT(CIDR(@ip, 10.0.0.0/8))"),
        "(QUERY (NOT_EXPR (GROUP (CIDR_CALL ATTRIBUTE CIDR_BLOCK))))"
    );
    assert_eq!(
        shape("+@a:1"),
        "(QUERY (NOT_EXPR (FIELD_CLAUSE ATTRIBUTE TERM)))"
    );
}

#[test]
fn fields_are_told_apart_by_their_first_character() {
    assert_eq!(
        shape("@evt.outcome:FAILURE"),
        "(QUERY (FIELD_CLAUSE ATTRIBUTE TERM))"
    );
    assert_eq!(
        shape("#duration_ms:>500"),
        "(QUERY (FIELD_CLAUSE CALCULATED_FIELD (COMPARISON TERM)))"
    );
    assert_eq!(shape("source:okta"), "(QUERY (FIELD_CLAUSE TAG_KEY TERM))");
    assert_eq!(
        shape("*:hello"),
        "(QUERY (FIELD_CLAUSE ALL_ATTRIBUTES TERM))"
    );
    assert_eq!(shape("*:*"), "(QUERY MATCH_ALL)");
    assert_eq!(
        shape("*:*abcd*"),
        "(QUERY (FIELD_CLAUSE ALL_ATTRIBUTES TERM))"
    );
    assert_eq!(
        shape(r#""service.status":disabled"#),
        "(QUERY (FIELD_CLAUSE QUOTED_FIELD TERM))"
    );
    assert_eq!(
        shape(r"@user.first\ name:x"),
        "(QUERY (FIELD_CLAUSE ATTRIBUTE TERM))"
    );
}

#[test]
fn values_take_comparisons_ranges_phrases_and_groups() {
    assert_eq!(
        shape("@d:>=100ms"),
        "(QUERY (FIELD_CLAUSE ATTRIBUTE (COMPARISON TERM)))"
    );
    assert_eq!(
        shape("@x:>-1"),
        "(QUERY (FIELD_CLAUSE ATTRIBUTE (COMPARISON TERM)))"
    );
    assert_eq!(
        shape("@code:[400 TO 499]"),
        "(QUERY (FIELD_CLAUSE ATTRIBUTE (RANGE RANGE_BOUND RANGE_BOUND)))"
    );
    assert_eq!(
        shape(r#"@a:"b c""#),
        "(QUERY (FIELD_CLAUSE ATTRIBUTE PHRASE))"
    );
    assert_eq!(
        shape("@code:(>=400 <500)"),
        "(QUERY (FIELD_CLAUSE ATTRIBUTE (VALUE_GROUP (VALUE_AND_EXPR (COMPARISON TERM) (COMPARISON TERM)))))"
    );
    assert_eq!(
        shape("@a:(-*)"),
        "(QUERY (FIELD_CLAUSE ATTRIBUTE (VALUE_GROUP (VALUE_NOT_EXPR TERM))))"
    );
    assert_eq!(shape("env: prod"), "(QUERY (FIELD_CLAUSE TAG_KEY TERM))");
    assert_eq!(
        shape("@data.message:+*"),
        "(QUERY (FIELD_CLAUSE ATTRIBUTE TERM))"
    );
    assert_eq!(
        shape(r#"tags:service\:"web-store""#),
        "(QUERY (FIELD_CLAUSE TAG_KEY TERM))"
    );
}

#[test]
fn numbers_are_read_where_they_are_a_whole_value() {
    let kinds = |s: &str| crate::debug_kinds(s).1;
    assert!(kinds("@d:>=100ms").contains(&"number".to_owned()));
    assert_eq!(
        kinds("@x:[1 TO 5]")
            .iter()
            .filter(|k| *k == "number")
            .count(),
        2
    );
    assert!(kinds("404").contains(&"number".to_owned()));
    assert!(!kinds("10.0.0.0/8").contains(&"number".to_owned()));
    assert!(!kinds("web-1").contains(&"number".to_owned()));
}

#[test]
fn what_does_not_parse() {
    for broken in [
        "service:(web OR api",
        "@user:",
        "@user: )",
        "--a",
        "NOT NOT a",
        "-NOT a",
        "a OR",
        "AND a",
        "()",
        "a)",
        "\"open",
        "@x:>",
        // The operand must touch the operator, and be no second operator.
        "@x:> 3",
        "@x:>>3",
        "@session.view.count :> 3",
        "rule:[A-Invalid",
        "a\\",
        "CIDR(@ip",
        "CIDR(@ip,)",
    ] {
        assert!(!parses(broken), "{broken:?} parses");
        let expected = if broken.contains('[') {
            codes::DATADOG_RANGE
        } else {
            codes::DATADOG_PARSE_ERROR
        };
        assert_eq!(search(broken), vec![expected], "{broken:?}");
    }
}

#[test]
fn a_query_that_does_not_parse_gets_its_first_error_only() {
    let result = analyze_with("@a:1 and @b:2 (", &Context::SEARCH);
    assert_eq!(result.diagnostics.len(), 1);
    assert_eq!(result.diagnostics[0].code, codes::DATADOG_PARSE_ERROR);
    assert!(
        !result.tokens.is_empty(),
        "the highlight survives the error"
    );
}

#[test]
fn a_range_fault_is_datadog_range() {
    assert_eq!(search("@x:[1 5]"), vec![codes::DATADOG_RANGE]);
    assert_eq!(search("models.litellm[.]cloud"), vec![codes::DATADOG_RANGE]);
}

#[test]
fn deep_nesting_is_one_error() {
    let deep = format!("{}a{}", "(".repeat(1_001), ")".repeat(1_001));
    let (_, parse) = parser::parse(&deep);
    assert_eq!(parse.errors.len(), 1);
    let ok = format!("{}a{}", "(".repeat(1_000), ")".repeat(1_000));
    assert!(parses(&ok));
}

// ---- The codes of §6.7 ---------------------------------------------------------------------

#[test]
fn unescaped_special() {
    assert_eq!(search("foo!bar"), vec![codes::DATADOG_UNESCAPED_SPECIAL]);
    assert_eq!(
        search("message:*!*"),
        vec![codes::DATADOG_UNESCAPED_SPECIAL]
    );
    assert_eq!(search("@x:-1"), vec![codes::DATADOG_UNESCAPED_SPECIAL]);
    assert!(search(r"@x:\-1").is_empty());
    assert!(search(r"foo\!bar").is_empty());
    assert!(search("@x:>-1").is_empty());
}

#[test]
fn regex() {
    assert_eq!(search("@msg:foo~2"), vec![codes::DATADOG_REGEX]);
    assert_eq!(search("a^2"), vec![codes::DATADOG_REGEX]);
    assert!(search(r"a\~2").is_empty());
}

#[test]
fn cidr() {
    assert!(search("CIDR(@network.client.ip, 10.0.0.0/8, fc00::/7)").is_empty());
    assert!(search("CIDR(@ip,13.0.0.0/8)").is_empty());
    // An escaped space is no gap: the attribute is one name, as in `@net\ ip:x` (#5019).
    assert!(search(r"CIDR(@net\ ip, 10.0.0.0/8)").is_empty());
    assert!(search(r"@net\ ip:x").is_empty());
    // After a colon and a space it is the next clause, as a field is, and the field has no value.
    for src in ["@a: CIDR(@ip, 10.0.0.0/8)", "@a: @ip:x"] {
        assert_eq!(search(src), vec![codes::DATADOG_PARSE_ERROR], "{src}");
    }
    assert!(search("@a: CIDR").is_empty());
    assert_eq!(
        search("CIDR(network.client.ip, 10.0.0.0/8)"),
        vec![codes::DATADOG_CIDR]
    );
    assert_eq!(search("CIDR(@ip, 10.0.0.300)"), vec![codes::DATADOG_CIDR]);
    assert_eq!(search("CIDR(@ip, 10.0.0.0/33)"), vec![codes::DATADOG_CIDR]);
    assert_eq!(search("CIDR(@ip, fc00::/129)"), vec![codes::DATADOG_CIDR]);
    assert_eq!(search("CIDR(@ip)"), vec![codes::DATADOG_CIDR]);
    assert!(check::is_cidr_block("10.0.0.1"));
}

#[test]
fn range() {
    assert!(search("@x:[1 TO 5]").is_empty());
    assert!(search("@x:{1 TO 5}").is_empty());
    assert!(rule("@x:[* TO 5]").is_empty());
    assert!(search("@t:[2024-01-01T00:00:00 TO now]").is_empty());
    assert_eq!(search("@x:[1 to 5]"), vec![codes::DATADOG_RANGE]);
    let mixed = findings("@x:[1 TO 5}", Profile::Search);
    assert_eq!(mixed.len(), 1);
    assert_eq!(mixed[0].code, codes::DATADOG_RANGE);
    assert_eq!(mixed[0].severity, Severity::Warning);
    let lower = findings("@x:[1 to 5]", Profile::Search);
    assert_eq!(lower[0].severity, Severity::Error);
}

#[test]
fn mixed_boolean() {
    assert_eq!(
        search("service:x status:error OR warning"),
        vec![codes::DATADOG_MIXED_BOOLEAN]
    );
    assert_eq!(search("a OR b AND c"), vec![codes::DATADOG_MIXED_BOOLEAN]);
    assert_eq!(
        search("@SourceFileName:(*.exe OR *.rar *.7z OR *.tar)"),
        vec![codes::DATADOG_MIXED_BOOLEAN]
    );
    assert!(search("(a b) OR c").is_empty());
    assert!(search("a OR b OR c").is_empty());
    assert!(search("a b c").is_empty());
    // The precedence is settled (#3417): the message states it, with no caveat.
    let message = &findings("a OR b c", Profile::Search)[0].message;
    assert!(
        message.contains("`b c`")
            && message.contains("binds tighter than OR")
            && !message.contains("unverified"),
        "{message}"
    );
}

/// The findings of `code` in a Logs Search: where each is, and what it names.
fn placed(source: &str, code: &str) -> Vec<(usize, usize, String)> {
    findings(source, Profile::Search)
        .into_iter()
        .filter(|f| f.code == code)
        .map(|f| {
            let named = f.message.split('`').nth(1).unwrap_or_default().to_owned();
            (f.span.start, f.span.end, named)
        })
        .collect()
}

/// #5198: a lower-case operator is one between two operands that are not free text, one whole
/// word, and the finding is on that word whatever the spaces around it.
#[test]
fn a_lowercase_operator_is_a_whole_word_between_two_fields() {
    let at = |source| placed(source, codes::DATADOG_LOWERCASE_OPERATOR);
    assert_eq!(at("@a:1  and  @b:2"), [(6, 9, "and".to_owned())]);
    assert_eq!(at("@a:1 And @b:2"), [(5, 8, "And".to_owned())]);
    for free in [
        "@a:1 and \"p\"",
        "@a:1 and b",
        "a and @b:2",
        "and @b:2",
        "@a:1 and",
        "@a:1 and* @b:2",
        "@a:1 and and @b:2",
        "@a:1 AND @b:2",
    ] {
        assert_eq!(at(free), [], "{free}");
    }
    // #5399: `not` takes one operand, so it may also start the clauses.
    assert_eq!(at("not @a:1"), [(0, 3, "not".to_owned())]);
    assert_eq!(at("Not @a:1 @b:2"), [(0, 3, "Not".to_owned())]);
    assert_eq!(at("@a:1 AND not @b:2"), [(9, 12, "not".to_owned())]);
    assert_eq!(at("@a:1 OR not @b:2"), [(8, 11, "not".to_owned())]);
    assert_eq!(at("(not @a:1)"), [(1, 4, "not".to_owned())]);
    for free in [
        "not",
        "not b",
        "not \"p\"",
        "NOT @a:1",
        "b not @a:1",
        "or @a:1",
    ] {
        assert_eq!(at(free), [], "{free}");
    }
    // In a value group every operand is a word: one of them is enough.
    assert_eq!(at("@a:(x  or y)"), [(7, 9, "or".to_owned())]);
}

/// #5198: the finding is on the word that holds the operator, not on the term's first.
#[test]
fn a_glued_operator_is_placed_on_its_word() {
    let at = |source| placed(source, codes::DATADOG_SYMBOL_OPERATOR);
    let found = findings("c*a&&b", Profile::Search);
    let glued: Vec<_> = found
        .iter()
        .filter(|f| f.code == codes::DATADOG_SYMBOL_OPERATOR)
        .collect();
    assert_eq!(glued.len(), 1);
    assert_eq!((glued[0].span.start, glued[0].span.end), (2, 6));
    assert!(
        glued[0].message.contains("(`a&&b`)"),
        "{}",
        glued[0].message
    );
    assert_eq!(at("a&b|c"), []);
}

#[test]
fn lowercase_operator() {
    assert_eq!(
        search("@a:1 and @b:2"),
        vec![codes::DATADOG_LOWERCASE_OPERATOR]
    );
    assert_eq!(
        search("@t:(k OR n or E)"),
        vec![
            codes::DATADOG_MIXED_BOOLEAN,
            codes::DATADOG_LOWERCASE_OPERATOR
        ]
    );
    // Between free-text words it is just a word.
    assert!(search("not enough attributes").is_empty());
    assert!(search(r#"@p:("Anti-Spam and Email Security" OR IPS)"#).is_empty());
}

#[test]
fn curly_quote() {
    assert_eq!(
        search("@evt.name:“Console Login”"),
        vec![codes::DATADOG_CURLY_QUOTE]
    );
    assert_eq!(search("“hello world”"), vec![codes::DATADOG_CURLY_QUOTE]);
}

#[test]
fn wildcard_in_phrase() {
    assert_eq!(
        search(r#""*mimikatz*""#),
        vec![codes::DATADOG_WILDCARD_IN_PHRASE]
    );
    // A `*` in quotes matches the literal `*` (#1918): the message says it never matches.
    let message = &findings(r#"@cmd:"*New-Object*""#, Profile::Rule)[0].message;
    assert!(message.contains("never matches"), "{message}");
    assert_eq!(
        search(r#"@a:"a?b""#),
        vec![codes::DATADOG_WILDCARD_IN_PHRASE]
    );
    assert!(search(r#"@db.statement:"SELECT *""#).is_empty());
    assert!(search(r#"@redis.severity: "*""#).is_empty());
}

#[test]
fn unescaped_colon() {
    assert_eq!(
        search("@usr.id:system:serviceaccount:x"),
        vec![codes::DATADOG_UNESCAPED_COLON]
    );
    // Both APIs refuse it (#3412): an error in both profiles, which says how to escape it.
    for profile in [Profile::Rule, Profile::Search] {
        for query in ["@url:http://example.com:8080/x", "@msg2:a:b"] {
            let found = findings(query, profile);
            assert_eq!(found.len(), 1, "{query}: {found:?}");
            assert_eq!(found[0].code, codes::DATADOG_UNESCAPED_COLON);
            assert_eq!(found[0].severity, Severity::Error, "{query}");
            assert!(found[0].message.contains(r"`\:`"), "{}", found[0].message);
        }
    }
    assert!(search(r"@url:http\://example.com\:8080/x").is_empty());
    assert!(search(r"@my_attribute:hello\:world").is_empty());
    // A tag's value is no exception: the log docs escape it (`tags:(env\:prod OR env\:test)`).
    assert_eq!(
        search("tags:env:prod"),
        vec![codes::DATADOG_UNESCAPED_COLON]
    );
    assert!(search(r"tags:(env\:prod OR env\:test)").is_empty());
}

#[test]
fn symbol_operator() {
    assert_eq!(search("a && b"), vec![codes::DATADOG_SYMBOL_OPERATOR]);
    assert_eq!(search("a || b"), vec![codes::DATADOG_SYMBOL_OPERATOR]);
    assert_eq!(
        shape("a && b || c"),
        "(QUERY (OR_EXPR (AND_EXPR TERM TERM) TERM))"
    );
    // Datadog reads them as operators (#1918): the message says so, and asks for the word.
    let message = &findings("a && b", Profile::Rule)[0].message;
    assert!(
        message.contains("read as an operator") && message.contains("`AND`"),
        "{message}"
    );
    let message = &findings("a || b", Profile::Rule)[0].message;
    assert!(message.contains("write `OR`"), "{message}");
    let message = &findings("!a", Profile::Rule)[0].message;
    assert!(message.contains("write `NOT` or `-`"), "{message}");
}

#[test]
fn detached_operator() {
    assert_eq!(
        search("- @login_type:k"),
        vec![codes::DATADOG_DETACHED_OPERATOR]
    );
    assert!(search("-@login_type:k").is_empty());
}

#[test]
fn full_text_and_calculated_fields_in_a_rule() {
    assert_eq!(rule("*:mimikatz"), vec![codes::DATADOG_FULL_TEXT_IN_RULE]);
    // Datadog refuses `*:` in a rule (#3412); Logs Search takes it.
    for query in ["*:alice", "*:8443"] {
        let found = findings(query, Profile::Rule);
        assert_eq!(found[0].severity, Severity::Error, "{query}");
        assert!(search(query).is_empty(), "{query}");
    }
    // A calculated field never matches in a rule: a warning that says so (#3417).
    let found = findings("#env:probe", Profile::Rule);
    assert_eq!(found[0].severity, Severity::Warning);
    assert!(
        found[0].message.contains("never matches"),
        "{}",
        found[0].message
    );
    assert!(search("*:mimikatz").is_empty());
    assert!(rule("*:*").is_empty());
    assert_eq!(
        rule("#duration_ms:>500"),
        vec![codes::DATADOG_CALCULATED_FIELD_IN_RULE]
    );
    assert!(search("#duration_ms:>500").is_empty());
}

#[test]
fn pipelines_only() {
    assert_eq!(
        search("_exists_:service"),
        vec![codes::DATADOG_PIPELINES_ONLY]
    );
    assert_eq!(
        search("_missing_:service"),
        vec![codes::DATADOG_PIPELINES_ONLY]
    );
    assert_eq!(
        search(r#""service.status":disabled"#),
        vec![codes::DATADOG_PIPELINES_ONLY]
    );
}

#[test]
fn unknown_attribute_is_a_hint() {
    let found = findings("evt.name:ConsoleLogin", Profile::Search);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].code, codes::DATADOG_UNKNOWN_ATTRIBUTE);
    assert_eq!(found[0].severity, Severity::Hint);
    assert!(search(r"evt\.name:x").is_empty());
    assert!(search("source:okta").is_empty());
}

/// The catalogs serve completion and hover, never a finding: an attribute no catalog lists is
/// usually one the log's own JSON or a team's pipeline sets (#1919).
#[test]
fn an_attribute_no_catalog_lists_is_not_reported() {
    for query in [
        "source:nginx @http.stauts_code:500",
        "source:adyen @notificationItems.NotificationRequestItem.success:false",
        "@made_up.thing:x",
    ] {
        assert!(search(query).is_empty(), "{query}: {:?}", search(query));
    }
}

#[test]
fn the_documented_examples_are_clean() {
    for clean in [
        "authentication",
        "\"hello world\"",
        "\"\"",
        "@evt.outcome:FAILURE",
        "source:okta",
        "service:web-api AND @http.status_code:[200 TO 299]",
        "@http.url:/api\\-v1/*",
        "waiting\\ un*",
        "web* a?b a**b",
        "-@level:Error -(a OR b) -\"x y\"",
        "@user_perms:(4 6)",
        "@attr:* -@attr:*",
        "NOT (status:debug)",
        "env:production NOT service:background-worker",
        "@network.ip.attributes.ip:2a02\\:1810*",
        "@http.status_code:[200 TO 299]-updated",
    ] {
        let found = search(clean);
        assert!(found.is_empty(), "{clean:?}: {found:?}");
    }
}

// ---- What a live organisation settles (#1918: #3411, #3412, #3417, #3418) ------------------

/// The errors of `source` under `profile`.
fn errors(source: &str, profile: Profile) -> Vec<&'static str> {
    findings(source, profile)
        .into_iter()
        .filter(|f| f.severity == Severity::Error)
        .map(|f| f.code)
        .collect()
}

/// `!` is NOT in rules and in Logs Search (`!@pa:y` matches the events without `pa:y`): a
/// modifier, as `-` and `NOT` are, with no error and no colon in a value (#3411).
#[test]
fn a_bang_is_not() {
    assert_eq!(
        shape("!@pa:y"),
        "(QUERY (NOT_EXPR (FIELD_CLAUSE ATTRIBUTE TERM)))"
    );
    assert_eq!(
        shape(r#"a !@evt.name:"Add unit""#),
        "(QUERY (AND_EXPR TERM (NOT_EXPR (FIELD_CLAUSE ATTRIBUTE PHRASE))))"
    );
    assert_eq!(
        shape("!(a OR b)"),
        "(QUERY (NOT_EXPR (GROUP (OR_EXPR TERM TERM))))"
    );
    assert_eq!(
        shape("@a:(!x y)"),
        "(QUERY (FIELD_CLAUSE ATTRIBUTE (VALUE_GROUP (VALUE_AND_EXPR (VALUE_NOT_EXPR TERM) TERM))))"
    );
    for profile in [Profile::Rule, Profile::Search] {
        for query in ["!@pa:y", r#"!@evt.name:"Add unit""#, "a !b", "@a:(!x)"] {
            assert_eq!(
                codes_of(query, profile),
                vec![codes::DATADOG_SYMBOL_OPERATOR],
                "{query}"
            );
            assert!(errors(query, profile).is_empty(), "{query}");
        }
    }
    let message = &findings("!@pa:y", Profile::Rule)[0].message;
    assert!(message.contains("`NOT` or `-`"), "{message}");
    // Modifiers still do not stack; `!` touches what it negates; a `!` inside a term is
    // still refused.
    for broken in ["!-a", "NOT !a", "!!a", "! @pa:y", "@a:(! x)", "a ! b"] {
        assert_eq!(search(broken), vec![codes::DATADOG_PARSE_ERROR], "{broken}");
    }
    let message = &findings("! @pa:y", Profile::Rule)[0].message;
    assert!(message.contains("a space after `!`"), "{message}");
    assert_eq!(search("foo!bar"), vec![codes::DATADOG_UNESCAPED_SPECIAL]);
    // Right after a colon, `!` is refused by both APIs: the message says where it goes.
    let found = findings("@a:!x", Profile::Search);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].code, codes::DATADOG_UNESCAPED_SPECIAL);
    assert!(found[0].message.contains("`!@a:x`"), "{}", found[0].message);
}

/// `<`, `<=`, `>` and `>=` inside a term are literal (`@q:*<script*` matches `a=<script>x`,
/// `@a:a<b` matches `a<b`); only at the start of a value are they a comparison (#3411).
#[test]
fn a_comparison_sign_inside_a_term_is_literal() {
    for query in [
        "@q:*<script*",
        "@q:(*<script* OR *%3cscript* OR *<iframe*)",
        "*>=x?",
        "@q:a<b*",
        "@q:a<b",
        "a<b>c",
        "@a:x>=y",
    ] {
        assert!(search(query).is_empty(), "{query}: {:?}", search(query));
        assert!(rule(query).is_empty(), "{query}: {:?}", rule(query));
    }
    // A `!` inside a term is NOT of what follows, so the term never matches its text: still
    // an error, whose message says so.
    assert_eq!(
        search("message:*!*"),
        vec![codes::DATADOG_UNESCAPED_SPECIAL]
    );
    let message = &findings("@a:foo!bar", Profile::Rule)[0].message;
    assert!(message.contains("never matches"), "{message}");
}

/// `@port>400` is taken by Datadog and never matches: an error with its own code, which says
/// so and writes the comparison with its colon (#3411).
#[test]
fn a_comparison_without_its_colon() {
    for (query, fix) in [
        ("@port>400", "`@port:>400`"),
        (
            "@scamalytics.risk_score>50",
            "`@scamalytics.risk_score:>50`",
        ),
        ("@d<=-1", "`@d:<=-1`"),
        ("status>=500", "`status:>=500`"),
    ] {
        for profile in [Profile::Rule, Profile::Search] {
            let found = findings(query, profile);
            assert_eq!(found.len(), 1, "{query}: {found:?}");
            assert_eq!(found[0].code, codes::DATADOG_COMPARISON_WITHOUT_COLON);
            assert_eq!(found[0].severity, Severity::Error);
            assert!(
                found[0].message.contains(fix) && found[0].message.contains("never matches"),
                "{}",
                found[0].message
            );
        }
    }
    // Not a field compared to a value: the character stays an unescaped special.
    // A comparison's value is not a field compared to a value either (`@a:>x>5`).
    for query in ["a<b>c", "x>y", "@a>", "@q>*x", "@a:>x>5", "@a:<@b>5"] {
        assert!(
            !codes_of(query, Profile::Rule).contains(&codes::DATADOG_COMPARISON_WITHOUT_COLON),
            "{query}"
        );
    }
    assert!(rule("@port:>400").is_empty());
}

/// `&&` or `||` touching a term: Datadog takes it (`a&&b` is AND between free-text words,
/// `@pa:y&&x` matches only `y&&x`, `a||b` is no OR), so a warning that says to put spaces
/// around it; where it leaves a field clause's colon in a value (`@pa:y&&@pb:y`), both APIs
/// refuse the query: one error, which says the same (#3412).
#[test]
fn an_operator_touching_a_term() {
    for profile in [Profile::Rule, Profile::Search] {
        for query in ["a&&b", "@pa:y&&x", "a||b", "a&& b", "a ||b", "x&&@pa:y"] {
            let found = findings(query, profile);
            assert_eq!(found.len(), 1, "{query}: {found:?}");
            assert_eq!(found[0].code, codes::DATADOG_SYMBOL_OPERATOR, "{query}");
            assert_eq!(found[0].severity, Severity::Warning);
            assert!(
                found[0].message.contains("put spaces around it"),
                "{}",
                found[0].message
            );
        }
        for query in ["@pa:y&&@pb:y", "@pa:y||@pb:y"] {
            let found = findings(query, profile);
            assert_eq!(found.len(), 1, "{query}: {found:?}");
            assert_eq!(found[0].code, codes::DATADOG_UNESCAPED_COLON, "{query}");
            assert_eq!(found[0].severity, Severity::Error);
            assert!(
                found[0].message.contains("put spaces around the operator"),
                "{}",
                found[0].message
            );
        }
    }
    assert!(search(r"a\&\&b").is_empty());
    assert!(search(r#""a&&b""#).is_empty());
}

/// In a value group, `key:value` names another field: Datadog refuses it (`illegal field
/// re-specification`) but under `tags`, where it is a tag (`tags:(env:prod)` matches the tag).
#[test]
fn a_colon_in_a_value_group() {
    for clean in [
        "tags:(env:probe)",
        "tags:(security-group:sg-123 AND role:common-node)",
        "tags:(env:prod OR x:y) @a:b",
    ] {
        assert!(rule(clean).is_empty(), "{clean}: {:?}", rule(clean));
    }
    for query in [
        "@a:(b:c)",
        "source:(a:b)",
        "@a:(x y:z)",
        "tags:(a) @b:(c:d)",
    ] {
        let found = findings(query, Profile::Rule);
        assert_eq!(found.len(), 1, "{query}: {found:?}");
        assert_eq!(found[0].code, codes::DATADOG_UNESCAPED_COLON);
        assert_eq!(found[0].severity, Severity::Error);
        assert!(
            found[0].message.contains("re-specification"),
            "{}",
            found[0].message
        );
    }
    // Outside a group, a tag's value holds no colon either.
    assert_eq!(rule("tags:env:prod"), vec![codes::DATADOG_UNESCAPED_COLON]);
}

/// Logs Search refuses an open range bound (`incomplete range query`); a rule takes it
/// (#3418). The message writes the comparison to use instead.
#[test]
fn an_open_range_bound_is_refused_in_a_search_only() {
    for (query, fix) in [
        ("@port:[443 TO *]", "`>=443`"),
        ("@port:{443 TO *}", "`>443`"),
        ("@port:[* TO 5]", "`<=5`"),
        ("@port:{* TO 5}", "`<5`"),
        ("@port:[* TO *]", "`@attribute:*`"),
        ("@port:(>1 OR [443 TO *])", "`>=443`"),
    ] {
        let found = findings(query, Profile::Search);
        assert_eq!(found.len(), 1, "{query}: {found:?}");
        assert_eq!(found[0].code, codes::DATADOG_RANGE);
        assert_eq!(found[0].severity, Severity::Error);
        assert!(found[0].message.contains(fix), "{}", found[0].message);
        assert!(rule(query).is_empty(), "{query}: {:?}", rule(query));
    }
    assert!(search("@port:[443 TO 8443]").is_empty());
}

/// A comparison with a duration unit never matches in a rule (Log Explorer converts it): a
/// warning under profile `rule` only (#3417).
#[test]
fn a_duration_unit_in_a_rule() {
    for query in [
        "@duration:>1s",
        "@elapsed:>100ms",
        "@d:(>=5m <1h)",
        "@d:<-2days",
    ] {
        let found = findings(query, Profile::Rule);
        assert!(
            !found.is_empty()
                && found
                    .iter()
                    .all(|f| f.code == codes::DATADOG_DURATION_IN_RULE
                        && f.severity == Severity::Warning),
            "{query}: {found:?}"
        );
        assert!(search(query).is_empty(), "{query}");
    }
    assert_eq!(rule("@d:(>=5m <1h)").len(), 2);
    // A range with units never matches in a rule either; Logs Search converts them.
    assert_eq!(
        rule("@duration:[1s TO 5s]"),
        vec![codes::DATADOG_DURATION_IN_RULE]
    );
    assert!(search("@duration:[1s TO 5s]").is_empty());
    assert!(rule("@duration:[1 TO 5000000000]").is_empty());
    for clean in [
        "@duration:>1000000000",
        "@d:>=1E5",
        "@d:>1.5",
        "@v:1s",
        "@x:>abc",
    ] {
        assert!(rule(clean).is_empty(), "{clean}: {:?}", rule(clean));
    }
}

/// A CIDR block written as a value is compared as text and never matches an address in a
/// rule: a warning that names `CIDR()` (#3417).
#[test]
fn a_cidr_block_as_a_value_in_a_rule() {
    let found = findings("@network.client.ip:192.168.0.0/16", Profile::Rule);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].code, codes::DATADOG_CIDR_AS_VALUE);
    assert_eq!(found[0].severity, Severity::Warning);
    assert!(
        found[0]
            .message
            .contains("`CIDR(@network.client.ip, 192.168.0.0/16)`"),
        "{}",
        found[0].message
    );
    let found = findings("@ip:(10.0.0.0/8 OR 1.2.3.4)", Profile::Rule);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].message.contains("`CIDR(@attribute, 10.0.0.0/8)`"));
    // An IPv6 block's colons are escaped in a value: the block is what is compared.
    let found = findings(r"@ip:fc00\:\:/7", Profile::Rule);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(
        found[0].message.contains("`CIDR(@ip, fc00::/7)`"),
        "{found:?}"
    );
    // Unescaped, the colons are the error; a wildcard makes it a pattern, not a block.
    assert_eq!(rule("@ip:fc00::/7"), vec![codes::DATADOG_UNESCAPED_COLON]);
    assert!(rule("@ip:10.0.0.0/8*").is_empty());
    for clean in [
        "@ip:10.0.0.1",
        "@ip:10.1.*",
        "CIDR(@ip, 10.0.0.0/8)",
        "@path:/a/b",
        "@v:1/2",
    ] {
        assert!(rule(clean).is_empty(), "{clean}: {:?}", rule(clean));
    }
    assert!(search("@ip:10.0.0.0/8").is_empty());
}

/// A regular expression between slashes is searched as literal text (#3417); a path is not
/// one.
#[test]
fn a_regular_expression_between_slashes() {
    for query in ["@x:/ab+c/", r"@x:/\d$/", "@x:(/a|b/ OR c)", "@x:/a.*/"] {
        for profile in [Profile::Rule, Profile::Search] {
            assert_eq!(
                codes_of(query, profile),
                vec![codes::DATADOG_SLASH_REGEX],
                "{query}"
            );
        }
    }
    for clean in [
        "@path:/var/log/",
        "@path:/var/log/*",
        "@p:/",
        "@p://",
        "/a+b/",
    ] {
        assert!(rule(clean).is_empty(), "{clean}: {:?}", rule(clean));
    }
}

/// `@a:x OR y`: the bare word is free text, not a value of `@a` (#3417). One finding per OR.
#[test]
fn a_bare_word_after_or_and_a_field_clause() {
    for profile in [Profile::Rule, Profile::Search] {
        let found = findings("@evt.name:StopLogging OR DeleteTrail", profile);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].code, codes::DATADOG_OR_FREE_TEXT);
        assert_eq!(found[0].severity, Severity::Warning);
        assert!(
            found[0]
                .message
                .contains("`@evt.name:(StopLogging OR DeleteTrail)`"),
            "{}",
            found[0].message
        );
    }
    assert_eq!(
        search("source:x OR y OR z"),
        vec![codes::DATADOG_OR_FREE_TEXT]
    );
    assert_eq!(
        search(r#"@a:"x y" OR 42"#),
        vec![codes::DATADOG_OR_FREE_TEXT]
    );
    for clean in [
        "@a:x OR @b:y",
        "a OR b",
        "@a:x OR y*",
        "@a:x OR \"y\"",
        "@a:(x OR y)",
        "@a:(x OR y) OR z",
        "@a:[1 TO 2] OR z",
        "y OR @a:x",
    ] {
        assert!(search(clean).is_empty(), "{clean}: {:?}", search(clean));
    }
}

// ---- The single walk -----------------------------------------------------------------------

/// The walk visits each element of the tree once (ADR 0014 §5a): checks and highlight share it.
#[test]
fn one_walk_visits_each_element_once() {
    let source = "service:web (a OR b c) -@x:[1 TO 5] CIDR(@ip, 10.0.0.0/8) \"p\" @d:>=1ms";
    let (root, _) = parser::parse(source);
    let elements = root.descendants_with_tokens().count();
    let before = check::visits();
    let mut tokens = 0;
    check::walk(&root, source, Profile::Rule, |_, _| tokens += 1);
    assert_eq!(check::visits() - before, elements);
    assert!(tokens > 0);
    // `analyze_with` walks once too: the highlight is not a second walk.
    let before = check::visits();
    let result = analyze_with(source, &Context::RULE);
    assert_eq!(check::visits() - before, elements);
    assert!(!result.tokens.is_empty());
}

#[test]
fn the_highlight_has_the_captures_of_the_rfc() {
    let spec = opentide_highlight::HighlightSpec::shared().expect("spec");
    let source = "@evt.outcome:FAILURE source:x #d:>1 NOT a OR b @x:[1 TO 5] CIDR(@ip, 10.0.0.0/8) \"p\" w* \\:";
    let tokens = crate::highlight(spec, source);
    let capture_of = |text: &str| {
        let start = source.find(text).expect(text);
        tokens
            .iter()
            .find(|t| t.span.start == start)
            .map(|t| spec.legend[t.token_type as usize].clone())
    };
    assert_eq!(capture_of("@evt.outcome").as_deref(), Some("property"));
    assert_eq!(capture_of("source").as_deref(), Some("property"));
    assert_eq!(capture_of("#d").as_deref(), Some("variable"));
    assert_eq!(capture_of("NOT").as_deref(), Some("keyword"));
    assert_eq!(capture_of("OR").as_deref(), Some("keyword"));
    assert_eq!(capture_of("TO").as_deref(), Some("keyword"));
    assert_eq!(capture_of("CIDR").as_deref(), Some("function.builtin"));
    assert_eq!(capture_of("10.0.0.0").as_deref(), Some("constant"));
    assert_eq!(capture_of("\"p\"").as_deref(), Some("string"));
    assert_eq!(capture_of("[").as_deref(), Some("punctuation.bracket"));
    assert_eq!(capture_of(", 10").as_deref(), Some("punctuation.delimiter"));
    assert_eq!(capture_of("*").as_deref(), Some("operator"));
    assert_eq!(capture_of("\\:").as_deref(), Some("constant"));
    assert_eq!(capture_of(">1").as_deref(), Some("operator"));
    assert_eq!(capture_of("1 TO").as_deref(), Some("number"));
    assert_eq!(capture_of("FAILURE").as_deref(), Some("string"));
    assert_eq!(capture_of("w*").as_deref(), Some("string"));
    let _ = K::QUERY;
    // `-`, `+` and `!` are operators as modifiers only: a bound's sign is not one.
    let source = "!a -b @x:[-5 TO 5]";
    let tokens = crate::highlight(spec, source);
    let capture_at = |start: usize| {
        tokens
            .iter()
            .find(|t| t.span.start == start)
            .map(|t| spec.legend[t.token_type as usize].clone())
    };
    assert_eq!(capture_at(0).as_deref(), Some("operator"));
    assert_eq!(capture_at(3).as_deref(), Some("operator"));
    assert_ne!(capture_at(10).as_deref(), Some("operator"));
}

// ---- Regressions from the adversarial review -----------------------------------------------

/// A pair of curly quotes is one finding; a stray closing quote after it is another.
#[test]
fn curly_quotes_pair_up() {
    assert_eq!(search("“a” b”"), vec![codes::DATADOG_CURLY_QUOTE; 2]);
    assert_eq!(search("a” b”"), vec![codes::DATADOG_CURLY_QUOTE; 2]);
    assert_eq!(search("“a b”"), vec![codes::DATADOG_CURLY_QUOTE]);
}

/// After `: `, the next clause is not the field's value.
#[test]
fn a_space_after_the_colon_does_not_swallow_the_next_clause() {
    for broken in ["@a: @b:c", "@a: NOT b", "@a: OR b", "@a: AND b"] {
        assert_eq!(search(broken), vec![codes::DATADOG_PARSE_ERROR], "{broken}");
    }
    assert!(search("@a: b").is_empty());
    assert!(search("@a:NOT").is_empty());
}

#[test]
fn an_extra_token_in_a_range_is_named() {
    let found = findings("@a:[1 TO 5 6]", Profile::Search);
    assert_eq!(found[0].code, codes::DATADOG_RANGE);
    assert!(
        found[0].message.contains("two bounds"),
        "{}",
        found[0].message
    );
    let found = findings("@a:[1 TO 5", Profile::Search);
    assert!(
        found[0].message.contains("never closed"),
        "{}",
        found[0].message
    );
}

/// A message quotes a bounded excerpt, whatever the size of what it is about.
#[test]
fn messages_are_bounded() {
    for source in [
        format!("CIDR(@ip, {})", "1:".repeat(100_000)),
        format!("CIDR({}, 10.0.0.0/8)", "a".repeat(100_000)),
        format!("{}:x", "a.".repeat(100_000)),
        format!("{} OR b", "a ".repeat(100_000)),
    ] {
        for f in findings(&source, Profile::Search) {
            assert!(
                f.message.len() < 400,
                "{}: {} bytes",
                f.code,
                f.message.len()
            );
        }
    }
}

/// A byte-order mark after the start is a term's character, so what follows it touches it.
#[test]
fn a_bom_after_the_start_is_part_of_a_term() {
    assert_eq!(shape("\u{feff}a:b"), "(QUERY (FIELD_CLAUSE TAG_KEY TERM))");
    assert_eq!(shape("x\u{feff}:b"), "(QUERY (FIELD_CLAUSE TAG_KEY TERM))");
}

/// Queries with multi-byte text in every place the crate cuts: the token
/// before a touching piece, a finding's shortened text, the word being
/// completed. Each is read at every char offset.
#[test]
fn multi_byte_text_is_read_whole_everywhere() {
    let queries = [
        "@é😀:é😀* service:😀 -é😀:(é OR 😀) @é.😀:>5é \"é😀",
        "é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀é😀:(",
        "\u{feff}é @😀:[é TO 😀] #é😀 *:é😀",
    ];
    for query in queries {
        for profile in [Profile::Rule, Profile::Search] {
            for finding in findings(query, profile) {
                assert!(!finding.message.is_empty());
            }
        }
        for (offset, _) in query.char_indices().chain([(query.len(), ' ')]) {
            let _ = crate::completions(query, offset);
            let _ = crate::hover(query, offset);
            let _ = findings(query.get(..offset).unwrap(), Profile::Rule);
        }
    }
}

/// The token the parser stopped before is found without recursing once per tree level (rowan's
/// `token_at_offset` does): the nightly's macOS engine tests aborted on a 512 KiB-frame
/// nesting ladder past the limit, in that call. A tree 20,000 levels deep, built level by level
/// (no parse), on the browser module's 1 MB stack.
///
/// Built from the leaves up with `GreenNode::new`, not with a `GreenNodeBuilder`: the builder's
/// node cache rehashes its entries as it grows with rowan's recursive `node_hash`, one frame per
/// level of the entry's subtree, and that overflowed the 1 MB thread on the nightly's Windows
/// engine tests (#1749), before the call under test ran.
#[test]
fn the_token_at_an_offset_is_found_in_a_tree_of_any_depth() {
    const LEVELS: usize = 20_000;
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut green = rowan::GreenNode::new(
                K::GROUP.raw(),
                [
                    rowan::GreenToken::new(K::WORD.raw(), "é").into(),
                    rowan::GreenToken::new(K::WORD.raw(), "x").into(),
                ],
            );
            for _ in 1..LEVELS {
                green = rowan::GreenNode::new(K::GROUP.raw(), [green.into()]);
            }
            let root = crate::SyntaxNode::new_root(green);
            // A boundary between two tokens: the right one, as `right_biased` says.
            let at_boundary = crate::token_right_of(&root, rowan::TextSize::from(2));
            assert_eq!(at_boundary.map(|t| t.text().to_owned()), Some("x".into()));
            let inside = crate::token_right_of(&root, rowan::TextSize::from(1));
            assert_eq!(inside.map(|t| t.text().to_owned()), Some("é".into()));
            let past = crate::token_right_of(&root, rowan::TextSize::from(9));
            assert!(past.is_none());
            // Deep trees drop recursively in rowan: leak this one rather than test its drop.
            std::mem::forget(root);
        })
        .expect("a thread")
        .join()
        .expect("no stack overflow, no panic");
}
