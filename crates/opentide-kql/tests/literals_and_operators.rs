//! Typed scalar literals, legacy `contains` spellings, `externaldata`, tabular
//! function parameters, function calls as `union` legs, and the tabular
//! operators with their own syntax (opentidehq/language-server#125).

use opentide_core::{Diagnostic, Severity, codes};
use opentide_kql::{Dialect, Hir, analyze, columns, lower};

fn diagnostics(source: &str) -> Vec<Diagnostic> {
    analyze(source, Dialect::Sentinel).diagnostics
}

fn errors(source: &str) -> Vec<(String, String)> {
    diagnostics(source)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message))
        .collect()
}

fn assert_clean(source: &str) {
    let errors = errors(source);
    assert!(errors.is_empty(), "{source}\n{errors:?}");
}

fn assert_parse_error(source: &str) {
    assert!(
        diagnostics(source)
            .iter()
            .any(|d| d.code == codes::KQL_PARSE_ERROR),
        "{source} should not parse"
    );
}

#[test]
fn typed_scalar_literals_are_literals_not_calls() {
    for source in [
        "print x = datetime(2024-01-01)",
        "print x = datetime(2024-01-01 10:00:00)",
        "print x = datetime(2024-01-01T10:00:00Z)",
        "print x = date(2024-01-01)",
        "print x = timespan(1d), y = time(0s), z = timespan(0.12:34:56.7)",
        "print x = bool(true), y = int(1), z = long(-1), w = int64(2), v = int32(3)",
        "print x = real(1.5), y = double(0), z = decimal(1.5)",
        "print x = guid(00000000-0000-0000-0000-000000000000)",
        "print d = 1h | where d between (time(0s) .. 2h)",
        "print x = 1 | extend p = double(0), q = double(0)",
    ] {
        assert_clean(source);
        assert!(
            !diagnostics(source)
                .iter()
                .any(|d| d.code == codes::KQL_UNKNOWN_FUNCTION),
            "{source}"
        );
    }
}

#[test]
fn typed_null_literals_parse() {
    for ty in [
        "bool", "datetime", "decimal", "guid", "int", "long", "real", "double", "timespan",
    ] {
        assert_clean(&format!("print x = {ty}(null)"));
    }
}

#[test]
fn typed_literal_needs_its_closing_paren_on_the_line() {
    assert_parse_error("print x = datetime(2024-01-01");
    // Kusto's lexer scans a literal's value to the end of the line, and needs
    // the `(` right after the type name.
    assert_parse_error("print x = datetime(2024-01-01\n)");
    assert_parse_error("print x = datetime (2024-01-01)");
}

#[test]
fn names_that_start_like_a_type_stay_calls_and_columns() {
    assert_clean(
        "print x = 1 | extend t = todatetime(\"2024-01-01\"), d = datetime_diff(\"day\", now(), now()), i = toint(\"1\")",
    );
    assert_clean("print timeout = 1, dates = 2, interval = 3 | where timeout > 0 and dates > 0");
    // `range` is also an operator keyword; the function still parses.
    assert_clean("let r = range(1, 5, 1);\nprint r");
}

#[test]
fn range_is_still_a_column_name() {
    // `range` is a keyword Kusto lets stand as a name; only `range x from ...`
    // where a table may start is the operator.
    for source in [
        "print range = 1",
        "print x=1 | extend range = 1 | where range > 0",
        "print x=1 | summarize range = max(x) - min(x)",
        "print range = 1 | project range",
        "print r = range(1, 5, 1) | mv-expand r",
        "print x = 1 | make-series c = count() on x in range(1, 5, 1) by x",
    ] {
        assert_clean(source);
    }
}

#[test]
fn string_is_not_a_typed_literal() {
    // Kusto's lexer reads `type(...)` as a literal only for bool, date, datetime,
    // decimal, double, guid, int, int32, int64, long, real, time and timespan;
    // the string type has no null (docs/engine/kql/types.md).
    let tree = lower("print x = string(null)");
    assert!(matches!(tree, Hir::Query { .. }));
    assert!(
        diagnostics("print x = string(null)")
            .iter()
            .any(|d| d.code == codes::KQL_PARSE_ERROR)
    );
}

#[test]
fn legacy_contains_spellings_parse_and_suggest_the_current_name() {
    for (source, legacy, current) in [
        (
            "print h = \"Mozilla\" | where h containscs \"M\"",
            "containscs",
            "contains_cs",
        ),
        (
            "print h = \"Mozilla\" | where h notcontainscs \"x\"",
            "notcontainscs",
            "!contains_cs",
        ),
        (
            "print h = \"Mozilla\" | where h notcontains \"x\"",
            "notcontains",
            "!contains",
        ),
        // `like` is an old name of `contains`, without wildcards (#5347).
        ("print h = \"M\" | where h like \"M\"", "like", "contains"),
        (
            "print h = \"M\" | where h notlike \"M\"",
            "notlike",
            "!contains",
        ),
        (
            "print h = \"M\" | where h likecs \"M\"",
            "likecs",
            "contains_cs",
        ),
        (
            "print h = \"M\" | where h notlikecs \"M\"",
            "notlikecs",
            "!contains_cs",
        ),
    ] {
        assert_clean(source);
        let found = diagnostics(source)
            .into_iter()
            .find(|d| d.code == codes::KQL_DEPRECATED_OPERATOR)
            .unwrap_or_else(|| panic!("{source}: no {}", codes::KQL_DEPRECATED_OPERATOR));
        assert_eq!(found.severity, Severity::Warning);
        assert_eq!(found.suggestion.as_deref(), Some(current));
        assert!(found.message.contains(legacy), "{}", found.message);
    }
    assert!(
        !diagnostics("print h = \"M\" | where h contains_cs \"M\"")
            .iter()
            .any(|d| d.code == codes::KQL_DEPRECATED_OPERATOR)
    );
}

#[test]
fn bang_containscs_is_not_an_operator() {
    // Kusto's parser has `!contains_cs` and `notcontainscs`, not `!containscs`.
    assert_parse_error("print h = \"Mozilla\" | where h !containscs \"M\"");
}

#[test]
fn externaldata_is_a_tabular_expression() {
    for source in [
        "let a = externaldata(c:string, v:dynamic) [\"https://example.com/x.json\"] with(format=\"multijson\");\na",
        "externaldata(c:string) [@\"https://example.com/x.csv\"] with (format=\"csv\") | take 1",
        "externaldata(c:string) [\"https://example.com/a.csv\", \"https://example.com/b.csv\",] | take 1",
        "print x = \"a\" | where x !in ((externaldata(c:string) [@\"https://e/x.csv\"] with (format=\"csv\")))",
        "print x = \"a\" | where x in (externaldata(c:string) [@\"https://e/x.csv\"] with (format=\"csv\") | project c)",
        "let k = (externaldata(id:string, name:string)[@\"https://e/x.csv\"] with (format=\"csv\", ignoreFirstRecord=true)\n| project id);\nk",
    ] {
        assert_clean(source);
    }
}

#[test]
fn externaldata_needs_a_uri_list() {
    assert_parse_error("externaldata(c:string) with (format=\"csv\") | take 1");
    assert_parse_error("externaldata(c:string) | take 1");
}

#[test]
fn tabular_parameter_is_a_table_inside_the_body() {
    assert_clean("let f = (T:(x:string)) { T | where x == \"a\" };\nf(SigninLogs)");
    assert_clean("let f = (T:(*), n:long) { T | where n > 0 };\nf(SigninLogs, 1)");
    // Only inside its own body.
    // (A warning under the default `sentinel` profile, #111.)
    assert!(
        diagnostics("let f = (T:(x:string)) { T | where x == \"a\" };\nT | take 1")
            .iter()
            .any(|d| d.code == codes::KQL_UNKNOWN_TABLE && d.message.contains("'T'"))
    );
    // A scalar parameter is not a table.
    assert!(
        diagnostics("let f = (T:string) { T | take 1 };\nf(\"a\")")
            .iter()
            .any(|d| d.code == codes::KQL_UNKNOWN_TABLE)
    );
}

#[test]
fn union_legs_may_be_function_calls() {
    assert_clean("let g = (t:string) { print t };\nunion isfuzzy=true g(\"a\"), g(\"b\")");
    assert_clean(
        "let g = (T:(*)) { T | take 1 };\nunion g(SigninLogs), (SigninLogs | take 1), AuditLogs",
    );
}

#[test]
fn operators_with_their_own_syntax_parse() {
    for source in [
        "range x from 1 to 3 step 1",
        "range Day from ago(7d) to now() step 1d | take 1",
        "print x = 1, y = 2 | project-reorder y asc, x",
        "print x = 1, y = 2 | project-reorder y desc, x granny-asc",
        "SigninLogs | top-nested 3 of UserPrincipalName by count()",
        "SigninLogs | top-nested 3 of UserPrincipalName with others = \"other\" by c = count() desc, top-nested of AppDisplayName by count()",
        "SigninLogs | fork (take 1) (take 2)",
        "SigninLogs | fork a = (where ResultType == 0 | take 5) b = (count)",
        "SigninLogs | facet by UserPrincipalName",
        "SigninLogs | facet by UserPrincipalName, AppDisplayName with (where ResultType == 0 | take 5)",
        "SigninLogs | facet by UserPrincipalName with take 5",
        "SigninLogs | sample-distinct 1 of UserPrincipalName",
        "range x from 1 to 3 step 1 | scan with (step s: x == 1;)",
        "range x from 1 to 5 step 1 | scan declare (c: long = 0) with (step s1 output=last: true => c = x + s1.c; step s2 optional: x > 2;)",
        "range x from 1 to 5 step 1 | scan with_match_id=m order by x partition by x with (step s: x == 1;)",
        "SigninLogs | partition by UserPrincipalName (take 1)",
        "SigninLogs | partition hint.strategy=native by UserPrincipalName (top 1 by TimeGenerated desc)",
    ] {
        assert_clean(source);
    }
}

/// `project-reorder`, `project-away` and `project-keep` take column patterns
/// (opentidehq/language-server#148).
#[test]
fn column_patterns_parse_and_are_not_column_references() {
    for source in [
        "SigninLogs | project-reorder UserPrincipalName, IPAddress",
        "SigninLogs | project-reorder UserPrincipalName asc, IPAddress desc",
        "SigninLogs | project-reorder *, UserPrincipalName",
        "SigninLogs | project-reorder UserPrincipalName, *",
        "SigninLogs | project-reorder User*, IPAddress",
        "SigninLogs | project-reorder * asc",
        "SigninLogs | project-away User*",
        "SigninLogs | project-keep User*, IPAddress",
        "SigninLogs | project-away *Id, Nothing*Matches",
        "SigninLogs | project-keep User*Name",
        "ThreatIntelligenceIndicator | project-reorder *, Active, Tags, TrafficLightProtocolLevel, DomainName, Type",
        "print a = 1, b = 2 | project-reorder * desc | project-keep * | where a == 1",
    ] {
        assert_clean(source);
    }
    // Multiplication is still multiplication.
    assert_clean("print x = 2*3 | extend y = x*x");
}

#[test]
fn project_away_pattern_removes_matching_columns() {
    let found = errors("SigninLogs | project-away User* | where UserPrincipalName != \"\"");
    assert!(
        found
            .iter()
            .any(|(code, message)| code == codes::KQL_UNKNOWN_COLUMN
                && message.contains("project-away")),
        "{found:?}"
    );
    assert_clean("SigninLogs | project-away User* | where IPAddress != \"\"");
    let found = errors("print UserA = 1, UserB = 2, C = 3 | project-away User* | project UserA");
    assert!(
        found
            .iter()
            .any(|(code, _)| code == codes::KQL_UNKNOWN_COLUMN),
        "{found:?}"
    );
}

#[test]
fn project_keep_pattern_keeps_matching_columns_only() {
    assert_clean("print UserA = 1, UserB = 2, C = 3 | project-keep User* | project UserA, UserB");
    assert_clean("print UserA = 1, B = 2, C = 3 | project-keep User*, C | project UserA, C");
    let found = errors("print UserA = 1, UserB = 2, C = 3 | project-keep User* | project C");
    assert!(
        found
            .iter()
            .any(|(code, message)| code == codes::KQL_UNKNOWN_COLUMN
                && message.contains("project-keep")),
        "{found:?}"
    );
    // `project-reorder` keeps every column.
    assert_clean("print UserA = 1, C = 3 | project-reorder User* | project UserA, C");
}

#[test]
fn operator_hir_names_match_the_keywords() {
    let Hir::Query { operators, .. } = lower(
        "SigninLogs | top-nested 3 of UserPrincipalName by count() | sample-distinct 1 of UserPrincipalName | fork (take 1)",
    ) else {
        panic!("no query");
    };
    let names: Vec<&str> = operators.iter().map(|op| op.name.as_str()).collect();
    for name in ["top-nested", "sample-distinct", "fork", "take"] {
        assert!(names.contains(&name), "{names:?}");
    }
}

#[test]
fn malformed_operators_still_fail() {
    for source in [
        "range x from 1 to 3",
        "SigninLogs | fork",
        "SigninLogs | facet UserPrincipalName",
        "SigninLogs | sample-distinct 1",
        "SigninLogs | scan with (step s: true)",
        "SigninLogs | partition by UserPrincipalName",
        "SigninLogs | top-nested 3 by count()",
    ] {
        assert_parse_error(source);
    }
}

#[test]
fn obfuscated_strings_and_hex_integers_are_literals() {
    // Kusto reads `h` or `H` right before any string as an obfuscated string,
    // and `0x` digits as an int or a long: both are one literal.
    for source in [
        "SecurityEvent | where CommandLine has h\"secret\"",
        "SecurityEvent | where CommandLine has H'secret'",
        "SecurityEvent | where Account == h@\"CONTOSO\\svc\"",
        "SecurityEvent | where Account == H@'CONTOSO\\svc'",
        "print x = h```multi\nline```",
        "print x = H~~~multi\nline~~~",
        "SecurityEvent | where EventID == 0x1210",
        "print mask = 0xFFFFFFFF, low = 0X0f",
        "print a = -0x1F, b = long(0x1F), c = 0xFFFFFFFFFFFFFFFF",
    ] {
        assert_clean(source);
    }
    // The prefix must touch the quote: `h "x"` is a name, then a string.
    assert_parse_error("print h \"x\"");
    // A hexadecimal integer is a long, even with an `e` among its digits.
    let types = |source: &str| -> Vec<String> {
        let analysis = columns(source, Dialect::Sentinel);
        let pipeline = analysis.pipelines.last().expect("a pipeline");
        let schema = pipeline
            .stages
            .last()
            .map_or(&pipeline.source, |s| &s.output);
        schema
            .columns
            .iter()
            .map(|c| format!("{}:{}", c.name, c.type_name.as_deref().unwrap_or("?")))
            .collect()
    };
    assert_eq!(
        types("print x = 0x1E, y = 0xBEEF, z = 0x10, w = 1e3"),
        ["x:long", "y:long", "z:long", "w:real"]
    );
    assert_clean("union (print A = 0x1E), (print A = 1) | project A");
    // A table named by an obfuscated string is that table: its columns.
    let columns = |source: &str| -> Vec<String> {
        let analysis = columns(source, Dialect::Sentinel);
        let pipeline = analysis.pipelines.last().expect("a pipeline");
        pipeline
            .source
            .columns
            .iter()
            .map(|c| c.name.clone())
            .collect()
    };
    let plain = columns("table(\"SigninLogs\") | take 1");
    assert!(plain.iter().any(|c| c == "UserPrincipalName"), "{plain:?}");
    assert_eq!(columns("table(h\"SigninLogs\") | take 1"), plain);
}

/// #1374: Kusto reads two or more string literals in a row as one string
/// (<https://learn.microsoft.com/kusto/query/scalar-data-types/string>).
#[test]
fn adjacent_string_literals_are_one_constant() {
    for source in [
        "print x = \"a\" 'b'",
        "print x = \"Hello\" ' world' @\"!\"",
        "print x = 'a' \"b\" @'c' @\"d\" h\"e\" H@'f' h```g``` ~~~h~~~",
        "print x = \"a\"\n  // a comment between\n  'b'\n  // and another\n  \"c\"",
        "print x = \"é\" '😀' @\"日本語\" h'ü'",
        "SecurityEvent | where CommandLine has \"pow\" 'ershell'",
        "SecurityEvent | where CommandLine in (\"a\" 'b', \"c\" @\"d\", 'e')",
        "SecurityEvent | where CommandLine has_any (\"a\" 'b', h\"c\" \"d\")",
        "SecurityEvent | extend n = strlen(\"ab\" 'cd'), s = strcat(\"a\" 'b', \"c\" 'd')",
        "SecurityEvent | where Account == \"CONTOSO\" '\\\\svc' and EventID == 1",
    ] {
        assert_clean(source);
    }
    // A run is one string: a column of it is a string.
    let types = |source: &str| -> Vec<String> {
        let analysis = columns(source, Dialect::Sentinel);
        let pipeline = analysis.pipelines.last().expect("a pipeline");
        let schema = pipeline
            .stages
            .last()
            .map_or(&pipeline.source, |s| &s.output);
        schema
            .columns
            .iter()
            .map(|c| format!("{}:{}", c.name, c.type_name.as_deref().unwrap_or("?")))
            .collect()
    };
    assert_eq!(
        types("print x = \"a\" 'b', y = 'c' @\"d\", n = 1"),
        ["x:string", "y:string", "n:long"]
    );
    // A comparison of a column with a run reads as one with one string.
    let findings = |source: &str| -> Vec<(String, String)> {
        diagnostics(source)
            .into_iter()
            .map(|d| (d.code, d.message))
            .collect()
    };
    assert_eq!(
        findings("SecurityEvent | where EventID == \"1\" '2'"),
        findings("SecurityEvent | where EventID == \"12\"")
    );
    // A table named by a run of literals is that table: its columns.
    let table_columns = |source: &str| -> Vec<String> {
        let analysis = columns(source, Dialect::Sentinel);
        let pipeline = analysis.pipelines.last().expect("a pipeline");
        pipeline
            .source
            .columns
            .iter()
            .map(|c| c.name.clone())
            .collect()
    };
    let plain = table_columns("table(\"SigninLogs\") | take 1");
    assert!(plain.iter().any(|c| c == "UserPrincipalName"), "{plain:?}");
    for source in [
        "table(\"Signin\" 'Logs') | take 1",
        "table(h\"Sign\" @'in' \"Logs\") | take 1",
    ] {
        assert_eq!(table_columns(source), plain, "{source}");
    }
}

#[test]
fn an_unterminated_literal_after_a_run_is_one_error() {
    for source in [
        "print x = \"a\" \"b",
        "print x = \"a\" 'b' @\"c",
        "SecurityEvent | where Account == \"a\" 'b\n| take 1",
    ] {
        let found: Vec<_> = diagnostics(source)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert!(!found.is_empty(), "{source} should not parse");
        assert!(
            found.iter().all(|d| d.code == codes::KQL_PARSE_ERROR),
            "{source}: {found:?}"
        );
        assert!(found.len() <= 2, "{source}: noisy recovery {found:?}");
    }
}

/// `has_ipv4` and its relatives are functions only, though Microsoft's page of
/// string operators lists them (#5347).
#[test]
fn ipv4_text_matches_are_functions_and_no_operators() {
    for name in [
        "has_ipv4",
        "has_ipv4_prefix",
        "has_any_ipv4",
        "has_any_ipv4_prefix",
    ] {
        assert_clean(&format!("print h = \"x\" | where {name}(h, \"1.1.1.1\")"));
        for operator in [
            format!("h {name} \"1.1.1.1\""),
            format!("h {name} (\"1.1.1.1\")"),
        ] {
            let source = format!("print h = \"x\" | where {operator}");
            assert!(
                diagnostics(&source)
                    .iter()
                    .any(|d| d.code == codes::KQL_PARSE_ERROR),
                "{source}"
            );
        }
    }
}
