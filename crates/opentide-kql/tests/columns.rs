//! The column pass (#112) and the column and type checks on documented
//! sources (#113).

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_core::{CompletionKind, Position, Severity, codes};
use opentide_kql::schema::Known;
use opentide_kql::{Dialect, analyze, columns, completions, hover, signature_help};

fn errors(src: &str, profile: Dialect) -> Vec<(String, String, Option<String>)> {
    analyze(src, profile)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message, d.suggestion))
        .collect()
}

fn column_errors(src: &str) -> Vec<(String, Option<String>)> {
    errors(src, Dialect::Sentinel)
        .into_iter()
        .filter(|(code, _, _)| code == codes::KQL_UNKNOWN_COLUMN)
        .map(|(_, message, suggestion)| (message, suggestion))
        .collect()
}

fn type_errors(src: &str) -> Vec<String> {
    errors(src, Dialect::Sentinel)
        .into_iter()
        .filter(|(code, _, _)| code == codes::KQL_TYPE_MISMATCH)
        .map(|(_, message, _)| message)
        .collect()
}

/// The columns of the query's last pipeline after its last operator.
fn output(src: &str) -> Vec<String> {
    let analysis = columns(src, Dialect::Sentinel);
    let pipeline = analysis
        .pipelines
        .iter()
        .max_by_key(|p| (p.span.end, std::cmp::Reverse(p.span.start)))
        .expect("pipeline");
    let schema = pipeline
        .stages
        .last()
        .map(|s| &s.output)
        .unwrap_or(&pipeline.source);
    schema.columns.iter().map(|c| c.name.clone()).collect()
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "positions in a test document of a few lines"
)]
fn hover_at(src: &str, needle: &str, nth: usize) -> String {
    let offset = src.match_indices(needle).nth(nth).expect("needle").0 + 1;
    let before = &src[..offset];
    let line = before.matches('\n').count() as u32;
    let col = before.rsplit('\n').next().unwrap().chars().count() as u32;
    let offset = opentide_core::position_to_offset(src, Position::new(line, col));
    hover(src, offset, Dialect::Sentinel).expect("hover")
}

#[test]
fn asim_parser_typo_is_an_error_with_the_column_it_misspells() {
    let found = column_errors("_Im_NetworkSession | where DstPortNumbr == 22");
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].1.as_deref(), Some("DstPortNumber"));
    assert!(found[0].0.contains("ASIM NetworkSession"), "{}", found[0].0);
    // Named filtering parameters parse.
    assert!(
        column_errors(
            "_Im_NetworkSession(starttime=ago(1d), dstportnumber=22) | where DstPortNumber == 22"
        )
        .is_empty()
    );
    assert!(
        errors(
            "_Im_NetworkSession(starttime=ago(1d), dstportnumber=22) | take 1",
            Dialect::Sentinel
        )
        .is_empty()
    );
}

#[test]
fn asim_parsers_and_ingest_time_tables_have_columns() {
    for source in [
        "ASimNetworkSessionLogs",
        "imAuthentication",
        "_ASim_Dns",
        "ASimDns",
        "_Im_ProcessCreate",
    ] {
        let analysis = columns(&format!("{source} | take 1"), Dialect::Sentinel);
        let pipeline = &analysis.pipelines[0];
        assert!(pipeline.source.columns.len() > 50, "{source}");
        assert_eq!(pipeline.source.known, Known::Typos, "{source}");
        assert!(
            analyze(&format!("{source} | take 1"), Dialect::Sentinel)
                .diagnostics
                .is_empty(),
            "{source}"
        );
    }
}

#[test]
fn defender_xdr_tables_are_clean_under_sentinel() {
    assert!(
        analyze("DeviceProcessEvents | take 1", Dialect::Sentinel)
            .diagnostics
            .is_empty()
    );
    assert!(column_errors("DeviceProcessEvents | where Timestamp > ago(1d) and TimeGenerated > ago(1d) | project FileName, ProcessCommandLine").is_empty());
    let found = errors(
        "DeviceProcessEvents | where FileNam == 'x'",
        Dialect::Defender,
    );
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].2.as_deref(), Some("FileName"));
}

#[test]
fn a_documented_table_reports_near_misses_only() {
    let found = column_errors("SigninLogs | where UserPrincipalNam == 'x'");
    assert_eq!(
        found,
        vec![(
            "'UserPrincipalNam' is not a column of SigninLogs".into(),
            Some("UserPrincipalName".into())
        )]
    );
    // Tables gain columns before the reference lists them.
    assert!(column_errors("SigninLogs | where SomeNewColumn == 1").is_empty());
    // Standard and custom (`_CF`) columns exist on every Log Analytics table.
    assert!(column_errors("SigninLogs | where TenantId == 'x' and _ResourceId != '' and MyField_CF == 1 and _ItemId != ''").is_empty());
}

/// #5168: columns that only Microsoft's table schemas list. Each is close to
/// a column of the reference, so a query that reads one was an error.
#[test]
fn a_column_of_the_table_schemas_is_no_near_miss() {
    for (table, names) in [
        (
            "AADNonInteractiveUserSignInLogs",
            &["ConditionalAccessPoliciesV2"][..],
        ),
        (
            "AADServicePrincipalSignInLogs",
            &["ConditionalAccessPoliciesV2"],
        ),
        (
            "AADManagedIdentitySignInLogs",
            &["ConditionalAccessPoliciesV2"],
        ),
        (
            "OfficeActivity",
            &[
                "ActorContextId_",
                "ClientIP_",
                "OfficeTenantId_",
                "OrganizationId_",
                "Site_Url_",
                "SourceFileName_",
                "SourceRelativeUrl_",
                "UserId_",
            ],
        ),
    ] {
        for name in names {
            let found = column_errors(&format!("{table} | where isnotempty({name})"));
            assert!(found.is_empty(), "{table}.{name}: {found:?}");
        }
    }
    // A misspelling of a listed column is still one.
    let found = column_errors("OfficeActivity | where ClientIPP == 'x'");
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].0, "'ClientIPP' is not a column of OfficeActivity");
}

/// #1386: a list of several items leaves the columns it names, as Kusto does,
/// and what it defines stays known.
#[test]
fn a_list_of_several_items_leaves_the_columns_it_names() {
    let found = column_errors("SigninLogs | project UserPrincipalName, AppId | where Nope == 1");
    assert_eq!(
        found,
        vec![("'Nope' is not a column after `project`".into(), None)]
    );
    let found =
        column_errors("SigninLogs | project UserPrincipalName, AppId | where TenantId == 'x'");
    assert_eq!(found.len(), 1, "{found:?}");
    let found = column_errors(
        "SigninLogs | summarize n = count() by UserPrincipalName, AppId | where Nope == 1",
    );
    assert_eq!(
        found,
        vec![("'Nope' is not a column after `summarize`".into(), None)]
    );
    // `extend` keeps the table's columns open (tables gain columns), and
    // adds its own.
    assert!(column_errors("SigninLogs | extend a = 1, b = 2 | where Nope == a + b").is_empty());
    // What the lists define stays known.
    for query in [
        "SigninLogs | project UserPrincipalName, AppId | where AppId == 'x'",
        "SigninLogs | project U = UserPrincipalName, AppId | where U == AppId",
        "SigninLogs | summarize n = count(), m = dcount(AppId) by UserPrincipalName, AppId | where n > m",
        "SigninLogs | summarize count(), dcount(AppId) by UserPrincipalName | where count_ > dcount_AppId",
        "SigninLogs | summarize arg_max(TimeGenerated, *) by UserPrincipalName, AppId | where IPAddress == 'x'",
        "SigninLogs | extend a = 1, b = a + 1 | where b == 2 and AppId == 'x'",
        "SigninLogs | project UserPrincipalName, tolower(AppId) | where Column1 == 'x'",
    ] {
        let found = column_errors(query);
        assert!(found.is_empty(), "{query}: {found:?}");
    }
}

#[test]
fn columns_after_an_operator_that_reshapes_are_exact() {
    let found = column_errors(
        "SigninLogs | summarize count() by UserPrincipalName | where TimeGenerated > ago(1d)",
    );
    assert_eq!(
        found,
        vec![(
            "'TimeGenerated' is not a column after `summarize`".into(),
            None
        )]
    );
    let found = column_errors("SigninLogs | project User = UserPrincipalName | where Bogus == 1");
    assert_eq!(found.len(), 1, "{found:?}");
    let found = column_errors(
        "SigninLogs | project-rename User = UserPrincipalName | where UserPrincipalName == 'x'",
    );
    assert_eq!(
        found,
        vec![(
            "'UserPrincipalName' is not a column after `project-rename`".into(),
            None
        )]
    );
    let found = column_errors(
        "SigninLogs | distinct UserPrincipalName, AppDisplayName | where IPAddress == '1'",
    );
    assert_eq!(found.len(), 1, "{found:?}");
    let found = column_errors("SigninLogs | count | where Count > 1 and Bogus == 1");
    assert_eq!(found.len(), 1, "{found:?}");
    let found = column_errors("datatable(A:string, B:long)['x', 1] | where C == 1");
    assert_eq!(
        found,
        vec![("'C' is not a column of the datatable".into(), None)]
    );
}

#[test]
fn an_unknown_source_never_yields_a_column_diagnostic() {
    for src in [
        "MyCustomLog_CL | where Bogus == 1",
        "MyCustomLog_CL | project A | where B == 1",
        "MyCustomLog_CL | summarize count() by A | where B == 1",
        "SigninLogs | evaluate bag_unpack(DeviceDetail) | where Bogus == 1",
        "SigninLogs | evaluate autocluster() | where Bogus == 1",
        "_GetWatchlist('x') | where Bogus == 1",
        "SigninLogs | extend tolower(UserPrincipalName) | where Bogus == 1",
        "SigninLogs | parse-kv Status as (a:string) with (pair_delimiter=',') | where Bogus == 1",
        "search 'x' | where Bogus == 1",
        "SigninLogs | invoke f() | where Bogus == 1",
    ] {
        assert!(
            column_errors(src).is_empty(),
            "{src}: {:?}",
            column_errors(src)
        );
    }
}

#[test]
fn a_query_that_does_not_parse_gets_no_column_diagnostic() {
    let r = analyze("SigninLogs | where Bogus == | project", Dialect::Sentinel);
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.code == codes::KQL_PARSE_ERROR)
    );
    assert!(
        !r.diagnostics
            .iter()
            .any(|d| d.code == codes::KQL_UNKNOWN_COLUMN)
    );
}

#[test]
fn summarize_names_its_columns_as_kusto_does() {
    // Verified against the KQL oracle (scripts/engine/oracles).
    assert_eq!(
        output(
            "SecurityEvent | summarize count(), dcount(Account), make_set(Account), make_list(Account), sum(EventID), countif(EventID == 1), take_any(Activity), make_set(Account, 10) by Computer"
        ),
        [
            "Computer",
            "count_",
            "dcount_Account",
            "set_Account",
            "list_Account",
            "sum_EventID",
            "countif_",
            "Activity",
            "set_Account1"
        ]
    );
    assert_eq!(
        output(
            "SecurityEvent | summarize count() by bin(TimeGenerated, 1h), bin(TimeGenerated, 1d), Computer"
        ),
        ["TimeGenerated", "TimeGenerated1", "Computer", "count_"]
    );
    assert_eq!(
        output("SecurityEvent | summarize arg_min(TimeGenerated, Account, EventID) by Computer"),
        ["Computer", "TimeGenerated", "Account", "EventID"]
    );
    let star = output("SecurityEvent | summarize arg_max(TimeGenerated, *) by Computer");
    assert!(star.len() > 100 && star.iter().filter(|c| *c == "Computer").count() == 1);
    let named = output("SecurityEvent | summarize Last = arg_max(TimeGenerated, *) by Computer");
    assert!(
        named.contains(&"Last".into())
            && named.contains(&"Account".into())
            && !named.contains(&"TimeGenerated".into())
    );
    assert!(column_errors("ThreatIntelligenceIndicator | summarize Latest = arg_max(TimeGenerated, *) by IndicatorId | where Active == true and ExpirationDateTime > now()").is_empty());
    // The deprecated argmax names its columns max_T_Col; the pass does not guess.
    assert!(column_errors("ThreatIntelligenceIndicator | summarize T = argmax(TimeGenerated, *) by IndicatorId | extend D = max_TimeGenerated_Description").is_empty());
}

/// `take_any(A, B, C)` returns a column for each argument, each named as its
/// column; names given to the item name its leading columns, and the rest keep
/// their own, as with `arg_max` (#3379). Each result was checked against the
/// KQL oracle (scripts/engine/oracles).
#[test]
fn take_any_returns_a_column_for_each_argument() {
    let src = "datatable(Actor:string, Action:string, CountryCode:string, UserAgent:long)[\"a\",\"b\",\"c\",1] | summarize ";
    let out = |items: &str| output(&format!("{src}{items}"));
    assert_eq!(
        out("take_any(Action, CountryCode, UserAgent) by Actor"),
        ["Actor", "Action", "CountryCode", "UserAgent"]
    );
    assert_eq!(
        out("take_any(Action, CountryCode, UserAgent)"),
        ["Action", "CountryCode", "UserAgent"]
    );
    assert_eq!(
        out("x = take_any(Action, CountryCode, UserAgent) by Actor"),
        ["Actor", "x", "CountryCode", "UserAgent"]
    );
    assert_eq!(
        out("(x, y) = take_any(Action, CountryCode, UserAgent) by Actor"),
        ["Actor", "x", "y", "UserAgent"]
    );
    assert_eq!(
        out("(x, y, z) = take_any(Action, CountryCode, UserAgent) by Actor"),
        ["Actor", "x", "y", "z"]
    );
    assert_eq!(
        out("take_any(Action, Action) by Actor"),
        ["Actor", "Action", "Action1"]
    );
    assert_eq!(
        out("take_any(Actor, Action) by Actor"),
        ["Actor", "Actor1", "Action"]
    );
    assert_eq!(
        out("take_any(Action), take_any(Action, CountryCode) by Actor"),
        ["Actor", "Action", "Action1", "CountryCode"]
    );
    assert_eq!(
        out("take_any(Action, UserAgent), make_set(CountryCode) by Actor"),
        ["Actor", "Action", "UserAgent", "set_CountryCode"]
    );
    // arg_max names the same way: the trailing column keeps its name.
    assert_eq!(
        out("(x, y) = arg_max(UserAgent, Action, CountryCode) by Actor"),
        ["Actor", "x", "y", "CountryCode"]
    );
    // With a `*`, the names name the leading columns of those it copies; the
    // `by` key is not copied.
    let starred = "datatable(Actor:string, UserAgent:long, Action:string, CountryCode:string)[\"a\",1,\"b\",\"c\"] | summarize (a, b) = arg_max(UserAgent, *) by Actor";
    assert_eq!(output(starred), ["Actor", "a", "b", "CountryCode"]);
    // `take_any()` (a Kusto error) returns no column.
    assert_eq!(out("take_any() by Actor"), ["Actor"]);
    // The columns keep their types: a named one, and one past the names.
    let analysis = columns(
        &format!("{src}x = take_any(Action, UserAgent) by Actor"),
        Dialect::Sentinel,
    );
    let schema = &analysis.pipelines[0]
        .stages
        .last()
        .expect("summarize")
        .output;
    let types: Vec<_> = schema
        .columns
        .iter()
        .map(|c| (c.name.as_str(), c.type_name.as_deref()))
        .collect();
    assert_eq!(
        types,
        [
            ("Actor", Some("string")),
            ("x", Some("string")),
            ("UserAgent", Some("long"))
        ]
    );
}

/// `summarize` items over `Actor, Action, CountryCode, UserAgent` and the
/// columns the KQL oracle returns for them (#3402).
const STAR_AND_ANY: &[(&str, &[&str])] = &[
    (
        "take_any(*) by Actor",
        &["Actor", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "take_any(*)",
        &["Actor", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "x = take_any(*) by Actor",
        &["Actor", "x", "CountryCode", "UserAgent"],
    ),
    (
        "(x, y) = take_any(*) by Actor",
        &["Actor", "x", "y", "UserAgent"],
    ),
    (
        "x = take_any(*)",
        &["x", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "take_any(*) by A2 = Actor",
        &["A2", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "take_any(*) by Actor, Action",
        &["Actor", "Action", "CountryCode", "UserAgent"],
    ),
    // A key that computes its column leaves out none.
    (
        "take_any(*) by bin(UserAgent, 1)",
        &["UserAgent", "Actor", "Action", "CountryCode", "UserAgent1"],
    ),
    (
        "take_any(*) by Actor = strlen(Action)",
        &["Actor", "Actor1", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "take_any(*) by UserAgent = 1",
        &["UserAgent", "Actor", "Action", "CountryCode", "UserAgent1"],
    ),
    (
        "count(), take_any(*) by Actor",
        &["Actor", "count_", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "take_any(*), count() by Actor",
        &["Actor", "Action", "CountryCode", "UserAgent", "count_"],
    ),
    // Named arguments come first, each once; a key's column goes, a
    // named one too, and the first name follows it.
    (
        "take_any(UserAgent, Action, *)",
        &["UserAgent", "Action", "Actor", "CountryCode"],
    ),
    (
        "take_any(UserAgent, *) by Actor",
        &["Actor", "UserAgent", "Action", "CountryCode"],
    ),
    (
        "take_any(*, Action) by Actor",
        &["Actor", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "take_any(Actor, *) by Actor",
        &["Actor", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "x = take_any(Actor, *) by Actor",
        &["Actor", "x", "CountryCode", "UserAgent"],
    ),
    // Without a `*` nothing is left out.
    ("take_any(Actor) by Actor", &["Actor", "Actor1"]),
    (
        "take_any(*), take_any(*) by Actor",
        &[
            "Actor",
            "Action",
            "CountryCode",
            "UserAgent",
            "Action1",
            "CountryCode1",
            "UserAgent1",
        ],
    ),
    (
        "arg_max(UserAgent, *), take_any(*) by Actor",
        &[
            "Actor",
            "UserAgent",
            "Action",
            "CountryCode",
            "Action1",
            "CountryCode1",
            "UserAgent1",
        ],
    ),
    // arg_max keeps its first argument, a key's column or not.
    (
        "arg_max(UserAgent, Actor, *) by Actor",
        &["Actor", "UserAgent", "Action", "CountryCode"],
    ),
    (
        "arg_max(Actor, *) by Actor",
        &["Actor", "Actor1", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "arg_max(Actor, *) by A2 = Actor",
        &["A2", "Actor", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "arg_max(UserAgent, *) by UserAgent",
        &["UserAgent", "UserAgent1", "Actor", "Action", "CountryCode"],
    ),
    (
        "arg_max(UserAgent, *) by bin(UserAgent, 1)",
        &["UserAgent", "UserAgent1", "Actor", "Action", "CountryCode"],
    ),
    (
        "arg_max(Action, *) by bin(UserAgent, 1)",
        &["UserAgent", "Action", "Actor", "CountryCode", "UserAgent1"],
    ),
    (
        "arg_max(Action, *) by Actor = strlen(Action)",
        &["Actor", "Action", "Actor1", "CountryCode", "UserAgent"],
    ),
    (
        "arg_max(Action, *) by Actor, A3 = Actor",
        &["Actor", "A3", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "arg_min(UserAgent, *) by Actor",
        &["Actor", "UserAgent", "Action", "CountryCode"],
    ),
    // take_anyif returns its first argument; any and anyif prefix theirs.
    (
        "take_anyif(Action, UserAgent > 0) by Actor",
        &["Actor", "Action"],
    ),
    ("take_anyif(Action, UserAgent > 0)", &["Action"]),
    (
        "x = take_anyif(Action, UserAgent > 0) by Actor",
        &["Actor", "x"],
    ),
    ("take_anyif(Actor, true) by Actor", &["Actor", "Actor1"]),
    (
        "x = take_anyif(Action, true), take_any(*) by Actor",
        &["Actor", "x", "Action", "CountryCode", "UserAgent"],
    ),
    (
        "any(Action, CountryCode) by Actor",
        &["Actor", "any_Action", "any_CountryCode"],
    ),
    ("any(Action) by Actor", &["Actor", "any_Action"]),
    ("any(Actor) by Actor", &["Actor", "any_Actor"]),
    (
        "any(*) by Actor",
        &["Actor", "any_Action", "any_CountryCode", "any_UserAgent"],
    ),
    (
        "any(*) by A2 = Actor",
        &["A2", "any_Action", "any_CountryCode", "any_UserAgent"],
    ),
    (
        "any(*)",
        &[
            "any_Actor",
            "any_Action",
            "any_CountryCode",
            "any_UserAgent",
        ],
    ),
    (
        "any(*) by bin(UserAgent, 1)",
        &[
            "UserAgent",
            "any_Actor",
            "any_Action",
            "any_CountryCode",
            "any_UserAgent",
        ],
    ),
    (
        "x = any(*) by Actor",
        &["Actor", "x", "any_CountryCode", "any_UserAgent"],
    ),
    (
        "x = any(Action, CountryCode) by Actor",
        &["Actor", "x", "any_CountryCode"],
    ),
    (
        "(x, y) = any(Action, CountryCode) by Actor",
        &["Actor", "x", "y"],
    ),
    (
        "anyif(Action, UserAgent > 0) by Actor",
        &["Actor", "anyif_Action"],
    ),
    ("x = anyif(Action, UserAgent > 0) by Actor", &["Actor", "x"]),
];

/// `take_any(*)`, the deprecated `any` and `anyif`, and `take_anyif` name
/// their columns as Kusto does (#3402); each result is what the KQL oracle
/// (scripts/engine/oracles) gives. A `*` copies the input's columns, each once,
/// but those the `by` keys only name; `arg_max`'s first argument stays.
#[test]
fn take_any_star_any_and_take_anyif_name_their_columns() {
    let src = "datatable(Actor:string, Action:string, CountryCode:string, UserAgent:long)[\"a\",\"b\",\"c\",1] | summarize ";
    let out = |items: &str| output(&format!("{src}{items}"));
    for (items, expected) in STAR_AND_ANY {
        assert_eq!(out(items), *expected, "{items}");
    }
    // The columns keep their types.
    let analysis = columns(
        &format!("{src}x = take_any(*), anyif(UserAgent, true), take_anyif(Action, true) by Actor"),
        Dialect::Sentinel,
    );
    let schema = &analysis.pipelines[0]
        .stages
        .last()
        .expect("summarize")
        .output;
    let types: Vec<_> = schema
        .columns
        .iter()
        .map(|c| (c.name.as_str(), c.type_name.as_deref()))
        .collect();
    assert_eq!(
        types,
        [
            ("Actor", Some("string")),
            ("x", Some("string")),
            ("CountryCode", Some("string")),
            ("UserAgent", Some("long")),
            ("anyif_UserAgent", Some("long")),
            ("Action", Some("string"))
        ]
    );
    // A name after the `*` that an open input does not list is a column of
    // its own.
    assert_eq!(
        output("Custom_CL | summarize take_any(Bar, *, Foo)"),
        ["Bar", "Foo"]
    );
    // A computed argument's name is not modelled: the output is unknown.
    for items in [
        "take_anyif(strlen(Action), true) by Actor",
        "any(strlen(Action)) by Actor",
        "anyif(strlen(Action), true) by Actor",
    ] {
        assert_eq!(
            column_errors(&format!("{src}{items} | project Nope")),
            [],
            "{items}"
        );
    }
}

/// The report of #3379: the second and later columns of a `take_any` were not
/// columns after `summarize`, or a `lookup` after it, and every reference to
/// them was a false `kql_unknown_column`.
#[test]
fn take_any_columns_after_it_are_not_unknown() {
    let report = "let M = datatable(Login:string, UPN:string)[\"a\",\"a@x\"];
datatable(Actor:string, Action:string, CountryCode:string, UserAgent:string)
  [\"a\",\"clone\",\"SE\",\"git/2.4\"]
| summarize take_any(Action, CountryCode, UserAgent) by Actor
| extend Login = Actor
| lookup kind=leftouter M on Login
| project Actor, Action, CountryCode, UserAgent, UPN";
    assert_eq!(column_errors(report), []);
    for src in [
        "SecurityEvent | summarize take_any(Account, Activity) by Computer | project Activity",
        "SecurityEvent | summarize a = take_any(Account, Activity) by Computer | project a, Activity",
        "SecurityEvent | summarize (a, b) = arg_max(TimeGenerated, Account, Activity) by Computer | project a, b, Activity",
        // `take_any(*)` copies the input's columns (#3402).
        "SecurityEvent | summarize take_any(*) by Computer | project Account, Activity",
        "SecurityEvent | summarize x = take_any(*) by Computer | project x, EventID",
        // The columns a `*` copies are only as sure as the input's, a named
        // one's too.
        "SecurityEvent | summarize x = take_any(*) by Computer | project Nope",
        // A computed argument's name is not modelled: the output is unknown,
        // not short (the KQL oracle names it strlen_Activity).
        "SecurityEvent | summarize take_any(Account, strlen(Activity), EventID) by Computer | project EventID, strlen_Activity",
    ] {
        assert_eq!(column_errors(src), [], "{src}");
    }
    // A column the aggregate does not return is still unknown, also where
    // the names name every column, whatever the arguments are.
    for src in [
        // A `*` that copies as many columns as there are names.
        "datatable(Actor:string, UserAgent:long, Action:string)[\"a\",1,\"b\"] | summarize (a, b) = arg_max(UserAgent, *) by Actor | project Nope",
        "SecurityEvent | summarize (a, b) = take_any(Account, strlen(Activity)) by Computer | project Nope",
        "SecurityEvent | summarize a = take_any(strlen(Activity)) by Computer | project Nope",
        "SecurityEvent | summarize a = count() by Computer | project Nope",
        "SecurityEvent | summarize a = percentile(EventID, 50) by Computer | project Nope",
        "SecurityEvent | summarize a = take_any(Account, Activity) by Computer | project Nope",
        "SecurityEvent | summarize (a, b) = take_any(Account, Activity, EventID) by Computer | project Nope",
        "SecurityEvent | summarize take_any() by Computer | project Nope",
        "datatable(Actor:string, Action:string)[\"a\",\"b\"] | summarize take_any(*) by Actor | project Nope",
        "SecurityEvent | summarize any(Account) by Computer | project Account",
        "SecurityEvent | summarize take_anyif(Account, EventID > 1) by Computer | project Activity",
    ] {
        assert_eq!(column_errors(src).len(), 1, "{src}");
    }
    assert_eq!(
        column_errors(
            "SecurityEvent | summarize take_any(Account, Activity) by Computer | project EventID"
        )
        .len(),
        1
    );
    assert_eq!(
        column_errors(
            "SecurityEvent | summarize (a, b) = take_any(Account, Activity) by Computer | project Activity"
        )
        .len(),
        1
    );
}

#[test]
fn join_lookup_and_union_combine_columns() {
    assert_eq!(
        output(
            "SecurityEvent | project Account, TimeGenerated | join (SecurityEvent | project Account, TimeGenerated) on Account"
        ),
        ["Account", "TimeGenerated", "Account1", "TimeGenerated1"]
    );
    assert_eq!(
        output(
            "SecurityEvent | project Account | join kind=leftsemi (SigninLogs | project UserPrincipalName) on $left.Account == $right.UserPrincipalName"
        ),
        ["Account"]
    );
    assert_eq!(
        output(
            "SecurityEvent | project Account | join kind=rightanti (SigninLogs | project UserPrincipalName) on $left.Account == $right.UserPrincipalName"
        ),
        ["UserPrincipalName"]
    );
    assert_eq!(
        output(
            "SecurityEvent | project Account, Computer | lookup (SigninLogs | project Account = UserPrincipalName, Computer = AppDisplayName) on Account"
        ),
        ["Account", "Computer", "Computer1"]
    );
    assert_eq!(
        output("union withsource=Src (datatable(A:string)['x']), (datatable(B:long)[1])"),
        ["A", "B", "Src"]
    );
    assert_eq!(
        output("union (datatable(A:string)['x']), (datatable(A:long)[1])"),
        ["A_string", "A_long"]
    );
    let found = column_errors(
        "SecurityEvent | join kind=inner (SigninLogs) on $left.Account == $right.UserPrincipalNam",
    );
    assert_eq!(found[0].1.as_deref(), Some("UserPrincipalName"));
    assert_eq!(column_errors("SecurityEvent | project Account | join (SigninLogs | project UserPrincipalName) on Account").len(), 1);
}

#[test]
fn extend_mv_expand_parse_and_lets_track_columns() {
    assert!(output("SigninLogs | project UserPrincipalName | extend Domain = tostring(split(UserPrincipalName, '@')[1]), (A, B) = f(1)").ends_with(&["Domain".into(), "A".into(), "B".into()]));
    assert_eq!(
        output(
            "SigninLogs | project ConditionalAccessPolicies | mv-expand with_itemindex=Idx P = ConditionalAccessPolicies to typeof(string)"
        ),
        ["ConditionalAccessPolicies", "P", "Idx"]
    );
    assert_eq!(
        output(
            "Syslog | project SyslogMessage | parse SyslogMessage with * 'user=' User:string ' port=' Port:long"
        ),
        ["SyslogMessage", "User", "Port"]
    );
    assert_eq!(output("print a = 1, 'x'"), ["a", "print_1"]);
    // A tabular let, a tabular function and materialize carry their columns.
    assert_eq!(
        column_errors("let base = SigninLogs | project U = UserPrincipalName; base | where V == 1")
            .len(),
        1
    );
    assert_eq!(column_errors("let f = (n:long) { SigninLogs | project U = UserPrincipalName | where strlen(U) > n }; f(5) | where V == 1").len(), 1);
    assert_eq!(column_errors("let m = materialize(SigninLogs | summarize c = count() by UserPrincipalName); m | where V == 1").len(), 1);
    // Scalar lets and parameters are not columns.
    assert!(column_errors("let threshold = 5; let names = dynamic(['a']); SigninLogs | summarize c = count() by UserPrincipalName | where c > threshold and UserPrincipalName in (names)").is_empty());
    // A subquery has its own source.
    assert!(column_errors("SigninLogs | where UserPrincipalName in ((AuditLogs | project Identity)) | where toscalar(AuditLogs | count) > 0").is_empty());
    assert_eq!(column_errors("SigninLogs | where UserPrincipalName in ((AuditLogs | project Identity | where Bogus == 1))").len(), 1);
}

/// The number of `mv-expand` comes after the lists, and where a column or a list has its name,
/// under the first of that name with a number after it that none has, as Kusto names it.
#[test]
fn the_number_of_an_mv_expand_takes_a_name_that_is_free() {
    let table = "datatable(s:string, k:long)['a,b', 7]";
    for (query, columns) in [
        (
            "mv-expand with_itemindex=k x = split(s, ',')",
            &["s", "k", "x", "k1"][..],
        ),
        (
            "mv-expand with_itemindex=k k1 = split(s, ',')",
            &["s", "k", "k1", "k2"],
        ),
        (
            "mv-expand with_itemindex=k k = split(s, ',')",
            &["s", "k", "k1"],
        ),
        (
            "mv-expand with_itemindex=K x = split(s, ',')",
            &["s", "k", "x", "K"],
        ),
    ] {
        assert_eq!(output(&format!("{table} | {query}")), columns, "{query}");
    }
    // A later stage reads the new name, and only that one.
    let read = |name: &str| {
        column_errors(&format!(
            "{table} | mv-expand with_itemindex=k x = split(s, ',') | where {name} > 0"
        ))
    };
    assert!(read("k1").is_empty());
    assert_eq!(read("k2").len(), 1);
    // So does an `mv-apply`'s pipeline.
    let applied = format!(
        "{table} | mv-apply with_itemindex=k x = split(s, ',') on (where k1 > 0 and k > 0)"
    );
    assert!(column_errors(&applied).is_empty());
    // A list that the schema does not know has its name all the same.
    for query in [
        "SigninLogs | mv-expand with_itemindex=Zebras Zebras | where Zebras has 'x'",
        "SigninLogs | mv-expand with_itemindex=Zebras Zebras | where Zebras1 > 0",
        "A_CL | mv-expand with_itemindex=a a | where a has 'x' and a1 > 0",
    ] {
        let mut found = analyze(query, Dialect::Sentinel).diagnostics;
        found.retain(|d| d.code != codes::KQL_UNKNOWN_TABLE);
        assert!(found.is_empty(), "{query}: {found:?}");
    }
}

#[test]
fn lists_of_one_name_are_named_as_kusto_names_them() {
    let table = "datatable(s:string, x1:string, a:dynamic, b:dynamic)['a', 'b', 1, 2]";
    for (query, columns) in [
        (
            "mv-expand x = a, x = b",
            &["s", "x1", "a", "b", "x", "x2"][..],
        ),
        ("mv-expand s = a, s = b", &["s", "x1", "a", "b"]),
        ("mv-expand a, a", &["s", "x1", "a", "b"]),
        (
            "mv-expand y = a, y = b, y1 = a",
            &["s", "x1", "a", "b", "y", "y2", "y1"],
        ),
        ("mv-expand y = a, Y = b", &["s", "x1", "a", "b", "y", "Y"]),
        (
            "mv-expand with_itemindex=y y = a, y = b",
            &["s", "x1", "a", "b", "y", "y1", "y2"],
        ),
        (
            "mv-expand with_itemindex=y1 y = a, y = b",
            &["s", "x1", "a", "b", "y", "y2", "y1"],
        ),
    ] {
        assert_eq!(output(&format!("{table} | {query}")), columns, "{query}");
    }
    // `mv-apply` keeps both lists, also where the table has the name.
    let applied = |rest: &str| column_errors(&format!("{table} | mv-apply {rest}"));
    assert!(applied("s = a, s = b on (where s1 == 1) | where s1 == 1").is_empty());
    assert!(applied("a, a on (where a1 == 1) | where a1 == 1").is_empty());
    assert!(!applied("a, a on (where a2 == 1)").is_empty());
    let expanded = column_errors(&format!("{table} | mv-expand a, a | where a1 == 1"));
    assert_eq!(expanded.len(), 1);
    // A list by its name alone is a column of the table, also where the schema lacks it.
    let twice = output("A_CL | mv-expand a, a | project-away TimeGenerated");
    assert!(!twice.iter().any(|name| name == "a1"), "{twice:?}");
}

#[test]
fn hover_on_a_renamed_column_shows_its_new_name_and_type() {
    let src = "SigninLogs | project-rename User = UserPrincipalName | where User == 'x'";
    let md = hover_at(src, "User ==", 0);
    assert!(md.starts_with("**User** column (`string`)"), "{md}");
    assert!(
        md.contains("Renamed from `UserPrincipalName` by `project-rename`"),
        "{md}"
    );
    let src = "SigninLogs | summarize Logins = count() by UserPrincipalName | where Logins > 5";
    let md = hover_at(src, "Logins >", 0);
    assert!(
        md.starts_with("**Logins** column (`long`)") && md.contains("Made by `summarize`"),
        "{md}"
    );
    // Where the names lead several columns (#3379), as for one.
    for src in [
        "SigninLogs | summarize Seen = take_any(AppId, IPAddress) by UserPrincipalName",
        "SigninLogs | summarize Seen = arg_max(TimeGenerated, IPAddress) by UserPrincipalName",
    ] {
        let md = hover_at(src, "Seen", 0);
        assert!(md.contains("Made by `summarize`"), "{src}: {md}");
    }
    let md = hover_at("_Im_NetworkSession | take 1", "_Im_NetworkSession", 0);
    assert!(
        md.contains("unifying ASIM parser") && md.contains("dstportnumber: int"),
        "{md}"
    );
}

#[test]
fn hover_on_a_reference_column_shows_its_description() {
    let src = "SigninLogs | where isnotempty(AppliedEventListeners)";
    let md = hover_at(src, "AppliedEventListeners", 0);
    assert!(
        md.starts_with("**AppliedEventListeners** column (`dynamic`)"),
        "{md}"
    );
    assert!(
        md.contains(
            "On `SigninLogs`. Detailed information about the listeners, such as Azure Logic Apps \
             and Azure Functions, that were triggered by the corresponding events in the sign-in event."
        ),
        "{md}"
    );
    assert!(
        md.contains(
            "(https://learn.microsoft.com/azure/azure-monitor/reference/tables/signinlogs)"
        ),
        "{md}"
    );
    // The column is described from the table it comes from, not from the
    // first table the query names.
    let src = "SigninLogs | take 1 | union (AADNonInteractiveUserSignInLogs | where isnotempty(AppliedEventListeners))";
    let md = hover_at(src, "AppliedEventListeners", 0);
    assert!(
        md.contains("On `AADNonInteractiveUserSignInLogs`. Detailed information about the applied event listeners"),
        "{md}"
    );
}

#[test]
fn hover_on_an_asim_column_shows_its_schema_and_class() {
    let md = hover_at(
        "_Im_NetworkSession | where SrcIpAddr == '10.0.0.1'",
        "SrcIpAddr",
        0,
    );
    assert!(md.starts_with("**SrcIpAddr** column (`string`)"), "{md}");
    assert!(
        md.contains("Recommended field of the ASIM `NetworkSession` schema."),
        "{md}"
    );
    assert!(
        md.contains("(https://aka.ms/ASimNetworkSessionDoc)"),
        "{md}"
    );
}

#[test]
fn column_completion_documents_reference_columns() {
    let src = "SigninLogs | where ";
    let items = completions(src, src.len(), Dialect::Sentinel);
    let item = items
        .iter()
        .find(|i| i.label == "AppliedEventListeners")
        .expect("column item");
    assert_eq!(item.detail.as_deref(), Some("SigninLogs (dynamic)"));
    assert!(
        item.documentation
            .as_deref()
            .is_some_and(|d| d.starts_with("Detailed information about the listeners")),
        "{item:?}"
    );
    // With no table named, only the hand-written columns are offered, not
    // every documented column of the reference.
    let src = "Custom_CL | where ";
    let items = completions(src, src.len(), Dialect::Sentinel);
    assert!(items.iter().any(|i| i.label == "UserPrincipalName"));
    assert!(!items.iter().any(|i| i.label == "AppliedEventListeners"));
}

/// The columns completion offers at `^` in `marked`, with their details.
fn offered(marked: &str) -> Vec<(String, String)> {
    let at = marked.find('^').expect("a cursor");
    let src = marked.replacen('^', "", 1);
    completions(&src, at, Dialect::Sentinel)
        .into_iter()
        .filter(|i| i.kind == CompletionKind::Column)
        .map(|i| (i.label, i.detail.unwrap_or_default()))
        .collect()
}

fn offered_names(marked: &str) -> Vec<String> {
    offered(marked).into_iter().map(|(name, _)| name).collect()
}

/// #4394: completion offers the columns the steps before the cursor leave,
/// not the source table's.
#[test]
fn column_completion_follows_the_pipeline() {
    assert_eq!(
        offered("DeviceEvents\n| summarize Opens = count() by DeviceName\n| where ^"),
        [
            ("DeviceName".to_owned(), "DeviceEvents (string)".to_owned()),
            ("Opens".to_owned(), "summarize (long)".to_owned()),
        ]
    );
    for (marked, want) in [
        (
            "DeviceEvents | project DeviceName | where ^",
            &["DeviceName"][..],
        ),
        // A half-typed name, and the rest of the query after the cursor.
        (
            "DeviceEvents | project DeviceName | where Dev^\n| take 5",
            &["DeviceName"],
        ),
        (
            "DeviceEvents | project DeviceName | extend A = 1, B = ^",
            &["DeviceName"],
        ),
        (
            "DeviceEvents | project Host = DeviceName | sort by ^",
            &["Host"],
        ),
        ("print x = 1 | where ^", &["x"]),
        (
            "let t = DeviceEvents | project FileName;\nt | where ^",
            &["FileName"],
        ),
        // The step inside an open bracket is the inner pipeline's.
        (
            "SigninLogs | join (DeviceEvents | project FileName | where ^",
            &["FileName"],
        ),
        // A closed one is not, nor is a `|` in a string or a comment.
        (
            "DeviceEvents | project FileName | where FileName in ((SigninLogs | project AppId)) and ^",
            &["FileName"],
        ),
        (
            "DeviceEvents | project FileName | where FileName matches regex \"a|b\" and ^",
            &["FileName"],
        ),
        (
            "DeviceEvents | project FileName // a | b\n| where ^",
            &["FileName"],
        ),
        // An unknown source, narrowed to the columns the query names.
        ("Custom_CL | project A, B | where ^", &["A", "B"]),
    ] {
        assert_eq!(offered_names(marked), want, "{marked}");
    }
}

/// Where the source's columns are not known, the query's own come with the
/// hand-written ones, without those an operator removed.
#[test]
fn column_completion_on_an_unknown_source_keeps_the_general_columns() {
    let names =
        offered_names("Custom_CL | extend Mine = 1 | project-away UserPrincipalName | where ^");
    assert_eq!(names.first().map(String::as_str), Some("Mine"));
    assert!(names.iter().any(|n| n == "TimeGenerated"), "{names:?}");
    assert!(!names.iter().any(|n| n == "UserPrincipalName"), "{names:?}");
    // A table's own columns, and only its own, where they are known.
    let names = offered_names("DeviceEvents | project-away FileName | where ^");
    assert!(names.iter().any(|n| n == "DeviceName"), "{names:?}");
    assert!(!names.iter().any(|n| n == "FileName"), "{names:?}");
    // ASIM parsers have columns too.
    let asim = offered("_Im_NetworkSession | where ^");
    assert!(
        asim.contains(&("SrcIpAddr".into(), "ASIM NetworkSession (string)".into())),
        "{asim:?}"
    );
}

/// #4395: a half-typed word after a pipe completes to an operator.
#[test]
fn a_half_typed_operator_completes_to_the_operators() {
    let labels = |src: &str| -> Vec<String> {
        completions(src, src.len(), Dialect::Sentinel)
            .into_iter()
            .map(|i| i.label)
            .collect()
    };
    let all = labels("DeviceEvents\n| ");
    assert!(all.iter().any(|l| l == "where") && all.iter().any(|l| l == "summarize"));
    assert!(!all.iter().any(|l| l == "substring"));
    for typed in [
        "DeviceEvents\n|",
        "DeviceEvents\n| wh",
        "DeviceEvents\n|su",
        "DeviceEvents\n| where",
        "DeviceEvents\n| project-aw",
        "DeviceEvents\n| evaluate",
        "DeviceEvents | // a note\n wh",
        "SigninLogs | join (DeviceEvents | wh",
    ] {
        assert_eq!(labels(typed), all, "{typed}");
    }
    // Past the operator's name, in a string, in a comment, or before any pipe.
    for typed in [
        "DeviceEvents | take ",
        "DeviceEvents | where FileName has \"a|b",
        "DeviceEvents | // a note",
        "Dev",
        "DeviceEvents | take 1; Dev",
    ] {
        assert_ne!(labels(typed), all, "{typed}");
    }
    let plugins = labels("DeviceEvents | evaluate ");
    assert!(plugins.iter().any(|l| l == "bag_unpack"), "{plugins:?}");
}

/// #4396: a column with a table's name is a column where a column is read.
#[test]
fn hover_reads_a_column_that_has_a_tables_name() {
    let src = "OfficeActivity | where Operation == 'New-InboxRule'";
    let md = hover_at(src, "Operation", 0);
    assert!(md.starts_with("**Operation** column (`string`)"), "{md}");
    assert!(md.contains("On `OfficeActivity`."), "{md}");
    let src = "DeviceEvents | extend Operation = ActionType | where Operation == 'x'";
    let md = hover_at(src, "Operation", 1);
    assert!(md.contains("Made by `extend`."), "{md}");
    // The table is still the table, as a source and where no column has its name.
    assert!(hover_at("Operation | take 1", "Operation", 0).starts_with("**Operation** table"));
    let src = "DeviceEvents | where FileName in (Operation)";
    assert!(hover_at(src, "Operation", 0).starts_with("**Operation** table"));
}

#[test]
fn asim_parameters_get_signature_help() {
    let src = "_Im_NetworkSession(starttime=ago(1d), dstportnumber=";
    let help = signature_help(src, src.len(), Dialect::Sentinel).expect("help");
    let sig = &help.signatures[0];
    assert!(
        sig.label
            .starts_with("_Im_NetworkSession(starttime: datetime"),
        "{}",
        sig.label
    );
    assert!(
        sig.parameters[help.active_parameter as usize]
            .label
            .starts_with("dstportnumber")
    );
}

#[test]
fn the_pass_says_which_operator_made_the_columns_a_predicate_reads() {
    let src = "SigninLogs | extend Domain = tostring(split(UserPrincipalName, '@')[1]) | where Domain == 'example.com' and AppId != ''";
    let analysis = columns(src, Dialect::Sentinel);
    let filter = src.find("where").unwrap();
    let span = opentide_core::ByteSpan::new(filter, src.len());
    let reads: Vec<_> = analysis
        .reads(span)
        .map(|r| {
            (
                r.name.clone(),
                r.column
                    .as_ref()
                    .and_then(|c| c.made_by)
                    .map(|m| m.keyword()),
            )
        })
        .collect();
    assert_eq!(
        reads,
        vec![("Domain".into(), Some("extend")), ("AppId".into(), None)]
    );
}

/// A column an operator names itself, as Kusto names it (#3445), is made by
/// that operator, as a column it names explicitly is.
#[test]
fn the_pass_says_which_operator_made_a_column_it_named() {
    for (src, made_by) in [
        (
            "SigninLogs | extend strlen(AppId) | where strlen_AppId > 1",
            "extend",
        ),
        (
            "SigninLogs | project strlen(AppId) | where strlen_AppId > 1",
            "project",
        ),
        (
            "SigninLogs | summarize count() by strlen(AppId) | where strlen_AppId > 1",
            "summarize",
        ),
    ] {
        let analysis = columns(src, Dialect::Sentinel);
        let filter = src.find("where").unwrap();
        let span = opentide_core::ByteSpan::new(filter, src.len());
        let reads: Vec<_> = analysis
            .reads(span)
            .map(|r| {
                (
                    r.name.clone(),
                    r.column
                        .as_ref()
                        .and_then(|c| c.made_by)
                        .map(|m| m.keyword()),
                )
            })
            .collect();
        assert_eq!(reads, vec![("strlen_AppId".into(), Some(made_by))], "{src}");
    }
}

#[test]
fn operators_kusto_does_not_define_for_a_type_are_errors() {
    // Each verified against the KQL oracle (scripts/engine/oracles): KS106 or KS107.
    for src in [
        "SecurityEvent | where EventID has '46'",
        "SecurityEvent | where EventID contains '46'",
        "SecurityEvent | where EventID matches regex '4.*'",
        "SecurityEvent | where EventID =~ '4688'",
        "SecurityEvent | where EventID has_any ('46')",
        "SecurityEvent | where TimeGenerated startswith '2024'",
        "SigninLogs | where IsInteractive has 'true'",
        "SecurityEvent | where TimeGenerated > '2024-01-01'",
        "SecurityEvent | where '2024' < TimeGenerated",
        "SecurityEvent | where TimeGenerated > 5",
        "SecurityEvent | where EventID > '5'",
        "SecurityEvent | where Account > 5",
        "SecurityEvent | where Account between ('a' .. 'b')",
    ] {
        assert_eq!(type_errors(src).len(), 1, "{src}");
    }
    for src in [
        "SecurityEvent | where EventID == '4688'",
        "SecurityEvent | where Account == 5",
        "SecurityEvent | where TimeGenerated == '2024-01-01'",
        "SecurityEvent | where EventID in ('4688', '4624')",
        "SecurityEvent | where EventID between (1 .. 5)",
        "SecurityEvent | where TimeGenerated > ago(1d)",
        "SigninLogs | where Id has 'x'",
        "SigninLogs | where LocationDetails has 'x'",
        "SigninLogs | where IsInteractive > 1",
        "MyCustomLog_CL | where EventID has 'x'",
        "SecurityEvent | extend EventID = tostring(EventID) | where EventID has '46'",
    ] {
        assert!(type_errors(src).is_empty(), "{src}: {:?}", type_errors(src));
    }
    assert_eq!(
        type_errors("SecurityEvent | where EventID has '46'"),
        vec!["`has` is not defined for `EventID`, an int column; Kusto rejects the query"]
    );
}

/// `serialize` adds the columns it assigns, `as` passes its input through, and
/// a query parameter is a scalar, not a column: the column checks after each
/// still run.
#[test]
fn serialize_as_and_query_parameters_keep_the_column_checks() {
    // `UserPrincipalNam` would be a misspelt column, but the query declares it.
    let src = "declare query_parameters(UserPrincipalNam:string = \"a\");\n\
               SigninLogs | where UserPrincipalName == UserPrincipalNam\n\
               | serialize rn = row_number() | as hint.materialized=true S\n\
               | where rn > 1 and IPAddres == \"x\"";
    let unknown: Vec<String> = column_errors(src).into_iter().map(|(m, _)| m).collect();
    assert_eq!(unknown.len(), 1, "{unknown:?}");
    assert!(unknown[0].contains("IPAddres"), "{unknown:?}");
    assert!(output("SigninLogs | serialize rn = row_number()").contains(&"rn".to_owned()));
}

/// A tabular query parameter is a table, not an unknown one (#1646 review).
#[test]
fn a_tabular_query_parameter_is_a_table() {
    let src = "declare query_parameters(Events:(a:int));\nEvents | where a > 1";
    assert!(
        analyze(src, Dialect::Sentinel)
            .diagnostics
            .iter()
            .all(|d| d.code != codes::KQL_UNKNOWN_TABLE && d.severity != Severity::Error),
        "{:?}",
        analyze(src, Dialect::Sentinel).diagnostics
    );
}

/// Runs the column pass over `src` in every dialect; an `arg_max` or
/// `arg_min` with no column to return gave its assigned name nothing to name,
/// and the pass indexed the empty list and panicked (#2272).
fn analyzes_in_every_dialect(src: &str) {
    for dialect in [Dialect::Core, Dialect::Sentinel, Dialect::Defender] {
        let _ = analyze(src, dialect);
        let _ = columns(src, dialect);
    }
}

#[test]
fn a_named_arg_max_with_no_arguments_does_not_panic() {
    analyzes_in_every_dialect("T | summarize a = arg_max()");
}

#[test]
fn a_named_arg_min_left_open_does_not_panic() {
    analyzes_in_every_dialect("T | summarize a = arg_min(");
}

#[test]
fn a_parenthesised_name_for_an_arg_max_with_no_arguments_does_not_panic() {
    analyzes_in_every_dialect("T | summarize (a) = arg_max()");
}

/// `*` copies the input's columns, and an unknown table has none the pass knows.
#[test]
fn a_named_arg_max_whose_star_copies_nothing_does_not_panic() {
    analyzes_in_every_dialect("T | summarize a = arg_max(*)");
}

/// The output is unknown after an `arg_max` with no columns, as after one
/// whose columns the pass cannot work out: a column read after it is not
/// flagged.
#[test]
fn an_arg_max_with_no_columns_leaves_the_output_unknown() {
    for src in [
        "SecurityEvent | summarize a = arg_max(tolower(Account)) | where Nope == 1",
        "SecurityEvent | summarize a = arg_max() | where Nope == 1",
        "SecurityEvent | summarize (a) = arg_min() | where Nope == 1",
    ] {
        assert!(
            column_errors(src).is_empty(),
            "{src}: {:?}",
            column_errors(src)
        );
    }
}
