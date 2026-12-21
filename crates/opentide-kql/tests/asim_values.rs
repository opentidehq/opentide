//! The enumerated values of ASIM columns (`kql_unknown_value`) and the
//! parameters of ASIM parsers (`kql_asim_parameter`), #4131.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::cast_possible_truncation,
    clippy::string_slice,
    reason = "a test: a panic is a failed test"
)]

use opentide_core::{Diagnostic, Position, Severity, codes};
use opentide_kql::{Dialect, analyze, catalog, hover};

fn found(src: &str, code: &str) -> Vec<Diagnostic> {
    analyze(src, Dialect::Sentinel)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == code)
        .collect()
}

fn values(src: &str) -> Vec<Diagnostic> {
    found(src, codes::KQL_UNKNOWN_VALUE)
}

fn parameters(src: &str) -> Vec<Diagnostic> {
    found(src, codes::KQL_ASIM_PARAMETER)
}

fn hover_at(src: &str, needle: &str, nth: usize) -> String {
    let offset = src.match_indices(needle).nth(nth).expect("needle").0 + 1;
    let before = &src[..offset];
    let line = before.matches('\n').count() as u32;
    let col = before.rsplit('\n').next().unwrap().chars().count() as u32;
    let offset = opentide_core::position_to_offset(src, Position::new(line, col));
    hover(src, offset, Dialect::Sentinel).expect("hover")
}

// --- the catalog

#[test]
fn the_catalog_enumerates_the_values_asim_documents() {
    let asim = catalog::asim();
    for schema in [
        "NetworkSession",
        "Dns",
        "Authentication",
        "FileEvent",
        "WebSession",
    ] {
        // The order is the schema's own (the CSV lists `Failure` before
        // `Partial` for some).
        let mut result = asim.values(schema, "EventResult").to_vec();
        result.sort();
        assert_eq!(result, ["Failure", "NA", "Partial", "Success"], "{schema}");
        let mut severity = asim.values(schema, "EventSeverity").to_vec();
        severity.sort();
        assert_eq!(
            severity,
            ["High", "Informational", "Low", "Medium"],
            "{schema}"
        );
    }
    assert_eq!(
        asim.values("Authentication", "EventType"),
        ["Logon", "Logoff", "Elevate"]
    );
    assert!(
        asim.values("NetworkSession", "DvcAction")
            .contains(&"Drop ICMP".to_string())
    );
    assert!(
        asim.values("Authentication", "ActorUserIdType")
            .contains(&"AADID".to_string())
    );
    // A column the schema does not enumerate, a schema's own row that does
    // not (it replaces the common one), and a name that is neither.
    assert!(asim.values("NetworkSession", "DstIpAddr").is_empty());
    assert!(asim.values("AlertEvent", "EventResult").is_empty());
    assert!(asim.values("NoSuchSchema", "EventResult").is_empty());
    assert!(asim.values("Dns", "NoSuchColumn").is_empty());
}

#[test]
fn no_enumerated_value_is_empty_a_placeholder_or_repeated() {
    for schema in catalog::asim().schemas.values() {
        for column in &schema.columns {
            let mut seen = std::collections::BTreeSet::new();
            for value in &column.values {
                let at = format!("{}.{}", schema.name, column.name);
                assert!(
                    !value.is_empty() && value != "Placeholder",
                    "{at}: {value:?}"
                );
                assert_eq!(value.trim(), value, "{at}");
                assert!(seen.insert(value), "{at}: {value} twice");
            }
        }
    }
}

#[test]
fn a_one_value_list_is_kept_only_for_the_event_schema_and_type() {
    // `ASimTester.csv` lists one example value for columns the schema leaves open:
    // `AlertEvent.RegistryValueType` (`Reg_Expand_Sz`), `AuditEvent.ValueType` (`Other`).
    // They are not enumerations; the catalogue drops them (#4131).
    let asim = catalog::asim();
    assert!(asim.values("AlertEvent", "RegistryValueType").is_empty());
    assert!(asim.values("AuditEvent", "ValueType").is_empty());
    // A schema with a single event type is legitimate, as is the schema's own name.
    assert_eq!(asim.values("AlertEvent", "EventType"), ["Alert"]);
    assert_eq!(asim.values("AlertEvent", "EventSchema"), ["AlertEvent"]);
    // No other column of the catalogue is a list of one.
    for schema in asim.schemas.values() {
        for column in &schema.columns {
            assert!(
                column.values.len() != 1 || ["EventSchema", "EventType"].contains(&&*column.name),
                "{}.{}: {:?}",
                schema.name,
                column.name,
                column.values
            );
        }
    }
}

#[test]
fn a_registry_value_type_other_than_reg_expand_sz_is_not_reported() {
    for value in ["Reg_Sz", "Reg_Expand_Sz", "Reg_Dword"] {
        let src = format!("_Im_AlertEvent | where RegistryValueType == \"{value}\"");
        assert!(values(&src).is_empty(), "{value}");
    }
    assert!(values("_Im_AuditEvent | where ValueType == \"Reg_Sz\"").is_empty());
}

// --- kql_unknown_value

#[test]
fn a_misspelt_value_is_a_warning_with_the_value_it_misspells() {
    let src = "_Im_Authentication | where EventResult == \"Sucess\"";
    let d = values(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].severity, Severity::Warning);
    assert_eq!(d[0].suggestion.as_deref(), Some("\"Success\""));
    assert!(d[0].message.contains("`EventResult`"), "{}", d[0].message);
    assert!(d[0].message.contains("`Failure`"), "{}", d[0].message);
    assert!(
        d[0].message.contains("Authentication schema"),
        "{}",
        d[0].message
    );
    // The warning covers the literal, so a fix replaces it whole.
    let start = src.find("\"Sucess\"").unwrap() as u32;
    assert_eq!(d[0].range.start.character, start);
    assert_eq!(d[0].range.end.character, start + 8);
}

#[test]
fn a_value_asim_lists_is_not_reported() {
    for value in ["Success", "Partial", "Failure", "NA"] {
        let src = format!("_Im_Authentication | where EventResult == \"{value}\"");
        assert!(values(&src).is_empty(), "{value}");
    }
    assert!(
        values("_Im_Authentication | where EventType in (\"Logon\", \"Logoff\", \"Elevate\")")
            .is_empty()
    );
    // A value with a space.
    assert!(values("_Im_NetworkSession | where DvcAction == \"Drop ICMP\"").is_empty());
}

#[test]
fn a_value_is_exact_for_equality_and_in_and_ignores_case_for_the_tilde_forms() {
    let wrong_case = values("_Im_Authentication | where EventResult == \"success\"");
    assert_eq!(wrong_case.len(), 1, "{wrong_case:?}");
    assert!(wrong_case[0].message.contains("case-sensitive"));
    assert_eq!(wrong_case[0].suggestion.as_deref(), Some("\"Success\""));
    assert_eq!(
        values("_Im_Authentication | where EventResult in (\"success\")").len(),
        1
    );
    assert_eq!(
        values("_Im_Authentication | where EventResult != \"success\"").len(),
        1
    );
    assert_eq!(
        values("_Im_Authentication | where EventResult !in (\"success\")").len(),
        1
    );
    for op in ["=~", "!~"] {
        let src = format!("_Im_Authentication | where EventResult {op} \"success\"");
        assert!(values(&src).is_empty(), "{op}");
    }
    for op in ["in~", "!in~"] {
        let src = format!("_Im_Authentication | where EventResult {op} (\"success\", \"NA\")");
        assert!(values(&src).is_empty(), "{op}");
    }
    // The tilde forms still report a word that is no value, whatever its case.
    assert_eq!(
        values("_Im_Authentication | where EventResult =~ \"sucess\"").len(),
        1
    );
    assert_eq!(
        values("_Im_Authentication | where EventResult !in~ (\"sucess\", \"NA\")").len(),
        1
    );
}

#[test]
fn each_unknown_string_of_a_set_is_reported_once() {
    let d = values("_Im_Authentication | where EventResult in (\"Success\", \"Failur\", \"Nope\")");
    assert_eq!(d.len(), 2, "{d:?}");
    assert_eq!(d[0].suggestion.as_deref(), Some("\"Failure\""));
    // No value is near `Nope`: reported, with nothing to suggest.
    assert_eq!(d[1].suggestion, None);
    assert!(d[1].message.contains("\"Nope\""));
}

#[test]
fn the_literal_may_come_first() {
    let d = values("_Im_Authentication | where \"Sucess\" == EventResult");
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].suggestion.as_deref(), Some("\"Success\""));
}

#[test]
fn the_check_follows_each_column_of_each_schema() {
    // EventType belongs to the schema the parser returns.
    assert_eq!(
        values("_Im_Authentication | where EventType == \"Query\"").len(),
        1
    );
    assert!(values("_Im_Dns | where EventType == \"Query\"").is_empty());
    assert_eq!(values("_Im_Dns | where EventType == \"Logon\"").len(), 1);
    // Other forms of the parser.
    assert_eq!(
        values("imAuthentication | where EventResult == \"Sucess\"").len(),
        1
    );
    assert_eq!(
        values("_ASim_Authentication | where EventResult == \"Sucess\"").len(),
        1
    );
    // After other operators the column still comes from the parser: a
    // `summarize ... by` keeps the column and its values.
    assert_eq!(
        values("_Im_Authentication | summarize count() by EventResult | where EventResult == \"Sucess\"").len(),
        1
    );
    assert_eq!(
        values("_Im_Authentication | where TimeGenerated > ago(1d) | where EventSeverity == \"Critical\"").len(),
        1
    );
}

#[test]
fn a_column_the_query_remade_is_not_checked() {
    for src in [
        "_Im_Authentication | extend EventResult = tostring(EventOriginalResultDetails) | where EventResult == \"Sucess\"",
        "_Im_Authentication | project-rename Result = EventResult | where Result == \"Sucess\"",
        "_Im_Authentication | project EventResult = EventOriginalResultDetails | where EventResult == \"Sucess\"",
        "_Im_Authentication | extend EventResult = strcat(EventResult, \"x\") | where EventResult == \"Sucessx\"",
        "_Im_Authentication | project-rename Other = EventType, EventType = EventResult | where EventType == \"Success\"",
    ] {
        assert!(values(src).is_empty(), "{src}");
    }
}

#[test]
fn a_column_two_asim_schemas_share_is_not_checked_after_a_union() {
    // `NetworkSession` is a value of one EventType and not the other's.
    let one = "union _Im_Dns, _Im_NetworkSession | where EventType == \"NetworkSession\"";
    assert!(values(one).is_empty(), "{:?}", values(one));
    // Legs of one schema keep it.
    let same = "union _Im_Dns, imDns | where EventType == \"Querry\"";
    assert_eq!(values(same).len(), 1);
}

#[test]
fn only_a_column_with_enumerated_values_of_an_asim_parser_is_checked() {
    for src in [
        // Not ASIM.
        "SigninLogs | where ResultType == \"Sucess\"",
        "SecurityEvent | where EventID == \"Sucess\"",
        // ASIM, no enumeration.
        "_Im_Authentication | where TargetUsername == \"Sucess\"",
        // The schema's own row has no values (it replaces the common one).
        "_Im_AlertEvent | where EventResult == \"Sucess\"",
        // A parser the catalog lists no schema of, a table, a function of the query.
        "let f = () { print EventResult = \"x\" }; f() | where EventResult == \"Sucess\"",
        "datatable(EventResult: string)[\"a\"] | where EventResult == \"Sucess\"",
    ] {
        assert!(values(src).is_empty(), "{src}");
    }
}

#[test]
fn what_is_not_a_plain_string_is_left_alone() {
    for src in [
        // The empty string: a test for an unset column.
        "_Im_Authentication | where EventResult == \"\"",
        "_Im_Authentication | where EventResult in (\"\", \"Success\")",
        // Numbers, other columns, calls, a set built by a query, a `let`.
        "_Im_Authentication | where EventResult == 1",
        "_Im_Authentication | where EventResult == EventType",
        "_Im_Authentication | where EventResult == tostring(EventType)",
        "_Im_Authentication | where EventResult in (tolower(\"Sucess\"))",
        "_Im_Authentication | where EventResult in (_Im_Dns | project EventType)",
        "let EventResult = \"x\"; _Im_Authentication | where EventResult == \"Sucess\"",
        // Other operators.
        "_Im_Authentication | where EventResult has \"Suc\"",
        "_Im_Authentication | where EventResult startswith \"Suc\"",
        "_Im_Authentication | where EventResult matches regex \"Suc.*\"",
    ] {
        assert!(values(src).is_empty(), "{src}: {:?}", values(src));
    }
}

#[test]
fn a_long_list_is_cut_in_the_message() {
    let d = values("_Im_Authentication | where EventResultDetails == \"Nonsense\"");
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.ends_with("...)"), "{}", d[0].message);
    assert!(d[0].message.contains("`No such user or password`"));
}

#[test]
fn a_list_of_eight_values_is_whole_and_one_of_nine_is_cut() {
    // ActorUserType has eight values in the Authentication schema.
    let eight = values("_Im_Authentication | where ActorUserType == \"Nonsense\"");
    assert_eq!(eight.len(), 1, "{eight:?}");
    assert!(
        eight[0].message.ends_with("`Other`)"),
        "{}",
        eight[0].message
    );
    // The UserManagement schema's EventType has more: the message names the
    // column and eight values, then an ellipsis.
    let many = values("_Im_UserManagement | where EventType == \"Nonsense\"");
    assert_eq!(many.len(), 1, "{many:?}");
    assert!(many[0].message.ends_with(", ...)"), "{}", many[0].message);
    assert_eq!(
        many[0].message.matches('`').count(),
        2 * (1 + 8),
        "{}",
        many[0].message
    );
}

#[test]
fn a_value_is_not_reported_for_a_query_that_does_not_parse() {
    assert!(values("_Im_Authentication | where EventResult == \"Sucess\" |").is_empty());
}

#[test]
fn hover_on_an_enumerated_column_lists_its_values() {
    let md = hover_at(
        "_Im_Authentication | where EventResult == \"Success\"",
        "EventResult",
        0,
    );
    assert!(
        md.contains("Values: `Success`, `Failure`, `Partial`, `NA`."),
        "{md}"
    );
    let plain = hover_at(
        "_Im_Authentication | where TargetUsername == \"x\"",
        "TargetUsername",
        0,
    );
    assert!(!plain.contains("Values:"), "{plain}");
    // A column the query remade lists none.
    let remade = hover_at(
        "_Im_Authentication | extend EventResult = \"x\" | where EventResult == \"x\"",
        "EventResult",
        1,
    );
    assert!(!remade.contains("Values:"), "{remade}");
}

// --- kql_asim_parameter

#[test]
fn an_unknown_parameter_is_an_error_with_the_one_it_misspells() {
    let src = "_Im_Dns(starttime=ago(1d), domain_has_anyy=dynamic([\"a.com\"]))";
    let d = parameters(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].severity, Severity::Error);
    assert_eq!(d[0].suggestion.as_deref(), Some("domain_has_any"));
    assert!(d[0].message.contains("`domain_has_anyy`"));
    assert!(d[0].message.contains("`_Im_Dns`"));
    let start = src.find("domain_has_anyy").unwrap() as u32;
    assert_eq!(d[0].range.start.character, start);
    assert_eq!(d[0].range.end.character, start + 15);
}

#[test]
fn parameter_names_are_case_sensitive() {
    let d = parameters("_Im_Dns(StartTime=ago(1d))");
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].suggestion.as_deref(), Some("starttime"));
    assert!(d[0].message.contains("case-sensitive"));
}

#[test]
fn a_parameter_no_name_is_near_is_not_reported() {
    // The catalog is pinned and Microsoft adds parameters to its parsers: a
    // name that misspells none of the known ones may be a newer one.
    for src in [
        "_Im_Dns(zzzzzzzz=1)",
        "_Im_Dns(nope=1)",
        "_Im_Dns(some_new_parameter=dynamic([]))",
        // Three edits from `starttime`: past the threshold.
        "_Im_Dns(stxxxtime=ago(1d))",
        // Two edits, but not less than half the name.
        "_Im_Dns(pxcx=true)",
    ] {
        assert!(parameters(src).is_empty(), "{src}: {:?}", parameters(src));
    }
    // The boundary: two edits on a long name is a near miss.
    let d = parameters("_Im_Dns(stxxttime=ago(1d))");
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].suggestion.as_deref(), Some("starttime"));
}

#[test]
fn a_call_that_matches_the_parser_is_clean() {
    for src in [
        "_Im_Dns",
        "_Im_Dns()",
        "_Im_Dns(starttime=ago(1d), endtime=now())",
        "_Im_Dns(starttime=datetime(2024-01-01), pack=true)",
        "_Im_Dns(domain_has_any=dynamic([\"a.com\"]), eventtype=\"Query\")",
        // A `dynamic` parameter takes a scalar.
        "_Im_Dns(domain_has_any=\"a.com\")",
        "_Im_NetworkSession(dstportnumber=22, pack=false)",
        "_Im_NetworkSession(dvcaction=dynamic([\"Drop\"]), eventresult=\"Success\")",
        "imDns(starttime=ago(1d))",
        "_ASim_Dns(pack=true)",
        "vimDnsMicrosoftOMS(disabled=false)",
        // A value that is not a literal is not checked.
        "let t = ago(1d); _Im_Dns(starttime=t)",
        "_Im_Dns(starttime=todatetime(\"2024-01-01\"))",
    ] {
        assert!(parameters(src).is_empty(), "{src}: {:?}", parameters(src));
    }
}

#[test]
fn a_literal_of_the_wrong_kind_is_an_error() {
    for (src, param) in [
        ("_Im_Dns(starttime=\"2024-01-01\")", "starttime"),
        ("_Im_Dns(pack=\"true\")", "pack"),
        ("_Im_Dns(pack=1)", "pack"),
        ("_Im_Dns(starttime=5)", "starttime"),
        ("_Im_Dns(eventtype=true)", "eventtype"),
        ("_Im_NetworkSession(dstportnumber=\"22\")", "dstportnumber"),
        ("_Im_NetworkSession(dstportnumber=true)", "dstportnumber"),
    ] {
        let d = parameters(src);
        assert_eq!(d.len(), 1, "{src}: {d:?}");
        assert_eq!(d[0].severity, Severity::Error);
        assert!(
            d[0].message.contains(&format!("`{param}`")),
            "{}",
            d[0].message
        );
        assert_eq!(d[0].suggestion, None);
    }
    // The error covers the literal.
    let src = "_Im_Dns(starttime=\"2024-01-01\")";
    let d = parameters(src);
    assert_eq!(d[0].range.start.character, src.find('"').unwrap() as u32);
}

#[test]
fn positional_arguments_have_the_parameter_at_their_place() {
    assert!(parameters("_Im_Dns(ago(1d), now())").is_empty());
    assert!(parameters("_ASim_Dns(true)").is_empty());
    let extra = parameters("_ASim_Dns(true, true)");
    assert_eq!(extra.len(), 1, "{extra:?}");
    assert!(
        extra[0].message.contains("argument 2"),
        "{}",
        extra[0].message
    );
    assert!(extra[0].message.contains("takes 1"), "{}", extra[0].message);
    // The ninth parameter of `_Im_Dns` is the last.
    let nine = "_Im_Dns(ago(1d), now(), \"1.1.1.1\", dynamic([]), \"NOERROR\", \"1.1.1.1\", dynamic([]), \"Query\", true)";
    assert!(parameters(nine).is_empty(), "{:?}", parameters(nine));
    let ten = nine.replace("true)", "true, true)");
    assert_eq!(parameters(&ten).len(), 1);
    // A positional literal is checked against its own parameter.
    let wrong = parameters("_Im_Dns(\"2024-01-01\")");
    assert_eq!(wrong.len(), 1, "{wrong:?}");
    assert!(wrong[0].message.contains("`starttime`"));
}

#[test]
fn each_call_is_read_once_wherever_it_is() {
    assert_eq!(parameters("union _Im_Dns(packk=true), imDns").len(), 1);
    assert_eq!(
        parameters("let t = _Im_Dns(packk=true); t | take 1").len(),
        1
    );
    assert_eq!(
        parameters("_Im_Dns(packk=true) | join (imDns(endtimee=now())) on EventType").len(),
        2
    );
    assert_eq!(parameters("_Im_Dns(packk=true, endtimee=now())").len(), 2);
}

#[test]
fn a_parser_that_lists_no_parameters_or_is_not_one_is_not_checked() {
    // The catalog has no parameters for these (an empty parser, a source parser
    // only a unifying parser names), so none is unknown.
    for src in [
        "_Im_Dns_Empty(packk=1)",
        "_Im_ProcessEvent_Empty(packk=1, 2)",
        "SomeWorkspaceFunction(packk=1)",
        // The name is a `let`: its parameters are the query's own.
        "let _Im_Dns = (x: string) { print x }; _Im_Dns(packk=true)",
        "let _Im_Dns = (x: string) { print x }; _Im_Dns(\"a\", \"b\")",
        // Not Sentinel's: no ASIM.
    ] {
        assert!(parameters(src).is_empty(), "{src}: {:?}", parameters(src));
    }
    let defender = analyze("_Im_Dns(packk=true)", Dialect::Defender)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == codes::KQL_ASIM_PARAMETER)
        .count();
    assert_eq!(defender, 0);
}

#[test]
fn a_call_in_a_query_that_does_not_parse_is_not_checked() {
    assert!(parameters("_Im_Dns(packk=true) |").is_empty());
}
