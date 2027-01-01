//! The columns Kusto names itself, and the names it takes (#5200): each verdict
//! and each list of columns was read off the reference parser (12.4.1).

use opentide_core::{Severity, codes};
use opentide_kql::{Dialect, analyze, columns};

/// The columns of `source`'s result, as the column pass knows them.
fn result(source: &str) -> Vec<String> {
    let analysis = columns(source, Dialect::Sentinel);
    let stage = analysis.pipelines.last().and_then(|p| p.stages.last());
    let Some(stage) = stage else {
        panic!("{source}: no stage");
    };
    let columns = &stage.output.columns;
    columns.iter().map(|c| c.name.clone()).collect()
}

fn errors(source: &str) -> Vec<String> {
    analyze(source, Dialect::Sentinel)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect()
}

const SOURCE: &str = "datatable(u:dynamic, C:string, N:long)[]";

#[test]
fn a_bag_is_named_after_its_argument() {
    for (call, name) in [
        ("make_bag(u)", "bag_u"),
        ("make_bag((u))", "bag_u"),
        ("make_bag(u, 5)", "bag_u"),
        ("make_bag_if(u, true)", "bag_u"),
        ("make_bag(u.a)", "bag_u_a"),
        ("make_bag(u['x'])", "bag_u_x"),
        ("make_bag(todynamic(C))", "bag_C"),
        ("make_bag(bag_pack('a', N))", "bag_"),
    ] {
        assert_eq!(result(&format!("{SOURCE} | summarize {call}")), [name]);
    }
    assert_eq!(
        errors(&format!("{SOURCE} | summarize make_bag(u) | project bag_")),
        [codes::KQL_UNKNOWN_COLUMN]
    );
}

#[test]
fn a_function_of_several_values_makes_a_column_for_each() {
    let made = |tail: &str| result(&format!("{SOURCE} | project u, N | {tail}"));
    assert_eq!(
        made("extend series_decompose_anomalies(u, 1.5)"),
        [
            "u",
            "N",
            "series_decompose_anomalies_u_ad_flag",
            "series_decompose_anomalies_u_ad_score",
            "series_decompose_anomalies_u_baseline",
        ]
    );
    assert_eq!(
        made("project series_fft(u.a), N"),
        ["series_fft_u_a_real", "series_fft_u_a_imag", "N"]
    );
    // The names an item gives go to the first values.
    assert_eq!(
        made("project (a, b) = series_periods_detect(u, 1., 2., 3), c = series_ifft(u)"),
        ["a", "b", "c", "series_ifft_u_imag"]
    );
    // An argument with no name of its own.
    assert_eq!(
        made("project series_fft(dynamic([1]))"),
        ["series_fft__real", "series_fft__imag"]
    );
    // In parentheses it is one value, but not where that is assigned.
    assert_eq!(made("project (series_fft(u))"), ["Column1"]);
    assert_eq!(
        made("project a = ((series_fft(u)))"),
        ["a", "series_fft_u_imag"]
    );
    // One value once another call reads it.
    assert_eq!(made("project tostring(series_fft(u))"), ["Column1"]);
}

#[test]
fn print_makes_a_column_for_each_value() {
    for (items, names) in [
        (
            "1, series_fft(dynamic([1])), 5",
            &["print_0", "series_fft__real", "series_fft__imag", "print_2"][..],
        ),
        (
            "a = series_fft(dynamic([1])), 5",
            &["a", "series_fft__imag", "print_1"],
        ),
        ("(series_fft(dynamic([1])))", &["print_0"]),
    ] {
        assert_eq!(result(&format!("print {items} | take 1")), names, "{items}");
    }
    assert_eq!(
        errors("let l = dynamic([1]); print series_fft(l) | project series_fft_l_real"),
        [""; 0]
    );
}

/// How many columns each such function makes, over the whole list.
#[test]
fn every_function_of_several_values_is_counted() {
    for (function, count) in [
        ("series_decompose", 4),
        ("series_decompose_anomalies", 3),
        ("series_decompose_forecast", 4),
        ("series_fft", 2),
        ("series_fit_2lines", 15),
        ("series_fit_line", 6),
        ("series_fit_poly", 5),
        ("series_ifft", 2),
        ("series_periods_detect", 2),
        ("series_periods_validate", 2),
        ("series_stats", 7),
        ("series_stats_dynamic", 1),
        ("series_outliers", 1),
    ] {
        let names = result(&format!("{SOURCE} | project {function}(u)"));
        assert_eq!(names.len(), count, "{function}: {names:?}");
    }
}

/// Kusto numbers a name that is taken: the pass says no more than that the
/// columns are open, so nothing read after it is an error.
#[test]
fn a_taken_name_leaves_the_columns_open() {
    for tail in [
        "extend series_fft(u), series_fft(u) | project series_fft_u_real1",
        "extend series_fft_u_real = 1 | extend series_fft(u) | project series_fft_u_real1",
        "summarize a = series_fft(make_list(N)) | project a, series_fft_list_N_imag",
        "summarize a = (series_fft(make_list(N))) | project a, series_fft_list_N_imag",
        "summarize count() by a = series_fft(u) | project a, series_fft_u_imag",
        "distinct a = series_fft(u) | project a, series_fft_u_imag",
    ] {
        assert_eq!(errors(&format!("{SOURCE} | {tail}")), [""; 0], "{tail}");
    }
}

#[test]
fn a_name_may_start_with_a_digit() {
    for source in [
        "SecurityEvent | project 3plogTime = TimeGenerated | where 3plogTime > ago(1d)",
        "SecurityEvent | extend 3p_observed_Time = TimeGenerated | project 3p_observed_Time",
        "SecurityEvent | summarize 5_Min_Count = dcount(Computer) | where 5_Min_Count > 1",
        "SecurityEvent | summarize 3rdPartyApp = countif(EventID == 1)",
        "SecurityEvent | summarize count() by bin(5Minutebin = TimeGenerated, 5m)",
        "let 3p = 5; SecurityEvent | where EventID == 3p",
        "let 3T = SecurityEvent; 3T | take 1 | union 3T",
        "let 3f = (5x:string) { print 5x }; 3f(\"a\")",
        "print 5x = 1, y = dynamic({}).3p | project-away 5x*",
        "print 5x = 1 | join kind=inner (print 5x = 1) on $left.5x == $right.5x",
        "datatable(5x:int, 6y:string)[1, \"a\"] | project-rename 7z = 5x",
        "SecurityEvent | parse Computer with * \"a\" 3p:string \"b\" *",
    ] {
        assert_eq!(errors(source), [""; 0], "{source}");
    }
    for source in [
        "print 5m = 1",
        "print 1e5 = 1",
        "print 0x1F = 1",
        "print 3.5x = 1",
        "print 5x = 1 | project-away 3*",
        "let 5m = 3; print a = 1",
    ] {
        assert_eq!(errors(source), [codes::KQL_PARSE_ERROR], "{source}");
    }
    assert_eq!(
        errors("print 5x = 1 | project 5y"),
        [codes::KQL_UNKNOWN_COLUMN]
    );
}

#[test]
fn a_join_may_say_where() {
    let with =
        |rest: &str| format!("let m = datatable(P:int, Q:int)[]; print E = 1, Q = 2 | {rest}");
    for rest in [
        "join kind=inner ['m'] where P == E",
        "join m where P == E and Q > 1",
        "join m where $left.E == $right.P | project E, Q, P, Q1",
        "join kind=leftanti (m | take 1) where P == E | project E, Q",
        "join (Nowhere_CL) where Anything == E",
        // A documented table may have gained the column: neither side says it
        // is unknown.
        "join (SigninLogs) where E == MyCustomColumn_s",
    ] {
        assert_eq!(errors(&with(rest)), [""; 0], "{rest}");
    }
    for (rest, code) in [
        // A column of neither side, and one of the other side alone.
        ("join m where P == R", codes::KQL_UNKNOWN_COLUMN),
        ("join m where $right.E == 1", codes::KQL_UNKNOWN_COLUMN),
        // `on` still wants its key on both sides.
        ("join m on E", codes::KQL_UNKNOWN_COLUMN),
        ("lookup m where P == E", codes::KQL_PARSE_ERROR),
        ("join m where", codes::KQL_PARSE_ERROR),
        // One predicate, not a list as after `on`.
        ("join m where P == E, Q == 2", codes::KQL_PARSE_ERROR),
        ("join m", codes::KQL_PARSE_ERROR),
    ] {
        assert_eq!(errors(&with(rest)), [code], "{rest}");
    }
}

/// The right side's `a` is `a2` where that side has an `a1` too, whichever comes first, and a
/// key that `lookup` leaves out holds its name all the same. A join that keeps one side's rows
/// has its columns alone (#5963, #5969).
#[test]
fn a_join_names_the_columns_of_its_right_side_as_kusto_does() {
    let with = |rest: &str| {
        format!(
            "let l = datatable(k:long, a:long)[]; let r = datatable(k:long, a:long, a1:long)[]; l | {rest}"
        )
    };
    for rest in [
        "join kind=inner r on k | project k1, a, a1, a2",
        "join kind=inner (r | project a1, a, k) on k | project k1, a, a1, a2",
        "lookup r on k | project k, a, a1, a2",
        "lookup r on $left.k == $right.a1 | project k1, a2",
        "join kind=anti r on k | project k, a",
        "join kind=rightanti r on k | project k, a, a1",
    ] {
        assert_eq!(errors(&with(rest)), [""; 0], "{rest}");
    }
    for rest in [
        "join kind=inner r on k | project a11",
        "lookup r on k | project k1",
        "lookup r on $left.k == $right.a1 | project a1",
        "join kind=leftanti r on k | project k1",
        "join kind=anti r on k | project k1",
        "join kind=rightanti r on k | project k1",
    ] {
        assert_eq!(errors(&with(rest)), [codes::KQL_UNKNOWN_COLUMN], "{rest}");
    }
}

/// A timespan written wrong is a name, which no table of a service has.
#[test]
fn a_mistyped_timespan_is_an_unknown_column() {
    for (text, meant) in [
        ("5mins", Some("5min")),
        ("5M", Some("5m")),
        ("1D", Some("1d")),
        ("2Hours", Some("2hours")),
        ("5weeks", None),
        ("3x", None),
    ] {
        for query in [
            format!("SigninLogs | where TimeGenerated > ago({text})"),
            format!("SigninLogs | join (AuditLogs) where TimeGenerated > ago({text})"),
        ] {
            let found = analyze(&query, Dialect::Sentinel).diagnostics;
            let found: Vec<_> = found
                .iter()
                .filter(|d| d.code == codes::KQL_UNKNOWN_COLUMN)
                .collect();
            assert_eq!(found.len(), 1, "{query}: {found:?}");
            assert_eq!(found[0].suggestion.as_deref(), meant, "{query}");
        }
    }
}

#[test]
fn a_literal_table_may_have_no_columns() {
    for source in [
        "datatable() []",
        "datatable( ) [ ] | extend a = 1 | project a",
        "externaldata() [\"https://example.com/a.csv\"]",
    ] {
        assert_eq!(errors(source), [""; 0], "{source}");
    }
    for source in ["datatable()", "datatable []", "let f = (x:()) { x }; f(1)"] {
        assert_eq!(errors(source), [codes::KQL_PARSE_ERROR], "{source}");
    }
}
