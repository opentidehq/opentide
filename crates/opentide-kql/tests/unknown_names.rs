//! A bare name that names nothing (#3442): Kusto rejects it (KS142 in a
//! scalar, KS204 as a table), and the engine reports it wherever it can be
//! sure: a name that is a column, a `let` name or a parameter in another case
//! (KQL's names are case-sensitive), and any name where the columns are all
//! known, `print`'s own items included, which read no table. Where a table may
//! have columns the catalog does not list, or none are known, it stays
//! silent. Each row was checked against the KQL oracle (scripts/engine/oracles).

use opentide_core::{Severity, codes};
use opentide_kql::{Dialect, analyze};

/// An error's code and its suggestion.
type Finding = (&'static str, Option<&'static str>);

/// Each query and its one error; `None` for none.
const NAMES: &[(&str, Option<Finding>)] = &[
    // `print` reads no table: a name there is a binding or nothing.
    ("print y", Some((codes::KQL_UNKNOWN_COLUMN, None))),
    (
        "let X = 1; print x",
        Some((codes::KQL_UNKNOWN_COLUMN, Some("X"))),
    ),
    (
        "let X = 1; print y",
        Some((codes::KQL_UNKNOWN_COLUMN, None)),
    ),
    (
        "let X = 1; print toupper(x)",
        Some((codes::KQL_UNKNOWN_COLUMN, Some("X"))),
    ),
    // A `print` item cannot read the one before it.
    (
        "print a = 1, b = a + 1",
        Some((codes::KQL_UNKNOWN_COLUMN, None)),
    ),
    // A binding in another case, where the columns are all known. A
    // documented table may have columns its reference does not list yet: there
    // the binding is no evidence, and only a column in another case is.
    (
        "let X = 1; datatable(A:long)[1] | where A == x",
        Some((codes::KQL_UNKNOWN_COLUMN, Some("X"))),
    ),
    ("let X = 1; SecurityEvent | where EventID == x", None),
    (
        "let newcol = \"x\"; SecurityEvent | where NewCol == newcol",
        None,
    ),
    (
        "let X = 1; SecurityEvent | where eventID == X",
        Some((codes::KQL_UNKNOWN_COLUMN, Some("EventID"))),
    ),
    // A column in another case.
    (
        "datatable(A:long)[1] | where a == 1",
        Some((codes::KQL_UNKNOWN_COLUMN, Some("A"))),
    ),
    (
        "let T = datatable(A:long)[1]; T | where a == 1",
        Some((codes::KQL_UNKNOWN_COLUMN, Some("A"))),
    ),
    (
        "print x = 1 | where X == 1",
        Some((codes::KQL_UNKNOWN_COLUMN, Some("x"))),
    ),
    (
        "range i from 1 to 3 step 1 | where I > 1",
        Some((codes::KQL_UNKNOWN_COLUMN, Some("i"))),
    ),
    (
        "datatable(A:long)[1] | extend B = 1 | where b == 1",
        Some((codes::KQL_UNKNOWN_COLUMN, Some("B"))),
    ),
    // A tabular `let` name in another case is no table (KS204).
    (
        "let T = datatable(A:long)[1]; t | take 1",
        Some((codes::KQL_TABLE_MISSPELT, Some("T"))),
    ),
    (
        "let X = view() { print 1 }; print 1 | union x",
        Some((codes::KQL_TABLE_MISSPELT, Some("X"))),
    ),
    // Only a binding in scope where the name is: not the `let` being
    // defined, a later one, nor one inside another function's body. Each name
    // may be a function the workspace saved (#3442's review).
    (
        "let failedSignins = FailedSignins | take 1; failedSignins | take 1",
        None,
    ),
    ("let Signins = signins | take 1; Signins", None),
    (
        "let f = () { let logons = SecurityEvent; logons }; Logons | take 1",
        None,
    ),
    (
        "let f = () { Logons | take 1 }; let logons = SecurityEvent; f()",
        None,
    ),
    (
        "let f = () { let logons = SecurityEvent; Logons }; f()",
        Some((codes::KQL_TABLE_MISSPELT, Some("logons"))),
    ),
    // Where the engine cannot be sure, or the name is right: silent. The pass
    // does not know the columns of a function's body (Kusto rejects this one).
    ("let f = (Xy:long) { Xy + xy }; print f(1)", None),
    ("SecurityEvent | where EventID == x", None),
    ("let X = 1; Foo_CL | where x == 1", None),
    ("print now()", None),
    ("print t = typeof(long)", None),
    ("let p = 1; print p", None),
    ("declare query_parameters(P:string); print P", None),
    ("let f = (a:long) { print a }; f(1)", None),
    ("let f = () { 1 }; print f", None),
    ("print x = 1, y = 2", None),
    (
        "print strcat(\"a\", \"b\"), bin(now(), 1h), iff(true, 1, 2), dynamic({\"a\":1})",
        None,
    ),
    (
        "print x = range(1, 3, 1), v = pack(\"a\", 1), totimespan(1d), ago(1d)",
        None,
    ),
    (
        "print case(true, 1, 2), tostring(datetime(2020-01-01))",
        None,
    ),
    (
        "let T = datatable(A:long)[1]; print toscalar(T | count)",
        None,
    ),
    ("let X = 1; let f = (x:long) { x + X }; print f(2)", None),
    ("print d = dynamic({\"a\":1}) | extend b = d.a", None),
    ("print x = 1 | extend y = x * 2 | project y", None),
    (
        "let T = datatable(A:long)[1]; T | join kind=inner (T) on $left.A == $right.A",
        None,
    ),
    ("let d = dynamic([1,2]); print d[0]", None),
    ("print pi(), e = exp(1)", None),
    ("print x = 1 | where x > 0 | summarize count() by x", None),
    (
        "let Threshold = 3; datatable(A:long)[1] | where A > Threshold",
        None,
    ),
    (
        "let D = datatable(A:long)[1]; let f = (T:(A:long)) { T | where A > 0 }; f(D)",
        None,
    ),
    (
        "print series = series_fir(dynamic([1,2,3]), dynamic([1]))",
        None,
    ),
    ("print x = 1 | as T | where x == 1", None),
];

#[test]
fn a_bare_name_that_names_nothing_is_reported_where_kusto_rejects_it() {
    for (query, expected) in NAMES {
        let found: Vec<(String, Option<String>)> = analyze(query, Dialect::Sentinel)
            .diagnostics
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| (d.code, d.suggestion))
            .collect();
        let expected: Vec<(String, Option<String>)> = expected
            .iter()
            .map(|(code, suggestion)| ((*code).to_string(), suggestion.map(str::to_string)))
            .collect();
        assert_eq!(found, expected, "{query}");
    }
}

/// The messages say why: a case-sensitive name, or `print`'s lack of input.
#[test]
fn the_messages_say_what_the_name_is_not() {
    let message = |query: &str| {
        analyze(query, Dialect::Sentinel)
            .diagnostics
            .into_iter()
            .find(|d| d.severity == Severity::Error)
            .map(|d| d.message)
    };
    assert_eq!(
        message("print y").as_deref(),
        Some("'y' is not a `let` name or a function, and `print` reads no table")
    );
    assert_eq!(
        message("let X = 1; print x").as_deref(),
        Some(
            "'x' is not a `let` name or a function, and `print` reads no table; \
             KQL names are case-sensitive: did you mean 'X'?"
        )
    );
    assert_eq!(
        message("let X = 1; SecurityEvent | where eventID == X").as_deref(),
        Some(
            "'eventID' is not a column of SecurityEvent; \
             KQL names are case-sensitive: did you mean 'EventID'?"
        )
    );
    // After `print`, its columns: the name is no column of them.
    assert_eq!(
        message("print x = 1 | where y == 1").as_deref(),
        Some("'y' is not a column of the print")
    );
    assert_eq!(
        message("let T = datatable(A:long)[1]; t | take 1").as_deref(),
        Some(
            "'t' is not a table or a `let` name; \
             KQL names are case-sensitive: did you mean 'T'?"
        )
    );
}

/// A name the workspace declares, by that name, in `visibility.toml` is its
/// own: in an expression, a function it saved, called without parentheses; as a
/// table, its table or function, whatever binding is in another case. A
/// pattern names tables: a table there, but no function (#3442's review).
#[test]
fn a_name_the_workspace_declares_is_its_own() {
    let errors = |names: &[&str], query: &str| {
        let toml = names
            .iter()
            .map(|n| format!("[[logsources]]\nname = \"{n}\"\nsystem = \"sentinel\"\n"))
            .collect::<Vec<_>>()
            .concat();
        let datasets = opentide_core::datasets::DeclaredDatasets::from_visibility(&toml)
            .expect("a visibility.toml");
        let _scope = opentide_core::datasets::scope_thread(Some(datasets));
        analyze(query, Dialect::Sentinel)
            .diagnostics
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code)
            .collect::<Vec<_>>()
    };
    let none: Vec<String> = Vec::new();
    let unknown = vec![codes::KQL_UNKNOWN_COLUMN.to_string()];
    let misspelt = vec![codes::KQL_TABLE_MISSPELT.to_string()];
    assert_eq!(errors(&["GetThreshold"], "print GetThreshold"), none);
    assert_eq!(errors(&["Get*"], "print GetThreshold"), unknown);
    assert_eq!(errors(&["SecurityEvent"], "print GetThreshold"), unknown);
    let after = "print x = 1 | where GetThreshold > 0";
    assert_eq!(errors(&["GetThreshold"], after), none);
    assert_eq!(errors(&["SecurityEvent"], after), unknown);
    let table = "let logons = SecurityEvent; Logons | take 1";
    assert_eq!(errors(&["Logons"], table), none);
    assert_eq!(errors(&["Log*"], table), none);
    assert_eq!(errors(&["SecurityEvent"], table), misspelt);
}
