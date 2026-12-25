//! The Kusto Query Language.

use std::collections::BTreeSet;

use opentide_kql::{Catalog, Dialect};
use opentide_lower::kql;
use opentide_lower::session::{Lowered, Refused};

use crate::common;

/// The table `D` that the measured cases read.
const TABLE: &str = include_str!("../cases/kql.table.kql");

fn lower(query: &str) -> Result<Lowered, Refused> {
    kql::lower(query, Dialect::Sentinel)
}

#[test]
fn cases() {
    common::cases(kql::profile().unwrap(), |case| {
        if case.with == "D" {
            lower(&format!("{TABLE}{}", case.query))
        } else {
            lower(&case.query)
        }
    });
}

#[test]
fn corpus() {
    // The queries, but those that do not parse and the control commands, of the parser's own corpus and of public rules.
    let mut queries = Vec::new();
    for folder in ["corpus/kql", "conformance/external/kql"] {
        let folder = common::root().join("crates/testdata").join(folder);
        for entry in std::fs::read_dir(&folder).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            let none = ["invalid", "broken", "control_command"];
            if path.extension().is_some_and(|e| e == "kql")
                && !none.iter().any(|n| name.contains(n))
            {
                queries.push((name, std::fs::read_to_string(&path).unwrap()));
            }
        }
    }
    queries.sort();
    common::corpus(kql::profile().unwrap(), &queries, lower);
}

#[test]
fn census() {
    let catalog = Catalog::for_workspace(Dialect::Sentinel, "");
    let named =
        |of: &'static str, names: BTreeSet<String>| names.into_iter().map(move |name| (of, name));
    // A function's row may be one for each count of its arguments.
    let profile = kql::profile().unwrap();
    let known = |name: &String| {
        ["function", "aggregate"].iter().any(|of| {
            profile.row(of, name).is_some()
                || (0..6).any(|n| profile.row(of, &format!("{name}::{n}")).is_some())
        })
    };
    let without: Vec<String> = catalog
        .function_names()
        .into_iter()
        .filter(|name| !known(name))
        .collect();
    assert!(without.is_empty(), "no row: {without:?}");
    let catalogue = named("stage", catalog.operator_names().into_iter().collect())
        .chain(named(
            "operator",
            catalog
                .scalar_operators
                .iter()
                .map(|o| o.name.clone())
                .collect(),
        ))
        .chain(named(
            "plugin",
            catalog.plugins.iter().map(|o| o.name.clone()).collect(),
        ));
    common::census(profile, catalogue, &[]);
}

/// What is too deep or too large for a module is a box of its own, and what
/// goes round is not followed: none of these overflows the stack or takes
/// longer than a real query.
#[test]
fn a_hostile_query_gives_a_module_or_a_reason() {
    let nested = |open: &str, close: &str, n: usize| {
        format!("T | extend x = {}a{}", open.repeat(n), close.repeat(n))
    };
    let mut doubles = "let f0 = (x: long) { x };\n".to_owned();
    for n in 1..40 {
        let last = n - 1;
        doubles += &format!("let f{n} = (x: long) {{ f{last}(x) + f{last}(x) }};\n");
    }
    let queries = [
        format!("T | extend x = a{}", " + a".repeat(5000)),
        format!("T | extend x = a{}", " * a".repeat(5000)),
        format!("T | extend x = 1{}", " + 1".repeat(5000)),
        format!("T | where a == 1{}", " and a == 1".repeat(1000)),
        format!("T{}", " | extend a = a + 1".repeat(1000)),
        nested("iff(b == 1, 1, ", ")", 150),
        nested("replace_string(", ", 'b', 'c')", 30),
        nested("strcat('x', ", ")", 100),
        format!("{doubles}T | extend y = f39(a)"),
        format!("{}T{}", "(".repeat(100), " | where a == 1)".repeat(100)),
        "let f = (x: long) { f(x) }; T | extend y = f(a)".to_owned(),
        format!("T | where a > {}d", "9".repeat(38)),
    ];
    for query in queries {
        let start: String = query.chars().take(60).collect();
        let lowered = lower(&query).unwrap_or_else(|e| panic!("{start}: {e}"));
        assert_eq!(lowered.gave_up, None, "{start}");
    }
    // The parser counts brackets, and not members.
    let members = format!("T | where a{} == 1", ".b".repeat(2000));
    assert!(lower(&members).is_err());
}

/// `U` turns greediness round, and `m` moves `^` and `$`: no pattern is written
/// for either.
#[test]
fn a_parse_with_the_flags_u_or_m_is_a_box() {
    for (flags, boxed) in [("U", true), ("m", true), ("i", false), ("s", false)] {
        let query = format!("print s='a=1' | parse kind=regex flags={flags} s with 'a=' x");
        let lowered = lower(&query).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert_eq!(module.contains("\"box\""), boxed, "{module}");
    }
}

/// An operator that makes the several columns of one function is a box, whose
/// columns a later filter may read (#5200). In parentheses the function makes
/// one column, which has a place.
#[test]
fn a_function_of_several_columns_is_a_box() {
    let written = |query: &str| lower(query).unwrap().module.write();
    for (operator, query) in [
        ("extend", "T | extend series_stats(l)"),
        ("serialize", "T | serialize series_stats(l)"),
        ("project", "T | project a = (series_fft(l))"),
        ("project", "T | project (a, b) = series_fft(l)"),
        ("distinct", "T | distinct series_fft(l)"),
        ("summarize", "T | summarize count() by a = series_fft(l)"),
        ("print", "print series_fft(dynamic([1])), 5"),
    ] {
        let module = written(&format!("{query} | where x > 1"));
        assert!(
            module.contains(&format!(r#""box":"{operator}""#)),
            "{query}: {module}"
        );
    }
    let module = written("T | extend (series_fft(l)) | where Column1 > 1");
    assert!(!module.contains(r#""box":"extend""#), "{module}");
    let module = written("T | summarize make_bag(p) by k");
    assert!(module.contains(r#"["bag_p","#), "{module}");
}

/// `dynamic([datetime(…)])` holds a value JSON has none for: it is a box, and
/// never a null. A `dynamic` within a `dynamic` is its value (#5288).
#[test]
fn a_typed_value_in_a_dynamic_is_no_null() {
    let written = |value: &str| {
        lower(&format!("print x = dynamic({value})"))
            .unwrap()
            .module
            .write()
    };
    for typed in ["datetime(2024-01-01)", "1d", "long(1)"] {
        let module = written(&format!("[{typed}, 'a']"));
        assert_ne!(module, written("[null, 'a']"), "{typed}");
        assert!(module.contains("\"box\""), "{typed}: {module}");
    }
    let nested = written("[dynamic({'a': 1})]");
    assert!(nested.contains(r#""const":[{"a":1}]"#), "{nested}");
}
