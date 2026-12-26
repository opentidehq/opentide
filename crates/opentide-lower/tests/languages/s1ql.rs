//! S1QL as a rule reads it: `src/s1ql/`.

use opentide_lower::s1ql::{self, profile};
use opentide_lower::session::{Lowered, Refused};
use opentide_s1ql::catalog::{Catalog, FunctionKind};

use crate::common;

/// The module of a query, which is just what the lowering drafted: the proof is of
/// that.
fn lower(query: &str) -> Result<Lowered, Refused> {
    let lowered = s1ql::lower(query)?;
    assert!(lowered.as_drafted, "{query}: {:?}", lowered.gave_up);
    assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
    assert!(lowered.unread.is_empty(), "{query}: {:?}", lowered.unread);
    Ok(lowered)
}

#[test]
fn census() {
    let catalog = Catalog::cached();
    let operators = catalog
        .operators
        .iter()
        .map(|o| ("operator", o.name.clone()));
    let functions = catalog
        .functions
        .iter()
        .filter(|f| f.kind == FunctionKind::Scalar)
        .map(|f| ("scalar", f.name.clone()));
    let shortcuts = catalog
        .shortcuts
        .iter()
        .map(|s| ("shortcut", s.name.clone()));
    common::census(
        profile().unwrap(),
        operators.chain(functions).chain(shortcuts),
        &[],
    );
}

#[test]
fn cases() {
    common::cases(profile().unwrap(), |case| lower(&case.query));
}

#[test]
fn corpus() {
    let mut queries = crate::queries("corpus/s1ql", |name| {
        name.strip_suffix(".s1ql")
            .is_some_and(|stem| stem.ends_with("__valid"))
    });
    queries.extend(crate::queries("conformance/external/s1ql", |name| {
        let stem = name.strip_suffix(".s1ql");
        stem.is_some_and(|stem| !stem.ends_with(".broken"))
    }));
    common::corpus(profile().unwrap(), &queries, lower);
}

/// The parser allows 1,000 levels, and a thread may have 1 MB of stack.
#[test]
fn deep_queries_survive_a_small_stack() {
    let nested = |open: &str, inner: &str, close: &str, levels: usize| {
        format!("{}{inner}{}", open.repeat(levels), close.repeat(levels))
    };
    let queries = [
        nested("(", "a = 1", ")", 990),
        nested("!", "a", "", 990),
        nested("not ", "(a = 1)", "", 990),
        nested("(a = 1 and (b = 2 or ", "c", "))", 400),
        nested("(y ? ", "1", " : 0)", 300),
        nested("min(", "y", ", 1)", 300),
        nested("bool(", "y", ")", 900),
        format!("{} = 1", vec!["a"; 5000].join(" + ")),
    ];
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            for query in &queries {
                let lowered = lower(query).unwrap();
                assert_eq!(lowered.gave_up, None, "{query}");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

/// A pattern that a module does not read is a box of its part, never a test that
/// matches nothing: what `alerting` says holds where there is none.
#[test]
fn a_pattern_that_is_not_read_is_a_box_of_its_part() {
    for query in [
        r"a = 1 and b matches '\\p{Alpha}[a-z&&[^m]]'",
        r"a = 1 and !(b matches '(x{1001})')",
        r"a = 1 and replace(b, '\\pZ{1001}', 'x') = 'y'",
    ] {
        let lowered = s1ql::lower(query).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        assert_eq!(lowered.unread.len(), 1, "{query}");
        assert!(lowered.module.write().contains(r#""box":""#), "{query}");
    }
}
