//! S1QL as a rule reads it: `src/s1ql/`.

use opentide_lower::s1ql::{self, profile};
use opentide_lower::session::{Lowered, Refused};
use opentide_s1ql::catalog::{Catalog, FunctionKind};

use crate::common;

/// The module of a query, which is just what the lowering drafted: the proof is of
/// that.
fn lower(query: &str) -> Result<Lowered, Refused> {
    let lowered = drafted(query)?;
    assert!(lowered.unread.is_empty(), "{query}: {:?}", lowered.unread);
    Ok(lowered)
}

/// The same, which may have a regular expression that a module does not read.
fn drafted(query: &str) -> Result<Lowered, Refused> {
    let lowered = s1ql::lower(query)?;
    assert!(lowered.as_drafted, "{query}: {:?}", lowered.gave_up);
    assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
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
    common::cases(profile().unwrap(), |case| {
        if case.fails.is_empty() {
            lower(&case.query)
        } else {
            drafted(&case.query)
        }
    });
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

/// An ordinary expression is no box for its depth, and an `or` that chooses a value
/// does not make the whole query one.
#[test]
fn an_ordinary_expression_is_no_box() {
    for query in [
        "(a / b) * 100 + 1 > 1",
        "number(a) * 2 + 1 > 3",
        "a + b + c + d + e > 1",
        "!(a + b + c + d > 1)",
        "(a + b) / (c + d) > 2",
        "len(a || b) > 2",
        "(!a || b) = 1",
        "(a or b) + 1 = 2 or -(a || b) = 1 or (c ? a || b : 0) = 1",
        "bool(a || b) and !(a || b) and ((a || b) and c)",
        "min(a || b, (c and d) || e) = 1",
    ] {
        let module = lower(query).unwrap().module.write();
        assert!(!module.contains(r#""box":"#), "{query}: {module}");
    }
}

/// A person is told of each comparison that matches nothing, and why.
#[test]
fn what_matches_nothing_is_said() {
    let said = |query: &str| {
        let lowered = lower(query).unwrap();
        let texts = lowered.left_out.iter().map(|one| {
            query
                .get(one.at.start..one.at.end)
                .unwrap_or_default()
                .to_owned()
        });
        texts.collect::<Vec<_>>()
    };
    assert_eq!(
        said("a = 1 and !(b ContainsCIS 'x') or c not in ('y')"),
        ["c not in ('y')", "b ContainsCIS 'x'"]
    );
    assert_eq!(
        said("(dst.port.number contains '4' ? 1 : 2) = 1"),
        ["dst.port.number contains '4'"]
    );
    assert_eq!(said("a = 1 and a contains 'x'"), Vec::<String>::new());
    // Inside the operands of arithmetic, and of the `||` that chooses a value.
    assert_eq!(said("(c not in ('y')) + 1 = 2"), ["c not in ('y')"]);
    assert_eq!(said("2 - (c not in ('y')) = 1"), ["c not in ('y')"]);
    assert_eq!(said("(c not in ('y') || b) = 1"), ["c not in ('y')"]);
    assert_eq!(said("(b || c not in ('y')) = 1"), ["c not in ('y')"]);
}

/// A filter of these forms in each other, chosen by the numbers that `next` gives.
fn filter_of(next: &mut impl FnMut(usize) -> usize, levels: usize) -> String {
    const LEAVES: [&str; 8] = [
        "a",
        "b.c",
        "dst.port.number",
        "timestamp",
        "'x'",
        "7",
        "(a = 1)",
        "true",
    ];
    if levels == 0 {
        return LEAVES[next(LEAVES.len())].to_owned();
    }
    let form = next(13);
    let mut part = || {
        let less = 1 + next(2);
        filter_of(next, levels.saturating_sub(less))
    };
    match form {
        0 => format!("({} or {})", part(), part()),
        1 => format!("({} and {})", part(), part()),
        2 => format!("!({})", part()),
        3 => format!("({} + {})", part(), part()),
        4 => format!("({} / {} - {})", part(), part(), part()),
        5 => format!("({} ? {} : {})", part(), part(), part()),
        6 => format!("min({}, {})", part(), part()),
        7 => format!("bool({})", part()),
        8 => format!("(string({}) contains 'x')", part()),
        9 => format!("({} = {})", part(), part()),
        10 => format!("({} < 5)", part()),
        11 => format!("number({})", part()),
        _ => format!("-({})", part()),
    }
}

/// Whatever is in what, the module is as the lowering drafted it: `alerting` says
/// nothing of any other.
#[test]
fn any_filter_is_as_drafted() {
    let mut state: u64 = 5247;
    let mut next = |below: usize| {
        // Knuth's constants of a linear congruential generator.
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(state >> 33).unwrap_or_default() % below
    };
    for turn in 0..1_500 {
        let query = filter_of(&mut next, turn % 7);
        lower(&query).unwrap();
    }
}
