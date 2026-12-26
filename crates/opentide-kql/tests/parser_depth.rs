//! The parser's nesting limit on the 1 MB stack of the browser module: every
//! nesting construct (a parenthesised expression, a sub-pipeline, a `union`
//! leg, a call, a `join` leg, an `in` list) parses at the limit, is one
//! `TooDeep` error one level past it and far past it, and the tree keeps
//! every byte (ADR 0012, decision 4).
//!
//! A construct stands inside a query that takes levels of its own (the
//! pipeline, the `where`, the expression), so each reaches the limit a few
//! levels short of `MAX_DEPTH`: its `overhead` below.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_kql::inspect::{MAX_DEPTH, parse_error_kinds, parse_is_lossless};
use opentide_parse::ErrorKind;

/// The nesting floor of `crates/opentide-analysis/tests/deep_queries.rs`
/// (`KQL_NEST_FLOOR`, `T | where (…)`): the limit never drops below it.
const FLOOR: usize = 254;

/// The stack the depth checks run on: the browser WASM module's 1 MB.
#[cfg(not(any(coverage, windows)))]
const SMALL_STACK: usize = 1 << 20;
/// A Windows debug build's frames are larger, and `cargo llvm-cov`'s
/// instrumentation enlarges every frame: neither binary is the WASM budget,
/// which the Linux and macOS test jobs keep enforcing at 1 MB. The same rule
/// as `SMALL_STACK` in `crates/opentide-analysis/tests/deep_queries.rs`.
#[cfg(any(coverage, windows))]
const SMALL_STACK: usize = 8 << 20;

/// Runs `f` on a thread with a [`SMALL_STACK`], as the browser module has.
fn on_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(f)
        .expect("a thread")
        .join()
        .expect("no stack overflow, no panic");
}

/// A nesting construct: its name, the levels its query takes around it, and
/// the query at `n` levels.
type Construct = (&'static str, usize, fn(usize) -> String);

const CONSTRUCTS: [Construct; 19] = [
    ("expression", 2, |n| {
        format!("T | where {}a == 1{}", "(".repeat(n), ")".repeat(n))
    }),
    ("sub-pipeline", 2, |n| {
        format!("{}T | take 1{}", "(".repeat(n), ")".repeat(n))
    }),
    ("union", 1, |n| {
        format!("{}T{}", "union (".repeat(n), ")".repeat(n))
    }),
    ("call", 2, |n| {
        format!("T | extend x = {}1{}", "f(".repeat(n), ")".repeat(n))
    }),
    ("join", 1, |n| {
        format!("T{}{}", " | join (T".repeat(n), ") on a".repeat(n))
    }),
    ("in list", 3, |n| {
        format!("T | where a in {}b{}", "(".repeat(n), ")".repeat(n))
    }),
    ("index", 2, |n| {
        format!("T | extend x = {}1{}", "a[".repeat(n), "]".repeat(n))
    }),
    ("member call", 2, |n| {
        format!("T | extend x = {}1{}", "a.f(".repeat(n), ")".repeat(n))
    }),
    ("named argument", 2, |n| {
        format!("T | extend x = {}1{}", "f(b = ".repeat(n), ")".repeat(n))
    }),
    ("range", 2, |n| {
        format!(
            "T | where a between {}1 .. 2{}",
            "(1 .. a between ".repeat(n - 1) + "(",
            ")".repeat(n)
        )
    }),
    ("right of a comparison", 2, |n| {
        format!("T | where {}1{}", "a == (".repeat(n), ")".repeat(n))
    }),
    ("right of a sum", 2, |n| {
        format!("T | where {}1{}", "1 + (".repeat(n), ")".repeat(n))
    }),
    ("under a sign", 2, |n| {
        format!("T | where {}1{}", "-(".repeat(n), ")".repeat(n))
    }),
    ("not", 2, |n| {
        format!("T | where {}1{}", "not(".repeat(n), ")".repeat(n))
    }),
    ("dynamic array", 3, |n| {
        format!("print dynamic({}1{})", "[".repeat(n), "]".repeat(n))
    }),
    ("dynamic object", 3, |n| {
        format!("print dynamic({}1{})", "{'a': ".repeat(n), "}".repeat(n))
    }),
    ("dynamic in dynamic", 2, |n| {
        format!("print {}1{}", "dynamic(".repeat(n), ")".repeat(n))
    }),
    ("table type", 0, |n| {
        format!(
            "declare query_parameters(t: {}int{}); T",
            "(a: ".repeat(n),
            ")".repeat(n)
        )
    }),
    ("typeof", 2, |n| {
        format!(
            "T | evaluate f(typeof(t: {}int{}))",
            "(a: ".repeat(n),
            ")".repeat(n)
        )
    }),
];

fn limit() -> usize {
    usize::try_from(MAX_DEPTH).expect("fits")
}

/// The errors of `source`, after checking that its tree holds every byte.
fn errors(source: &str) -> Vec<ErrorKind> {
    assert!(parse_is_lossless(source), "the tree lost bytes");
    parse_error_kinds(source)
}

fn too_deep(errors: &[ErrorKind]) -> usize {
    errors
        .iter()
        .filter(|e| matches!(e, ErrorKind::TooDeep { .. }))
        .count()
}

#[test]
fn every_construct_parses_at_the_limit() {
    assert!(limit() - 2 >= FLOOR, "the limit is {}", limit());
    on_small_stack(|| {
        for (name, overhead, query) in CONSTRUCTS {
            assert_eq!(errors(&query(limit() - overhead)), [], "{name}");
        }
    });
}

#[test]
fn one_level_past_the_limit_is_one_too_deep_error() {
    on_small_stack(|| {
        for (name, overhead, query) in CONSTRUCTS {
            let errors = errors(&query(limit() - overhead + 1));
            assert_eq!(errors.len(), 1, "{name}: {errors:?}");
            assert_eq!(too_deep(&errors), 1, "{name}: {errors:?}");
        }
    });
}

#[test]
fn far_past_the_limit_is_one_too_deep_error() {
    on_small_stack(|| {
        for (name, _, query) in CONSTRUCTS {
            let errors = errors(&query(50_000));
            assert_eq!(
                errors.len(),
                1,
                "{name}: {:?}",
                &errors[..errors.len().min(3)]
            );
            assert_eq!(too_deep(&errors), 1, "{name}");
        }
        for source in [
            "(".repeat(200_000),
            format!("T | where {}", "(".repeat(100_000)),
            format!("T | where a in {}", "(".repeat(100_000)),
        ] {
            assert_eq!(too_deep(&errors(&source)), 1, "{}", &source[..12]);
        }
    });
}

/// Found by review (#1314): function definitions nest through `let` without
/// the nesting guard; 15,000 of them aborted on a 1 MB stack, and 2,000 gave
/// 6,000 errors. Now: one `TooDeep`.
#[test]
fn nested_function_definitions_stop_at_the_limit() {
    on_small_stack(|| {
        let errors = errors(&"let f = () { ".repeat(15_000));
        assert_eq!(errors.len(), 1, "{:?}", &errors[..errors.len().min(3)]);
        assert_eq!(too_deep(&errors), 1);
    });
}

/// #5431: functions that stand where a body's value does nest the same way,
/// and stop at the same guard.
#[test]
fn functions_as_values_stop_at_the_limit() {
    on_small_stack(|| {
        let errors = errors(&format!("let f = () {{ {}", "() { ".repeat(15_000)));
        assert_eq!(too_deep(&errors), 1, "{:?}", &errors[..errors.len().min(3)]);
    });
}

/// A function in a function takes one level, so as many fit as the limit holds
/// but for the innermost value: the proof would pass a parser that takes more.
#[test]
fn a_function_in_a_function_takes_one_level() {
    on_small_stack(|| {
        let query = |n: usize| format!("{}1{}", "let f = () { ".repeat(n), " }; f()".repeat(n));
        let most = limit() - 2;
        assert_eq!(errors(&query(most)), []);
        assert_eq!(too_deep(&errors(&query(most + 1))), 1);
    });
}

/// A table inside an expression takes three levels: the group, the pipeline and
/// the expression in it. As many fit as the limit holds, and no more.
#[test]
fn a_table_in_an_expression_takes_three_levels() {
    on_small_stack(|| {
        for (open, close) in [("toscalar(print ", ")"), ("f((T | where ", "))")] {
            let query = |n: usize| format!("T | where {}1{}", open.repeat(n), close.repeat(n));
            let most = (limit() - 2) / 3;
            assert_eq!(errors(&query(most)), [], "{open}");
            assert_eq!(too_deep(&errors(&query(most + 1))), 1, "{open}");
        }
    });
}

/// An index after a keyword used as a column is one token to the first pass and three to the
/// second. It takes the one level that any index takes, so both passes hit the limit at once.
#[test]
fn an_index_takes_a_level_however_it_was_cut() {
    on_small_stack(|| {
        let query = |n: usize, column: &str| {
            format!("T | where {}{column} ['x']{}", "(".repeat(n), ")".repeat(n))
        };
        let most = (1..limit())
            .rev()
            .find(|&n| errors(&query(n, "a")).is_empty())
            .expect("some depth parses");
        for n in [most - 1, most, most + 1] {
            for column in ["step", "on"] {
                assert_eq!(
                    errors(&query(n, column)),
                    errors(&query(n, "a")),
                    "{column} at {n}"
                );
                assert_eq!(errors(&query(n, column)).is_empty(), n <= most, "{column}");
            }
        }
    });
}

/// A run of siblings nests nothing, so its length names no limit. The proof
/// takes an error that names one as an answer: this holds that none comes early.
#[test]
fn a_long_flat_run_hits_no_limit() {
    let runs: [(&str, &str, &str, &str); 23] = [
        ("or", "T | where a", " or a", ""),
        ("sum", "T | where 1 == 1", " + 1", ""),
        ("product", "T | where 1 == 1", " * 1", ""),
        ("strings", "T | where a == ''", " 'x'", ""),
        ("arguments", "T | where f(1", ", 1", ")"),
        ("list", "T | where a in (1", ", 1", ")"),
        ("array", "print dynamic([1", ", 1", "])"),
        ("object", "print dynamic({'a': 1", ", 'a': 1", "})"),
        ("dynamic strings", "print dynamic('a'", " 'a'", ")"),
        (
            "columns",
            "declare query_parameters(t: (a: int",
            ", a: int",
            ")); T",
        ),
        ("typeof", "T | evaluate f(typeof(*", ", a: int", "))"),
        ("statements", "let a = 1;", "let a = 1;", "T"),
        ("queries", "T;", "T;", "T"),
        (
            "declarations",
            "declare query_parameters(a: int);",
            "declare query_parameters(a: int);",
            "T",
        ),
        ("parameters", "let f = (a: int", ", a: int", ") { T }; f(1)"),
        ("body", "let f = () {", "let a = 1;", " a }; f()"),
        ("operators", "T", " | take 1", ""),
        // Each takes a level and must give it back.
        ("fork", "T", " | fork (take 1)", ""),
        ("facet", "T", " | facet by a with (take 1)", ""),
        ("partition", "T", " | partition by a (take 1)", ""),
        ("mv-apply", "T", " | mv-apply a on (take 1)", ""),
        ("join", "T", " | join (U | take 1) on a", ""),
        ("union", "T", " | union (U | take 1)", ""),
    ];
    on_small_stack(move || {
        // Each member and index is around the one before it: a tree as deep.
        for item in [".b", "[0]", ".b(1)"] {
            let source = format!("T | where a{} == 1", item.repeat(1_000));
            assert_eq!(errors(&source), [], "{item}");
        }
        for (name, start, item, end) in runs {
            let source = format!("{start}{}{end}", item.repeat(20_000));
            assert_eq!(errors(&source), [], "{name}");
        }
    });
}
