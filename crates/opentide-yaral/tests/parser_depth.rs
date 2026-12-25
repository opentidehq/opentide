//! The parser at its limits, on a 1 MB stack in a debug build (the browser WASM module's;
//! more on Windows and under coverage, [`SMALL_STACK`]): every recursive construct parses at
//! the nesting floor of `crates/opentide-analysis/tests/deep_queries.rs` (1,000 levels) and
//! at `max_depth` with no error, past `max_depth` it is one `TooDeep` error and no overflow,
//! and a long chain is flat. The analysis on the same input is `long_runs.rs`'s.

use opentide_parse::{ErrorKind, MAX_TREE_DEPTH, TREE_BUDGET};
use opentide_yaral::parse_facts::{MAX_DEPTH, errors_and_depth};
use std::time::{Duration, Instant};

/// The nesting floor of `crates/opentide-analysis/tests/deep_queries.rs`.
const FLOOR: usize = 1_000;
/// The chain floor.
const CHAIN: usize = 20_000;

/// The stack the depth checks run on: the browser WASM module's 1 MB.
#[cfg(not(any(coverage, windows)))]
const SMALL_STACK: usize = 1 << 20;
/// A Windows debug build's frames are larger, and `cargo llvm-cov`'s
/// instrumentation enlarges every frame: the depths that fit 1 MB on Linux
/// overflowed the nightly's Windows engine tests. Neither binary is the WASM
/// budget, which the Linux and macOS test jobs keep enforcing at 1 MB; 8 MB is
/// a generous bound, not a measurement. The same rule as `SMALL_STACK` in
/// `crates/opentide-analysis/tests/deep_queries.rs`.
#[cfg(any(coverage, windows))]
const SMALL_STACK: usize = 8 << 20;

/// Parses on a [`SMALL_STACK`]: the error kinds and the depth of the tree.
fn parse_on_small_stack(name: &'static str, source: String) -> (Vec<ErrorKind>, usize) {
    let started = Instant::now();
    let out = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(move || errors_and_depth(&source))
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .join()
        .unwrap_or_else(|_| panic!("{name}: the parser panicked or overflowed the stack"));
    assert!(
        started.elapsed() < Duration::from_secs(30),
        "{name}: took {:?}",
        started.elapsed()
    );
    out
}

/// `expr` in a rule's `events`.
fn rule(expr: &str) -> String {
    format!("rule r {{\n  events:\n    {expr}\n  condition:\n    $e\n}}\n")
}

/// Each recursive construct, nested `n` levels deep, as a valid rule. One level is one
/// operand the parser enters: a parenthesis, a `not`, a sign, an array or a call.
fn constructs(n: usize) -> Vec<(&'static str, String)> {
    let nest = |open: &str, core: &str, close: &str| {
        format!("{}{core}{}", open.repeat(n), close.repeat(n))
    };
    vec![
        ("parentheses", rule(&nest("(", "$e.a = 1", ")"))),
        ("not chain", rule(&nest("not ", "$e.a = 1", ""))),
        (
            "minus signs",
            rule(&format!("$e.a = {}", nest("-", "1", ""))),
        ),
        ("bangs", rule(&format!("$e.a = {}", nest("!", "1", "")))),
        (
            "value parentheses",
            rule(&format!("$e.a = {}", nest("(", "1", ")"))),
        ),
        ("arrays", rule(&format!("$e.a = {}", nest("[", "1", "]")))),
        (
            "function calls",
            rule(&format!("$e.a = {}", nest("f(", "1", ")"))),
        ),
        (
            "conditionals",
            rule(&format!("$e.a = {}", nest("if($a, ", "1", ")"))),
        ),
        (
            "conditions",
            rule(&format!("$e.a = {}", nest("if(", "1", ", 1, 2)"))),
        ),
        (
            "table calls",
            rule(&format!("$e.a = {}", nest("%t.f(", "1", ")"))),
        ),
        (
            "quantified arrays",
            rule(&nest("any of [", "$e.a = 1", "]")),
        ),
        ("counted arrays", rule(&nest("2 of [$a, ", "$e.a = 1", "]"))),
        (
            "named arguments",
            rule(&format!("$e.a = {}", nest("f(a.b: ", "1", ")"))),
        ),
        ("right sides", rule(&nest("$e.a = (", "1", ")"))),
    ]
}

#[test]
fn every_construct_parses_at_the_nesting_floor_and_at_max_depth() {
    let limit = usize::try_from(MAX_DEPTH).unwrap_or(usize::MAX);
    // `max_depth` leaves room for the statement around a thousand parentheses.
    assert!(limit > FLOOR, "{limit}");
    for n in [FLOOR, limit - 10] {
        for (name, source) in constructs(n) {
            let (errors, depth) = parse_on_small_stack(name, source);
            assert!(errors.is_empty(), "{name} x{n}: {errors:?}");
            assert!(n < depth && depth < MAX_TREE_DEPTH, "{name} x{n}: {depth}");
        }
    }
}

/// The proof of the parser leaves a parse that hits a limit open, so a text far
/// from every limit must hit none: each corpus text has syntax errors alone.
#[test]
fn no_text_of_the_corpora_hits_a_limit() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata");
    let mut read = 0;
    for dir in [
        "corpus/yaral",
        "conformance/external/yaral",
        "conformance/google-yaral",
    ] {
        for entry in std::fs::read_dir(root.join(dir)).expect(dir) {
            let path = entry.expect("an entry").path();
            if path.extension().is_none_or(|x| x != "yaral") {
                continue;
            }
            let source = std::fs::read_to_string(&path).expect("a text");
            let (errors, _) = errors_and_depth(&source);
            assert!(
                errors.iter().all(|e| *e == ErrorKind::Syntax),
                "{}: {errors:?}",
                path.display()
            );
            read += 1;
        }
    }
    assert!(read > 100, "{read}");
}

#[test]
fn past_max_depth_it_is_one_error_and_no_overflow() {
    for (name, source) in constructs(MAX_DEPTH as usize * 3) {
        let (errors, _) = parse_on_small_stack(name, source);
        assert_eq!(
            errors,
            [ErrorKind::TooDeep { limit: MAX_DEPTH }],
            "{name}: one error, naming the limit"
        );
    }
    // Far past it: still one error, and no time spent on the rest.
    let (errors, _) = parse_on_small_stack(
        "parentheses",
        rule(&format!(
            "{}$e.a = 1{}",
            "(".repeat(100_000),
            ")".repeat(100_000)
        )),
    );
    assert_eq!(errors, [ErrorKind::TooDeep { limit: MAX_DEPTH }]);
}

/// Comparisons nest to the left, one tree level each (as tree-sitter's grammar did), and
/// binary operators are no level of `max_depth`: past the toolkit's budget of tree nodes a
/// run of them is one `TooDeep` naming the budget, never `TreeTooDeep` (#1427).
#[test]
fn a_run_of_comparisons_reaches_the_tree_budget_as_one_error() {
    let (errors, depth) =
        parse_on_small_stack("comparisons", rule(&vec!["$e.a"; 4_000].join(" = ")));
    assert_eq!(errors, [], "4,000 comparisons");
    assert!(depth < MAX_TREE_DEPTH, "{depth}");
    let (errors, depth) =
        parse_on_small_stack("comparisons", rule(&vec!["$e.a"; 5_000].join(" = ")));
    let budget = u32::try_from(TREE_BUDGET).unwrap_or(u32::MAX);
    assert_eq!(errors, [ErrorKind::TooDeep { limit: budget }]);
    assert!(depth <= MAX_TREE_DEPTH, "{depth}");
}

#[test]
fn a_chain_of_twenty_thousand_terms_is_flat() {
    for (name, expr) in [
        ("or", vec!["$e.a = 1"; CHAIN].join(" or ")),
        ("and", vec!["$e.a = 1"; CHAIN].join(" and ")),
        ("sum", format!("$e.a = {}", vec!["1"; CHAIN].join(" + "))),
        (
            "difference",
            format!("$e.a = {}", vec!["1"; CHAIN].join(" - ")),
        ),
        (
            "product",
            format!("$e.a = {}", vec!["1"; CHAIN].join(" * ")),
        ),
        ("statements", vec!["$e.a = 1"; CHAIN].join("\n    ")),
        (
            "arguments",
            format!("$e.a = f({})", vec!["1"; CHAIN].join(", ")),
        ),
        (
            "array elements",
            format!("$e.a = [{}]", vec!["1"; CHAIN].join(", ")),
        ),
    ] {
        let (errors, depth) = parse_on_small_stack(name, rule(&expr));
        assert!(errors.is_empty(), "{name}: {errors:?}");
        assert!(depth < 20, "{name}: the tree is {depth} levels deep");
    }
}
