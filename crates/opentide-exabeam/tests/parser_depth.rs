//! The tree's parser at its limits, on a 1 MB stack in a debug build (the browser WASM
//! module's; more on Windows and under coverage, [`SMALL_STACK`]): every recursive construct
//! parses at `MAX_DEPTH` levels with no error, one level past it is one `TooDeep` error and no
//! overflow, and a long chain is flat.
//!
//! The parser's limit is 512 levels (`src/parser.rs`). The analysis keeps its own, lower,
//! limit of 200 levels (the reference checker's, `check.rs`): its floor is
//! `EXABEAM_NEST_FLOOR` in `crates/opentide-analysis/tests/deep_queries.rs`.

use opentide_exabeam::{MAX_DEPTH, debug_roundtrip};
use opentide_parse::ErrorKind;

use std::time::{Duration, Instant};

/// The chain floor of `crates/opentide-analysis/tests/deep_queries.rs`.
const CHAIN: usize = 20_000;

/// The stack the depth checks run on: the browser WASM module's 1 MB.
#[cfg(not(any(coverage, windows)))]
const SMALL_STACK: usize = 1 << 20;
/// A Windows debug build's frames are larger, and `cargo llvm-cov`'s instrumentation enlarges
/// every frame. Neither binary is the WASM budget, which the Linux and macOS test jobs keep
/// enforcing at 1 MB; 8 MB is a generous bound, not a measurement. The same rule as
/// `SMALL_STACK` in `crates/opentide-analysis/tests/deep_queries.rs`.
#[cfg(any(coverage, windows))]
const SMALL_STACK: usize = 8 << 20;

/// Parses on a [`SMALL_STACK`]: the error kinds and the depth of the tree.
fn parse_on_small_stack(name: &'static str, source: String) -> (Vec<ErrorKind>, usize) {
    let started = Instant::now();
    let out = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(move || {
            let (text, errors, depth) = debug_roundtrip(&source);
            assert!(text == source, "{name}: lossless");
            (errors.iter().map(|e| e.kind).collect::<Vec<_>>(), depth)
        })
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

/// Each recursive construct, nested `n` levels deep, as a valid query. A group is the
/// grammar's one level: `NOT` is a loop, and a field's list or range does not nest.
fn constructs(n: usize) -> Vec<(&'static str, String)> {
    let rep = |open: &str, core: &str, close: &str| {
        format!("{}{core}{}", open.repeat(n), close.repeat(n))
    };
    vec![
        ("groups", rep("(", "a:b", ")")),
        ("negated groups", rep("NOT (", "a:b", ")")),
        ("groups after a term", rep("(a:b AND ", "c:d", ")")),
        ("groups in a disjunction", rep("(a:b OR ", "c:d", ")")),
        ("groups side by side", rep("(a:\"b\" ", "c:d", ")")),
        (
            "groups of lists and calls",
            rep("(a:(\"x\", 1) AND ", "b:rgx(\"y\")", ")"),
        ),
        ("free text in groups", rep("(", "\"text\"", ")")),
        (
            "groups before clauses",
            format!("{} | SELECT a LIMIT 1", rep("(", "a:b", ")")),
        ),
        (
            "groups in a foreach",
            format!("a:b | FOREACH c [{}]", rep("(", "d:e", ")")),
        ),
    ]
}

#[test]
fn every_construct_parses_at_max_depth() {
    for (name, source) in constructs(MAX_DEPTH as usize) {
        let (errors, depth) = parse_on_small_stack(name, source);
        assert!(errors.is_empty(), "{name}: {errors:?}");
        assert!(depth < opentide_parse::MAX_TREE_DEPTH, "{name}: {depth}");
    }
}

#[test]
fn past_max_depth_it_is_one_error_and_no_overflow() {
    for n in [MAX_DEPTH as usize + 1, MAX_DEPTH as usize * 3] {
        for (name, source) in constructs(n) {
            let (errors, _) = parse_on_small_stack(name, source);
            let too_deep: Vec<_> = errors
                .iter()
                .filter(|k| matches!(k, ErrorKind::TooDeep { .. }))
                .collect();
            assert_eq!(
                too_deep,
                [&ErrorKind::TooDeep { limit: MAX_DEPTH }],
                "{name} x{n}: {errors:?}"
            );
        }
    }
    // Far past it: still one error, and no time spent on the rest.
    let (errors, _) = parse_on_small_stack(
        "groups",
        format!("{}a:b{}", "(".repeat(100_000), ")".repeat(100_000)),
    );
    assert_eq!(
        errors
            .iter()
            .filter(|k| matches!(k, ErrorKind::TooDeep { .. }))
            .count(),
        1,
        "{errors:?}"
    );
}

#[test]
fn the_limit_is_what_the_message_says() {
    let (_, errors, _) = debug_roundtrip(&"(".repeat(MAX_DEPTH as usize * 2));
    let message = errors
        .iter()
        .find(|e| matches!(e.kind, ErrorKind::TooDeep { .. }))
        .map(|e| e.message.clone())
        .unwrap_or_default();
    assert_eq!(message, format!("nesting deeper than {MAX_DEPTH} levels"));
}

#[test]
fn a_chain_of_twenty_thousand_terms_is_flat() {
    for (name, term, op) in [
        ("or", "a:b", " OR "),
        ("and", "a:b", " AND "),
        ("side by side", "a:b", " "),
        ("not", "NOT a:b", " AND "),
        ("free text", "\"x\"", " "),
        ("pipes", "a:b", " | "),
    ] {
        let (errors, depth) = parse_on_small_stack(name, vec![term; CHAIN].join(op));
        assert!(errors.is_empty(), "{name}: {errors:?}");
        assert!(depth < 20, "{name}: the tree is {depth} levels deep");
    }
}

#[test]
fn long_flat_runs_of_other_shapes() {
    for (name, source) in [
        ("a list", format!("a:({})", vec!["\"x\""; CHAIN].join(", "))),
        (
            "columns",
            format!("SELECT {} WHERE a:b", vec!["c"; CHAIN].join(", ")),
        ),
        (
            "group-by fields",
            format!(
                "SELECT c WHERE a:b GROUP-BY {}",
                vec!["c"; CHAIN].join(", ")
            ),
        ),
        ("nots", format!("{}a:b", "NOT ".repeat(CHAIN))),
    ] {
        let (errors, depth) = parse_on_small_stack(name, source);
        assert!(errors.is_empty(), "{name}: {errors:?}");
        assert!(depth < 20, "{name}: {depth}");
    }
}
