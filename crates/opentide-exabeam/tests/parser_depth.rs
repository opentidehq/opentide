//! The tree's parser at its limits, on a 1 MB stack in a debug build (the browser WASM
//! module's; more on Windows and under coverage, [`SMALL_STACK`]): every recursive construct
//! parses at `MAX_DEPTH` levels with no error, one level past it is one error and no
//! overflow, and a long chain is flat.
//!
//! The limit is 200 levels of groups, `NOT`s and `FOREACH`s (`src/parser.rs`), the reference
//! checker's: the floor of `EXABEAM_NEST_FLOOR` in
//! `crates/opentide-analysis/tests/deep_queries.rs`.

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

/// Each recursive construct, `d` levels deep, as a valid query: a group, a `NOT` and a
/// `FOREACH` are a level each, and so is the term inside them all.
fn constructs(d: usize) -> Vec<(&'static str, String)> {
    let n = d - 1;
    let rep = |open: &str, core: &str, close: &str, n: usize| {
        format!("{}{core}{}", open.repeat(n), close.repeat(n))
    };
    let mixed: String = (0..n)
        .map(|i| if i % 2 == 0 { "NOT " } else { "(" })
        .collect();
    vec![
        ("groups", rep("(", "a:b", ")", n)),
        ("nots", rep("NOT ", "a:b", "", n)),
        ("negated groups", format!("{mixed}a:b{}", ")".repeat(n / 2))),
        ("groups after a term", rep("(a:b AND ", "c:d", ")", n)),
        ("groups in a disjunction", rep("(a:b OR ", "c:d", ")", n)),
        ("groups side by side", rep("(a:\"b\" ", "c:d", ")", n)),
        (
            "groups of lists and calls",
            rep("(a:(\"x\", 1) AND ", "b:rgx(\"y\")", ")", n),
        ),
        ("free text in groups", rep("(", "\"text\"", ")", n)),
        (
            "groups before clauses",
            format!("{} | SELECT a LIMIT 1", rep("(", "a:b", ")", n)),
        ),
        (
            "groups in a foreach",
            format!("a:b | FOREACH c [{}]", rep("(", "d:e", ")", n - 1)),
        ),
        (
            "foreach in a foreach",
            format!("a:b | {}", rep("FOREACH c [", "d:e", "]", n)),
        ),
    ]
}

#[test]
fn every_construct_parses_at_max_depth() {
    for (name, source) in constructs(MAX_DEPTH) {
        let (errors, depth) = parse_on_small_stack(name, source);
        assert!(errors.is_empty(), "{name}: {errors:?}");
        assert!(depth < opentide_parse::MAX_TREE_DEPTH, "{name}: {depth}");
    }
}

#[test]
fn past_max_depth_it_is_one_error_and_no_overflow() {
    for d in [MAX_DEPTH + 1, MAX_DEPTH * 3] {
        for (name, source) in constructs(d) {
            let (errors, _) = parse_on_small_stack(name, source);
            assert_eq!(errors, [ErrorKind::Syntax], "{name} x{d}");
        }
    }
    // Far past it: still one error, and no time spent on the rest.
    let (errors, _) = parse_on_small_stack(
        "groups",
        format!("{}a:b{}", "(".repeat(100_000), ")".repeat(100_000)),
    );
    assert_eq!(errors, [ErrorKind::Syntax]);
}

#[test]
fn the_limit_is_what_the_message_says() {
    let (_, errors, _) = debug_roundtrip(&"(".repeat(MAX_DEPTH * 2));
    let messages: Vec<&str> = errors.iter().map(|e| e.message.as_str()).collect();
    assert_eq!(
        messages,
        [format!("nesting deeper than {MAX_DEPTH} levels")]
    );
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
    ] {
        let (errors, depth) = parse_on_small_stack(name, source);
        assert!(errors.is_empty(), "{name}: {errors:?}");
        assert!(depth < 20, "{name}: {depth}");
    }
}
