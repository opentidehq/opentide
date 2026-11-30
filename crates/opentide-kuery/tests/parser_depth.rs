//! The grammar's nesting limit on the 1 MB stack of the browser module: every
//! nesting construct (`(`, `field:(`, `field:{`) parses at the limit, is one
//! `TooDeep` error one level past it and far past it, and the tree keeps every
//! byte (ADR 0012, decision 4).

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_kuery::{DEBUG_MAX_DEPTH, debug_roundtrip};
use opentide_parse::ErrorKind;

/// The nesting floor of `crates/opentide-analysis/tests/deep_queries.rs`: the
/// grammar's limit never drops below it.
const FLOOR: usize = 1_000;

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

/// Runs `f` on a thread with a [`SMALL_STACK`], as the browser module has.
fn on_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(f)
        .expect("a thread")
        .join()
        .expect("no stack overflow, no panic");
}

fn limit() -> usize {
    usize::try_from(DEBUG_MAX_DEPTH).expect("fits")
}

/// `levels` of each nesting construct around a clause.
fn nestings(levels: usize) -> [String; 3] {
    [
        format!("{}a:1{}", "(".repeat(levels), ")".repeat(levels)),
        format!("a:{}b{}", "(".repeat(levels), ")".repeat(levels)),
        format!("{}a:1{}", "a:{".repeat(levels), "}".repeat(levels)),
    ]
}

/// The errors of `source`'s tree, after checking that it holds every byte.
fn errors(source: &str) -> Vec<ErrorKind> {
    let (text, errors) = debug_roundtrip(source);
    assert!(text == source, "the tree lost bytes");
    errors
}

fn too_deep(errors: &[ErrorKind]) -> usize {
    errors
        .iter()
        .filter(|e| matches!(e, ErrorKind::TooDeep { .. }))
        .count()
}

#[test]
fn every_construct_parses_at_the_limit() {
    assert!(limit() >= FLOOR, "the limit is {}", limit());
    on_small_stack(|| {
        for source in nestings(limit()) {
            assert_eq!(errors(&source), [], "{}", &source[..8]);
        }
    });
}

#[test]
fn one_level_past_the_limit_is_one_too_deep_error() {
    on_small_stack(|| {
        for source in nestings(limit() + 1) {
            assert_eq!(too_deep(&errors(&source)), 1, "{}", &source[..8]);
        }
    });
}

#[test]
fn far_past_the_limit_is_one_too_deep_error() {
    on_small_stack(|| {
        for source in [
            "(".repeat(200_000),
            format!("{}a{}", "(".repeat(100_000), ")".repeat(100_000)),
            format!("f:{}a", "(".repeat(100_000)),
            "a:{".repeat(50_000),
        ] {
            assert_eq!(too_deep(&errors(&source)), 1, "{}", &source[..8]);
        }
    });
}
