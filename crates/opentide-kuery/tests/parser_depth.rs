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

/// Runs `f` on a thread with a 1 MB stack, as the browser module has.
fn on_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(1 << 20)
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
