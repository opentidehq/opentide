//! Linear on broken input (ADR 0012, decision 4): each input is analysed at `n` and at `4n`,
//! and the larger may take at most about four times as long, never sixteen. Growth is compared,
//! never an absolute time, so a slow machine does not fail it.
//!
//! Each measurement alternates the sizes and keeps the best of three of each, and a growth over
//! the bound is measured again: the test fails only when every one of three measurements shows
//! it. Quadratic work (16x) exceeds 8x every time; a busy spell does not.

use std::time::{Duration, Instant};

use opentide_s1ql::{Context, analyze_with};

const N: usize = 20_000;

/// Runs of each size per measurement, alternated, the best kept.
const RUNS: usize = 3;

/// Measurements before a growth over the bound fails the test.
const MEASUREMENTS: usize = 3;

/// A case: its name, and the input of size `n`.
type Case = (&'static str, fn(usize) -> String);

/// One analysis of `source`, timed.
fn time(source: &str) -> Duration {
    let start = Instant::now();
    std::hint::black_box(analyze_with(source, &Context::RULE));
    start.elapsed()
}

/// The best of [`RUNS`] analyses of each of `small` and `large`, alternated so that a busy
/// spell slows both sizes alike.
fn measure(small: &str, large: &str) -> (Duration, Duration) {
    let (mut best_small, mut best_large) = (Duration::MAX, Duration::MAX);
    for _ in 0..RUNS {
        best_small = best_small.min(time(small));
        best_large = best_large.min(time(large));
    }
    (best_small, best_large)
}

fn grows_linearly(name: &str, build: impl Fn(usize) -> String) {
    let (small_source, large_source) = (build(N), build(4 * N));
    let mut seen = Vec::with_capacity(MEASUREMENTS);
    for _ in 0..MEASUREMENTS {
        let (small, large) = measure(&small_source, &large_source);
        // 4x the input: linear is about 4x; quadratic would be 16x. Allow 8x, and a floor so
        // that a run too fast to time does not fail.
        let bound = small.saturating_mul(8).max(Duration::from_millis(50));
        if large <= bound {
            return;
        }
        seen.push((small, large));
    }
    panic!(
        "{name}: not linear from {N} to {} in any of {MEASUREMENTS} measurements \
         (best of {RUNS}, small and large): {seen:?}",
        4 * N
    );
}

#[test]
fn broken_inputs_are_linear() {
    let cases: [Case; 20] = [
        ("unclosed single quotes", |n| "a = 'x ".repeat(n)),
        ("unclosed double quotes", |n| "a = \"x ".repeat(n)),
        ("unclosed triple quotes", |n| "a = \"\"\"x ".repeat(n)),
        ("unclosed raw strings", |n| "a = r'x ".repeat(n)),
        ("unclosed regex shorthands", |n| "$\"x ".repeat(n)),
        ("escaped quotes", |n| format!("a = '{}", "\\'".repeat(n))),
        ("stray closers", |n| "a ) ".repeat(n)),
        ("stray brackets", |n| "a ] ".repeat(n)),
        ("open groups", |n| "(a ".repeat(n)),
        ("open calls", |n| "f(a, ".repeat(n)),
        ("open field sets", |n| "any(a, ".repeat(n)),
        ("open lists", |n| "a in ('x', ".repeat(n)),
        ("open accessors", |n| "a[ ".repeat(n)),
        ("dangling operators", |n| "a or and ".repeat(n)),
        ("comparisons with no right side", |n| "a = ".repeat(n)),
        ("stacked prefixes", |n| "!!a ".repeat(n)),
        ("pipes", |n| "a = 1 | b ".repeat(n)),
        ("bad modifiers", |n| "a matches:anycase 'x' ".repeat(n)),
        ("stray characters", |n| "a @ b ; c ".repeat(n)),
        ("backticks", |n| "`a ".repeat(n)),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}

#[test]
fn long_valid_inputs_are_linear() {
    let cases: [Case; 8] = [
        // ORs nested around a long AND run: each level's message must not re-read the run.
        ("nested ORs", |n| {
            let mut s = "a = 1 ".repeat(n);
            for _ in 0..n / 100 {
                s = format!("({s} x = 1 or y = 2)");
            }
            s
        }),
        ("an AND chain", |n| "a = 1 ".repeat(n)),
        ("an OR chain", |n| vec!["a = 1"; n].join(" or ")),
        ("a mixed chain", |n| "a = 1 b = 2 or ".repeat(n) + "c = 3"),
        ("a long list", |n| {
            format!("a in ({})", vec!["'x'"; n].join(", "))
        }),
        ("a long call", |n| {
            format!("f({}) = 1", vec!["a"; n].join(", "))
        }),
        ("a regex list", |n| {
            format!("a matches ({})", vec!["'x\\\\.y'"; n].join(", "))
        }),
        ("equalities of one field", |n| "a = 1 ".repeat(n)),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}
