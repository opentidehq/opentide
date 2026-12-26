//! Linear on long and broken input (ADR 0012, decision 4; ADR 0017's `long runs`): each query
//! is analysed at `n` and at `4n` repeats of its unit, and the larger may take at most about
//! four times as long, never sixteen. Growth is compared, never an absolute time, so a slow
//! machine does not fail it.
//!
//! The million-character tokens on a 1 MB stack are `tests/lexer_stack.rs`'s and
//! `tests/entry_points_stack.rs`'s, and the deep input is `tests/parser_depth.rs`'s and
//! `tests/deep_analysis.rs`'s; this file holds the growth.
//!
//! On a shared runner the two sizes are slowed unevenly, as `opentide-datadog`'s
//! `tests/long_runs.rs` measured: so each measurement alternates the sizes and keeps the best of
//! three of each, and a growth over the bound is measured again. The test fails only when every
//! one of three measurements shows it. Quadratic work (16x) exceeds 8x every time; a busy spell
//! does not.

use std::time::{Duration, Instant};

use opentide_kql::{Dialect, analyze};

const N: usize = 1_000;

/// Runs of each size per measurement, alternated, the best kept.
const RUNS: usize = 3;

/// Measurements before a growth over the bound fails the test.
const MEASUREMENTS: usize = 3;

/// A case: its name, and the query of size `n`.
type Case = (&'static str, fn(usize) -> String);

/// One analysis of `source` in the Sentinel dialect (its catalog the largest), timed.
fn time(source: &str) -> Duration {
    let start = Instant::now();
    std::hint::black_box(analyze(source, Dialect::Sentinel));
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
    // The first analysis reads the catalogs: not part of either size's time.
    std::hint::black_box(analyze("SecurityEvent | take 1", Dialect::Sentinel));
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
    let cases: [Case; 16] = [
        ("unclosed strings", |n| {
            format!("T | extend x = {}", "\"a ".repeat(n))
        }),
        // Each `"` after the first could begin a reading to the end of the query.
        ("escaped quotes", |n| {
            format!("T | extend x = \"{}", "\\\"".repeat(n))
        }),
        ("unclosed verbatim strings", |n| {
            format!("T | extend x = {}", "@'a ".repeat(n))
        }),
        ("unclosed multi-line strings", |n| {
            format!("T | extend x = {}", "```a\n".repeat(n))
        }),
        ("unclosed quoted names", |n| {
            format!("T | project {}", "['a".repeat(n))
        }),
        ("unclosed typed literals", |n| {
            format!("T | where t > {}", "datetime(2024-01-01 ".repeat(n))
        }),
        ("stray closers", |n| {
            format!("T | where {}x", "x == 1) and ".repeat(n))
        }),
        ("open groups", |n| {
            format!("T | where {}x", "(x == 1 and ".repeat(n))
        }),
        // One scan tells a table from a value for the whole run (#5185).
        ("a run of open parentheses", |n| {
            format!("T | where a in {}", "(".repeat(n))
        }),
        ("dangling operators", |n| {
            format!("T | where {}x", "x == and ".repeat(n))
        }),
        ("unclosed calls", |n| {
            format!("T | extend x = {}1", "f(1, ".repeat(n))
        }),
        ("unclosed dynamic values", |n| {
            format!("datatable(a:dynamic)[{}1", "dynamic(1, ".repeat(n))
        }),
        ("empty pipes", |n| format!("T{}", " |".repeat(n))),
        ("unknown operators", |n| {
            format!("T{}", " | wehre x".repeat(n))
        }),
        ("unknown functions", |n| {
            format!("T | extend {}x = 1", "y = fooo(x), ".repeat(n))
        }),
        ("empty columns", |n| {
            format!("T | project {}x", "a, , ".repeat(n))
        }),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}

#[test]
fn long_valid_inputs_are_linear() {
    let cases: [Case; 8] = [
        ("a long pipeline", |n| {
            format!("SecurityEvent{}", " | where EventID == 4624".repeat(n))
        }),
        ("an or chain", |n| {
            format!(
                "SecurityEvent | where {}",
                vec!["EventID == 1"; n].join(" or ")
            )
        }),
        ("an or chain of calls", |n| {
            format!(
                "SecurityEvent | where {}",
                vec!["startswith(Account, \"x\")"; n].join(" or ")
            )
        }),
        ("many columns", |n| {
            format!("SecurityEvent | project {}", vec!["Account"; n].join(", "))
        }),
        ("many extensions", |n| {
            format!(
                "SecurityEvent | extend {}",
                vec!["b = EventID + 1"; n].join(", ")
            )
        }),
        ("many groups", |n| {
            format!(
                "SecurityEvent | summarize count() by {}",
                vec!["Computer"; n].join(", ")
            )
        }),
        ("many lets", |n| {
            format!("{}SecurityEvent | take 1", "let x = 1;\n".repeat(n))
        }),
        ("a long in list", |n| {
            format!(
                "SecurityEvent | where EventID in ({})",
                vec!["4624"; n].join(", ")
            )
        }),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}

/// A `union` of `n` legs: the table check read the union's options again for each leg (#2402).
#[test]
fn many_union_legs_are_linear() {
    grows_linearly("many union legs", |n| {
        format!("union {}", vec!["SecurityEvent"; n].join(", "))
    });
}
