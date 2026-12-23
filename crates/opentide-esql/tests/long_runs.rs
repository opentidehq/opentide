//! Linear on long and broken input (ADR 0012, decision 4; ADR 0017's `long runs`): each query
//! is analysed at `n` and at `4n` repeats of its unit, and the larger may take at most about
//! four times as long, never sixteen. Growth is compared, never an absolute time, so a slow
//! machine does not fail it.
//!
//! The million-character tokens and the deep input on a 1 MB stack are
//! `tests/entry_points.rs`'s and `tests/lexer_corpus.rs`'s; this file holds the growth.
//!
//! On a shared runner the two sizes are slowed unevenly, as `opentide-datadog`'s
//! `tests/long_runs.rs` measured: so each measurement alternates the sizes and keeps the best of
//! three of each, and a growth over the bound is measured again. The test fails only when every
//! one of three measurements shows it. Quadratic work (16x) exceeds 8x every time; a busy spell
//! does not.

use std::time::{Duration, Instant};

use opentide_esql::{analyze, query_at};

const N: usize = 2_000;

/// Runs of each size per measurement, alternated, the best kept.
const RUNS: usize = 3;

/// Measurements before a growth over the bound fails the test.
const MEASUREMENTS: usize = 3;

/// A case: its name, and the query of size `n`.
type Case = (&'static str, fn(usize) -> String);

/// One analysis of `source`, and the search for the inner query at its end, timed.
fn time(source: &str) -> Duration {
    let start = Instant::now();
    std::hint::black_box(analyze(source));
    std::hint::black_box(query_at(source, source.len()));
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
    let cases: [Case; 16] = [
        ("unclosed strings", |n| {
            format!("FROM a | EVAL x = {}", "\"a ".repeat(n))
        }),
        // Each `"` after the first began a reading to the end of the query.
        ("escaped quotes", |n| {
            format!("FROM a | EVAL x = \"{}", "\\\"".repeat(n))
        }),
        // A backslash ending the query stops the reading at the end, as a quote
        // does: #2381.
        ("escaped quotes then a backslash at the end", |n| {
            format!("FROM a | EVAL x = \"{}\\", "\\\"".repeat(n))
        }),
        ("escaped quotes after a triple quote", |n| {
            format!("FROM a | EVAL x = \"\"\"{}", "\\\"".repeat(n))
        }),
        ("unclosed triple quotes", |n| {
            format!("FROM a | EVAL x = {}", "\"\"\"a\n".repeat(n))
        }),
        ("unclosed quoted names", |n| {
            format!("FROM a | EVAL {}", "`a``".repeat(n))
        }),
        ("invalid escapes", |n| {
            format!("FROM a | EVAL {}x = 1", "s = \"C:\\W\", ".repeat(n))
        }),
        ("stray closers", |n| {
            format!("FROM a | WHERE {}x", "x == 1) AND ".repeat(n))
        }),
        ("open groups", |n| {
            format!("FROM a | WHERE {}x", "(x == 1 AND ".repeat(n))
        }),
        ("dangling operators", |n| {
            format!("FROM a | WHERE {}x", "x == AND ".repeat(n))
        }),
        ("unclosed calls", |n| {
            format!("FROM a | EVAL x = {}1", "f(1, ".repeat(n))
        }),
        ("empty columns", |n| {
            format!("FROM a | KEEP {}x", "a, , ".repeat(n))
        }),
        ("empty pipes", |n| format!("FROM a{}", " |".repeat(n))),
        ("unknown commands", |n| {
            format!("FROM a{}", " | WEHRE x".repeat(n))
        }),
        ("unknown functions", |n| {
            format!("FROM a | EVAL {}x = 1", "y = fooo(x), ".repeat(n))
        }),
        ("unclosed comments", |n| {
            format!("FROM a | EVAL {}", "/* x ".repeat(n))
        }),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}

#[test]
fn long_valid_inputs_are_linear() {
    let cases: [Case; 10] = [
        ("a long pipeline", |n| {
            format!("FROM a METADATA _id{}", " | WHERE a == 1".repeat(n))
        }),
        ("an AND chain", |n| {
            format!("FROM a | WHERE {}", vec!["a == 1"; n].join(" AND "))
        }),
        ("an OR chain of calls", |n| {
            format!(
                "FROM a | WHERE {}",
                vec!["STARTS_WITH(a, \"x\")"; n].join(" OR ")
            )
        }),
        ("many columns", |n| {
            format!("FROM a | KEEP {}", vec!["a.b"; n].join(", "))
        }),
        ("many assignments", |n| {
            format!("ROW a = 1 | EVAL {}", vec!["b = a + 1"; n].join(", "))
        }),
        ("many groups", |n| {
            format!("FROM a | STATS c = COUNT(*) BY {}", vec!["a"; n].join(", "))
        }),
        ("many indices", |n| {
            format!("FROM {}", vec!["logs-*"; n].join(", "))
        }),
        ("many inner queries", |n| {
            format!(
                "FROM a | WHERE {}",
                vec!["KQL(\"a:1 and b:2\")"; n].join(" OR ")
            )
        }),
        ("a long inner query", |n| {
            format!("FROM a | WHERE KQL(\"{}\")", vec!["a:1"; n].join(" or "))
        }),
        // Each finding was placed by a scan of its line, which is not ASCII.
        ("findings in a long inner query", |n| {
            format!(
                "FROM logs-* | WHERE KQL(\"{}\")",
                vec!["source.ip:é😀"; n].join(" or ")
            )
        }),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}
