//! #3220: checking a detection takes time linear in its procedure searches.
//!
//! `tide::analyze` read the rest of the document for each plain scalar
//! (`purpose`, `system`), looked a search's siblings up in every key of the
//! file, and checked each highlighted span against every span before it, so
//! 3,200 searches took 14.9 s on a loaded host where 200 took 0.12 s.

use std::time::{Duration, Instant};

use opentide_analysis::tide::{AnalyzeInput, analyze};

/// A detection with `n` hunt searches, each a Splunk query with one finding.
fn rule(n: usize) -> String {
    let mut text = String::from(
        "name: Rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\nresponse:\n  procedure:\n    searches:\n",
    );
    for i in 0..n {
        text.push_str(&format!(
            "    - purpose: p{i}\n      system: splunk\n      query: |\n        index=a | statz count\n"
        ));
    }
    text
}

/// Runs of each size per measurement, alternated, the best kept.
const RUNS: usize = 3;

/// Measurements before a growth over the bound fails the test.
const MEASUREMENTS: usize = 3;

/// The findings of `source`, and how long one check of it takes.
fn timed(source: &str) -> (usize, Duration) {
    let start = Instant::now();
    let found = analyze(AnalyzeInput {
        path: "objects/rules/rule.yaml",
        source,
        elastic_tenants: &[],
    })
    .diagnostics
    .len();
    (found, start.elapsed())
}

/// How many times as long the check of `large` takes as that of `small`: the best of [`RUNS`]
/// of each, alternated so that a busy spell slows both alike.
fn growth(small: &str, large: &str) -> f64 {
    let (mut best_small, mut best_large) = (Duration::MAX, Duration::MAX);
    for _ in 0..RUNS {
        let (few, time) = timed(small);
        best_small = best_small.min(time);
        let (many, time) = timed(large);
        best_large = best_large.min(time);
        // One finding per search.
        assert_eq!((few, many), (200, 3_200));
    }
    best_large.as_secs_f64() / best_small.as_secs_f64()
}

/// 16 times the searches take about 16 times as long (18 measured); the quadratic walk took 117
/// times. A shared runner slows the two sizes unevenly (41 times, once: #4980), so a growth over
/// the bound is measured again, and only one that every measurement shows fails.
#[test]
fn the_time_grows_with_the_number_of_searches_not_its_square() {
    let (small, large) = (rule(200), rule(3_200));
    let mut seen = Vec::with_capacity(MEASUREMENTS);
    for _ in 0..MEASUREMENTS {
        let ratio = growth(&small, &large);
        if ratio < 40.0 {
            return;
        }
        seen.push(ratio);
    }
    panic!("3,200 searches took {seen:.0?} times as long as 200");
}
