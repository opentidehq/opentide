//! #3220: checking a detection takes time linear in its procedure searches.
//!
//! `tide::analyze` read the rest of the document for each plain scalar
//! (`purpose`, `system`), looked a search's siblings up in every key of the
//! file, and checked each highlighted span against every span before it, so
//! 3,200 searches took 14.9 s on a loaded host where 200 took 0.12 s.
#![expect(
    clippy::unwrap_used,
    reason = "test helper: the timings are compared, not read"
)]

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

/// The findings of `source`, and the least time of three runs.
fn timed(source: &str) -> (usize, Duration) {
    let mut found = 0;
    let best = (0..3)
        .map(|_| {
            let start = Instant::now();
            found = analyze(AnalyzeInput {
                path: "objects/rules/rule.yaml",
                source,
                elastic_tenants: &[],
            })
            .diagnostics
            .len();
            start.elapsed()
        })
        .min()
        .unwrap();
    (found, best)
}

#[test]
fn the_time_grows_with_the_number_of_searches_not_its_square() {
    let (few, small) = timed(&rule(200));
    let (many, large) = timed(&rule(3_200));
    // One finding per search.
    assert_eq!((few, many), (200, 3_200));
    eprintln!("200 searches {small:?}, 3,200 searches {large:?}");
    // 16 times the searches: about 16 times the time (15 measured);
    // the quadratic walk took 117 times.
    let ratio = large.as_secs_f64() / small.as_secs_f64();
    assert!(ratio < 40.0, "3,200 searches took {ratio:.0} times 200");
}
