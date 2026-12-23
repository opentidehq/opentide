//! Linear on a hunt (profile `search`; ADR 0012, decision 4): each input is analysed at `n` and at
//! `4n`, and the larger may take at most about four times as long, never sixteen. Growth is
//! compared, never an absolute time, and a growth over the bound is measured again: the test fails
//! only when every one of three measurements shows it. `long_runs.rs` holds a rule body's.

use std::fmt::Write as _;
use std::time::{Duration, Instant};

use opentide_highlight::{Profile, QueryEngine as _, Setting};
use opentide_s1ql::{Context, Engine, analyze_with};

const N: usize = 5_000;

/// Measurements before a growth over the bound fails the test.
const MEASUREMENTS: usize = 3;

type Case = (&'static str, fn(usize) -> String);

fn analysis(source: &str) {
    std::hint::black_box(analyze_with(source, &Context::SEARCH));
}

/// The editor's assists at the end of `source`, and just before it.
fn assists(source: &str) {
    let setting = Setting {
        platform: "sentinel_one",
        profile: Profile::Search,
        stack: None,
    };
    for offset in [source.len(), source.len() - 2] {
        std::hint::black_box(Engine.completions(source, offset, &setting));
        std::hint::black_box(Engine.hover(source, offset, &setting));
        std::hint::black_box(Engine.signature_help(source, offset, &setting));
    }
}

/// The best of three runs over each of `small` and `large`, alternated.
fn measure(run: fn(&str), small: &str, large: &str) -> (Duration, Duration) {
    let mut best = (Duration::MAX, Duration::MAX);
    let time = |source: &str| {
        let start = Instant::now();
        run(source);
        start.elapsed()
    };
    for _ in 0..3 {
        best = (best.0.min(time(small)), best.1.min(time(large)));
    }
    best
}

fn grows_linearly(run: fn(&str), (name, build): Case) {
    let (small, large) = (build(N), build(4 * N));
    let mut seen = Vec::new();
    for _ in 0..MEASUREMENTS {
        let (few, many) = measure(run, &small, &large);
        if many <= few.saturating_mul(8).max(Duration::from_millis(50)) {
            return;
        }
        seen.push((few, many));
    }
    panic!("{name}: not linear from {N} to {}: {seen:?}", 4 * N);
}

/// `n` lines of `write`, each with its number.
fn numbered(n: usize, write: fn(&mut String, usize)) -> String {
    let mut source = "a = 1 ".to_owned();
    for i in 0..n {
        write(&mut source, i);
    }
    source
}

#[test]
fn pipelines_are_linear() {
    let cases: [Case; 14] = [
        ("filters", |n| {
            format!("a = 1 {}", "| filter b = 1 ".repeat(n))
        }),
        // Every name is kept: none is looked for by a scan.
        ("lets of new names", |n| {
            numbered(n, |s, i| {
                let _ = write!(s, "| let x{i} = a-b{i} ");
            })
        }),
        ("lets of one name", |n| {
            format!("a = 1 {}", "| let x = 1 ".repeat(n))
        }),
        ("assignments", |n| {
            format!("a = 1 | let {}z = 1", "x = b-c, ".repeat(n))
        }),
        ("unknown commands", |n| {
            format!("a = 1 {}", "| frob (a = 1) ".repeat(n))
        }),
        ("an unknown command's body", |n| {
            format!("a = 1 | frob {}", "( a ] ' ".repeat(n))
        }),
        ("subqueries", |n| "a in (b = 1 | columns a) ".repeat(n)),
        ("branches", |n| {
            format!("| union {}(b = 1)", "(a = 1), ".repeat(n))
        }),
        ("formats", |n| {
            format!("a = 1 {}", "| parse '$x$ $y=digits$' from m ".repeat(n))
        }),
        ("a long format", |n| {
            format!("a = 1 | parse '{}' from m", "$x$".repeat(n))
        }),
        ("contradictions in branches", |n| {
            format!("| union {}(b = 1)", "(a = 1 a = 2), ".repeat(n))
        }),
        ("open subqueries", |n| "a in (b = 1 | ".repeat(n)),
        ("open branches", |n| "| union (".repeat(n)),
        ("dangling pipes", |n| "a = 1 | | ".repeat(n)),
    ];
    for case in cases {
        grows_linearly(analysis, case);
    }
}

#[test]
fn assists_in_a_pipeline_are_linear() {
    let cases: [Case; 6] = [
        ("stages", |n| {
            format!("a = 1 {}", "| filter b = 1 ".repeat(n))
        }),
        ("open branches", |n| "| union (".repeat(n)),
        ("open groups after commas", |n| {
            format!("| union {}", ", (".repeat(n))
        }),
        ("open groups after equals signs", |n| {
            format!("| join {}", "x = (".repeat(n))
        }),
        ("closed groups", |n| {
            format!("| union {}", "(a = 1), ".repeat(n))
        }),
        ("open subqueries", |n| "a in (b = 1 | ".repeat(n)),
    ];
    for case in cases {
        grows_linearly(assists, case);
    }
}
