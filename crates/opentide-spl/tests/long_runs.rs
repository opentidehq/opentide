//! Linear on long and broken input (ADR 0012, decision 4): each input is analysed at `n` and at
//! `4n` pieces, and the larger may take at most about four times as long, never sixteen. Growth
//! is compared, never an absolute time, so a slow machine does not fail it. The analysis is the
//! whole of it: the parse, the checks of the tree, the text checks (`perf`, `search_operators`,
//! `parens`, `cim`, `declared`) and the highlight.
//!
//! On a shared runner the two sizes can be slowed unevenly, so each measurement alternates the
//! sizes and keeps the best of three of each, and a growth over the bound is measured again: the
//! test fails only when every one of three measurements shows it. Quadratic work (16x) exceeds
//! 8x every time; a busy spell does not. `review_fixes.rs` holds the runs that once were
//! quadratic (equals, macros, empty commands), `lexer_stack.rs` the lexer's.

use std::time::{Duration, Instant};

use opentide_spl::analyze;

const N: usize = 2_000;

/// Runs of each size per measurement, alternated, the best kept.
const RUNS: usize = 3;

/// Measurements before a growth over the bound fails the test.
const MEASUREMENTS: usize = 3;

/// A case: its name, and the input of size `n`.
type Case = (&'static str, fn(usize) -> String);

/// One analysis of `source`, timed.
fn time(source: &str) -> Duration {
    let start = Instant::now();
    std::hint::black_box(analyze(source));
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
    let cases: [Case; 22] = [
        ("unclosed quotes", |n| "a=\"b ".repeat(n)),
        ("unclosed single quotes", |n| "a='b ".repeat(n)),
        ("escaped single quotes", |n| {
            format!("a='{}", "\\'".repeat(n))
        }),
        ("escaped quotes", |n| format!("a=\"{}", "\\\"".repeat(n))),
        ("stray closers", |n| "a ) ".repeat(n)),
        ("stray brackets", |n| "a ] ".repeat(n)),
        ("open groups", |n| "(a ".repeat(n)),
        ("open subsearches", |n| "a [ search ".repeat(n)),
        ("delimiters with no value", |n| {
            format!("| makemv {}a", "delim ".repeat(n))
        }),
        ("dangling operators", |n| "a AND OR ".repeat(n)),
        ("fields with no value", |n| "a= ".repeat(n)),
        ("broken stages", |n| "| ( ".repeat(n)),
        ("broken expressions", |n| "| eval x=f(1, ".repeat(n)),
        ("unknown commands", |n| {
            let mut s = String::new();
            for i in 0..n {
                s.push_str("| nosuchcommand");
                s.push_str(&i.to_string());
                s.push_str(" x ");
            }
            s
        }),
        ("loose operators", |n| "a==b c<>d ".repeat(n)),
        // In a stats command a quoted value is read to its quote, to see whether a comma follows.
        ("quoted option values", |n| {
            format!("| stats {}", "a=\"".repeat(n))
        }),
        ("escaped quoted option values", |n| {
            format!("| stats {}", "a=\"\\\"".repeat(n))
        }),
        ("quoted option values apart", |n| {
            format!("| stats {}count", "a=\"b\" ".repeat(n))
        }),
        ("option values with no blank", |n| {
            format!("| stats {}", "a=b".repeat(n))
        }),
        // A quote reads back the run of backslashes before it (#4030): a word of
        // them, then quotes, each read back once.
        ("a backslash run before a quote", |n| {
            format!("a={}\"", "\\".repeat(n))
        }),
        ("escaped quotes in a word", |n| {
            format!("a={}", "\\\"".repeat(n))
        }),
        ("a backslash run, a quote, again", |n| {
            "a=\\\\\\\\\"b ".repeat(n)
        }),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}

#[test]
fn long_valid_inputs_are_linear() {
    let cases: [Case; 11] = [
        ("options of a sort", |n| {
            let options: Vec<String> = (0..n).map(|i| format!("k{i}=1")).collect();
            format!("| sort {} a", options.join(" "))
        }),
        ("a search of terms", |n| "index=main a ".repeat(n)),
        ("an OR chain", |n| vec!["a=1"; n].join(" OR ")),
        ("an IN list", |n| {
            format!("a IN ({})", vec!["x"; n].join(", "))
        }),
        ("a pipeline", |n| {
            format!("index=main{}", " | where x>1".repeat(n))
        }),
        ("an eval chain", |n| {
            format!("index=main | eval x={}", vec!["a"; n].join(" + "))
        }),
        ("a stats clause", |n| {
            format!(
                "index=main | stats {} by host",
                vec!["count(a)"; n].join(", ")
            )
        }),
        ("a table of fields", |n| {
            format!("index=main | table {}", vec!["a"; n].join(", "))
        }),
        ("subsearches", |n| {
            format!("index=main{}", " [ search index=a | fields x ]".repeat(n))
        }),
        ("macros", |n| "`m(a)` ".repeat(n)),
        ("comments", |n| "a ```c``` ".repeat(n)),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}

/// A string left unclosed by a `\` before a line feed, after a run of escaped quotes: the lexer
/// reads on after its quote, and so does the parenthesis check, so every escaped quote is a new
/// start there. Each one scanned to the line feed again, quadratic (80 kB took 2.4 s in a release
/// build); the check's memo answers them from the first scan (#2916, review of #3180).
#[test]
fn escaped_quotes_before_a_line_break_are_linear() {
    let cases: [Case; 6] = [
        ("a field value", |n| {
            format!("index=main x=\"{}\\\n", "\\\"".repeat(n))
        }),
        ("a field value in a group", |n| {
            format!("index=main (x=\"{}\\\n)", "\\\"".repeat(n))
        }),
        ("a phrase in a group", |n| {
            format!("index=main (\"{}\\\n)", "\\\"".repeat(n))
        }),
        ("an eval expression", |n| {
            format!("| eval x=(\"{}\\\n)", "\\\"".repeat(n))
        }),
        ("a match( directive", |n| {
            format!("index=main | where match(x, \"{}\\\n)", "\\\"".repeat(n))
        }),
        ("a phrase", |n| {
            format!("index=main \"{}\\\n \"", "\\\"".repeat(n))
        }),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}
