//! Linear on broken input (ADR 0012, decision 4): each input is parsed at `n` and at `4n`, and the
//! larger may take at most about four times as long, never sixteen. Growth is compared, never an
//! absolute time, so a slow machine does not fail it.
//!
//! Wall time is noisy on a shared runner (the parser's event buffer is most of the heap, so the
//! larger run leaves the caches), so each measurement alternates the sizes and keeps the best of
//! three of each, and a growth over the bound is measured again: the test fails only when every
//! one of three measurements shows it. Quadratic work (16x) exceeds 8x every time; a busy spell
//! does not.

use std::time::{Duration, Instant};

use opentide_sigma::{Dialect, debug_roundtrip, findings, syntax_diagnostics};

const N: usize = 20_000;

/// Runs of each size per measurement, alternated, the best kept.
const RUNS: usize = 3;

/// Measurements before a growth over the bound fails the test.
const MEASUREMENTS: usize = 3;

/// A case: its name, and the input of size `n`.
type Case = (&'static str, fn(usize) -> String);

/// One parse of `source` and its diagnostics, timed.
fn time(source: &str) -> Duration {
    let start = Instant::now();
    std::hint::black_box(debug_roundtrip(source));
    std::hint::black_box(syntax_diagnostics(source));
    start.elapsed()
}

/// One run of the checks over `source` (the standard dialect), timed.
fn time_checks(source: &str) -> Duration {
    let start = Instant::now();
    std::hint::black_box(findings(source, Dialect::Standard));
    start.elapsed()
}

/// One reading of what `source` says, timed.
fn time_reading(source: &str) -> Duration {
    let start = Instant::now();
    let _ = std::hint::black_box(opentide_sigma::rule::read(source, Dialect::Standard));
    start.elapsed()
}

/// The best of [`RUNS`] runs of each of `small` and `large`, alternated so that a busy spell
/// slows both sizes alike.
fn measure(timed: fn(&str) -> Duration, small: &str, large: &str) -> (Duration, Duration) {
    let (mut best_small, mut best_large) = (Duration::MAX, Duration::MAX);
    for _ in 0..RUNS {
        best_small = best_small.min(timed(small));
        best_large = best_large.min(timed(large));
    }
    (best_small, best_large)
}

fn grows_linearly(name: &str, build: impl Fn(usize) -> String) {
    grows_linearly_by(time, name, build);
}

fn grows_linearly_by(timed: fn(&str) -> Duration, name: &str, build: impl Fn(usize) -> String) {
    let (small_source, large_source) = (build(N), build(4 * N));
    let mut seen = Vec::with_capacity(MEASUREMENTS);
    for _ in 0..MEASUREMENTS {
        let (small, large) = measure(timed, &small_source, &large_source);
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

/// A document with a condition: where the grammar of conditions starts.
fn condition(text: &str) -> String {
    format!("detection:\n  s:\n    a: b\n  condition: {text}\n")
}

#[test]
fn broken_yaml_is_linear() {
    let cases: [Case; 15] = [
        ("unclosed single quotes", |n| "a: 'b\n".repeat(n)),
        ("unclosed double quotes", |n| "a: \"b \\\"\n".repeat(n)),
        ("stray colons", |n| ": ".repeat(n)),
        ("keys on one line", |n| "a: ".repeat(n)),
        ("stray dashes", |n| "a: b\n- c\n".repeat(n)),
        ("dashes on one line", |n| "- ".repeat(n)),
        ("explicit keys", |n| "? a\n".repeat(n)),
        ("open flow sequences", |n| "a: [b\n".repeat(n)),
        ("open flow mappings", |n| "a: {b: \n".repeat(n)),
        ("stray closers", |n| "a: ] }\n".repeat(n)),
        ("tabs in indentation", |n| "a:\n\tb: c\n".repeat(n)),
        ("bad indentation", |n| {
            "a:\n  b: 1\n c: 2\n   d: 3\n".repeat(n)
        }),
        ("undefined aliases", |n| "a: *x\n".repeat(n)),
        ("directives and markers", |n| "%YAML\n---\n...\n".repeat(n)),
        ("block scalar headers", |n| "a: |9z\n b\n".repeat(n)),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}

#[test]
fn broken_conditions_are_linear() {
    let cases: [Case; 5] = [
        ("unclosed groups", |n| condition(&"(a ".repeat(n))),
        ("stray closing parentheses", |n| {
            condition(&"a ) ".repeat(n))
        }),
        ("dangling operators", |n| {
            condition(&"a or and not ".repeat(n))
        }),
        ("quantifiers without targets", |n| {
            condition(&"1 of all of ".repeat(n))
        }),
        ("broken aggregations", |n| {
            condition(&"a | count( by > ".repeat(n))
        }),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}

#[test]
fn long_valid_inputs_are_linear() {
    let cases: [Case; 10] = [
        ("a long mapping", |n| "key: value\n".repeat(n)),
        ("a long sequence", |n| {
            "a:\n".to_owned() + &"  - item\n".repeat(n)
        }),
        ("a long flow sequence", |n| {
            format!("a: [{}]", vec!["x"; n].join(", "))
        }),
        ("a long block scalar", |n| {
            "a: |\n".to_owned() + &"  line\n".repeat(n)
        }),
        ("a long plain scalar", |n| {
            "a: x\n".to_owned() + &"  more\n".repeat(n)
        }),
        ("many properties on one key", |n| {
            "&a ".repeat(n) + "key: value\n"
        }),
        ("many quoted keys in a flow mapping", |n| {
            format!("a: {{{}}}", vec!["\"k\":v"; n].join(", "))
        }),
        ("an or chain", |n| condition(&vec!["a"; n].join(" or "))),
        ("an and chain", |n| condition(&vec!["a"; n].join(" and "))),
        ("nested ors around an and run", |n| {
            let mut s = "a and ".repeat(n) + "b";
            for _ in 0..n / 100 {
                s = format!("({s} or c)");
            }
            condition(&s)
        }),
    ];
    for (name, build) in cases {
        grows_linearly(name, build);
    }
}

/// A detection of the identifiers `names`, and `condition`.
fn detection_of(names: &[String], condition: &str) -> String {
    let mut text = String::from("detection:\n");
    for name in names {
        text.push_str(&format!("  {name}:\n    a: b\n"));
    }
    text.push_str(&format!("  condition: {condition}\n"));
    text
}

#[test]
fn the_checks_of_a_long_condition_are_linear() {
    let cases: [Case; 2] = [
        // One long identifier against a pattern with a wildcard inside whose tail almost matches
        // it everywhere: a backtracking glob is quadratic in the two lengths.
        ("a pattern against a long identifier", |n| {
            let name = "a".repeat(n);
            let pattern = format!("a*{}b", "a".repeat(n / 2));
            detection_of(&[name], &format!("1 of {pattern}"))
        }),
        // Distinct unknown names over as many identifiers: a suggestion for each visits every
        // identifier.
        ("unknown identifiers over many identifiers", |n| {
            let names: Vec<String> = (0..n / 4).map(|i| format!("s{i}")).collect();
            let unknown: Vec<String> = (0..n / 4).map(|i| format!("u{i}")).collect();
            detection_of(&names, &unknown.join(" or "))
        }),
    ];
    for (name, build) in cases {
        grows_linearly_by(time_checks, name, build);
    }
}

#[test]
fn the_checks_of_a_long_regular_expression_are_linear() {
    // The largest is 4 x 15,000 characters: under the 64 KiB the check reads.
    let rule =
        |pattern: String| format!("detection:\n  s:\n    Image|re: '{pattern}'\n  condition: s\n");
    let cases: [Case; 3] = [
        ("many classes and counted repetitions", |n| {
            "[a-c\\d]{2,9}(?:x|\\Q.\\E)*".repeat(n * 3 / 4 / 24)
        }),
        ("a deep group nest", |n| {
            format!("{}a{}", "(".repeat(n * 3 / 8), ")".repeat(n * 3 / 8))
        }),
        ("a long run of counted nested groups", |n| {
            format!("{}a{}", "(?:".repeat(n / 8), "){2}".repeat(n / 8))
        }),
    ];
    for (name, build) in cases {
        let build = |n: usize| rule(build(n));
        grows_linearly_by(time_checks, name, build);
    }
}

#[test]
fn the_text_of_a_long_value_is_linear() {
    let cases: [Case; 6] = [
        ("a folded plain value", |n| {
            format!("level: x\n  {}b\n", "a ".repeat(n))
        }),
        ("a folded quoted value", |n| {
            format!("title: \"x\n  {}b\"\n", "a ".repeat(n))
        }),
        ("a quoted value of many lines", |n| {
            format!("title: 'x{}'\n", "\n  a".repeat(n))
        }),
        ("a folded block of many lines", |n| {
            format!("title: >\n{}", "  a\n".repeat(n))
        }),
        ("the blank lines after a block", |n| {
            format!("title: |+\n  a\n{}", "\n".repeat(n))
        }),
        ("a block of blank lines", |n| {
            format!("title: |+\n{}", "\n".repeat(n))
        }),
    ];
    for (name, build) in cases {
        grows_linearly_by(time_checks, name, build);
    }
}

#[test]
fn the_checks_of_a_long_modifier_chain_are_linear() {
    let cases: [Case; 3] = [
        // Each `utf16le` asks whether a `base64` follows it.
        ("a chain of flags before a base64", |n| {
            format!(
                "detection:\n  s:\n    Image{}|base64: a\n  condition: s\n",
                "|utf16le".repeat(n)
            )
        }),
        // Each `base64` asks whether a wildcard modifier came before it.
        ("a chain of base64 after a wildcard", |n| {
            format!(
                "detection:\n  s:\n    Image|contains{}: a\n  condition: s\n",
                "|base64".repeat(n)
            )
        }),
        // Each value is read against the whole chain.
        ("a long list of values on a long chain", |n| {
            let values = "      - a\n".repeat(n);
            format!(
                "detection:\n  s:\n    Image{}:\n{values}  condition: s\n",
                "|contains".repeat(n)
            )
        }),
    ];
    for (name, build) in cases {
        grows_linearly_by(time_checks, name, build);
    }
}

#[test]
fn a_correlation_of_many_rules_reads_in_linear_time() {
    let build = |n: usize| {
        let names: Vec<String> = (0..n).map(|i| format!("r{i}")).collect();
        format!(
            "title: c\ncorrelation:\n  type: temporal\n  timespan: 5m\n  rules: [{}]\n  condition: {}\n",
            names.join(", "),
            names.join(" and ")
        )
    };
    grows_linearly_by(time_reading, "rules in a list and in a text", build);
}
