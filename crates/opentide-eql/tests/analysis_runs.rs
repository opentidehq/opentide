//! The analysis on the parser's tree, through the crate's public functions (#1425 review): long
//! arithmetic runs on a 1 MB stack, many comments in linear time, broken input no noisier than
//! its syntax error, and highlighting that still reads names and literals after a typo.

use opentide_eql::{analyze, completions, ecs_diagnostics, hover, sequences, signature_help};
use std::time::{Duration, Instant};

/// Runs `f` on a 1 MB stack, as the browser module does.
fn on_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(f)
        .map(std::thread::JoinHandle::join)
        .unwrap_or_else(|e| panic!("spawn: {e}"))
        .unwrap_or_else(|_| panic!("overflowed or panicked"))
}

/// A run of `+ - * / %` is 20,000 levels deep once nested to the left, as tree-sitter nested
/// it; the operand types are folded in a loop (it overflowed at 3,000 terms, tree-sitter too).
#[test]
fn a_long_arithmetic_run_is_analysed_on_a_small_stack() {
    for op in [" + ", " - ", " * ", " / ", " % "] {
        let source = format!("process where a == {}", vec!["1"; 20_000].join(op));
        let started = Instant::now();
        let errors = on_small_stack(move || {
            let result = analyze(&source);
            let _ = ecs_diagnostics(&source);
            let _ = sequences(&source);
            let _ = hover(&source, source.len() - 1);
            let _ = completions(&source, source.len());
            let _ = signature_help(&source, source.len());
            result
                .diagnostics
                .iter()
                .filter(|d| d.code == "eql_parse_error")
                .count()
        });
        assert_eq!(errors, 0, "{op}");
        assert!(
            started.elapsed() < Duration::from_secs(60),
            "{op}: {:?}",
            started.elapsed()
        );
    }
}

/// The analysis's steps for `run(make(n))` and `run(make(4 * n))`: fails unless the larger
/// takes fewer than 8 times the smaller's, where linear work takes 4 times and quadratic 16.
/// Steps are counted on the thread that runs (`opentide_eql::steps`), not timed, so the check
/// is deterministic.
fn assert_steps_linear(name: &str, n: usize, make: impl Fn(usize) -> String, run: impl Fn(&str)) {
    let steps = |k: usize| {
        let source = make(k);
        let before = opentide_eql::steps();
        run(&source);
        opentide_eql::steps() - before
    };
    let (small, large) = (steps(n), steps(4 * n));
    assert!(small > 0, "{name}: no steps counted");
    assert!(
        large < small * 8,
        "{name}: {small} steps for {n}, {large} for {}: not linear",
        4 * n
    );
}

/// Many comments stay linear: 40,000 of them took about 8 s when the tree-sitter-shaped view
/// inserted each into its node on its own (quadratic). They are trivia in the parser's tree now,
/// which the spans' walks step over (counted).
#[test]
fn many_comments_are_linear() {
    let source = |n: usize| format!("process where a == 1 and {}b == 2", "/* c */ ".repeat(n));
    let full = source(40_000);
    let result = on_small_stack(move || analyze(&full));
    assert!(
        !result
            .diagnostics
            .iter()
            .any(|d| d.code == "eql_parse_error"),
        "{:?}",
        result.diagnostics.first()
    );
    assert_steps_linear("comments", 10_000, source, |q| drop(analyze(q)));
}

/// An unfinished call is its syntax error alone: no arity or argument-type finding for the
/// fragment, as the tree-sitter engine had none.
#[test]
fn an_unfinished_expression_is_only_its_syntax_error() {
    for source in [
        "process where startsWith(a, ".to_string(),
        "process where length(".to_string(),
        "process where cidrMatch(source.ip, ".to_string(),
        "process where a + ".to_string(),
        format!("process where {}a", "length(".repeat(1_500)),
    ] {
        let codes: Vec<String> = on_small_stack({
            let source = source.clone();
            move || {
                analyze(&source)
                    .diagnostics
                    .into_iter()
                    .map(|d| d.code)
                    .collect()
            }
        });
        let head: String = source.chars().take(40).collect();
        assert!(
            codes
                .iter()
                .all(|c| c == "eql_parse_error" || c == "eql_expression_depth"),
            "{head}: {codes:?}"
        );
        assert!(codes.len() <= 2, "{head}: {codes:?}");
    }
}

/// After a typo, names, strings and numbers keep their highlight.
#[test]
fn a_broken_query_still_highlights_its_names_and_literals() {
    let source = "process wehre a == 1 and b == \"x\"";
    let tokens = analyze(source).tokens;
    let capture_of = |text: &str| {
        let start = source.find(text).unwrap_or(usize::MAX);
        tokens
            .iter()
            .find(|t| t.span.start == start)
            .map(|t| t.capture.clone())
    };
    for (text, capture) in [("1", "number"), ("\"x\"", "string")] {
        assert_eq!(capture_of(text).as_deref(), Some(capture), "{text}");
    }
    let names = tokens.iter().filter(|t| t.capture == "variable").count();
    assert!(names >= 2, "{tokens:?}");
}

/// A run with a doubled or trailing operator highlights each token once (the tree-sitter-shaped
/// view re-nested such a run and emitted a whole operand twice).
#[test]
fn a_broken_run_highlights_each_token_once() {
    for source in [
        "process where a and b and",
        "process where x and y and and b",
        "process where a in~ (\"a\") and b like~ \"*.dll\" and",
    ] {
        let tokens = analyze(source).tokens;
        let mut spans: Vec<_> = tokens.iter().map(|t| (t.span.start, t.span.end)).collect();
        let all = spans.len();
        spans.sort_unstable();
        spans.dedup();
        assert_eq!(spans.len(), all, "{source}: {tokens:?}");
    }
}

/// A pipe whose name or arguments the parser could not read is its syntax error alone: no
/// `unrecognized pipe` naming the error region, no argument count over it.
#[test]
fn a_broken_pipe_is_only_its_syntax_error() {
    for source in [
        "process where true | in head 5",
        "process where process.pid =| = \"4624\"",
        "\"dns\" where (false) | tail 10\n\"dns\" where (false) | tail 10",
        // A sample's pipe with no name is not also a pipe on a sample.
        "sample by a [a where true] [b where true] | (",
        // An argument that is an error region is not counted.
        "process where true | head 1 x",
    ] {
        let codes: Vec<String> = analyze(source)
            .diagnostics
            .into_iter()
            .map(|d| d.code)
            .collect();
        assert_eq!(codes, ["eql_parse_error"], "{source}");
    }
}

/// Whether a comparison is translated to a query is decided once per run level, not by
/// climbing a long `or` run again for each comparison in it: 40,000 of them stay linear.
#[test]
fn a_long_run_of_field_comparisons_is_linear() {
    let source = format!(
        "process where {} or true",
        vec!["a == b"; 40_000].join(" or ")
    );
    let errors = on_small_stack(move || analyze(&source).diagnostics.len());
    assert_eq!(errors, 0, "an `or` with `true` is folded away");
    assert_steps_linear(
        "field comparisons",
        2_000,
        |n| format!("process where {} or true", vec!["a == b"; n].join(" or ")),
        |q| drop(analyze(q)),
    );
}

/// A run with a trailing or doubled operator reports each finding once: the tree-sitter-shaped
/// view nested such a run so that its last operand stood under two levels, and checked it
/// twice.
#[test]
fn a_broken_run_reports_each_finding_once() {
    for source in [
        "process where a == 1 or b == c or",
        "process where a == b or c == d or e == f or",
        "process where a == b and c == d and",
        "process where (c == d or or e == f) or",
    ] {
        let diagnostics = analyze(source).diagnostics;
        let mut seen: Vec<String> = diagnostics.iter().map(|d| format!("{d:?}")).collect();
        let all = seen.len();
        seen.sort();
        seen.dedup();
        assert_eq!(seen.len(), all, "{source}: {diagnostics:#?}");
        assert!(
            diagnostics.iter().any(|d| d.code == "eql_field_comparison"),
            "{source}: {diagnostics:#?}"
        );
    }
}

/// Broken input with a problem at every step stays linear on every surface: each problem's
/// token is found by a binary search (a call with 20,000 empty arguments took seconds per
/// surface when each was looked up from the root), and so is whether a node holds one.
#[test]
fn many_problems_are_linear() {
    let every = |q: &str| {
        let _ = analyze(q);
        let _ = ecs_diagnostics(q);
        let _ = hover(q, q.len() / 2);
        let _ = completions(q, q.len());
    };
    assert_steps_linear(
        "empty arguments",
        2_000,
        |n| format!("process where foo({}a)", ", ".repeat(n)),
        every,
    );
    assert_steps_linear(
        "doubled or",
        1_000,
        |n| {
            format!(
                "process where {}",
                vec!["a == b or or c == d"; n].join(" or ")
            )
        },
        every,
    );
    // And at full size on a small stack (a hang fails on nextest's timeout).
    on_small_stack(move || {
        every(&format!("process where foo({}a)", ", ".repeat(20_000)));
        every(&format!(
            "process where {}",
            vec!["a == b or or c == d"; 10_000].join(" or ")
        ));
    });
}

/// Arithmetic nested in parentheses, `((1 + 1) + 1) …`, is typed once per run: each run is the
/// left operand of the run around it, and was typed again at each depth.
#[test]
fn nested_arithmetic_is_linear() {
    assert_steps_linear(
        "nested arithmetic",
        100,
        |n| format!("process where {}1{} == 1", "(".repeat(n), " + 1)".repeat(n)),
        |q| drop(analyze(q)),
    );
}

/// A chain of `not` is spanned only when the parser found a problem: each `not` was spanned
/// down to its comparison, quadratic in the chain.
#[test]
fn a_long_chain_of_not_is_linear() {
    assert_steps_linear(
        "chained not",
        100,
        |n| format!("process where {}a == 1", "not ".repeat(n)),
        |q| drop(analyze(q)),
    );
}

/// Hover walks down the path to its offset and spans one node at each level: in a chain of
/// `not` each span ends at the chain's last leaf, so a walk of its own at every level made
/// hover quadratic in the depth (a flat 530,000 steps at the parser's limit, twice for the
/// fuzz target's two offsets inside it, #2792). The walk's edges are remembered now.
#[test]
fn hover_in_a_deep_chain_of_not_is_linear() {
    assert_steps_linear(
        "hover in a chain of not",
        100,
        |n| format!("process where {}a == 1", "not ".repeat(n)),
        |q| drop(hover(q, q.len() / 2)),
    );
}

/// A chain of `not` the parser found a problem in (no operand) is spanned once per `not` to
/// see whether the problem is in it, each a walk down the rest of the chain: quadratic in the
/// depth, a flat 530,000 steps at the parser's limit (#2792). The walk's edges are remembered.
#[test]
fn a_broken_chain_of_not_is_linear() {
    assert_steps_linear(
        "broken chain of not",
        100,
        |n| format!("process where {}", "not ".repeat(n)),
        |q| drop(analyze(q)),
    );
}

/// A chain of unary signs is unwound to its operand once: each sign's type was found by a loop
/// down the rest of the chain, quadratic in it (#2792).
#[test]
fn a_long_chain_of_signs_is_linear() {
    assert_steps_linear(
        "chained signs",
        100,
        |n| format!("process where {}1 == 1", "- ".repeat(n)),
        |q| drop(analyze(q)),
    );
}

/// Unclosed calls around a long run: a span's end is found from the end of each node's
/// children, and hover spans only the child that holds the offset.
#[test]
fn unclosed_nesting_around_a_long_run_is_linear() {
    // Depth and width grow together: the old O(depth × width) grew 16 times for each 4.
    for open in ["f(", "("] {
        assert_steps_linear(
            open,
            4_000,
            |n| {
                format!(
                    "process where {}{}",
                    open.repeat(n / 100),
                    vec!["a == 1"; n].join(" or ")
                )
            },
            |q| {
                let _ = analyze(q);
                let _ = hover(q, q.len() - 2);
            },
        );
    }
}

/// Past the parser's depth limit, a ladder of `or`, `and`, `not (` leaves one error node that
/// holds the rest of the query; every expression above it spans down to it, so a span's end is
/// found from the end of a node's children, not by reading them all: the work stops growing
/// with the input at the limit (it grew by the error node's width for each of about 1,000
/// expressions, and 5,000 levels took a minute in deep_queries).
#[test]
fn a_ladder_past_the_depth_limit_stops_growing() {
    let ladder = |n: usize| {
        format!(
            "process where {}c == 3{}",
            "a == 1 or b == 2 and not (".repeat(n),
            ")".repeat(n)
        )
    };
    let steps = |n: usize| {
        let source = ladder(n);
        let before = opentide_eql::steps();
        let _ = analyze(&source);
        opentide_eql::steps() - before
    };
    let (past, far) = (steps(1_000), steps(4_000));
    assert!(
        far < past * 2,
        "{past} steps for 1,000 levels, {far} for 4,000: growing past the limit"
    );
}

/// A long `in` list, valid or broken by a trailing comma, stays linear in each function that
/// counts its steps (`analyze`, `hover`, `completions`; `ecs_diagnostics`, `sequences` and
/// `signature_help` take none on it). The #1425 review measured 6.5 s at 5,000 elements and
/// 106 s at 20,000 broken. Its ranges: `linear_ranges.rs`.
#[test]
fn a_long_in_list_is_linear() {
    for tail in ["", " ,"] {
        let list = move |n: usize| {
            let items: Vec<String> = (0..n).map(|i| format!("f{i}")).collect();
            format!("process where a in ({}{tail})", items.join(" , "))
        };
        assert_steps_linear(&format!("analyze{tail}"), 1_000, list, |q| drop(analyze(q)));
        assert_steps_linear(&format!("hover{tail}"), 1_000, list, |q| {
            drop(hover(q, q.len() / 2));
        });
        assert_steps_linear(&format!("completions{tail}"), 1_000, list, |q| {
            drop(completions(q, q.len() - 1));
        });
    }
}
