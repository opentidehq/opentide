//! Inputs that stress the lexer and the parser, on the 1 MB stack of the browser module: one
//! token of every class a million characters long, runs of every one-character piece, chains of
//! operators, and nesting at the floor (1,000 levels, which
//! `crates/opentide-analysis/tests/deep_queries.rs` holds) and past the limit. None may
//! overflow the stack, hang, or lose a byte (ADR 0012, decision 4).

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]

use opentide_core::Severity;
use opentide_parse::TREE_BUDGET;
use opentide_s1ql::{Context, analyze_with, debug_errors, debug_roundtrip};

/// Runs `f` on a thread with a 1 MB stack, as the browser module has.
fn on_small_stack(f: impl FnOnce() + Send + 'static) {
    on_stack(1 << 20, f);
}

/// The stack the deepest nesting must fit in on Linux: three quarters of the browser module's
/// 1 MB. A debug build's frames are larger on Windows than here, so a parse that needs
/// most of 1 MB here overflows it there (#4123): the room left is what Windows' frames take.
#[cfg(target_os = "linux")]
const HEADROOM_STACK: usize = 768 << 10;

/// Runs `f` on a thread with a stack of `bytes`.
#[expect(
    clippy::expect_used,
    reason = "a test helper outside #[test] functions: a panic fails the test"
)]
fn on_stack(bytes: usize, f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(bytes)
        .spawn(f)
        .expect("a thread")
        .join()
        .expect("no stack overflow, no panic");
}

const MILLION: usize = 1_000_000;

/// The nesting floor.
const FLOOR: usize = 1_000;

/// The first lines of a parse's errors, for an assertion's message (an error holds its whole path).
fn brief(errors: &[opentide_parse::SyntaxError]) -> String {
    errors
        .iter()
        .take(2)
        .map(|e| e.message.clone())
        .collect::<Vec<_>>()
        .join("; ")
}

/// The tree is the source, and the analysis (checks, highlight) runs: the number of syntax
/// errors.
fn lossless(source: &str) -> usize {
    let (text, errors) = debug_roundtrip(source);
    assert!(text == source, "the tree lost bytes");
    let _ = analyze_with(source, &Context::RULE);
    errors
}

/// The number of errors the analysis reports.
fn error_diagnostics(source: &str) -> usize {
    analyze_with(source, &Context::RULE)
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count()
}

#[test]
fn one_huge_token_of_every_class() {
    on_small_stack(|| {
        for source in [
            "x".repeat(MILLION),
            format!("a = {}", "x".repeat(MILLION)),
            format!("{}.b = 1", "a.".repeat(MILLION / 2)),
            format!("a = '{}'", "x".repeat(MILLION)),
            format!("a = '{}", "x".repeat(MILLION)),
            format!("a = '{}'", "\\'".repeat(MILLION / 2)),
            format!("a = '{}", "\\'".repeat(MILLION / 2)),
            format!("a = \"{}\"", "é".repeat(MILLION / 2)),
            format!("a = \"\"\"{}\"\"\"", "x".repeat(MILLION)),
            format!("a = \"\"\"{}", "\"".repeat(MILLION)),
            format!("a = r'{}'", "\\".repeat(MILLION)),
            format!("a = r'{}", "x".repeat(MILLION)),
            format!("a = r\"{}", "x".repeat(MILLION)),
            format!("$\"{}\"", "\\d".repeat(MILLION / 2)),
            format!("$\"{}", "x".repeat(MILLION)),
            format!("a matches '{}'", "\\\\.".repeat(MILLION / 3)),
            format!("a = {}", "1".repeat(MILLION)),
            format!("a = {}", "1_".repeat(MILLION / 2)),
            format!("a = {}", "7z".repeat(MILLION / 2)),
            format!("#{}", "a".repeat(MILLION)),
            format!("`{}`", "a".repeat(MILLION)),
            format!("`{}", "a".repeat(MILLION)),
            format!("// {}", "x".repeat(MILLION)),
            format!("a{}", " \t\r\n".repeat(MILLION / 4)),
            format!("{}a", "\u{feff}".repeat(MILLION / 3)),
            "“".repeat(MILLION / 3),
            "é".repeat(MILLION / 2),
            format!("a{}", "\u{a0}".repeat(MILLION / 2)),
            format!("{}= 1", "\\ ".repeat(MILLION / 2)),
            format!("a {} 'x'", "contains:".repeat(MILLION / 9)),
            format!("In{}Contains", " ".repeat(MILLION)),
            format!("a = 1 | {}", "x ".repeat(MILLION / 2)),
        ] {
            eprintln!("{}", source.chars().take(12).collect::<String>());
            lossless(&source);
        }
    });
}

#[test]
fn runs_of_every_piece() {
    on_small_stack(|| {
        for piece in [
            "*", "?", ":", ",", "-", "+", "=", "==", "!", "!=", "<", "<=", ">", ">=", "(", ")",
            "[", "]", "\\", "'", "\"", "\"\"\"", "`", "#", "$", "$\"", "r'", "|", "||", "&&", "&",
            "/", "//", "%", "->", ".", "_", "0", "1.", "\u{0}", "and ", "or ", "not ", "in ",
            "any(",
        ] {
            // A one-character piece has no repetition in its pattern: a run of them is many
            // tokens, not one long one, so 100,000 pieces show the parser's handling of each
            // (`long_runs.rs` holds the growth).
            for source in [
                piece.repeat(MILLION / 10 / piece.len()),
                format!("a = {}", format!("{piece} ").repeat(MILLION / 40)),
            ] {
                eprintln!("{piece}");
                lossless(&source);
            }
        }
    });
}

#[test]
fn chains_of_operators_are_flat_and_clean() {
    on_small_stack(|| {
        for (op, term) in [
            (" or ", "a = 1"),
            (" and ", "a = 1"),
            (" ", "a = 1"),
            (" || ", "a = 1"),
            (" && ", "a = 1"),
            (" + ", "a"),
            (" - ", "a"),
            (" * ", "a"),
            (" / ", "a"),
            (" % ", "a"),
        ] {
            let source = vec![term; 20_000].join(op);
            let (text, errors) = debug_roundtrip(&source);
            assert!(text == source, "{op}");
            assert_eq!(errors, 0, "{op}");
            let _ = analyze_with(&source, &Context::RULE);
        }
    });
}

#[test]
fn chains_of_prefixes_and_dangling_operators_are_one_error() {
    on_small_stack(|| {
        for source in [
            format!("{}a", "!".repeat(MILLION)),
            format!("{}a", "not ".repeat(MILLION / 4)),
            format!("{}a", "- ".repeat(MILLION / 2)),
            format!("a{}", " or".repeat(MILLION / 3)),
            format!("a{}", " and".repeat(MILLION / 4)),
            format!("a{}", " =".repeat(MILLION / 2)),
            format!("a{}", " = a".repeat(MILLION / 4)),
            format!("a{}", " ? a".repeat(MILLION / 4)),
        ] {
            lossless(&source);
            // However many errors recovery records, the query gets one diagnostic.
            let errors = error_diagnostics(&source);
            assert!(errors <= 1, "{}: {errors} errors", &source[..8]);
        }
    });
}

/// What can stand before a group inside a query: the operators of every precedence level, so a
/// level of nesting is reached through every depth of the binary loop. Each carries the nodes it
/// leaves open around the group (the toolkit's budget, `TREE_BUDGET`, is 4,032 open nodes, which
/// a level of seven cannot repeat 1,000 times: ADR 0012, "the shapes the floor does not cover").
const CONTEXTS: [(&str, usize); 10] = [
    ("", 0),
    ("a or ", 1),
    ("a b ", 1),
    ("a = ", 1),
    ("a = b + ", 2),
    ("a = b * ", 2),
    ("a or b = c * d + ", 4),
    ("a b = c + d * ", 4),
    ("a or b c = d + e * ", 5),
    ("a and b = c * d + e * ", 5),
];

/// How a level is opened and closed, the levels it costs of the limit (a prefix operator or a
/// ternary is one besides the group), and the nodes it opens.
const OPENERS: [(&str, &str, usize, usize); 9] = [
    ("(", ")", 1, 1),
    ("lower(", ")", 1, 2),
    ("lower(a, ", ")", 1, 2),
    ("lower(a).lower(", ")", 1, 3),
    ("!(", ")", 2, 2),
    ("not (", ")", 2, 2),
    ("- (", ")", 2, 2),
    ("a ? (", ") : b", 2, 2),
    ("a ? ", " : b", 1, 1),
];

/// Every context before every opener, `levels` of the limit deep (closed or not), as the text and
/// the nodes a level opens.
fn mixed_shapes(levels: usize, closed: bool) -> Vec<(String, usize)> {
    let mut shapes = Vec::new();
    for (before, nodes_before) in &CONTEXTS {
        for (open, close, cost, nodes) in OPENERS {
            // After a term, `-` is a subtraction, not a prefix: one level, not two.
            if *before == "a b " && open == "- (" {
                continue;
            }
            let unit = format!("{before}{open}");
            let times = levels.div_ceil(cost);
            let mut source = unit.repeat(times);
            if closed {
                source.push_str("a = 1");
                source.push_str(&close.repeat(times));
            }
            shapes.push((source, nodes_before + nodes));
        }
    }
    shapes
}

/// Every construct that recurses, closed, at the nesting floor: no error, no overflow.
#[test]
fn every_recursive_construct_parses_at_the_floor() {
    on_small_stack(|| {
        let n = FLOOR;
        let wrap = |open: &str, close: &str| format!("{}a = 1{}", open.repeat(n), close.repeat(n));
        for source in [
            wrap("(", ")"),
            // A prefix and a group are a level each.
            format!("{}a = 1{}", "!(".repeat(n / 2), ")".repeat(n / 2)),
            wrap("lower(", ")"),
            format!("{}a{}", "lower(".repeat(n), ")".repeat(n)),
            format!("{}lower(a)", "!".repeat(n - 1)),
            format!("{}lower(a)", "not ".repeat(n - 1)),
            format!("{}1", "- ".repeat(n)),
            format!("{}a = b{}", "(a = 1 and ".repeat(n), ")".repeat(n)),
            format!("{}a{}", "a ? ".repeat(n - 1), " : b".repeat(n - 1)),
        ] {
            let head: String = source.chars().take(24).collect();
            let errors = debug_errors(&source);
            assert!(errors.is_empty(), "{head}: {}", brief(&errors));
            assert_eq!(error_diagnostics(&source), 0, "{head}");
            lossless(&source);
        }
    });
}

/// The reviewers' shapes: a group right of a comparison inside arithmetic, at the floor.
#[test]
fn a_group_right_of_a_comparison_in_arithmetic_parses_at_the_floor() {
    on_small_stack(|| {
        for source in [
            format!("{}q = 1{}", "a = b * (".repeat(FLOOR), ")".repeat(FLOOR)),
            format!("{}q = 1{}", "a = b + (".repeat(FLOOR), ")".repeat(FLOOR)),
            format!(
                "{}q = 1{}",
                "a = b * lower(".repeat(FLOOR),
                ")".repeat(FLOOR)
            ),
        ] {
            let head: String = source.chars().take(24).collect();
            let errors = debug_errors(&source);
            assert!(errors.is_empty(), "{head}: {}", brief(&errors));
            assert_eq!(error_diagnostics(&source), 0, "{head}");
            lossless(&source);
        }
    });
}

/// Every operator context before every opener: the nesting floor where the level's nodes fit
/// the toolkit's budget; where they do not, the stop is the budget's one error, never an overflow.
#[test]
fn mixed_shapes_hold_the_floor_or_stop_at_the_budget() {
    on_small_stack(|| {
        for (source, nodes) in mixed_shapes(FLOOR, true) {
            let head: String = source.chars().take(32).collect();
            let errors = debug_errors(&source);
            lossless(&source);
            if nodes * FLOOR <= TREE_BUDGET - 64 {
                assert!(errors.is_empty(), "{head}: {}", brief(&errors));
                assert_eq!(error_diagnostics(&source), 0, "{head}");
            } else {
                // The budget stops it: one error, and it names the nesting.
                assert!(errors.len() <= 1, "{head}: {}", brief(&errors));
                assert!(error_diagnostics(&source) <= 1, "{head}");
            }
        }
    });
}

/// The same shapes with as many levels as the toolkit's budget leaves them (600 of a level that
/// opens seven nodes): clean.
#[test]
fn mixed_shapes_parse_to_their_budget() {
    on_small_stack(|| {
        for (before, nodes_before) in CONTEXTS {
            for (open, close, cost, nodes) in OPENERS {
                if before == "a b " && open == "- (" {
                    continue;
                }
                let per_level = nodes_before + nodes;
                let times = ((TREE_BUDGET - 64) / per_level / cost).min(FLOOR / cost);
                let source = format!(
                    "{}a = 1{}",
                    format!("{before}{open}").repeat(times),
                    close.repeat(times)
                );
                let errors = debug_errors(&source);
                assert!(
                    errors.is_empty(),
                    "{before}{open} x{times}: {}",
                    brief(&errors)
                );
                assert_eq!(error_diagnostics(&source), 0, "{before}{open} x{times}");
            }
        }
    });
}

#[test]
fn nesting_past_the_limit_is_one_error() {
    on_small_stack(|| {
        for n in [1_100, 5_000, MILLION / 4] {
            for source in [
                "(".repeat(n),
                format!("{}a{}", "(".repeat(n), ")".repeat(n)),
                "!(".repeat(n),
                "lower(".repeat(n),
                format!("{}a{}", "lower(".repeat(n), ")".repeat(n)),
                "!".repeat(n),
                "not ".repeat(n),
                "- ".repeat(n),
                "a ? ".repeat(n),
                "a = (".repeat(n),
                "any(a, ".repeat(n),
            ]
            .into_iter()
            .chain(
                (n == 5_000)
                    .then(|| ["a = b * (".repeat(n), "a or b c = d + e * lower(".repeat(n)])
                    .into_iter()
                    .flatten(),
            )
            .chain(
                // Every shape just past the limit, and the reviewers' two a good deal further.
                mixed_shapes(n, false)
                    .into_iter()
                    .filter(|_| n == 1_100)
                    .map(|(source, _)| source),
            ) {
                lossless(&source);
                assert!(
                    error_diagnostics(&source) <= 1,
                    "{}: more than one diagnostic",
                    &source[..8]
                );
                assert!(!debug_errors(&source).is_empty(), "{}", &source[..8]);
            }
        }
    });
}

/// A method chain longer than the limit is one error, not a tree thousands of levels deep.
#[test]
fn a_method_chain_past_the_limit_is_one_error() {
    on_small_stack(|| {
        let source = format!("a{} = 1", ".b()".repeat(5_000));
        let errors = lossless(&source);
        assert!(errors <= 1, "{errors}");
        for source in [
            format!("f(){} = 1", ".g()".repeat(5_000)),
            format!("(a){} = 1", ".b.c()".repeat(5_000)),
            "a[*].f(".repeat(5_000),
        ] {
            assert!(lossless(&source) <= 1, "{}", &source[..8]);
        }
    });
}

/// A valid query of millions of terms: looking ahead must not run the parser's fuel out.
#[test]
fn a_huge_valid_query_parses() {
    on_small_stack(|| {
        for source in [
            "a = 1 ".repeat(500_000),
            vec!["a = 'x'"; 400_000].join(" or "),
            vec!["a"; 1_000_000].join(" + "),
            format!("a in ({})", vec!["1"; 500_000].join(", ")),
            format!("f({})", vec!["a"; 500_000].join(", ")),
            format!("any({}) = 1", vec!["a"; 500_000].join(", ")),
        ] {
            let (text, errors) = debug_roundtrip(&source);
            assert!(text == source && errors == 0, "{errors} errors");
        }
    });
}

/// The deepest shapes, at the nesting floor and past the limit, fit in three quarters of the
/// browser module's stack here, so that a debug build on Windows, whose frames are larger, keeps
/// them within 1 MB (#4123: `lower(` nested a thousand times took 809 KiB here and overflowed
/// there; `lower(a).lower(` took 807 KiB and did too; both with CI's `line-tables-only`).
/// Linux only: the other platforms' larger frames are what the room is for, and the 1 MB tests
/// above hold them.
#[cfg(target_os = "linux")]
#[test]
fn the_deepest_shapes_leave_room_for_larger_frames() {
    on_stack(HEADROOM_STACK, || {
        for source in [
            format!("{}a = 1{}", "(".repeat(FLOOR), ")".repeat(FLOOR)),
            format!("{}a{}", "lower(".repeat(FLOOR), ")".repeat(FLOOR)),
            format!("{}a{}", "lower(a).lower(".repeat(FLOOR), ")".repeat(FLOOR)),
            format!("{}a{}", "a[*].len(".repeat(FLOOR), ")".repeat(FLOOR)),
            format!("{}q = 1{}", "a = b * (".repeat(FLOOR), ")".repeat(FLOOR)),
            format!("{}a{}", "a ? ".repeat(FLOOR - 1), " : b".repeat(FLOOR - 1)),
        ] {
            let head: String = source.chars().take(24).collect();
            let errors = debug_errors(&source);
            assert!(errors.is_empty(), "{head}: {}", brief(&errors));
            lossless(&source);
        }
        for source in [
            "(".repeat(1_100),
            "lower(".repeat(1_100),
            "any(a, ".repeat(1_100),
        ] {
            lossless(&source);
            assert!(error_diagnostics(&source) <= 1, "{}", &source[..8]);
            assert!(!debug_errors(&source).is_empty(), "{}", &source[..8]);
        }
    });
}
