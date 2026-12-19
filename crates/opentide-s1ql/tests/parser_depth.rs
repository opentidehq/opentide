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
use opentide_s1ql::{Context, analyze_with, debug_errors, debug_roundtrip};

/// Runs `f` on a thread with a 1 MB stack, as the browser module has.
#[expect(
    clippy::expect_used,
    reason = "a test helper outside #[test] functions: a panic fails the test"
)]
fn on_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(f)
        .expect("a thread")
        .join()
        .expect("no stack overflow, no panic");
}

const MILLION: usize = 1_000_000;

/// The nesting floor.
const FLOOR: usize = 1_000;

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
            assert!(errors.is_empty(), "{head}: {errors:?}");
            assert_eq!(error_diagnostics(&source), 0, "{head}");
            lossless(&source);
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
            ] {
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
        let source = format!("f(){} = 1", ".g()".repeat(5_000));
        assert!(lossless(&source) <= 1);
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
