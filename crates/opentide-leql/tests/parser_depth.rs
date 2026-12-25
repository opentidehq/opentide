//! Inputs that stress the lexer and the parser on a 1 MB stack: one token of every class a
//! million characters long, runs of every piece, long chains and nesting past the limit. None
//! may overflow the stack, hang, or lose a byte (ADR 0012, decision 4).

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod support;

use opentide_leql::{Context, Profile, analyze_with, debug_syntax};
use support::on_small_stack;

const MILLION: usize = 1_000_000;

/// The tree is the source, and the analysis runs: the number of syntax errors.
fn lossless(source: &str) -> usize {
    let catalog = support::catalog();
    let (root, errors) = debug_syntax(source);
    assert!(root.to_string() == source, "the tree lost bytes");
    let result = analyze_with(
        source,
        &Context {
            profile: Profile::Rule,
            catalog: Some(&catalog),
            event_types: &[],
        },
    );
    if errors > 0 {
        assert_eq!(result.diagnostics.len(), 1);
    }
    errors
}

#[test]
fn one_huge_token_of_every_class() {
    on_small_stack(|| {
        for source in [
            format!("where({})", "x".repeat(MILLION)),
            format!("where(a = {})", "x".repeat(MILLION)),
            format!("where({} = 1)", "a.".repeat(MILLION / 2)),
            format!("where(a = \"{}\")", "é".repeat(MILLION / 2)),
            format!("where(a = '''{}", "'".repeat(MILLION)),
            format!("where(a = \"{}", "x".repeat(MILLION)),
            format!("where(/{}/i)", "\\/".repeat(MILLION / 2)),
            format!("where(/{}", "(".repeat(MILLION)),
            format!("where(a = ${{{}}})", "v".repeat(MILLION)),
            format!("where(a = ${{{}", "v".repeat(MILLION)),
            format!("where(a = {})", "\\ ".repeat(MILLION / 2)),
            format!("where(a){}", " \t\r\n".repeat(MILLION / 4)),
            "\u{feff}".repeat(MILLION / 3),
        ] {
            lossless(&source);
        }
    });
}

#[test]
fn runs_of_every_piece() {
    on_small_stack(|| {
        for piece in [
            "(", ")", "[", "]", ",", ":", "/", "=", "!", "<", ">", "!=", "\"", "'", "${", "}",
            "\\", "not ", "where(", "a ", "a=",
        ] {
            for source in [
                piece.repeat(MILLION / 10 / piece.len()),
                format!("where(a = {})", piece.repeat(MILLION / 20 / piece.len())),
            ] {
                lossless(&source);
            }
        }
    });
}

#[test]
fn long_chains_are_flat() {
    on_small_stack(|| {
        for source in [
            format!("where(a=1{})", " OR a=1".repeat(20_000)),
            format!("where(a=1{})", " AND a=1".repeat(20_000)),
            format!("where(a{})", " a".repeat(100_000)),
            format!("where(a=1{})", " OR b AND NOT c".repeat(10_000)),
            format!("where(a IN [{}b])", "b,".repeat(100_000)),
            format!("groupby({}b)", "b,".repeat(100_000)),
        ] {
            assert_eq!(lossless(&source), 0);
        }
    });
}

#[test]
fn nesting_to_the_limit_parses_and_past_it_is_one_error() {
    on_small_stack(|| {
        let nested = |n: usize| {
            format!(
                "where({}a=1{})",
                "NOT (b AND c OR ".repeat(n),
                ")".repeat(n)
            )
        };
        assert_eq!(lossless(&nested(1_000)), 0);
        assert_eq!(lossless(&nested(1_001)), 1);
        for source in [
            format!("where({}", "(".repeat(MILLION / 2)),
            "where(a = [".repeat(MILLION / 20),
            "NOCASE(".repeat(MILLION / 10),
        ] {
            assert!(lossless(&source) > 0);
        }
    });
}
