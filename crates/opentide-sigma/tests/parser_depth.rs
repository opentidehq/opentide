//! Inputs that stress the lexer and the parser, on the 1 MB stack of the browser module: one
//! token of every class a million characters long, runs of every one-character piece, deep
//! indentation, long chains of dashes, keys and conditions, and nesting past the limit. None may
//! overflow the stack, hang, or lose a byte (ADR 0012, decision 4).

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_sigma::{debug_errors, debug_roundtrip, syntax_diagnostics};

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
fn on_stack(bytes: usize, f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(bytes)
        .spawn(f)
        .expect("a thread")
        .join()
        .expect("no stack overflow, no panic");
}

const MILLION: usize = 1_000_000;

/// A condition document: `condition:` is where the grammar of conditions starts.
fn condition(text: &str) -> String {
    format!("detection:\n  s:\n    a: b\n  condition: {text}\n")
}

/// The tree is the source: the number of syntax errors.
fn lossless(source: &str) -> usize {
    let (text, errors) = debug_roundtrip(source);
    assert!(text == source, "the tree lost bytes");
    errors
}

#[test]
fn one_huge_token_of_every_class() {
    on_small_stack(|| {
        for source in [
            "x".repeat(MILLION),
            format!("a: {}", "x".repeat(MILLION)),
            format!("{}: 1", "x".repeat(MILLION)),
            format!("a: '{}'", "x".repeat(MILLION)),
            format!("a: '{}'", "''".repeat(MILLION / 2)),
            format!("a: '{}", "x".repeat(MILLION)),
            format!("a: \"{}\"", "x".repeat(MILLION)),
            format!("a: \"{}\"", "\\\"".repeat(MILLION / 2)),
            format!("a: \"{}", "\\\"".repeat(MILLION / 2)),
            format!("a: \"{}", "x".repeat(MILLION)),
            format!("'{}': 1", "x|".repeat(MILLION / 2)),
            format!("a{}: 1", "|b".repeat(MILLION / 2)),
            format!("a{}: 1", "|".repeat(MILLION)),
            format!("a: |\n{}", "  x\n".repeat(MILLION / 4)),
            format!("a: |\n  {}", "x".repeat(MILLION)),
            format!("a: >-\n{}", "\n".repeat(MILLION)),
            format!("# {}", "x".repeat(MILLION)),
            format!("a: b # {}", "x".repeat(MILLION)),
            format!("a: &{}", "x".repeat(MILLION)),
            format!("a: !{}", "x".repeat(MILLION)),
            format!("a: *{}", "x".repeat(MILLION)),
            format!("a: b{}c", " ".repeat(MILLION)),
            format!("a: b{}", "\n".repeat(MILLION)),
            format!("a: b{}", "\r\n".repeat(MILLION / 2)),
            format!("a:{}b", "\t".repeat(MILLION)),
            format!("{}a: b", "\t".repeat(MILLION)),
            format!("{}a: b", " ".repeat(MILLION)),
            format!("a:\n{}b: 1", " ".repeat(MILLION)),
            format!("a: {}", "1".repeat(MILLION)),
            format!("a: {}", "é".repeat(MILLION / 2)),
            format!("{}a: b", "\u{feff}".repeat(MILLION / 3)),
            format!("a: {}", "\u{a0}".repeat(MILLION / 2)),
            "“".repeat(MILLION / 3),
            "é".repeat(MILLION / 2),
            condition(&"x".repeat(MILLION)),
            condition(&format!("'{}'", "x ".repeat(MILLION / 2))),
            condition(&format!("\"{}\"", "x \\\"".repeat(MILLION / 4))),
            condition(&format!("{} 1 of x", "a ".repeat(MILLION / 2))),
            condition(&format!("a |{}", " b".repeat(MILLION / 2))),
            condition(&format!("1 of {}*", "x".repeat(MILLION))),
            condition(&"9".repeat(MILLION)),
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
            "-", "- ", ":", ": ", "? ", ",", "[", "]", "{", "}", "|", ">", "#", "&", "*", "!", "'",
            "\"", "\\", "%", "@", "`", "---", "...", "\t", "\n", "\n  ", "a:\n  ", "- a:\n  ",
        ] {
            // A one-character piece has no repetition in its pattern: a run of them is many
            // tokens, not one long one, so 100,000 pieces show the handling of each
            // (`long_runs.rs` holds the growth).
            for source in [
                piece.repeat(MILLION / 10 / piece.len()),
                format!("a: {}", format!("{piece} ").repeat(MILLION / 40)),
                condition(&piece.repeat(MILLION / 10 / piece.len())),
            ] {
                eprintln!("{piece:?}");
                lossless(&source);
            }
        }
    });
}

#[test]
fn chains_of_keys_and_dashes() {
    on_small_stack(|| {
        for source in [
            "- ".repeat(MILLION / 2),
            "-\n".repeat(MILLION / 2),
            format!("{}a", "- ".repeat(MILLION / 2)),
            "a: ".repeat(MILLION / 3),
            "a:\n".repeat(MILLION / 2),
            format!("{}x", "a: b\n".repeat(MILLION / 5)),
            "- a: b\n".repeat(MILLION / 7),
            "? a\n".repeat(MILLION / 4),
            "a: &x 1\nb: *x\n".repeat(MILLION / 14),
            "---\n".repeat(MILLION / 4),
            "...\n".repeat(MILLION / 4),
            "%YAML 1.2\n---\n".repeat(MILLION / 14),
        ] {
            lossless(&source);
        }
    });
}

#[test]
fn chains_of_operators() {
    on_small_stack(|| {
        for source in [
            condition(&"not ".repeat(MILLION / 4)),
            condition(&format!("{}a", "not ".repeat(MILLION / 4))),
            condition(&format!("a{}", " or a".repeat(MILLION / 5))),
            condition(&format!("a{}", " and a".repeat(MILLION / 6))),
            condition(&format!("a{}", " a".repeat(MILLION / 2))),
            condition(&format!("a{}", " or".repeat(MILLION / 3))),
            condition(&format!("a{}", " and".repeat(MILLION / 4))),
            condition(&format!("a{}", " of".repeat(MILLION / 3))),
            condition(&"1 of ".repeat(MILLION / 5)),
            condition(&"all of ".repeat(MILLION / 6)),
            condition(&"|".repeat(MILLION)),
            condition(&format!("a{}", " | count()".repeat(MILLION / 10))),
        ] {
            lossless(&source);
            // However many errors recovery records, the file gets one diagnostic.
            assert!(syntax_diagnostics(&source).len() <= 1, "{}", &source[..8]);
        }
    });
}

#[test]
fn nesting_past_the_limit_is_one_error() {
    on_small_stack(|| {
        for source in [
            "[".repeat(MILLION),
            "{".repeat(MILLION),
            "a: [".repeat(MILLION / 4),
            format!("{}1{}", "[".repeat(MILLION / 2), "]".repeat(MILLION / 2)),
            format!("{}1{}", "{a: ".repeat(MILLION / 8), "}".repeat(MILLION / 8)),
            "- ".repeat(MILLION / 2),
            format!("{}a", "- ".repeat(MILLION / 2)),
            condition(&"(".repeat(MILLION)),
            condition(&format!(
                "{}a{}",
                "(".repeat(MILLION / 2),
                ")".repeat(MILLION / 2)
            )),
            condition(&"not (".repeat(MILLION / 5)),
            condition(&"(a and ".repeat(MILLION / 7)),
            condition(&"(a or ".repeat(MILLION / 6)),
        ] {
            assert_eq!(lossless(&source), 1, "{}", &source[..8.min(source.len())]);
        }
    });
}

/// Indentation: a mapping or a sequence nested a thousand lines deep and more. A million
/// characters of growing indentation is about 1,400 levels, past the grammar's limit.
#[test]
fn deep_indentation_is_one_error_past_the_limit() {
    on_small_stack(|| {
        for source in [
            (0..1_400).fold(String::new(), |mut s, i| {
                s.push_str(&" ".repeat(i));
                s.push_str("a:\n");
                s
            }),
            (0..1_400).fold(String::new(), |mut s, i| {
                s.push_str(&" ".repeat(i));
                s.push_str("- \n");
                s
            }),
            (0..1_000).fold(String::new(), |mut s, i| {
                s.push_str(&" ".repeat(2 * i));
                s.push_str("- a:\n");
                s
            }),
        ] {
            assert_eq!(lossless(&source), 1, "{} bytes", source.len());
        }
        // Well within the limit: parsed without an error.
        let shallow = (0..200).fold(String::new(), |mut s, i| {
            s.push_str(&" ".repeat(i));
            s.push_str("a:\n");
            s
        });
        assert_eq!(lossless(&shallow), 0);
    });
}

/// A valid mapping of a hundred thousand keys and a valid condition of a hundred thousand names:
/// looking for a key's colon or the end of a name must not run the parser's fuel out.
#[test]
fn a_huge_valid_document_parses() {
    on_small_stack(|| {
        let mut keys = String::new();
        for i in 0..100_000 {
            keys.push_str(&format!("k{i}: v{i}\n"));
        }
        let names = (0..100_000).map(|i| format!("n{i}")).collect::<Vec<_>>();
        for source in [
            keys,
            condition(&names.join(" or ")),
            condition(&names.join(" and ")),
            condition(&format!("({})", names.join(" or "))),
            format!("a:\n{}", "  - item\n".repeat(100_000)),
            format!("a: [{}]", names.join(", ")),
            format!(
                "a: {{{}}}",
                names
                    .iter()
                    .map(|n| format!("{n}: 1"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ] {
            let (text, errors) = debug_roundtrip(&source);
            assert!(text == source, "the tree lost bytes");
            assert_eq!(errors, 0, "{:?}", debug_errors(&source).first());
        }
    });
}

/// The deepest conditions, at the nesting floor and past the limit, fit in three quarters of the
/// browser module's stack here, so that a debug build on Windows, whose frames are larger, keeps
/// them within 1 MB (#4123: `(` nested past the limit took 977 KiB here and overflowed there).
/// Linux only: the other platforms' larger frames are what the room is for, and the 1 MB tests
/// above hold them.
#[cfg(target_os = "linux")]
#[test]
fn the_deepest_conditions_leave_room_for_larger_frames() {
    on_stack(HEADROOM_STACK, || {
        for text in [
            format!("{}a{}", "(".repeat(1_000), ")".repeat(1_000)),
            format!("{}a{}", "(a and ".repeat(1_000), ")".repeat(1_000)),
            // `not` and the group are a level each.
            format!("{}a{}", "not (".repeat(500), ")".repeat(500)),
        ] {
            assert_eq!(lossless(&condition(&text)), 0, "{}", &text[..8]);
        }
        for text in [
            "(".repeat(MILLION),
            "(a and ".repeat(MILLION / 7),
            "(a or ".repeat(MILLION / 6),
        ] {
            assert_eq!(lossless(&condition(&text)), 1, "{}", &text[..8]);
        }
    });
}

/// A long flat condition is not a deep one: each parenthesis and each `not` gives its level back.
#[test]
fn a_flat_condition_of_any_length_is_not_nested() {
    on_small_stack(|| {
        for (operand, operator) in [("(a)", " or "), ("not a", " and "), ("not (a)", " or ")] {
            let text = vec![operand; 5_000].join(operator);
            assert_eq!(lossless(&condition(&text)), 0, "{operand}");
        }
    });
}

/// What is wrong in a condition ends with it: the next document's own error is still reported.
#[test]
fn a_condition_that_does_not_parse_hides_no_document_after_it() {
    let second = condition("a b");
    for bad in ["a b", "a )", "a | foo", "(a", "a and", "| | |"] {
        let first = condition(bad);
        let alone = lossless(&first);
        assert!(alone > 0, "{bad}");
        assert_eq!(
            lossless(&format!("{first}---\n{second}")),
            alone + lossless(&second),
            "{bad}"
        );
    }
}
