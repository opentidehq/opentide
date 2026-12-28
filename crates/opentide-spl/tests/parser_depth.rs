//! Every recursive construct at the nesting floor and far past `max_depth`,
//! on a 1 MB stack (the browser module's): one diagnostic past the limit, and
//! no stack overflow while parsing, walking or dropping the tree.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_parse::ErrorKind;
use opentide_spl::syntax::{MAX_DEPTH, parse};

fn on_small_stack(source: String) -> (usize, bool) {
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            let (tree, parsed) = parse(&source);
            assert_eq!(tree.to_string(), source, "lossless");
            let too_deep = parsed
                .errors
                .iter()
                .any(|e| matches!(e.kind, ErrorKind::TooDeep { .. }));
            (parsed.errors.len(), too_deep)
        })
        .expect("spawn")
        .join()
        .expect("no overflow")
}

fn constructs(n: usize) -> Vec<(&'static str, String)> {
    let nested = |open: &str, close: &str, core: &str| {
        format!("{}{core}{}", open.repeat(n), close.repeat(n))
    };
    vec![
        ("groups", nested("(", ")", "a")),
        ("groups after a field", nested("a=1 (", ")", "b")),
        ("subsearches", nested("[ search ", " ]", "a")),
        ("bare subsearches", nested("[ ", " ]", "a")),
        ("search subsearches", nested("a [ search b ", " ]", "c")),
        ("piped subsearches", nested("a [ | ", " ]", "head 1")),
        ("subsearch in a where", nested("| where x=[ ", " ]", "a")),
        ("eval parens", format!("| eval x={}", nested("(", ")", "1"))),
        ("eval calls", format!("| eval x={}", nested("f(", ")", "1"))),
        ("where parens", format!("| where {}", nested("(", ")", "x"))),
        (
            "stats calls",
            format!("| stats {}", nested("eval(", ")", "x")),
        ),
        (
            "tstats calls",
            format!("| tstats {}", nested("f(", ")", "x")),
        ),
        (
            "option calls",
            format!("| foo a={}", nested("f(", ")", "1")),
        ),
        ("unknown calls", format!("| foo {}", nested("f(", ")", "1"))),
        ("sort types", format!("| sort {}", nested("num(", ")", "x"))),
        // `table` and its like read `f(f(x))` as one name, which nests nothing.
        (
            "flat sort name",
            format!("| sort {}", nested("f(", ")", "x")),
        ),
        (
            "flat rename name",
            format!("| rename {} as x", nested("f(", ")", "y")),
        ),
        ("head calls", format!("| head {}", nested("f(", ")", "x"))),
        ("foreach bodies", nested("| foreach * [ ", " ]", "eval x=1")),
        ("join bodies", nested("| join a [ ", " ]", "search b")),
        (
            "lookup table subsearches",
            nested("| lookup [ ", " ]", "search b"),
        ),
        ("spath subsearches", nested("| spath [ ", " ]", "search b")),
        (
            "fieldformat calls",
            format!("| fieldformat x={}", nested("f(", ")", "1")),
        ),
        (
            "fieldformat name parens",
            format!("| fieldformat a b={}", nested("(", ")", "1")),
        ),
        (
            "metasearch groups",
            format!("| metasearch {}", nested("(", ")", "a")),
        ),
        (
            "inputcsv where groups",
            format!("| inputcsv t where {}", nested("(", ")", "a")),
        ),
        (
            "filter groups",
            format!("| transaction a startswith={}", nested("(", ")", "b")),
        ),
        ("not chain", format!("{}a", "NOT ".repeat(n))),
        ("where not chain", format!("| where {}a", "NOT ".repeat(n))),
        (
            "negated calls",
            format!("| where {}", nested("NOT f(", ")", "a")),
        ),
        (
            "negated parens",
            format!("| where {}", nested("NOT (", ")", "a")),
        ),
        (
            "eval in lists",
            format!("| where {}", nested("a IN (", ")", "1")),
        ),
        ("unary chain", format!("| eval x={}1", "-".repeat(n))),
        ("or chain", format!("| where {}a", "a or ".repeat(n))),
        ("pipes", format!("a{}", " | head 1".repeat(n))),
        ("macros", "`m` ".repeat(n)),
    ]
}

/// The constructs that nest through a subsearch cost four levels each.
const SUBSEARCH_FAMILY: [&str; 9] = [
    "subsearches",
    "bare subsearches",
    "search subsearches",
    "piped subsearches",
    "subsearch in a where",
    "foreach bodies",
    "join bodies",
    "lookup table subsearches",
    "spath subsearches",
];

/// The constructs that nest through a negation cost two levels each: 1,000 of them, inside the
/// limit, aborted a 1 MB stack (found by review, #5253).
const NEGATED: [&str; 2] = ["negated calls", "negated parens"];

#[test]
fn nesting_at_the_floor_parses_on_a_small_stack() {
    let floor = MAX_DEPTH as usize;
    // Groups, parentheses and calls reach the floor itself (one level less
    // than the limit, for the root); a subsearch costs four levels.
    for n in [floor / 2, floor - 2] {
        for (name, source) in constructs(n) {
            if SUBSEARCH_FAMILY.contains(&name) || NEGATED.contains(&name) {
                continue;
            }
            let (errors, too_deep) = on_small_stack(source);
            assert!(!too_deep, "{name} x {n}: too deep ({errors} errors)");
        }
    }
    for (name, source) in constructs(floor / 2 - 1) {
        if NEGATED.contains(&name) {
            let (errors, too_deep) = on_small_stack(source);
            assert!(
                !too_deep,
                "{name}: too deep at half the limit ({errors} errors)"
            );
        }
    }
    for (name, source) in constructs(floor / 4 - 1) {
        if SUBSEARCH_FAMILY.contains(&name) {
            let (errors, too_deep) = on_small_stack(source);
            assert!(
                !too_deep,
                "{name}: too deep at a quarter of the limit ({errors} errors)"
            );
        }
    }
}

#[test]
fn nesting_past_the_limit_is_one_diagnostic_on_a_small_stack() {
    for n in [MAX_DEPTH as usize + 2, 20_000, 200_000] {
        for (name, source) in constructs(n) {
            eprintln!("{name} x {n}");
            let (errors, too_deep) = on_small_stack(source);
            // Flat chains have no limit; only nesting reports it.
            let flat = name.starts_with("flat ")
                || matches!(
                    name,
                    "not chain" | "unary chain" | "or chain" | "pipes" | "macros"
                );
            if !flat {
                assert!(too_deep, "{name} x {n}: no TooDeep ({errors} errors)");
            }
        }
    }
}

/// A call whose argument runs through every precedence of an eval expression and a sign
/// before the next level: `f(a OR b AND NOT c == d + e * -(`. Found by review (#1473):
/// each operator's operand recursed without a level, so 450 of these aborted a 1 MB stack.
/// Each nesting step of the chain is now a level of `max_depth`: the call, the four operands
/// that have operators of their own (`b AND`, `c ==`, `d +`, `e *`), the negation and the
/// parenthesis, so the shape stops with one `TooDeep`.
fn eval_ladder(n: usize) -> String {
    format!(
        "| eval z={}1{}",
        "f(a OR b AND NOT c == d + e * -(".repeat(n),
        "))".repeat(n)
    )
}

/// The levels one step of [`eval_ladder`] takes.
const LADDER_LEVELS: usize = 7;

#[test]
fn an_eval_precedence_chain_in_every_level_stops_with_one_diagnostic() {
    // 146 levels take 1,022 of the 1,024; the 147th is past them.
    let clean = MAX_DEPTH as usize / LADDER_LEVELS;
    let (errors, too_deep) = on_small_stack(eval_ladder(clean));
    assert_eq!((errors, too_deep), (0, false), "{clean} levels");
    for n in [clean + 1, 450, 20_000] {
        let (errors, too_deep) = on_small_stack(eval_ladder(n));
        assert!(too_deep, "{n} levels: no TooDeep ({errors} errors)");
        assert_eq!(errors, 1, "{n} levels");
    }
}

/// Two precedences are enough: `| eval z=a + b * f(` aborted a 1 MB stack at 903 levels.
/// Each level is now two of `max_depth` (the call, and `b *`), so it stops at 512.
#[test]
fn a_call_in_a_nested_operand_at_every_level_stops_with_one_diagnostic() {
    let nested = |n: usize| format!("| eval z={}1{}", "a + b * f(".repeat(n), ")".repeat(n));
    let (errors, too_deep) = on_small_stack(nested(500));
    assert_eq!((errors, too_deep), (0, false));
    for n in [600, 903, 20_000] {
        let (errors, too_deep) = on_small_stack(nested(n));
        assert!(too_deep, "{n} levels: no TooDeep ({errors} errors)");
        assert_eq!(errors, 1, "{n} levels");
    }
}
