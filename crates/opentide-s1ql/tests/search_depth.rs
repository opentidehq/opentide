//! A hunt's nesting (profile `search`): a subquery and a branch of `join` or `union` are a level of
//! the limit each, as a group is, and hold the floor (1,000 levels) on the browser module's 1 MB
//! stack; past the limit a query has one error. A run of stages is flat, whatever its length.
//! `parser_depth.rs` holds the shapes a rule body has.

use opentide_core::Severity;
use opentide_highlight::{Profile, QueryEngine as _, Setting};
use opentide_s1ql::{
    Context, Engine, analyze_with, debug_errors_as, debug_roundtrip_as, debug_tree_as,
};

/// The nesting floor.
const FLOOR: usize = 1_000;

/// The stack the floor must fit in: the browser module's 1 MB, and on Linux three quarters of it, the
/// room a debug build's larger frames take on Windows (#4123). One size for each test, which nextest
/// runs in a process of its own: glibc
/// gives a thread the stack of one that has ended if it is large enough, so a run on 1 MB first
/// would leave the next, smaller one 1 MB too, and hold nothing.
const STACK: usize = if cfg!(target_os = "linux") {
    768 << 10
} else {
    1 << 20
};

/// Runs `f` on a thread with [`STACK`].
#[expect(
    clippy::expect_used,
    reason = "a test helper outside #[test] functions: a panic fails the test"
)]
fn on_small_stack(f: fn()) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(f)
        .expect("a thread")
        .join()
        .expect("no stack overflow, no panic");
}

/// The error findings of the hunt `source`, whose tree is its text.
fn errors(source: &str) -> usize {
    let (text, _) = debug_roundtrip_as(source, true);
    assert!(text == source, "the tree lost bytes");
    analyze_with(source, &Context::SEARCH)
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count()
}

/// How a level of a hunt is opened and closed: a subquery and a branch in every place that takes
/// one, and what a hunt alone nests in its values.
const LEVELS: [(&str, &str); 19] = [
    ("a in (", " | columns a)"),
    ("a in:anycase (", " | limit 5 | group 1 by a)"),
    ("| union (", ")"),
    ("| union x = (b = 1), y = (", ")"),
    ("| left join (b = 1), (", ") on a"),
    ("c = 1 | filter a in (", " | columns a)"),
    ("| filter a in (", " | columns a)"),
    ("c = 1 | let x = lower(", ")"),
    ("c = 1 | let x = (", ")"),
    ("c = 1 | let x = a in (", " | columns a)"),
    ("c = 1 | group count(a in (", " | columns a)) by a"),
    ("c = 1 | group sum(b where a in (", " | columns a)) by a"),
    ("c = 1 | group 1 by a in (", " | columns a)"),
    ("c = 1 | sort a in (", " | columns a)"),
    ("c = 1 | transpose a in (", " | columns a)"),
    ("c = 1 | let x = (b).f(a in (", " | columns a))"),
    ("array_map(b, func(e) -> ", ")"),
    ("f(a).g(", ")"),
    ("(", ").len()"),
];

/// By how much each opener divides the floor: a call around the subquery and a lambda in a call are
/// levels of the limit too, and a `by` opens five nodes a level, more than the toolkit's budget
/// (`TREE_BUDGET`, 4,032 open nodes) repeats 1,000 times.
fn cost(open: &str) -> usize {
    match open {
        _ if open.contains("by a in (") => 2,
        _ if open.contains("func(") || open.contains("count(") || open.contains("sum(") => 2,
        _ if open.contains(").f(") => 3,
        _ => 1,
    }
}

/// `level`, `n` deep around `a = 1`: a stage's `let` stands once, as its body nests.
fn nest((open, close): (&str, &str), n: usize) -> String {
    let (head, open) = match open.strip_prefix("c = 1 | let x = ") {
        Some(rest) => ("c = 1 | let x = ", rest),
        None => ("", open),
    };
    format!("{head}{}a = 1{}", open.repeat(n), close.repeat(n))
}

#[test]
fn every_level_of_a_hunt_parses_at_the_floor() {
    on_small_stack(|| {
        for level in LEVELS {
            let source = nest(level, FLOOR / cost(level.0));
            let found = debug_errors_as(&source, true);
            assert!(
                found.is_empty(),
                "{level:?}: {}",
                found.first().map_or("", |e| e.message.as_str())
            );
            errors(&source);
        }
    });
}

#[test]
fn past_the_limit_a_hunt_has_one_error() {
    on_small_stack(|| {
        for level in LEVELS {
            for n in [FLOOR + 1, 20_000] {
                assert_eq!(errors(&nest(level, n)), 1, "{level:?} x{n}");
            }
        }
    });
}

/// Never closed: recovery comes back up through every level.
#[test]
fn levels_that_never_close_have_one_error() {
    on_small_stack(|| {
        for (open, _) in LEVELS {
            for n in [FLOOR, 20_000] {
                assert_eq!(errors(&open.repeat(n)), 1, "{open:?} x{n}");
            }
        }
    });
}

/// A method link that finds the tree budget full opens no arguments: the budget took its `(`.
#[test]
fn a_method_past_the_tree_budget_has_no_arguments() {
    on_small_stack(|| {
        let n = 990;
        let source = format!(
            "({}a{}){}",
            "a+b*f(".repeat(n),
            ")".repeat(n),
            ".f(1)".repeat(70)
        );
        let end = source.len();
        let tree = debug_tree_as(&source, true);
        assert!(
            tree.contains(&format!("METHOD_CALL@{end}..{end}")),
            "the budget is not reached"
        );
        assert!(!tree.contains(&format!("ARG_LIST@{end}..{end}")));
    });
}

#[test]
fn a_run_of_stages_is_flat() {
    on_small_stack(|| {
        for stage in [
            "| filter a = 1 ",
            "| let b = 1 ",
            "| columns a, b ",
            "| group count() by a ",
            "| sort -a ",
            "| limit 5 ",
            "| nolimit ",
            "| parse 'x=$y$' from a ",
            "| lookup a from t by b ",
            "| frob a (b) ",
            "| union (a = 1), (b = 1) ",
            "| transpose a ",
            "| filter a in (b = 1 | columns a) ",
        ] {
            let source = format!("a = 1 {}", stage.repeat(20_000));
            assert!(debug_errors_as(&source, true).is_empty(), "{stage}");
            errors(&source);
        }
        // Postfixes, branches, keys and arguments are loops too.
        for source in [
            format!("a = 1 | let x = (a){}", ".len()".repeat(20_000)),
            format!("| union {}(a = 1)", "(a = 1), ".repeat(20_000)),
            format!("a = 1 | sort {}a", "a, ".repeat(20_000)),
            format!("a = 1 | columns {}a", "x = a, ".repeat(20_000)),
        ] {
            let (_, found) = debug_roundtrip_as(&source, true);
            // A chain of postfixes nests the tree, so the limit may stop it; it never overflows.
            assert!(found <= 1, "{}", source.get(..24).unwrap_or_default());
            errors(&source);
        }
    });
}

/// The assists scan the tokens: no depth of a text being typed is a depth of the stack.
#[test]
fn the_assists_do_not_recurse() {
    on_small_stack(|| {
        let setting = Setting {
            platform: "sentinel_one",
            profile: Profile::Search,
            stack: None,
        };
        for open in [
            "| union (",
            "| join (a = 1), (",
            "a in (",
            "(",
            ", (",
            "= (",
        ] {
            let source = format!("a = 1 | group {}", open.repeat(20_000));
            let _ = Engine.completions(&source, source.len(), &setting);
            let _ = Engine.hover(&source, source.len() - 1, &setting);
            let _ = Engine.signature_help(&source, source.len(), &setting);
        }
    });
}
