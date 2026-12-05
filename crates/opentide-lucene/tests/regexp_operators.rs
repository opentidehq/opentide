//! Every operator and leaf of a Lucene regexp that the determinization check builds an automaton
//! for, held by a body that only that operator can turn into a verdict: a node the check cannot
//! build gives no verdict (the body passes), so a node built wrongly or not at all shows only
//! where the body around it is too complex. Found by mutation testing (#2703, #2700).

use opentide_lucene::regexp::{Stack, Verdict, check};

/// Too complex on both stacks: its determinization needs more than Lucene's 10,000-state limit.
const COPY: &str =
    "(Copy-Item|cpi) .{2,128} -Destination .{1,32}\\\\Windows\\\\(System32|SysWOW64)";

/// Each body holds `COPY` inside one construct; each is too complex only if the check builds the
/// construct's automaton and carries `COPY`'s through it.
fn around_copy() -> Vec<(&'static str, String)> {
    vec![
        ("`?`", format!("({COPY})?")),
        ("`*`", format!("({COPY})*")),
        ("`{n,}`", format!("({COPY}){{2,}}")),
        ("`{n,m}`", format!("({COPY}){{1,2}}")),
        ("`&`", format!("({COPY})&.*")),
        ("`~`", format!("~({COPY})")),
        ("`[^…]`", format!("{COPY}[^a]")),
        ("a one-range class", format!("{COPY}[a-z]")),
        ("`#`", format!("({COPY})|#")),
        ("`@`", format!("{COPY}@")),
    ]
}

#[test]
fn a_too_complex_body_stays_too_complex_through_every_operator() {
    for stack in [Stack::Es8, Stack::Es9] {
        assert_eq!(check(COPY, stack), Verdict::TooComplex, "{stack:?}");
        for (what, body) in around_copy() {
            assert_eq!(
                check(&body, stack),
                Verdict::TooComplex,
                "{stack:?}, {what}"
            );
        }
    }
}

#[test]
fn a_numeric_interval_needs_a_number_on_each_side() {
    for body in ["<1--5>", "<1-a>", "<a-1>", "<a-b>"] {
        assert!(
            matches!(check(body, Stack::Es9), Verdict::Invalid { .. }),
            "{body}"
        );
    }
    assert_eq!(check("<1-10>", Stack::Es9), Verdict::Ok);
    assert_eq!(check("<+1-+10>", Stack::Es9), Verdict::Ok);
}

/// Lucene 9 minimizes after each operator, so `COPY` is refused at its own concatenations before
/// any wrapper is built: these bodies are fine until the operator in them is built.
#[test]
fn lucene_9_refuses_what_only_the_last_operator_makes_too_complex_or_too_large() {
    // The operand alone is fine; its star and its `{n,}` need too much determinization.
    assert_eq!(check(".{2,60}x", Stack::Es8), Verdict::Ok);
    for body in ["(.{2,60}x)*", "(.{2,60}x){2,}"] {
        assert_eq!(check(body, Stack::Es8), Verdict::TooComplex, "{body}");
        assert_eq!(check(body, Stack::Es9), Verdict::TooComplex, "{body}");
    }
    // A chain just past Lucene 9's 1000-level recursion limit, optional or not.
    assert_eq!(check(".{1,1000}", Stack::Es8), Verdict::Ok);
    assert_eq!(check("(.{1,1001})?", Stack::Es8), Verdict::TooLarge);
    assert_eq!(check("(.{1,1001})?", Stack::Es9), Verdict::Ok);
}
