//! Every operator and leaf of a Lucene regexp that the determinization check builds an automaton
//! for, held by a body that only that operator can turn into a verdict: a node the check cannot
//! build gives no verdict (the body passes), so a node built wrongly or not at all shows only
//! where the body around it is too complex. Found by mutation testing (#2703, #2700).

use opentide_lucene::regexp::{Stack, Verdict, check, check_counted};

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

/// The first count of each repetition that both Lucenes refuse (RegexpOracle.java on 10.5.2 and
/// 9.12.0): the interval's automaton has Lucene's states, or these move (#4714).
#[test]
fn a_repeated_numeric_interval_is_too_complex_where_lucene_says() {
    for stack in [Stack::Es8, Stack::Es9] {
        for (interval, refused) in [
            ("<1-100>", 35),
            ("<4-92>", 30),
            ("<17-271>", 13),
            ("<271-17>", 13),
            ("<5-1234>", 8),
            ("<0-2147483647>", 2),
        ] {
            let body = |n: u32| format!("({interval}){{1,{n}}}");
            assert_eq!(check(&body(refused - 1), stack), Verdict::Ok, "{interval}");
            assert_eq!(
                check(&body(refused), stack),
                Verdict::TooComplex,
                "{stack:?}: {}",
                body(refused)
            );
        }
        // As many digits on each side: no zeros may lead, and the count is another.
        for (interval, refused) in [("<017-271>", 8), ("<01-10>", 12)] {
            let body = |n: u32| format!(".*{interval}.{{{n}}}");
            assert_eq!(check(&body(refused - 1), stack), Verdict::Ok, "{interval}");
            assert_eq!(
                check(&body(refused), stack),
                Verdict::TooComplex,
                "{stack:?}: {}",
                body(refused)
            );
        }
    }
}

#[test]
fn java_reads_the_decimal_digits_of_the_basic_plane_and_no_other_number() {
    // Arabic-Indic one to nine, a fullwidth nine, and the first and last script's zero.
    for body in ["<\u{0661}-\u{0669}>", "<1-\u{ff19}>", "<\u{0660}-\u{ff10}>"] {
        assert_eq!(check(body, Stack::Es9), Verdict::Ok, "{body}");
    }
    // Their values count: `<0-3>` twelve characters from the end.
    assert_eq!(check(".*<0-\u{0663}>.{11}", Stack::Es9), Verdict::Ok);
    assert_eq!(
        check(".*<0-\u{0663}>.{12}", Stack::Es9),
        Verdict::TooComplex
    );
    for body in [
        "<\u{e9} -1>",
        "<1-\u{e9}>",
        "<\u{1d7ce}-10>",
        "<0-\u{b2}>",
        "<\u{bd}-1>",
        "<\u{065f}-1>",
        "<\u{066a}-1>",
        "<+-1>",
        "<1-2147483648>",
        "<1-4294967296>",
    ] {
        assert!(
            matches!(check(body, Stack::Es9), Verdict::Invalid { .. }),
            "{body}"
        );
    }
}

/// Leading zeros cost states, one each: Lucene 9's 1,000-level limit falls where it does there.
#[test]
fn an_interval_with_many_leading_zeros_has_a_verdict_at_a_cost_that_grows_with_them() {
    let body = |zeros: usize| {
        let zeros = "0".repeat(zeros);
        format!("(<{zeros}0000000000-{zeros}2147483647>){{1,8}}")
    };
    assert_eq!(check(&body(310), Stack::Es8), Verdict::TooLarge);
    let work = |zeros| check_counted(&body(zeros), Stack::Es9).1;
    let (one, two) = (work(200), work(400));
    assert!(two < one * 3, "{one} then {two}");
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

/// Lucene 9 refuses a `{n,}` or `{n,m}` whose expansion would pass the 10,000-state limit before
/// building it: one state per repetition of a one-state operand, so 10,000 is allowed and 10,001
/// is not. (Found by the review of #2727, not filed.)
#[test]
fn lucene_9_refuses_a_repeat_by_the_size_of_its_expansion() {
    // Not refused up front; its expansion is built and minimized (by
    // Hopcroft's refinement, #3487: Moore's rounds ran out of the budget,
    // #2899), and its 10,000 states in a row are past the recursion limit.
    assert_eq!(check(".{10000,}", Stack::Es8), Verdict::TooLarge);
    assert_eq!(check(".{10001,}", Stack::Es8), Verdict::TooComplex);
    assert_eq!(check(".{1,10000}", Stack::Es8), Verdict::TooLarge);
    assert_eq!(check(".{1,10001}", Stack::Es8), Verdict::TooComplex);
    // Lucene 10 builds one NFA and has no such guard.
    assert_eq!(check(".{10001,}", Stack::Es9), Verdict::Ok);
    assert_eq!(check(".{1,10001}", Stack::Es9), Verdict::Ok);
}

/// An unclosed group is reported where it opens: the position of its own `(`, the innermost.
#[test]
fn an_unclosed_group_names_the_position_of_its_open_parenthesis() {
    for (body, position) in [("x(ab", 1), ("x(a(b", 3), ("(a)(b", 3), ("a|(b", 2)] {
        for stack in [Stack::Es8, Stack::Es9] {
            let Verdict::Invalid { message, .. } = check(body, stack) else {
                panic!("{body} is not invalid");
            };
            assert_eq!(
                message,
                format!("the group opened at position {position} is never closed"),
                "{body}"
            );
        }
    }
}
