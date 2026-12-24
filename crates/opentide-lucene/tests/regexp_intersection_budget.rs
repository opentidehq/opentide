//! #3565: the `query_at` fuzz target timed out (2 s) on a Graylog search holding
//! `/(?^|ai,+)+&@@@@@@@@@@@@@@@@+&@@@@@@@@@@@@&@@@@@@.**/`. Lucene 10's reading
//! intersects a 2,449-state automaton with a 7-state one: the product stays far
//! under `MAX_STATES` but builds 7.4 million transitions, and the check then
//! counted them a second time in `finish`, sorted them and removed dead states
//! before `guard` gave no verdict for the work it had spent, about twice
//! `WORK_BUDGET` (then 8 million units; 15.3 million, 0.37 s in a release build).
//! It now stops at the budget: the verdict is the same, the work is not. A work
//! count, not a wall clock.
//!
//! #3952: the budget is 3 million units now, the 30 ms its documentation claims
//! (8 million took 50 to 100 ms), so each of the three constructions of a body
//! (9.x's two readings and 8.19) stops sooner, and a body that needs more than
//! that is "cannot be checked" (`Verdict::Unchecked`) where it had a verdict.

use opentide_core::Severity;
use opentide_lucene::regexp::{
    Stack, Verdict, check_counted, elasticsearch_problems, problems_work_here,
};

/// The body of the issue's input.
const BODY: &str = "(?^|ai,+)+&@@@@@@@@@@@@@@@@+&@@@@@@@@@@@@&@@@@@@.**";

/// `WORK_BUDGET`: 3,000,000 units.
const BUDGET: u64 = 3_000_000;

/// What the construction of [`BODY`] spends: the budget, and the 297 units of the
/// one state of the product it was building when the budget ran out (the
/// product's loop stops at the next state).
const AT_THE_BUDGET: u64 = BUDGET + 297;

#[test]
fn an_intersection_over_the_budget_stops_at_it() {
    let (verdict, work) = check_counted(BODY, Stack::Es9);
    assert_eq!(verdict, Verdict::Unchecked);
    assert_eq!(work, AT_THE_BUDGET, "spent {work} units");
    assert!(work > BUDGET, "the budget is what stops it");
}

#[test]
fn the_other_stack_still_checks_it_and_the_finding_is_unchanged() {
    // Lucene 9 minimizes after each step: the product is a few states.
    let (verdict, work) = check_counted(BODY, Stack::Es8);
    assert_eq!(verdict, Verdict::Ok);
    assert!(work < 10_000, "spent {work} units");
    // 9.x gave no verdict and 8.19 accepts it: one finding, as before.
    assert_eq!(elasticsearch_problems(BODY).len(), 1);
}

#[test]
fn intersections_within_the_budget_keep_their_verdicts() {
    for (body, verdict) in [
        ("@&~(abc)", Verdict::Ok),
        ("(a|b)+&[a-z]{2,5}", Verdict::Ok),
        ("(?^|ai,+)+&@@@@", Verdict::Ok),
        ("a&&b", Verdict::Ok),
    ] {
        assert_eq!(check_counted(body, Stack::Es9).0, verdict, "{body}");
    }
}

/// #3797: the body of the `query_at` input that timed out (2 s) on a Graylog
/// search, as the Lucene check reads it (Graylog's scan masks `?RQRRl`, a PCRE
/// construct, to dots). Lucene 10's literal reading intersects a 16,809-state
/// automaton with a 15-state one: the product, 73,917 states and 1.9 million
/// transitions, came in under `WORK_BUDGET`, and removing its 196 dead states
/// then rebuilt the rest, 3.9 million units past the budget and more than half
/// the time of the check, before `guard` gave no verdict for it.
const DEAD_STATES_BODY: &str = "(......|||lRR}|++++++++++++,s-+++9+|,s-+++9+@@@AP@@++|\u{6}\u{7f}?^||-||||||||||ai?+)+++9+@@@@@@@++++&IIIIII@c@@@@\u{1}\u{0}**";

/// The work of 9.x's other reading of [`DEAD_STATES_BODY`], its quantifier
/// runs collapsed, which is too complex: so the literal reading is built too.
/// It is under the budget, so it is what it was.
const COLLAPSED_READING: u64 = 2_039_620;

/// The work of the literal reading: the budget, put just past it by the step
/// that would have crossed it. The step ran to its end, 432,956 units more,
/// until #4869.
const LITERAL_READING: u64 = BUDGET + 1;

#[test]
fn an_intersection_stops_before_removing_dead_states_past_the_budget() {
    let (verdict, work) = check_counted(DEAD_STATES_BODY, Stack::Es9);
    assert_eq!(verdict, Verdict::Unchecked);
    // It spent 13,379,463 units: the literal reading 11,339,843 of them. Then
    // 10,039,621, the literal reading 8,000,001 (#3797), then 5,472,576 (#3952), and now 5,039,621 (#4869).
    assert_eq!(
        work,
        COLLAPSED_READING + LITERAL_READING,
        "spent {work} units"
    );
}

#[test]
fn the_dead_states_body_is_not_checked_by_either_stack() {
    // #3952: 8.19's check of this body took 4,420,782 units, 48 ms, and refused
    // it (`TooComplex`); the budget of 3,000,000 ends it first, one step past it
    // (45 units): neither stack has a verdict, so the one warning says 9.x may
    // refuse it, and no longer that 8.19 does. "Cannot be checked" is not a
    // wrong verdict, only a weaker one.
    assert_eq!(
        check_counted(DEAD_STATES_BODY, Stack::Es8),
        (Verdict::Unchecked, BUDGET + 45)
    );
    let problems = elasticsearch_problems(DEAD_STATES_BODY);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert_eq!(problems[0].severity, Severity::Warning);
    assert!(!problems[0].syntax);
    assert_eq!(problems[0].at, None);
    assert_eq!(
        problems[0].message,
        "Elasticsearch 9.x may refuse this regular expression as too complex: it is too large for opentide to check against 9.x's `max_determinized_states` (10000); nested repetitions such as `((a+)+)+` and intersections (`&`) double the work at each level"
    );
}

/// #3952: the 121-byte `query_at` input of the fuzz run
/// (`regressions/query_at/lucene-graylog-regexp-intersection-stops-before-its-dead-states-past-the-budget`)
/// timed out at 2 s on the nightly's instrumented build, which costs this input
/// an estimated 13 times its native time. The work of its three constructions was
/// 14,460,403 units, 150 ms natively; at 3,000,000 each it was 8,472,621, and is 8,039,666 since a step that would cross the
/// budget is not made (#4869).
#[test]
fn the_three_constructions_of_a_body_stop_at_the_budget_each() {
    let before = problems_work_here();
    let _ = elasticsearch_problems(DEAD_STATES_BODY);
    let work = problems_work_here() - before;
    assert_eq!(
        work,
        COLLAPSED_READING + LITERAL_READING + BUDGET + 45,
        "spent {work} units"
    );
    assert!(work < 14_460_403 * 6 / 10, "spent {work} units");
}

/// The bodies of this file and of the other budget tests whose constructions
/// ran to the old budget, each with the most one stack of the check may spend:
/// two constructions of at most the budget and a step (the 9.x readings), one
/// for 8.19. No body's check has the three-constructions-of-8-million bound it
/// had (24 million units).
#[test]
fn no_construction_spends_more_than_the_budget_and_a_step() {
    // The most a step of a construction spends past the budget: the largest of
    // these bodies' is `DEAD_STATES_BODY`'s, 432,956 units.
    const STEP: u64 = 500_000;
    let two_of_dead = format!("{DEAD_STATES_BODY}{DEAD_STATES_BODY}");
    let two_of_body = format!("{BODY}{BODY}");
    let eight_of_body = BODY.repeat(8);
    for body in [
        BODY,
        DEAD_STATES_BODY,
        two_of_dead.as_str(),
        two_of_body.as_str(),
        eight_of_body.as_str(),
        "(~a){2805,}",
    ] {
        let (_, es9) = check_counted(body, Stack::Es9);
        assert!(
            es9 <= 2 * (BUDGET + STEP),
            "9.x spent {es9} units on {body}"
        );
        let (_, es8) = check_counted(body, Stack::Es8);
        assert!(es8 <= BUDGET + STEP, "8.19 spent {es8} units on {body}");
    }
}
