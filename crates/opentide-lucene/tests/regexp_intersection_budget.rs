//! #3565: the `query_at` fuzz target timed out (2 s) on a Graylog search holding
//! `/(?^|ai,+)+&@@@@@@@@@@@@@@@@+&@@@@@@@@@@@@&@@@@@@.**/`. Lucene 10's reading
//! intersects a 2,449-state automaton with a 7-state one: the product stays far
//! under `MAX_STATES` but builds 7.4 million transitions, and the check then
//! counted them a second time in `finish`, sorted them and removed dead states
//! before `guard` gave no verdict for the work it had spent, about twice
//! `WORK_BUDGET` (15.3 million units, 0.37 s in a release build). It now stops
//! at the budget: the verdict is the same, the work is not. A work count, not a
//! wall clock.

use opentide_lucene::regexp::{Stack, Verdict, check_counted, elasticsearch_problems};

/// The body of the issue's input.
const BODY: &str = "(?^|ai,+)+&@@@@@@@@@@@@@@@@+&@@@@@@@@@@@@&@@@@@@.**";

/// `WORK_BUDGET`, 8,000,000, and the one unit that marks it spent.
const AT_THE_BUDGET: u64 = 8_000_001;

#[test]
fn an_intersection_over_the_budget_stops_at_it() {
    let (verdict, work) = check_counted(BODY, Stack::Es9);
    assert_eq!(verdict, Verdict::Unchecked);
    assert_eq!(work, AT_THE_BUDGET, "spent {work} units");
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
const COLLAPSED_READING: u64 = 2_039_620;

#[test]
fn an_intersection_stops_before_removing_dead_states_past_the_budget() {
    let (verdict, work) = check_counted(DEAD_STATES_BODY, Stack::Es9);
    assert_eq!(verdict, Verdict::Unchecked);
    // It spent 13,379,463 units: the literal reading 11,339,843 of them.
    assert_eq!(
        work,
        COLLAPSED_READING + AT_THE_BUDGET,
        "spent {work} units"
    );
}

#[test]
fn the_dead_states_body_keeps_its_findings() {
    // 8.19 refuses it within the budget, as it did; 9.x gives no verdict, as
    // it did: one warning, the same.
    assert_eq!(
        check_counted(DEAD_STATES_BODY, Stack::Es8),
        (Verdict::TooComplex, 4_420_782)
    );
    let problems = elasticsearch_problems(DEAD_STATES_BODY);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert_eq!(problems[0].severity, opentide_core::Severity::Warning);
    assert!(!problems[0].syntax);
    assert_eq!(problems[0].at, None);
    assert!(
        problems[0].message.starts_with(
            "Elasticsearch 8.19 cannot compile this regular expression (determinizing it"
        ) && problems[0]
            .message
            .contains("it is too large for opentide to check against 9.x's"),
        "{}",
        problems[0].message
    );
}
