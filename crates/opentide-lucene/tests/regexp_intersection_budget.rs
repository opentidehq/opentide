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
