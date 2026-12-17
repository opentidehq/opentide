//! #2896: a regexp with a run of `+` after a character, `/@++++++++++/`, took
//! about a second to check (the fuzzer's 2 s timeout caught it): Lucene 10,
//! which the check follows, builds one automaton nested as deep as the run
//! and repeats it, so the work doubles at each level until `WORK_BUDGET` ends
//! it. Recent 9.x releases collapse a run of quantifiers first, and the check
//! reports complexity only when both readings agree, so the collapsed reading
//! (which is small) goes first and the nested one is built only when that is
//! too complex too. A work count, not a wall clock.

use opentide_lucene::regexp::{Stack, Verdict, check_counted};

/// What the construction may spend on a run of quantifiers. The run's own
/// length is parsed and collapsed in a loop, which spends nothing; the
/// collapsed `@+` is a few units. The fault spent `WORK_BUDGET`, then 8,000,000.
const BOUND: u64 = 5_000;

#[test]
fn a_run_of_plus_after_a_character_is_checked_with_the_work_of_one() {
    for n in [2usize, 8, 10, 12, 20, 100] {
        let body = format!("@{}", "+".repeat(n));
        let (verdict, work) = check_counted(&body, Stack::Es9);
        assert_eq!(verdict, Verdict::Ok, "{n} pluses");
        assert!(work <= BOUND, "{n} pluses spent {work} units");
    }
}

#[test]
fn runs_of_mixed_quantifiers_cost_no_more() {
    for body in [
        format!("a{}", "+?".repeat(50)),
        format!("a{}", "*+".repeat(50)),
        format!("[a-z]{}", "+".repeat(40)),
        format!("(ab){}", "+".repeat(40)),
        format!("a{}b{}", "+".repeat(30), "?".repeat(30)),
    ] {
        let (verdict, work) = check_counted(&body, Stack::Es9);
        assert_eq!(verdict, Verdict::Ok, "{body}");
        assert!(work <= BOUND, "{body} spent {work} units");
    }
}

#[test]
fn the_other_stack_was_never_slow_and_stays_linear() {
    let body = format!("@{}", "+".repeat(100));
    let (verdict, work) = check_counted(&body, Stack::Es8);
    assert_eq!(verdict, Verdict::Ok);
    // Lucene 9 minimizes after each step: about 60 units a level, linear.
    assert!(work <= 20_000, "spent {work} units");
}
