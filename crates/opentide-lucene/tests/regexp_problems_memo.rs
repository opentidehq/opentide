//! #3011: `/@++++$............\x17/` takes about 65 ms to check (two automata
//! constructions of up to `WORK_BUDGET` units), and one run of the fuzz target analyses
//! the text seven times (every oracle that asks again), 430 ms in all, past the nightly's
//! 2 s once the build is instrumented. The problems are a function of the body: it is
//! found once, and the next analysis of the same buffer (an editor's every keystroke
//! and request) gets the answer kept. A count of the times a body was worked on, not a
//! wall clock.

use opentide_lucene::regexp::{elasticsearch_problems, problems_computed_here};

#[test]
fn the_same_body_is_checked_once() {
    let body = "@++++$............\u{17}";
    let before = problems_computed_here();
    let first = elasticsearch_problems(body);
    for _ in 0..6 {
        assert_eq!(elasticsearch_problems(body), first);
    }
    assert_eq!(problems_computed_here() - before, 1);
    // The answer is the one the check gives: this body is too complex for 9.x.
    assert!(first.iter().any(|problem| !problem.syntax), "{first:?}");
}

#[test]
fn another_body_is_its_own_and_a_long_one_is_not_kept() {
    let before = problems_computed_here();
    let a = elasticsearch_problems("ab+");
    let b = elasticsearch_problems("ab*");
    assert_eq!(problems_computed_here() - before, 2);
    assert_eq!(a, elasticsearch_problems("ab+"));
    assert_eq!(b, elasticsearch_problems("ab*"));
    assert_eq!(problems_computed_here() - before, 2);
    let long = "a".repeat(5000);
    let before = problems_computed_here();
    let _ = elasticsearch_problems(&long);
    let _ = elasticsearch_problems(&long);
    assert_eq!(
        problems_computed_here() - before,
        2,
        "a body past the limit is checked again"
    );
}

/// The limit itself is kept (4096 bytes), one byte more is not.
#[test]
fn a_body_of_the_limit_is_kept_and_one_byte_more_is_not() {
    let at_limit = "b".repeat(4096);
    let before = problems_computed_here();
    let _ = elasticsearch_problems(&at_limit);
    let _ = elasticsearch_problems(&at_limit);
    assert_eq!(problems_computed_here() - before, 1);
    let past = "c".repeat(4097);
    let before = problems_computed_here();
    let _ = elasticsearch_problems(&past);
    let _ = elasticsearch_problems(&past);
    assert_eq!(problems_computed_here() - before, 2);
}
