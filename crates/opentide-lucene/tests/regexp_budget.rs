//! A regexp whose check runs out of its work budget is reported as not checked,
//! not as accepted (#2899).
//!
//! Lucene 10.5.2 (`RegExp(s, ALL | DEPRECATED_COMPLEMENT)`, then
//! `Operations.determinize(a, 10000)`, the jar `scripts/engine/oracles/oracle.py`
//! pins) on `{n × "("}a{n × "+)"}`: OK at 13 levels, too complex from 14. The
//! check agrees at 13 (2,887,603 units); from 14 its construction runs out of
//! `WORK_BUDGET`, 3,000,000 units, though Lucene's refusal at 14 takes 5.5
//! million (#3952: it was 14 as `Verdict::TooComplex` while the budget was 8
//! million, and 15 was the first not checked).

use opentide_core::Severity;
use opentide_lucene::regexp::{Stack, Verdict, check, check_counted, elasticsearch_problems};

/// `levels` repetitions nested in each other: `((a+)+)+` for 3.
fn nest(levels: usize) -> String {
    format!("{}a{}", "(".repeat(levels), "+)".repeat(levels))
}

/// An optional run of 2000 characters of a class of 100 single code points
/// apart from each other: Lucene 9's minimizing of a chain of 2000 states on
/// 200 points runs out of the budget (#3487); Lucene 10 builds it within it.
fn wide_run() -> String {
    let class: String = (0..100u32)
        .filter_map(|i| char::from_u32(0xA1 + 2 * i))
        .collect();
    format!("([{class}]{{2000}})?")
}

#[test]
fn a_nest_of_repetitions_is_checked_up_to_its_budget_and_not_checked_past_it() {
    // 13 levels: checked, within the budget by 112,397 units.
    assert_eq!(
        check_counted(&nest(13), Stack::Es9),
        (Verdict::Ok, 2_887_603)
    );
    // 14 and 15: not checked, the budget and the step that crosses it.
    assert_eq!(
        check_counted(&nest(14), Stack::Es9),
        (Verdict::Unchecked, 3_002_644)
    );
    assert_eq!(
        check_counted(&nest(15), Stack::Es9),
        (Verdict::Unchecked, 3_703_039)
    );
    // 8.19 minimizes as it builds: the same bodies cost it a few thousand.
    for levels in [13, 14, 15] {
        assert_eq!(check(&nest(levels), Stack::Es8), Verdict::Ok, "{levels}");
    }
}

#[test]
fn a_regexp_9x_would_refuse_and_the_budget_ends_first_is_a_warning_that_says_may() {
    // 14 levels: Lucene 10 refuses it (`TooComplex` at 5,504,981 units, 80 ms),
    // the check gives up at 3,000,000: one warning, "may refuse", not "cannot".
    let problems = elasticsearch_problems(&nest(14));
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert_eq!(problems[0].severity, Severity::Warning);
    assert!(
        problems[0].message.starts_with(
            "Elasticsearch 9.x may refuse this regular expression as too complex: it is too large for opentide to check"
        ),
        "{}",
        problems[0].message
    );
}

#[test]
fn a_regexp_too_large_to_check_against_9x_is_a_warning_not_nothing() {
    assert_eq!(elasticsearch_problems(&nest(13)), []);
    let problems = elasticsearch_problems(&nest(15));
    assert_eq!(problems.len(), 1, "{problems:?}");
    let problem = &problems[0];
    assert_eq!(problem.severity, Severity::Warning);
    assert_eq!(problem.at, None);
    assert!(!problem.syntax);
    assert!(
        problem
            .message
            .starts_with("Elasticsearch 9.x may refuse this regular expression as too complex: it is too large for opentide to check"),
        "{}",
        problem.message
    );
}

#[test]
fn a_regexp_8_19_refuses_and_9x_cannot_be_checked_on_says_both() {
    // Lucene 10.5.2: too complex (7 s).
    let body = "(((~(x)){4,27}){2,12}){3,35}";
    assert_eq!(check(body, Stack::Es9), Verdict::Unchecked);
    assert_eq!(check(body, Stack::Es8), Verdict::TooComplex);
    let problems = elasticsearch_problems(body);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert_eq!(problems[0].severity, Severity::Warning);
    assert!(
        problems[0]
            .message
            .starts_with("Elasticsearch 8.19 cannot compile this regular expression (")
            && problems[0].message.contains(
                "(determinizing it needs more work than `max_determinized_states` (10000) allows;"
            )
            && problems[0]
                .message
                .contains("it is too large for opentide to check against 9.x"),
        "{}",
        problems[0].message
    );
}

#[test]
fn a_regexp_only_8_19_cannot_check_stays_silent() {
    // Lucene 9's minimizing runs out of the budget on a long repeat that 9.x
    // checks and accepts: no finding, as before.
    let body = wide_run();
    assert_eq!(check(&body, Stack::Es8), Verdict::Unchecked);
    assert_eq!(check(&body, Stack::Es9), Verdict::Ok);
    assert_eq!(elasticsearch_problems(&body), []);
}

#[test]
fn a_long_repeat_8_19_minimizes_is_past_its_recursion_limit() {
    // #3487: Moore's rounds took the minimizing of `.{10000,}`'s chain of
    // states past the budget, so 8.19 went unchecked; Hopcroft's refinement
    // builds it, and its 10000 states in a row are past Lucene 9's
    // 1000-level recursion, as `(.{1,1001})?` is.
    assert_eq!(check(".{10000,}", Stack::Es8), Verdict::TooLarge);
    assert_eq!(check(".{10000,}", Stack::Es9), Verdict::Ok);
}

#[test]
fn a_regexp_only_8_19_refuses_by_its_length_says_9x_accepts_it() {
    // 1001 states in a row: past Lucene 9's recursion limit, checked by 9.x.
    let body = "(.{1,1001})?";
    assert_eq!(check(body, Stack::Es8), Verdict::TooLarge);
    assert_eq!(check(body, Stack::Es9), Verdict::Ok);
    let problems = elasticsearch_problems(body);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert_eq!(problems[0].severity, Severity::Warning);
    assert_eq!(
        problems[0].message,
        "Elasticsearch 8.19 cannot compile this regular expression (its matches can be longer than Lucene 9's 1000-state recursion limit); 9.x accepts it"
    );
}

#[test]
fn a_regexp_longer_than_1000_units_is_past_the_default_max_regex_length() {
    let length_problems = |body: &str| {
        elasticsearch_problems(body)
            .into_iter()
            .filter(|p| p.message.contains("`index.max_regex_length` (1000)"))
            .count()
    };
    assert_eq!(length_problems(&"a".repeat(999)), 0);
    assert_eq!(length_problems(&"a".repeat(1000)), 0);
    assert_eq!(length_problems(&"a".repeat(1001)), 1);
    // UTF-16 code units, as Java counts: `😀` is two.
    assert_eq!(length_problems(&format!("{}😀", "a".repeat(998))), 0);
    assert_eq!(length_problems(&format!("{}😀", "a".repeat(999))), 1);
}

#[test]
fn a_regexp_9x_refuses_and_8_19_cannot_be_checked_on_claims_no_acceptance() {
    // `[ab]*a[ab]{14}` needs 2^15 deterministic states; the wide run runs
    // Lucene 9's minimizing out of the budget.
    let body = format!("[ab]*a[ab]{{14}}{}", wide_run());
    assert_eq!(check(&body, Stack::Es9), Verdict::TooComplex);
    assert_eq!(check(&body, Stack::Es8), Verdict::Unchecked);
    let problems = elasticsearch_problems(&body);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert_eq!(problems[0].severity, Severity::Warning);
    let message = &problems[0].message;
    assert!(
        message.starts_with("Elasticsearch 9.x cannot compile this regular expression (")
            && message.ends_with("); 8.19 is too large for opentide to check"),
        "{message}"
    );
}
