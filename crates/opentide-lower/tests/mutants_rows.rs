//! SPL: the width of a span of time. Exabeam: where a query that does not parse stops, and a
//! statement of one filter. SentinelOne: what is left out under a comparison with a list. A
//! profile's box, and what is wrong with a profile's text.

use opentide_core::ByteSpan;
use opentide_exabeam::Profile as Runs;
use opentide_lower::profile::{Lowers, Profile, Wrong};
use opentide_lower::session::Refused;
use opentide_lower::{exabeam, s1ql, spl};

/// A span of no time is no span.
#[test]
fn a_span_in_seconds_is_more_than_none() {
    let cut = |span: &str| {
        let search = format!("index=a | bin span={span} _time");
        let lowered = spl::lower(&search, &spl::Context::default()).unwrap();
        lowered.module.write().contains(r#""call":"bin""#)
    };
    assert!(cut("60"));
    assert!(!cut("0"));
}

#[test]
fn a_query_cannot_start_with_a_slash() {
    let Err(Refused::Syntax(at, _)) = exabeam::lower("   /a", exabeam_runs()) else {
        panic!("read");
    };
    assert_eq!(at, Some(ByteSpan::new(3, 4)));
}

fn exabeam_runs() -> Runs {
    Runs::Search
}

#[test]
fn a_query_that_does_not_parse_says_what_is_wrong_and_where() {
    let Err(Refused::Syntax(at, says)) = exabeam::lower("user:", Runs::Search) else {
        panic!("read");
    };
    assert_eq!(
        (at, says.as_str()),
        (Some(ByteSpan::new(5, 5)), "expected a value")
    );
}

/// What matches nothing is left out wherever it is, under a comparison with a list too.
#[test]
fn a_part_that_matches_nothing_under_a_list_is_left_out() {
    let query = "(a not in ('x')) in (true)";
    let lowered = s1ql::lower(query).unwrap();
    let left: Vec<&str> = lowered
        .left_out
        .iter()
        .map(|one| query.get(one.at.start..one.at.end).unwrap_or_default())
        .collect();
    assert_eq!(left, ["a not in ('x')"]);
}

#[test]
fn what_is_wrong_with_a_profile_is_said() {
    assert_eq!(Wrong("no text".to_owned()).to_string(), "no text");
}

/// A box says why, what it reads, how often it gives the same and what it does when it fails, each
/// in the words that a box has.
#[test]
fn a_box_of_a_profile_names_the_word_that_no_box_has() {
    let unread = |says: &str| {
        let text = format!(
            "profile = \"toy/1\"\nlanguage = \"toy\"\n[[row]]\nof = \"function\"\nnames = [\"f\"]\n\
             status = \"open\"\nsource = \"s\"\nbox = {{ {says} }}\n"
        );
        let profile = Profile::read(&[&text]).unwrap();
        let row = &profile.row("function", "f").unwrap().lowers;
        let Lowers::Box(signature) = row else {
            panic!("no box");
        };
        signature.unread().map(str::to_owned)
    };
    assert_eq!(unread("why = \"closed\""), None);
    assert_eq!(unread("why = \"w\""), Some("why".to_owned()));
    assert_eq!(
        unread("why = \"closed\", reads = \"r\""),
        Some("reads".to_owned())
    );
}

/// A sign of a statement that no clause is made of (a bare `group-by`) leaves a statement of one
/// filter, which a rule lowers as the filter it is.
#[test]
fn a_statement_of_one_filter_is_the_filter() {
    let lowered = exabeam::lower("a:\"x\" ;group-by", Runs::Rule).unwrap();
    assert_eq!(lowered.gave_up, None);
    let made = lowered.module.write();
    assert!(!made.contains(r#""node":"box""#), "{made}");
    assert!(made.contains(r#""node":"filter""#), "{made}");
}
