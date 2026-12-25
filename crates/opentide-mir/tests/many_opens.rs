//! What a module with very many open values costs to check, and that one of
//! them that doesn't agree with the others is still found.
//!
//! Verus: out of scope (rule 1): tests

#![expect(
    clippy::unwrap_used,
    reason = "a module that is not read fails the test"
)]

use std::time::{Duration, Instant};

use opentide_mir::read;

/// An open test with two candidates, or with three.
fn open(id: usize, three: bool) -> String {
    named(&format!("tag_{id}"), three)
}

/// The same, with this id.
fn named(id: &str, three: bool) -> String {
    let more = if three { r#",{"lit":true}"# } else { "" };
    format!(r#"{{"open":[{{"lit":true}},{{"lit":false}}{more}],"id":"{id}","reason":"r"}}"#)
}

/// A module whose filter is any of these tests.
fn any_of(tests: &[String]) -> String {
    let mut text = String::from(
        r#"{"mir":"1.0","language":"test","profile":"test/1","alert":null,"plans":{"main":{"node":"filter","input":{"node":"source","name":"e"},"where":{"any":["#,
    );
    text.push_str(&tests.join(","));
    text.push_str("]}}}}");
    text
}

/// How long the shortest of three readings takes.
fn cost(text: &str) -> Duration {
    (0..3)
        .map(|_| {
            let begun = Instant::now();
            assert!(read(text).is_ok());
            begun.elapsed()
        })
        .min()
        .unwrap()
}

#[test]
fn ten_times_the_open_values_cost_about_ten_times_as_much() {
    let of = |many: usize| any_of(&(0..many).map(|id| open(id, false)).collect::<Vec<_>>());
    let (few, many) = (cost(&of(2_000)), cost(&of(20_000)));
    // Comparing each with all before it takes near 100 times as long; close
    // to linear is 10 to 14.
    assert!(many < few * 40, "{few:?} for 2,000, {many:?} for 20,000");
}

#[test]
fn a_long_id_costs_its_length_and_not_once_for_each_other() {
    let mut tests: Vec<String> = (0..2_000)
        .map(|id| named(&format!("tag_{id:04}"), false))
        .collect();
    let short = cost(&any_of(&tests));
    // It stands first and comes last, so half of the others are compared with
    // it one by one.
    tests[0] = named(&"z".repeat(100_000), false);
    let long = cost(&any_of(&tests));
    // Reading it whole for each comparison takes near 100 times as long;
    // reading what both share takes less than twice.
    assert!(long < short * 20, "{short:?} without, {long:?} with it");
}

#[test]
fn one_that_does_not_agree_is_found_wherever_it_stands() {
    for (first, second) in [(0, 1), (0, 999), (499, 500), (998, 999)] {
        let mut tests: Vec<String> = (0..1_000).map(|id| open(id, false)).collect();
        tests[first] = open(5_000, false);
        tests[second] = open(5_000, true);
        let problems = read(&any_of(&tests)).err().unwrap();
        assert!(
            problems
                .iter()
                .any(|p| p.says.contains("lists of different lengths")
                    && p.name.as_deref() == Some("tag_5000")),
            "{first} and {second}: {problems:?}"
        );
        tests[second] = open(5_000, false);
        assert!(read(&any_of(&tests)).is_ok());
    }
}
