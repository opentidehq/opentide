//! What a module with very many open values costs to check, and that one of
//! them that doesn't agree with the others is still found.
//!
//! Verus: out of scope (rule 1): tests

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

/// How long one reading takes.
fn cost(text: &str) -> Duration {
    let begun = Instant::now();
    assert!(read(text).is_ok());
    begun.elapsed()
}

/// The shortest readings of two texts, taken in turn until the second costs
/// less than `times` the first. Another program can take the processor from
/// any reading, so one slow reading says nothing; a cost that is really that
/// high is that high in all of them.
fn costs(few: &str, many: &str, times: u32) -> (Duration, Duration) {
    let (mut first, mut second) = (cost(few), cost(many));
    for _ in 0..20 {
        if second < first * times {
            break;
        }
        (first, second) = (first.min(cost(few)), second.min(cost(many)));
    }
    (first, second)
}

#[test]
fn ten_times_the_open_values_cost_about_ten_times_as_much() {
    let of = |many: usize| any_of(&(0..many).map(|id| open(id, false)).collect::<Vec<_>>());
    let (few, many) = costs(&of(2_000), &of(20_000), 40);
    // Comparing each with all before it takes near 100 times as long; close
    // to linear is 10 to 14.
    assert!(many < few * 40, "{few:?} for 2,000, {many:?} for 20,000");
}

#[test]
fn a_long_id_costs_its_length_and_not_once_for_each_other() {
    let mut tests: Vec<String> = (0..2_000)
        .map(|id| named(&format!("tag_{id:04}"), false))
        .collect();
    let without = any_of(&tests);
    // It stands first and comes last, so half of the others are compared with
    // it one by one.
    tests[0] = named(&"z".repeat(100_000), false);
    let (short, long) = costs(&without, &any_of(&tests), 20);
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
