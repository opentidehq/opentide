//! Where a problem inside a plan is placed: at its own part, however deep.

use opentide_mir::{Checked, read};

/// A module with one plan and no alert level, or with this one.
fn module(plan: &str, alert: &str) -> String {
    format!(
        r#"{{"mir": "1.0", "language": "test", "profile": "test/1", "plans": {{"main": {plan}}}, "alert": {alert}}}"#
    )
}

/// What the first problem of a text says, and the text from its place on.
fn problem(text: &str) -> (&'static str, String) {
    let refused: Result<Checked, _> = read(text);
    let Err(problems) = refused else {
        panic!("this module is well formed: {text}");
    };
    let from = text.chars().skip(problems[0].at).collect();
    (problems[0].says, from)
}

/// Asserts that the first problem says this, and is where this part starts;
/// the part stands once in the text.
fn is_at(text: &str, says: &str, part: &str) {
    assert_eq!(text.matches(part).count(), 1, "{part}");
    let (said, from) = problem(text);
    assert_eq!(said, says);
    assert!(from.starts_with(part), "at {from}, not at {part}");
}

const EVENTS: &str = r#"{"node": "source", "name": "events"}"#;

/// A `filter` over the events.
fn filter(test: &str) -> String {
    format!(r#"{{"node": "filter", "input": {EVENTS}, "where": {test}}}"#)
}

/// A `map` over the events that sets one column.
fn map(term: &str) -> String {
    format!(r#"{{"node": "map", "input": {EVENTS}, "set": [["c", {term}]]}}"#)
}

#[test]
fn a_plan_below_others() {
    let twice = r#"{"node": "values", "columns": ["a", "a"], "rows": []}"#;
    let plan = format!(
        r#"{{"node": "union", "inputs": [{EVENTS}, {{"node": "filter", "input": {twice}, "where": {{"lit": true}}}}]}}"#
    );
    is_at(&module(&plan, "null"), "a column is there twice", twice);
}

#[test]
fn a_term_below_others() {
    let cast = r#"{"call": "cast", "args": [{"field": "n"}], "to": "time", "unit": "0s"}"#;
    let plan = map(&format!(
        r#"{{"choose": [[{{"present": {{"field": "a"}}}}, {{"field": "a"}}]], "else": {{"call": "coalesce", "args": [{{"field": "b"}}, {cast}]}}}}"#
    ));
    is_at(&module(&plan, "null"), "a `unit` is above 0", cast);
}

#[test]
fn a_name_that_nothing_gives_is_placed_where_it_is_first_read() {
    let says = "a plan reads a name that nothing gives it";
    let plan = filter(
        r#"{"all": [{"truth": {"field": "x"}}, {"not": {"truth": {"param":  "who"}}}, {"truth": {"param": "who"}}]}"#,
    );
    is_at(&module(&plan, "null"), says, r#"{"param":  "who"}"#);
}

#[test]
fn a_name_is_not_taken_for_one_of_another_kind() {
    let says = "a plan reads a name that nothing gives it";
    // An element `x` is given here, and a parameter `x` is not.
    let plan = map(
        r#"{"call": "list_map", "args": [{"field": "l"}], "as": "x", "do": {"call": "coalesce", "args": [{"element": "x"}, {"param": "x"}]}}"#,
    );
    is_at(&module(&plan, "null"), says, r#"{"param": "x"}"#);
}

/// An alert level for each group, by these terms.
fn alert(terms: &str) -> String {
    format!(
        r#"{{"schedule": {{"every": "10m", "lookback": "30m"}}, "unit": "group", "group_by": [{terms}]}}"#
    )
}

#[test]
fn a_term_of_the_alert_level() {
    let cast = r#"{"call": "cast", "args": [{"field": "n"}], "to": "time", "unit": "0s"}"#;
    let terms =
        format!(r#"{{"field": "u"}}, {{"call": "coalesce", "args": [{{"field": "v"}}, {cast}]}}"#);
    is_at(&module(EVENTS, &alert(&terms)), "a `unit` is above 0", cast);
}

#[test]
fn a_name_that_nothing_gives_the_alert_level() {
    let terms =
        r#"{"field": "u"}, {"call": "coalesce", "args": [{"field": "v"}, {"param": "who"}]}"#;
    is_at(
        &module(EVENTS, &alert(terms)),
        "a term of the alert level reads a name that nothing gives it",
        r#"{"param": "who"}"#,
    );
}

/// A module of two plans, of which the second is run once, by itself.
fn two_plans(main: &str, other: &str) -> String {
    format!(
        r#"{{"mir": "1.0", "language": "test", "profile": "test/1", "plans": {{"main": {main}, "o": {other}}}, "once": ["o"], "alert": null}}"#
    )
}

const BOTH: &str =
    r#"{"node": "union", "inputs": [{"node": "ref", "plan": "o"}, {"node": "ref", "plan": "o"}]}"#;

#[test]
fn a_part_of_the_second_plan() {
    let twice = r#"{"node": "values", "columns": ["a", "a"], "rows": []}"#;
    let other = format!(r#"{{"node": "filter", "input": {twice}, "where": {{"lit": true}}}}"#);
    is_at(&two_plans(BOTH, &other), "a column is there twice", twice);
}

#[test]
fn a_name_that_nothing_gives_the_second_plan() {
    let says = "a plan reads a name that nothing gives it";
    let other = filter(r#"{"truth": {"param": "who"}}"#);
    is_at(&two_plans(BOTH, &other), says, r#"{"param": "who"}"#);
}

#[test]
fn the_name_that_is_told_is_the_one_at_the_place() {
    let two = r#"{"all": [{"truth": {"param": "zz"}}, {"truth": {"param": "aa"}}]}"#;
    let text = module(&filter(two), "null");
    let Err(problems) = read(&text) else {
        panic!("nothing gives the names");
    };
    assert_eq!(problems[0].name.as_deref(), Some("zz"));
    let (_, from) = problem(&text);
    assert!(from.starts_with(r#"{"param": "zz"}"#), "{from}");
}
