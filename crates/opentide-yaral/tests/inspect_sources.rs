//! `opentide_yaral::inspect`: what an event variable is bound to, and when a
//! variable's source is open (every event).

use opentide_yaral::inspect::{EventSource, event_sources, syntax_tree};

fn rule(events: &str) -> String {
    format!(
        "rule r {{\n  meta:\n    author = \"a\"\n  events:\n{events}\n  condition:\n    $e\n}}\n"
    )
}

fn source(event_types: &[&str], log_types: &[&str]) -> EventSource {
    EventSource {
        variable: "$e".to_owned(),
        event_types: event_types.iter().map(|s| (*s).to_owned()).collect(),
        log_types: log_types.iter().map(|s| (*s).to_owned()).collect(),
    }
}

#[test]
fn a_source_is_open_only_when_neither_field_binds_it() {
    assert!(source(&[], &[]).is_open());
    assert!(!source(&["\"USER_LOGIN\""], &[]).is_open());
    assert!(!source(&[], &["\"OKTA\""]).is_open());
    assert!(!source(&["\"USER_LOGIN\""], &["\"OKTA\""]).is_open());
}

#[test]
fn a_rule_reads_off_what_each_variable_is_bound_to() {
    let both =
        rule("    $e.metadata.event_type = \"USER_LOGIN\"\n    $e.metadata.log_type = \"OKTA\"");
    let found = event_sources(&both).expect("a rule that parses");
    assert_eq!(found, vec![source(&["\"USER_LOGIN\""], &["\"OKTA\""])]);
    assert!(!found[0].is_open());

    let log_only = rule("    $e.metadata.log_type = \"OKTA\"");
    let found = event_sources(&log_only).expect("a rule that parses");
    assert_eq!(found, vec![source(&[], &["\"OKTA\""])]);
    assert!(!found[0].is_open());

    let narrowed = rule("    $e.principal.hostname = \"h\"");
    let found = event_sources(&narrowed).expect("a rule that parses");
    assert_eq!(found, vec![source(&[], &[])]);
    assert!(found[0].is_open());
}

#[test]
fn a_tree_is_given_only_for_a_rule_without_a_syntax_error() {
    let text = rule("    $e.metadata.event_type = \"USER_LOGIN\"");
    let tree = syntax_tree(&text).expect("a rule that parses");
    assert_eq!(tree.text().to_string(), text);
    assert!(syntax_tree("rule r { events: $e.a = ").is_none());
    assert!(event_sources("rule r { events: $e.a = ").is_none());
}
