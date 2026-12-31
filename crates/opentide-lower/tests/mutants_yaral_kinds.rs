//! YARA-L: the type of what a variable holds, and what follows from it: letter case, the
//! zero value of a field, and the case of a pattern's letters.

use std::fmt::Write as _;

use opentide_lower::session::Refused;
use opentide_lower::yaral::lower;

fn module(query: &str) -> String {
    let lowered = lower(query).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    let written = lowered.module.write();
    let mut parts = written.split("\"at\":[");
    let mut out = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        let _ = write!(
            out,
            "{}",
            part.split_once(']').map_or("", |(_, after)| after)
        );
    }
    out
}

fn rule(events: &str, outcome: &str, condition: &str) -> String {
    format!(
        "rule r {{ events: $e.metadata.event_type = \"A\" {events} {outcome} condition: $e {condition} }}"
    )
}

/// The value of an enum is its name in any case that is asked: `min`, `max` and
/// `window.first` give the type of what they read.
#[test]
fn what_min_max_and_window_first_read_keeps_the_type_of_an_enum() {
    let exact = "\"values\":[{\"const\":\"x\",}],\"case\":\"exact\"";
    let window = "window.first($e.metadata.event_timestamp.seconds, $e.metadata.event_type)";
    let grouped = "$h = $e.principal.hostname match: $h over 5m";
    for (events, outcome) in [
        ("", format!("outcome: $t = {window}")),
        (
            grouped,
            "outcome: $t = min($e.metadata.event_type)".to_owned(),
        ),
        (
            grouped,
            "outcome: $t = max($e.metadata.event_type)".to_owned(),
        ),
    ] {
        let module = module(&rule(events, &outcome, "and $t = /x/ nocase"));
        assert!(module.contains(exact), "{outcome}: {module}");
    }
    // A text read the same way ignores the case.
    let text =
        "outcome: $t = window.first($e.metadata.event_timestamp.seconds, $e.principal.hostname)";
    let module = module(&rule("", text, "and $t = /x/ nocase"));
    assert!(!module.contains(exact), "{module}");
}

/// A pattern that writes no letter finds the same in any case: none is said for it.
#[test]
fn a_pattern_has_a_case_to_choose_only_where_it_writes_a_letter() {
    let query = |pattern: &str| {
        format!(
            "principal.hostname = \"a\" outcome: $x = re.replace(principal.hostname, \"{pattern}\", \"\")"
        )
    };
    let replaced = |pattern: &str| {
        let module = module(&query(pattern));
        let (_, call) = module
            .split_once("\"call\":\"replace\"")
            .unwrap_or_else(|| panic!("{pattern}: {module}"));
        call.split_once("\"dialect\":\"re2\"")
            .map(|(_, after)| after.starts_with(",\"case\":\"exact\""))
    };
    for plain in ["[0-9]+", "\\\\d+", "\\\\.", "1-2"] {
        assert_eq!(replaced(plain), Some(true), "{plain}");
    }
    for cased in ["a", "[0-:]"] {
        assert_eq!(replaced(cased), Some(false), "{cased}");
    }
}

/// A test that says which case it ignores keeps it when the search has a case of its own.
#[test]
fn a_test_of_a_function_keeps_the_case_it_says() {
    let module = module("cast.as_bool(principal.hostname)");
    assert!(
        module.contains("\"const\":\"true\"}],\"missing\":false,\"case\":\"ascii\""),
        "{module}"
    );
}

/// A match variable leaves out the zero value of its field's type.
#[test]
fn the_zero_of_a_boolean_and_of_a_number_with_decimals_is_of_their_types() {
    for (field, zero) in [
        ("network.tls.resumed", "{\"const\":false}"),
        (
            "principal.location.region_latitude",
            "{\"const\":0.0,\"type\":\"real\"}",
        ),
    ] {
        let module = module(&format!(
            "rule r {{ events: $x = $e.{field} match: $x over 5m condition: $e }}"
        ));
        assert!(module.contains(zero), "{field}: {module}");
    }
}

#[test]
fn a_query_of_comments_alone_is_empty() {
    for query in ["", "// nothing"] {
        assert!(matches!(lower(query), Err(Refused::Empty)), "{query:?}");
    }
}
