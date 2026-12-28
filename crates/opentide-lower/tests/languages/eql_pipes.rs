//! EQL's `head` and `tail`, where a module is a box and not a `keep`.

use opentide_lower::eql::{Context, lower};

use crate::common::boxes_of;

/// The boxes of a query's module, each as its name and arguments.
#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
fn boxes(query: &str) -> Vec<String> {
    let lowered = lower(query, Context::default()).unwrap();
    assert_eq!(lowered.gave_up, None, "{query}");
    boxes_of(&lowered.module.write())
}

/// A box of a pipe, as its name and its arguments, each a text.
fn asked(name: &str, args: &[&str]) -> String {
    let args: Vec<String> = args
        .iter()
        .map(|a| format!(r#"{{"const":"{a}"}}"#))
        .collect();
    format!(r#""{name}" [{}]"#, args.join(","))
}

/// Elasticsearch 9.5.6 refuses a pipe with two arguments ("Pipe [head] expects exactly one
/// argument but found [2]") and a count above 2147483647 ("expects a positive integer but found
/// [2147483648]"), of events and of sequences. A module that kept them would answer a query that
/// Elasticsearch fails. 2147483647 is the greatest it takes, and 0 is one.
#[test]
fn a_pipe_that_elasticsearch_refuses_is_a_box() {
    for (query, asked) in [
        ("any where true | head 2, 3", asked("head", &["2", "3"])),
        ("any where true | tail 2, 3", asked("tail", &["2", "3"])),
        (
            "any where true | head 2 | tail 1, 2",
            asked("tail", &["1", "2"]),
        ),
        (
            "any where true | head 2147483648",
            asked("head", &["2147483648"]),
        ),
        (
            "any where true | tail 4294967295",
            asked("tail", &["4294967295"]),
        ),
        (
            "any where true | head 4294967296",
            asked("head", &["4294967296"]),
        ),
        (
            "sequence [a where true] [a where true] | head 1, 2",
            asked("head", &["1", "2"]),
        ),
        (
            "sequence [a where true] [a where true] | head 2147483648",
            asked("head", &["2147483648"]),
        ),
    ] {
        assert_eq!(boxes(query), [asked], "{query}");
    }
    for query in [
        "any where true | head 2147483647",
        "any where true | tail 0",
        "sequence [a where true] [a where true] | tail 2147483647",
    ] {
        assert_eq!(boxes(query), Vec::<String>::new(), "{query}");
    }
}
