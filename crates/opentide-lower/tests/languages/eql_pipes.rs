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

/// Of sequences Elasticsearch keeps one window of places, and moves it back inside the rows
/// once, at the end. Of eleven sequences (twelve events of one category), 9.5.6 gave
/// `head 13 | tail 4 | head 1` the tenth (`10`, `11`), `tail 13 | head 4 | tail 1` the second,
/// `head 13 | tail 4 | tail 2 | head 1` the last, and `head 5 | tail 3 | head 2` of nine events
/// the third and the fourth. A `keep` of each pipe gives the eighth, the ninth, the tenth and
/// the same, because each one is clipped to the rows first: so the pipe that turns a second
/// time, and every pipe after it, is asked. A chain with one turn is the same
/// either way, and is lowered (cases of `tests/cases/eql.json`).
#[test]
fn a_chain_of_sequences_that_turns_twice_is_asked_from_the_second_turn() {
    let both = "sequence [a where true] [a where true]";
    let keeps = |pipes: &str| boxes(&format!("{both} | {pipes}"));
    assert_eq!(keeps("head 13 | tail 4 | head 1"), [asked("head", &["1"])]);
    assert_eq!(keeps("tail 13 | head 4 | tail 1"), [asked("tail", &["1"])]);
    assert_eq!(keeps("head 5 | tail 3 | head 2"), [asked("head", &["2"])]);
    assert_eq!(
        keeps("head 13 | tail 4 | tail 2 | head 1"),
        [asked("head", &["1"])]
    );
    // Every pipe after it is asked, also one that turns no more.
    assert_eq!(
        keeps("head 13 | tail 4 | head 3 | head 2 | tail 1"),
        [
            asked("head", &["2"]),
            asked("head", &["3"]),
            asked("tail", &["1"])
        ]
    );
    // One turn, or none, however many pipes.
    for pipes in [
        "head 13 | tail 4",
        "tail 13 | head 4",
        "head 13 | head 4 | tail 3",
        "head 13 | tail 4 | tail 2",
        "tail 5 | tail 2 | head 1",
        "head 2 | head 1",
    ] {
        assert_eq!(keeps(pipes), Vec::<String>::new(), "{pipes}");
    }
    // Events have their own rule, `skip`, and turn as often as they please.
    for pipes in [
        "head 5 | tail 3 | head 2",
        "tail 6 | head 3 | tail 2 | head 1",
    ] {
        let query = format!("any where true | {pipes}");
        assert_eq!(boxes(&query), Vec::<String>::new(), "{query}");
    }
}

/// Every pipe after a box is a box: the rows it keeps are not known.
#[test]
fn every_pipe_after_a_pipe_that_is_a_box_is_a_box() {
    assert_eq!(
        boxes("any where true | head 2, 3 | head 1 | tail 4"),
        [
            asked("head", &["1"]),
            asked("head", &["2", "3"]),
            asked("tail", &["4"])
        ]
    );
}

/// `settled` decides a comparison of two literals only where both are numbers or both are texts,
/// or both are `null` or truth values compared for equality. Another, such as `false < true`,
/// `null != 1.5` or `1 == "1"`, is one that Elasticsearch settles too (9.5.6: the first two are
/// true, the third has no answer), but the module does not say what it is, so the query asks
/// for nothing known and every pipe is asked. The meaning (`meaning::pipes::compared`) says what
/// each is; `asks` claims nothing there (`Unsure`), and a box is what the module may always say.
#[test]
fn a_comparison_of_literals_that_is_not_settled_asks_every_pipe() {
    for condition in ["false < true", "null != 1.5", r#"1 == "1""#, "true < false"] {
        let query = format!("any where {condition} | head 1");
        assert_eq!(boxes(&query), [asked("head", &["1"])], "{query}");
    }
    for condition in [
        "1.5 == 1.50",
        "null == null",
        r#""a" == "a""#,
        r#""B" < "a""#,
        "\"\u{1f600}\" < \"\u{ff61}\"",
        "true != false",
    ] {
        let query = format!("any where {condition} | head 1");
        assert_eq!(boxes(&query), Vec::<String>::new(), "{query}");
    }
}

/// Elasticsearch settles a condition beside a value, and the values of a list, before it reads an
/// event, so a field in them says nothing of the events (measured on 9.5.6: `head 1` of
/// `(n > 0 or true) == true` keeps the latest event, of `n > 0` the earliest). The meaning
/// (`meaning::pipes::reads`) does not look into them, and every pipe is asked.
#[test]
fn a_field_that_elasticsearch_may_settle_before_reading_asks_every_pipe() {
    for condition in [
        "(n > 0 or true) == true",
        "(n > 0 and false) == false",
        "(n > 0 or true) != false",
        // Elasticsearch keeps the earliest of these, but the meaning does not look into them.
        "(n > 0 and true) == true",
        "(not n > 0) == false",
        r#""a" in~ ("b", s)"#,
        r#""a" in~ ("A", s)"#,
        r#""a" in~ (s, "a")"#,
    ] {
        let query = format!("any where {condition} | head 1");
        assert!(boxes(&query).contains(&asked("head", &["1"])), "{query}");
    }
    for condition in ["n > 0", "n * 0 == 0", r#"s like "*""#] {
        let query = format!("any where {condition} | head 1");
        assert!(!boxes(&query).contains(&asked("head", &["1"])), "{query}");
    }
}

/// The order of each `keep` of a module, as the missing places and directions it writes, from
/// the outermost `keep` in: `(direction, where a row with no value stands)`.
#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
fn keep_orders(query: &str) -> Vec<Vec<(String, String)>> {
    fn walk(of: &serde_json::Value, found: &mut Vec<Vec<(String, String)>>) {
        match of {
            serde_json::Value::Object(members) => {
                if members.get("node").and_then(|n| n.as_str()) == Some("keep") {
                    let order = members["order"].as_array().unwrap();
                    let key =
                        |k: &serde_json::Value, name: &str| k[name].as_str().unwrap().to_owned();
                    found.push(
                        order
                            .iter()
                            .map(|k| (key(k, "dir"), key(k, "missing")))
                            .collect(),
                    );
                }
                members.values().for_each(|v| walk(v, found));
            }
            serde_json::Value::Array(items) => items.iter().for_each(|v| walk(v, found)),
            _ => {}
        }
    }
    let lowered = lower(query, Context::default()).unwrap();
    let module: serde_json::Value = serde_json::from_str(&lowered.module.write()).unwrap();
    let mut found = Vec::new();
    walk(&module, &mut found);
    found
}

/// The meaning orders the rows of sequences from the earliest, a row with no `last` first
/// (`ways`), and the latest is that turned: the earliest first for a `head`, `desc` and last for a
/// `tail`. Each `keep` of a pipe writes the places of that order.
#[test]
fn a_keep_of_sequences_writes_the_places_of_the_meaning_s_order() {
    let both = "sequence [a where true] [a where true]";
    let asc = ("asc".to_owned(), "first".to_owned());
    let desc = ("desc".to_owned(), "last".to_owned());
    assert_eq!(
        keep_orders(&format!("{both} | head 2")),
        [vec![asc.clone()]]
    );
    assert_eq!(
        keep_orders(&format!("{both} | tail 2")),
        [vec![desc.clone()]]
    );
    let mut turned = keep_orders(&format!("{both} | head 9 | tail 3"));
    turned.sort();
    assert_eq!(turned, [vec![asc], vec![desc]]);
}
