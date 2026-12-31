//! EQL as Elastic Security runs a rule: `src/eql/`.

use opentide_eql::Catalog;
use opentide_lower::eql::{Context, lower, profile};
use serde::Deserialize;

use crate::common::{cases, census, corpus};

/// What a case gives beside its query: what a request says.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
struct With {
    indices: Vec<String>,
    category: Option<String>,
    timestamp: Option<String>,
    tiebreaker: Option<String>,
}

#[test]
fn every_entry_has_a_row() {
    let catalogue = Catalog::cached();
    let functions = catalogue.functions.iter().map(|f| ("function", &f.name));
    let pipes = catalogue.pipes.iter().map(|p| ("pipe", &p.name));
    census(
        profile(),
        functions.chain(pipes).map(|(of, name)| (of, name.clone())),
        &[],
    );
}

#[test]
fn a_query_gives_what_elasticsearch_gives() {
    cases(profile(), |case| {
        let with: Option<With> = serde_json::from_value(case.with.clone()).unwrap();
        let with = with.unwrap_or_default();
        let indices: Vec<&str> = with.indices.iter().map(String::as_str).collect();
        let context = Context {
            indices: &indices,
            category: with.category.as_deref(),
            timestamp: with.timestamp.as_deref(),
            tiebreaker: with.tiebreaker.as_deref(),
        };
        lower(&case.query, context)
    });
}

/// The queries of the corpus that parse.
#[test]
fn every_query_lowers() {
    let queries = crate::corpus_of("eql", |query| {
        opentide_eql::parser::parse(query).errors.is_empty()
    });
    corpus(profile(), &queries, |query| {
        lower(query, Context::default())
    });
}

/// Elastic's public rules: see `elastic_rules`.
#[test]
#[ignore = "needs an elastic/detection-rules checkout (OPENTIDE_DETECTION_RULES)"]
fn every_public_rule_lowers() {
    crate::elastic_rules("eql", profile(), |rule| {
        let indices: Vec<&str> = rule.indices.iter().map(String::as_str).collect();
        let context = Context {
            indices: &indices,
            category: rule.category.as_deref(),
            timestamp: rule.timestamp.as_deref(),
            tiebreaker: rule.tiebreaker.as_deref(),
        };
        lower(&rule.query, context)
    });
}

/// A part that is not read is a box over the whole event and its time: its text names
/// fields, so its answer goes by the event, and by nothing else.
#[test]
fn a_part_that_is_not_read_reads_the_event() {
    let query = "any where (x == 1) + 1 == 2";
    let module = lower(query, Context::default()).unwrap().module.write();
    assert!(module.contains(r#""box":"x == 1""#), "{module}");
    let given = r#"[{"row":true},{"field":"$time"}]"#;
    assert!(module.contains(given), "{module}");
    assert!(module.contains(r#""reads":"args""#), "{module}");
}

/// Elasticsearch 9.5.6 gives `[any where a == 1 or b == 2]` every event where
/// nothing else is asked of the step, and a sample an event twice where its key
/// fields differ. Where neither is modelled the query is a box.
#[test]
fn a_query_that_is_not_modelled_is_a_box() {
    for (query, named) in [
        (
            "sequence [any where a == 1 or b == 2] [b where true]",
            "sequence",
        ),
        (
            "sequence [a where true] [b where true] until [any where a == 1 or b == 2]",
            "sequence",
        ),
        (
            "sequence with maxspan=5s ![a where true] [b where true] [c where true] until [d where true]",
            "sequence",
        ),
        (
            "sequence with maxspan=5s ![a where true] [b where true] ![c where true]",
            "sequence",
        ),
        (
            "sample by k [a where true] by j [b where true] by j [c where true] by s",
            "sample",
        ),
    ] {
        let module = lower(query, Context::default()).unwrap().module.write();
        let boxed = format!(r#""box":"{named}""#);
        assert!(module.contains(&boxed), "{query}: {module}");
    }
    let kept = "sequence [a where a == 1 or b == 2] [b where true]";
    let module = lower(kept, Context::default()).unwrap().module.write();
    assert!(!module.contains(r#""box""#), "{module}");
}

/// Elasticsearch takes a condition that nests deep, and a host may have a small stack.
#[test]
fn a_deep_query_lowers_on_a_small_stack() {
    let deep = || {
        for (start, open, leaf, close, end) in [
            ("any where ", "not (", "a == 1", ")", ""),
            ("any where ", "-(", "a", ")", " == 1"),
            ("any where ", "length(", "a", ")", " == 1"),
            ("any where ", "(", "a == 1", ") == true", ""),
            ("any where ", "a in (", "1", ")", ""),
            ("any where ", "a == 1 or (b == 1 and (", "c == 1", "))", ""),
            ("any where ", "(1 + ", "a", ") * 2", " == 1"),
            ("any where ", "child of [any where ", "a == 1", "]", ""),
            (
                "sample by k [any where true] [any where ",
                "not (",
                "a == 1",
                ")",
                "]",
            ),
        ] {
            for levels in [60, 120, 130, 250] {
                let (open, close) = (open.repeat(levels), close.repeat(levels));
                let query = format!("{start}{open}{leaf}{close}{end}");
                let lowered = lower(&query, Context::default()).unwrap();
                assert_eq!(
                    lowered.gave_up, None,
                    "{levels} levels of {start}{leaf}{end}"
                );
            }
        }
    };
    let small = std::thread::Builder::new().stack_size(1 << 20);
    small.spawn(deep).unwrap().join().unwrap();
}

/// What is `null` without a field is in no order, so nothing is after it; a remainder of
/// `null` of a field is false of the events that have the field and gives no answer for those
/// that have not (Elasticsearch 9.5.6, `null > 1`, `n % null > 5`).
#[test]
fn an_order_with_a_null_before_it_is_read_by_what_the_null_is_of() {
    let where_of = |query: &str| {
        let module = lower(query, Context::default()).unwrap().module.write();
        let (_, rest) = module.split_once(r#""where":"#).expect("a filter");
        rest.split_once(r#","at":[0,"#)
            .expect("its end")
            .0
            .to_owned()
    };
    let none = r#"{"lit":false,"at":[10,18]}"#;
    assert_eq!(where_of("any where null > 1"), none);
    assert_eq!(
        where_of("any where null < 1"),
        r#"{"lit":false,"at":[10,18]}"#
    );
    assert_eq!(
        where_of("any where n % null > 5"),
        r#"{"settle":{"some":{"field":"n"},"as":"v1","where":{"lit":false}},"at":[10,22]}"#
    );
}

/// Elasticsearch refuses a sequence whose keys do not pair up, a key that is no field, and a
/// category asked of a key `@timestamp` (a module reads it as the time). Each is one box named
/// `sequence`; the same sequence made regular is none. Elasticsearch 9.5.6 answered each of the
/// first with an error ("Inconsistent number of join keys", "Unsupported join key", "Sequence key
/// [@timestamp] type [date] is incompatible").
#[test]
fn a_sequence_that_elasticsearch_refuses_as_irregular_is_one_box() {
    let boxed = |query: &str| {
        let lowered = lower(query, Context::default()).unwrap();
        lowered.module.write().contains(r#""box":"sequence""#)
    };
    for (query, regular) in [
        // Keys that do not pair up: one step has a key of its own, the other has none.
        (
            "sequence [a where true] by k [b where true]",
            "sequence [a where true] by k [b where true] by k",
        ),
        // The shared key and a step's own: one step has two keys, the other one.
        (
            "sequence by k [a where true] by j [b where true]",
            "sequence by k [a where true] by j [b where true] by j",
        ),
        // `until` has a key more than the steps.
        (
            "sequence by k [a where true] [b where true] until [c where true] by j",
            "sequence by k [a where true] [b where true] until [c where true]",
        ),
        // A key that is no field: a call, a number.
        (
            "sequence [a where true] by length(k) [b where true] by k",
            "sequence [a where true] by j [b where true] by k",
        ),
        (
            "sequence [a where true] by 1 [b where true] by k",
            "sequence [a where true] by j [b where true] by k",
        ),
        // The category field is one step's key, and `@timestamp` the other's at its place.
        (
            "sequence [a where true] by event.category [b where true] by @timestamp",
            "sequence [a where true] by event.category [b where true] by k",
        ),
        (
            "sequence [a where true] by @timestamp [b where true] by event.category",
            "sequence [a where true] by k [b where true] by event.category",
        ),
    ] {
        assert!(boxed(query), "{query}");
        assert!(!boxed(regular), "{regular}");
    }
}

/// A step or `until` without its brackets never reaches the sequence: the parser refuses it, so
/// the query is an error and no module says it.
#[test]
fn a_step_without_brackets_is_a_parse_error() {
    for query in [
        "sequence [a where true] b",
        "sequence [a where true] []",
        "sequence [a where true] [b where true] until",
        "sequence [a where true] [b where true] until c",
    ] {
        let Err(refused) = lower(query, Context::default()) else {
            panic!("{query} lowers");
        };
        let refused = refused.to_string();
        assert!(refused.contains("does not parse"), "{query}: {refused}");
    }
}

/// Whether a query lowers to one box of this name.
#[expect(
    clippy::unwrap_used,
    reason = "a helper of tests: a query that does not lower is a failure"
)]
fn is_boxed_as(query: &str, named: &str) -> bool {
    let lowered = lower(query, Context::default()).unwrap();
    lowered
        .module
        .write()
        .contains(&format!(r#""box":"{named}""#))
}

/// Elasticsearch refuses a sample whose keys do not pair up, a key that is no field, and a
/// category asked of a key `@timestamp`. Each is one box named `sample`; the same sample made
/// regular is none.
#[test]
fn a_sample_that_elasticsearch_refuses_as_irregular_is_one_box() {
    for (query, regular) in [
        // Keys that do not pair up: one step has a key of its own, the other has none.
        (
            "sample [a where true] by k [b where true]",
            "sample [a where true] by k [b where true] by j",
        ),
        // The shared key and a step's own: one step has two keys, the other one.
        (
            "sample by k [a where true] by j [b where true]",
            "sample by k [a where true] by j [b where true] by m",
        ),
        // A key that is no field: a call, a number.
        (
            "sample [a where true] by length(k) [b where true] by k",
            "sample [a where true] by j [b where true] by k",
        ),
        (
            "sample [a where true] by 1 [b where true] by k",
            "sample [a where true] by j [b where true] by k",
        ),
        // The category field is one step's key, and `@timestamp` the other's at its place.
        (
            "sample [a where true] by event.category [b where true] by @timestamp",
            "sample [a where true] by event.category [b where true] by k",
        ),
        (
            "sample [a where true] by @timestamp [b where true] by event.category",
            "sample [a where true] by k [b where true] by event.category",
        ),
    ] {
        assert!(is_boxed_as(query, "sample"), "{query}");
        assert!(!is_boxed_as(regular, "sample"), "{regular}");
    }
}

/// A step of a sample is an event that has to be there: a missing event is none, and Elasticsearch
/// refuses it. Nothing is claimed of the query, so it is one box.
#[test]
fn a_sample_with_a_missing_event_is_one_box_or_a_parse_error() {
    let query = "sample by k [a where true] ![b where true]";
    match lower(query, Context::default()) {
        Ok(lowered) => {
            let module = lowered.module.write();
            assert!(module.contains(r#""box":"sample""#), "{query}: {module}");
        }
        Err(refused) => {
            let refused = refused.to_string();
            assert!(refused.contains("does not parse"), "{query}: {refused}");
        }
    }
}

/// Which steps read the same key fields decides whether one event may be two of them, and a
/// sample whose steps are alike in some and unlike in others, or unlike where a key may be
/// missing, is one box.
#[test]
fn a_sample_with_keys_that_are_alike_in_some_steps_only_is_one_box() {
    for (query, regular) in [
        (
            "sample by k [a where true] [b where true] by j",
            "sample by k [a where true] [b where true]",
        ),
        (
            "sample [a where true] by k [b where true] by k [c where true] by j",
            "sample [a where true] by k [b where true] by k [c where true] by k",
        ),
        // Unlike keys where one may be missing.
        (
            "sample [a where true] by ?k [b where true] by j",
            "sample [a where true] by k [b where true] by j",
        ),
    ] {
        assert!(is_boxed_as(query, "sample"), "{query}");
        assert!(!is_boxed_as(regular, "sample"), "{regular}");
    }
    // Alike keys, also where one may be missing, are read.
    for query in [
        "sample [a where true] by ?k [b where true] by ?k",
        "sample [a where true] by ?k [b where true] by k",
    ] {
        assert!(!is_boxed_as(query, "sample"), "{query}");
    }
}

/// Where no key has to have a value, what a step asks of its keys (its category, or a part that
/// reads nothing else) is asked of the other steps as Elasticsearch asks it (measured on 9.5.6,
/// 155 queries): such a sample is read, not a box.
#[test]
fn a_sample_that_asks_of_keys_that_may_all_be_missing_is_read() {
    for query in [
        "sample by ?k [a where k == \"x\"] [b where true]",
        "sample by ?k [a where true] [b where k == null]",
        "sample by ?event.category [a where true] [b where true]",
    ] {
        assert!(!is_boxed_as(query, "sample"), "{query}");
    }
}

/// A sample that is left out is a call of `sample` over every event of the indices, which gives
/// any rows, and says why: nothing in the module is left of what its text asks.
#[test]
fn the_box_of_a_sample_names_its_input_rows_and_reason() {
    let lowered = lower(
        "sample [a where true] by k [b where true]",
        Context::default(),
    )
    .unwrap();
    let module = lowered.module.write();
    for part in [
        r#""box":"sample""#,
        r#""args":[{"const":"sample [a where true] by k [b where true]"}]"#,
        r#""inputs":[{"node":"source","name":"events"}]"#,
        r#""node":"box""#,
        r#""rows":"any""#,
        r#""why":"unsupported""#,
    ] {
        assert!(module.contains(part), "{part}: {module}");
    }
}

/// A constant whose product is the least `i64` is no number the query folds: its size was
/// once taken with `abs`, which overflows there.
#[test]
fn the_least_long_is_not_folded() {
    let query = "any where n == -2097152 * 2097152 * 2097152";
    assert!(lower(query, Context::default()).is_ok());
}

/// What only the index says of a field (a text beside a number) is not asked where no index
/// has the field: `==` finds no event there and `!=` each. A field that must be there, and
/// what the module itself compares, are asked as they are.
#[test]
fn an_optional_field_beside_what_only_the_index_reads_asks_whether_it_is_mapped() {
    let context = || Context {
        indices: &["logs-*"],
        ..Context::default()
    };
    for (of, asks) in [
        (r#"?process.pid == "abc""#, true),
        (r#"?process.pid != "abc""#, true),
        (r#"?event.created == "now-1d""#, true),
        (r#"process.pid == "abc""#, false),
        (r#"process.pid != "abc""#, false),
        (r#"?process.pid == "12""#, false),
        (r#"?source.ip == "10.0.0.0/8""#, false),
    ] {
        let query = format!("any where {of}");
        let module = lower(&query, context()).unwrap().module.write();
        assert_eq!(module.contains("eql:unmapped:"), asks, "{query}: {module}");
    }
}
