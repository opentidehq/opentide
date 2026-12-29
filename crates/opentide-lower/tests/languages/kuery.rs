//! Kibana's query language as Elastic Security runs a rule: `src/kuery/`.

use opentide_lower::kuery::{Context, Reader, lower, profile};
use serde::Deserialize;

use crate::common::{blind_boxes, boxes_of, cases, census, corpus};

/// What a case gives beside its query.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
struct With {
    /// The indices; ECS documents are in `logs-*`.
    indices: Vec<String>,
    /// Whether Elasticsearch reads the query and not Kibana.
    elasticsearch: bool,
}

/// The operators of the grammar: the language has no catalogue, for it has no
/// functions.
const OPERATORS: [&str; 11] = [
    "and", "or", "not", ":", "*", "<", "<=", ">", ">=", "value", "{}",
];

#[test]
fn every_entry_has_a_row() {
    let operators = OPERATORS.iter().map(|&name| ("operator", name.to_owned()));
    census(profile(), operators, &[]);
}

#[test]
fn a_query_gives_what_elasticsearch_gives() {
    cases(profile(), |case| {
        let with: Option<With> = serde_json::from_value(case.with.clone()).unwrap();
        let with = with.unwrap_or_default();
        let indices: Vec<&str> = with.indices.iter().map(String::as_str).collect();
        let context = Context {
            indices: &indices,
            reader: if with.elasticsearch {
                Reader::Elasticsearch
            } else {
                Reader::Kibana
            },
        };
        lower(&case.query, context)
    });
}

/// The queries of the corpus that parse, for both of the language's readers.
#[test]
fn every_query_lowers() {
    let queries = crate::corpus_of("kuery", opentide_kuery::parses);
    corpus(profile(), &queries, |query| {
        lower(query, Context::default())
    });
    for (name, query) in crate::corpus_of("kuery", opentide_kuery::elasticsearch::parses) {
        let context = Context {
            reader: Reader::Elasticsearch,
            ..Context::default()
        };
        let lowered = lower(&query, context).unwrap();
        assert_eq!(lowered.gave_up, None, "{name}");
    }
}

/// Elastic's public rules: see `elastic_rules`.
#[test]
#[ignore = "needs an elastic/detection-rules checkout (OPENTIDE_DETECTION_RULES)"]
fn every_public_rule_lowers() {
    crate::elastic_rules("kuery", profile(), |rule| {
        let indices: Vec<&str> = rule.indices.iter().map(String::as_str).collect();
        let context = Context {
            indices: &indices,
            ..Context::default()
        };
        lower(&rule.query, context)
    });
}

/// However deep a query nests, it keeps its connectives.
#[test]
fn a_deep_query_lowers() {
    for deep in [
        format!("{}a:1{}", "not (".repeat(12), ")".repeat(12)),
        format!("{}a:1{}", "b:2 or (c:3 and (".repeat(6), "))".repeat(6)),
        ["a:1"; 400].join(" or "),
    ] {
        let lowered = lower(&deep, Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{deep}");
    }
}

/// The module of a query of these indices, as text.
fn module(query: &str, indices: &[&str]) -> String {
    let context = Context {
        indices,
        ..Context::default()
    };
    lower(query, context)
        .unwrap_or_else(|e| panic!("{query}: {e:?}"))
        .module
        .write()
}

/// Two clauses that ask different things never have the same box, and each box is
/// given the event or a column of it.
#[test]
fn a_box_shows_the_event_and_what_is_asked() {
    let pairs = [
        ("x", "y"),
        ("a*:x", "b*:x"),
        ("a* > x", "b* > x"),
        // A field that the event has no column for: its name.
        ("_id:x", "_index:x"),
        ("_id:x*", "_index:x*"),
        ("_id > x", "_index > x"),
        ("process:x", "user:x"),
        (
            "threat.enrichments:{ indicator:x }",
            "threat.enrichments:{ matched:x }",
        ),
        ("a*:{ b:1 }", "c*:{ b:1 }"),
    ];
    for (one, other) in pairs {
        let (a, b) = (module(one, &["logs-*"]), module(other, &["logs-*"]));
        assert!(!boxes_of(&a).is_empty(), "no box: {one}");
        assert_ne!(boxes_of(&a), boxes_of(&b), "{one} / {other}");
        for of in [a, b] {
            assert_eq!(blind_boxes(&of), Vec::<String>::new(), "{one} / {other}");
        }
    }
    // Within a nested field a box is given the element too: the event alone does
    // not tell its elements apart.
    for query in [
        "n:{ x }",
        "n:{ a*:x }",
        "n:{ a* > x }",
        "threat.enrichments:{ indicator:x }",
    ] {
        let of = boxes_of(&module(query, &["logs-*"]));
        assert_eq!(of.len(), 1, "{query}: {of:?}");
        assert!(
            of[0].contains(r#"{"row":true}"#) && of[0].contains(r#"{"element":"e1"}"#),
            "{query}: {of:?}"
        );
    }
}

/// Every index is read, and one that is not Elastic's own has no known mapping.
#[test]
fn a_query_reads_all_its_indices() {
    let both = module("process.name:a", &["logs-a-*", "logs-b-*"]);
    assert!(
        both.contains("logs-a-*") && both.contains("logs-b-*"),
        "{both}"
    );
    assert!(!both.contains("kuery:mapping"), "{both}");
    for indices in [&["mine"][..], &["logs-*", "mine"], &[]] {
        let open = module("process.name:a", indices);
        assert!(open.contains("kuery:mapping:process.name"), "{open}");
    }
}

/// What a path with a wildcard is asked of keeps its connectives.
#[test]
fn a_path_with_a_wildcard_is_a_box_of_its_clauses() {
    let of = module("a*:{ b:1 and not c:2 }", &[]);
    for has in ["\"nested\"", "\"settle\"", "\"all\"", "\"not\""] {
        assert!(of.contains(has), "{has}: {of}");
    }
}

/// `KQL("…")` is read by Elasticsearch, in the indices of the query around it.
#[test]
fn a_query_within_esql_is_elasticsearchs() {
    let within = |indices: &str, query: &str| {
        let query = format!("FROM {indices} | WHERE KQL(\"{query}\")");
        let context = opentide_lower::esql::Context::default();
        let of = opentide_lower::esql::lower(&query, context)
            .unwrap_or_else(|e| panic!("{query}: {e:?}"));
        of.module.write()
    };
    let typed = within("logs-*", "process.name:a");
    assert!(!typed.contains("kuery:mapping"), "{typed}");
    let open = within("t", "process.name:a");
    assert!(open.contains("kuery:mapping:process.name"), "{open}");
    // Kibana asks its index for `null`; Elasticsearch reads it as a text.
    let null = within("t", "s:null");
    assert!(!null.contains(r#""box":":""#), "{null}");
    assert!(module("s:null", &[]).contains(r#""box":":""#));
}
