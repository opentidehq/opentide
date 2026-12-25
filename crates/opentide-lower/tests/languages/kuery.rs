//! Kibana's query language as Elastic Security runs a rule: `src/kuery/`.

use opentide_lower::kuery::{Context, Reader, lower, profile};
use serde::Deserialize;

use crate::common::{cases, census, corpus};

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
