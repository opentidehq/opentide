//! Lucene's query syntax as Elastic Security, Graylog and Carbon Black Cloud
//! take it: `src/lucene/`.

use opentide_core::ByteSpan;
use opentide_lower::lucene::{Context, lower, profile};
use opentide_lower::session::LeftOut;
use opentide_lucene::Dialect;
use serde::Deserialize;

use crate::common::{cases, census, corpus};

/// What a case gives beside its query.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
struct With {
    /// The indices; ECS documents are in `logs-*`.
    indices: Vec<String>,
    /// The platform that takes the query; Elastic Security when left out.
    platform: String,
}

const DIALECTS: [Dialect; 3] = [Dialect::Elastic, Dialect::Graylog, Dialect::CarbonBlack];

/// The operators of the grammar: the language has no catalogue, for it has no
/// functions.
const OPERATORS: [&str; 20] = [
    "AND",
    "OR",
    "NOT",
    "+",
    "-",
    "side by side",
    "field:text",
    "\"phrase\"",
    "*",
    "?",
    "/regexp/",
    "~",
    "^",
    "[ TO ]",
    "{ TO }",
    ">",
    ">=",
    "<",
    "<=",
    "_exists_",
];

#[test]
fn every_entry_has_a_row() {
    for dialect in DIALECTS {
        let operators = OPERATORS.iter().chain(&["text"]);
        let operators = operators.map(|&name| ("operator", name.to_owned()));
        census(profile(dialect), operators, &[]);
    }
}

#[test]
fn a_query_gives_what_the_product_gives() {
    cases(profile(Dialect::Elastic), |case| {
        let with: Option<With> = serde_json::from_value(case.with.clone()).unwrap();
        let with = with.unwrap_or_default();
        let indices: Vec<&str> = with.indices.iter().map(String::as_str).collect();
        let context = Context {
            indices: &indices,
            dialect: Dialect::for_platform(&with.platform),
        };
        lower(&case.query, context)
    });
}

#[test]
fn every_query_lowers() {
    let queries = crate::corpus_of("lucene", opentide_lucene::parses);
    corpus(profile(Dialect::Elastic), &queries, |query| {
        lower(query, Context::default())
    });
    for dialect in [Dialect::Graylog, Dialect::CarbonBlack] {
        for (name, query) in &queries {
            let context = Context {
                dialect,
                ..Context::default()
            };
            let lowered = lower(query, context).unwrap();
            assert_eq!(lowered.gave_up, None, "{name}");
        }
    }
}

/// Elastic's public rules: see `elastic_rules`.
#[test]
#[ignore = "needs an elastic/detection-rules checkout (OPENTIDE_DETECTION_RULES)"]
fn every_public_rule_lowers() {
    crate::elastic_rules("lucene", profile(Dialect::Elastic), |rule| {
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
        format!("{}a:1{}", "NOT (".repeat(12), ")".repeat(12)),
        format!("{}a:1{}", "b:2 OR (c:3 AND (".repeat(6), "))".repeat(6)),
        format!(
            "{}a:\"-\"{}",
            "b:_ OR (c:\"-\" AND (".repeat(6),
            "))".repeat(6)
        ),
        ["a:1"; 400].join(" OR "),
    ] {
        for dialect in DIALECTS {
            let context = Context {
                dialect,
                ..Context::default()
            };
            let lowered = lower(&deep, context).unwrap();
            assert_eq!(lowered.gave_up, None, "{deep}");
        }
    }
}

/// A clause that changes only the score is named, with its place and why, also
/// in a query within ES|QL's. Carbon Black's reading of the list is one box,
/// which has every clause.
#[test]
fn a_clause_that_is_left_out_is_named_with_why() {
    let query = "a:1 OR b:2 AND c:3";
    let idle = |at| LeftOut {
        at,
        because: "beside a required clause it changes only the score",
    };
    let elastic = lower(query, Context::default()).unwrap();
    assert_eq!(elastic.gave_up, None);
    assert_eq!(elastic.left_out, [idle(ByteSpan::new(0, 3))]);
    let carbon_black = Context {
        dialect: Dialect::CarbonBlack,
        ..Context::default()
    };
    let boxed = lower(query, carbon_black).unwrap();
    assert_eq!(boxed.gave_up, None);
    assert_eq!(boxed.left_out, []);
    let outer = format!("FROM t | WHERE QSTR(\"{query}\")");
    let within = opentide_lower::esql::lower(&outer, opentide_lower::esql::Context::default());
    let within = within.unwrap();
    assert_eq!(within.gave_up, None);
    assert_eq!(within.left_out, [idle(ByteSpan::new(21, 24))]);
}

/// `QSTR` reads the fields of ECS where every index of the query holds its
/// documents.
#[test]
fn a_query_within_esql_knows_the_fields_of_ecs() {
    let within = |indices: &str| {
        let query = format!("FROM {indices} | WHERE QSTR(\"process.pid:12\")");
        let context = opentide_lower::esql::Context::default();
        let of = opentide_lower::esql::lower(&query, context)
            .unwrap_or_else(|e| panic!("{query}: {e:?}"));
        of.module.write()
    };
    let typed = within("logs-*");
    assert!(!typed.contains("lucene:mapping"), "{typed}");
    let open = within("t");
    assert!(open.contains("lucene:mapping:process.pid"), "{open}");
}
