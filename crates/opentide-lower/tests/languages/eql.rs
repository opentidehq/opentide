//! EQL as Elastic Security runs a rule: `src/eql/`.

use opentide_eql::Catalog;
use opentide_lower::eql::{Context, lower, profile};
use serde::Deserialize;

use crate::common::{cases, census, corpus};

/// What a case gives beside its query: what a request says.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
struct With {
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
        let context = Context {
            indices: &[],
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

/// A part that is not read is a box over the whole event: its text names fields,
/// so it does not say that it has the same answer for every event.
#[test]
fn a_part_that_is_not_read_reads_the_event() {
    let query = "any where (x == 1) + 1 == 2";
    let module = lower(query, Context::default()).unwrap().module.write();
    assert!(module.contains(r#""box":"x == 1""#), "{module}");
    assert!(module.contains(r#"[{"row":true}]"#), "{module}");
    assert!(!module.contains(r#""reads":"args""#), "{module}");
}
