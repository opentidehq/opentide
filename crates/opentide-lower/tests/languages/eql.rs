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

/// Elastic's public rules: see the same test of `esql`.
#[test]
#[ignore = "needs the rules: OPENTIDE_ELASTIC_RULES"]
fn every_public_rule_lowers() {
    let context = Context {
        indices: &["logs-*"],
        ..Context::default()
    };
    crate::elastic_rules("eql", profile(), |query| lower(query, context));
}
