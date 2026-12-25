//! ES|QL as Elastic Security runs a rule: `src/esql/`.

use opentide_esql::Catalog;
use opentide_lower::esql::{Context, lower, profile};
use serde::Deserialize;

use crate::common::{Case, cases, census, corpus};

/// What a case gives beside its query.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct With {
    limit: Option<u32>,
}

#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
fn context(case: &Case) -> Context {
    let with: Option<With> = serde_json::from_value(case.with.clone()).unwrap();
    Context {
        limit: with.unwrap_or_default().limit,
    }
}

#[test]
fn every_entry_has_a_row() {
    let catalogue = Catalog::cached();
    let commands = catalogue.commands.iter().map(|c| ("command", &c.name));
    let functions = catalogue.functions.iter().map(|f| ("function", &f.name));
    let operators = catalogue.operators.iter().map(|o| ("operator", &o.name));
    let types = catalogue.types.iter().map(|t| ("type", &t.name));
    census(
        profile(),
        commands
            .chain(functions)
            .chain(operators)
            .chain(types)
            .map(|(of, name)| (of, name.clone())),
        &[],
    );
}

#[test]
fn a_query_gives_what_elasticsearch_gives() {
    cases(profile(), |case| lower(&case.query, context(case)));
}

/// The queries of the corpus that parse.
#[test]
fn every_query_lowers() {
    let queries = crate::corpus_of("esql", opentide_esql::parses);
    corpus(profile(), &queries, |query| {
        lower(query, Context::default())
    });
}

/// Elastic's public rules: see `elastic_rules`.
#[test]
#[ignore = "needs an elastic/detection-rules checkout (OPENTIDE_DETECTION_RULES)"]
fn every_public_rule_lowers() {
    crate::elastic_rules("esql", profile(), |rule| {
        lower(&rule.query, Context::default())
    });
}

/// Elasticsearch refuses a blank index name, alone or in a list: the module
/// reads neither other events nor only those of the names beside it.
#[test]
fn a_blank_index_name_is_a_box() {
    for query in ["FROM \"\"", "FROM \"a,,b\"", "FROM \"a,\" | LIMIT 1"] {
        let lowered = lower(query, Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert!(module.contains(r#""box":"source""#), "{query}: {module}");
        assert!(!module.contains(r#""node":"source""#), "{query}: {module}");
    }
}

/// Measured on Elasticsearch 9.5.6: `FIRST(5, n)` is null, and `FIRST(x, -n)`
/// gives what `FIRST(x, n)` does.
#[test]
fn first_and_last_sort_by_a_column() {
    for (aggregate, boxed) in [
        ("FIRST(x, n)", false),
        ("FIRST(x, (n))", false),
        ("FIRST(5, n)", true),
        ("FIRST(x, -n)", true),
        ("LAST(x, 10 - n)", true),
    ] {
        let query = format!("FROM t | STATS f = {aggregate}");
        let module = lower(&query, Context::default()).unwrap().module.write();
        assert_eq!(module.contains(r#""box":"#), boxed, "{query}: {module}");
    }
}

/// A box that says that it is pure has one answer for the same arguments, so a
/// field it reads is an argument, and not only a name in a text.
#[test]
fn a_sum_that_is_a_box_reads_its_fields() {
    let query = "FROM t | EVAL z = TO_IP(x) + b";
    let module = lower(query, Context::default()).unwrap().module.write();
    assert!(module.contains(r#""box":"+""#), "{module}");
    assert!(module.contains(r#"{"field":"b","at""#), "{module}");
}

/// The index keeps the text of a fraction, `1.0` or `1.50`, and an event only
/// its value.
#[test]
fn the_text_of_a_flattened_fraction_is_a_box() {
    let query = "FROM t | EVAL z = FIELD_EXTRACT(f, \"k\")";
    let module = lower(query, Context::default()).unwrap().module.write();
    assert!(module.contains(r#""box":"FIELD_EXTRACT""#), "{module}");
}
