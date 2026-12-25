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

/// Elastic's public rules, whose licence keeps them out of this repository:
/// a file of `{"lang", "id", "query"}` lines that `OPENTIDE_ELASTIC_RULES`
/// names.
#[test]
#[ignore = "needs the rules: OPENTIDE_ELASTIC_RULES"]
fn every_public_rule_lowers() {
    crate::elastic_rules("esql", profile(), |query| lower(query, Context::default()));
}

/// #5221: a star in backquotes is a character of the name, and one outside them a wildcard
/// whatever else the pattern quotes. A quoted type is that type.
#[test]
fn quotes_change_neither_a_wildcard_nor_a_type() {
    let lowered = |query: &str| {
        lower(query, Context { limit: None })
            .map_or_else(|e| panic!("{query}: {e}"), |l| l.module.write())
    };
    let row = "ROW `my-*b` = 1, `my-xb` = 2, `my-field.a` = 3";
    for (pattern, plain) in [
        ("`my-*`b", "`my-*b`"),
        ("`my-`*b", "`my-*b`, `my-xb`"),
        ("`my-field`.*", "`my-field.a`"),
    ] {
        for command in ["KEEP", "DROP"] {
            let columns = |list: &str| {
                let of = lowered(&format!("{row} | {command} {list}"));
                ["my-*b", "my-xb", "my-field.a"].map(|name| of.matches(name).count())
            };
            assert_eq!(columns(pattern), columns(plain), "{command} {pattern}");
        }
    }
    let boxed = |query: &str| lowered(query).to_lowercase().matches("unresolved").count();
    assert_eq!(boxed("ROW a = 1::`keyword`"), boxed("ROW a = 1::keyword"));
}
