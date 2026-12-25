//! The corpus gate and the parser over the corpus: every node kind has a valid and an invalid
//! fixture, a valid one parses and holds its rule, an invalid one is rejected, the published
//! examples parse, and the tree holds every byte.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod support;

use opentide_leql::{Context, Profile, debug_kinds, debug_syntax, findings};
use std::collections::BTreeSet;

#[test]
fn every_node_kind_has_a_valid_and_an_invalid_fixture() {
    let fixtures = support::fixtures();
    let tagged = |valid: bool| -> BTreeSet<String> {
        fixtures
            .iter()
            .filter(|f| f.2 == valid)
            .map(|f| f.1.clone())
            .collect()
    };
    let kinds: BTreeSet<String> = opentide_leql::debug_node_kinds().into_iter().collect();
    assert_eq!(tagged(true), kinds);
    assert_eq!(tagged(false), kinds);
}

#[test]
fn a_valid_fixture_parses_and_holds_its_rule() {
    for (name, rule, valid, query) in support::fixtures() {
        let (broken, kinds) = debug_kinds(&query);
        assert_eq!(
            broken,
            !valid,
            "{name}: {}",
            opentide_leql::debug_tree(&query)
        );
        if valid {
            assert!(kinds.contains(&rule), "{name}: no `{rule}` in {kinds:?}");
        }
    }
}

/// A published example is a search, or a rule when it has a `from`, and has no error.
#[test]
fn published_examples_have_no_finding() {
    for query in support::published() {
        let mut found = findings(&query, &Context::default());
        found.retain(|f| f.code != "leql_catalogue_not_synced");
        assert!(found.is_empty(), "{query}: {found:?}");
    }
    let rule = "from(event_type = ingress_auth)\nwhere(result ISTARTS-WITH \"FAILED\" AND service = \"VPN\")";
    let context = Context {
        profile: Profile::Rule,
        ..Context::default()
    };
    let codes: Vec<&str> = findings(rule, &context).iter().map(|f| f.code).collect();
    assert_eq!(codes, ["leql_catalogue_not_synced"]);
}

#[test]
fn the_tree_holds_every_byte() {
    for query in support::queries() {
        let (root, _) = debug_syntax(&query);
        assert_eq!(root.to_string(), query);
    }
    let catalog = support::catalog();
    for query in support::queries() {
        // Every prefix of every query, so half-typed text is read too.
        for (end, _) in query.char_indices() {
            let prefix = query.get(..end).expect("a char boundary");
            let (root, _) = debug_syntax(prefix);
            assert_eq!(root.to_string(), prefix);
            let _ = opentide_leql::analyze_with(
                prefix,
                &Context {
                    profile: Profile::Rule,
                    catalog: Some(&catalog),
                    event_types: &[],
                },
            );
        }
    }
}
