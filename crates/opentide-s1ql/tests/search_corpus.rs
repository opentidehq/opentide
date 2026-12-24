//! A hunt's trees (profile `search`): one snapshot for each fixture of `corpus/s1ql-search/`, the
//! lossless tree of each, and the conformance of the ones that parse to `s1ql.ungram`.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_parse::conformance::check;
use opentide_s1ql::ast::RULES;
use opentide_s1ql::{
    debug_grammar, debug_node_kinds, debug_roundtrip_as, debug_search_node_kinds, debug_syntax_as,
    debug_tree_as,
};
use std::collections::BTreeSet;
use std::path::Path;

/// The query of a fixture: what follows its `prod:` line.
fn body(path: &Path) -> String {
    let text = std::fs::read_to_string(path).expect("a corpus file");
    text.lines().skip(1).collect::<Vec<_>>().join("\n")
}

#[test]
fn corpus_trees() {
    insta::glob!(
        "../../testdata/corpus/s1ql-search",
        "*.powerquery",
        |path| {
            insta::assert_snapshot!(debug_tree_as(&body(path), true));
        }
    );
}

#[test]
fn a_fixture_parses_as_its_name_says_and_its_tree_conforms() {
    let root = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../testdata/corpus/s1ql-search"
    );
    let (mut valid, mut invalid) = (0, 0);
    for entry in std::fs::read_dir(root).expect("the corpus") {
        let path = entry.expect("an entry").path();
        let name = path.display().to_string();
        let query = body(&path);
        let (text, _) = debug_roundtrip_as(&query, true);
        assert_eq!(text, query, "{name}: the tree lost bytes");
        let (tree, errors) = debug_syntax_as(&query, true);
        if name.contains("__invalid") {
            assert!(errors > 0, "{name} parses");
            invalid += 1;
            continue;
        }
        assert_eq!(errors, 0, "{name}");
        let mismatches = check(&tree, RULES, debug_grammar());
        assert!(mismatches.is_empty(), "{name}: {mismatches:?}");
        valid += 1;
    }
    assert!(valid > 30 && valid == invalid, "{valid} and {invalid}");
}

/// The kinds only a hunt has are what its corpus parses to and a rule body's kinds do not cover,
/// each with a fixture.
#[test]
fn the_kinds_of_a_hunt_are_listed_and_each_has_a_fixture() {
    let root = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../testdata/corpus/s1ql-search"
    );
    let rule: BTreeSet<String> = debug_node_kinds().into_iter().collect();
    let mut only_a_hunt = BTreeSet::new();
    for entry in std::fs::read_dir(root).expect("the corpus") {
        let path = entry.expect("an entry").path();
        let (tree, errors) = debug_syntax_as(&body(&path), true);
        if errors == 0 {
            only_a_hunt.extend(
                tree.descendants()
                    .map(|node| format!("{:?}", node.kind()).to_ascii_lowercase())
                    .filter(|kind| !rule.contains(kind)),
            );
        }
    }
    let listed: BTreeSet<String> = debug_search_node_kinds().into_iter().collect();
    assert_eq!(only_a_hunt, listed);
}
