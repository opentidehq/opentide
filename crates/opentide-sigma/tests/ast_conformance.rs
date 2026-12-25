//! The typed AST of `sigma.ungram` (`src/generated/ast.rs`, written by `cargo xtask codegen`,
//! kept current by `codegen --check`) and its conformance: every tree of the corpus that parses
//! without an error has the shape the `.ungram` states, node by node.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_parse::ast::AstNode;
use opentide_parse::conformance::{Visits, assert_accessors, check};
use opentide_sigma::ast::{self, RULES};

/// The corpus fixtures' documents, and a few more that exercise the shapes the fixtures leave.
fn documents() -> Vec<String> {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../testdata");
    let mut out = Vec::new();
    for entry in std::fs::read_dir(format!("{root}/corpus/sigma")).expect("the corpus") {
        let text = std::fs::read_to_string(entry.expect("an entry").path()).expect("a file");
        out.push(text);
    }
    out.extend(
        [
            "title: a\ndetection:\n  s:\n    - a: 1\n    - 'b|re': 2\n  keywords:\n    - x\n  condition: s | near keywords\n",
            "detection:\n  s:\n    a: b\n  condition:\n    - s\n    - not s\n",
            "detection:\n  s:\n    a: b\n  condition: >\n    s and\n    not s\n",
            "detection:\n  s: {a: b}\n  condition: 'all of s*'\n",
            "detection:\n  s:\n    a: b\n  condition: 'any of them or 2 of s*'\n",
            "detection:\n  s:\n    a: b\n  condition: s | count() > 3\n",
            "detection:\n  s:\n    a: b\n  condition: s | count(f) by g >= 3\n",
            "a: &x\n  b: 1\nc: *x\nd: !!str e\n",
            "a: !!map {b: 1}\n- c\n",
            "%YAML 1.2\n---\na: [1, 2]\n...\n",
        ]
        .map(str::to_owned),
    );
    out.sort();
    out
}

#[test]
fn every_tree_that_parses_conforms_to_the_ungram() {
    let (mut checked, mut bad) = (0, Vec::new());
    for text in documents() {
        let (root, errors) = opentide_sigma::debug_syntax(&text);
        if errors > 0 {
            continue;
        }
        checked += 1;
        let mismatches = check(&root, RULES, opentide_sigma::debug_grammar());
        if !mismatches.is_empty() {
            bad.push(format!("{text:?}: {mismatches:?}"));
        }
    }
    assert!(checked >= 28, "{checked} trees checked");
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// Node kinds of `sigma.ungram` no tree can have, each with the reason.
const UNREACHABLE: &[(&str, &str)] = &[];

/// Every accessor of every node of the corpus trees returns what the grammar declares for it, a
/// child of the node it came from, in order, and the accessors together account for every child
/// node; and the corpus has a node of every kind of the grammar bar `UNREACHABLE`.
#[test]
fn every_accessor_agrees_with_the_grammar_on_the_corpus_trees() {
    let mut visits = Visits::default();
    for text in documents() {
        let (root, errors) = opentide_sigma::debug_syntax(&text);
        if errors == 0 {
            visits.merge(ast::exercise(&root, opentide_sigma::debug_grammar()));
        }
    }
    assert_accessors(&visits, RULES, UNREACHABLE);
}

#[test]
fn the_accessors_read_the_tree() {
    let source = "detection:\n  s:\n    a|contains: b\n  condition: s and not t\n";
    let (root, errors) = opentide_sigma::debug_syntax(source);
    assert_eq!(errors, 0);
    let file = ast::SourceFile::cast(root).expect("a source file");
    let document = file.documents().next().expect("a document");
    let Some(ast::Value::BlockMapping(top)) = document.value() else {
        panic!("a mapping at the top");
    };
    let entry = top.mapping_entries().next().expect("an entry");
    let Some(ast::Value::Detection(detection)) = entry.value() else {
        panic!("a detection");
    };
    let Some(ast::Value::BlockMapping(body)) = detection.value() else {
        panic!("a mapping in the detection");
    };
    let entries: Vec<_> = body.mapping_entries().collect();
    assert_eq!(entries.len(), 2);
    let Some(ast::Value::Condition(condition)) = entries[1].value() else {
        panic!("a condition");
    };
    let Some(ast::CondExpr::AndExpr(and)) = condition.expr() else {
        panic!("an AND at the top of the condition");
    };
    let operands: Vec<_> = and.cond_exprs().collect();
    assert!(matches!(operands[0], ast::CondExpr::NameRef(_)));
    assert!(matches!(operands[1], ast::CondExpr::NotExpr(_)));
}

/// The field an aggregation counts and the one it groups by are both names:
/// each is found by its own neighbours (#4970).
#[test]
fn an_aggregations_field_and_group_are_told_apart() {
    for (written, field, group) in [
        ("count(f) by g > 3", Some("f"), Some("g")),
        ("count() by g > 3", None, Some("g")),
        ("count(f) > 3", Some("f"), None),
    ] {
        let source = format!("detection:\n  s:\n    a: b\n  condition: s | {written}\n");
        let (root, _) = opentide_sigma::debug_syntax(&source);
        let found = root
            .descendants()
            .find_map(ast::Aggregation::cast)
            .expect("an aggregation");
        let text = |token: Option<opentide_sigma::SyntaxToken>| token.map(|t| t.text().to_owned());
        assert_eq!(text(found.field()).as_deref(), field, "{written}");
        assert_eq!(text(found.group()).as_deref(), group, "{written}");
    }
}
