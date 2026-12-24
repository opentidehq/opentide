//! The engine's hover and completions, and the `#[doc(hidden)]` debug
//! surface the corpus gate and the benchmark read: each returns what the
//! grammar says, not a value of its type.

use opentide_core::{CompletionItem, CompletionKind};
use opentide_highlight::{Profile, QueryEngine, Setting};
use opentide_kuery::{
    Engine, completions, debug_error_kinds, debug_kinds, debug_node_kinds, hover, parse_tree,
};

const AND_HOVER: &str = "**`and`** (KQL)\n\nBoth clauses must match. Case-insensitive; binds tighter than `or`.\n\n[Elastic docs](https://www.elastic.co/docs/reference/query-languages/kql)";

fn engine() -> Engine {
    Engine {
        lucene_parses: |_| false,
    }
}

fn setting() -> Setting<'static> {
    Setting {
        platform: "elastic",
        profile: Profile::File,
        stack: None,
    }
}

#[test]
fn parse_tree_counts_the_syntax_errors() {
    assert_eq!(parse_tree("a and b"), 0);
    assert_eq!(parse_tree("(a and"), 1);
}

#[test]
fn the_engine_hovers_an_operator_and_nothing_else() {
    let e = engine();
    assert_eq!(
        e.hover("a and b", 2, &setting()).as_deref(),
        Some(AND_HOVER)
    );
    assert_eq!(hover("a and b", 2).as_deref(), Some(AND_HOVER));
    assert_eq!(e.hover("response:200 and b", 9, &setting()), None);
}

#[test]
fn the_engine_completes_the_keywords_after_a_value() {
    let labels = |items: Vec<CompletionItem>| {
        items
            .into_iter()
            .map(|c| (c.label, c.kind))
            .collect::<Vec<_>>()
    };
    let keywords = vec![
        ("and".to_string(), CompletionKind::Keyword),
        ("or".to_string(), CompletionKind::Keyword),
        ("not".to_string(), CompletionKind::Keyword),
    ];
    assert_eq!(labels(engine().completions("a ", 2, &setting())), keywords);
    assert_eq!(labels(completions("a ", 2)), keywords);
    // A field name read from the text completes as a property.
    let items = labels(engine().completions("response:200 and ", 16, &setting()));
    assert!(
        items.contains(&("response".to_string(), CompletionKind::Property)),
        "{items:?}"
    );
}

#[test]
fn debug_kinds_names_the_tree_in_preorder() {
    let (error, kinds) = debug_kinds("a:b");
    assert!(!error);
    assert_eq!(
        kinds,
        [
            "SourceFile",
            "FieldValueExpression",
            "Field",
            "UnquotedLiteral",
            "Word",
            "Colon",
            "UnquotedLiteral",
            "Word"
        ]
    );
    let (error, _) = debug_kinds("(a");
    assert!(error);
}

#[test]
fn debug_error_kinds_names_the_nodes_each_error_was_recorded_in() {
    assert_eq!(debug_error_kinds("(a"), [["SourceFile", "Group"]]);
    assert!(debug_error_kinds("a:b").is_empty());
}

#[test]
fn debug_node_kinds_lists_the_productions() {
    assert_eq!(
        debug_node_kinds(),
        [
            "SourceFile",
            "OrQuery",
            "AndQuery",
            "NotQuery",
            "Group",
            "NestedQuery",
            "RangeExpression",
            "FieldValueExpression",
            "ValueExpression",
            "ValueList",
            "OrList",
            "AndList",
            "NotList",
            "Field",
            "UnquotedLiteral"
        ]
    );
}
