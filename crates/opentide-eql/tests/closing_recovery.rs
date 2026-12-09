//! Where `)` is missing: what the parser eats before giving up on it.

use opentide_eql::{parser, syntax};
use opentide_parse::{debug_errors, debug_tree};
use syntax::{Lang, SyntaxKind};

fn kind_name(raw: rowan::SyntaxKind) -> String {
    format!("{:?}", <Lang as rowan::Language>::kind_from_raw(raw))
}

fn parse(source: &str) -> (String, String) {
    let parse = parser::parse(source);
    let root = rowan::SyntaxNode::<Lang>::new_root(parse.green);
    assert_eq!(root.to_string(), source, "lossless");
    (
        debug_tree(&root, |k: SyntaxKind| format!("{k:?}")),
        debug_errors(&parse.errors, kind_name),
    )
}

/// Garbage before the `)` is one error node, and the `)` still closes the group.
#[test]
fn tokens_before_a_closing_paren_are_one_error_node_inside_the_group() {
    let (tree, errors) = parse("any where (a b)");
    assert!(tree.contains("ERROR@13..14\n"), "{tree}");
    assert!(tree.contains("PARENTHESIZED_EXPRESSION@10..15"), "{tree}");
    assert!(tree.contains("R_PAREN@14..15 \")\""), "{tree}");
    assert_eq!(errors.lines().count(), 1, "{errors}");
    assert!(
        errors.starts_with("12..13: unexpected token (expected "),
        "{errors}"
    );

    let (tree, errors) = parse("any where f(a b)");
    assert!(tree.contains("ERROR@14..15\n"), "{tree}");
    assert!(tree.contains("FUNCTION_CALL@10..16"), "{tree}");
    assert_eq!(errors.lines().count(), 1, "{errors}");
    assert!(
        errors.starts_with("13..14: unexpected token (expected "),
        "{errors}"
    );
}

/// A `|` (or `]`) where the `)` should be is not eaten: the pipe stage stays a
/// stage, and the only error is the missing `)`, at the gap before it.
#[test]
fn a_pipe_where_the_closing_paren_should_be_is_left_for_the_stage() {
    for (source, gap) in [
        ("any where (a | head 1", "12..13"),
        ("any where f(a | head 1", "13..14"),
    ] {
        let (tree, errors) = parse(source);
        assert!(!tree.contains("ERROR@"), "{tree}");
        assert!(tree.contains("PIPE_STAGE@"), "{tree}");
        assert_eq!(errors.lines().count(), 1, "{errors}");
        assert!(
            errors.starts_with(&format!("{gap}: missing `)` (expected ")),
            "{errors}"
        );
    }
}
