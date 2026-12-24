//! The capture of a token, as SPL's `highlights.scm` gives it: from the token's kind and
//! the node it stands in. The one walk is `check.rs`'s: its `highlight` hands each token
//! of the tree's index here, then refines the capture with the catalog (ADR 0014 §5a,
//! ADR 0017).

use crate::ast;
use crate::check::with_ast;
use crate::syntax::SyntaxKind as K;
use crate::syntax::{SyntaxNode, SyntaxToken};
use opentide_parse::ast::AstNode;

/// The capture of `token` as `highlights.scm` gives it: the first pattern
/// that matches the tree-sitter node of the token, read here from the
/// token's kind and the node around it. `None`: no pattern matches.
pub(crate) fn capture(token: &SyntaxToken) -> Option<&'static str> {
    let kind = token.kind();
    let parent = token.parent()?;
    // Recovery's tokens: what tree-sitter's `(identifier)`, `(number)`, ... say.
    if parent.kind() == K::ERROR {
        match kind {
            K::IDENT if matches!(token.text(), "AND" | "OR" | "NOT") => return Some("operator"),
            K::IDENT | K::FIELD_WORD | K::GLOB_TOKEN | K::SEARCH_WORD_TOKEN | K::CALL_WORD => {
                return Some("variable");
            }
            K::NUMBER_TOKEN => return Some("number"),
            _ => {}
        }
    }
    let grand = parent.parent();
    let parent_kind = parent.kind();
    let grand_kind = grand.as_ref().map(SyntaxNode::kind);
    match parent_kind {
        K::IDENTIFIER => {
            let role = grand.as_ref().and_then(|g| named_by(g, &parent));
            return Some(match role {
                // `as aceFlags(inheritance)`: an alias, named like a call.
                Some(K::FUNCTION_CALL) if grand.as_ref().is_some_and(is_alias) => "variable",
                Some(K::FUNCTION_CALL) => "function",
                Some(K::UNKNOWN_COMMAND) => "error",
                // rex's `field=` is a keyword of its own rule, which no pattern names.
                Some(K::COMMAND_OPTION)
                    if grand
                        .as_ref()
                        .and_then(SyntaxNode::parent)
                        .map(|n| n.kind())
                        == Some(K::REX_COMMAND)
                        && token.text().eq_ignore_ascii_case("field") =>
                {
                    return None;
                }
                Some(K::COMMAND_OPTION | K::COMPARISON) => "property",
                _ if grand_kind == Some(K::FIELD_REF) && in_field_value(grand.as_ref()) => {
                    "property"
                }
                _ => "variable",
            });
        }
        K::SEARCH_WORD => {
            return Some(
                if grand_kind == Some(K::FIELD_REF) && in_field_value(grand.as_ref()) {
                    "property"
                } else {
                    "variable"
                },
            );
        }
        K::GLOB => return Some("variable"),
        K::STR => return Some("string"),
        K::NUMBER => return Some("number"),
        K::BOOLEAN => return Some("boolean"),
        K::MACRO_CALL => return Some("macro"),
        K::TERM_TEXT => return Some("string"),
        K::SEARCH_BOOLEAN => return Some("operator"),
        K::CATALOG_COMMAND_NAME => return Some("keyword"),
        _ => {}
    }
    Some(match kind {
        K::COMMENT => "comment",
        K::MACRO_TOKEN => "macro",
        K::STRING_TOKEN => "string",
        K::PIPE => "operator.pipe",
        K::TERM_KW | K::CASE_KW | K::PREFIX_KW => "function.builtin",
        K::AND_KW
        | K::OR_KW
        | K::NOT_KW
        | K::AND_LOWER_KW
        | K::OR_LOWER_KW
        | K::NOT_LOWER_KW
        | K::IN_KW
        | K::LIKE_KW
        | K::LIKE_LOWER_KW
        | K::XOR_KW
        | K::LT
        | K::GT
        | K::LE
        | K::GE
        | K::EQ
        | K::EQ2
        | K::NE
        // The operators a search reads and `spl_search_operator` reports.
        | K::LT_GT
        | K::EQ_GT
        | K::EQ_LT
        | K::BANG_TILDE => "operator",
        K::L_PAREN | K::R_PAREN | K::L_BRACKET | K::R_BRACKET => "punctuation.bracket",
        K::COMMA => "punctuation.delimiter",
        K::DELIM_KW | K::FIELD_KW => return None,
        k if k.is_keyword() => "keyword",
        _ => return None,
    })
}

/// The kind of `grand` when `ident` is the name it starts with: a call's name, an unknown
/// command's, an option's or a comparison's field.
fn named_by(grand: &SyntaxNode, ident: &SyntaxNode) -> Option<K> {
    let is = |n: Option<&SyntaxNode>| n == Some(ident);
    let named = match grand.kind() {
        // A call's first child is its name (`FunctionCall` in `spl.ungram`).
        K::FUNCTION_CALL => with_ast(grand, |c: ast::FunctionCall| {
            is(c.exprs().next().as_ref().map(AstNode::syntax))
        }),
        K::UNKNOWN_COMMAND => with_ast(grand, |c: ast::UnknownCommand| {
            is(c.name().as_ref().map(AstNode::syntax))
        }),
        K::COMMAND_OPTION => with_ast(grand, |c: ast::CommandOption| {
            is(c.name().as_ref().map(AstNode::syntax))
        }),
        K::COMPARISON => with_ast(grand, |c: ast::Comparison| {
            is(c.field().as_ref().map(AstNode::syntax))
        }),
        _ => None,
    };
    named.unwrap_or(false).then(|| grand.kind())
}

/// Whether `call` stands after an aggregate's `as`: an alias whose name has a
/// parenthesis glued to it, not a call.
fn is_alias(call: &SyntaxNode) -> bool {
    std::iter::successors(call.prev_sibling_or_token(), |element| {
        element.prev_sibling_or_token()
    })
    .find(|element| !matches!(element.kind(), K::WHITESPACE | K::COMMENT))
    .is_some_and(|element| element.kind() == K::AS_KW)
}

fn in_field_value(field_ref: Option<&SyntaxNode>) -> bool {
    field_ref
        .and_then(SyntaxNode::parent)
        .is_some_and(|n| n.kind() == K::FIELD_VALUE)
}

pub(crate) fn looks_like_macro(text: &str) -> bool {
    let t = text.trim();
    t.starts_with('`') && t.ends_with('`') && !t.starts_with("```") && t.len() >= 3
}
