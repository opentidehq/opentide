//! The capture of a token (the spec's "Highlighting" table), from its kind and the kind of the
//! node that holds it: [`crate::check`]'s walk hands each token here, so the checks and the
//! highlight stay one walk (ADR 0014 §5a, ADR 0017 §3.3). Only captures the frozen
//! HighlightSpec has: a field is `property`, a regular expression a `string`, and a pipeline's are
//! those the other piped languages have (`operator.pipe`, a command `keyword`, a table `type`).
//!
//! Verus: out of scope (rule 2): a token's colour

use crate::catalog::Catalog;
use crate::syntax::{SyntaxKind as K, SyntaxToken};
use opentide_highlight::Capture;

/// The capture of a token held by a node of kind `parent`, in a hunt when `search` is set.
pub(crate) fn capture(token: &SyntaxToken, parent: K, search: bool) -> Option<Capture> {
    if parent == K::ERROR {
        return Some(Capture::ERROR);
    }
    Some(match token.kind() {
        K::WHITESPACE | K::EOF => return None,
        K::COMMENT => Capture::COMMENT,
        K::IDENT | K::NUMBER | K::BAD_NUMBER | K::MINUS if parent == K::SOURCE_NAME => {
            Capture::TYPE
        }
        K::IDENT if parent == K::LAMBDA => Capture::VARIABLE,
        K::IDENT if names_a_value(parent) => Capture::PROPERTY,
        K::BACKTICK_NAME | K::DOLLAR => Capture::PROPERTY,
        // A path into a value (`array_get(a, 0).name`) has no arguments after it.
        K::IDENT if parent == K::METHOD_CALL && !called(token) => Capture::PROPERTY,
        // The parser bumps a name into one of the nodes above or a call and nothing else (an
        // error's is its own node's): a name that is none of theirs is a call's.
        K::IDENT => call_name(token.text(), search),
        K::COMMAND if parent == K::UNKNOWN_STAGE => Capture::ERROR,
        K::PIPE if search => Capture::PIPE,
        K::ARROW if search => Capture::OPERATOR,
        K::SKIPPED => return skipped(token.text()),
        K::ANY_KW | K::ALL_KW => Capture::FUNCTION_BUILTIN,
        K::SHORTCUT => Capture::VARIABLE,
        K::AND_KW
        | K::OR_KW
        | K::NOT_KW
        | K::IN_KW
        | K::CONTAINS_KW
        | K::MATCHES_KW
        | K::STARTS_WITH_KW
        | K::ENDS_WITH_KW
        | K::AMP_AMP
        | K::PIPE_PIPE
        | K::COMMAND
        | K::JOIN_KIND
        | K::BY_KW
        | K::FROM_KW
        | K::ON_KW
        | K::WHERE_KW
        | K::WITH_TOTALS_KW
        | K::LIMIT_KW
        | K::DIRECTION
        | K::FUNC_KW
        | K::LOOKUP_MODIFIER
        | K::LEGACY_OPERATOR
        | K::BAD_MODIFIER => Capture::KEYWORD,
        K::EQ
        | K::EQ_EQ
        | K::EQ_ANYCASE
        | K::BANG_EQ
        | K::LT
        | K::LT_EQ
        | K::GT
        | K::GT_EQ
        | K::PLUS
        | K::MINUS
        | K::STAR
        | K::SLASH
        | K::PERCENT
        | K::BANG
        | K::QUESTION
        | K::COLON => Capture::OPERATOR,
        K::STRING | K::RAW_STRING | K::TRIPLE_STRING | K::REGEX_STRING => Capture::STRING,
        K::NUMBER => Capture::NUMBER,
        K::TRUE_KW | K::FALSE_KW => Capture::BOOLEAN,
        K::NULL_KW => Capture::CONSTANT,
        K::L_PAREN | K::R_PAREN | K::L_BRACK | K::R_BRACK => Capture::BRACKET,
        K::COMMA => Capture::DELIMITER,
        K::PIPE | K::ARROW | K::BAD_NUMBER | K::ERROR_TOKEN => Capture::ERROR,
        _ => return None,
    })
}

/// The capture of a call's name: a function of the catalogue is `function.builtin`, another
/// name `function`. The name of a method call (`s.substr`) is read by its last segment.
fn call_name(name: &str, search: bool) -> Capture {
    let last = name.rsplit('.').next().unwrap_or(name);
    if Catalog::cached().has_function(last, search) {
        Capture::FUNCTION_BUILTIN
    } else {
        Capture::FUNCTION
    }
}

/// Whether an identifier of the node `parent` is the name of a value: a field, or a name a stage
/// gives a value, a column or a branch.
fn names_a_value(parent: K) -> bool {
    matches!(
        parent,
        K::FIELD | K::ASSIGNMENT | K::LOOKUP_COLUMN | K::LOOKUP_KEY | K::BRANCH
    )
}

/// Whether arguments follow the name `token`.
fn called(token: &SyntaxToken) -> bool {
    token
        .next_sibling_or_token()
        .is_some_and(|next| next.kind() == K::ARG_LIST)
}

/// The capture of a token in the body of a command the engine does not know: only what is one in
/// any of them.
fn skipped(text: &str) -> Option<Capture> {
    match text.chars().next()? {
        '"' | '\'' => Some(Capture::STRING),
        c if c.is_ascii_digit() => Some(Capture::NUMBER),
        _ => None,
    }
}
