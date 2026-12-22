//! The capture of a token (the spec's "Highlighting" table), from its kind and the kind of the
//! node that holds it: [`crate::check`]'s walk hands each token here, so the checks and the
//! highlight stay one walk (ADR 0014 §5a, ADR 0017 §3.3). Only captures the frozen
//! HighlightSpec has: a field is `property`, a regular expression a `string`.
//!
//! Verus: out of scope (rule 2): a token's colour

use crate::catalog::Catalog;
use crate::syntax::{SyntaxKind as K, SyntaxToken};
use opentide_highlight::Capture;

/// The capture of a token held by a node of kind `parent`.
pub(crate) fn capture(token: &SyntaxToken, parent: K) -> Option<Capture> {
    if parent == K::ERROR {
        return Some(Capture::ERROR);
    }
    Some(match token.kind() {
        K::WHITESPACE | K::EOF => return None,
        K::COMMENT => Capture::COMMENT,
        K::IDENT if parent == K::FIELD => Capture::PROPERTY,
        K::BACKTICK_NAME => Capture::PROPERTY,
        // The parser bumps a name into a field or a call and nothing else (an error's is its own
        // node's, above): a name that is no field's is a call's.
        K::IDENT => call_name(token.text()),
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
fn call_name(name: &str) -> Capture {
    let last = name.rsplit('.').next().unwrap_or(name);
    if Catalog::cached().function(last).is_some() {
        Capture::FUNCTION_BUILTIN
    } else {
        Capture::FUNCTION
    }
}
