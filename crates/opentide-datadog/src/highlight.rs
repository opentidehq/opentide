//! The capture of a token (RFC §6.8), from its kind and the kind of the node that holds it:
//! [`crate::check`]'s walk hands each token here, so the checks and the highlight stay one walk
//! (ADR 0014 §5a, ADR 0017 §3.3).

use crate::syntax::{SyntaxKind as K, SyntaxToken};
use opentide_highlight::Capture;

/// The capture of a token held by a node of kind `parent` (RFC §6.8).
pub(crate) fn capture(token: &SyntaxToken, parent: K) -> Option<Capture> {
    if parent == K::ERROR {
        return Some(Capture::ERROR);
    }
    Some(match token.kind() {
        K::WHITESPACE => return None,
        K::AND_KW | K::OR_KW | K::NOT_KW | K::TO_KW | K::AMP_AMP | K::PIPE_PIPE => Capture::KEYWORD,
        K::CIDR_KW => Capture::FUNCTION_BUILTIN,
        K::ESCAPE => Capture::CONSTANT,
        K::WORD | K::NUMBER | K::COLON if parent == K::CIDR_BLOCK => Capture::CONSTANT,
        K::WORD | K::NUMBER | K::STAR | K::QUESTION | K::MINUS | K::PLUS | K::EQ | K::COMMA
            if matches!(parent, K::ATTRIBUTE | K::TAG_KEY) =>
        {
            Capture::PROPERTY
        }
        K::WORD | K::NUMBER | K::STAR | K::QUESTION | K::MINUS | K::PLUS | K::EQ | K::COMMA
            if parent == K::CALCULATED_FIELD =>
        {
            Capture::VARIABLE
        }
        K::PHRASE_TOKEN if parent == K::QUOTED_FIELD => Capture::PROPERTY,
        K::PHRASE_TOKEN | K::UNCLOSED_PHRASE => Capture::STRING,
        K::NUMBER => Capture::NUMBER,
        // A term's text is a value, as Lucene colours its terms; its wildcards stay operators.
        K::WORD if matches!(parent, K::TERM | K::RANGE_BOUND) => Capture::STRING,
        K::COLON | K::COMMA | K::EQ | K::PLUS | K::MINUS if parent == K::TERM => Capture::STRING,
        K::COLON if matches!(parent, K::FIELD_CLAUSE | K::MATCH_ALL) => Capture::OPERATOR,
        K::STAR | K::QUESTION => Capture::OPERATOR,
        K::MINUS | K::PLUS | K::BANG if matches!(parent, K::NOT_EXPR | K::VALUE_NOT_EXPR) => {
            Capture::OPERATOR
        }
        K::GT | K::GT_EQ | K::LT | K::LT_EQ if parent == K::COMPARISON => Capture::OPERATOR,
        K::L_PAREN | K::R_PAREN | K::L_BRACK | K::R_BRACK | K::L_BRACE | K::R_BRACE => {
            Capture::BRACKET
        }
        K::COMMA if parent == K::CIDR_CALL => Capture::DELIMITER,
        K::ERROR_TOKEN => Capture::ERROR,
        _ => return None,
    })
}
