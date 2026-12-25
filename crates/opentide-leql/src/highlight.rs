//! A token's `HighlightSpec` capture, from its kind and its parent's.
//!
//! Verus: out of scope (rule 1): a table from kinds to captures

use crate::syntax::{SyntaxKind as K, SyntaxToken};
use opentide_highlight::Capture;

/// The capture of `token`, whose parent is a `parent`; `None` for trivia.
pub(crate) fn capture(token: &SyntaxToken, parent: K) -> Option<Capture> {
    Some(match token.kind() {
        K::WHITESPACE | K::EOF => return None,
        K::FROM_KW
        | K::SELECT_KW
        | K::WHERE_KW
        | K::GROUPBY_KW
        | K::CALCULATE_KW
        | K::HAVING_KW
        | K::SORT_KW
        | K::LIMIT_KW
        | K::TIMESLICE_KW
        | K::EVENT_TYPE_KW
        | K::AS_KW
        | K::AND_KW
        | K::OR_KW
        | K::NOT_KW
        | K::ALL_KW
        | K::LOOSE_KW
        | K::ASC_KW
        | K::DESC_KW => Capture::KEYWORD,
        K::IP_KW | K::NOCASE_KW | K::FUNCTION_NAME => Capture::FUNCTION_BUILTIN,
        K::IN_KW
        | K::IIN_KW
        | K::CONTAINS_KW
        | K::ICONTAINS_KW
        | K::STARTS_WITH_KW
        | K::ISTARTS_WITH_KW
        | K::CONTAINS_ANY_KW
        | K::ICONTAINS_ANY_KW
        | K::CONTAINS_ALL_KW
        | K::ICONTAINS_ALL_KW
        | K::STARTS_WITH_ANY_KW
        | K::ISTARTS_WITH_ANY_KW
        | K::EQ
        | K::EQ_EQ
        | K::NEQ
        | K::NEQ_EQ
        | K::LT
        | K::LT_EQ
        | K::GT
        | K::GT_EQ
        | K::NOT_LT
        | K::NOT_LT_EQ
        | K::NOT_GT
        | K::NOT_GT_EQ
        | K::BANG
        | K::SLASH => Capture::OPERATOR,
        K::L_PAREN | K::R_PAREN | K::L_BRACK | K::R_BRACK => Capture::BRACKET,
        K::COMMA | K::COLON => Capture::DELIMITER,
        K::STRING | K::REGEX_TOKEN if parent != K::KEY => Capture::STRING,
        K::VARIABLE_TOKEN => Capture::VARIABLE,
        K::STRING => Capture::PROPERTY,
        K::WORD => match parent {
            K::KEY => Capture::PROPERTY,
            K::LITERAL if token.text().parse::<f64>().is_ok() => Capture::NUMBER,
            K::LITERAL | K::KEYWORD_SEARCH => Capture::STRING,
            _ => Capture::VARIABLE,
        },
        _ => Capture::ERROR,
    })
}
