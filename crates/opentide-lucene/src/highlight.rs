//! The HighlightSpec capture of a Lucene token, from its kind and the node it
//! stands in; the walk in `check.rs` hands each token here.

use crate::syntax::{self, SyntaxKind as K};

/// The HighlightSpec capture of a token: `highlights/queries/lucene/
/// highlights.scm` as a match on kinds (a field name's token first, then
/// what a token is, then what its node is).
pub(crate) fn capture(token: &rowan::SyntaxToken<syntax::Lucene>) -> Option<&'static str> {
    let parent = token.parent().map(|p| p.kind());
    if parent == Some(K::FieldName) {
        return Some("property");
    }
    Some(match (token.kind(), parent) {
        (K::Star | K::Colon, _)
        | (K::Plus, Some(K::Required))
        | (K::Minus, Some(K::Prohibited)) => "operator",
        (K::RangeTerm | K::Boost | K::Fuzzy, _) => "number",
        (K::Regexp | K::Phrase | K::WildcardTerm | K::BareOperator | K::Term, _) => "string",
        (K::AndKw | K::AmpAmp, Some(K::And))
        | (K::OrKw | K::PipePipe, Some(K::Or))
        | (K::NotKw | K::Bang, Some(K::Not))
        | (K::ToKw, _) => "keyword",
        (K::LParen | K::RParen | K::LBracket | K::RBracket | K::LBrace | K::RBrace, _) => {
            "punctuation.bracket"
        }
        _ => return None,
    })
}
