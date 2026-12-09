//! The Lucene classic query syntax's kinds and rowan language.

use opentide_parse::{TokenKind, TokenSet};

/// A token or node of the Lucene tree. The names follow the tree-sitter
/// grammar this replaces (`grammars/tree-sitter-opentide-lucene`), so the
/// analysis reads the same shapes. Token kinds come first, so every one fits
/// a [`TokenSet`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u16)]
pub(crate) enum SyntaxKind {
    // Tokens.
    Whitespace,
    /// A term (`foo`, `a\:b`).
    Term,
    /// A term with an unescaped `*` or `?`.
    WildcardTerm,
    /// A lone `*`.
    Star,
    /// `"a phrase"`.
    Phrase,
    /// `/a regexp/`.
    Regexp,
    /// A bound of a range: a run up to a space, `]` or `}`.
    RangeTerm,
    /// `^2`, `^1.5`.
    Boost,
    /// `~`, `~2`, `~AUTO`.
    Fuzzy,
    /// `+`, `-` or `!` followed by one whitespace character: a term.
    BareOperator,
    /// `AND`.
    AndKw,
    /// `OR`.
    OrKw,
    /// `NOT`.
    NotKw,
    /// `&&`: an operator after a clause, a term anywhere else.
    AmpAmp,
    /// `||`: an operator after a clause, a term anywhere else.
    PipePipe,
    Bang,
    Plus,
    Minus,
    Colon,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    /// `TO`, between a range's bounds.
    ToKw,
    /// A character no token takes (a lone `\`, `^`, an unclosed `"` or `/`).
    ErrorToken,
    Eof,
    // Nodes.
    SourceFile,
    BooleanQuery,
    And,
    Or,
    Not,
    ModifiedClause,
    Required,
    Prohibited,
    FieldQuery,
    FieldName,
    Group,
    TermQuery,
    PhraseQuery,
    RangeQuery,
    RegexpQuery,
    Error,
}

use SyntaxKind as K;

/// Every kind, in discriminant order: `from_raw` indexes it.
const ALL: [SyntaxKind; 44] = [
    K::Whitespace,
    K::Term,
    K::WildcardTerm,
    K::Star,
    K::Phrase,
    K::Regexp,
    K::RangeTerm,
    K::Boost,
    K::Fuzzy,
    K::BareOperator,
    K::AndKw,
    K::OrKw,
    K::NotKw,
    K::AmpAmp,
    K::PipePipe,
    K::Bang,
    K::Plus,
    K::Minus,
    K::Colon,
    K::LParen,
    K::RParen,
    K::LBracket,
    K::RBracket,
    K::LBrace,
    K::RBrace,
    K::ToKw,
    K::ErrorToken,
    K::Eof,
    K::SourceFile,
    K::BooleanQuery,
    K::And,
    K::Or,
    K::Not,
    K::ModifiedClause,
    K::Required,
    K::Prohibited,
    K::FieldQuery,
    K::FieldName,
    K::Group,
    K::TermQuery,
    K::PhraseQuery,
    K::RangeQuery,
    K::RegexpQuery,
    K::Error,
];

impl SyntaxKind {
    /// The raw rowan kind.
    pub(crate) const fn raw(self) -> rowan::SyntaxKind {
        rowan::SyntaxKind(self as u16)
    }

    /// A set of token kinds.
    ///
    /// Call it in a `const` (an item or a `const { }` block): a node kind
    /// there fails the build instead of a run.
    pub(crate) const fn set(kinds: &[SyntaxKind]) -> TokenSet {
        let mut set = TokenSet::EMPTY;
        let mut i = 0;
        while i < kinds.len() {
            let Some(kind) = TokenKind::new(kinds[i].raw()) else {
                panic!("a node kind in a token set");
            };
            set = set.with(kind);
            i += 1;
        }
        set
    }

    /// The kind of a raw rowan kind (`Error` for one that is none of ours).
    pub(crate) fn from_raw(raw: rowan::SyntaxKind) -> Self {
        ALL.get(usize::from(raw.0)).copied().unwrap_or(K::Error)
    }
}

/// The rowan language of Lucene.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Lucene {}

impl rowan::Language for Lucene {
    type Kind = SyntaxKind;
    fn kind_from_raw(raw: rowan::SyntaxKind) -> SyntaxKind {
        SyntaxKind::from_raw(raw)
    }
    fn kind_to_raw(kind: SyntaxKind) -> rowan::SyntaxKind {
        kind.raw()
    }
}

/// A node of the tree.
pub(crate) type SyntaxNode = rowan::SyntaxNode<Lucene>;

/// The `Debug` names of the node kinds, the error node left out (`debug_node_kinds`).
pub(crate) fn node_kinds() -> Vec<String> {
    ALL.iter()
        .filter(|k| **k >= SyntaxKind::SourceFile && **k != SyntaxKind::Error)
        .map(|k| format!("{k:?}"))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_kind_round_trips_and_token_kinds_fit_a_set() {
        for (i, kind) in ALL.iter().enumerate() {
            assert_eq!(usize::from(kind.raw().0), i);
            assert_eq!(SyntaxKind::from_raw(kind.raw()), *kind);
        }
        assert!(usize::from(TokenSet::CAPACITY) > ALL.len());
    }
}
