//! Kibana KQL's kinds and rowan language.

use opentide_parse::{TokenKind, TokenSet};

/// A token or node of the Kibana KQL tree (the tree-sitter grammar's names).
/// Token kinds come first, so every one fits a [`TokenSet`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u16)]
pub(crate) enum SyntaxKind {
    // Tokens.
    Whitespace,
    Word,
    QuotedString,
    OrKw,
    AndKw,
    NotKw,
    Colon,
    Lt,
    Lte,
    Gt,
    Gte,
    LParen,
    RParen,
    LBrace,
    RBrace,
    /// A character no token takes (a lone `\`, an unclosed `"`).
    ErrorToken,
    Eof,
    // Nodes.
    SourceFile,
    OrQuery,
    AndQuery,
    NotQuery,
    Group,
    NestedQuery,
    RangeExpression,
    FieldValueExpression,
    ValueExpression,
    ValueList,
    OrList,
    AndList,
    NotList,
    Field,
    UnquotedLiteral,
    Error,
}

use SyntaxKind as K;

/// Every kind, in discriminant order: `kind_from_raw` indexes it.
const ALL: [SyntaxKind; 33] = [
    K::Whitespace,
    K::Word,
    K::QuotedString,
    K::OrKw,
    K::AndKw,
    K::NotKw,
    K::Colon,
    K::Lt,
    K::Lte,
    K::Gt,
    K::Gte,
    K::LParen,
    K::RParen,
    K::LBrace,
    K::RBrace,
    K::ErrorToken,
    K::Eof,
    K::SourceFile,
    K::OrQuery,
    K::AndQuery,
    K::NotQuery,
    K::Group,
    K::NestedQuery,
    K::RangeExpression,
    K::FieldValueExpression,
    K::ValueExpression,
    K::ValueList,
    K::OrList,
    K::AndList,
    K::NotList,
    K::Field,
    K::UnquotedLiteral,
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

    /// How an error message spells a token the parser expected; `""` for a
    /// kind a message never names.
    pub(crate) fn describe(self) -> &'static str {
        match self {
            K::Word | K::QuotedString => "a value",
            K::OrKw => "`or`",
            K::AndKw => "`and`",
            K::NotKw => "`not`",
            K::Colon => "`:`",
            K::Lt | K::Lte | K::Gt | K::Gte => "a range operator",
            K::LParen => "`(`",
            K::RParen => "`)`",
            K::LBrace => "`{`",
            K::RBrace => "`}`",
            K::Eof => "end of input",
            _ => "",
        }
    }
}

/// The rowan language of Kibana KQL.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Kuery {}

impl rowan::Language for Kuery {
    type Kind = SyntaxKind;
    fn kind_from_raw(raw: rowan::SyntaxKind) -> SyntaxKind {
        SyntaxKind::from_raw(raw)
    }
    fn kind_to_raw(kind: SyntaxKind) -> rowan::SyntaxKind {
        kind.raw()
    }
}

/// A node of the tree.
pub(crate) type SyntaxNode = rowan::SyntaxNode<Kuery>;
/// A token of the tree.
pub(crate) type SyntaxToken = rowan::SyntaxToken<Kuery>;
/// A node or a token.
pub(crate) type SyntaxElement = rowan::SyntaxElement<Kuery>;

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
