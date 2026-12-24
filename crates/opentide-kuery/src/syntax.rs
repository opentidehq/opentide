//! Kibana KQL's kinds and rowan language.

opentide_parse::kinds! {
    /// A token or node of the Kibana KQL tree (the tree-sitter grammar's names).
    /// Token kinds come first, so every one fits a [`TokenSet`](opentide_parse::TokenSet).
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

    /// Every kind, in declaration order.
    const ALL;
}

use SyntaxKind as K;

impl SyntaxKind {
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

opentide_parse::kind_plumbing! {
    pub(crate) impl SyntaxKind { all: ALL, first_node: SourceFile, error: Error }

    /// The rowan language of Kibana KQL.
    pub(crate) enum Kuery {}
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
    use opentide_parse::TokenSet;

    #[test]
    fn every_kind_round_trips_and_token_kinds_fit_a_set() {
        for (i, kind) in ALL.iter().enumerate() {
            assert_eq!(usize::from(kind.raw().0), i);
            assert_eq!(SyntaxKind::from_raw(kind.raw()), *kind);
        }
        assert!(usize::from(TokenSet::CAPACITY) > ALL.len());
    }
}
