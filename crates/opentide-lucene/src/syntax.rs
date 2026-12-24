//! The Lucene classic query syntax's kinds and rowan language.

opentide_parse::kinds! {
    /// A token or node of the Lucene tree. The names follow the tree-sitter
    /// grammar this replaces (`grammars/tree-sitter-opentide-lucene`), so the
    /// analysis reads the same shapes. Token kinds come first, so every one fits
    /// a [`TokenSet`](opentide_parse::TokenSet).
    pub enum SyntaxKind {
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

    /// Every kind, in declaration order.
    const ALL;
}

opentide_parse::kind_plumbing! {
    pub(crate) impl SyntaxKind { all: ALL, first_node: SourceFile, error: Error }

    /// The rowan language of Lucene.
    pub enum Lucene {}
}

/// A node of the tree.
pub type SyntaxNode = rowan::SyntaxNode<Lucene>;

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
