//! Falco's kinds and rowan language.
//!
//! The kinds are the names of `grammars/tree-sitter-opentide-falco`'s rules, so
//! the corpus fixtures (`prod:<rule>`) keep naming what they exercise.

opentide_parse::kinds! {
    /// A token or node of the Falco tree. Token kinds come first, so every one
    /// fits a [`TokenSet`](opentide_parse::TokenSet).
    pub enum SyntaxKind {
        // Tokens.
        Whitespace,
        QuotedString,
        /// `proc.name`: letters, digits and `_`, with at least one `.`.
        FieldName,
        /// A name without a `.`: a macro, a list, or a word of a bare string.
        Identifier,
        /// `tolower(`, `val(`: the name and its `(`.
        TransformerName,
        Number,
        LParen,
        RParen,
        LBracket,
        RBracket,
        Comma,
        Eq,
        /// Any other character: a piece of a bare string or an operator.
        Other,
        AndKw,
        OrKw,
        NotKw,
        /// A quote that never closes.
        ErrorToken,
        Eof,
        // Nodes.
        SourceFile,
        AppendFragment,
        OrExpression,
        AndExpression,
        NotExpression,
        ParenthesizedExpression,
        MacroReference,
        Comparison,
        Field,
        FieldArgument,
        ArgumentValue,
        FieldTransformer,
        ValueTransformer,
        TransformerList,
        UnaryOperator,
        ComparisonOperator,
        ListOperator,
        OperatorModifier,
        ValueList,
        ListReference,
        BareString,
        Error,
    }

    /// Every kind, in declaration order.
    const ALL;
}

use SyntaxKind as K;

impl SyntaxKind {
    /// The name of the kind: the tree-sitter rule's name for the ones the
    /// grammar had, which the corpus gate reads.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            K::Whitespace => "whitespace",
            K::QuotedString => "quoted_string",
            K::FieldName => "field_name",
            K::Identifier => "identifier",
            K::TransformerName => "transformer_name",
            K::Number => "number",
            K::LParen => "(",
            K::RParen => ")",
            K::LBracket => "[",
            K::RBracket => "]",
            K::Comma => ",",
            K::Eq => "=",
            K::Other => "other",
            K::AndKw => "and",
            K::OrKw => "or",
            K::NotKw => "not",
            K::ErrorToken => "error_token",
            K::Eof => "end of input",
            K::SourceFile => "source_file",
            K::AppendFragment => "append_fragment",
            K::OrExpression => "or_expression",
            K::AndExpression => "and_expression",
            K::NotExpression => "not_expression",
            K::ParenthesizedExpression => "parenthesized_expression",
            K::MacroReference => "macro_reference",
            K::Comparison => "comparison",
            K::Field => "field",
            K::FieldArgument => "field_argument",
            K::ArgumentValue => "argument_value",
            K::FieldTransformer => "field_transformer",
            K::ValueTransformer => "value_transformer",
            K::TransformerList => "transformer_list",
            K::UnaryOperator => "unary_operator",
            K::ComparisonOperator => "comparison_operator",
            K::ListOperator => "list_operator",
            K::OperatorModifier => "operator_modifier",
            K::ValueList => "value_list",
            K::ListReference => "list_reference",
            K::BareString => "bare_string",
            K::Error => "ERROR",
        }
    }
}

opentide_parse::kind_plumbing! {
    pub(crate) impl SyntaxKind { all: ALL, first_node: SourceFile, error: Error }

    /// The rowan language of Falco conditions.
    pub enum Falco {}
}

/// The node kinds by the names the typed AST (`falco.ungram`, `cargo xtask
/// codegen`) gives them: the UPPER_SNAKE of each node's.
impl SyntaxKind {
    pub const SOURCE_FILE: Self = K::SourceFile;
    pub const APPEND_FRAGMENT: Self = K::AppendFragment;
    pub const OR_EXPRESSION: Self = K::OrExpression;
    pub const AND_EXPRESSION: Self = K::AndExpression;
    pub const NOT_EXPRESSION: Self = K::NotExpression;
    pub const PARENTHESIZED_EXPRESSION: Self = K::ParenthesizedExpression;
    pub const MACRO_REFERENCE: Self = K::MacroReference;
    pub const COMPARISON: Self = K::Comparison;
    pub const FIELD: Self = K::Field;
    pub const FIELD_ARGUMENT: Self = K::FieldArgument;
    pub const ARGUMENT_VALUE: Self = K::ArgumentValue;
    pub const FIELD_TRANSFORMER: Self = K::FieldTransformer;
    pub const VALUE_TRANSFORMER: Self = K::ValueTransformer;
    pub const TRANSFORMER_LIST: Self = K::TransformerList;
    pub const UNARY_OPERATOR: Self = K::UnaryOperator;
    pub const COMPARISON_OPERATOR: Self = K::ComparisonOperator;
    pub const LIST_OPERATOR: Self = K::ListOperator;
    pub const OPERATOR_MODIFIER: Self = K::OperatorModifier;
    pub const VALUE_LIST: Self = K::ValueList;
    pub const LIST_REFERENCE: Self = K::ListReference;
    pub const BARE_STRING: Self = K::BareString;
}

/// The kind of each token of `falco.ungram` (the typed AST's `T!`).
#[macro_export]
#[doc(hidden)]
macro_rules! T {
    [identifier] => { $crate::SyntaxKind::Identifier };
    [field_name] => { $crate::SyntaxKind::FieldName };
    [transformer_name] => { $crate::SyntaxKind::TransformerName };
    [number] => { $crate::SyntaxKind::Number };
    [quoted_string] => { $crate::SyntaxKind::QuotedString };
    [other] => { $crate::SyntaxKind::Other };
    ['('] => { $crate::SyntaxKind::LParen };
    [')'] => { $crate::SyntaxKind::RParen };
    ['['] => { $crate::SyntaxKind::LBracket };
    [']'] => { $crate::SyntaxKind::RBracket };
    [,] => { $crate::SyntaxKind::Comma };
    [=] => { $crate::SyntaxKind::Eq };
    [and] => { $crate::SyntaxKind::AndKw };
    [or] => { $crate::SyntaxKind::OrKw };
    [not] => { $crate::SyntaxKind::NotKw };
}

/// A node of the tree.
pub type SyntaxNode = rowan::SyntaxNode<Falco>;
/// A token of the tree.
pub type SyntaxToken = rowan::SyntaxToken<Falco>;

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
