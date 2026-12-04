//! The Exabeam Query Language's kinds and rowan language. The lexer is
//! [`crate::lexer`].

use opentide_parse::{TokenKind, TokenSet};

/// A token of the tree or a node. The grammar reads its tokens from the text
/// where it expects them (`parser.rs`); the pieces of the context-free
/// lexer (`lexer::lex`) are the tokens of the text it does not read.
/// Tokens come first, so every one fits a [`TokenSet`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u16)]
pub enum SyntaxKind {
    // Pieces.
    Whitespace,
    /// A quoted string, closed: one piece and one token.
    String,
    /// `[A-Za-z_]+`, cut after a keyword it starts with.
    Letters,
    Digits,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Pipe,
    Colon,
    Eq,
    Lt,
    Gt,
    Bang,
    Dot,
    Star,
    Minus,
    Plus,
    /// Any other character: a piece of a word.
    Other,
    /// A quote that never closes.
    ErrorToken,
    Eof,
    // Tokens only the grammar reads.
    Keyword,
    EqEq,
    LtEq,
    GtEq,
    NotEqual,
    /// A word the grammar reads where it expects one: a name, a bare value,
    /// a range bound, a number. Its node and its text say which.
    Word,
    /// Text the grammar passes over in an aggregation's arguments after the
    /// first (`COUNT(a, b)`): read as the reference checker does, not as tokens.
    Skipped,
    // Nodes.
    SourceFile,
    ForeachStatement,
    Statement,
    SelectClause,
    Column,
    Aggregate,
    FromClause,
    WhereClause,
    AsClause,
    GroupByClause,
    OrderByClause,
    LimitClause,
    Alias,
    TableName,
    Filter,
    OrExpression,
    AndExpression,
    NotExpression,
    Group,
    FieldTerm,
    ContextTerm,
    ContextTable,
    Call,
    FreeText,
    List,
    Range,
    FieldName,
    Error,
}

use SyntaxKind as K;

/// Every kind, in discriminant order: `from_raw` indexes it.
const ALL: [SyntaxKind; 59] = [
    K::Whitespace,
    K::String,
    K::Letters,
    K::Digits,
    K::LParen,
    K::RParen,
    K::LBracket,
    K::RBracket,
    K::LBrace,
    K::RBrace,
    K::Comma,
    K::Pipe,
    K::Colon,
    K::Eq,
    K::Lt,
    K::Gt,
    K::Bang,
    K::Dot,
    K::Star,
    K::Minus,
    K::Plus,
    K::Other,
    K::ErrorToken,
    K::Eof,
    K::Keyword,
    K::EqEq,
    K::LtEq,
    K::GtEq,
    K::NotEqual,
    K::Word,
    K::Skipped,
    K::SourceFile,
    K::ForeachStatement,
    K::Statement,
    K::SelectClause,
    K::Column,
    K::Aggregate,
    K::FromClause,
    K::WhereClause,
    K::AsClause,
    K::GroupByClause,
    K::OrderByClause,
    K::LimitClause,
    K::Alias,
    K::TableName,
    K::Filter,
    K::OrExpression,
    K::AndExpression,
    K::NotExpression,
    K::Group,
    K::FieldTerm,
    K::ContextTerm,
    K::ContextTable,
    K::Call,
    K::FreeText,
    K::List,
    K::Range,
    K::FieldName,
    K::Error,
];

impl SyntaxKind {
    /// The raw rowan kind.
    pub(crate) const fn raw(self) -> rowan::SyntaxKind {
        rowan::SyntaxKind(self as u16)
    }

    /// A set of piece kinds.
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

    /// The name of the kind: the tree-sitter rule's name for the ones the
    /// grammar has, which the corpus fixtures (`prod:<rule>`) name.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            K::Whitespace => "whitespace",
            K::String => "string",
            K::Letters => "letters",
            K::Digits => "digits",
            K::LParen => "(",
            K::RParen => ")",
            K::LBracket => "[",
            K::RBracket => "]",
            K::LBrace => "{",
            K::RBrace => "}",
            K::Comma => ",",
            K::Pipe => "|",
            K::Colon => ":",
            K::Eq => "=",
            K::Lt => "<",
            K::Gt => ">",
            K::Bang => "!",
            K::Dot => ".",
            K::Star => "*",
            K::Minus => "-",
            K::Plus => "+",
            K::Other => "other",
            K::ErrorToken => "error_token",
            K::Eof => "end of input",
            K::Keyword => "keyword",
            K::EqEq => "==",
            K::LtEq => "<=",
            K::GtEq => ">=",
            K::NotEqual => "not_equal",
            K::Word => "word",
            K::Skipped => "skipped",
            K::SourceFile => "source_file",
            K::ForeachStatement => "foreach_statement",
            K::Statement => "statement",
            K::SelectClause => "select_clause",
            K::Column => "column",
            K::Aggregate => "aggregate",
            K::FromClause => "from_clause",
            K::WhereClause => "where_clause",
            K::AsClause => "as_clause",
            K::GroupByClause => "group_by_clause",
            K::OrderByClause => "order_by_clause",
            K::LimitClause => "limit_clause",
            K::Alias => "alias",
            K::TableName => "table_name",
            K::Filter => "filter",
            K::OrExpression => "or_expression",
            K::AndExpression => "and_expression",
            K::NotExpression => "not_expression",
            K::Group => "group",
            K::FieldTerm => "field_term",
            K::ContextTerm => "context_term",
            K::ContextTable => "context_table",
            K::Call => "call",
            K::FreeText => "free_text",
            K::List => "list",
            K::Range => "range",
            K::FieldName => "field_name",
            K::Error => "ERROR",
        }
    }
}

/// The node kinds by the names the typed AST (`exabeam.ungram`, `cargo xtask
/// codegen`) gives them: the UPPER_SNAKE of each node's.
impl SyntaxKind {
    pub const SOURCE_FILE: Self = K::SourceFile;
    pub const FOREACH_STATEMENT: Self = K::ForeachStatement;
    pub const STATEMENT: Self = K::Statement;
    pub const SELECT_CLAUSE: Self = K::SelectClause;
    pub const COLUMN: Self = K::Column;
    pub const AGGREGATE: Self = K::Aggregate;
    pub const FROM_CLAUSE: Self = K::FromClause;
    pub const WHERE_CLAUSE: Self = K::WhereClause;
    pub const AS_CLAUSE: Self = K::AsClause;
    pub const GROUP_BY_CLAUSE: Self = K::GroupByClause;
    pub const ORDER_BY_CLAUSE: Self = K::OrderByClause;
    pub const LIMIT_CLAUSE: Self = K::LimitClause;
    pub const ALIAS: Self = K::Alias;
    pub const TABLE_NAME: Self = K::TableName;
    pub const FILTER: Self = K::Filter;
    pub const OR_EXPRESSION: Self = K::OrExpression;
    pub const AND_EXPRESSION: Self = K::AndExpression;
    pub const NOT_EXPRESSION: Self = K::NotExpression;
    pub const GROUP: Self = K::Group;
    pub const FIELD_TERM: Self = K::FieldTerm;
    pub const CONTEXT_TERM: Self = K::ContextTerm;
    pub const CONTEXT_TABLE: Self = K::ContextTable;
    pub const CALL: Self = K::Call;
    pub const FREE_TEXT: Self = K::FreeText;
    pub const LIST: Self = K::List;
    pub const RANGE: Self = K::Range;
    pub const FIELD_NAME: Self = K::FieldName;
}

/// The kind of each token of `exabeam.ungram` (the typed AST's `T!`).
#[macro_export]
#[doc(hidden)]
macro_rules! T {
    [keyword] => { $crate::SyntaxKind::Keyword };
    [word] => { $crate::SyntaxKind::Word };
    [string] => { $crate::SyntaxKind::String };
    [skipped] => { $crate::SyntaxKind::Skipped };
    ['('] => { $crate::SyntaxKind::LParen };
    [')'] => { $crate::SyntaxKind::RParen };
    ['['] => { $crate::SyntaxKind::LBracket };
    [']'] => { $crate::SyntaxKind::RBracket };
    ['{'] => { $crate::SyntaxKind::LBrace };
    ['}'] => { $crate::SyntaxKind::RBrace };
    [,] => { $crate::SyntaxKind::Comma };
    [|] => { $crate::SyntaxKind::Pipe };
    [.] => { $crate::SyntaxKind::Dot };
    [*] => { $crate::SyntaxKind::Star };
    [:] => { $crate::SyntaxKind::Colon };
    [=] => { $crate::SyntaxKind::Eq };
    [==] => { $crate::SyntaxKind::EqEq };
    [!=] => { $crate::SyntaxKind::NotEqual };
    [<] => { $crate::SyntaxKind::Lt };
    [>] => { $crate::SyntaxKind::Gt };
    [<=] => { $crate::SyntaxKind::LtEq };
    [>=] => { $crate::SyntaxKind::GtEq };
}

/// The rowan language of Exabeam queries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Exabeam {}

impl rowan::Language for Exabeam {
    type Kind = SyntaxKind;
    fn kind_from_raw(raw: rowan::SyntaxKind) -> SyntaxKind {
        SyntaxKind::from_raw(raw)
    }
    fn kind_to_raw(kind: SyntaxKind) -> rowan::SyntaxKind {
        kind.raw()
    }
}

/// A node of the tree.
pub type SyntaxNode = rowan::SyntaxNode<Exabeam>;
/// A token of the tree.
pub type SyntaxToken = rowan::SyntaxToken<Exabeam>;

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
    fn every_kind_round_trips_and_pieces_fit_a_set() {
        for (i, kind) in ALL.iter().enumerate() {
            assert_eq!(usize::from(kind.raw().0), i);
            assert_eq!(SyntaxKind::from_raw(kind.raw()), *kind);
        }
        assert!(usize::from(TokenSet::CAPACITY) > ALL.len());
    }
}
