//! The kinds of a LEQL tree and its rowan language: the tokens the lexer cuts, the kinds the
//! parser re-kinds a word as, and one node per production of `leql.ungram`.
//!
//! The lexer reads every word as [`SyntaxKind::WORD`]; the parser re-kinds the words its
//! grammar gives a meaning where it reads them, so a key named `sort` or `in` stays a word.
//!
//! Verus: out of scope (rule 4): rowan kinds and language glue

use vstd::prelude::*;

macro_rules! leql_kinds {
    (
        tokens: [$($token:ident),* $(,)?],
        nodes: [$($node:ident),* $(,)?] $(,)?
    ) => {
        /// A token or node kind. Tokens come first (below `TokenSet::CAPACITY`).
        #[verus_verify]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(u16)]
        #[expect(
            non_camel_case_types,
            reason = "the kinds are written as rust-analyzer's are, and named by the ungram"
        )]
        pub enum SyntaxKind {
            $(
                #[doc = concat!("The token `", stringify!($token), "`.")]
                $token,
            )*
            $(
                #[doc = concat!("The node `", stringify!($node), "`.")]
                $node,
            )*
        }

        /// Every kind, in declaration order.
        const ALL: &[SyntaxKind] = &[$(SyntaxKind::$token,)* $(SyntaxKind::$node,)*];

        /// The node kinds, in declaration order.
        const NODES: &[SyntaxKind] = &[$(SyntaxKind::$node,)*];
    };
}

leql_kinds! {
    tokens: [
        WHITESPACE,
        // Lexed pieces.
        WORD, STRING, UNCLOSED_STRING, REGEX_TOKEN, UNCLOSED_REGEX, VARIABLE_TOKEN,
        UNCLOSED_VARIABLE, L_PAREN, R_PAREN, L_BRACK, R_BRACK, COMMA, COLON, SLASH,
        EQ, EQ_EQ, NEQ, NEQ_EQ, LT, LT_EQ, GT, GT_EQ, NOT_LT, NOT_LT_EQ, NOT_GT, NOT_GT_EQ, BANG,
        // Never lexed: the parser re-kinds a word.
        FROM_KW, SELECT_KW, WHERE_KW, GROUPBY_KW, CALCULATE_KW, HAVING_KW, SORT_KW, LIMIT_KW,
        TIMESLICE_KW, EVENT_TYPE_KW, AS_KW, AND_KW, OR_KW, NOT_KW, ALL_KW, IP_KW, NOCASE_KW,
        LOOSE_KW, ASC_KW, DESC_KW, FUNCTION_NAME, IN_KW, IIN_KW, CONTAINS_KW, ICONTAINS_KW,
        STARTS_WITH_KW, ISTARTS_WITH_KW, CONTAINS_ANY_KW, ICONTAINS_ANY_KW, CONTAINS_ALL_KW,
        ICONTAINS_ALL_KW, STARTS_WITH_ANY_KW, ISTARTS_WITH_ANY_KW,
        // A character no token takes.
        ERROR_TOKEN,
        // Past the last token.
        EOF,
    ],
    nodes: [
        ERROR,
        QUERY, FROM_CLAUSE, SELECT_CLAUSE, SELECT_ITEM, ALIAS, WHERE_CLAUSE, GROUPBY_CLAUSE,
        CALCULATE_CLAUSE, HAVING_CLAUSE, SORT_CLAUSE, LIMIT_CLAUSE, TIMESLICE_CLAUSE,
        OR_EXPR, AND_EXPR, NOT_EXPR, GROUP, CONDITION, PRESENCE, KEY_COMPARISON,
        KEYWORD_SEARCH, LOOSE_MODIFIER, KEY_LIST, KEY, OPERATOR, LITERAL, REGEX, VARIABLE,
        IP_CALL, NOCASE_CALL, LIST, FUNCTION_CALL,
    ],
}

/// The `snake_case` name of `kind` (`FROM_CLAUSE` is `from_clause`): what the corpus tags.
pub(crate) fn snake_case(kind: SyntaxKind) -> String {
    format!("{kind:?}").to_ascii_lowercase()
}

/// The `snake_case` names of the node kinds, the error node left out.
pub(crate) fn node_kinds() -> Vec<String> {
    NODES
        .iter()
        .filter(|&&k| k != SyntaxKind::ERROR)
        .map(|&k| snake_case(k))
        .collect()
}

opentide_parse::kind_plumbing! {
    pub impl SyntaxKind { all: ALL, first_node: ERROR, error: ERROR }

    /// The rowan language of LEQL.
    pub enum Lang {}
}

/// A node of the tree.
pub type SyntaxNode = rowan::SyntaxNode<Lang>;
/// A token of the tree.
pub type SyntaxToken = rowan::SyntaxToken<Lang>;

/// The kind of each token of `leql.ungram`.
#[macro_export]
macro_rules! T {
    [word] => { $crate::SyntaxKind::WORD };
    [string] => { $crate::SyntaxKind::STRING };
    [regex] => { $crate::SyntaxKind::REGEX_TOKEN };
    [variable] => { $crate::SyntaxKind::VARIABLE_TOKEN };
    [from] => { $crate::SyntaxKind::FROM_KW };
    [select] => { $crate::SyntaxKind::SELECT_KW };
    [where] => { $crate::SyntaxKind::WHERE_KW };
    [groupby] => { $crate::SyntaxKind::GROUPBY_KW };
    [calculate] => { $crate::SyntaxKind::CALCULATE_KW };
    [having] => { $crate::SyntaxKind::HAVING_KW };
    [sort] => { $crate::SyntaxKind::SORT_KW };
    [limit] => { $crate::SyntaxKind::LIMIT_KW };
    [timeslice] => { $crate::SyntaxKind::TIMESLICE_KW };
    [event_type] => { $crate::SyntaxKind::EVENT_TYPE_KW };
    [as] => { $crate::SyntaxKind::AS_KW };
    [and] => { $crate::SyntaxKind::AND_KW };
    [or] => { $crate::SyntaxKind::OR_KW };
    [not] => { $crate::SyntaxKind::NOT_KW };
    [all] => { $crate::SyntaxKind::ALL_KW };
    [ip] => { $crate::SyntaxKind::IP_KW };
    [nocase] => { $crate::SyntaxKind::NOCASE_KW };
    [loose] => { $crate::SyntaxKind::LOOSE_KW };
    [asc] => { $crate::SyntaxKind::ASC_KW };
    [desc] => { $crate::SyntaxKind::DESC_KW };
    [function] => { $crate::SyntaxKind::FUNCTION_NAME };
    [in] => { $crate::SyntaxKind::IN_KW };
    [iin] => { $crate::SyntaxKind::IIN_KW };
    [contains] => { $crate::SyntaxKind::CONTAINS_KW };
    [icontains] => { $crate::SyntaxKind::ICONTAINS_KW };
    [starts_with] => { $crate::SyntaxKind::STARTS_WITH_KW };
    [istarts_with] => { $crate::SyntaxKind::ISTARTS_WITH_KW };
    [contains_any] => { $crate::SyntaxKind::CONTAINS_ANY_KW };
    [icontains_any] => { $crate::SyntaxKind::ICONTAINS_ANY_KW };
    [contains_all] => { $crate::SyntaxKind::CONTAINS_ALL_KW };
    [icontains_all] => { $crate::SyntaxKind::ICONTAINS_ALL_KW };
    [starts_with_any] => { $crate::SyntaxKind::STARTS_WITH_ANY_KW };
    [istarts_with_any] => { $crate::SyntaxKind::ISTARTS_WITH_ANY_KW };
    ['('] => { $crate::SyntaxKind::L_PAREN };
    [')'] => { $crate::SyntaxKind::R_PAREN };
    ['['] => { $crate::SyntaxKind::L_BRACK };
    [']'] => { $crate::SyntaxKind::R_BRACK };
    [,] => { $crate::SyntaxKind::COMMA };
    [:] => { $crate::SyntaxKind::COLON };
    [/] => { $crate::SyntaxKind::SLASH };
    [=] => { $crate::SyntaxKind::EQ };
    [==] => { $crate::SyntaxKind::EQ_EQ };
    [!=] => { $crate::SyntaxKind::NEQ };
    [!==] => { $crate::SyntaxKind::NEQ_EQ };
    [<] => { $crate::SyntaxKind::LT };
    [<=] => { $crate::SyntaxKind::LT_EQ };
    [>] => { $crate::SyntaxKind::GT };
    [>=] => { $crate::SyntaxKind::GT_EQ };
    [!<] => { $crate::SyntaxKind::NOT_LT };
    [!<=] => { $crate::SyntaxKind::NOT_LT_EQ };
    [!>] => { $crate::SyntaxKind::NOT_GT };
    [!>=] => { $crate::SyntaxKind::NOT_GT_EQ };
    [!] => { $crate::SyntaxKind::BANG };
}
