//! The kinds of an S1QL tree and its rowan language: the tokens the lexer cuts, the kinds the
//! parser re-kinds a token as, and one node per named production of `s1ql.ungram`.
//!
//! The lexer cuts a run of name characters as one [`SyntaxKind::IDENT`], or, when the run is
//! exactly a keyword (in any case), as the keyword's kind; the pairs of an operator and its
//! `:matchcase` or `:anycase` modifier are one token. The parser re-kinds `any` and `all` where
//! `(` touches them.
//!
//! Verus: out of scope (rule 4): rowan kinds and language glue

use opentide_parse::{TokenKind, TokenSet};

macro_rules! kinds {
    (
        tokens: [$($token:ident),* $(,)?],
        nodes: [$($node:ident),* $(,)?] $(,)?
    ) => {
        /// A token or node kind. Tokens come first (below `TokenSet::CAPACITY`).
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

kinds! {
    tokens: [
        // Trivia: spaces, tabs, line breaks (and a byte-order mark); `//` to the end of the line.
        WHITESPACE, COMMENT,
        // A run of name characters that is no keyword: a field path, a function name.
        IDENT,
        // Digits with `_` separators and an optional fraction; a digit-led run that is not one.
        NUMBER, BAD_NUMBER,
        // `'…'` and `"…"`; `r'…'` and `r"…"`; `"""…"""`; `$"…"`.
        STRING, RAW_STRING, TRIPLE_STRING, REGEX_STRING,
        // `#hash`.
        SHORTCUT,
        // `` `name` ``, or a backtick that closes nowhere.
        BACKTICK_NAME,
        // The keywords, in any case; a word operator with its modifier is one token.
        AND_KW, OR_KW, NOT_KW, IN_KW, CONTAINS_KW, MATCHES_KW, STARTS_WITH_KW, ENDS_WITH_KW,
        TRUE_KW, FALSE_KW, NULL_KW,
        // Never lexed: the parser re-kinds `any` and `all` where `(` touches them.
        ANY_KW, ALL_KW,
        // `ContainsCIS`, `StartsWithCIS`, `EndsWithCIS`, `RegExp`, `In Contains`, `In AnyCase`.
        LEGACY_OPERATOR,
        // A keyword and a modifier it does not take (`matches:anycase`).
        BAD_MODIFIER,
        // Symbol operators.
        EQ, EQ_EQ, EQ_ANYCASE, BANG_EQ, LT, LT_EQ, GT, GT_EQ, PLUS, MINUS, STAR, SLASH, PERCENT,
        BANG, AMP_AMP, PIPE_PIPE, QUESTION, COLON,
        // A single `|`, and `->`: neither is part of a rule body.
        PIPE, ARROW,
        // Punctuation.
        L_PAREN, R_PAREN, L_BRACK, R_BRACK, COMMA,
        // A character no token takes, a quote that never closes, a backslash at the end.
        ERROR_TOKEN,
        // Past the last token.
        EOF,
    ],
    nodes: [
        ERROR,
        QUERY, TERNARY_EXPR, OR_EXPR, AND_EXPR, COMPARISON, ADD_EXPR, MUL_EXPR, PREFIX_EXPR,
        PAREN_EXPR, FIELD_SET, CALL, ALL_FIELDS, SHORTCUT_FIELD, REGEX_SHORTHAND,
        FIELD, ACCESSOR, ARG_LIST, LIST, LITERAL,
    ],
}

impl SyntaxKind {
    /// The raw rowan kind.
    #[must_use]
    pub const fn raw(self) -> rowan::SyntaxKind {
        rowan::SyntaxKind(self as u16)
    }

    /// The kind of a raw rowan kind (`ERROR` for one that is none of ours).
    #[must_use]
    pub fn from_raw(raw: rowan::SyntaxKind) -> Self {
        ALL.get(usize::from(raw.0)).copied().unwrap_or(Self::ERROR)
    }

    /// A set of token kinds.
    ///
    /// Call it in a `const` (an item or a `const { }` block): a node kind
    /// there fails the build instead of a run.
    #[must_use]
    pub const fn set(kinds: &[Self]) -> TokenSet {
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

    /// Whether this is a trivia kind: whitespace and comments.
    #[must_use]
    pub const fn is_trivia(self) -> bool {
        matches!(self, Self::WHITESPACE | Self::COMMENT)
    }

    /// Whether this is a word operator (`contains`, `matches`, `starts_with`, `ends_with`, `in`),
    /// with or without a modifier.
    #[must_use]
    pub const fn is_word_operator(self) -> bool {
        matches!(
            self,
            Self::IN_KW
                | Self::CONTAINS_KW
                | Self::MATCHES_KW
                | Self::STARTS_WITH_KW
                | Self::ENDS_WITH_KW
        )
    }
}

/// The `snake_case` name of `kind` (`FIELD_SET` is `field_set`): what the corpus gate tags.
pub(crate) fn snake_case(kind: SyntaxKind) -> String {
    format!("{kind:?}").to_ascii_lowercase()
}

/// The `snake_case` names of the node kinds, the error node left out: the productions the
/// corpus gate asks a fixture of.
pub(crate) fn node_kinds() -> Vec<String> {
    NODES
        .iter()
        .filter(|&&k| k != SyntaxKind::ERROR)
        .map(|&k| snake_case(k))
        .collect()
}

/// The rowan language of S1QL.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Lang {}

impl rowan::Language for Lang {
    type Kind = SyntaxKind;
    fn kind_from_raw(raw: rowan::SyntaxKind) -> SyntaxKind {
        SyntaxKind::from_raw(raw)
    }
    fn kind_to_raw(kind: SyntaxKind) -> rowan::SyntaxKind {
        kind.raw()
    }
}

/// A node of the tree.
pub type SyntaxNode = rowan::SyntaxNode<Lang>;
/// A token of the tree.
pub type SyntaxToken = rowan::SyntaxToken<Lang>;

/// The kind of each token of `s1ql.ungram`.
#[macro_export]
macro_rules! T {
    [ident] => { $crate::SyntaxKind::IDENT };
    [number] => { $crate::SyntaxKind::NUMBER };
    [string] => { $crate::SyntaxKind::STRING };
    [raw_string] => { $crate::SyntaxKind::RAW_STRING };
    [triple_string] => { $crate::SyntaxKind::TRIPLE_STRING };
    [regex_string] => { $crate::SyntaxKind::REGEX_STRING };
    [shortcut] => { $crate::SyntaxKind::SHORTCUT };
    [backtick] => { $crate::SyntaxKind::BACKTICK_NAME };
    [and] => { $crate::SyntaxKind::AND_KW };
    [or] => { $crate::SyntaxKind::OR_KW };
    [not] => { $crate::SyntaxKind::NOT_KW };
    [in] => { $crate::SyntaxKind::IN_KW };
    [contains] => { $crate::SyntaxKind::CONTAINS_KW };
    [matches] => { $crate::SyntaxKind::MATCHES_KW };
    [starts_with] => { $crate::SyntaxKind::STARTS_WITH_KW };
    [ends_with] => { $crate::SyntaxKind::ENDS_WITH_KW };
    [true] => { $crate::SyntaxKind::TRUE_KW };
    [false] => { $crate::SyntaxKind::FALSE_KW };
    [null] => { $crate::SyntaxKind::NULL_KW };
    [any] => { $crate::SyntaxKind::ANY_KW };
    [all] => { $crate::SyntaxKind::ALL_KW };
    [legacy_operator] => { $crate::SyntaxKind::LEGACY_OPERATOR };
    [bad_modifier] => { $crate::SyntaxKind::BAD_MODIFIER };
    [=] => { $crate::SyntaxKind::EQ };
    [==] => { $crate::SyntaxKind::EQ_EQ };
    [eq_anycase] => { $crate::SyntaxKind::EQ_ANYCASE };
    [!=] => { $crate::SyntaxKind::BANG_EQ };
    [<] => { $crate::SyntaxKind::LT };
    [<=] => { $crate::SyntaxKind::LT_EQ };
    [>] => { $crate::SyntaxKind::GT };
    [>=] => { $crate::SyntaxKind::GT_EQ };
    [+] => { $crate::SyntaxKind::PLUS };
    [-] => { $crate::SyntaxKind::MINUS };
    [*] => { $crate::SyntaxKind::STAR };
    [/] => { $crate::SyntaxKind::SLASH };
    [%] => { $crate::SyntaxKind::PERCENT };
    [!] => { $crate::SyntaxKind::BANG };
    [&&] => { $crate::SyntaxKind::AMP_AMP };
    [||] => { $crate::SyntaxKind::PIPE_PIPE };
    [?] => { $crate::SyntaxKind::QUESTION };
    [:] => { $crate::SyntaxKind::COLON };
    [,] => { $crate::SyntaxKind::COMMA };
    ['('] => { $crate::SyntaxKind::L_PAREN };
    [')'] => { $crate::SyntaxKind::R_PAREN };
    ['['] => { $crate::SyntaxKind::L_BRACK };
    [']'] => { $crate::SyntaxKind::R_BRACK };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_token_kind_fits_a_token_set() {
        assert!(usize::from(SyntaxKind::EOF.raw().0) < usize::from(TokenSet::CAPACITY));
        assert_eq!(
            <Lang as rowan::Language>::kind_from_raw(SyntaxKind::QUERY.raw()),
            SyntaxKind::QUERY
        );
        assert_eq!(NODES.first(), Some(&SyntaxKind::ERROR));
    }

    #[test]
    fn a_raw_kind_past_the_last_is_an_error_node() {
        assert_eq!(
            SyntaxKind::from_raw(rowan::SyntaxKind(u16::MAX)),
            SyntaxKind::ERROR
        );
    }

    #[test]
    fn node_kinds_are_snake_case_and_leave_the_error_node_out() {
        let names = node_kinds();
        assert!(names.contains(&"field_set".to_owned()));
        assert!(!names.contains(&"error".to_owned()));
        assert_eq!(snake_case(SyntaxKind::TERNARY_EXPR), "ternary_expr");
    }

    #[test]
    fn word_operators_and_trivia_are_told_apart() {
        assert!(SyntaxKind::IN_KW.is_word_operator());
        assert!(SyntaxKind::ENDS_WITH_KW.is_word_operator());
        assert!(!SyntaxKind::AND_KW.is_word_operator());
        assert!(!SyntaxKind::LEGACY_OPERATOR.is_word_operator());
        assert!(SyntaxKind::COMMENT.is_trivia());
        assert!(!SyntaxKind::IDENT.is_trivia());
    }
}
