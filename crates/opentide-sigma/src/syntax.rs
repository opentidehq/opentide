//! The kinds of a Sigma tree and its rowan language: the tokens the lexer cuts, the kinds the
//! parser re-kinds a token as, and one node per named production of `sigma.ungram`.
//!
//! A Sigma file is YAML, so the lexer cuts YAML's tokens (indicators, scalars, trivia). The
//! parser then reads the Sigma structure off the key path: a `detection` value is a
//! [`DETECTION`](SyntaxKind::DETECTION), its entries' values [`SEARCH_IDENTIFIER`](
//! SyntaxKind::SEARCH_IDENTIFIER)s whose mapping keys are [`FIELD_KEY`](SyntaxKind::FIELD_KEY)s,
//! a `condition` scalar is a [`CONDITION`](SyntaxKind::CONDITION). The pieces of a field key
//! (`Image|endswith`) and of a condition are cut by a second lexing of the scalars the first
//! parse found in those positions (`lexer::splice`), so the tokens `FIELD_NAME`, `PIPE`,
//! `MODIFIER`, `NAME`, `AND_KW`… exist only in the final tree.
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
        // Trivia: spaces and tabs (a byte-order mark too), one line break, a `# comment`.
        WHITESPACE, NEWLINE, COMMENT,
        // `---`, `...` and a `%YAML 1.2` directive line.
        DOC_START, DOC_END, DIRECTIVE,
        // Indicators: `-` (a block sequence entry), `?` (an explicit key: refused), `:`, `,`,
        // `[`, `]`, `{`, `}`.
        DASH, QUESTION, COLON, COMMA, L_BRACK, R_BRACK, L_BRACE, R_BRACE,
        // `&anchor`, `*alias`, `!tag`.
        ANCHOR, ALIAS, TAG,
        // Scalars: a plain one (a multi-line one is one token), a closed `'…'` or `"…"`, a
        // quote with no closing one (it runs to the end of the text), a block scalar's header
        // (`|`, `>-`, `|2+`) and its body (the content lines).
        PLAIN, SQUOTED, DQUOTED, UNCLOSED_QUOTED, BLOCK_HEADER, BLOCK_BODY,
        // A plain scalar the parser re-kinds where it is a value, as PyYAML's resolver reads it.
        NULL, BOOL, INT, FLOAT, TIMESTAMP,
        // A correlation `timespan`'s `<n><unit>`.
        DURATION,
        // The pieces of a field key: `Image|endswith|windash`; and a quoted key's quote marks
        // (a condition's too).
        FIELD_NAME, PIPE, MODIFIER, QUOTE,
        // The pieces of a condition: a search identifier or a pattern with `*`, and the words
        // the parser re-kinds where its grammar reads them; Sigma 1's aggregation.
        NAME, NUMBER, AND_KW, OR_KW, NOT_KW, OF_KW, THEM_KW, ALL_KW, ANY_KW, BY_KW, NEAR_KW,
        AGG_FN, L_PAREN, R_PAREN, LT, LT_EQ, GT, GT_EQ, EQ,
        // A run of characters no condition token takes (`'`, `"`, `\`, `!`, `,`).
        COND_JUNK,
        // A character no YAML token takes (`@`, a backquote, a tab in indentation).
        ERROR_TOKEN,
        // Past the last token.
        EOF,
    ],
    nodes: [
        ERROR,
        SOURCE_FILE, DOCUMENT,
        BLOCK_MAPPING, BLOCK_SEQUENCE, FLOW_MAPPING, FLOW_SEQUENCE,
        MAPPING_ENTRY, SEQUENCE_ENTRY, KEY, SCALAR, BLOCK_SCALAR, ALIAS_REF,
        LOGSOURCE, DETECTION, SEARCH_IDENTIFIER, FIELD_KEY,
        CONDITION, OR_EXPR, AND_EXPR, NOT_EXPR, OF_EXPR, PAREN_EXPR, NAME_REF, AGGREGATION,
        CORRELATION, CORRELATION_CONDITION, FILTER,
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
    /// Call it in a `const` (an item or a `const { }` block): a node kind there fails the build
    /// instead of a run.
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
}

/// The `snake_case` name of `kind` (`FIELD_KEY` is `field_key`): what the corpus gate tags.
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

/// The rowan language of Sigma files.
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

/// The kind of each token of `sigma.ungram`.
#[macro_export]
macro_rules! T {
    [doc_start] => { $crate::SyntaxKind::DOC_START };
    [doc_end] => { $crate::SyntaxKind::DOC_END };
    [directive] => { $crate::SyntaxKind::DIRECTIVE };
    [-] => { $crate::SyntaxKind::DASH };
    [?] => { $crate::SyntaxKind::QUESTION };
    [:] => { $crate::SyntaxKind::COLON };
    [,] => { $crate::SyntaxKind::COMMA };
    ['['] => { $crate::SyntaxKind::L_BRACK };
    [']'] => { $crate::SyntaxKind::R_BRACK };
    ['{'] => { $crate::SyntaxKind::L_BRACE };
    ['}'] => { $crate::SyntaxKind::R_BRACE };
    [anchor] => { $crate::SyntaxKind::ANCHOR };
    [alias] => { $crate::SyntaxKind::ALIAS };
    [tag] => { $crate::SyntaxKind::TAG };
    [plain] => { $crate::SyntaxKind::PLAIN };
    [squoted] => { $crate::SyntaxKind::SQUOTED };
    [dquoted] => { $crate::SyntaxKind::DQUOTED };
    [unclosed_quoted] => { $crate::SyntaxKind::UNCLOSED_QUOTED };
    [block_header] => { $crate::SyntaxKind::BLOCK_HEADER };
    [block_body] => { $crate::SyntaxKind::BLOCK_BODY };
    [null] => { $crate::SyntaxKind::NULL };
    [bool] => { $crate::SyntaxKind::BOOL };
    [int] => { $crate::SyntaxKind::INT };
    [float] => { $crate::SyntaxKind::FLOAT };
    [timestamp] => { $crate::SyntaxKind::TIMESTAMP };
    [duration] => { $crate::SyntaxKind::DURATION };
    [field_name] => { $crate::SyntaxKind::FIELD_NAME };
    [|] => { $crate::SyntaxKind::PIPE };
    [modifier] => { $crate::SyntaxKind::MODIFIER };
    [quote] => { $crate::SyntaxKind::QUOTE };
    [name] => { $crate::SyntaxKind::NAME };
    [number] => { $crate::SyntaxKind::NUMBER };
    [and] => { $crate::SyntaxKind::AND_KW };
    [or] => { $crate::SyntaxKind::OR_KW };
    [not] => { $crate::SyntaxKind::NOT_KW };
    [of] => { $crate::SyntaxKind::OF_KW };
    [them] => { $crate::SyntaxKind::THEM_KW };
    [all] => { $crate::SyntaxKind::ALL_KW };
    [any] => { $crate::SyntaxKind::ANY_KW };
    [by] => { $crate::SyntaxKind::BY_KW };
    [near] => { $crate::SyntaxKind::NEAR_KW };
    [agg_fn] => { $crate::SyntaxKind::AGG_FN };
    ['('] => { $crate::SyntaxKind::L_PAREN };
    [')'] => { $crate::SyntaxKind::R_PAREN };
    [<] => { $crate::SyntaxKind::LT };
    [<=] => { $crate::SyntaxKind::LT_EQ };
    [>] => { $crate::SyntaxKind::GT };
    [>=] => { $crate::SyntaxKind::GT_EQ };
    [=] => { $crate::SyntaxKind::EQ };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_token_kind_fits_a_token_set() {
        assert!(usize::from(SyntaxKind::EOF.raw().0) < usize::from(TokenSet::CAPACITY));
        assert_eq!(
            <Lang as rowan::Language>::kind_from_raw(SyntaxKind::SOURCE_FILE.raw()),
            SyntaxKind::SOURCE_FILE
        );
        assert_eq!(NODES.first(), Some(&SyntaxKind::ERROR));
    }
}
