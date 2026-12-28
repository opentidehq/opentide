//! KQL's grammar, as the specification the parser is proved equal to: each rule
//! is a reader, from where it starts to where it ends (`None` when the tokens
//! there are not one). It restates `kql.ungram` with its precedence written out
//! and with the words Kusto keeps for itself. It is compared with Microsoft's
//! parser through the engine that is proved to read it, query by query
//! (`scripts/engine/oracles/short.py`): what differs on purpose is in
//! `crates/testdata/oracles/exceptions.toml`.
//!
//! It is read by a proof run alone. The rules read significant tokens: `tokens`
//! of the source's `lexemes_of`. A rule goes on after another only where that
//! one read a token, which the guards `ahead` say to Verus, so that the rules
//! terminate. They refuse nothing: no rule guarded so is ever empty.
//!
//! The rules of the operators are in a file per group, under `grammar/`, and
//! each is recursive with the expressions: a condition is an expression, and
//! `toscalar` holds a table. So each rule's measure is the tokens left, and a
//! rank at one position.

mod graph;
mod rows;
mod shapes;
mod shared;
mod sources;

pub use graph::*;
pub use rows::*;
pub use shapes::*;
pub use shared::*;
pub use sources::*;

use crate::parser::expr::{ADDITIVE, AND, MULTIPLICATIVE, OR};
use crate::parser::reserved::Place;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Lexeme, Tok, tokens_in, touching};
use vstd::prelude::*;

verus! {

// ---- Tokens
/// Whether token `i` is a `kind`: past the last, none is.
pub open spec fn on(t: Seq<Tok>, i: int, kind: K) -> bool {
    0 <= i < t.len() && t[i].kind.0 == kind.code()
}

/// The text of token `i`, empty past the last.
pub open spec fn text(t: Seq<Tok>, i: int) -> Seq<char> {
    if 0 <= i < t.len() {
        t[i].text
    } else {
        Seq::empty()
    }
}

/// Whether a rule from `i` to `end` read a token.
pub open spec fn ahead(t: Seq<Tok>, i: int, end: int) -> bool {
    0 <= i < end <= t.len()
}

/// The kinds no rule sees: white space, comments, and the end's own kind.
pub open spec fn unread() -> ISet<u16> {
    ISet::new(|k: u16| k == K::WHITESPACE.code() || k == K::COMMENT.code() || k == K::EOF.code())
}

/// The tokens a parse of `source`, cut into `lexemes`, reads.
pub open spec fn tokens(source: Seq<char>, lexemes: Seq<Lexeme>) -> Seq<Tok> {
    tokens_in(source, lexemes, unread())
}

/// How many tokens are left at `i`.
pub open spec fn left(t: Seq<Tok>, i: int) -> nat {
    if 0 <= i <= t.len() {
        (t.len() - i) as nat
    } else {
        0
    }
}

/// A rule that ended at `end`, then a `kind`.
pub open spec fn then(t: Seq<Tok>, end: Option<int>, kind: K) -> Option<int> {
    match end {
        Some(e) => if on(t, e, kind) {
            Some(e + 1)
        } else {
            None
        },
        None => None,
    }
}

// ---- Words and names
/// Whether `k` is the kind of a name, a keyword or an operator that is a word.
pub open spec fn wordy(k: u16) -> bool {
    k == K::IDENT.code() || k == K::BOOLEAN.code() || k == K::NULL_KW.code() || k
        == K::CMP_OP.code() || k == K::SET_OP.code() || k == K::BETWEEN_OP.code()
        || K::LET_KW.code() <= k <= K::REGEX_KW.code()
}

/// Whether `text` has only the characters of a name: no `mv-expand`, no `!has`.
pub open spec fn plain(text: Seq<char>) -> bool {
    forall|i: int|
        0 <= i < text.len() ==> {
            let c = #[trigger] text[i];
            'a' <= c <= 'z' || 'A' <= c <= 'Z' || '0' <= c <= '9' || c == '_'
        }
}

/// Whether token `i` is a word that can be a name: `has` is a column where no
/// operator can come.
pub open spec fn name(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) || 0 <= i < t.len() && wordy(t[i].kind.0) && plain(t[i].text)
}

/// The same, or a bracketed name (`['a b']`), however the lexer cut it: one
/// `QUOTED_IDENT`, or three tokens.
pub open spec fn any_name(t: Seq<Tok>, i: int) -> bool {
    name(t, i) || on(t, i, K::QUOTED_IDENT) || open_name(t, i)
}

/// Whether a bracketed name is at `i` as three tokens: how the lexer cuts one
/// after a value or a dot, where a `[` is an index, and in `dynamic(...)`.
pub open spec fn open_name(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::L_BRACKET) && on(t, i + 1, K::STRING) && on(t, i + 2, K::R_BRACKET) && one_line(
        text(t, i + 1),
    )
}

/// Whether the string `text` keeps to one line where it has to: Kusto closes a
/// `"` or `'` string at a line break, so none is in a name.
pub open spec fn one_line(text: Seq<char>) -> bool {
    !(text.len() > 0 && (text[0] == '"' || text[0] == '\'') && (text.contains('\r')
        || text.contains('\n')))
}

/// The token after the name at `i`: three tokens on for one the lexer cut in
/// three, else one.
pub open spec fn past_name(t: Seq<Tok>, i: int) -> int {
    if open_name(t, i) {
        i + 3
    } else {
        i + 1
    }
}

/// What the name at `i` is written with: a bracketed one in three tokens, its
/// string.
pub open spec fn name_text(t: Seq<Tok>, i: int) -> Seq<char> {
    if open_name(t, i) {
        text(t, i + 1)
    } else {
        text(t, i)
    }
}

/// The words Kusto keeps in an expression: `reserved::IN_EXPRESSIONS`.
pub uninterp spec fn kept(word: Seq<char>) -> bool;

/// Those of them that open a call: `reserved::CALLED`.
pub uninterp spec fn kept_but_called(word: Seq<char>) -> bool;

/// Those of them that a declaration may name: `reserved::DECLARED`.
pub uninterp spec fn kept_but_declared(word: Seq<char>) -> bool;

/// The scalar types: `reserved::TYPES`, and `FIND_TYPES` where `find`.
pub uninterp spec fn listed_type(word: Seq<char>, find: bool) -> bool;

/// Whether `word` names a scalar type: the empty text names none.
pub open spec fn scalar_type(word: Seq<char>, find: bool) -> bool {
    word.len() > 0 && listed_type(word, find)
}

/// An operator's own option name.
pub open spec fn option_word(word: Seq<char>) -> bool {
    word == "kind"@ || word == "with_source"@ || word == "withsource"@
}

/// Whether `word` is no bare name at `place`.
pub open spec fn refused(place: Place, word: Seq<char>) -> bool {
    match place {
        Place::Read => kept(word),
        Place::Listed => kept(word) || option_word(word),
        Place::Declared => option_word(word) || kept(word) && !kept_but_declared(word),
        Place::Called => kept(word) || option_word(word) || word == "bool"@ || word == "guid"@,
    }
}

/// Whether `word` is no name of a function that is called.
pub open spec fn uncallable(word: Seq<char>) -> bool {
    option_word(word) || kept(word) && !kept_but_called(word)
}

/// Whether token `i` is a word that Kusto refuses as a name at `place`.
pub open spec fn reserved(t: Seq<Tok>, i: int, place: Place) -> bool {
    name(t, i) && (on(t, i, K::BOOLEAN) || refused(place, text(t, i)))
}

/// Whether token `i` is a name at `place`, bracketed or not.
pub open spec fn named(t: Seq<Tok>, i: int, place: Place) -> bool {
    any_name(t, i) && !reserved(t, i, place)
}

// ---- Tables
/// Whether the source at `i` is an expression, which Kusto reads as a query
/// (`2 * 3`, `"x"`, `T + 1`, `f(1).a`): a literal or a sign starts one; a name,
/// a call or a group is one when an operator, a `.` or a test follows it; a
/// word that starts a table never is.
pub open spec fn scalar_source(t: Seq<Tok>, i: int) -> bool {
    if on(t, i, K::STRING) || on(t, i, K::NUMBER) || on(t, i, K::TIMESPAN) || on(
        t,
        i,
        K::TYPED_LITERAL,
    ) || on(t, i, K::BOOLEAN) || on(t, i, K::NULL_KW) || on(t, i, K::MINUS) || on(t, i, K::PLUS) {
        true
    } else if on(t, i, K::DYNAMIC_KW) || on(t, i, K::TOSCALAR_KW) {
        on(t, i + 1, K::L_PAREN)
    } else if table_word(t, i) || on(t, i, K::RANGE_KW) {
        false
    } else if any_name(t, i) {
        let named = past_name(t, i);
        let after = if on(t, named, K::L_PAREN) {
            after_group(t, named)
        } else {
            named
        };
        goes_on(t, after) && (after == named || !on(t, after, K::DOT))
    } else {
        on(t, i, K::L_PAREN) && goes_on(t, after_group(t, i))
    }
}

/// Whether the `range` at `i` starts a table: alone, or before what ends a
/// source, it is a name (`range | take 1`), and `range on` is one unless a
/// `from` follows.
pub open spec fn range_starts(t: Seq<Tok>, i: int) -> bool {
    i + 1 < t.len() && !(on(t, i + 1, K::L_PAREN) || on(t, i + 1, K::PIPE) || on(
        t,
        i + 1,
        K::SEMICOLON,
    ) || on(t, i + 1, K::R_PAREN) || on(t, i + 1, K::R_BRACE) || on(t, i + 1, K::WHERE_KW)) && (!on(
        t,
        i + 1,
        K::ON_KW,
    ) || on(t, i + 2, K::FROM_KW))
}

/// The table a pipeline starts with, and what a `join` reads on its right: a
/// scalar, a group, a source operator, a call or a name. `materialize` is an
/// error there, and a `join` takes no operator.
#[verifier::opaque]
pub open spec fn source(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    if scalar_source(t, i) {
        expr(t, i)
    } else if on(t, i, K::L_PAREN) {
        then(t, table(t, i + 1), K::R_PAREN)
    } else if on(t, i, K::PRINT_KW) {
        print_(t, i)
    } else if on(t, i, K::UNION_KW) {
        union_(t, i)
    } else if on(t, i, K::DATATABLE_KW) {
        datatable_(t, i)
    } else if on(t, i, K::EXTERNALDATA_KW) || on(t, i, K::EXTERNAL_DATA_KW) {
        externaldata_(t, i)
    } else if on(t, i, K::RANGE_KW) && range_starts(t, i) {
        range_(t, i)
    } else if on(t, i, K::MATERIALIZE_KW) {
        None
    } else if on(t, i, K::FIND_KW) {
        find_(t, i)
    } else if on(t, i, K::SEARCH_KW) {
        search_(t, i)
    } else if any_name(t, i) && on(t, past_name(t, i), K::L_PAREN) {
        qualified_table(t, i, false)
    } else {
        table_name(t, i, !on(t, i + 1, K::ON_KW))
    }
}

/// One operator of a pipeline, after its `|`.
#[verifier::opaque]
pub open spec fn stage(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 29nat,
{
    if on(t, i, K::UNION_KW) {
        union_(t, i)
    } else if on(t, i, K::RANGE_KW) {
        range_(t, i)
    } else if on(t, i, K::WHERE_KW) || on(t, i, K::FILTER_KW) {
        where_(t, i)
    } else if on(t, i, K::PROJECT_KW) {
        project_(t, i)
    } else if on(t, i, K::PROJECT_AWAY_KW) || on(t, i, K::PROJECT_KEEP_KW) {
        project_away_(t, i)
    } else if on(t, i, K::PROJECT_REORDER_KW) {
        project_reorder_(t, i)
    } else if on(t, i, K::PROJECT_RENAME_KW) {
        project_rename_(t, i)
    } else if on(t, i, K::EXTEND_KW) {
        extend_(t, i)
    } else if on(t, i, K::SUMMARIZE_KW) {
        summarize_(t, i)
    } else if on(t, i, K::JOIN_KW) || on(t, i, K::LOOKUP_KW) {
        join_(t, i)
    } else if on(t, i, K::PARSE_KW) || on(t, i, K::PARSE_WHERE_KW) {
        parse_(t, i)
    } else if on(t, i, K::PARSE_KV_KW) {
        parse_kv_(t, i)
    } else if on(t, i, K::TAKE_KW) || on(t, i, K::LIMIT_KW) {
        take_(t, i)
    } else if on(t, i, K::TOP_KW) {
        top_(t, i)
    } else if on(t, i, K::COUNT_KW) {
        count_(t, i)
    } else if on(t, i, K::SORT_KW) || on(t, i, K::ORDER_KW) {
        sort_(t, i)
    } else if on(t, i, K::MV_EXPAND_KW) || on(t, i, K::MVEXPAND_KW) {
        mv_expand_(t, i)
    } else if on(t, i, K::MV_APPLY_KW) {
        mv_apply_(t, i)
    } else if on(t, i, K::MAKE_SERIES_KW) {
        make_series_(t, i)
    } else if on(t, i, K::EVALUATE_KW) {
        evaluate_(t, i)
    } else if on(t, i, K::DISTINCT_KW) {
        distinct_(t, i)
    } else if on(t, i, K::RENDER_KW) {
        render_(t, i)
    } else if on(t, i, K::SERIALIZE_KW) {
        serialize_(t, i)
    } else if on(t, i, K::AS_KW) {
        as_(t, i)
    } else if on(t, i, K::TOP_HITTERS_KW) {
        top_hitters_(t, i)
    } else if on(t, i, K::REDUCE_KW) {
        reduce_(t, i)
    } else if on(t, i, K::TOP_NESTED_KW) {
        top_nested_(t, i)
    } else if on(t, i, K::SAMPLE_DISTINCT_KW) {
        sample_distinct_(t, i)
    } else if on(t, i, K::FORK_KW) {
        fork_(t, i)
    } else if on(t, i, K::FACET_KW) {
        facet_(t, i)
    } else if on(t, i, K::PARTITION_KW) {
        partition_(t, i)
    } else if on(t, i, K::SCAN_KW) {
        scan_(t, i)
    } else if on(t, i, K::SEARCH_KW) {
        search_(t, i)
    } else if on(t, i, K::MAKE_GRAPH_KW) {
        make_graph_(t, i)
    } else if on(t, i, K::GRAPH_MATCH_KW) {
        graph_match_(t, i)
    } else if on(t, i, K::GRAPH_SHORTEST_PATHS_KW) {
        graph_shortest_paths_(t, i)
    } else if on(t, i, K::GRAPH_TO_TABLE_KW) {
        graph_to_table_(t, i)
    } else if on(t, i, K::GRAPH_MARK_COMPONENTS_KW) {
        graph_mark_components_(t, i)
    } else if on(t, i, K::FIND_KW) {
        find_(t, i)
    } else if on(t, i, K::INVOKE_KW) || on(t, i, K::GETSCHEMA_KW) || on(t, i, K::SAMPLE_KW) || on(
        t,
        i,
        K::EXTERNALDATA_KW,
    ) || on(t, i, K::CONSUME_KW) {
        keyword_(t, i)
    } else {
        unknown_(t, i)
    }
}

/// `stages: ("|" stage)*`.
pub open spec fn stages(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::PIPE) {
        match stage(t, i + 1) {
            Some(e) => if ahead(t, i + 1, e) {
                stages(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `table_literal: datatable | externaldata`.
#[verifier::opaque]
pub open spec fn table_literal(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 3nat,
{
    if on(t, i, K::DATATABLE_KW) {
        datatable_(t, i)
    } else {
        externaldata_(t, i)
    }
}

/// `table: source stages`, a pipeline.
pub open spec fn table(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 31nat,
{
    match source(t, i) {
        Some(e) => if ahead(t, i, e) {
            stages(t, e)
        } else {
            None
        },
        None => None,
    }
}

// ---- Expressions
/// `expr: chain(OR)`.
#[verifier::opaque]
pub open spec fn expr(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 22nat,
{
    chain(t, i, OR as int)
}

/// Whether token `i` is an operator of `level`.
pub open spec fn operator(t: Seq<Tok>, i: int, level: int) -> bool {
    if level == OR {
        on(t, i, K::OR_KW)
    } else if level == AND {
        on(t, i, K::AND_KW)
    } else if level == ADDITIVE {
        on(t, i, K::PLUS) || on(t, i, K::MINUS)
    } else {
        on(t, i, K::STAR) || on(t, i, K::SLASH) || on(t, i, K::PERCENT)
    }
}

/// The rank of `level` in the rules that read no token between them.
pub open spec fn rank(level: int) -> nat {
    if level == OR {
        20
    } else if level == AND {
        18
    } else if level == ADDITIVE {
        13
    } else {
        11
    }
}

/// `chain(level): operand(level) (operator(level) operand(level))*`.
#[verifier::opaque]
pub open spec fn chain(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), rank(level) + 1,
{
    match operand(t, i, level) {
        Some(e) => if ahead(t, i, e) && operator(t, e, level) {
            chain(t, e + 1, level)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `operand(OR): chain(AND)`, `operand(AND): comparison`,
/// `operand(ADDITIVE): chain(MULTIPLICATIVE)`, `operand(MULTIPLICATIVE): matched`.
///
/// Kusto's `not` is a function: the `not` of `not a` is no expression.
#[verifier::opaque]
pub open spec fn operand(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), rank(level),
{
    if level == OR {
        chain(t, i, AND as int)
    } else if level == AND {
        if on(t, i, K::NOT_KW) && operand_after_not(t, i + 1) {
            None
        } else {
            comparison(t, i)
        }
    } else if level == ADDITIVE {
        chain(t, i, MULTIPLICATIVE as int)
    } else {
        matched(t, i)
    }
}

/// Whether a value starts at `i`, so that a `not` before it is no name. A sign
/// starts none: `not - 1` subtracts from a column named `not`.
pub open spec fn operand_after_not(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) || on(t, i, K::QUOTED_IDENT) || open_name(t, i) || on(t, i, K::STRING) || on(
        t,
        i,
        K::NUMBER,
    ) || on(t, i, K::TIMESPAN) || on(t, i, K::TYPED_LITERAL) || on(t, i, K::BOOLEAN) || on(
        t,
        i,
        K::NULL_KW,
    ) || on(t, i, K::DYNAMIC_KW) || on(t, i, K::TOSCALAR_KW) || on(t, i, K::NOT_KW)
}

/// `==`, `!=` and `<>`.
pub open spec fn equality(op: Seq<char>) -> bool {
    op == "=="@ || op == "!="@ || op == "<>"@
}

/// The orderings.
pub open spec fn ordering(op: Seq<char>) -> bool {
    op == "<"@ || op == "<="@ || op == ">"@ || op == ">="@
}

/// Whether token `i` is an operator on strings (`has`, `=~`), which are the
/// comparisons that are neither an equality nor an ordering.
pub open spec fn string_operator(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::CMP_OP) && !equality(text(t, i)) && !ordering(text(t, i))
}

/// Whether the `*` at `i` is the left side of the `==` after it.
pub open spec fn star_equals(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::STAR) && on(t, i + 1, K::CMP_OP) && text(t, i + 1) == "=="@
}

/// `comparison: ordered (equality ordered | ("in" | set_op) list
///            | between range)? | "*" "==" ordered`.
///
/// Kusto has three levels of comparisons, each used once: `a has b == c` is
/// `(a has b) == c`, and `a == b == c` is an error. The orderings come next, and
/// the string operators bind tighter than arithmetic (`matched`).
#[verifier::opaque]
pub open spec fn comparison(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 16nat,
{
    if star_equals(t, i) {
        ordered(t, i + 2)
    } else {
        match ordered(t, i) {
            Some(e) => if ahead(t, i, e) {
                compared(t, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// What `comparison` reads after its left side, or nothing.
#[verifier::opaque]
pub open spec fn compared(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::CMP_OP) && equality(text(t, i)) {
        ordered(t, i + 1)
    } else if on(t, i, K::SET_OP) || on(t, i, K::IN_KW) && on(t, i + 1, K::L_PAREN) {
        list(t, i + 1)
    } else if on(t, i, K::BETWEEN_OP) {
        range(t, i + 1)
    } else {
        Some(i)
    }
}

/// `ordered: chain(ADDITIVE) (ordering chain(ADDITIVE))?`.
#[verifier::opaque]
pub open spec fn ordered(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 15nat,
{
    match chain(t, i, ADDITIVE as int) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::CMP_OP) && ordering(text(t, e)) {
            chain(t, e + 1, ADDITIVE as int)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `matched: signed ((string_operator | ":") signed | "matches" "regex" signed)?`.
///
/// Kusto's string operators bind tighter than its arithmetic: `a has b + c` is
/// `(a has b) + c`.
#[verifier::opaque]
pub open spec fn matched(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 10nat,
{
    match signed(t, i) {
        Some(e) => if !ahead(t, i, e) {
            None
        } else if on(t, e, K::COLON) || string_operator(t, e) {
            signed(t, e + 1)
        } else if on(t, e, K::MATCHES_KW) {
            if on(t, e + 1, K::REGEX_KW) {
                signed(t, e + 2)
            } else {
                None
            }
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `list: "(" (tabular | expr ("," expr)*) ")"`.
#[verifier::opaque]
pub open spec fn list(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if !on(t, i, K::L_PAREN) {
        None
    } else if table_group(t, i) {
        then(t, table(t, i + 1), K::R_PAREN)
    } else {
        then(t, exprs(t, i + 1), K::R_PAREN)
    }
}

/// `exprs: expr ("," expr)*`.
#[verifier::opaque]
pub open spec fn exprs(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 23nat,
{
    match expr(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            exprs(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `range: "(" expr ".." expr ")"`.
#[verifier::opaque]
pub open spec fn range(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if !on(t, i, K::L_PAREN) {
        None
    } else {
        match then(t, expr(t, i + 1), K::DOT_DOT) {
            Some(e) => if ahead(t, i, e) {
                then(t, expr(t, e), K::R_PAREN)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `signed: ("-" | "+")? value`: a sign, once, and none before a `*`.
#[verifier::opaque]
pub open spec fn signed(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 9nat,
{
    if on(t, i, K::MINUS) || on(t, i, K::PLUS) {
        if on(t, i + 1, K::STAR) {
            None
        } else {
            value(t, i + 1)
        }
    } else {
        value(t, i)
    }
}

/// `value: primary postfix*`.
#[verifier::opaque]
pub open spec fn value(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 8nat,
{
    match primary(t, i) {
        Some(e) => if ahead(t, i, e) {
            postfixes(t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `STRING*`: a run of string literals is one constant.
pub open spec fn strings(t: Seq<Tok>, i: int) -> int
    decreases left(t, i),
{
    if on(t, i, K::STRING) {
        strings(t, i + 1)
    } else {
        i
    }
}

/// Whether the `*` at `i` is every column: on the left of a string operator or
/// of the search term's `:`. Before `==` it is one too, where a comparison
/// starts (`star_equals`).
pub open spec fn star(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::STAR) && (on(t, i + 1, K::MATCHES_KW) || on(t, i + 1, K::COLON) || string_operator(
        t,
        i + 1,
    ))
}

/// `primary: STRING+ | NUMBER | TIMESPAN | TYPED_LITERAL | BOOLEAN | "null"
///         | dynamic | "toscalar" "(" tabular ")" | "(" expr ")" | star
///         | call | name`.
///
/// `dynamic` and `toscalar` are never a column, and `materialize` is no
/// function of a value.
#[verifier::opaque]
pub open spec fn primary(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 7nat,
{
    if on(t, i, K::STRING) {
        Some(strings(t, i))
    } else if on(t, i, K::NUMBER) || on(t, i, K::TIMESPAN) || on(t, i, K::TYPED_LITERAL) || on(
        t,
        i,
        K::BOOLEAN,
    ) || on(t, i, K::NULL_KW) {
        Some(i + 1)
    } else if on(t, i, K::DYNAMIC_KW) {
        dynamic(t, i)
    } else if on(t, i, K::TOSCALAR_KW) {
        if on(t, i + 1, K::L_PAREN) {
            then(t, table(t, i + 2), K::R_PAREN)
        } else {
            None
        }
    } else if on(t, i, K::L_PAREN) {
        then(t, expr(t, i + 1), K::R_PAREN)
    } else if on(t, i, K::STAR) {
        if star(t, i) {
            Some(i + 1)
        } else {
            None
        }
    } else if !any_name(t, i) {
        None
    } else if on(t, past_name(t, i), K::L_PAREN) {
        if on(t, i, K::MATERIALIZE_KW) || name(t, i) && uncallable(text(t, i)) {
            None
        } else {
            call(t, i, on(t, i, K::TYPEOF_KW))
        }
    } else if name(t, i) && kept(text(t, i)) {
        None
    } else {
        Some(past_name(t, i))
    }
}

/// `postfix*: ("." NAME call_rest? | "[" expr "]" | "['" NAME "']"
///            | "." "['" NAME "']" call_rest?)*`.
#[verifier::opaque]
pub open spec fn postfixes(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 6nat,
{
    match postfix(t, i) {
        Some(e) => if ahead(t, i, e) {
            postfixes(t, e)
        } else {
            Some(i)
        },
        None => None,
    }
}

/// One `.member` or `[index]`, or nothing: it ends where it starts then.
///
/// `a.['f'](1)` is `a.f(1)`; `a['f'](1)` is an error. A `QUOTED_IDENT` after a
/// value is an index too: the lexer cuts one after a keyword, which may be a
/// column (`step ['a']`).
#[verifier::opaque]
pub open spec fn postfix(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 5nat,
{
    if on(t, i, K::L_BRACKET) {
        then(t, expr(t, i + 1), K::R_BRACKET)
    } else if on(t, i, K::QUOTED_IDENT) {
        Some(i + 1)
    } else if on(t, i, K::DOT) && on(t, i + 1, K::L_BRACKET) {
        match then(t, expr(t, i + 2), K::R_BRACKET) {
            Some(e) => if open_name(t, i + 1) && ahead(t, i, e) {
                call_rest(t, e)
            } else {
                Some(e)
            },
            None => None,
        }
    } else if on(t, i, K::DOT) {
        if named(
            t,
            i + 1,
            if on(t, past_name(t, i + 1), K::L_PAREN) {
                Place::Called
            } else {
                Place::Read
            },
        ) {
            call_rest(t, past_name(t, i + 1))
        } else {
            None
        }
    } else {
        Some(i)
    }
}

/// `("(" arguments ")")?`: a call on a member.
#[verifier::opaque]
pub open spec fn call_rest(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 4nat,
{
    if on(t, i, K::L_PAREN) {
        arguments(t, i + 1)
    } else {
        Some(i)
    }
}

/// `call: NAME "(" arguments ")"`, or `"typeof" "(" types ")"`, at its name.
#[verifier::opaque]
pub open spec fn call(t: Seq<Tok>, i: int, typeof_: bool) -> Option<int>
    decreases left(t, i), 6nat,
{
    if i < 0 || !on(t, past_name(t, i), K::L_PAREN) {
        None
    } else if typeof_ {
        types(t, past_name(t, i) + 1)
    } else {
        arguments(t, past_name(t, i) + 1)
    }
}

/// `(argument ("," argument)*)? ")"`.
#[verifier::opaque]
pub open spec fn arguments(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 26nat,
{
    if on(t, i, K::R_PAREN) {
        Some(i + 1)
    } else {
        then(t, argument_list(t, i), K::R_PAREN)
    }
}

/// `argument ("," argument)*`.
#[verifier::opaque]
pub open spec fn argument_list(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    match argument(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            argument_list(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `argument: "*" | NAME "=" operand | table_literal | operand`, the `*` alone.
#[verifier::opaque]
pub open spec fn argument(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 24nat,
{
    if on(t, i, K::STAR) && (on(t, i + 1, K::COMMA) || on(t, i + 1, K::R_PAREN)) {
        Some(i + 1)
    } else if any_name(t, i) && on(t, past_name(t, i), K::EQ) {
        if reserved(t, i, Place::Declared) {
            None
        } else {
            argument_value(t, past_name(t, i) + 1)
        }
    } else if on(t, i, K::DATATABLE_KW) || on(t, i, K::EXTERNALDATA_KW) || on(
        t,
        i,
        K::EXTERNAL_DATA_KW,
    ) {
        table_literal(t, i)
    } else {
        argument_value(t, i)
    }
}

/// `"(" tabular ")" | expr`: a table that can be no value, in parentheses of its
/// own.
#[verifier::opaque]
pub open spec fn argument_value(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 23nat,
{
    if on(t, i, K::L_PAREN) && query_group(t, i) {
        then(t, table(t, i + 1), K::R_PAREN)
    } else {
        expr(t, i)
    }
}

// ---- Types
/// Whether a scalar type's name is at `i`.
pub open spec fn type_word(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::DYNAMIC_KW) || scalar_type(text(t, i), false)
}

/// The type in `mv-expand x to typeof(t)`: any name, not only a type's.
pub open spec fn typeof_name(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::DYNAMIC_KW) || name(t, i) {
        Some(i + 1)
    } else {
        None
    }
}

/// What `typeof` takes, and the `)`: one type, the columns of a table with `*`
/// among them, or nothing. Any name alone is a type to Kusto's parser.
pub open spec fn types(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::R_PAREN) {
        Some(i + 1)
    } else if type_word(t, i) || any_name(t, i) && on(t, past_name(t, i), K::R_PAREN) {
        if on(t, past_name(t, i), K::R_PAREN) {
            Some(past_name(t, i) + 1)
        } else {
            None
        }
    } else {
        then(t, typeof_columns(t, i), K::R_PAREN)
    }
}

/// `typeof_column ("," typeof_column)*`, a column `"*"` or `NAME ":" type`.
pub open spec fn typeof_columns(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    let end = if on(t, i, K::STAR) {
        Some(i + 1)
    } else if type_word(t, i) {
        None
    } else {
        column(t, i)
    };
    match end {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            typeof_columns(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `column: NAME ":" type`.
pub open spec fn column(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if named(t, i, Place::Declared) && on(t, past_name(t, i), K::COLON) {
        type_(t, past_name(t, i) + 1)
    } else {
        None
    }
}

/// `columns: column ("," column)*`.
pub open spec fn columns(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    match column(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            columns(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `scalar: SCALAR | "dynamic"`.
pub open spec fn scalar(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::DYNAMIC_KW) || name(t, i) && scalar_type(text(t, i), false) {
        Some(i + 1)
    } else {
        None
    }
}

/// `type: scalar | "(" ("*" | columns) ")"`.
pub open spec fn type_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::L_PAREN) {
        if on(t, i + 1, K::STAR) {
            then(t, Some(i + 2), K::R_PAREN)
        } else {
            then(t, columns(t, i + 1), K::R_PAREN)
        }
    } else {
        scalar(t, i)
    }
}

// ---- dynamic(...)
/// `dynamic: "dynamic" "(" json ")"`.
#[verifier::opaque]
pub open spec fn dynamic(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::DYNAMIC_KW) && on(t, i + 1, K::L_PAREN) {
        then(t, json(t, i + 2), K::R_PAREN)
    } else {
        None
    }
}

/// Whether the typed literal `text` is of `word`: `long(1)` of `long`.
pub open spec fn literal_of(text: Seq<char>, word: Seq<char>) -> bool {
    word.len() < text.len() && text.take(word.len() as int) == word && text[word.len() as int]
        == '('
}

/// The typed literals a `-` may stand before inside `dynamic(...)`.
pub open spec fn signed_json_type(text: Seq<char>) -> bool {
    literal_of(text, "double"@) || literal_of(text, "int64"@) || literal_of(text, "long"@)
        || literal_of(text, "real"@)
}

/// The typed literals inside `dynamic(...)`: Kusto takes no `int`.
pub open spec fn json_type(text: Seq<char>) -> bool {
    signed_json_type(text) || literal_of(text, "bool"@) || literal_of(text, "date"@) || literal_of(
        text,
        "datetime"@,
    ) || literal_of(text, "decimal"@) || literal_of(text, "guid"@) || literal_of(text, "time"@)
        || literal_of(text, "timespan"@)
}

/// `json: "[" (json ("," json)*)? "]" | "{" (property ("," property)*)? "}" | dynamic
///      | "-"? NUMBER | "-"? TYPED_LITERAL | TIMESPAN | BOOLEAN | "null" | STRING+`.
#[verifier::opaque]
pub open spec fn json(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::L_BRACKET) {
        if on(t, i + 1, K::R_BRACKET) {
            Some(i + 2)
        } else {
            then(t, json_items(t, i + 1, false), K::R_BRACKET)
        }
    } else if on(t, i, K::L_BRACE) {
        if on(t, i + 1, K::R_BRACE) {
            Some(i + 2)
        } else {
            then(t, json_items(t, i + 1, true), K::R_BRACE)
        }
    } else if on(t, i, K::DYNAMIC_KW) {
        dynamic(t, i)
    } else if on(t, i, K::STRING) {
        Some(strings(t, i))
    } else if on(t, i, K::MINUS) {
        if on(t, i + 1, K::NUMBER) || on(t, i + 1, K::TYPED_LITERAL) && signed_json_type(
            text(t, i + 1),
        ) {
            Some(i + 2)
        } else {
            None
        }
    } else if on(t, i, K::NUMBER) || on(t, i, K::TIMESPAN) || on(t, i, K::BOOLEAN) || on(
        t,
        i,
        K::NULL_KW,
    ) || on(t, i, K::TYPED_LITERAL) && json_type(text(t, i)) {
        Some(i + 1)
    } else {
        None
    }
}

/// `item ("," item)*`: the values of an array, or an `object`'s
/// `property: STRING ":" json`.
#[verifier::opaque]
pub open spec fn json_items(t: Seq<Tok>, i: int, object: bool) -> Option<int>
    decreases left(t, i), 3nat,
{
    match json_item(t, i, object) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            json_items(t, e + 1, object)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// One value of an array, or one property of an `object`.
#[verifier::opaque]
pub open spec fn json_item(t: Seq<Tok>, i: int, object: bool) -> Option<int>
    decreases left(t, i), 2nat,
{
    if !object {
        json(t, i)
    } else if on(t, i, K::STRING) && on(t, i + 1, K::COLON) {
        json(t, i + 2)
    } else {
        None
    }
}

// ---- Literals
/// Whether an operator, a member or an index at `i` goes on with the value
/// before it.
pub open spec fn goes_on(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::DOT) || on(t, i, K::L_BRACKET) || on(t, i, K::COLON) || on(t, i, K::PLUS) || on(
        t,
        i,
        K::MINUS,
    ) || on(t, i, K::STAR) || on(t, i, K::SLASH) || on(t, i, K::PERCENT) || on(t, i, K::CMP_OP)
        || on(t, i, K::SET_OP) || on(t, i, K::BETWEEN_OP) || on(t, i, K::MATCHES_KW) || on(
        t,
        i,
        K::AND_KW,
    ) || on(t, i, K::OR_KW) || on(t, i, K::IN_KW) && on(t, i + 1, K::L_PAREN) || on(
        t,
        i,
        K::QUOTED_IDENT,
    )
}

/// Where the literal at `i` ends, if one is there: strings, a number and the
/// sign that touches it, `datetime(...)`, `true`.
pub open spec fn constant(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::STRING) {
        Some(strings(t, i))
    } else if on(t, i, K::NUMBER) || on(t, i, K::TIMESPAN) || on(t, i, K::TYPED_LITERAL) || on(
        t,
        i,
        K::BOOLEAN,
    ) {
        Some(i + 1)
    } else if (on(t, i, K::MINUS) || on(t, i, K::PLUS)) && (on(t, i + 1, K::NUMBER) || on(
        t,
        i + 1,
        K::TIMESPAN,
    )) && touching(t, i) {
        Some(i + 2)
    } else {
        None
    }
}

/// `literal: constant | dynamic | "typeof" "(" types ")"`, where Kusto computes
/// nothing: no operator goes on with it.
pub open spec fn literal(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::DYNAMIC_KW) && on(t, i + 1, K::L_PAREN) {
        dynamic(t, i)
    } else if on(t, i, K::TYPEOF_KW) && on(t, i + 1, K::L_PAREN) {
        types(t, i + 2)
    } else {
        match constant(t, i) {
            Some(e) => if goes_on(t, e) {
                None
            } else {
                Some(e)
            },
            None => None,
        }
    }
}

// ---- Groups, looked at before they are read
/// Whether token `i` opens a group.
pub open spec fn opens(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::L_PAREN) || on(t, i, K::L_BRACKET) || on(t, i, K::L_BRACE)
}

/// Whether token `i` closes a group.
pub open spec fn closes(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::R_PAREN) || on(t, i, K::R_BRACKET) || on(t, i, K::R_BRACE)
}

/// Where the group ends that has `depth` brackets open at `i`: past the bracket
/// that closes the last one, whichever it is, or at the end of the text. With
/// none open, past the one token at `i`, or past the group it opens.
pub open spec fn group_end(t: Seq<Tok>, i: int, depth: int) -> int
    decreases left(t, i),
{
    if !(0 <= i < t.len()) {
        i
    } else if opens(t, i) {
        group_end(t, i + 1, depth + 1)
    } else if closes(t, i) {
        if depth <= 1 {
            i + 1
        } else {
            group_end(t, i + 1, depth - 1)
        }
    } else if depth == 0 {
        i + 1
    } else {
        group_end(t, i + 1, depth)
    }
}

/// The token after the group that opens at `i`, or after the one token there.
pub open spec fn after_group(t: Seq<Tok>, i: int) -> int {
    group_end(t, i, 0)
}

/// `i`, or the end of the text when `i` is past it.
pub open spec fn within_text(t: Seq<Tok>, i: int) -> int {
    if i > t.len() {
        t.len() as int
    } else {
        i
    }
}

// ---- A table in parentheses, or a value
/// The first `kind` that stands directly in a group that has `depth` brackets
/// open at `i`, if one does. The group is walked as [`group_end`] walks it, and
/// what an inner group holds is that group's own.
pub open spec fn first_inside(t: Seq<Tok>, i: int, depth: int, kind: K) -> Option<int>
    decreases left(t, i),
{
    if !(0 <= i < t.len()) {
        None
    } else if opens(t, i) {
        first_inside(t, i + 1, depth + 1, kind)
    } else if closes(t, i) {
        if depth <= 1 {
            None
        } else {
            first_inside(t, i + 1, depth - 1, kind)
        }
    } else if depth == 1 && on(t, i, kind) {
        Some(i)
    } else {
        first_inside(t, i + 1, depth, kind)
    }
}

/// The first `kind` directly in the group that opens at `i`.
pub open spec fn first_in_group(t: Seq<Tok>, i: int, kind: K) -> Option<int> {
    first_inside(t, i + 1, 1, kind)
}

/// Whether a bracket, and not the end of the text, ends the group that has
/// `depth` brackets open at `i`.
pub open spec fn closed_inside(t: Seq<Tok>, i: int, depth: int) -> bool
    decreases left(t, i),
{
    if !(0 <= i < t.len()) {
        false
    } else if opens(t, i) {
        closed_inside(t, i + 1, depth + 1)
    } else if closes(t, i) {
        depth <= 1 || closed_inside(t, i + 1, depth - 1)
    } else {
        closed_inside(t, i + 1, depth)
    }
}

/// Whether the group that opens at `i` ever closes.
pub open spec fn closed_group(t: Seq<Tok>, i: int) -> bool {
    closed_inside(t, i + 1, 1)
}

/// Whether a `,` stands directly in the group at `i`, before `end`.
pub open spec fn comma_before(t: Seq<Tok>, i: int, end: int) -> bool {
    match first_in_group(t, i, K::COMMA) {
        Some(c) => c < end,
        None => false,
    }
}

/// Whether a group's content that starts at `from` reads as a list of values:
/// it starts with a literal or a `-`, or it has a `,` of its own (`comma`) and
/// starts with no source operator and no other group.
pub open spec fn value_list(t: Seq<Tok>, from: int, comma: bool) -> bool {
    on(t, from, K::STRING) || on(t, from, K::NUMBER) || on(t, from, K::TIMESPAN) || on(
        t,
        from,
        K::TYPED_LITERAL,
    ) || on(t, from, K::BOOLEAN) || on(t, from, K::NULL_KW) || on(t, from, K::MINUS) || on(
        t,
        from,
        K::DYNAMIC_KW,
    ) || comma && !(table_word(t, from) || on(t, from, K::RANGE_KW) || on(t, from, K::L_PAREN))
}

/// Whether the tokens from `from` to `close` are one tabular source: a source
/// operator, whatever follows it, or a lone name or call that ends at `close`.
pub open spec fn tabular_item(t: Seq<Tok>, from: int, close: int) -> bool {
    if on(t, from, K::MATERIALIZE_KW) {
        on(t, from + 1, K::L_PAREN)
    } else if table_word(t, from) || on(t, from, K::RANGE_KW) && any_name(t, from + 1) && on(
        t,
        past_name(t, from + 1),
        K::FROM_KW,
    ) {
        true
    } else if (on(t, from, K::DYNAMIC_KW) || on(t, from, K::TOSCALAR_KW)) && on(
        t,
        from + 1,
        K::L_PAREN,
    ) || on(t, from, K::BOOLEAN) || on(t, from, K::NULL_KW) {
        false
    } else {
        any_name(t, from) && {
            let e = past_name(t, from);
            e == close || on(t, e, K::L_PAREN) && after_group(t, e) == close
        }
    }
}

/// Whether the group at `i` is a table where a value may stand too.
///
/// A group with a `|` of its own is one. When it never closes it reaches the
/// end of the text, so the `|` may be the pipeline's around it: then what
/// stands before the first `|` must not read as a list of values that misses
/// its `)`. Without a `|`, a group that starts with a group is a table when
/// that inner group is all of it and is one itself; any other holds one tabular
/// source.
#[verifier::opaque]
pub open spec fn table_group(t: Seq<Tok>, i: int) -> bool
    decreases left(t, i),
{
    if !on(t, i, K::L_PAREN) {
        false
    } else {
        // Where the group's `)` is; the last token, when it never closes.
        let close = after_group(t, i) - 1;
        match first_in_group(t, i, K::PIPE) {
            Some(pipe) => closed_group(t, i) || !value_list(t, i + 1, comma_before(t, i, pipe)),
            None => if on(t, i + 1, K::L_PAREN) {
                after_group(t, i + 1) == close && table_group(t, i + 1)
            } else {
                tabular_item(t, i + 1, close)
            },
        }
    }
}

/// Whether the `count` tokens from `i` on each close a group.
pub open spec fn all_close(t: Seq<Tok>, i: int, count: int) -> bool {
    forall|k: int| 0 <= k < count ==> #[trigger] closes(t, i + k)
}

/// Whether the group at `i` holds one name or call and nothing else, inside any
/// number of parentheses: `(b)`, `((f(1)))`.
pub open spec fn lone_item(t: Seq<Tok>, i: int) -> bool {
    let from = past_parens(t, i);
    any_name(t, from) && {
        let e = past_name(t, from);
        let after = if on(t, e, K::L_PAREN) {
            after_group(t, e)
        } else {
            e
        };
        // As many brackets close after it as `(` stand before it.
        all_close(t, after, from - i)
    }
}

/// Whether the group at `i` is a table and can be no value: a table that is
/// more than a name or a call in parentheses.
#[verifier::opaque]
pub open spec fn query_group(t: Seq<Tok>, i: int) -> bool {
    table_group(t, i) && !lone_item(t, i)
}

/// The name that `word` holds, without its brackets and quotes: `a b` of
/// `['a b']`. The parser is trusted to read it (`tabular::sources::unquoted`).
pub uninterp spec fn unquoted(word: Seq<char>) -> Seq<char>;

/// The functions that name another scope's table: `cluster("c")`,
/// `database("d")`, `workspace("w")`, `app("a")`, and those of Azure Monitor
/// for a table of Resource Graph (`arg("")`) and of Data Explorer
/// (`adx("https://…/d")`), spelt in lower case.
pub open spec fn scope_name(word: Seq<char>) -> bool {
    let name = unquoted(word);
    name == "cluster"@ || name == "database"@ || name == "workspace"@ || name == "app"@ || name
        == "arg"@ || name == "adx"@
}

/// Whether `word` is `cluster`, bracketed or not.
pub open spec fn cluster_name(word: Seq<char>) -> bool {
    unquoted(word) == "cluster"@
}

/// Whether a scope is called at `i`: `database("d")`.
pub open spec fn scope(t: Seq<Tok>, i: int) -> bool {
    any_name(t, i) && on(t, past_name(t, i), K::L_PAREN) && scope_name(name_text(t, i))
}

/// The token after the table of another scope that is named at `i`, if one is:
/// `database("d").T`, `cluster("c").database("d").f(1)`.
pub open spec fn after_qualified(t: Seq<Tok>, i: int) -> Option<int> {
    let first = after_group(t, past_name(t, i));
    if !scope(t, i) || !on(t, first, K::DOT) {
        None
    } else if cluster_name(name_text(t, i)) {
        let second = after_group(t, past_name(t, first + 1));
        if !scope(t, first + 1) || !on(t, second, K::DOT) {
            None
        } else {
            Some(after_member(t, second))
        }
    } else {
        Some(after_member(t, first))
    }
}

/// The token after the table that follows the `.` at `i`: a name, bracketed or
/// not, or a call.
pub open spec fn after_member(t: Seq<Tok>, i: int) -> int {
    let e = within_text(t, past_name(t, i + 1));
    if on(t, e, K::L_PAREN) {
        after_group(t, e)
    } else {
        e
    }
}

// ---- Statements
/// `parameter: name ":" type ("=" literal)?`.
pub open spec fn parameter(t: Seq<Tok>, i: int) -> Option<int> {
    if named(t, i, Place::Declared) && on(t, past_name(t, i), K::COLON) {
        match type_(t, past_name(t, i) + 1) {
            Some(e) => if on(t, e, K::EQ) {
                literal(t, e + 1)
            } else {
                Some(e)
            },
            None => None,
        }
    } else {
        None
    }
}

/// `parameters: parameter ("," parameter)*`.
pub open spec fn parameters(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    match parameter(t, i) {
        Some(e) => if on(t, e, K::COMMA) && ahead(t, i, e) {
            parameters(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// Whether `declare query_parameters(` is at `i`.
pub open spec fn declares_parameters(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::DECLARE_KW) && on(t, i + 1, K::IDENT) && text(t, i + 1) == "query_parameters"@
        && on(t, i + 2, K::L_PAREN)
}

/// `query_parameters: "declare" "query_parameters" "(" parameters ")" end`.
pub open spec fn query_parameters(t: Seq<Tok>, i: int) -> Option<int> {
    statement_end(t, then(t, parameters(t, i + 3), K::R_PAREN))
}

/// `statement_end: ";"?`, where only the last statement of the text may leave it
/// out.
pub open spec fn statement_end(t: Seq<Tok>, end: Option<int>) -> Option<int> {
    match end {
        Some(e) => if e == t.len() {
            Some(e)
        } else {
            then(t, end, K::SEMICOLON)
        },
        None => None,
    }
}

/// `let_statement: "let" name "=" (materialized | let_value) statement_end`.
#[verifier::opaque]
pub open spec fn let_statement(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    let eq = past_name(t, i + 1);
    if on(t, i, K::LET_KW) && named(t, i + 1, Place::Listed) && on(t, eq, K::EQ) {
        statement_end(
            t,
            if on(t, eq + 1, K::MATERIALIZE_KW) && on(t, eq + 2, K::L_PAREN) {
                materialized(t, eq + 1)
            } else {
                let_value(t, eq + 1)
            },
        )
    } else {
        None
    }
}

/// `materialized: "materialize" "(" table ")"`, which no operator follows: the one
/// place Kusto takes `materialize` in.
pub open spec fn materialized(t: Seq<Tok>, i: int) -> Option<int> {
    match then(t, table(t, i + 2), K::R_PAREN) {
        Some(e) => if on(t, e, K::PIPE) {
            None
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `let_value: function | bound`.
#[verifier::opaque]
pub open spec fn let_value(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    if function_starts(t, i) {
        function(t, i)
    } else {
        bound(t, i)
    }
}

/// `bound: table | expr stages`, what a name is bound to and a body ends in: a
/// table or a scalar. A lone name or call is a table. An expression that a `|`
/// follows is a query to Kusto.
#[verifier::opaque]
pub open spec fn bound(t: Seq<Tok>, i: int) -> Option<int> {
    if names_dynamic(t, i) {
        expr(t, i)
    } else if table_starts(t, i) {
        table(t, i)
    } else {
        match expr(t, i) {
            Some(e) => stages(t, e),
            None => None,
        }
    }
}

/// Whether a function starts at `i`, where a `let` binds one: `(...) {` or
/// `view(...) {`. `view()` is one whatever follows it, as Kusto reads it.
pub open spec fn function_starts(t: Seq<Tok>, i: int) -> bool {
    opens_body(t, i) || view(t, i) && on(t, i + 1, K::L_PAREN) && on(t, i + 2, K::R_PAREN)
}

/// Whether the parameters of a function are at `i` with the `{` of its body
/// after them.
pub open spec fn opens_body(t: Seq<Tok>, i: int) -> bool {
    let open = if view(t, i) {
        i + 1
    } else {
        i
    };
    on(t, open, K::L_PAREN) && on(t, after_group(t, open), K::L_BRACE)
}

/// Whether the word at `i` is `view`.
pub open spec fn view(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) && text(t, i) == "view"@
}

/// The first token from `i` on that is no `(`.
pub open spec fn past_parens(t: Seq<Tok>, i: int) -> int
    decreases left(t, i),
{
    if on(t, i, K::L_PAREN) {
        past_parens(t, i + 1)
    } else {
        i
    }
}

/// Whether the value at `i` starts, past its `(`, with a `dynamic` or `toscalar`
/// that opens no literal or call: no table has that name.
pub open spec fn names_dynamic(t: Seq<Tok>, i: int) -> bool {
    let e = past_parens(t, i);
    (on(t, e, K::DYNAMIC_KW) || on(t, e, K::TOSCALAR_KW)) && !on(t, e + 1, K::L_PAREN)
}

/// Whether nothing of a value is left at `i`.
pub open spec fn value_ends(t: Seq<Tok>, i: int) -> bool {
    i >= t.len() || on(t, i, K::SEMICOLON) || on(t, i, K::PIPE) || on(t, i, K::R_BRACE) || on(
        t,
        i,
        K::R_PAREN,
    )
}

/// Whether token `i` is a word that only starts a table.
pub open spec fn table_word(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::PRINT_KW) || on(t, i, K::UNION_KW) || on(t, i, K::DATATABLE_KW) || on(
        t,
        i,
        K::EXTERNALDATA_KW,
    ) || on(t, i, K::EXTERNAL_DATA_KW) || on(t, i, K::MATERIALIZE_KW) || on(t, i, K::SEARCH_KW)
        || on(t, i, K::FIND_KW)
}

/// Whether the value of a `let` that starts at `i` is a table: `T`, `f(1)` and
/// `(T)` are, `(a) / 2` and `f(1).b` are values.
pub open spec fn table_starts(t: Seq<Tok>, i: int) -> bool {
    if on(t, i, K::L_PAREN) {
        table_group(t, i) && !goes_on(t, after_group(t, i))
    } else if table_word(t, i) || on(t, i, K::RANGE_KW) && any_name(t, i + 1) && on(
        t,
        past_name(t, i + 1),
        K::FROM_KW,
    ) {
        true
    } else if (on(t, i, K::DYNAMIC_KW) || on(t, i, K::TOSCALAR_KW)) && on(t, i + 1, K::L_PAREN)
        || on(t, i, K::BOOLEAN) || on(t, i, K::NULL_KW) {
        false
    } else {
        any_name(t, i) && value_ends(
            t,
            if on(t, past_name(t, i), K::L_PAREN) {
                match after_qualified(t, i) {
                    Some(e) => e,
                    None => after_group(t, past_name(t, i)),
                }
            } else {
                past_name(t, i)
            },
        )
    }
}

/// `function: "view"? "(" parameters? ")" "{" body "}"`.
#[verifier::opaque]
pub open spec fn function(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    let open = if on(t, i, K::IDENT) {
        i + 1
    } else {
        i
    };
    let close = if on(t, open + 1, K::R_PAREN) {
        Some(open + 1)
    } else {
        parameters(t, open + 1)
    };
    match then(t, then(t, close, K::R_PAREN), K::L_BRACE) {
        Some(e) => if ahead(t, i, e) {
            body(t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `body: let_statement* bound ";"? "}"`. A function is no value of a body,
/// though a `let` in it may bind one. A `view()` that no `{` follows is a call
/// there.
#[verifier::opaque]
pub open spec fn body(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 3nat,
{
    if on(t, i, K::LET_KW) {
        match let_statement(t, i) {
            Some(e) => if ahead(t, i, e) {
                body(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        match body_value(t, i) {
            Some(e) => then(
                t,
                Some(
                    if on(t, e, K::SEMICOLON) {
                        e + 1
                    } else {
                        e
                    },
                ),
                K::R_BRACE,
            ),
            None => None,
        }
    }
}

/// What a body ends in: `bound`, and never a function.
pub open spec fn body_value(t: Seq<Tok>, i: int) -> Option<int> {
    if opens_body(t, i) {
        None
    } else {
        bound(t, i)
    }
}

/// The end of the names that start at `i`: the words of a control command.
pub open spec fn names(t: Seq<Tok>, i: int) -> int
    decreases left(t, i),
{
    if name(t, i) {
        names(t, i + 1)
    } else {
        i
    }
}

/// `statements: (let_statement | query_parameters | table ";")* (table ";"? |
/// "." name+)?`, up to the end of the text. A control command follows no query;
/// `let | take 1` reads a table named `let`.
pub open spec fn statements(t: Seq<Tok>, i: int, queries: bool) -> bool
    decreases left(t, i),
{
    if on(t, i, K::LET_KW) && !on(t, i + 1, K::PIPE) {
        match let_statement(t, i) {
            Some(e) => ahead(t, i, e) && statements(t, e, queries),
            None => false,
        }
    } else if declares_parameters(t, i) {
        match query_parameters(t, i) {
            Some(e) => ahead(t, i, e) && statements(t, e, queries),
            None => false,
        }
    } else if on(t, i, K::DOT) && !queries {
        name(t, i + 1) && names(t, i + 1) == t.len()
    } else if i == t.len() {
        true
    } else {
        match table(t, i) {
            Some(e) => if on(t, e, K::SEMICOLON) && ahead(t, i, e) {
                statements(t, e + 1, true)
            } else {
                e == t.len()
            },
            None => false,
        }
    }
}

/// Whether the grammar has a query of all the tokens `t`.
pub open spec fn accepts(t: Seq<Tok>) -> bool {
    statements(t, 0, false)
}

} // verus!
