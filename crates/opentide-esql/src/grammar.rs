//! ES|QL's grammar, as the specification the parser is proved equal to: each
//! rule is a reader, from where it starts to where it ends (`None` when the
//! tokens there are not one). It states Elasticsearch's `EsqlBaseParser.g4`
//! with its precedence written out, one level per operator (`expr`).
//!
//! It is read by a proof run alone. The rules read significant tokens
//! (`tokens` of the source's `lexemes_of`). Keywords are contextual: a word is
//! one where a rule asks for it (`kw`), and a name elsewhere. A rule goes on
//! after another only where that one read a token, which the guards `ahead`
//! and `onward` say to Verus, so that the rules terminate. They refuse
//! nothing: a rule never ends before it starts.
//!
//! What it accepts that Elasticsearch refuses, and the analysis reports: a
//! command the grammar does not know (`unknown`), and a reserved word as a
//! name (`x == not`), a parameter in `METADATA`, a sign in a setting, and a
//! setting with no query after it; a `LIMIT` or a `SAMPLE` out of its range.
//!
//! What it refuses that `EsqlBaseParser.g4` reads and Elasticsearch refuses
//! next: a sign before a number where a command takes a text (`GROK -1`, `LIKE -1`),
//! and names after the text of a `DENSE_VECTOR`. The rules for development
//! builds alone (a lambda, `LEFT JOIN` of a subquery, `[q].[f]`) are not here.

use crate::parser::{
    ADDITIVE, AND, CAST, COMPARISON, CONDITION, Item, MULTIPLICATIVE, OR, Reserved, UNARY,
};
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Lexeme, Tok, tokens_in, touching};
use vstd::prelude::*;

verus! {

// ---- Tokens
/// Whether token `i` is a `kind`: past the last, none is.
pub open spec fn on(t: Seq<Tok>, i: int, kind: K) -> bool {
    0 <= i < t.len() && t[i].kind.0 == kind.code()
}

/// The keyword `text` spells, in any case. Trusted: `spelled` and `keyword`
/// of the parser answer it, and a unit test holds them to the table.
pub uninterp spec fn keyword(text: Seq<char>) -> Option<K>;

/// Whether `text` is `using`, in any case: a word `LOOKUP JOIN` reserves, and
/// no keyword of a rule.
pub uninterp spec fn using(text: Seq<char>) -> bool;

/// Whether `text` is decimal digits alone.
pub open spec fn digits(text: Seq<char>) -> bool {
    forall|i: int| 0 <= i < text.len() ==> '0' <= #[trigger] text[i] <= '9'
}

/// Whether the parameter `text` stands for a name and not a value: `??p`.
pub open spec fn names(text: Seq<char>) -> bool {
    text.len() >= 2 && text[0] == '?' && text[1] == '?'
}

/// Whether token `i` is text that may be a word. The lexer tells the places
/// apart: a source, a policy, a command and the rest.
pub open spec fn worded(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::WORD) || on(t, i, K::SOURCE_TEXT) || on(t, i, K::POLICY_PART) || on(
        t,
        i,
        K::COMMAND_WORD,
    )
}

/// The keyword token `i` spells, if it is a word that spells one.
pub open spec fn word(t: Seq<Tok>, i: int) -> Option<K> {
    if worded(t, i) {
        keyword(t[i].text)
    } else {
        None
    }
}

/// Whether token `i` is the keyword `k`.
pub open spec fn kw(t: Seq<Tok>, i: int, k: K) -> bool {
    word(t, i) == Some(k)
}

/// Whether token `i` is the keyword `k` with no quoted name right after it,
/// which would make it a part of a pattern (``AS`q` ``).
pub open spec fn alone(t: Seq<Tok>, i: int, k: K) -> bool {
    kw(t, i, k) && !(on(t, i + 1, K::QUOTED_IDENT) && touching(t, i))
}

/// Whether token `i` is a word an expression reserves: no unit of an interval
/// (`5 and`), and no name after `COMPLETION ... WITH` or `HIGHLIGHT ... ON`.
#[verifier::opaque]
pub open spec fn reserved(t: Seq<Tok>, i: int) -> bool {
    match word(t, i) {
        Some(k) => k == K::AND_KW || k == K::ASC_KW || k == K::BY_KW || k == K::DESC_KW || k
            == K::FALSE_KW || k == K::FIRST_KW || k == K::IN_KW || k == K::IS_KW || k == K::LAST_KW
            || k == K::LIKE_KW || k == K::NOT_KW || k == K::NULL_KW || k == K::NULLS_KW || k
            == K::ON_KW || k == K::OR_KW || k == K::RLIKE_KW || k == K::TRUE_KW || k == K::WHERE_KW
            || k == K::WITH_KW,
        None => false,
    }
}

/// Whether token `i` is one of the words a command reserves among its names.
#[verifier::opaque]
pub open spec fn reserves(which: Reserved, t: Seq<Tok>, i: int) -> bool {
    match which {
        Reserved::Nothing => false,
        Reserved::From => kw(t, i, K::METADATA_KW) || kw(t, i, K::WITH_KW),
        Reserved::Join => kw(t, i, K::AS_KW) || kw(t, i, K::JOIN_KW) || worded(t, i) && using(
            t[i].text,
        ),
        Reserved::Rename => kw(t, i, K::AS_KW),
        Reserved::Enrich => kw(t, i, K::WITH_KW),
        Reserved::ChangePoint => kw(t, i, K::ON_KW) || kw(t, i, K::AS_KW) || kw(t, i, K::BY_KW),
        Reserved::Fuse => kw(t, i, K::SCORE_KW) || kw(t, i, K::KEY_KW) || kw(t, i, K::GROUP_KW)
            || kw(t, i, K::BY_KW) || kw(t, i, K::WITH_KW),
        Reserved::Mmr => kw(t, i, K::ON_KW) || kw(t, i, K::LIMIT_KW),
        Reserved::Set => kw(t, i, K::NULL_KW) || kw(t, i, K::TRUE_KW) || kw(t, i, K::FALSE_KW),
    }
}

/// The kinds no rule sees: white space, comments, and the end's own kind.
pub open spec fn unread() -> ISet<u16> {
    ISet::new(|k: u16| k == K::WHITESPACE.code() || k == K::COMMENT.code() || k == K::EOF.code())
}

/// The tokens a parse of `source`, cut into `lexemes`, reads.
pub open spec fn tokens(source: Seq<char>, lexemes: Seq<Lexeme>) -> Seq<Tok> {
    tokens_in(source, lexemes, unread())
}

/// Whether a rule from `i` to `end` read a token.
pub open spec fn ahead(t: Seq<Tok>, i: int, end: int) -> bool {
    0 <= i < end <= t.len()
}

/// Whether `end` is `i` or past it: of a rule that may be empty.
pub open spec fn onward(t: Seq<Tok>, i: int, end: int) -> bool {
    0 <= i <= end <= t.len()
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

/// Whether a query or a command ends at `i`.
pub open spec fn ends(t: Seq<Tok>, i: int) -> bool {
    i == t.len() || on(t, i, K::PIPE) || on(t, i, K::R_PAREN)
}

// ---- Names and patterns
/// Whether token `i` is a word or a quoted name.
pub open spec fn text(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::WORD) || on(t, i, K::QUOTED_IDENT)
}

/// Whether token `i` is a part of a name: a word, a quoted name or a parameter,
/// and none of the words its command reserves. `CHANGE_POINT` takes no parameter.
pub open spec fn part(t: Seq<Tok>, i: int, which: Reserved) -> bool {
    (text(t, i) || on(t, i, K::PARAM) && which != Reserved::ChangePoint) && !reserves(which, t, i)
}

/// `name: part ("." part)*`.
#[verifier::opaque]
pub open spec fn name(t: Seq<Tok>, i: int, which: Reserved) -> Option<int>
    decreases left(t, i),
{
    if !part(t, i, which) {
        None
    } else if on(t, i + 1, K::DOT) {
        name(t, i + 2, which)
    } else {
        Some(i + 1)
    }
}

/// `target: (name "=")?`, before a command's operand.
#[verifier::opaque]
pub open spec fn target(t: Seq<Tok>, i: int) -> int {
    match name(t, i, Reserved::Nothing) {
        Some(e) => if on(t, e, K::EQ) {
            e + 1
        } else {
            i
        },
        None => i,
    }
}

/// `pattern: piece ("." piece)*`, of `KEEP`, `DROP`, `RENAME`, `ENRICH` and
/// `FILLNULL`, whose words hold their stars.
#[verifier::opaque]
pub open spec fn pattern(t: Seq<Tok>, i: int, which: Reserved) -> Option<int>
    decreases left(t, i),
{
    match piece(t, i, which) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::DOT) {
            pattern(t, e + 1, which)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// A parameter, a quoted name, a word the command does not reserve, or a run of
/// words and quoted names that touch, which is one word.
#[verifier::opaque]
pub open spec fn piece(t: Seq<Tok>, i: int, which: Reserved) -> Option<int> {
    if on(t, i, K::PARAM) {
        Some(i + 1)
    } else if !text(t, i) {
        None
    } else if text(t, i + 1) && touching(t, i) {
        Some(glued(t, i + 1))
    } else if reserves(which, t, i) {
        None
    } else {
        Some(i + 1)
    }
}

/// The end of the words and quoted names from `i` that touch what is before them.
pub open spec fn glued(t: Seq<Tok>, i: int) -> int
    decreases left(t, i),
{
    if text(t, i) && touching(t, i - 1) {
        glued(t, i + 1)
    } else {
        i
    }
}

/// A pattern after `HIGHLIGHT ... ON`, lexed as an expression, where a star is
/// a token: `star_piece ("." star_piece)*`.
#[verifier::opaque]
pub open spec fn star_pattern(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    match star_piece(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::DOT) {
            star_pattern(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `PARAM | name | name? "*" (name | "*")*`, blanks and all.
#[verifier::opaque]
pub open spec fn star_piece(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::PARAM) {
        Some(i + 1)
    } else if reserved(t, i) {
        None
    } else if on(t, i, K::STAR_TOKEN) || text(t, i) && on(t, i + 1, K::STAR_TOKEN) {
        Some(starred(t, i + 1))
    } else if text(t, i) {
        Some(i + 1)
    } else {
        None
    }
}

/// The end of `(name | "*")*`.
pub open spec fn starred(t: Seq<Tok>, i: int) -> int
    decreases left(t, i),
{
    if on(t, i, K::STAR_TOKEN) || text(t, i) && !reserved(t, i) {
        starred(t, i + 1)
    } else {
        i
    }
}

// ---- Constants
/// Whether token `i` is `"+" | "-"`.
pub open spec fn sign(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::PLUS) || on(t, i, K::MINUS)
}

/// Whether token `i` is `null`, `true` or `false`.
pub open spec fn literal(t: Seq<Tok>, i: int) -> bool {
    kw(t, i, K::NULL_KW) || boolean(t, i)
}

/// Whether token `i` is `true` or `false`.
pub open spec fn boolean(t: Seq<Tok>, i: int) -> bool {
    kw(t, i, K::TRUE_KW) || kw(t, i, K::FALSE_KW)
}

/// Whether token `i` is a parameter that stands for a value.
pub open spec fn value(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::PARAM) && !names(t[i].text)
}

/// `constant: "null" | "true" | "false" | NUMBER UNIT? | STRING | PARAM | array`.
/// Any word is a unit but the reserved ones: Elasticsearch checks it later.
#[verifier::opaque]
pub open spec fn constant(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::NUMBER_LIT) {
        if on(t, i + 1, K::WORD) && !reserved(t, i + 1) {
            Some(i + 2)
        } else {
            Some(i + 1)
        }
    } else if literal(t, i) || on(t, i, K::STRING_LIT) || value(t, i) {
        Some(i + 1)
    } else if on(t, i, K::L_BRACK) {
        then(t, elements(t, i + 1, element(t, i + 1)), K::R_BRACK)
    } else {
        None
    }
}

/// A constant whose number may have a sign: after `:` in a match, in a map, and after `LIMIT` and
/// `SAMPLE`.
#[verifier::opaque]
pub open spec fn signed(t: Seq<Tok>, i: int) -> Option<int> {
    if !sign(t, i) {
        constant(t, i)
    } else if on(t, i + 1, K::NUMBER_LIT) {
        constant(t, i + 1)
    } else {
        None
    }
}

/// What the element of an array at `i` is: a number, a string or a boolean.
pub open spec fn element(t: Seq<Tok>, i: int) -> Option<K> {
    if on(t, i, K::NUMBER_LIT) || sign(t, i) && on(t, i + 1, K::NUMBER_LIT) {
        Some(K::NUMBER)
    } else if on(t, i, K::STRING_LIT) {
        Some(K::STRING)
    } else if boolean(t, i) {
        Some(K::BOOLEAN)
    } else {
        None
    }
}

/// `element ("," element)*`, all of them of one `kind`.
#[verifier::opaque]
pub open spec fn elements(t: Seq<Tok>, i: int, kind: Option<K>) -> Option<int>
    decreases left(t, i),
{
    if kind is None || element(t, i) != kind {
        None
    } else {
        let e = if sign(t, i) {
            i + 2
        } else {
            i + 1
        };
        if on(t, e, K::COMMA) {
            elements(t, e + 1, kind)
        } else {
            Some(e)
        }
    }
}

/// `map: "{" (entry ("," entry)*)? "}"`.
#[verifier::opaque]
pub open spec fn map(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if !on(t, i, K::L_BRACE) {
        None
    } else if on(t, i + 1, K::R_BRACE) {
        Some(i + 2)
    } else {
        then(t, entries(t, i + 1), K::R_BRACE)
    }
}

/// `entry ("," entry)*`.
#[verifier::opaque]
pub open spec fn entries(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    match entry(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            entries(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `entry: STRING ":" (map | signed)`.
#[verifier::opaque]
pub open spec fn entry(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if !(on(t, i, K::STRING_LIT) && on(t, i + 1, K::COLON)) {
        None
    } else if on(t, i + 2, K::L_BRACE) {
        map(t, i + 2)
    } else {
        signed(t, i + 2)
    }
}

/// `("WITH" map)?`.
#[verifier::opaque]
pub open spec fn parameters(t: Seq<Tok>, i: int) -> Option<int> {
    if kw(t, i, K::WITH_KW) {
        map(t, i + 1)
    } else {
        Some(i)
    }
}

/// `("WITH" map)*`.
#[verifier::opaque]
pub open spec fn maps(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if kw(t, i, K::WITH_KW) {
        match map(t, i + 1) {
            Some(e) => if ahead(t, i, e) {
                maps(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

// ---- Queries
/// `(set)* query?`: whether the grammar accepts `t`. An empty query is the
/// caller's to report, not the grammar's.
pub open spec fn accepts(t: Seq<Tok>) -> bool {
    settings(t, 0)
}

/// `set* query?`, up to the end.
#[verifier::opaque]
pub open spec fn settings(t: Seq<Tok>, i: int) -> bool
    decreases left(t, i),
{
    if kw(t, i, K::SET_KW) {
        match set(t, i) {
            Some(e) => ahead(t, i, e) && settings(t, e),
            None => false,
        }
    } else {
        i == t.len() || query(t, i) == Some(t.len() as int)
    }
}

/// `set: "SET" identifier "=" (constant | map) ";"`, at its keyword.
#[verifier::opaque]
pub open spec fn set(t: Seq<Tok>, i: int) -> Option<int> {
    if text(t, i + 1) && !reserves(Reserved::Set, t, i + 1) && on(t, i + 2, K::EQ) {
        then(
            t,
            if on(t, i + 3, K::L_BRACE) {
                map(t, i + 3)
            } else {
                constant(t, i + 3)
            },
            K::SEMI,
        )
    } else {
        None
    }
}

/// `query: source ("|" command)*`.
#[verifier::opaque]
pub open spec fn query(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 90nat,
{
    match source(t, i) {
        Some(e) => if ahead(t, i, e) {
            pipeline(t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `("|" command)*`, up to the end or the `)` of what the query is in.
#[verifier::opaque]
pub open spec fn pipeline(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 80nat,
{
    if on(t, i, K::PIPE) {
        match command(t, i + 1) {
            Some(e) => if ahead(t, i, e) {
                pipeline(t, e)
            } else {
                None
            },
            None => None,
        }
    } else if i == t.len() || on(t, i, K::R_PAREN) {
        Some(i)
    } else {
        None
    }
}

/// `source: from | row | show | promql | explain`, or a command unknown here.
#[verifier::opaque]
pub open spec fn source(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 80nat,
{
    if on(t, i, K::COMMAND_WORD) {
        Some(unknown(t, i + 1))
    } else {
        match word(t, i) {
            Some(K::FROM_KW) => from(t, i + 1),
            Some(K::TS_KW) => from(t, i + 1),
            Some(K::ROW_KW) => list(t, i + 1, Item::Field),
            Some(K::SHOW_KW) => if kw(t, i + 1, K::INFO_KW) {
                Some(i + 2)
            } else {
                None
            },
            Some(K::PROMQL_KW) => promql(t, i + 1),
            Some(K::EXPLAIN_KW) => if on(t, i + 1, K::L_PAREN) {
                then(t, query(t, i + 2), K::R_PAREN)
            } else {
                None
            },
            _ => None,
        }
    }
}

/// `(STRING | TEXT)*`, after the name of a command unknown here.
pub open spec fn unknown(t: Seq<Tok>, i: int) -> int
    decreases left(t, i),
{
    if on(t, i, K::STRING_LIT) || on(t, i, K::UNKNOWN_WORD) {
        unknown(t, i + 1)
    } else {
        i
    }
}

/// `source ("," source)* metadata?`, after `FROM` or `TS`; the metadata as
/// `METADATA name, ...` or as 8.19's `[METADATA name, ...]`.
#[verifier::opaque]
pub open spec fn from(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    match list(t, i, Item::Source) {
        Some(e) => if !ahead(t, i, e) {
            None
        } else if kw(t, e, K::METADATA_KW) {
            list(t, e + 1, Item::Metadata)
        } else if on(t, e, K::L_BRACK) && kw(t, e + 1, K::METADATA_KW) {
            then(t, list(t, e + 2, Item::Metadata), K::R_BRACK)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// Whether token `i` is the text of a source that its command does not reserve.
pub open spec fn sourced(t: Seq<Tok>, i: int, which: Reserved) -> bool {
    on(t, i, K::SOURCE_TEXT) && !reserves(which, t, i)
}

/// `index: STRING | (cluster ":")? name ("::" selector)?`, with no selector
/// after `JOIN`.
#[verifier::opaque]
pub open spec fn index(t: Seq<Tok>, i: int, which: Reserved) -> Option<int> {
    if on(t, i, K::STRING_LIT) {
        Some(i + 1)
    } else {
        let n = if on(t, i + 1, K::COLON) {
            i + 2
        } else {
            i
        };
        if !(sourced(t, i, which) && sourced(t, n, which)) {
            None
        } else if which == Reserved::Join || !on(t, n + 1, K::COLON_COLON) {
            Some(n + 1)
        } else if sourced(t, n + 2, which) {
            Some(n + 3)
        } else {
            None
        }
    }
}

/// `subquery: "(" (from | row) ("|" command)* ")"`.
#[verifier::opaque]
pub open spec fn subquery(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if !on(t, i, K::L_PAREN) {
        None
    } else {
        match match word(t, i + 1) {
            Some(K::FROM_KW) => from(t, i + 2),
            Some(K::TS_KW) => from(t, i + 2),
            Some(K::ROW_KW) => list(t, i + 2, Item::Field),
            _ => None,
        } {
            Some(e) => if ahead(t, i, e) {
                then(t, pipeline(t, e), K::R_PAREN)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `promql: (TEXT | STRING | "(" ... ")")+`, its parentheses balanced.
#[verifier::opaque]
pub open spec fn promql(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::PROMQL_WORD) || on(t, i, K::STRING_LIT) || on(t, i, K::L_PAREN) {
        balanced(t, i, 0)
    } else {
        None
    }
}

/// The rest of a PromQL query, `open` parentheses deep.
pub open spec fn balanced(t: Seq<Tok>, i: int, open: int) -> Option<int>
    decreases left(t, i),
{
    if on(t, i, K::PROMQL_WORD) || on(t, i, K::STRING_LIT) {
        balanced(t, i + 1, open)
    } else if on(t, i, K::L_PAREN) {
        balanced(t, i + 1, open + 1)
    } else if on(t, i, K::R_PAREN) && open > 0 {
        balanced(t, i + 1, open - 1)
    } else if open > 0 {
        None
    } else {
        Some(i)
    }
}

// ---- Commands
/// `command: KEYWORD body`, or a command unknown here.
#[verifier::opaque]
pub open spec fn command(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 50nat,
{
    if on(t, i, K::COMMAND_WORD) {
        Some(unknown(t, i + 1))
    } else {
        match word(t, i) {
            Some(k) => body(t, i + 1, k),
            None => None,
        }
    }
}

/// What follows the keyword `k` that starts a command; `None` where it starts none.
#[verifier::opaque]
pub open spec fn body(t: Seq<Tok>, i: int, k: K) -> Option<int>
    decreases left(t, i), 70nat,
{
    match k {
        K::WHERE_KW => expr(t, i, OR as int),
        K::EVAL_KW => list(t, i, Item::Field),
        K::KEEP_KW => list(t, i, Item::Pattern),
        K::DROP_KW => list(t, i, Item::Pattern),
        K::RENAME_KW => list(t, i, Item::Rename),
        K::SORT_KW => list(t, i, Item::Order),
        K::LIMIT_KW => limit(t, i),
        K::STATS_KW => stats(t, i, false),
        K::INLINESTATS_KW => stats(t, i, true),
        K::INLINE_KW => if kw(t, i, K::STATS_KW) {
            stats(t, i + 1, true)
        } else {
            None
        },
        K::DISSECT_KW => dissect(t, i),
        K::GROK_KW => grok(t, i),
        K::ENRICH_KW => enrich(t, i),
        K::MV_EXPAND_KW => name(t, i, Reserved::Nothing),
        K::LOOKUP_KW => join(t, i),
        K::LEFT_KW => join(t, i),
        K::RIGHT_KW => join(t, i),
        K::FULL_KW => join(t, i),
        K::FORK_KW => fork(t, i),
        K::SAMPLE_KW => signed(t, i),
        K::METRICS_INFO_KW => Some(i),
        K::TS_INFO_KW => Some(i),
        K::TS_COLLAPSE_KW => Some(i),
        K::DEDUP_KW => Some(i),
        K::FILLNULL_KW => fill_null(t, i),
        _ => derived(t, i, k),
    }
}

/// [`body`], of the commands that add columns a model or a parser computes.
#[verifier::opaque]
pub open spec fn derived(t: Seq<Tok>, i: int, k: K) -> Option<int>
    decreases left(t, i), 60nat,
{
    match k {
        K::CHANGE_POINT_KW => change_point(t, i),
        K::COMPLETION_KW => completion(t, i),
        K::RERANK_KW => rerank(t, i),
        K::FUSE_KW => fuse(t, i),
        K::URI_PARTS_KW => extract(t, i, false),
        K::REGISTERED_DOMAIN_KW => extract(t, i, false),
        K::USER_AGENT_KW => extract(t, i, true),
        K::IP_LOCATION_KW => extract(t, i, true),
        K::MMR_KW => mmr(t, i),
        K::HIGHLIGHT_KW => highlight(t, i),
        K::DENSE_VECTOR_KW => dense_vector(t, i),
        _ => None,
    }
}

/// `(KEYWORD item ("," item)*)?`, the keyword being `k`.
#[verifier::opaque]
pub open spec fn clause(t: Seq<Tok>, i: int, k: K, which: Item) -> Option<int>
    decreases left(t, i), 31nat,
{
    if kw(t, i, k) {
        list(t, i + 1, which)
    } else {
        Some(i)
    }
}

/// `limit: signed ("BY" expr ("," expr)*)?`.
#[verifier::opaque]
pub open spec fn limit(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    match signed(t, i) {
        Some(e) => if ahead(t, i, e) {
            clause(t, e, K::BY_KW, Item::Expr)
        } else {
            None
        },
        None => None,
    }
}

/// `stats: (aggregate ("," aggregate)*)? ("BY" field ("," field)*)?`; the
/// aggregates are optional unless `required`.
#[verifier::opaque]
pub open spec fn stats(t: Seq<Tok>, i: int, required: bool) -> Option<int>
    decreases left(t, i), 40nat,
{
    if !required && (kw(t, i, K::BY_KW) || ends(t, i)) {
        clause(t, i, K::BY_KW, Item::Field)
    } else {
        match list(t, i, Item::Aggregate) {
            Some(e) => if ahead(t, i, e) {
                clause(t, e, K::BY_KW, Item::Field)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `dissect: primary STRING (option ("," option)*)?`.
#[verifier::opaque]
pub open spec fn dissect(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    match then(t, expr(t, i, CAST as int), K::STRING_LIT) {
        Some(e) => if ahead(t, i, e) && text(t, e) {
            list(t, e, Item::Setting)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `grok: primary STRING ("," STRING)*`.
#[verifier::opaque]
pub open spec fn grok(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    match expr(t, i, CAST as int) {
        Some(e) => if ahead(t, i, e) {
            list(t, e, Item::Text)
        } else {
            None
        },
        None => None,
    }
}

/// `filling: ("+" | "-")? NUMBER | "null" | "true" | "false" | "default" | STRING | PARAM`.
pub open spec fn filling(t: Seq<Tok>, i: int) -> Option<int> {
    if sign(t, i) && on(t, i + 1, K::NUMBER_LIT) {
        Some(i + 2)
    } else if on(t, i, K::NUMBER_LIT) || on(t, i, K::STRING_LIT) || literal(t, i) || value(t, i)
        || kw(t, i, K::DEFAULT_KW) {
        Some(i + 1)
    } else {
        None
    }
}

/// `fill_null: filling "ON" pattern ("," pattern)*`.
#[verifier::opaque]
pub open spec fn fill_null(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    match filling(t, i) {
        Some(e) => if ahead(t, i, e) && kw(t, e, K::ON_KW) {
            list(t, e + 1, Item::Pattern)
        } else {
            None
        },
        None => None,
    }
}

/// `policy: STRING | (MODE ":")? NAME`, the mode, the `:` and the name touching.
#[verifier::opaque]
pub open spec fn policy(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::STRING_LIT) {
        Some(i + 1)
    } else if !on(t, i, K::POLICY_PART) {
        None
    } else if on(t, i + 1, K::COLON) {
        if touching(t, i) && touching(t, i + 1) && on(t, i + 2, K::POLICY_PART) {
            Some(i + 3)
        } else {
            None
        }
    } else if kw(t, i, K::ON_KW) || kw(t, i, K::WITH_KW) {
        None
    } else {
        Some(i + 1)
    }
}

/// `enrich: policy ("ON" pattern)? ("WITH" enriched ("," enriched)*)?`.
#[verifier::opaque]
pub open spec fn enrich(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    match policy(t, i) {
        Some(p) => match if kw(t, p, K::ON_KW) {
            pattern(t, p + 1, Reserved::Enrich)
        } else {
            Some(p)
        } {
            Some(e) => if ahead(t, i, e) && alone(t, e, K::WITH_KW) {
                list(t, e + 1, Item::Enriched)
            } else {
                Some(e)
            },
            None => None,
        },
        None => None,
    }
}

/// `join: "JOIN" index qualified "ON" expr ("," expr)*`, after the kind of join.
#[verifier::opaque]
pub open spec fn join(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    if !kw(t, i, K::JOIN_KW) {
        None
    } else {
        match index(t, i + 1, Reserved::Join) {
            Some(n) => match qualified(t, n) {
                Some(e) => if ahead(t, i, e) && kw(t, e, K::ON_KW) {
                    list(t, e + 1, Item::Expr)
                } else {
                    None
                },
                None => None,
            },
            None => None,
        }
    }
}

/// `("AS"? qualifier)?`: source text, and none of the words of the join.
#[verifier::opaque]
pub open spec fn qualified(t: Seq<Tok>, i: int) -> Option<int> {
    let q = if kw(t, i, K::AS_KW) {
        i + 1
    } else {
        i
    };
    if sourced(t, q, Reserved::Join) && !kw(t, q, K::ON_KW) {
        Some(q + 1)
    } else if q == i {
        Some(i)
    } else {
        None
    }
}

/// `fork: ("(" command ("|" command)* ")")+`.
#[verifier::opaque]
pub open spec fn fork(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 65nat,
{
    if !on(t, i, K::L_PAREN) {
        None
    } else {
        match then(t, commands(t, i + 1), K::R_PAREN) {
            Some(e) => if ahead(t, i, e) && on(t, e, K::L_PAREN) {
                fork(t, e)
            } else {
                Some(e)
            },
            None => None,
        }
    }
}

/// `command ("|" command)*`.
#[verifier::opaque]
pub open spec fn commands(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 55nat,
{
    match command(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::PIPE) {
            commands(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `(KEYWORD name)?`, the keyword being `k`.
#[verifier::opaque]
pub open spec fn named(t: Seq<Tok>, i: int, k: K, which: Reserved) -> Option<int> {
    if kw(t, i, k) {
        name(t, i + 1, which)
    } else {
        Some(i)
    }
}

/// `change_point: name ("ON" name)? ("AS" name "," name)? ("BY" expr ("," expr)*)?`.
#[verifier::opaque]
pub open spec fn change_point(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    match changed(t, i) {
        Some(e) => if ahead(t, i, e) {
            clause(t, e, K::BY_KW, Item::Expr)
        } else {
            None
        },
        None => None,
    }
}

/// [`change_point`], up to its `BY`.
#[verifier::opaque]
pub open spec fn changed(t: Seq<Tok>, i: int) -> Option<int> {
    match name(t, i, Reserved::ChangePoint) {
        Some(e) => match named(t, e, K::ON_KW, Reserved::ChangePoint) {
            Some(f) => if kw(t, f, K::AS_KW) {
                match then(t, name(t, f + 1, Reserved::ChangePoint), K::COMMA) {
                    Some(g) => name(t, g, Reserved::ChangePoint),
                    None => None,
                }
            } else {
                Some(f)
            },
            None => None,
        },
        None => None,
    }
}

/// `completion: target primary ("WITH" (map | name))?`; 8.19 names an endpoint
/// there.
#[verifier::opaque]
pub open spec fn completion(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    let a = target(t, i);
    if !onward(t, i, a) {
        None
    } else {
        match expr(t, a, CAST as int) {
            Some(e) => if !kw(t, e, K::WITH_KW) || on(t, e + 1, K::L_BRACE) {
                parameters(t, e)
            } else if part(t, e + 1, Reserved::Nothing) && !reserved(t, e + 1) {
                Some(e + 2)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `rerank: target constant "ON" field ("," field)* ("WITH" map)?`.
#[verifier::opaque]
pub open spec fn rerank(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    match constant(t, target(t, i)) {
        Some(e) => if ahead(t, i, e) && kw(t, e, K::ON_KW) {
            match list(t, e + 1, Item::Field) {
                Some(f) => parameters(t, f),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// `fuse: method? clause* ("WITH" map)*`.
#[verifier::opaque]
pub open spec fn fuse(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    let a = if text(t, i) && !reserves(Reserved::Fuse, t, i) {
        i + 1
    } else {
        i
    };
    match fused(t, a) {
        Some(e) => maps(t, e),
        None => None,
    }
}

/// `(("SCORE" | "GROUP") "BY" name | "KEY" "BY" name ("," name)*)*`.
#[verifier::opaque]
pub open spec fn fused(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 39nat,
{
    if !(kw(t, i, K::SCORE_KW) || kw(t, i, K::GROUP_KW) || kw(t, i, K::KEY_KW)) {
        Some(i)
    } else if !kw(t, i + 1, K::BY_KW) {
        None
    } else {
        match if kw(t, i, K::KEY_KW) {
            list(t, i + 2, Item::Key)
        } else {
            name(t, i + 2, Reserved::Fuse)
        } {
            Some(e) => if ahead(t, i, e) {
                fused(t, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `extract: name "=" primary ("WITH" map)?`: `URI_PARTS`, `REGISTERED_DOMAIN`,
/// and with parameters `USER_AGENT` and `IP_LOCATION`.
#[verifier::opaque]
pub open spec fn extract(t: Seq<Tok>, i: int, parametric: bool) -> Option<int>
    decreases left(t, i), 40nat,
{
    match then(t, name(t, i, Reserved::Nothing), K::EQ) {
        Some(e) => if ahead(t, i, e) {
            match expr(t, e, CAST as int) {
                Some(f) => if parametric {
                    parameters(t, f)
                } else {
                    Some(f)
                },
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// `("+" | "-")? DIGITS`: a whole number.
pub open spec fn whole(t: Seq<Tok>, i: int) -> Option<int> {
    let n = if sign(t, i) {
        i + 1
    } else {
        i
    };
    if on(t, n, K::NUMBER_LIT) && digits(t[n].text) {
        Some(n + 1)
    } else {
        None
    }
}

/// `mmr: primary? "ON" name "LIMIT" whole ("WITH" map)?`.
#[verifier::opaque]
pub open spec fn mmr(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    match if kw(t, i, K::ON_KW) {
        Some(i)
    } else if reserves(Reserved::Mmr, t, i) {
        None
    } else {
        expr(t, i, CAST as int)
    } {
        Some(e) => if kw(t, e, K::ON_KW) {
            match name(t, e + 1, Reserved::Mmr) {
                Some(f) => if kw(t, f, K::LIMIT_KW) {
                    match whole(t, f + 1) {
                        Some(n) => parameters(t, n),
                        None => None,
                    }
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// `highlight: (identifier "=" STRING)? expr? ("ON" star_pattern ("," star_pattern)*)?
/// ("WITH" map)?`.
#[verifier::opaque]
pub open spec fn highlight(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    match prefix(t, i) {
        Some(a) => if !onward(t, i, a) {
            None
        } else {
            match if kw(t, a, K::ON_KW) || kw(t, a, K::WITH_KW) || ends(t, a) {
                Some(a)
            } else {
                expr(t, a, OR as int)
            } {
                Some(e) => if !onward(t, i, e) {
                    None
                } else {
                    match clause(t, e, K::ON_KW, Item::Starred) {
                        Some(f) => parameters(t, f),
                        None => None,
                    }
                },
                None => None,
            }
        },
        None => None,
    }
}

/// `(identifier "=" STRING)?`.
#[verifier::opaque]
pub open spec fn prefix(t: Seq<Tok>, i: int) -> Option<int> {
    if text(t, i) && on(t, i + 1, K::EQ) && !reserved(t, i) {
        if on(t, i + 2, K::STRING_LIT) {
            Some(i + 3)
        } else {
            None
        }
    } else {
        Some(i)
    }
}

/// `dense_vector: target (name ("," name)*)? ("WITH" map)?`, or with a text
/// `target STRING ("WITH" map)?`, where a suffix takes the fields it names:
/// `suffix = STRING "ON" name ("," name)*`.
#[verifier::opaque]
pub open spec fn dense_vector(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    let a = target(t, i);
    let suffix = !on(t, i, K::PARAM) && on(t, i + 1, K::EQ);
    if !onward(t, i, a) {
        None
    } else {
        match if on(t, a, K::STRING_LIT) {
            if suffix {
                clause(t, a + 1, K::ON_KW, Item::Name)
            } else {
                Some(a + 1)
            }
        } else if kw(t, a, K::WITH_KW) || ends(t, a) {
            Some(a)
        } else {
            list(t, a, Item::Name)
        } {
            Some(e) => parameters(t, e),
            None => None,
        }
    }
}

// ---- Lists
/// `item ("," item)*`.
#[verifier::opaque]
pub open spec fn list(t: Seq<Tok>, i: int, which: Item) -> Option<int>
    decreases left(t, i), 30nat,
{
    match item(t, i, which) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            list(t, e + 1, which)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// One item of a list.
#[verifier::opaque]
pub open spec fn item(t: Seq<Tok>, i: int, which: Item) -> Option<int>
    decreases left(t, i), 29nat,
{
    match which {
        Item::Expr => expr(t, i, OR as int),
        Item::Operand => expr(t, i, COMPARISON as int),
        Item::Field => field(t, i),
        Item::Aggregate => aggregate(t, i),
        Item::Order => order(t, i),
        Item::Source => if on(t, i, K::L_PAREN) {
            subquery(t, i)
        } else {
            index(t, i, Reserved::From)
        },
        _ => plain(t, i, which),
    }
}

/// One item of a list that holds no expression.
#[verifier::opaque]
pub open spec fn plain(t: Seq<Tok>, i: int, which: Item) -> Option<int> {
    match which {
        Item::Metadata => if sourced(t, i, Reserved::From) {
            Some(i + 1)
        } else {
            None
        },
        Item::Pattern => pattern(t, i, Reserved::Nothing),
        Item::Rename => rename(t, i),
        Item::Enriched => enriched(t, i),
        Item::Name => name(t, i, Reserved::Nothing),
        Item::Key => name(t, i, Reserved::Fuse),
        Item::Starred => star_pattern(t, i),
        Item::Text => if on(t, i, K::STRING_LIT) {
            Some(i + 1)
        } else {
            None
        },
        Item::Like => if value(t, i) || on(t, i, K::STRING_LIT) {
            Some(i + 1)
        } else {
            None
        },
        Item::Setting => if text(t, i) && on(t, i + 1, K::EQ) {
            constant(t, i + 2)
        } else {
            None
        },
        _ => None,
    }
}

/// `rename: pattern ("AS" | "=") pattern`.
#[verifier::opaque]
pub open spec fn rename(t: Seq<Tok>, i: int) -> Option<int> {
    match pattern(t, i, Reserved::Rename) {
        Some(e) => if alone(t, e, K::AS_KW) || on(t, e, K::EQ) {
            pattern(t, e + 1, Reserved::Rename)
        } else {
            None
        },
        None => None,
    }
}

/// `enriched: pattern ("=" pattern)?`.
#[verifier::opaque]
pub open spec fn enriched(t: Seq<Tok>, i: int) -> Option<int> {
    match pattern(t, i, Reserved::Enrich) {
        Some(e) => if on(t, e, K::EQ) {
            pattern(t, e + 1, Reserved::Enrich)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `(name "=")?` of a field: no word an expression starts with (`not`), and none
/// that stands for a value or an aggregate (`null`, `first`).
#[verifier::opaque]
pub open spec fn assigned(t: Seq<Tok>, i: int) -> int {
    if literal(t, i) || kw(t, i, K::NOT_KW) || kw(t, i, K::FIRST_KW) || kw(t, i, K::LAST_KW) {
        i
    } else {
        target(t, i)
    }
}

/// `field: (name "=")? expr`.
#[verifier::opaque]
pub open spec fn field(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 27nat,
{
    let a = assigned(t, i);
    if onward(t, i, a) {
        expr(t, a, OR as int)
    } else {
        None
    }
}

/// `aggregate: field ("WHERE" expr)?`.
#[verifier::opaque]
pub open spec fn aggregate(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    match field(t, i) {
        Some(e) => if ahead(t, i, e) && kw(t, e, K::WHERE_KW) {
            expr(t, e + 1, OR as int)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `order: expr ("ASC" | "DESC")? ("NULLS" ("FIRST" | "LAST"))?`.
#[verifier::opaque]
pub open spec fn order(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    match expr(t, i, OR as int) {
        Some(e) => {
            let d = if kw(t, e, K::ASC_KW) || kw(t, e, K::DESC_KW) {
                e + 1
            } else {
                e
            };
            if !kw(t, d, K::NULLS_KW) {
                Some(d)
            } else if kw(t, d + 1, K::FIRST_KW) || kw(t, d + 1, K::LAST_KW) {
                Some(d + 2)
            } else {
                None
            }
        },
        None => None,
    }
}

// ---- Expressions
/// The level of the operator that starts at `i`; 0 for none. The predicates
/// (`in`, `is null`, `like`, `rlike`) are operators of a condition.
#[verifier::opaque]
pub open spec fn operator(t: Seq<Tok>, i: int) -> int {
    if kw(t, i, K::OR_KW) {
        OR as int
    } else if kw(t, i, K::AND_KW) {
        AND as int
    } else if within(t, i) || kw(t, i, K::IS_KW) || like(t, i) {
        CONDITION as int
    } else if on(t, i, K::EQ_EQ) || on(t, i, K::NOT_EQ) || on(t, i, K::LT) || on(t, i, K::LT_EQ)
        || on(t, i, K::GT) || on(t, i, K::GT_EQ) {
        COMPARISON as int
    } else if sign(t, i) {
        ADDITIVE as int
    } else if on(t, i, K::STAR_TOKEN) || on(t, i, K::SLASH) || on(t, i, K::PERCENT) {
        MULTIPLICATIVE as int
    } else {
        0
    }
}

/// Whether token `i` is a `not` before an operator.
pub open spec fn negated(t: Seq<Tok>, i: int) -> bool {
    kw(t, i, K::NOT_KW)
}

/// What follows an operator at `i` that a `not` may negate.
pub open spec fn after(t: Seq<Tok>, i: int) -> int {
    if negated(t, i) {
        i + 2
    } else {
        i + 1
    }
}

/// Whether `"not"? "in"` starts at `i`.
pub open spec fn within(t: Seq<Tok>, i: int) -> bool {
    kw(t, i, K::IN_KW) || negated(t, i) && kw(t, i + 1, K::IN_KW)
}

/// Whether `"not"? ("like" | "rlike")` starts at `i`.
pub open spec fn like(t: Seq<Tok>, i: int) -> bool {
    kw(t, i, K::LIKE_KW) || kw(t, i, K::RLIKE_KW) || negated(t, i) && (kw(t, i + 1, K::LIKE_KW)
        || kw(t, i + 1, K::RLIKE_KW))
}

/// Whether `( FROM ...`, `( TS ...` or `( ROW ...` starts at `i`.
pub open spec fn queried(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::L_PAREN) && (kw(t, i + 1, K::FROM_KW) || kw(t, i + 1, K::TS_KW) || kw(
        t,
        i + 1,
        K::ROW_KW,
    ))
}

/// An expression whose operators are all at `level` or tighter:
///
/// - `or: and ("or" and)*`, and so `and`, `+ -` and `* / %`;
/// - `condition: "not" condition | tuple | primary ":" signed | comparison predicate?`;
/// - `comparison: additive (COMPARISON_OP additive)?`: not associative;
/// - `unary: ("+" | "-") unary | primary`;
/// - `primary: atom ("::" TYPE)*`.
///
/// The levels are the parser's constants.
#[verifier::opaque]
pub open spec fn expr(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), 20 - level,
    when OR <= level <= CAST
{
    if level == CAST {
        match atom(t, i) {
            Some(e) => casts(t, e),
            None => None,
        }
    } else if level == UNARY {
        if sign(t, i) {
            expr(t, i + 1, UNARY as int)
        } else {
            expr(t, i, CAST as int)
        }
    } else if level == CONDITION && special(t, i) {
        conditional(t, i)
    } else {
        match expr(t, i, level + 1) {
            Some(e) => if ahead(t, i, e) {
                if level == CONDITION {
                    predicate(t, e)
                } else if level == COMPARISON {
                    comparison(t, e)
                } else {
                    run(t, e, level)
                }
            } else {
                None
            },
            None => None,
        }
    }
}

/// Whether what starts at `i` is a condition of its own, which no operator
/// tighter than `and` follows: a `not`, a tuple or a match.
#[verifier::opaque]
pub open spec fn special(t: Seq<Tok>, i: int) -> bool
    decreases left(t, i), 13nat,
{
    kw(t, i, K::NOT_KW) || tupled(t, i) is Some || match expr(t, i, CAST as int) {
        Some(e) => on(t, e, K::COLON),
        None => false,
    }
}

/// Where the `,` after the first value of a tuple is, if one starts at `i`:
/// `"(" comparison ","`, the comparison being all there is before the `,`. A
/// `not` starts a condition there, not a value.
#[verifier::opaque]
pub open spec fn tupled(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::L_PAREN) && !kw(t, i + 1, K::NOT_KW) {
        match expr(t, i + 1, OR as int) {
            Some(e) => if on(t, e, K::COMMA) && expr(t, i + 1, COMPARISON as int) == Some(e) {
                Some(e)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `tuple: "(" comparison ("," comparison)+ ")"`, which only `in` or `not in`
/// follows.
#[verifier::opaque]
pub open spec fn tuple(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    match tupled(t, i) {
        Some(c) => if ahead(t, i, c) {
            match then(t, list(t, c + 1, Item::Operand), K::R_PAREN) {
                Some(e) => if within(t, e) {
                    Some(e)
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// `"not" condition | tuple "not"? "in" subquery | primary ":" signed`.
#[verifier::opaque]
pub open spec fn conditional(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    if kw(t, i, K::NOT_KW) {
        expr(t, i + 1, CONDITION as int)
    } else if tupled(t, i) is Some {
        match tuple(t, i) {
            Some(e) => if ahead(t, i, e) && queried(t, after(t, e)) {
                subquery(t, after(t, e))
            } else {
                None
            },
            None => None,
        }
    } else {
        match expr(t, i, CAST as int) {
            Some(e) => signed(t, e + 1),
            None => None,
        }
    }
}

/// `(OPERATOR operand)*` after a first operand, the operators of `level`.
#[verifier::opaque]
pub open spec fn run(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), 0nat,
    when OR <= level < UNARY
    via run_ends
{
    if operator(t, i) == level {
        match expr(t, i + 1, level + 1) {
            Some(e) => if ahead(t, i, e) {
                run(t, e, level)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

#[via_fn]
proof fn run_ends(t: Seq<Tok>, i: int, level: int) {
    reveal(operator);
}

/// `(COMPARISON_OP additive)?` after the left side.
#[verifier::opaque]
pub open spec fn comparison(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
    via comparison_ends
{
    if operator(t, i) == COMPARISON {
        match expr(t, i + 1, ADDITIVE as int) {
            Some(e) => if ahead(t, i, e) {
                Some(e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

#[via_fn]
proof fn comparison_ends(t: Seq<Tok>, i: int) {
    reveal(operator);
}

/// `("not"? "in" values | "is" "not"? "null" | "not"? ("like" | "rlike") patterns)?`
/// after a comparison.
#[verifier::opaque]
pub open spec fn predicate(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if operator(t, i) != CONDITION {
        Some(i)
    } else {
        match test(t, i) {
            Some(e) => if ahead(t, i, e) {
                Some(e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// [`predicate`], at its operator.
#[verifier::opaque]
pub open spec fn test(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if within(t, i) {
        values(t, after(t, i))
    } else if kw(t, i, K::IS_KW) {
        let n = if kw(t, i + 1, K::NOT_KW) {
            i + 2
        } else {
            i + 1
        };
        if kw(t, n, K::NULL_KW) {
            Some(n + 1)
        } else {
            None
        }
    } else if like(t, i) {
        patterns(t, after(t, i))
    } else {
        None
    }
}

/// `values: subquery | "(" comparison ("," comparison)* ")"`.
#[verifier::opaque]
pub open spec fn values(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if queried(t, i) {
        subquery(t, i)
    } else if on(t, i, K::L_PAREN) {
        then(t, list(t, i + 1, Item::Operand), K::R_PAREN)
    } else {
        None
    }
}

/// Whether a list of patterns starts at `i`, and no primary expression in
/// parentheses: a string or a parameter, and a `,` or an end that no cast follows.
pub open spec fn listing(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::L_PAREN) && (on(t, i + 1, K::STRING_LIT) || value(t, i + 1)) && (on(
        t,
        i + 2,
        K::COMMA,
    ) || on(t, i + 2, K::R_PAREN) && !on(t, i + 3, K::COLON_COLON))
}

/// `patterns: "(" (STRING | PARAM) ("," (STRING | PARAM))* ")" | primary`.
#[verifier::opaque]
pub open spec fn patterns(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 20nat,
{
    if listing(t, i) {
        then(t, list(t, i + 1, Item::Like), K::R_PAREN)
    } else {
        expr(t, i, CAST as int)
    }
}

/// `("::" TYPE)*`.
pub open spec fn casts(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if !on(t, i, K::COLON_COLON) {
        Some(i)
    } else if text(t, i + 1) {
        casts(t, i + 2)
    } else {
        None
    }
}

/// `atom: "(" expr ")" | constant | FUNCTION "(" arguments ")" | PARAM | name`.
/// `first` and `last` name functions alone.
#[verifier::opaque]
pub open spec fn atom(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 5nat,
{
    if on(t, i, K::L_PAREN) {
        then(t, expr(t, i + 1, OR as int), K::R_PAREN)
    } else if on(t, i, K::NUMBER_LIT) || on(t, i, K::STRING_LIT) || on(t, i, K::L_BRACK) || literal(
        t,
        i,
    ) {
        constant(t, i)
    } else if (on(t, i, K::WORD) || on(t, i, K::QUOTED_IDENT) || on(t, i, K::PARAM)) && on(
        t,
        i + 1,
        K::L_PAREN,
    ) {
        then(t, arguments(t, i + 2), K::R_PAREN)
    } else if kw(t, i, K::FIRST_KW) || kw(t, i, K::LAST_KW) {
        None
    } else {
        name(t, i, Reserved::Nothing)
    }
}

/// `arguments: "*" | (expr ("," expr)* ("," map)?)?`.
#[verifier::opaque]
pub open spec fn arguments(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 31nat,
{
    if on(t, i, K::STAR_TOKEN) {
        Some(i + 1)
    } else if on(t, i, K::R_PAREN) {
        Some(i)
    } else {
        passed(t, i)
    }
}

/// `expr ("," expr)* ("," map)?`.
#[verifier::opaque]
pub open spec fn passed(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    match expr(t, i, OR as int) {
        Some(e) => if !(ahead(t, i, e) && on(t, e, K::COMMA)) {
            Some(e)
        } else if on(t, e + 1, K::L_BRACE) {
            map(t, e + 1)
        } else {
            passed(t, e + 1)
        },
        None => None,
    }
}

// ---- The levels, climbed as the parser does
/// What may follow an operand of level `level + 1`, at `level` itself.
pub open spec fn tail(t: Seq<Tok>, i: int, level: int) -> Option<int> {
    if level == CONDITION {
        predicate(t, i)
    } else if level == COMPARISON {
        comparison(t, i)
    } else {
        run(t, i, level)
    }
}

/// What may follow an operand of level `ceiling + 1` in an expression of level
/// `level`: each level's operators, from the tightest.
pub open spec fn rest(t: Seq<Tok>, i: int, level: int, ceiling: int) -> Option<int>
    decreases ceiling,
{
    if ceiling < level || ceiling < OR {
        Some(i)
    } else {
        match tail(t, i, ceiling) {
            Some(e) => rest(t, e, level, ceiling - 1),
            None => None,
        }
    }
}

/// The operators of a level go on, never back.
pub proof fn lemma_tail_ahead(t: Seq<Tok>, i: int, level: int)
    requires
        OR <= level < UNARY,
        0 <= i <= t.len(),
    ensures
        tail(t, i, level) matches Some(e) ==> i <= e <= t.len(),
    decreases left(t, i),
{
    reveal(run);
    reveal(expr);
    reveal(comparison);
    reveal(predicate);
    reveal(test);
    if level != CONDITION && level != COMPARISON && operator(t, i) == level {
        if let Some(e) = expr(t, i + 1, level + 1) {
            if ahead(t, i, e) {
                lemma_tail_ahead(t, e, level);
            }
        }
    }
}

/// An expression is its tightest part and what may follow it.
pub proof fn lemma_climb(t: Seq<Tok>, i: int, level: int, ceiling: int)
    requires
        OR <= level <= UNARY,
        level - 1 <= ceiling < UNARY,
        level <= CONDITION && ceiling >= CONDITION ==> !special(t, i),
        0 <= i,
        expr(t, i, ceiling + 1) matches Some(e) ==> ahead(t, i, e),
    ensures
        expr(t, i, level) == match expr(t, i, ceiling + 1) {
            Some(e) => rest(t, e, level, ceiling),
            None => None,
        },
    decreases ceiling,
{
    reveal(expr);
    reveal(atom);
    reveal(comparison);
    reveal(conditional);
    reveal(predicate);
    reveal(run);
    reveal(special);
    if ceiling >= level {
        if let Some(e) = expr(t, i, ceiling + 1) {
            lemma_tail_ahead(t, e, ceiling);
        }
        assert(expr(t, i, ceiling) == match expr(t, i, ceiling + 1) {
            Some(e) => tail(t, e, ceiling),
            None => None,
        });
        lemma_climb(t, i, level, ceiling - 1);
    }
}

/// What an expression of `level` at `i` starts with, before any binary
/// operator: a condition of its own where one may stand, or an operand.
pub open spec fn tightest(t: Seq<Tok>, i: int, level: int) -> Option<int> {
    if level <= CONDITION && special(t, i) {
        conditional(t, i)
    } else {
        expr(t, i, UNARY as int)
    }
}

/// The loosest level that may follow [`tightest`], and all below it.
pub open spec fn ceiling(t: Seq<Tok>, i: int, level: int) -> int {
    if level <= CONDITION && special(t, i) {
        AND as int
    } else {
        MULTIPLICATIVE as int
    }
}

/// An expression is [`tightest`], and what may follow it.
pub proof fn lemma_tightest(t: Seq<Tok>, i: int, level: int)
    requires
        OR <= level <= UNARY,
        0 <= i,
        tightest(t, i, level) matches Some(e) ==> ahead(t, i, e),
    ensures
        expr(t, i, level) == match tightest(t, i, level) {
            Some(e) => rest(t, e, level, ceiling(t, i, level)),
            None => None,
        },
{
    reveal(expr);
    reveal(special);
    reveal(conditional);
    if level > CONDITION || !special(t, i) {
        lemma_climb(t, i, level, MULTIPLICATIVE as int);
    } else if level < CONDITION {
        lemma_climb(t, i, level, AND as int);
    }
}

/// The value a condition of its own starts with, if one does: what stands before the `:` of a
/// match. A tuple starts with none.
pub proof fn lemma_special(t: Seq<Tok>, i: int)
    requires
        0 <= i,
        special(t, i),
        !kw(t, i, K::NOT_KW),
        tupled(t, i) is None ==> (expr(t, i, CAST as int) matches Some(e) ==> ahead(t, i, e)),
    ensures
        expr(t, i, COMPARISON as int) matches Some(e) ==> tupled(t, i) is None && expr(
            t,
            i,
            CAST as int,
        ) == Some(e),
{
    reveal(special);
    reveal(expr);
    reveal(tupled);
    reveal(atom);
    reveal(comparison);
    reveal(conditional);
    reveal(predicate);
    reveal(run);
    reveal(arguments);
    if sign(t, i) {
        lemma_sign(t, i);
    }
    if tupled(t, i) is Some {
        assert(atom(t, i) is None);
    }
    assert(expr(t, i, UNARY as int) == expr(t, i, CAST as int));
    lemma_tightest(t, i, COMPARISON as int);
    if let Some(e) = expr(t, i, UNARY as int) {
        reveal(operator);
        lemma_rest_skip(t, e, COMPARISON as int, MULTIPLICATIVE as int, 0);
    }
}

/// No operator of the levels from `level` to `ceiling`: the expression ends,
/// and a level with none is passed over.
pub proof fn lemma_rest_skip(t: Seq<Tok>, i: int, level: int, ceiling: int, next: int)
    requires
        OR <= level,
        next <= ceiling < UNARY,
        operator(t, i) <= next || operator(t, i) > ceiling,
    ensures
        rest(t, i, level, ceiling) == rest(t, i, level, next),
    decreases ceiling - next,
{
    reveal(run);
    reveal(comparison);
    reveal(predicate);
    if ceiling > next && ceiling >= level {
        lemma_rest_skip(t, i, level, ceiling - 1, next);
    }
}

/// A command is its keyword and [`body`]: the rule unfolded, for a proof that needs no more of it.
pub proof fn lemma_command(t: Seq<Tok>, i: int)
    ensures
        command(t, i) == (if on(t, i, K::COMMAND_WORD) {
            Some(unknown(t, i + 1))
        } else {
            match word(t, i) {
                Some(k) => body(t, i + 1, k),
                None => None,
            }
        }),
{
    reveal(command);
    reveal(body);
}

/// A predicate is its operator and what that takes: the rule unfolded, for a proof that needs no more of it.
pub proof fn lemma_test(t: Seq<Tok>, i: int)
    ensures
        test(t, i) == (if within(t, i) {
            values(t, after(t, i))
        } else if kw(t, i, K::IS_KW) {
            let n = if kw(t, i + 1, K::NOT_KW) {
                i + 2
            } else {
                i + 1
            };
            if kw(t, n, K::NULL_KW) {
                Some(n + 1)
            } else {
                None
            }
        } else if like(t, i) {
            patterns(t, after(t, i))
        } else {
            None
        }),
{
    reveal(test);
    reveal(patterns);
    reveal(values);
}

/// How an expression starts, by its first token: the rules unfolded, for a proof that needs no
/// more of them.
pub proof fn lemma_starts(t: Seq<Tok>, i: int)
    ensures
        kw(t, i, K::NOT_KW) ==> special(t, i) && conditional(t, i) == expr(
            t,
            i + 1,
            CONDITION as int,
        ),
        !on(t, i, K::L_PAREN) ==> tupled(t, i) is None,
        tupled(t, i) is None ==> tuple(t, i) is None,
        tuple(t, i) matches Some(e) ==> within(t, e),
        !sign(t, i) ==> expr(t, i, CAST as int) == expr(t, i, UNARY as int),
        !sign(t, i) ==> expr(t, i, UNARY as int) == match atom(t, i) {
            Some(e) => casts(t, e),
            None => None,
        },
        !kw(t, i, K::NOT_KW) && !sign(t, i) && tupled(t, i) is None ==> {
            &&& special(t, i) == (expr(t, i, UNARY as int) matches Some(e) && on(t, e, K::COLON))
            &&& conditional(t, i) == match expr(t, i, UNARY as int) {
                Some(e) => signed(t, e + 1),
                None => None,
            }
        },
        !kw(t, i, K::NOT_KW) && tupled(t, i) is Some ==> special(t, i) && conditional(t, i)
            == match tuple(t, i) {
            Some(e) => if ahead(t, i, e) && queried(t, after(t, e)) {
                subquery(t, after(t, e))
            } else {
                None
            },
            None => None,
        },
{
    reveal(tuple);
    reveal(special);
    reveal(expr);
    reveal(tupled);
    reveal(conditional);
    reveal(subquery);
    reveal(tuple);
    reveal(atom);
    reveal(comparison);
    reveal(predicate);
    reveal(run);
    reveal(arguments);
    reveal(name);
}

/// No condition of its own starts with a sign.
pub proof fn lemma_sign(t: Seq<Tok>, i: int)
    requires
        sign(t, i),
    ensures
        !special(t, i),
        expr(t, i, UNARY as int) == expr(t, i + 1, UNARY as int),
{
    reveal(special);
    reveal(expr);
    reveal(tupled);
    reveal(atom);
    reveal(comparison);
    reveal(conditional);
    reveal(predicate);
    reveal(run);
    reveal(arguments);
    reveal(name);
    assert(!literal(t, i));
    assert(!text(t, i));
    assert(name(t, i, Reserved::Nothing) is None);
    assert(atom(t, i) is None);
    assert(expr(t, i, CAST as int) is None);
    assert(tupled(t, i) is None);
}

} // verus!
