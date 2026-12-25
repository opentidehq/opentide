//! The grammar of a rule body and of a hunt (s1ql-1.0, "Grammar"), as the specification the
//! parser is proved equal to: each rule is a reader, from where it starts to
//! where it ends (`None` when the tokens there are not one).
//!
//! It is read by a proof run alone. The rules read significant tokens:
//! `tokens_in` of the source's `lexemes_of`. A rule goes on after another only
//! where that one read a token, which the guards `ahead` say to Verus, so that
//! the rules terminate; every rule reads one, so they refuse nothing.
//!
//! What the grammar reads and the checks refuse later is read here too: a `not`
//! before a word operator, a backtick, a string in `any(…)`, an index, an
//! operator of S1QL 1.0, a pipeline in the parentheses of a `let`.
//!
//! The rules of an expression are one set for both profiles. What a hunt reads
//! otherwise hangs on where the expression stands, which every rule is given as
//! `x` ([`Ctx`]): the profile, the words of the stage that end it, and whether
//! the stage computes values.

use crate::parser::{Ctx, Words};
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Cursor, Tok, touching};
use vstd::prelude::*;

verus! {

/// Whether token `i` is a `kind`: past the last, none is.
pub open spec fn on(t: Seq<Tok>, i: int, kind: K) -> bool {
    0 <= i < t.len() && t[i].kind.0 == kind.code()
}

/// Whether the kind of token `i` is one of `set`.
pub open spec fn on_any(t: Seq<Tok>, i: int, set: ISet<u16>) -> bool {
    0 <= i < t.len() && set.contains(t[i].kind.0)
}

/// Whether a rule from `i` to `end` read a token.
pub open spec fn ahead(t: Seq<Tok>, i: int, end: int) -> bool {
    0 <= i < end <= t.len()
}

/// How many tokens are left at `i`.
pub open spec fn left(t: Seq<Tok>, i: int) -> nat {
    if 0 <= i <= t.len() {
        (t.len() - i) as nat
    } else {
        0
    }
}

// ---- Words
/// `c`, in lower case when it is an ASCII letter.
pub open spec fn lower(c: char) -> char {
    if 'A' <= c <= 'Z' {
        ((c as u8) + 32) as char
    } else {
        c
    }
}

/// Whether `text` is `word`, in any case.
#[verifier::opaque]
pub open spec fn is(text: Seq<char>, word: Seq<char>) -> bool {
    text.map_values(|c: char| lower(c)) == word.map_values(|c: char| lower(c))
}

/// `text` up to its first colon.
pub open spec fn stem(text: Seq<char>) -> Seq<char>
    decreases text.len(),
{
    if text.len() == 0 || text[0] == ':' {
        seq![]
    } else {
        seq![text[0]] + stem(text.skip(1))
    }
}

/// Whether token `i` is a name that starts with a dot, touching what is before
/// it: a segment that goes on from there.
pub open spec fn segment(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) && t[i].text.len() > 0 && t[i].text[0] == '.' && touching(t, i - 1)
}

/// Whether token `i` is a name whose `(` touches it.
pub open spec fn calls(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) && touching(t, i) && on(t, i + 1, K::L_PAREN)
}

// ---- The sets
/// The kinds no rule sees: white space, comments, and the end's own kind.
pub open spec fn unread() -> ISet<u16> {
    ISet::new(|k: u16| k == K::WHITESPACE.code() || k == K::COMMENT.code() || k == K::EOF.code())
}

/// The tokens a term starts with after an operand, where `-` is a subtraction
/// and `*` a multiplication.
pub open spec fn terms() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::IDENT.code() || k == K::BACKTICK_NAME.code() || k == K::SHORTCUT.code() || k
                == K::BAD_NUMBER.code() || k == K::REGEX_STRING.code() || k == K::NULL_KW.code()
                || k == K::NOT_KW.code() || k == K::BANG.code() || k == K::L_PAREN.code() || k
                == K::ERROR_TOKEN.code() || literals().contains(k),
    )
}

/// The tokens an operand starts with. A `BAD_NUMBER` and an `ERROR_TOKEN` start
/// one that has no reading.
pub open spec fn operands() -> ISet<u16> {
    ISet::new(|k: u16| terms().contains(k) || k == K::MINUS.code() || k == K::STAR.code())
}

/// The strings.
pub open spec fn strings() -> ISet<u16> {
    ISet::new(
        |k: u16| k == K::STRING.code() || k == K::RAW_STRING.code() || k == K::TRIPLE_STRING.code(),
    )
}

/// The literals a list holds.
pub open spec fn literals() -> ISet<u16> {
    ISet::new(
        |k: u16|
            strings().contains(k) || k == K::NUMBER.code() || k == K::TRUE_KW.code() || k
                == K::FALSE_KW.code(),
    )
}

/// Whether the token before `i` is a `)` or a `]`, which a path (`.name`) goes on from.
pub open spec fn bracketed(t: Seq<Tok>, i: int) -> bool {
    on(t, i - 1, K::R_PAREN) || on(t, i - 1, K::R_BRACK)
}

/// The operands of one token.
pub open spec fn singles() -> ISet<u16> {
    ISet::new(
        |k: u16|
            literals().contains(k) || k == K::NULL_KW.code() || k == K::SHORTCUT.code() || k
                == K::REGEX_STRING.code() || k == K::STAR.code(),
    )
}

/// `in`, `contains`, `matches`, `starts_with`, `ends_with`.
pub open spec fn words() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::IN_KW.code() || k == K::CONTAINS_KW.code() || k == K::MATCHES_KW.code() || k
                == K::STARTS_WITH_KW.code() || k == K::ENDS_WITH_KW.code(),
    )
}

/// The comparison operators that are symbols.
pub open spec fn symbols() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::EQ.code() || k == K::EQ_EQ.code() || k == K::EQ_ANYCASE.code() || k
                == K::BANG_EQ.code() || k == K::LT.code() || k == K::LT_EQ.code() || k
                == K::GT.code() || k == K::GT_EQ.code(),
    )
}

/// The prefix operators.
pub open spec fn prefixes() -> ISet<u16> {
    ISet::new(|k: u16| k == K::BANG.code() || k == K::NOT_KW.code() || k == K::MINUS.code())
}

/// What stands between the brackets of an accessor.
pub open spec fn keys() -> ISet<u16> {
    ISet::new(|k: u16| strings().contains(k) || k == K::STAR.code() || k == K::NUMBER.code())
}

// ---- Where an expression stands
/// The filter a hunt starts with, or a rule body.
pub open spec fn initial(search: bool) -> Ctx {
    Ctx { search, stops: Words::Nothing, computes: false, names: false }
}

/// In parentheses, where the words of the stage are names again.
pub open spec fn free(x: Ctx) -> Ctx {
    Ctx { stops: Words::Nothing, ..x }
}

/// In the arguments of a call, which the `where` of an aggregate ends.
pub open spec fn args(x: Ctx) -> Ctx {
    Ctx {
        stops: if x.computes {
            Words::Where
        } else {
            Words::Nothing
        },
        ..x
    }
}

/// Whether token `i` is the name `text`, in any case.
pub open spec fn word(t: Seq<Tok>, i: int, text: Seq<char>) -> bool {
    on(t, i, K::IDENT) && is(t[i].text, text)
}

/// Whether token `i` is one of the words that end an expression.
#[verifier::opaque]
pub open spec fn stops(words: Words, t: Seq<Tok>, i: int) -> bool {
    match words {
        Words::Nothing => false,
        Words::By => word(t, i, "by"@),
        Words::Direction => word(t, i, "asc"@) || word(t, i, "desc"@),
        Words::Where => word(t, i, "where"@),
        Words::Transpose => word(t, i, "on"@) || word(t, i, "with_totals"@) || word(t, i, "limit"@),
    }
}

/// Whether an operand starts at `i`: in a hunt also at a `+`, and at an operator
/// word that is a name.
pub open spec fn starts(x: Ctx, t: Seq<Tok>, i: int) -> bool {
    on_any(t, i, operands()) || x.search && (on(t, i, K::PLUS) || word_name(t, i))
}

/// Whether the operator word at `i` is a name (`let matches = 1`): it has no
/// modifier, and no value follows it.
#[verifier::opaque]
pub open spec fn word_name(t: Seq<Tok>, i: int) -> bool {
    on_any(t, i, words()) && !t[i].text.contains(':') && !(on_any(t, i + 1, terms()) || on(
        t,
        i + 1,
        K::MINUS,
    ))
}

// ---- The query
/// `query`, whole.
pub open spec fn accepts(search: bool, t: Seq<Tok>) -> bool {
    query(initial(search), t, 0) == Some(t.len() as int)
}

/// `query: expr?`, and in a hunt `query: expr? stage*`.
#[verifier::opaque]
pub open spec fn query(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 16nat,
{
    match filter(x, t, i) {
        Some(e) => if x.search {
            if on(t, e, K::PIPE) && 0 <= i <= e {
                stages(t, e)
            } else {
                Some(e)
            }
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `expr?`.
pub open spec fn filter(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 11nat,
{
    if starts(x, t, i) {
        expr(x, t, i)
    } else {
        Some(i)
    }
}

/// `expr`, where one can start.
pub open spec fn expr_at(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 11nat,
{
    if starts(x, t, i) {
        expr(x, t, i)
    } else {
        None
    }
}

/// `expr: or_expr ("?" expr ":" expr)?`.
pub open spec fn expr(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 10nat,
{
    match binary(x, t, i, OR as int) {
        Some(e) => if on(t, e, K::QUESTION) && ahead(t, i, e) {
            branches(x, t, e)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `"?" expr ":" expr`, at the `?`.
pub open spec fn branches(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 12nat,
{
    if !on(t, i, K::QUESTION) {
        None
    } else {
        match expr_at(x, t, i + 1) {
            Some(e) => if on(t, e, K::COLON) && ahead(t, i, e) {
                expr_at(x, t, e + 1)
            } else {
                None
            },
            None => None,
        }
    }
}

// ---- The binary levels, loosest first
pub const OR: u8 = 1;

pub const AND: u8 = 2;

pub const CMP: u8 = 3;

pub const ADD: u8 = 4;

pub const MUL: u8 = 5;

/// The level of the operator at `i`, or of the term that follows an operand (the
/// juxtaposition that is AND), as the number above; `0` where neither stands.
pub open spec fn level(x: Ctx, t: Seq<Tok>, i: int) -> int {
    if on(t, i, K::OR_KW) || on(t, i, K::PIPE_PIPE) {
        1
    } else if and_at(t, i) {
        2
    } else if on(t, i, K::PLUS) || on(t, i, K::MINUS) {
        4
    } else if on(t, i, K::STAR) && searches(t, i + 1) {
        2
    } else if on(t, i, K::STAR) || on(t, i, K::SLASH) || on(t, i, K::PERCENT) {
        5
    } else if compares(t, i) {
        3
    } else if on_any(t, i, terms()) && !stops(x.stops, t, i) {
        2
    } else {
        0
    }
}

/// Whether token `i` is `"and" | "&&"`.
pub open spec fn and_at(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::AND_KW) || on(t, i, K::AMP_AMP)
}

/// Whether token `i` is the `contains` or `matches` that makes the `*` before it
/// an all-fields search, whatever its modifier.
#[verifier::opaque]
pub open spec fn searches(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::CONTAINS_KW) || on(t, i, K::MATCHES_KW) || on(t, i, K::BAD_MODIFIER) && (is(
        stem(t[i].text),
        "contains"@,
    ) || is(stem(t[i].text), "matches"@))
}

/// Whether a comparison operator is at `i`, or the `not` before a word operator.
#[verifier::opaque]
pub open spec fn compares(t: Seq<Tok>, i: int) -> bool {
    on_any(t, i, symbols()) || listed(t, i) || on(t, i, K::BAD_MODIFIER) || on(t, i, K::NOT_KW)
        && on_any(t, i + 1, words())
}

/// Whether token `i` is an operator that takes a list.
pub open spec fn listed(t: Seq<Tok>, i: int) -> bool {
    on_any(t, i, words()) || on(t, i, K::LEGACY_OPERATOR)
}

/// The rule of the level `n`:
/// `or_expr: and_expr (or_op and_expr)*`,
/// `and_expr: comparison (and_op? comparison)*`,
/// `comparison: additive (cmp_op operand)?`,
/// `additive: multiplicative (("+" | "-") multiplicative)*`,
/// `multiplicative: prefix (("*" | "/" | "%") prefix)*`.
pub open spec fn binary(x: Ctx, t: Seq<Tok>, i: int, n: int) -> Option<int>
    decreases
            left(t, i),
            if OR <= n <= MUL {
                (9 - n) as nat
            } else {
                3
            },
{
    if n < OR {
        None
    } else if n > MUL {
        match prefix(x, t, i) {
            Some(e) => if ahead(t, i, e) {
                Some(e)
            } else {
                None
            },
            None => None,
        }
    } else {
        match binary(x, t, i, n + 1) {
            Some(e) => if ahead(t, i, e) {
                tail(x, t, i, e, n)
            } else {
                None
            },
            None => None,
        }
    }
}

/// What follows the first operand of the level `n`: a run of its operators, each
/// with an operand, or the one operator of a comparison. That operand starts at `s`.
pub open spec fn tail(x: Ctx, t: Seq<Tok>, s: int, i: int, n: int) -> Option<int>
    decreases left(t, i), 9nat,
{
    if n < OR || level(x, t, i) != n {
        Some(i)
    } else if n == CMP {
        comparison(x, t, s, i)
    } else {
        let next = operand_at(t, i, n);
        if starts(x, t, next) {
            match binary(x, t, next, n + 1) {
                Some(e) => if ahead(t, i, e) {
                    tail(x, t, s, e, n)
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        }
    }
}

/// Where the operand after `i` starts, in a run of the level `n`: past the
/// operator, or at once for the juxtaposition that is AND.
pub open spec fn operand_at(t: Seq<Tok>, i: int, n: int) -> int {
    if n == AND && !and_at(t, i) {
        i
    } else {
        i + 1
    }
}

/// `"not"? cmp_op (list | additive)`: a list after a word operator only. In a hunt
/// `in` also takes a subquery, after one field name, which starts at `s`.
pub open spec fn comparison(x: Ctx, t: Seq<Tok>, s: int, i: int) -> Option<int>
    decreases left(t, i), 8nat,
{
    let at = if on(t, i, K::NOT_KW) {
        i + 1
    } else {
        i
    };
    if on(t, at, K::BAD_MODIFIER) || !(0 <= i <= at < t.len()) {
        None
    } else if listed(t, at) && on(t, at + 1, K::L_PAREN) {
        if x.search && on(t, at, K::IN_KW) && opens_subquery(t, at + 1) {
            if lone_field(x, t, s, i) {
                subquery(t, at + 1)
            } else {
                None
            }
        } else {
            items(t, at + 2)
        }
    } else if starts(x, t, at + 1) {
        binary(x, t, at + 1, ADD as int)
    } else {
        None
    }
}

/// Whether the `(` at `i`, after `in`, opens a subquery and not a list: a list is a
/// literal and then `,` or `)`.
#[verifier::opaque]
pub open spec fn opens_subquery(t: Seq<Tok>, i: int) -> bool {
    let signed = if on(t, i + 1, K::MINUS) {
        1int
    } else {
        0
    };
    if on(t, i + 1, K::PIPE) {
        true
    } else if on_any(t, i + 1 + signed, literals()) {
        on_any(t, i + 2 + signed, after_literal())
    } else {
        on_any(t, i + 1, operands()) && i + 2 < t.len() && !on(t, i + 2, K::COMMA) && !on(
            t,
            i + 2,
            K::R_PAREN,
        )
    }
}

/// What goes on after the literal a subquery starts with.
pub open spec fn after_literal() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::PIPE.code() || k == K::AND_KW.code() || k == K::OR_KW.code() || k
                == K::AMP_AMP.code() || k == K::PIPE_PIPE.code() || k == K::IDENT.code() || k
                == K::SHORTCUT.code() || k == K::STAR.code() || k == K::L_PAREN.code() || k
                == K::BANG.code() || k == K::NOT_KW.code(),
    )
}

/// `"(" expr? stage+ ")"`, at the `(`.
#[verifier::opaque]
pub open spec fn subquery(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 7nat,
{
    if !on(t, i, K::L_PAREN) {
        None
    } else {
        match filter(initial(true), t, i + 1) {
            Some(e) => if on(t, e, K::PIPE) && ahead(t, i, e) {
                match stages(t, e) {
                    Some(end) => closed(t, end),
                    None => None,
                }
            } else {
                None
            },
            None => None,
        }
    }
}

/// `literal ("," literal)* ")"`, after the `(` of a list.
pub open spec fn items(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    let end = if on_any(t, i, literals()) {
        i + 1
    } else {
        i + 2
    };
    if !(on_any(t, i, literals()) || on(t, i, K::MINUS) && on(t, i + 1, K::NUMBER)) {
        None
    } else if on(t, end, K::COMMA) {
        items(t, end + 1)
    } else {
        closed(t, end)
    }
}

/// `")"`.
pub open spec fn closed(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::R_PAREN) {
        Some(i + 1)
    } else {
        None
    }
}

// ---- The operands
/// `prefix: ("!" | "not" | "-") prefix | primary links?`, a hunt's also a `+`: after a `*` or a literal
/// the first link is a method, so that `*.exe` is no value.
pub open spec fn prefix(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    if on_any(t, i, prefixes()) || x.search && on(t, i, K::PLUS) {
        if starts(x, t, i + 1) {
            prefix(x, t, i + 1)
        } else {
            None
        }
    } else {
        match primary(x, t, i) {
            Some(e) => if !ahead(t, i, e) {
                None
            } else if bracketed(t, e) || calls(t, e) {
                links(args(x), t, e)
            } else {
                Some(e)
            },
            None => None,
        }
    }
}

/// `"(" expr ")" | field_set | call | field | literal`, and in a hunt a lambda.
pub open spec fn primary(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::L_PAREN) {
        group(x, t, i)
    } else if called(x, t, i) {
        if x.search && opens_lambda(t, i) {
            lambda(x, t, i)
        } else if !x.computes && field_set(t[i].text) {
            fields(x, t, i + 2)
        } else {
            call(args(x), t, i)
        }
    } else if names_field(x, t, i) {
        field(x, t, i)
    } else if on_any(t, i, singles()) {
        Some(i + 1)
    } else {
        None
    }
}

/// Whether `text` is `any` or `all`.
pub open spec fn field_set(text: Seq<char>) -> bool {
    is(text, "any"@) || is(text, "all"@)
}

/// Whether a call is at `i`: its `(` touches the name, but for a stage that computes.
pub open spec fn called(x: Ctx, t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) && on(t, i + 1, K::L_PAREN) && (touching(t, i) || x.computes)
}

/// `"(" expr ")"`. In a stage that names values, a pipeline in it is read too: a
/// check refuses it.
pub open spec fn group(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if !on(t, i, K::L_PAREN) {
        None
    } else {
        match expr_at(free(x), t, i + 1) {
            Some(e) => if x.search && on(t, e, K::PIPE) {
                if x.names && ahead(t, i, e) {
                    match stages(t, e) {
                        Some(end) => closed(t, end),
                        None => None,
                    }
                } else {
                    None
                }
            } else {
                closed(t, e)
            },
            None => None,
        }
    }
}

/// Whether a field is at `i`, and no call: in a hunt also `$name`, and an operator
/// word that is a name.
#[verifier::opaque]
pub open spec fn names_field(x: Ctx, t: Seq<Tok>, i: int) -> bool {
    !called(x, t, i) && (on(t, i, K::IDENT) || on(t, i, K::BACKTICK_NAME) || x.search && (dollar(
        t,
        i,
    ) || word_name(t, i)))
}

/// Whether one field name is all that stands from `s` to `i`.
#[verifier::opaque]
pub open spec fn lone_field(x: Ctx, t: Seq<Tok>, s: int, i: int) -> bool {
    names_field(x, t, s) && field(x, t, s) == Some(i)
}

/// Whether the `$` of a field name is at `i` (`$serverHost`).
#[verifier::opaque]
pub open spec fn dollar(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::ERROR_TOKEN) && is(t[i].text, "$"@) && on(t, i + 1, K::IDENT) && touching(t, i)
}

/// `"$"? name accessors`.
pub open spec fn field(x: Ctx, t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::IDENT) || on(t, i, K::BACKTICK_NAME) {
        accessors(x, t, i + 1)
    } else if x.search && dollar(t, i) {
        accessors(x, t, i + 2)
    } else {
        Some(i + 1)
    }
}

/// Whether `func(a, b) ->` is at `i`.
#[verifier::opaque]
pub open spec fn opens_lambda(t: Seq<Tok>, i: int) -> bool {
    let end = parameters_end(t, i + 2);
    word(t, i, "func"@) && on(t, end, K::R_PAREN) && on(t, end + 1, K::ARROW)
}

/// Past the names and commas that start at `i`.
pub open spec fn parameters_end(t: Seq<Tok>, i: int) -> int
    decreases left(t, i),
{
    if on(t, i, K::IDENT) || on(t, i, K::COMMA) {
        parameters_end(t, i + 1)
    } else {
        i
    }
}

/// `"func" "(" (name ("," name)*)? ")" "->" expr`.
pub open spec fn lambda(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    let end = if on(t, i + 2, K::R_PAREN) {
        Some(i + 3)
    } else {
        parameters(t, i + 2)
    };
    match end {
        Some(e) => if on(t, e, K::ARROW) && ahead(t, i, e) {
            expr_at(x, t, e + 1)
        } else {
            None
        },
        None => None,
    }
}

/// `name ("," name)* ")"`.
pub open spec fn parameters(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if !on(t, i, K::IDENT) {
        None
    } else if on(t, i + 1, K::COMMA) {
        parameters(t, i + 2)
    } else {
        closed(t, i + 1)
    }
}

/// `name "(" (expr ("," expr)*)? ")"`, and the methods chained after it, each of
/// which touches the `)` before it: `s.substr(1).len()`.
pub open spec fn call(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if !called(x, t, i) {
        None
    } else {
        match argument_list(x, t, i + 2) {
            Some(e) => if ahead(t, i, e) {
                methods(x, t, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `("." name "(" … ")")*`.
pub open spec fn methods(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if segment(t, i) && calls(t, i) {
        call(x, t, i)
    } else {
        Some(i)
    }
}

/// `("." name ("(" … ")")?)*`, the methods and paths after an operand, each of
/// which touches what stands before it: `resources[*].name.len()`, `(a + b).len()`.
pub open spec fn links(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 14nat,
{
    if !segment(t, i) {
        Some(i)
    } else if calls(t, i) {
        match argument_list(x, t, i + 2) {
            Some(e) => if ahead(t, i, e) {
                links(x, t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        links(x, t, i + 1)
    }
}

/// `(expr ("," expr)*)? ")"`, after the `(` of a call.
pub open spec fn argument_list(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    if on(t, i, K::R_PAREN) {
        Some(i + 1)
    } else {
        arguments(x, t, i)
    }
}

/// `expr ("," expr)* ")"`.
pub open spec fn arguments(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 12nat,
{
    match expr_at(x, t, i) {
        Some(e) => if ahead(t, i, e) {
            more(x, t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `("where" expr)? ("," expr)* ")"`: the `where` in a stage that computes only.
pub open spec fn more(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 14nat,
{
    if x.search && x.computes && word(t, i, "where"@) {
        match expr_at(x, t, i + 1) {
            Some(e) => if ahead(t, i, e) {
                next(x, t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        next(x, t, i)
    }
}

/// `("," expr ("where" expr)?)* ")"`.
pub open spec fn next(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    if on(t, i, K::COMMA) {
        arguments(x, t, i + 1)
    } else {
        closed(t, i)
    }
}

/// `(field | string) ("," (field | string))* ")"`, after the `(` of `any(…)` or
/// `all(…)`.
pub open spec fn fields(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    match if on(t, i, K::IDENT) || on(t, i, K::BACKTICK_NAME) {
        field(x, t, i)
    } else if on_any(t, i, strings()) {
        Some(i + 1)
    } else {
        None
    } {
        Some(e) => if on(t, e, K::COMMA) && ahead(t, i, e) {
            fields(x, t, e + 1)
        } else {
            closed(t, e)
        },
        None => None,
    }
}

/// `("[" ("*" | number | string) "]" segment?)*`, after a field's name. A
/// segment that a `(` touches is a method's name, and no part of the field. In a
/// hunt a key can be quoted, after a dot (`field."key"`).
pub open spec fn accessors(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if on(t, i, K::L_BRACK) {
        if on_any(t, i + 1, keys()) && on(t, i + 2, K::R_BRACK) {
            accessors(x, t, past_segment(t, i + 3))
        } else {
            None
        }
    } else if x.search && on_any(t, i, strings()) && quoted_key(t, i) {
        accessors(x, t, past_segment(t, i + 1))
    } else {
        Some(i)
    }
}

/// Past the segment at `i`, if one is there that is no method's name.
pub open spec fn past_segment(t: Seq<Tok>, i: int) -> int {
    if segment(t, i) && !calls(t, i) {
        i + 1
    } else {
        i
    }
}

/// Whether a key in quotes is at `i`, touching a name that ends in a dot.
#[verifier::opaque]
pub open spec fn quoted_key(t: Seq<Tok>, i: int) -> bool {
    on_any(t, i, strings()) && touching(t, i - 1) && on(t, i - 1, K::IDENT) && t[i - 1].text.len()
        > 0 && t[i - 1].text.last() == '.'
}

// ---- The stages of a hunt
/// `stage*`, to the end of the query or the `)` that closes it.
pub open spec fn stages(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 15nat,
{
    if !on(t, i, K::PIPE) {
        Some(i)
    } else {
        match body(command(t, command_at(t, i + 1)), t, command_at(t, i + 1) + 1) {
            Some(e) => if on(t, i + 1, K::IDENT) && ahead(t, i, e) && ends_stage(t, e) {
                stages(t, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// What a stage ends at.
pub open spec fn ends_stage(t: Seq<Tok>, i: int) -> bool {
    i >= t.len() || on(t, i, K::PIPE) || on(t, i, K::R_PAREN)
}

/// Where the command of the stage is whose first word is at `i`: past the kinds of
/// a `join`, at most two.
pub open spec fn command_at(t: Seq<Tok>, i: int) -> int {
    let at = i + if !join_kind(t, i) {
        0int
    } else if !join_kind(t, i + 1) {
        1
    } else {
        2
    };
    if 0 <= at < t.len() && is(t[at].text, "join"@) {
        at
    } else {
        i
    }
}

/// `"sql" | "inner" | "left" | "outer"`.
#[verifier::opaque]
pub open spec fn join_kind(t: Seq<Tok>, i: int) -> bool {
    word(t, i, "sql"@) || word(t, i, "inner"@) || word(t, i, "left"@) || word(t, i, "outer"@)
}

/// The node of the stage whose command is at `i`.
pub open spec fn command(t: Seq<Tok>, i: int) -> K {
    if 0 <= i < t.len() {
        node(t[i].text)
    } else {
        K::UNKNOWN_STAGE
    }
}

/// The node of a stage, by its command.
#[verifier::opaque]
pub open spec fn node(text: Seq<char>) -> K {
    if is(text, "filter"@) || is(text, "where"@) {
        K::FILTER_STAGE
    } else if is(text, "columns"@) {
        K::COLUMNS_STAGE
    } else if is(text, "let"@) {
        K::LET_STAGE
    } else if is(text, "group"@) {
        K::GROUP_STAGE
    } else if is(text, "sort"@) {
        K::SORT_STAGE
    } else if is(text, "limit"@) {
        K::LIMIT_STAGE
    } else if is(text, "nolimit"@) {
        K::NOLIMIT_STAGE
    } else if is(text, "parse"@) {
        K::PARSE_STAGE
    } else if is(text, "lookup"@) {
        K::LOOKUP_STAGE
    } else if is(text, "dataset"@) {
        K::DATASET_STAGE
    } else if is(text, "savelookup"@) {
        K::SAVELOOKUP_STAGE
    } else if is(text, "datasource"@) {
        K::DATASOURCE_STAGE
    } else if is(text, "join"@) {
        K::JOIN_STAGE
    } else if is(text, "union"@) {
        K::UNION_STAGE
    } else if is(text, "transpose"@) {
        K::TRANSPOSE_STAGE
    } else if is(text, "compare"@) {
        K::COMPARE_STAGE
    } else if is(text, "top"@) {
        K::TOP_STAGE
    } else {
        K::UNKNOWN_STAGE
    }
}

/// Where the expressions of a stage stand.
pub open spec fn within(node: K) -> Ctx {
    Ctx {
        search: true,
        stops: match node {
            K::GROUP_STAGE | K::TOP_STAGE => Words::By,
            K::SORT_STAGE => Words::Direction,
            K::TRANSPOSE_STAGE => Words::Transpose,
            _ => Words::Nothing,
        },
        computes: node != K::FILTER_STAGE && node != K::JOIN_STAGE,
        names: node == K::COLUMNS_STAGE || node == K::LET_STAGE,
    }
}

/// What follows the command of a stage. A command the engine does not know takes
/// whatever follows it.
pub open spec fn body(node: K, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 20nat,
{
    let x = within(node);
    match node {
        K::FILTER_STAGE => expr_at(x, t, i),
        K::COLUMNS_STAGE | K::LET_STAGE | K::COMPARE_STAGE => assignments(x, t, i),
        K::GROUP_STAGE => if word(t, i, "by"@) && !on(t, i + 1, K::EQ) {
            by_clause(x, t, i)
        } else {
            grouped(x, t, i)
        },
        K::TOP_STAGE => if on(t, i, K::NUMBER) {
            grouped(x, t, i + 1)
        } else {
            None
        },
        K::SORT_STAGE => sort_keys(x, t, i),
        K::PARSE_STAGE => parse(x, t, i),
        K::LOOKUP_STAGE => lookup(x, t, i),
        K::TRANSPOSE_STAGE => transposed(x, t, i),
        K::JOIN_STAGE => match parts(t, i) {
            Some(e) => if ahead(t, i, e) {
                on_clause(x, t, e)
            } else {
                None
            },
            None => None,
        },
        K::UNION_STAGE => parts(t, i),
        _ => plain(node, t, i),
    }
}

/// `assignment ("," assignment)*`.
pub open spec fn assignments(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 12nat,
{
    match expr_at(x, t, past_name(t, i)) {
        Some(e) => if ahead(t, i, e) {
            assigned(x, t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `("," assignment)*`.
pub open spec fn assigned(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    if on(t, i, K::COMMA) {
        assignments(x, t, i + 1)
    } else {
        Some(i)
    }
}

/// Past the `name =` at `i`, if one is there: a keyword before a `=` is a name.
pub open spec fn past_name(t: Seq<Tok>, i: int) -> int {
    if on(t, i + 1, K::EQ) && (on_any(t, i, keywords()) || on_any(t, i, columns())) {
        i + 2
    } else {
        i
    }
}

/// The keywords that are a name on the left of a `name = value`.
pub open spec fn keywords() -> ISet<u16> {
    ISet::new(
        |k: u16|
            words().contains(k) || k == K::AND_KW.code() || k == K::OR_KW.code() || k
                == K::NOT_KW.code() || k == K::TRUE_KW.code() || k == K::FALSE_KW.code() || k
                == K::NULL_KW.code(),
    )
}

/// The tokens a column of a table is named by.
pub open spec fn columns() -> ISet<u16> {
    ISet::new(
        |k: u16| strings().contains(k) || k == K::IDENT.code() || k == K::BACKTICK_NAME.code(),
    )
}

/// `assignments ("by" assignments)?`.
pub open spec fn grouped(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 14nat,
{
    match assignments(x, t, i) {
        Some(e) => if ahead(t, i, e) {
            by_clause(x, t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `("by" assignments)?`: after the `by`, the word is a name.
pub open spec fn by_clause(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    if word(t, i, "by"@) {
        assignments(free(x), t, i + 1)
    } else {
        Some(i)
    }
}

/// `sort_key ("," sort_key)*`, a `sort_key` being `("+" | "-")? expr ("asc" | "desc")?`.
pub open spec fn sort_keys(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 12nat,
{
    match expr_at(x, t, past_sign(t, i)) {
        Some(e) => if ahead(t, i, e) {
            sorted(x, t, e)
        } else {
            None
        },
        None => None,
    }
}

/// Past the sign at `i`, if one is there.
pub open spec fn past_sign(t: Seq<Tok>, i: int) -> int {
    if on(t, i, K::PLUS) || on(t, i, K::MINUS) {
        i + 1
    } else {
        i
    }
}

/// Past the direction at `i`, if one is there.
pub open spec fn past_direction(t: Seq<Tok>, i: int) -> int {
    if stops(Words::Direction, t, i) && 0 <= i < t.len() {
        i + 1
    } else {
        i
    }
}

/// `("asc" | "desc")? ("," sort_key)*`.
pub open spec fn sorted(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    let e = past_direction(t, i);
    if on(t, e, K::COMMA) {
        sort_keys(x, t, e + 1)
    } else {
        Some(e)
    }
}

/// `string ("from" value)? | "from" value string`: the value is one of arithmetic,
/// so that a string after it is the format.
pub open spec fn parse(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 14nat,
{
    let format = on_any(t, i, strings());
    let at = if format {
        i + 1
    } else {
        i
    };
    if word(t, at, "from"@) {
        if starts(x, t, at + 1) {
            match binary(x, t, at + 1, ADD as int) {
                Some(e) => parsed(format, t, e),
                None => None,
            }
        } else {
            None
        }
    } else if format {
        Some(at)
    } else {
        None
    }
}

/// The format after the value, where none came before it.
pub open spec fn parsed(format: bool, t: Seq<Tok>, i: int) -> Option<int> {
    if format {
        Some(i)
    } else if on_any(t, i, strings()) {
        Some(i + 1)
    } else {
        None
    }
}

/// `lookup_columns "from" source ("by" lookup_keys)?`.
pub open spec fn lookup(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 14nat,
{
    match lookup_from(t, i) {
        Some(e) => if word(t, e, "by"@) && ahead(t, i, e) {
            lookup_keys(x, t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `lookup_columns "from" source`.
pub open spec fn lookup_from(t: Seq<Tok>, i: int) -> Option<int> {
    match lookup_columns(t, i) {
        Some(e) => if word(t, e, "from"@) {
            source(t, e + 1)
        } else {
            None
        },
        None => None,
    }
}

/// `column ("=" column)? ("," column ("=" column)?)*`.
pub open spec fn lookup_columns(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    let end = if on(t, i + 1, K::EQ) {
        i + 3
    } else {
        i + 1
    };
    if !on_any(t, i, columns()) || on(t, i + 1, K::EQ) && !on_any(t, i + 2, columns()) {
        None
    } else if on(t, end, K::COMMA) {
        lookup_columns(t, end + 1)
    } else {
        Some(end)
    }
}

/// `lookup_key ("," lookup_key)*`, a `lookup_key` being `column (("=" | "==") ":modifier"? expr)?`.
pub open spec fn lookup_keys(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 12nat,
{
    if !on_any(t, i, columns()) {
        None
    } else if lookup_operator(t, i + 1) {
        match expr_at(x, t, past_modifier(t, i + 1)) {
            Some(e) => if ahead(t, i, e) {
                looked_up(x, t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        looked_up(x, t, i + 1)
    }
}

/// `("," lookup_key)*`.
pub open spec fn looked_up(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    if on(t, i, K::COMMA) {
        lookup_keys(x, t, i + 1)
    } else {
        Some(i)
    }
}

/// Whether the operator of a `lookup`'s key is at `i`.
pub open spec fn lookup_operator(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::EQ) || on(t, i, K::EQ_EQ) || on(t, i, K::EQ_ANYCASE)
}

/// Past the operator at `i` and the `:modifier` that touches it.
pub open spec fn past_modifier(t: Seq<Tok>, i: int) -> int {
    if touching(t, i) && on(t, i + 1, K::IDENT) && t[i + 1].text.len() > 0 && t[i + 1].text[0]
        == ':' {
        i + 2
    } else {
        i + 1
    }
}

/// A table, a dataset or a data source: a string, or a run of name characters.
pub open spec fn source(t: Seq<Tok>, i: int) -> Option<int> {
    if on_any(t, i, bare()) {
        Some(source_end(t, i + 1))
    } else if on_any(t, i, strings()) {
        Some(i + 1)
    } else {
        None
    }
}

/// The pieces of an unquoted table name (`2024-hosts.csv`), which touch each other.
pub open spec fn bare() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::IDENT.code() || k == K::NUMBER.code() || k == K::BAD_NUMBER.code() || k
                == K::MINUS.code(),
    )
}

/// Past the pieces of a name that go on at `i`.
pub open spec fn source_end(t: Seq<Tok>, i: int) -> int
    decreases left(t, i),
{
    if on_any(t, i, bare()) && touching(t, i - 1) {
        source_end(t, i + 1)
    } else {
        i
    }
}

/// `("on" expr ("," expr)*)?`.
pub open spec fn on_clause(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    if word(t, i, "on"@) {
        on_keys(x, t, i + 1)
    } else {
        Some(i)
    }
}

/// `expr ("," expr)*`.
pub open spec fn on_keys(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 12nat,
{
    match expr_at(x, t, i) {
        Some(e) => if ahead(t, i, e) {
            on_more(x, t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `("," expr)*`.
pub open spec fn on_more(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    if on(t, i, K::COMMA) {
        on_keys(x, t, i + 1)
    } else {
        Some(i)
    }
}

/// `expr on_clause totals`.
pub open spec fn transposed(x: Ctx, t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 14nat,
{
    match expr_at(x, t, i) {
        Some(e) => if ahead(t, i, e) {
            match on_clause(x, t, e) {
                Some(end) => totals(t, end),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// `"with_totals"? ("limit" number)?`.
pub open spec fn totals(t: Seq<Tok>, i: int) -> Option<int> {
    let at = if word(t, i, "with_totals"@) {
        i + 1
    } else {
        i
    };
    if !word(t, at, "limit"@) {
        Some(at)
    } else if on(t, at + 1, K::NUMBER) {
        Some(at + 2)
    } else {
        None
    }
}

/// `part ("," part)*`, a `part` being `(name "=")? "(" query ")"`.
pub open spec fn parts(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 17nat,
{
    let at = if on_any(t, i, columns()) && on(t, i + 1, K::EQ) {
        i + 2
    } else {
        i
    };
    if !on(t, at, K::L_PAREN) {
        None
    } else {
        match query(initial(true), t, at + 1) {
            Some(e) => if on(t, e, K::R_PAREN) && ahead(t, i, e) {
                if on(t, e + 1, K::COMMA) {
                    parts(t, e + 2)
                } else {
                    Some(e + 1)
                }
            } else {
                None
            },
            None => None,
        }
    }
}

/// The body of a stage that holds no expression.
pub open spec fn plain(node: K, t: Seq<Tok>, i: int) -> Option<int> {
    match node {
        K::LIMIT_STAGE => if on(t, i, K::NUMBER) {
            Some(i + 1)
        } else {
            Some(i)
        },
        K::DATASET_STAGE => quoted(t, i),
        K::SAVELOOKUP_STAGE => if on_any(t, i, strings()) && on(t, i + 1, K::COMMA) {
            quoted(t, i + 2)
        } else {
            quoted(t, i)
        },
        K::DATASOURCE_STAGE => match source(t, i) {
            Some(e) => if word(t, e, "from"@) {
                source(t, e + 1)
            } else {
                Some(e)
            },
            None => None,
        },
        K::NOLIMIT_STAGE => Some(i),
        _ => Some(skipped(t, i, 0)),
    }
}

/// `string`.
pub open spec fn quoted(t: Seq<Tok>, i: int) -> Option<int> {
    if on_any(t, i, strings()) {
        Some(i + 1)
    } else {
        None
    }
}

/// Past what follows a command the engine does not know: to the next `|` of its
/// depth, or the `)` that closes the query it is in.
pub open spec fn skipped(t: Seq<Tok>, i: int, depth: int) -> int
    decreases left(t, i),
{
    if !(0 <= i < t.len()) || depth <= 0 && (on(t, i, K::PIPE) || on(t, i, K::R_PAREN)) {
        i
    } else if on(t, i, K::L_PAREN) {
        skipped(t, i + 1, depth + 1)
    } else if on(t, i, K::R_PAREN) {
        skipped(t, i + 1, depth - 1)
    } else {
        skipped(t, i + 1, depth)
    }
}

// ---- How the levels climb
/// What follows an operand that the levels above `from` have read: the tails of
/// the levels `from` down to `min`. The operand starts at `s`.
pub open spec fn climb(x: Ctx, t: Seq<Tok>, s: int, i: int, from: int, min: int) -> Option<int>
    decreases from - min + 1,
{
    if from < min {
        Some(i)
    } else {
        match tail(x, t, s, i, from) {
            Some(e) => climb(x, t, s, e, from - 1, min),
            None => None,
        }
    }
}

/// A list ends after where it starts.
proof fn lemma_items(t: Seq<Tok>, i: int)
    requires
        0 <= i,
    ensures
        items(t, i) is Some ==> ahead(t, i, items(t, i)->0),
    decreases left(t, i),
{
    if on_any(t, i, literals()) {
        if on(t, i + 1, K::COMMA) {
            lemma_items(t, i + 2);
        }
    } else if on(t, i, K::MINUS) && on(t, i + 1, K::NUMBER) {
        if on(t, i + 2, K::COMMA) {
            lemma_items(t, i + 3);
        }
    }
}

/// Stages end no earlier than they start.
pub proof fn lemma_stages(t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        stages(t, i) is Some ==> i <= stages(t, i)->0 <= t.len(),
    decreases left(t, i),
{
    let at = command_at(t, i + 1);
    if let Some(e) = body(command(t, at), t, at + 1) {
        if ahead(t, i, e) {
            lemma_stages(t, e);
        }
    }
}

/// What follows an operand ends no earlier than it starts.
pub proof fn lemma_tail(x: Ctx, t: Seq<Tok>, s: int, i: int, n: int)
    requires
        0 <= i <= t.len(),
    ensures
        tail(x, t, s, i, n) is Some ==> i <= tail(x, t, s, i, n)->0 <= t.len(),
    decreases left(t, i), 2nat,
{
    if level(x, t, i) == n && n == CMP {
        lemma_comparison(x, t, s, i);
    } else if level(x, t, i) == n {
        let next = operand_at(t, i, n);
        if let Some(e) = binary(x, t, next, n + 1) {
            if ahead(t, i, e) {
                lemma_tail(x, t, s, e, n);
            }
        }
    }
}

/// A comparison's right side ends after its operator.
pub proof fn lemma_comparison(x: Ctx, t: Seq<Tok>, s: int, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        comparison(x, t, s, i) is Some ==> ahead(t, i, comparison(x, t, s, i)->0),
    decreases left(t, i), 1nat,
{
    let at = if on(t, i, K::NOT_KW) {
        i + 1
    } else {
        i
    };
    if at < t.len() {
        reveal(subquery);
        lemma_items(t, at + 2);
        if let Some(e) = filter(initial(true), t, at + 2) {
            if e <= t.len() && 0 <= e {
                lemma_stages(t, e);
            }
        }
        lemma_binary(x, t, at + 1, ADD as int);
    }
}

/// An operand ends after where it starts.
pub proof fn lemma_binary(x: Ctx, t: Seq<Tok>, i: int, n: int)
    requires
        0 <= i <= t.len(),
    ensures
        binary(x, t, i, n) is Some ==> ahead(t, i, binary(x, t, i, n)->0),
    decreases left(t, i), 0nat,
{
    if OR <= n <= MUL {
        if let Some(e) = binary(x, t, i, n + 1) {
            if ahead(t, i, e) {
                lemma_tail(x, t, i, e, n);
            }
        }
    }
}

/// An expression ends after where it starts.
pub proof fn lemma_expr(x: Ctx, t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        expr(x, t, i) is Some ==> ahead(t, i, expr(x, t, i)->0),
    decreases left(t, i),
{
    lemma_binary(x, t, i, OR as int);
    if let Some(e) = binary(x, t, i, OR as int) {
        if on(t, e, K::QUESTION) && ahead(t, i, e) {
            lemma_expr(x, t, e + 1);
            if let Some(colon) = expr_at(x, t, e + 1) {
                if on(t, colon, K::COLON) {
                    lemma_expr(x, t, colon + 1);
                }
            }
        }
    }
}

// What an expression in a stage goes on with: the rules of a stage ask that it ends after where it
// starts, which it does.
/// [`assignments`] without that.
pub proof fn lemma_assignment(x: Ctx, t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        assignments(x, t, i) == match expr_at(x, t, past_name(t, i)) {
            Some(e) => assigned(x, t, e),
            None => None,
        },
{
    lemma_expr(x, t, past_name(t, i));
}

/// [`sort_keys`] without that.
pub proof fn lemma_sort_key(x: Ctx, t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        sort_keys(x, t, i) == match expr_at(x, t, past_sign(t, i)) {
            Some(e) => sorted(x, t, e),
            None => None,
        },
{
    lemma_expr(x, t, past_sign(t, i));
}

/// [`lookup_keys`] without that.
pub proof fn lemma_lookup_key(x: Ctx, t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
        lookup_operator(t, i + 1),
    ensures
        lookup_keys(x, t, i) == if on_any(t, i, columns()) {
            match expr_at(x, t, past_modifier(t, i + 1)) {
                Some(e) => looked_up(x, t, e),
                None => None,
            }
        } else {
            None
        },
{
    lemma_expr(x, t, past_modifier(t, i + 1));
}

/// [`on_keys`] without that.
pub proof fn lemma_on_key(x: Ctx, t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        on_keys(x, t, i) == match expr_at(x, t, i) {
            Some(e) => on_more(x, t, e),
            None => None,
        },
{
    lemma_expr(x, t, i);
}

/// [`transposed`] without that.
pub proof fn lemma_transposed(x: Ctx, t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        transposed(x, t, i) == match expr_at(x, t, i) {
            Some(e) => match on_clause(x, t, e) {
                Some(end) => totals(t, end),
                None => None,
            },
            None => None,
        },
{
    lemma_expr(x, t, i);
}

/// Assignments end after where they start.
pub proof fn lemma_assignments(x: Ctx, t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        assignments(x, t, i) is Some ==> ahead(t, i, assignments(x, t, i)->0),
        grouped(x, t, i) == match assignments(x, t, i) {
            Some(e) => by_clause(x, t, e),
            None => None,
        },
    decreases left(t, i),
{
    if let Some(e) = expr_at(x, t, past_name(t, i)) {
        if ahead(t, i, e) && on(t, e, K::COMMA) {
            lemma_assignments(x, t, e + 1);
        }
    }
}

/// The parts of a `join` or a `union` end after where they start.
pub proof fn lemma_parts(t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        parts(t, i) is Some ==> ahead(t, i, parts(t, i)->0),
    decreases left(t, i),
{
    let at = if on_any(t, i, columns()) && on(t, i + 1, K::EQ) {
        i + 2
    } else {
        i
    };
    reveal(query);
    if let Some(e) = query(initial(true), t, at + 1) {
        if ahead(t, i, e) && on(t, e + 1, K::COMMA) {
            lemma_parts(t, e + 2);
        }
    }
}

/// The columns of a `lookup` end after where they start.
pub proof fn lemma_columns(t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        lookup_columns(t, i) is Some ==> ahead(t, i, lookup_columns(t, i)->0),
    decreases left(t, i),
{
    let end = if on(t, i + 1, K::EQ) {
        i + 3
    } else {
        i + 1
    };
    if on_any(t, i, columns()) && on(t, end, K::COMMA) {
        lemma_columns(t, end + 1);
    }
}

/// The pieces of a name end no earlier than where they are read from.
pub proof fn lemma_source(t: Seq<Tok>, i: int)
    ensures
        i <= source_end(t, i),
        i <= t.len() ==> source_end(t, i) <= t.len(),
    decreases left(t, i),
{
    if on_any(t, i, bare()) && touching(t, i - 1) {
        lemma_source(t, i + 1);
    }
}

/// What a `lookup` reads before its `by` ends after where it starts.
pub proof fn lemma_lookup(x: Ctx, t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        lookup(x, t, i) == match lookup_from(t, i) {
            Some(e) => if word(t, e, "by"@) {
                lookup_keys(x, t, e + 1)
            } else {
                Some(e)
            },
            None => None,
        },
{
    lemma_columns(t, i);
    if let Some(e) = lookup_columns(t, i) {
        lemma_source(t, e + 2);
    }
}

/// The rule of the level `min` reads a tighter one's, then what `climb` reads.
pub proof fn lemma_climb(x: Ctx, t: Seq<Tok>, i: int, n: int, min: int)
    requires
        0 <= i <= t.len(),
        OR <= min <= n <= MUL + 1,
    ensures
        binary(x, t, i, min) == match binary(x, t, i, n) {
            Some(e) => climb(x, t, i, e, n - 1, min),
            None => None,
        },
    decreases n - min,
{
    if min < n {
        lemma_binary(x, t, i, n);
        lemma_climb(x, t, i, n - 1, min);
    }
}

/// The levels above `to` read nothing where none of their operators stands.
pub proof fn lemma_idle(x: Ctx, t: Seq<Tok>, s: int, i: int, from: int, to: int, min: int)
    requires
        min - 1 <= to <= from,
        level(x, t, i) <= to || level(x, t, i) > from,
    ensures
        climb(x, t, s, i, from, min) == climb(x, t, s, i, to, min),
    decreases from - to,
{
    if to < from {
        lemma_idle(x, t, s, i, from - 1, to, min);
    }
}

/// One step of a run of the level `at`: its operand, then the run goes on.
pub proof fn lemma_run(x: Ctx, t: Seq<Tok>, s: int, i: int, at: int, min: int)
    requires
        0 <= i <= t.len(),
        OR <= min <= at <= MUL,
        at != CMP,
        level(x, t, i) == at,
    ensures
        ({
            let next = operand_at(t, i, at);
            climb(x, t, s, i, at, min) == if starts(x, t, next) {
                match binary(x, t, next, at + 1) {
                    Some(e) => climb(x, t, s, e, at, min),
                    None => None,
                }
            } else {
                None
            }
        }),
{
    lemma_binary(x, t, operand_at(t, i, at), at + 1);
}

/// The one operator of a comparison, then the looser levels.
pub proof fn lemma_compared(x: Ctx, t: Seq<Tok>, s: int, i: int, min: int)
    requires
        OR <= min <= CMP,
        level(x, t, i) == CMP,
    ensures
        climb(x, t, s, i, CMP as int, min) == match comparison(x, t, s, i) {
            Some(e) => climb(x, t, s, e, CMP - 1, min),
            None => None,
        },
{
    assert(tail(x, t, s, i, CMP as int) == comparison(x, t, s, i));
}

/// The arguments of a call end after they start.
pub proof fn lemma_more(x: Ctx, t: Seq<Tok>, i: int)
    requires
        0 <= i,
    ensures
        next(x, t, i) is Some ==> ahead(t, i, next(x, t, i)->0),
        more(x, t, i) is Some ==> ahead(t, i, more(x, t, i)->0),
        arguments(x, t, i) is Some ==> ahead(t, i, arguments(x, t, i)->0),
    decreases left(t, i),
{
    if on(t, i, K::COMMA) {
        lemma_more(x, t, i + 1);
    }
    if let Some(e) = expr_at(x, t, i + 1) {
        if ahead(t, i, e) {
            lemma_more(x, t, e);
        }
    }
    if let Some(e) = expr_at(x, t, i) {
        if ahead(t, i, e) {
            lemma_more(x, t, e);
        }
    }
}

/// The links after an operand end no earlier than they start, and later where one stands.
pub proof fn lemma_links(x: Ctx, t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        links(x, t, i) is Some ==> i <= links(x, t, i)->0 <= t.len(),
        links(x, t, i) is Some && segment(t, i) ==> i < links(x, t, i)->0,
    decreases left(t, i),
{
    if segment(t, i) {
        if calls(t, i) {
            if let Some(e) = argument_list(x, t, i + 2) {
                if ahead(t, i, e) {
                    lemma_links(x, t, e);
                }
            }
        } else {
            lemma_links(x, t, i + 1);
        }
    }
}

/// As many errors as before are the same errors.
pub broadcast proof fn lemma_errors(new: Cursor, old: Cursor)
    requires
        #[trigger] new.follows(old),
        new.errors.len() == old.errors.len(),
    ensures
        new.errors == old.errors,
{
    assert(new.errors =~= old.errors);
}

} // verus!
