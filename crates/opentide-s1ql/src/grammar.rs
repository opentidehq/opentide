//! The grammar of a rule body (s1ql-1.0, "Grammar"), as the specification the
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
//! operator of S1QL 1.0. A hunt's pipeline (profile `search`) is not in it.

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

// ---- The query
/// `query: expr?`, whole.
pub open spec fn accepts(t: Seq<Tok>) -> bool {
    t.len() == 0 || expr_at(t, 0) == Some(t.len() as int)
}

/// `expr`, where one can start.
pub open spec fn expr_at(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 11nat,
{
    if on_any(t, i, operands()) {
        expr(t, i)
    } else {
        None
    }
}

/// `expr: or_expr ("?" expr ":" expr)?`.
pub open spec fn expr(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 10nat,
{
    match binary(t, i, OR as int) {
        Some(e) => if on(t, e, K::QUESTION) && ahead(t, i, e) {
            branches(t, e)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `"?" expr ":" expr`, at the `?`.
pub open spec fn branches(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 12nat,
{
    if !on(t, i, K::QUESTION) {
        None
    } else {
        match expr_at(t, i + 1) {
            Some(e) => if on(t, e, K::COLON) && ahead(t, i, e) {
                expr_at(t, e + 1)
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
pub open spec fn level(t: Seq<Tok>, i: int) -> int {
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
    } else if on_any(t, i, terms()) {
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
pub open spec fn binary(t: Seq<Tok>, i: int, n: int) -> Option<int>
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
        match prefix(t, i) {
            Some(e) => if ahead(t, i, e) {
                Some(e)
            } else {
                None
            },
            None => None,
        }
    } else {
        match binary(t, i, n + 1) {
            Some(e) => if ahead(t, i, e) {
                tail(t, e, n)
            } else {
                None
            },
            None => None,
        }
    }
}

/// What follows the first operand of the level `n`: a run of its operators, each
/// with an operand, or the one operator of a comparison.
pub open spec fn tail(t: Seq<Tok>, i: int, n: int) -> Option<int>
    decreases left(t, i), 9nat,
{
    if n < OR || level(t, i) != n {
        Some(i)
    } else if n == CMP {
        comparison(t, i)
    } else {
        let next = operand_at(t, i, n);
        if on_any(t, next, operands()) {
            match binary(t, next, n + 1) {
                Some(e) => if ahead(t, i, e) {
                    tail(t, e, n)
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

/// `"not"? cmp_op (list | additive)`: a list after a word operator only.
pub open spec fn comparison(t: Seq<Tok>, i: int) -> Option<int>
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
        items(t, at + 2)
    } else if on_any(t, at + 1, operands()) {
        binary(t, at + 1, ADD as int)
    } else {
        None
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
/// `prefix: ("!" | "not" | "-") prefix | primary links?`: after a `*` or a literal
/// the first link is a method, so that `*.exe` is no value.
pub open spec fn prefix(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    if on_any(t, i, prefixes()) {
        if on_any(t, i + 1, operands()) {
            prefix(t, i + 1)
        } else {
            None
        }
    } else {
        match primary(t, i) {
            Some(e) => if !ahead(t, i, e) {
                None
            } else if bracketed(t, e) || calls(t, e) {
                links(t, e)
            } else {
                Some(e)
            },
            None => None,
        }
    }
}

/// `"(" expr ")" | field_set | call | field | literal`.
pub open spec fn primary(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::L_PAREN) {
        match expr_at(t, i + 1) {
            Some(e) => closed(t, e),
            None => None,
        }
    } else if calls(t, i) {
        if is(t[i].text, "any"@) || is(t[i].text, "all"@) {
            fields(t, i + 2)
        } else {
            call(t, i)
        }
    } else if on(t, i, K::IDENT) || on(t, i, K::BACKTICK_NAME) {
        accessors(t, i + 1)
    } else if on_any(t, i, singles()) {
        Some(i + 1)
    } else {
        None
    }
}

/// `name "(" (expr ("," expr)*)? ")"`, and the methods chained after it, each of
/// which touches the `)` before it: `s.substr(1).len()`.
pub open spec fn call(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if !calls(t, i) {
        None
    } else {
        match argument_list(t, i + 2) {
            Some(e) => if ahead(t, i, e) {
                methods(t, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `("." name "(" … ")")*`.
pub open spec fn methods(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if segment(t, i) && calls(t, i) {
        call(t, i)
    } else {
        Some(i)
    }
}

/// `("." name ("(" … ")")?)*`, the methods and paths after an operand, each of
/// which touches what stands before it: `resources[*].name.len()`, `(a + b).len()`.
pub open spec fn links(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 14nat,
{
    if !segment(t, i) {
        Some(i)
    } else if calls(t, i) {
        match argument_list(t, i + 2) {
            Some(e) => if ahead(t, i, e) {
                links(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        links(t, i + 1)
    }
}

/// `(expr ("," expr)*)? ")"`, after the `(` of a call.
pub open spec fn argument_list(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    if on(t, i, K::R_PAREN) {
        Some(i + 1)
    } else {
        arguments(t, i)
    }
}

/// `expr ("," expr)* ")"`.
pub open spec fn arguments(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 12nat,
{
    match expr_at(t, i) {
        Some(e) => if ahead(t, i, e) {
            more(t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `("," expr)* ")"`.
pub open spec fn more(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    if on(t, i, K::COMMA) {
        arguments(t, i + 1)
    } else {
        closed(t, i)
    }
}

/// `(field | string) ("," (field | string))* ")"`, after the `(` of `any(…)` or
/// `all(…)`.
pub open spec fn fields(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    match if on(t, i, K::IDENT) || on(t, i, K::BACKTICK_NAME) {
        accessors(t, i + 1)
    } else if on_any(t, i, strings()) {
        Some(i + 1)
    } else {
        None
    } {
        Some(e) => if on(t, e, K::COMMA) && ahead(t, i, e) {
            fields(t, e + 1)
        } else {
            closed(t, e)
        },
        None => None,
    }
}

/// `("[" ("*" | number | string) "]" segment?)*`, after a field's name. A
/// segment that a `(` touches is a method's name, and no part of the field.
pub open spec fn accessors(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if !on(t, i, K::L_BRACK) {
        Some(i)
    } else if on_any(t, i + 1, keys()) && on(t, i + 2, K::R_BRACK) {
        accessors(
            t,
            if segment(t, i + 3) && !calls(t, i + 3) {
                i + 4
            } else {
                i + 3
            },
        )
    } else {
        None
    }
}

// ---- How the levels climb
/// What follows an operand that the levels above `from` have read: the tails of
/// the levels `from` down to `min`.
pub open spec fn climb(t: Seq<Tok>, i: int, from: int, min: int) -> Option<int>
    decreases from - min + 1,
{
    if from < min {
        Some(i)
    } else {
        match tail(t, i, from) {
            Some(e) => climb(t, e, from - 1, min),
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

/// What follows an operand ends no earlier than it starts.
pub proof fn lemma_tail(t: Seq<Tok>, i: int, n: int)
    requires
        0 <= i <= t.len(),
    ensures
        tail(t, i, n) is Some ==> i <= tail(t, i, n)->0 <= t.len(),
    decreases left(t, i), 2nat,
{
    if level(t, i) == n && n == CMP {
        lemma_comparison(t, i);
    } else if level(t, i) == n {
        let next = operand_at(t, i, n);
        if let Some(e) = binary(t, next, n + 1) {
            if ahead(t, i, e) {
                lemma_tail(t, e, n);
            }
        }
    }
}

/// A comparison's right side ends after its operator.
pub proof fn lemma_comparison(t: Seq<Tok>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        comparison(t, i) is Some ==> ahead(t, i, comparison(t, i)->0),
    decreases left(t, i), 1nat,
{
    let at = if on(t, i, K::NOT_KW) {
        i + 1
    } else {
        i
    };
    if at < t.len() {
        lemma_items(t, at + 2);
        lemma_binary(t, at + 1, ADD as int);
    }
}

/// An operand ends after where it starts.
pub proof fn lemma_binary(t: Seq<Tok>, i: int, n: int)
    requires
        0 <= i <= t.len(),
    ensures
        binary(t, i, n) is Some ==> ahead(t, i, binary(t, i, n)->0),
    decreases left(t, i), 0nat,
{
    if OR <= n <= MUL {
        if let Some(e) = binary(t, i, n + 1) {
            if ahead(t, i, e) {
                lemma_tail(t, e, n);
            }
        }
    }
}

/// The rule of the level `min` reads a tighter one's, then what `climb` reads.
pub proof fn lemma_climb(t: Seq<Tok>, i: int, n: int, min: int)
    requires
        0 <= i <= t.len(),
        OR <= min <= n <= MUL + 1,
    ensures
        binary(t, i, min) == match binary(t, i, n) {
            Some(e) => climb(t, e, n - 1, min),
            None => None,
        },
    decreases n - min,
{
    if min < n {
        lemma_binary(t, i, n);
        lemma_climb(t, i, n - 1, min);
    }
}

/// The levels above `to` read nothing where none of their operators stands.
pub proof fn lemma_idle(t: Seq<Tok>, i: int, from: int, to: int, min: int)
    requires
        min - 1 <= to <= from,
        level(t, i) <= to || level(t, i) > from,
    ensures
        climb(t, i, from, min) == climb(t, i, to, min),
    decreases from - to,
{
    if to < from {
        lemma_idle(t, i, from - 1, to, min);
    }
}

/// One step of a run of the level `at`: its operand, then the run goes on.
pub proof fn lemma_run(t: Seq<Tok>, i: int, at: int, min: int)
    requires
        0 <= i <= t.len(),
        OR <= min <= at <= MUL,
        at != CMP,
        level(t, i) == at,
    ensures
        ({
            let next = operand_at(t, i, at);
            climb(t, i, at, min) == if on_any(t, next, operands()) {
                match binary(t, next, at + 1) {
                    Some(e) => climb(t, e, at, min),
                    None => None,
                }
            } else {
                None
            }
        }),
{
    lemma_binary(t, operand_at(t, i, at), at + 1);
}

/// The one operator of a comparison, then the looser levels.
pub proof fn lemma_compared(t: Seq<Tok>, i: int, min: int)
    requires
        OR <= min <= CMP,
        level(t, i) == CMP,
    ensures
        climb(t, i, CMP as int, min) == match comparison(t, i) {
            Some(e) => climb(t, e, CMP - 1, min),
            None => None,
        },
{
    assert(tail(t, i, CMP as int) == comparison(t, i));
}

/// The arguments of a call end after they start.
pub proof fn lemma_more(t: Seq<Tok>, i: int)
    requires
        0 <= i,
    ensures
        more(t, i) is Some ==> ahead(t, i, more(t, i)->0),
        arguments(t, i) is Some ==> ahead(t, i, arguments(t, i)->0),
    decreases left(t, i),
{
    if on(t, i, K::COMMA) {
        lemma_more(t, i + 1);
    }
    if let Some(e) = expr_at(t, i) {
        if ahead(t, i, e) {
            lemma_more(t, e);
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
