//! The grammar of a condition (sigma-1.0, "Condition grammar"), as the
//! specification the parser is proved equal to: each rule is a reader, from
//! where it starts to where it ends (`None` when the tokens there are not one).
//!
//! It is read by a proof run alone. The rules read the significant tokens of a
//! document whose conditions are cut into words (`lexer::splice`). A rule goes
//! on after another only where that one read a token, which the guards `ahead`
//! say to Verus, so that the rules terminate; every rule reads one, so they
//! refuse nothing.
//!
//! Three readings are in the grammar that the checks refuse later. `AND` and `OR`
//! between two operands, which only HarfangLab reads: the dialect is no input.
//! Sigma 1's aggregation. And a pattern (`sel*`) as an operand, which names no
//! search identifier.

use crate::syntax::SyntaxKind as K;
use opentide_parse::Tok;
use vstd::prelude::*;

verus! {

/// What a word says: its text, with its escapes read when it was cut out of a
/// double-quoted scalar (`model::word`).
pub uninterp spec fn means(text: Seq<char>) -> Seq<char>;

/// Whether token `i` is a `kind`: past the last, none is.
pub open spec fn on(t: Seq<Tok>, i: int, kind: K) -> bool {
    0 <= i < t.len() && t[i].kind.0 == kind.code()
}

/// Whether the kind of token `i` is one of `set`.
pub open spec fn on_any(t: Seq<Tok>, i: int, set: ISet<u16>) -> bool {
    0 <= i < t.len() && set.contains(t[i].kind.0)
}

/// Whether token `i` is the word `text`, exactly.
pub open spec fn word(t: Seq<Tok>, i: int, text: Seq<char>) -> bool {
    on(t, i, K::NAME) && means(t[i].text) == text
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

// ---- The sets
/// The tokens of a condition other than the quote marks around it.
pub open spec fn pieces() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::NAME.code() || k == K::L_PAREN.code() || k == K::R_PAREN.code() || k
                == K::PIPE.code() || k == K::COND_JUNK.code() || compares().contains(k),
    )
}

/// The comparison operators of an aggregation.
pub open spec fn compares() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::LT.code() || k == K::LT_EQ.code() || k == K::GT.code() || k == K::GT_EQ.code()
                || k == K::EQ.code(),
    )
}

// ---- The condition
/// `condition: quote? or_expr aggregation? quote?`, whole: no other piece of a
/// condition follows.
pub open spec fn condition(t: Seq<Tok>, i: int) -> Option<int> {
    match or_expr(t, past(t, i, K::QUOTE)) {
        Some(e) => match if on(t, e, K::PIPE) {
            aggregation(t, e)
        } else {
            Some(e)
        } {
            Some(end) => if on_any(t, end, pieces()) {
                None
            } else {
                Some(past(t, end, K::QUOTE))
            },
            None => None,
        },
        None => None,
    }
}

/// Past token `i` when it is a `kind`.
pub open spec fn past(t: Seq<Tok>, i: int, kind: K) -> int {
    if on(t, i, kind) {
        i + 1
    } else {
        i
    }
}

/// `or_expr: and_expr ("or" and_expr)*`.
pub open spec fn or_expr(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 3nat,
{
    match and_expr(t, i) {
        Some(e) => if ahead(t, i, e) {
            ors(t, e)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `("or" and_expr)*`.
pub open spec fn ors(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 4nat,
{
    if or_at(t, i) {
        or_expr(t, i + 1)
    } else {
        Some(i)
    }
}

/// Whether token `i` is `"or" | "OR"`.
pub open spec fn or_at(t: Seq<Tok>, i: int) -> bool {
    word(t, i, "or"@) || word(t, i, "OR"@)
}

/// `and_expr: not_expr ("and" not_expr)*`.
pub open spec fn and_expr(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    match not_expr(t, i) {
        Some(e) => if ahead(t, i, e) {
            ands(t, e)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `("and" not_expr)*`.
pub open spec fn ands(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 3nat,
{
    if and_at(t, i) {
        and_expr(t, i + 1)
    } else {
        Some(i)
    }
}

/// Whether token `i` is `"and" | "AND"`.
pub open spec fn and_at(t: Seq<Tok>, i: int) -> bool {
    word(t, i, "and"@) || word(t, i, "AND"@)
}

/// `not_expr: "not"* atom`.
pub open spec fn not_expr(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if word(t, i, "not"@) {
        not_expr(t, i + 1)
    } else {
        atom(t, i)
    }
}

/// `atom: "(" or_expr ")" | of_expr | name`, where `and` and `or` are no name.
pub open spec fn atom(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::L_PAREN) {
        match or_expr(t, i + 1) {
            Some(e) => if on(t, e, K::R_PAREN) {
                Some(e + 1)
            } else {
                None
            },
            None => None,
        }
    } else if names(t, i) {
        name(t, i)
    } else {
        None
    }
}

/// Whether token `i` is a name an operand may be.
pub open spec fn names(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::NAME) && !word(t, i, "and"@) && !word(t, i, "or"@)
}

/// `name | ("1" | "any" | "all") "of" ("them" | pattern)`: no other number may
/// stand before `of`.
pub open spec fn name(t: Seq<Tok>, i: int) -> Option<int> {
    if !(quantifies(t, i) && word(t, i + 1, "of"@)) {
        Some(i + 1)
    } else if (all_or_any(t, i) || word(t, i, "1"@)) && on(t, i + 2, K::NAME) {
        Some(i + 3)
    } else {
        None
    }
}

/// Whether token `i` is `"all" | "any"`.
pub open spec fn all_or_any(t: Seq<Tok>, i: int) -> bool {
    word(t, i, "all"@) || word(t, i, "any"@)
}

/// Whether token `i` is a quantifier when `of` follows: `all`, `any` or a number.
pub open spec fn quantifies(t: Seq<Tok>, i: int) -> bool {
    all_or_any(t, i) || on(t, i, K::NAME) && digits(means(t[i].text))
}

/// Whether `text` is made of digits.
pub open spec fn digits(text: Seq<char>) -> bool {
    forall|k: int| 0 <= k < text.len() ==> '0' <= #[trigger] text[k] <= '9'
}

// ---- Sigma 1's aggregation
/// `"|" ("near" or_expr | function arguments? ("by" name)? (compare name)?)`,
/// at the pipe `i`.
pub open spec fn aggregation(t: Seq<Tok>, i: int) -> Option<int> {
    if word(t, i + 1, "near"@) {
        or_expr(t, i + 2)
    } else if function(t, i + 1) {
        match arguments(t, i + 2) {
            Some(e) => match by(t, e) {
                Some(e) => compared(t, e),
                None => None,
            },
            None => None,
        }
    } else {
        None
    }
}

/// Whether token `i` is an aggregation function.
pub open spec fn function(t: Seq<Tok>, i: int) -> bool {
    word(t, i, "count"@) || word(t, i, "min"@) || word(t, i, "max"@) || word(t, i, "avg"@) || word(
        t,
        i,
        "sum"@,
    )
}

/// `("(" name? ")")?`.
pub open spec fn arguments(t: Seq<Tok>, i: int) -> Option<int> {
    let close = past(t, i + 1, K::NAME);
    if !on(t, i, K::L_PAREN) {
        Some(i)
    } else if on(t, close, K::R_PAREN) {
        Some(close + 1)
    } else {
        None
    }
}

/// `("by" name)?`.
pub open spec fn by(t: Seq<Tok>, i: int) -> Option<int> {
    if !word(t, i, "by"@) {
        Some(i)
    } else if on(t, i + 1, K::NAME) {
        Some(i + 2)
    } else {
        None
    }
}

/// `(compare name)?`.
pub open spec fn compared(t: Seq<Tok>, i: int) -> Option<int> {
    if !on_any(t, i, compares()) {
        Some(i)
    } else if on(t, i + 1, K::NAME) {
        Some(i + 2)
    } else {
        None
    }
}

} // verus!
