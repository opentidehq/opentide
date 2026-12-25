//! The search syntax's grammar, as the specification the parser is proved
//! equal to: each rule is a reader, from where it starts to where it ends
//! (`None` when the tokens there are not one). Datadog publishes no grammar:
//! this one is the parser's own reading, written as rules
//! (docs/internal/rfc-datadog-cloud-siem.md, §6.3).
//!
//! It is read by a proof run alone. The rules read significant tokens:
//! `tokens_in` of the source's `lexemes_of`. What a term glues together is
//! what `touching` says has nothing between. `value` is whether a rule stands
//! inside a value group, where no field is read. A rule goes on after another
//! only where that one read a token, which the guards `ahead` say to Verus, so
//! that the rules terminate; every rule reads one, so they refuse nothing.

use crate::syntax::SyntaxKind as K;
use opentide_parse::{Tok, touching};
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

/// Whether token `i` is the word `text`, exactly.
pub open spec fn word(t: Seq<Tok>, i: int, text: Seq<char>) -> bool {
    on(t, i, K::WORD) && t[i].text == text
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

// ---- The sets
/// The kinds no rule sees: white space, and the end's own kind.
pub open spec fn unread() -> ISet<u16> {
    ISet::new(|k: u16| k == K::WHITESPACE.code() || k == K::EOF.code())
}

/// What a clause may start with, when it is no operator.
pub open spec fn starts() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::WORD.code() || k == K::NUMBER.code() || k == K::ESCAPE.code() || k
                == K::PHRASE_TOKEN.code() || k == K::UNCLOSED_PHRASE.code() || k == K::STAR.code()
                || k == K::QUESTION.code() || k == K::COMMA.code() || k == K::MINUS.code() || k
                == K::PLUS.code() || k == K::BANG.code() || k == K::TILDE.code() || k
                == K::CARET.code() || k == K::LT.code() || k == K::LT_EQ.code() || k == K::GT.code()
                || k == K::GT_EQ.code() || k == K::L_PAREN.code() || k == K::L_BRACK.code() || k
                == K::L_BRACE.code(),
    )
}

/// What a field may be made of, before its colon.
pub open spec fn field_pieces() -> ISet<u16> {
    ISet::new(|k: u16| cidr_field_pieces().contains(k) || k == K::COMMA.code())
}

/// What the attribute of `CIDR(...)` is made of: a comma ends it.
pub open spec fn cidr_field_pieces() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::WORD.code() || k == K::NUMBER.code() || k == K::ESCAPE.code() || k
                == K::STAR.code() || k == K::QUESTION.code() || k == K::MINUS.code() || k
                == K::PLUS.code() || k == K::EQ.code(),
    )
}

/// What a CIDR block is made of.
pub open spec fn cidr_pieces() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::WORD.code() || k == K::NUMBER.code() || k == K::COLON.code() || k
                == K::ESCAPE.code(),
    )
}

/// What a term is made of, where it touches.
pub open spec fn term_pieces() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::WORD.code() || k == K::NUMBER.code() || k == K::ESCAPE.code() || k
                == K::STAR.code() || k == K::QUESTION.code() || k == K::COLON.code() || k
                == K::COMMA.code() || k == K::MINUS.code() || k == K::PLUS.code() || k
                == K::EQ.code() || k == K::BANG.code() || k == K::TILDE.code() || k
                == K::CARET.code() || k == K::LT.code() || k == K::LT_EQ.code() || k == K::GT.code()
                || k == K::GT_EQ.code() || k == K::PHRASE_TOKEN.code() || k
                == K::UNCLOSED_PHRASE.code(),
    )
}

/// The comparison operators.
pub open spec fn compares() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::GT.code() || k == K::GT_EQ.code() || k == K::LT.code() || k == K::LT_EQ.code(),
    )
}

/// What closes a range.
pub open spec fn closers() -> ISet<u16> {
    ISet::new(|k: u16| k == K::R_BRACK.code() || k == K::R_BRACE.code())
}

// ---- Boolean structure
/// `source: or_expr?`: whether the grammar accepts `t`.
pub open spec fn accepts(t: Seq<Tok>) -> bool {
    t.len() == 0 || clause(t, 0) && or_expr(t, 0, false) == Some(t.len() as int)
}

/// Whether token `i` is `"OR" | "||"`.
pub open spec fn or_at(t: Seq<Tok>, i: int) -> bool {
    word(t, i, "OR"@) || word(t, i, "||"@)
}

/// Whether token `i` is `"AND" | "&&"`.
pub open spec fn and_at(t: Seq<Tok>, i: int) -> bool {
    word(t, i, "AND"@) || word(t, i, "&&"@)
}

/// Whether token `i` is a modifier: `"-" | "!" | "NOT"`, and `"+"` outside a
/// value group.
pub open spec fn modifier(t: Seq<Tok>, i: int, value: bool) -> bool {
    on(t, i, K::MINUS) || on(t, i, K::BANG) || on(t, i, K::PLUS) && !value || word(t, i, "NOT"@)
}

/// Whether a clause starts at token `i`.
pub open spec fn clause(t: Seq<Tok>, i: int) -> bool {
    on_any(t, i, starts()) && !or_at(t, i) && !and_at(t, i)
}

/// `or_expr: and_expr (("OR" | "||") and_expr)*`.
pub open spec fn or_expr(t: Seq<Tok>, i: int, value: bool) -> Option<int>
    decreases left(t, i), 4nat,
{
    match and_expr(t, i, value) {
        Some(e) => if ahead(t, i, e) {
            ors(t, e, value)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `(("OR" | "||") and_expr)*`.
pub open spec fn ors(t: Seq<Tok>, i: int, value: bool) -> Option<int>
    decreases left(t, i), 5nat,
{
    if !or_at(t, i) {
        Some(i)
    } else if clause(t, i + 1) {
        or_expr(t, i + 1, value)
    } else {
        None
    }
}

/// `and_expr: unary (("AND" | "&&")? unary)*`.
pub open spec fn and_expr(t: Seq<Tok>, i: int, value: bool) -> Option<int>
    decreases left(t, i), 3nat,
{
    match unary(t, i, value) {
        Some(e) => if ahead(t, i, e) {
            ands(t, e, value)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `(("AND" | "&&")? unary)*`.
pub open spec fn ands(t: Seq<Tok>, i: int, value: bool) -> Option<int>
    decreases left(t, i), 4nat,
{
    if and_at(t, i) {
        if clause(t, i + 1) {
            and_expr(t, i + 1, value)
        } else {
            None
        }
    } else if clause(t, i) {
        and_expr(t, i, value)
    } else {
        Some(i)
    }
}

/// `unary: modifier? primary`. A `!` touches what it negates.
pub open spec fn unary(t: Seq<Tok>, i: int, value: bool) -> Option<int>
    decreases left(t, i), 2nat,
{
    if !modifier(t, i, value) {
        primary(t, i, value)
    } else if on(t, i, K::BANG) && !touching(t, i) || modifier(t, i + 1, value) || !clause(
        t,
        i + 1,
    ) {
        None
    } else {
        primary(t, i + 1, value)
    }
}

/// `primary: group | cidr | "*" ":" "*" | field ":" ... | value`: the last
/// alone inside a value group, or a group of values.
pub open spec fn primary(t: Seq<Tok>, i: int, value: bool) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::L_PAREN) {
        group(t, i, value)
    } else if value {
        term_or_range(t, i)
    } else if cidr_at(t, i) {
        cidr(t, i)
    } else if match_all(t, i) {
        Some(i + 3)
    } else {
        match field(t, i) {
            Some(colon) => if ahead(t, i, colon) {
                field_value(t, colon)
            } else {
                None
            },
            None => term_or_range(t, i),
        }
    }
}

/// `group: "(" or_expr ")"`.
pub open spec fn group(t: Seq<Tok>, i: int, value: bool) -> Option<int>
    decreases left(t, i), 0nat,
{
    if clause(t, i + 1) && 0 <= i {
        then(t, or_expr(t, i + 1, value), K::R_PAREN)
    } else {
        None
    }
}

// ---- Clauses
/// Whether `CIDR(` is at token `i`, glued.
pub open spec fn cidr_at(t: Seq<Tok>, i: int) -> bool {
    word(t, i, "CIDR"@) && touching(t, i) && on(t, i + 1, K::L_PAREN)
}

/// Whether `"*" ":" "*"` is at token `i`: glued, and a clause by itself.
pub open spec fn match_all(t: Seq<Tok>, i: int) -> bool {
    &&& on(t, i, K::STAR) && touching(t, i)
    &&& on(t, i + 1, K::COLON) && touching(t, i + 1)
    &&& on(t, i + 2, K::STAR)
    &&& !glued(t, i + 2, term_pieces())
}

/// Whether the token after `i` touches it, and is one of `set`.
pub open spec fn glued(t: Seq<Tok>, i: int, set: ISet<u16>) -> bool {
    touching(t, i) && on_any(t, i + 1, set)
}

/// The most tokens a field has: past them its colon is one in a term.
pub open spec fn longest_field() -> nat {
    1_024
}

/// The colon of the field at token `i`, which touches it: a phrase, `*`, or
/// pieces that start with none of `- + =`.
pub open spec fn field(t: Seq<Tok>, i: int) -> Option<int> {
    if (on(t, i, K::PHRASE_TOKEN) || on(t, i, K::STAR)) && touching(t, i) && on(
        t,
        i + 1,
        K::COLON,
    ) {
        Some(i + 1)
    } else if on_any(t, i, field_pieces()) && !on(t, i, K::MINUS) && !on(t, i, K::PLUS) && !on(
        t,
        i,
        K::EQ,
    ) {
        colon(t, i, longest_field())
    } else {
        None
    }
}

/// The colon after at most `n` pieces that touch, from token `i` on.
pub open spec fn colon(t: Seq<Tok>, i: int, n: nat) -> Option<int>
    decreases n,
{
    if n == 0 || !touching(t, i) {
        None
    } else if on(t, i + 1, K::COLON) {
        Some(i + 1)
    } else if on_any(t, i + 1, field_pieces()) {
        colon(t, i + 1, (n - 1) as nat)
    } else {
        None
    }
}

/// `":" (group | term_or_range)`, at the colon `i`: the values of a field.
/// After a space, a value is not what `next_clause` reads.
pub open spec fn field_value(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 6nat,
{
    if 0 <= i < t.len() && on(t, i + 1, K::L_PAREN) {
        group(t, i + 1, true)
    } else if on_any(t, i + 1, starts()) && (touching(t, i) || !next_clause(t, i + 1)) {
        term_or_range(t, i + 1)
    } else {
        None
    }
}

/// Whether what is at token `i` can only be an operator or another clause:
/// `NOT`, `CIDR(` or a field. A `-`, `!` or `+` is a piece of the value there.
pub open spec fn next_clause(t: Seq<Tok>, i: int) -> bool {
    or_at(t, i) || and_at(t, i) || word(t, i, "NOT"@) || cidr_at(t, i) || field(t, i) is Some
}

/// Where the pieces of `set` that touch token `i`, one after another, end.
pub open spec fn glue(t: Seq<Tok>, i: int, set: ISet<u16>) -> int
    decreases left(t, i),
{
    if glued(t, i, set) {
        glue(t, i + 1, set)
    } else {
        i + 1
    }
}

/// `cidr: "CIDR" "(" field ("," block)* ")"`.
pub open spec fn cidr(t: Seq<Tok>, i: int) -> Option<int> {
    if on_any(t, i + 2, cidr_pieces()) && !on(t, i + 2, K::COLON) {
        blocks(t, glue(t, i + 2, cidr_field_pieces()))
    } else {
        None
    }
}

/// `("," block)* ")"`.
pub open spec fn blocks(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if on(t, i, K::COMMA) {
        if on_any(t, i + 1, cidr_pieces()) && ahead(t, i, glue(t, i + 1, cidr_pieces())) {
            blocks(t, glue(t, i + 1, cidr_pieces()))
        } else {
            None
        }
    } else if on(t, i, K::R_PAREN) {
        Some(i + 1)
    } else {
        None
    }
}

// ---- Values
/// `term_or_range: comparison | range | phrase | term`.
pub open spec fn term_or_range(t: Seq<Tok>, i: int) -> Option<int> {
    if on_any(t, i, compares()) {
        if glued(t, i, term_pieces()) && !on_any(t, i + 1, compares()) {
            term(t, i + 1)
        } else {
            None
        }
    } else if on(t, i, K::L_BRACK) || on(t, i, K::L_BRACE) {
        range(t, i)
    } else {
        term(t, i)
    }
}

/// The pieces that touch, from token `i`: a term, or a phrase alone. One that
/// is never closed is an error.
pub open spec fn term(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if on(t, i, K::UNCLOSED_PHRASE) {
        None
    } else if glued(t, i, term_pieces()) {
        term(t, i + 1)
    } else {
        Some(i + 1)
    }
}

/// `range: ("[" | "{") bound "TO" bound ("]" | "}")`.
pub open spec fn range(t: Seq<Tok>, i: int) -> Option<int> {
    let to = bound(t, i + 1);
    let close = bound(t, to + 1);
    if bounds(t, i + 1) && !on_to(t, i + 1) && on_to(t, to) && bounds(t, to + 1) && on_any(
        t,
        close,
        closers(),
    ) {
        Some(close + 1)
    } else {
        None
    }
}

/// Whether a bound may start at token `i`: at any but a closer.
pub open spec fn bounds(t: Seq<Tok>, i: int) -> bool {
    0 <= i < t.len() && !on_any(t, i, closers())
}

/// Whether token `i` is the word `TO`, in either case.
pub open spec fn on_to(t: Seq<Tok>, i: int) -> bool {
    word(t, i, "TO"@) || word(t, i, "to"@) || word(t, i, "To"@) || word(t, i, "tO"@)
}

/// Where the bound at token `i` ends: before white space or a closer.
pub open spec fn bound(t: Seq<Tok>, i: int) -> int
    decreases left(t, i),
{
    if touching(t, i) && !on_any(t, i + 1, closers()) {
        bound(t, i + 1)
    } else {
        i + 1
    }
}

} // verus!
