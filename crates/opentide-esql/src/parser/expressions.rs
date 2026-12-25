//! Expressions, constants and names: a Pratt loop in which `or` and `and`
//! chains and runs of `+ -` or `* / %` are one flat node each.
//!
//! The levels are `super`'s constants, from `OR` to `CAST`. What stands before the first
//! operator (`prefix`) says which levels may follow it: none tighter than `and` after a `not`, a
//! tuple or a match, which are conditions of their own.

use super::{
    ADDITIVE, AND, COMPARISON, CONDITION, Item, MULTIPLICATIVE, OR, Reserved, TEXTS, UNARY, WORDS,
    at, at_kw, comma_list, current, eat, eat_kw, expect, expect_kw, is, keyword, nth_kw, on,
    on_any, spelled, token_node, word,
};
#[cfg(verus_keep_ghost)]
use super::{CAST, eats, live, partly, ready};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{CompletedMarker, Marker, Parser, TokenSet};
#[cfg(verus_keep_ghost)]
use opentide_parse::{Tok, group_follows, touching};
use vstd::prelude::*;

/// Where an expression that went wrong stops eating tokens.
#[verus_spec(ensures true)]
const RECOVERY: TokenSet = K::set(&[
    K::PIPE,
    K::COMMA,
    K::SEMI,
    K::R_PAREN,
    K::R_BRACK,
    K::R_BRACE,
]);

/// The operators that go on after an operand, for an error's expected set.
#[verus_spec(ensures true)]
const CHAINS: TokenSet = K::set(&[K::OR_KW, K::AND_KW]);

#[verus_spec(ensures forall|k: u16| #[trigger] COMPARISON_OPS@.contains(k) <==> k == K::EQ_EQ.code() || k == K::NOT_EQ.code() || k == K::LT.code() || k == K::LT_EQ.code() || k == K::GT.code() || k == K::GT_EQ.code())]
const COMPARISON_OPS: TokenSet = K::set(&[K::EQ_EQ, K::NOT_EQ, K::LT, K::LT_EQ, K::GT, K::GT_EQ]);
/// What an operand may start with, for an error's expected set: a `not`, or a sign.
#[verus_spec(ensures true)]
const STARTS: TokenSet = K::set(&[K::NOT_KW, K::PLUS, K::MINUS]);

/// What follows an operand and is no operator: a match's, and a cast's.
#[verus_spec(ensures forall|k: u16| #[trigger] COLONS@.contains(k) <==> k == K::COLON.code() || k == K::COLON_COLON.code())]
const COLONS: TokenSet = K::set(&[K::COLON, K::COLON_COLON]);

#[verus_spec(ensures forall|k: u16| #[trigger] SIGNS@.contains(k) <==> k == K::PLUS.code() || k == K::MINUS.code())]
const SIGNS: TokenSet = K::set(&[K::PLUS, K::MINUS]);
#[verus_spec(ensures forall|k: u16| #[trigger] FACTORS@.contains(k) <==> k == K::STAR_TOKEN.code() || k == K::SLASH.code() || k == K::PERCENT.code())]
const FACTORS: TokenSet = K::set(&[K::STAR_TOKEN, K::SLASH, K::PERCENT]);

/// What starts a constant that is no word and no parameter.
#[verus_spec(ensures forall|k: u16| #[trigger] CONSTANTS@.contains(k) <==> k == K::NUMBER_LIT.code() || k == K::STRING_LIT.code() || k == K::L_BRACK.code())]
const CONSTANTS: TokenSet = K::set(&[K::NUMBER_LIT, K::STRING_LIT, K::L_BRACK]);

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Infix {
    Or,
    And,
    In { not: bool },
    IsNull,
    Like { not: bool },
    Comparison,
    Additive,
    Multiplicative,
}

#[verus_verify]
impl Infix {
    /// Its level.
    #[verus_spec(r => ensures r as int == level_of(self), OR <= r <= MULTIPLICATIVE)]
    fn level(self) -> u8 {
        match self {
            Self::Or => OR,
            Self::And => AND,
            Self::In { .. } | Self::IsNull | Self::Like { .. } => CONDITION,
            Self::Comparison => COMPARISON,
            Self::Additive => ADDITIVE,
            Self::Multiplicative => MULTIPLICATIVE,
        }
    }
}

/// The operator the parser is at.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r is Some ==> live(*p),
        p@.cut() || match r {
            Some(op) => is_op(op, p@.toks, p@.pos),
            None => g::operator(p@.toks, p@.pos) == 0,
        },
)]
fn infix(p: &Parser<'_>) -> Option<Infix> {
    proof! { reveal(g::operator); }
    let kind = current(p);
    if WORDS.contains(kind) {
        return word_infix(p);
    }
    if COMPARISON_OPS.contains(kind) {
        Some(Infix::Comparison)
    } else if SIGNS.contains(kind) {
        Some(Infix::Additive)
    } else if FACTORS.contains(kind) {
        Some(Infix::Multiplicative)
    } else {
        None
    }
}

/// [`infix`], at a word.
#[verus_spec(r =>
    requires
        ready(*p),
        live(*p),
        p@.cut() || g::worded(p@.toks, p@.pos),
    ensures
        p@.cut() || match r {
            Some(op) => is_op(op, p@.toks, p@.pos),
            None => g::operator(p@.toks, p@.pos) == 0,
        },
)]
fn word_infix(p: &Parser<'_>) -> Option<Infix> {
    proof! { reveal(g::operator); }
    let text = p.current_text();
    if spelled(text, K::OR_KW) {
        Some(Infix::Or)
    } else if spelled(text, K::AND_KW) {
        Some(Infix::And)
    } else if spelled(text, K::IN_KW) {
        Some(Infix::In { not: false })
    } else if spelled(text, K::IS_KW) {
        Some(Infix::IsNull)
    } else if spelled(text, K::LIKE_KW) || spelled(text, K::RLIKE_KW) {
        Some(Infix::Like { not: false })
    } else if !spelled(text, K::NOT_KW) {
        None
    } else if nth_kw(p, 1, K::IN_KW) {
        Some(Infix::In { not: true })
    } else if nth_kw(p, 1, K::LIKE_KW) || nth_kw(p, 1, K::RLIKE_KW) {
        Some(Infix::Like { not: true })
    } else {
        None
    }
}

/// Any expression.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::expr(old(p)@.toks, old(p)@.pos, OR as int)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn expr(p: &mut Parser<'_>) {
    expr_bp(p, OR);
}

/// An expression whose operators are all at `min` or tighter. Whether all of it is a value, at
/// `COMPARISON` or tighter: what a tuple holds.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        OR <= min <= UNARY,
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::expr(old(p)@.toks, old(p)@.pos, min as int)),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || min != OR || g::kw(old(p)@.toks, old(p)@.pos, K::NOT_KW) || r == (g::expr(old(p)@.toks, old(p)@.pos, COMPARISON as int) == Some(final(p)@.pos)),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || min != OR || !g::kw(old(p)@.toks, old(p)@.pos, K::NOT_KW) || !r,
    decreases old(p)@.left(), 25nat,
)]
pub(super) fn expr_bp(p: &mut Parser<'_>, min: u8) -> bool {
    if !p.enter() {
        return false;
    }
    let value = operators(p, min);
    p.exit();
    value
}

#[verus_spec(r =>
    requires
        ready(*old(p)),
        OR <= min <= UNARY,
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::expr(old(p)@.toks, old(p)@.pos, min as int)),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || min != OR || g::kw(old(p)@.toks, old(p)@.pos, K::NOT_KW) || r == (g::expr(old(p)@.toks, old(p)@.pos, COMPARISON as int) == Some(final(p)@.pos)),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || min != OR || !g::kw(old(p)@.toks, old(p)@.pos, K::NOT_KW) || !r,
    decreases old(p)@.left(), 24nat,
)]
fn operators(p: &mut Parser<'_>, min: u8) -> bool {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost i = p@.pos;
        let ghost whole = g::expr(t, i, min as int);
        let ghost value = g::expr(t, i, COMPARISON as int);
    }
    let start = prefix(p, min);
    proof! {
        if !p@.cut() {
            g::lemma_tightest(t, i, min as int);
            if g::kw(t, i, K::NOT_KW) {
                reveal(g::special);
            } else if !g::special(t, i) {
                g::lemma_tightest(t, i, COMPARISON as int);
            }
        }
    }
    let Some((mut lhs, mut ceiling)) = start else {
        // Nothing was read, which is reported: not that it is a condition.
        return true;
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            i == begun.pos,
            OR <= min <= UNARY,
            AND - 1 <= ceiling + 1,
            ceiling <= MULTIPLICATIVE,
            whole == g::expr(t, i, min as int),
            value == g::expr(t, i, COMPARISON as int),
            partly(p@, begun, whole, g::rest(t, p@.pos, min as int, ceiling as int)),
            p@.cut() || p@.errors != begun.errors || begun.pos < p@.pos,
            p@.cut() || p@.errors != begun.errors || min != OR || if g::kw(t, i, K::NOT_KW) {
                ceiling <= AND
            } else if ceiling <= AND {
                value matches Some(e) ==> e < p@.pos
            } else {
                value == g::rest(t, p@.pos, COMPARISON as int, ceiling as int)
            },
        decreases p@.left(),
    ))]
    loop {
        proof_decl! { let ghost before = p@; }
        let Some(op) = infix(p) else {
            p.at_set(CHAINS);
            proof! {
                if !p@.cut() {
                    g::lemma_rest_skip(t, before.pos, min as int, ceiling as int, 0);
                    g::lemma_rest_skip(t, before.pos, COMPARISON as int, ceiling as int, 0);
                }
            }
            return ceiling > AND;
        };
        let level = op.level();
        if level < min || level > ceiling {
            proof! {
                if !before.cut() {
                    if ceiling >= min {
                        g::lemma_rest_skip(t, before.pos, min as int, ceiling as int, min - 1);
                    }
                    if min == OR {
                        g::lemma_rest_skip(t, before.pos, COMPARISON as int, ceiling as int, 0);
                    }
                }
            }
            return ceiling > AND;
        }
        proof! {
            if !before.cut() {
                g::lemma_rest_skip(t, before.pos, min as int, ceiling as int, level as int);
                g::lemma_tail_ahead(t, before.pos, level as int);
                if ceiling > AND && level > AND {
                    g::lemma_rest_skip(t, before.pos, COMPARISON as int, ceiling as int, level as int);
                } else if ceiling > AND {
                    g::lemma_rest_skip(t, before.pos, COMPARISON as int, ceiling as int, AND as int);
                }
            }
        }
        lhs = operator(p, lhs, op);
        // Only a looser level may follow a run: `a and b == c` is no comparison's operand.
        ceiling = level - 1;
    }
}

/// The node of the infix operator `op` the parser is at, over `lhs`: a
/// function of its own so that the frame of the recursion (`expr_bp`,
/// `operators`, `prefix`, `atom`) stays small on a 1 MB stack.
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
        old(p)@.cut() || is_op(op, old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::tail(old(p)@.toks, old(p)@.pos, level_of(op))),
        final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || old(p)@.pos < final(p)@.pos,
    decreases old(p)@.left(), 22nat,
)]
fn operator(p: &mut Parser<'_>, lhs: CompletedMarker, op: Infix) -> CompletedMarker {
    proof! { reveal(g::comparison); reveal(g::expr); reveal(g::predicate); reveal(g::test); }
    let m = lhs.precede(p);
    let node = match op {
        Infix::Or => {
            run(p, op);
            K::OR_EXPRESSION
        }
        Infix::And => {
            run(p, op);
            K::AND_EXPRESSION
        }
        Infix::Additive | Infix::Multiplicative => {
            run(p, op);
            K::BINARY_EXPRESSION
        }
        Infix::Comparison => {
            p.bump();
            expr_bp(p, ADDITIVE);
            K::COMPARISON
        }
        _ => test(p, op),
    };
    m.complete(p, node.raw())
}

/// The rest of a predicate, at its operator: `in (...)`, `is null` or `like "a*"`; and its node.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.live(),
        old(p)@.cut() || is_op(op, old(p)@.toks, old(p)@.pos),
        op is In || op is IsNull || op is Like,
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::test(old(p)@.toks, old(p)@.pos)),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || old(p)@.pos < final(p)@.pos,
    decreases work(old(p)@), 21nat,
)]
fn test(p: &mut Parser<'_>, op: Infix) -> K {
    proof! { g::lemma_test(p@.toks, p@.pos); }
    match op {
        Infix::In { not } => {
            if not {
                p.bump_as(K::NOT_KW.raw());
            }
            p.bump_as(K::IN_KW.raw());
            in_values(p, false);
            K::IN_EXPRESSION
        }
        Infix::IsNull => {
            p.bump_as(K::IS_KW.raw());
            eat_kw(p, K::NOT_KW);
            expect_kw(p, K::NULL_KW);
            K::IS_NULL_EXPRESSION
        }
        Infix::Like { not } => {
            if not {
                p.bump_as(K::NOT_KW.raw());
            }
            let kw = if nth_kw(p, 0, K::LIKE_KW) {
                K::LIKE_KW
            } else {
                K::RLIKE_KW
            };
            p.bump_as(kw.raw());
            patterns(p);
            K::LIKE_EXPRESSION
        }
        // Not a predicate.
        _ => K::ERROR,
    }
}

/// The operators of `op`'s level and their operands, one flat run.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.live(),
        old(p)@.cut() || is_op(op, old(p)@.toks, old(p)@.pos),
        op is Or || op is And || op is Additive || op is Multiplicative,
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::run(old(p)@.toks, old(p)@.pos, level_of(op))),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
    decreases work(old(p)@), 21nat,
)]
fn run(p: &mut Parser<'_>, op: Infix) {
    proof! { reveal(g::run); reveal(g::expr); reveal(g::operator); }
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost level = level_of(op);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            level == level_of(op),
            op is Or || op is And || op is Additive || op is Multiplicative,
            partly(p@, begun, g::run(t, begun.pos, level), g::run(t, p@.pos, level)),
            p@.left() <= begun.left(),
        invariant_except_break
            p@.cut() || g::operator(t, p@.pos) == level,
            p@.cut() || p@.live(),
        ensures
            ready(*p),
            p@.reads(begun, g::run(t, begun.pos, level)),
            begun.live() ==> p@.left() < begun.left(),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::run); reveal(g::expr); reveal(g::operator); }
        match op {
            Infix::Or => p.bump_as(K::OR_KW.raw()),
            Infix::And => p.bump_as(K::AND_KW.raw()),
            _ => p.bump(),
        }
        expr_bp(p, op.level() + 1);
        let more = match op {
            Infix::Or => at_kw(p, K::OR_KW),
            Infix::And => at_kw(p, K::AND_KW),
            Infix::Additive => on_any(p, 0, &SIGNS),
            _ => on_any(p, 0, &FACTORS),
        };
        if !more {
            break;
        }
    }
}

/// What stands before the first binary operator: a `not`, a tuple before `in` or a match where a
/// condition may stand, or a sign or a primary expression; and the loosest level that may follow.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        OR <= min <= UNARY,
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::tightest(old(p)@.toks, old(p)@.pos, min as int)),
        r is None ==> final(p)@.cut() || final(p)@.errors.len() > old(p)@.errors.len(),
        r matches Some((_, ceiling)) ==> {
            &&& ceiling == AND || ceiling == MULTIPLICATIVE
            &&& final(p)@.cut() || final(p)@.errors != old(p)@.errors || ceiling == g::ceiling(
                old(p)@.toks,
                old(p)@.pos,
                min as int,
            )
            &&& ceiling == AND && !final(p)@.cut() && final(p)@.errors == old(p)@.errors
                && !g::kw(old(p)@.toks, old(p)@.pos, K::NOT_KW) ==> (g::expr(
                old(p)@.toks,
                old(p)@.pos,
                COMPARISON as int,
            ) matches Some(e) ==> e < final(p)@.pos)
        },
    decreases old(p)@.left(), 23nat,
)]
fn prefix(p: &mut Parser<'_>, min: u8) -> Option<(CompletedMarker, u8)> {
    proof_decl! { let ghost begun = p@; }
    proof! { g::lemma_starts(p@.toks, p@.pos); }
    // `not` is a keyword only where a boolean expression may start: as the
    // operand of an arithmetic or comparison operator it is a name
    // (`a == not 2` is an error, and so is `a / not in (...)`).
    p.at_set(if min <= CONDITION { STARTS } else { SIGNS });
    if min <= CONDITION && nth_kw(p, 0, K::NOT_KW) {
        let m = p.start();
        p.bump_as(K::NOT_KW.raw());
        expr_bp(p, CONDITION);
        return Some((m.complete(p, K::NOT_EXPRESSION.raw()), AND));
    }
    let kind = current(p);
    if SIGNS.contains(kind) {
        proof! {
            if !p@.cut() {
                g::lemma_sign(p@.toks, p@.pos);
            }
        }
        let m = p.start();
        p.bump();
        expr_bp(p, UNARY);
        return Some((m.complete(p, K::UNARY_EXPRESSION.raw()), MULTIPLICATIVE));
    }
    let mut lhs = if is(kind, K::L_PAREN) {
        let (group, tuple) = parenthesized(p, min <= CONDITION);
        if tuple {
            let lhs = tuple_in(p, group);
            proof! {
                if !p@.cut() && p@.errors == begun.errors {
                    g::lemma_special(begun.toks, begun.pos);
                }
            }
            return Some((lhs, AND));
        }
        group
    } else {
        atom(p)?
    };
    // Most operands have neither.
    if on_any(p, 0, &COLONS) {
        lhs = cast_chain(p, lhs);
        if min <= CONDITION && on(p, 0, K::COLON) {
            proof! {
                if !p@.cut() && p@.errors == begun.errors {
                    g::lemma_special(begun.toks, begun.pos);
                }
            }
            let m = lhs.precede(p);
            p.bump();
            signed_constant(p);
            return Some((m.complete(p, K::MATCH_EXPRESSION.raw()), AND));
        }
    }
    Some((lhs, MULTIPLICATIVE))
}

/// A primary expression that is not in parentheses.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.cut() || !g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::atom(old(p)@.toks, old(p)@.pos)),
        r is None ==> final(p)@.cut() || final(p)@.errors.len() > old(p)@.errors.len(),
    decreases old(p)@.left(), 6nat,
)]
fn atom(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! { reveal(g::atom); reveal(g::arguments); reveal(g::expr); reveal(g::name); reveal(g::reserves); }
    let kind = current(p);
    if WORDS.contains(kind) {
        word_atom(p)
    } else if is(kind, K::QUOTED_IDENT) {
        Some(quoted_atom(p))
    } else if CONSTANTS.contains(kind) {
        constant(p)
    } else if is(kind, K::PARAM) {
        Some(param_atom(p))
    } else {
        p.err_recover("expected an expression", RECOVERY);
        None
    }
}

#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        live(*old(p)),
        old(p)@.cut() || g::worded(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::atom(old(p)@.toks, old(p)@.pos)),
        r is None ==> final(p)@.cut() || final(p)@.errors.len() > old(p)@.errors.len(),
    decreases old(p)@.left(), 5nat,
)]
fn word_atom(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! { reveal(g::atom); reveal(g::arguments); reveal(g::expr); }
    let text = p.current_text();
    if is_literal(text) {
        constant(p)
    } else if on(p, 1, K::L_PAREN) && on(p, 0, K::WORD) {
        Some(function_call(p))
    } else if spelled(text, K::FIRST_KW) || spelled(text, K::LAST_KW) {
        // A keyword here, as in tree-sitter's lexer: only a function name.
        p.err_recover(
            "`first` and `last` name functions: quote a field of that name",
            RECOVERY,
        );
        None
    } else {
        Some(qualified_name(p))
    }
}

/// Whether `text` is `null`, `true` or `false`.
#[verus_spec(r => ensures r == (g::keyword(text@) == Some(K::NULL_KW) || g::keyword(text@) == Some(K::TRUE_KW) || g::keyword(text@) == Some(K::FALSE_KW)))]
pub(super) fn is_literal(text: &str) -> bool {
    spelled(text, K::NULL_KW) || spelled(text, K::TRUE_KW) || spelled(text, K::FALSE_KW)
}

/// Whether the parser is at `null`, `true` or `false`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> live(*p),
        p@.cut() || r == g::literal(p@.toks, p@.pos),
)]
fn at_literal(p: &Parser<'_>) -> bool {
    match word(p) {
        Some(text) => is_literal(text),
        None => false,
    }
}

/// A name in backquotes, or a call of the function it names.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        live(*old(p)),
        g::on(old(p)@.toks, old(p)@.pos, K::QUOTED_IDENT),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::atom(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 5nat,
)]
fn quoted_atom(p: &mut Parser<'_>) -> CompletedMarker {
    proof! { reveal(g::atom); reveal(g::arguments); reveal(g::expr); reveal(g::name); reveal(g::reserves); }
    if on(p, 1, K::L_PAREN) {
        function_call(p)
    } else {
        qualified_name(p)
    }
}

#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        live(*old(p)),
        g::on(old(p)@.toks, old(p)@.pos, K::PARAM),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::atom(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 5nat,
)]
fn param_atom(p: &mut Parser<'_>) -> CompletedMarker {
    proof! { reveal(g::atom); reveal(g::arguments); reveal(g::expr); reveal(g::name); reveal(g::reserves); }
    if on(p, 1, K::DOT) {
        qualified_name(p)
    } else if on(p, 1, K::L_PAREN) {
        function_call(p)
    } else {
        parameter(p)
    }
}

/// `( expr )`, or the `( a, b )` of a tuple, which only `in` may follow and only where a condition
/// may stand (`tuple_ok`). Whether it is a tuple.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        live(*old(p)),
        g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if r.1 { if tuple_ok { g::tuple(old(p)@.toks, old(p)@.pos) } else { None } } else { g::atom(old(p)@.toks, old(p)@.pos) }),
        final(p)@.cut() || r.1 || g::tupled(old(p)@.toks, old(p)@.pos) is None,
        final(p)@.cut() || !r.1 || g::atom(old(p)@.toks, old(p)@.pos) is None,
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 5nat,
)]
fn parenthesized(p: &mut Parser<'_>, tuple_ok: bool) -> (CompletedMarker, bool) {
    proof! { reveal(g::tupled); reveal(g::expr); reveal(g::tuple); reveal(g::list); reveal(g::atom); reveal(g::arguments); }
    let m = p.start();
    p.bump();
    let value = expr_bp(p, OR);
    if at(p, K::COMMA) {
        return (tuple_values(p, m, value, tuple_ok), true);
    }
    expect(p, K::R_PAREN, "expected `)`");
    (m.complete(p, K::PARENTHESIZED_EXPRESSION.raw()), false)
}

/// The values of a tuple after its first, and its `)`.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        live(*old(p)),
        g::on(old(p)@.toks, old(p)@.pos, K::COMMA),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, match g::then(old(p)@.toks, g::list(old(p)@.toks, old(p)@.pos + 1, Item::Operand), K::R_PAREN) { Some(e) => if value && tuple_ok && g::within(old(p)@.toks, e) { Some(e) } else { None }, None => None }),
    decreases old(p)@.left(), 5nat,
)]
fn tuple_values(p: &mut Parser<'_>, m: Marker, value: bool, tuple_ok: bool) -> CompletedMarker {
    if !value {
        p.error("a tuple holds values: put a condition in it in parentheses");
    }
    p.bump();
    comma_list(p, Item::Operand);
    expect(p, K::R_PAREN, "expected `)`");
    if !(tuple_ok && at_in(p)) {
        p.error("a tuple of values is only valid before `in`");
    }
    m.complete(p, K::IN_TUPLE.raw())
}

/// Whether the parser is at `in` or `not in`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        r ==> live(*final(p)),
        final(p)@.cut() || r == g::within(old(p)@.toks, old(p)@.pos),
)]
fn at_in(p: &mut Parser<'_>) -> bool {
    at_kw(p, K::IN_KW) || at_kw(p, K::NOT_KW) && nth_kw(p, 1, K::IN_KW)
}

/// `in (from ...)` after a tuple.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, if !g::within(old(p)@.toks, old(p)@.pos) { Some(old(p)@.pos) } else if g::queried(old(p)@.toks, g::after(old(p)@.toks, old(p)@.pos)) { g::subquery(old(p)@.toks, g::after(old(p)@.toks, old(p)@.pos)) } else { None }),
    decreases old(p)@.left(), 5nat,
)]
fn tuple_in(p: &mut Parser<'_>, tuple: CompletedMarker) -> CompletedMarker {
    proof! { reveal(g::values); reveal(g::list); reveal(g::subquery); }
    if !at_in(p) {
        return tuple;
    }
    let m = tuple.precede(p);
    eat_kw(p, K::NOT_KW);
    p.bump_as(K::IN_KW.raw());
    in_values(p, true);
    m.complete(p, K::IN_EXPRESSION.raw())
}

/// The values of `IN (...)`, or a subquery.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if tuple && !g::queried(old(p)@.toks, old(p)@.pos) { None } else { g::values(old(p)@.toks, old(p)@.pos) }),
    decreases old(p)@.left(), 4nat,
)]
fn in_values(p: &mut Parser<'_>, tuple: bool) {
    proof! { reveal(g::values); reveal(g::list); reveal(g::subquery); reveal(g::from); reveal(g::pipeline); reveal(g::item); }
    if on(p, 0, K::L_PAREN) && is_subquery(p) {
        super::commands::source_subquery(p);
        return;
    }
    if tuple {
        p.error("a tuple compares only against a subquery: `(a, b) in (from ...)`");
    }
    if expect(p, K::L_PAREN, "expected `(` after `in`") {
        comma_list(p, Item::Operand);
        expect(p, K::R_PAREN, "expected `)`");
    }
}

/// Whether the `(` ahead opens `(FROM ...)`, `(TS ...)` or `(ROW ...)`.
#[verus_spec(r =>
    requires
        ready(*p),
        live(*p),
        g::on(p@.toks, p@.pos, K::L_PAREN),
    ensures
        p@.cut() || r == g::queried(p@.toks, p@.pos),
)]
fn is_subquery(p: &Parser<'_>) -> bool {
    nth_kw(p, 1, K::FROM_KW) || nth_kw(p, 1, K::TS_KW) || nth_kw(p, 1, K::ROW_KW)
}

/// Whether a list of patterns starts here, and no primary expression in parentheses
/// (`("a"::keyword)`).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> live(*p),
        p@.cut() || r == g::listing(p@.toks, p@.pos),
)]
fn at_list(p: &Parser<'_>) -> bool {
    on(p, 0, K::L_PAREN)
        && (on(p, 1, K::STRING_LIT) || on(p, 1, K::PARAM) && !is_name_param(p.nth_text(1)))
        && (on(p, 2, K::COMMA) || on(p, 2, K::R_PAREN) && !on(p, 3, K::COLON_COLON))
}

/// The pattern of `LIKE`: a primary expression, or a parenthesised list of
/// strings and parameters.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::patterns(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 25nat,
)]
fn patterns(p: &mut Parser<'_>) {
    proof! { reveal(g::patterns); reveal(g::expr); reveal(g::list); }
    if at_list(p) {
        p.bump();
        comma_list(p, Item::Like);
        expect(p, K::R_PAREN, "expected `)`");
    } else {
        // For the next error's expected set: a list may stand here.
        at(p, K::L_PAREN);
        primary(p);
    }
}

/// A string or a parameter.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::plain(old(p)@.toks, old(p)@.pos, Item::Like)),
)]
pub(super) fn like_pattern(p: &mut Parser<'_>) {
    proof! { reveal(g::plain); }
    if at_value_param(p) {
        token_node(p, K::PARAM, K::PARAMETER);
    } else if on(p, 0, K::STRING_LIT) {
        token_node(p, K::STRING_LIT, K::STRING);
    } else {
        p.err_recover("expected a string or a parameter", RECOVERY);
    }
}

/// A primary expression and its casts.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::expr(old(p)@.toks, old(p)@.pos, CAST as int)),
    decreases old(p)@.left(), 24nat,
)]
pub(super) fn primary(p: &mut Parser<'_>) {
    proof! { reveal(g::expr); reveal(g::atom); reveal(g::comparison); reveal(g::conditional); reveal(g::predicate); reveal(g::run); reveal(g::special); reveal(g::arguments); reveal(g::tupled); reveal(g::tuple); reveal(g::list); }
    let lhs = if on(p, 0, K::L_PAREN) {
        Some(parenthesized(p, false).0)
    } else {
        atom(p)
    };
    if let Some(lhs) = lhs {
        cast_chain(p, lhs);
        // For the next error's expected set: a cast may follow.
        at(p, K::COLON_COLON);
    }
}

/// `x::type::type`: a primary expression with its casts.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::casts(old(p)@.toks, old(p)@.pos)),
)]
fn cast_chain(p: &mut Parser<'_>, lhs: CompletedMarker) -> CompletedMarker {
    proof_decl! { let ghost begun = p@; }
    let mut lhs = lhs;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            partly(p@, begun, g::casts(begun.toks, begun.pos), g::casts(begun.toks, p@.pos)),
        decreases p@.left(),
    ))]
    while on(p, 0, K::COLON_COLON) {
        let m = lhs.precede(p);
        p.bump();
        type_name(p);
        lhs = m.complete(p, K::INLINE_CAST.raw());
    }
    lhs
}

/// `TypeName = Identifier`: the type after `::`. Anything else is an error,
/// and is left for the enclosing rule (a `|`, a string, the end).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::text(old(p)@.toks, old(p)@.pos) { Some(old(p)@.pos + 1) } else { None }),
)]
fn type_name(p: &mut Parser<'_>) {
    let t = p.start();
    // The lexer reads no `IDENT`: this is for the error's expected set.
    p.at(K::IDENT.raw());
    if on(p, 0, K::WORD) {
        token_node(p, K::IDENT, K::IDENTIFIER);
    } else if on(p, 0, K::QUOTED_IDENT) {
        token_node(p, K::QUOTED_IDENT, K::QUOTED_IDENTIFIER);
    } else {
        p.error("expected a type name after `::`");
    }
    t.complete(p, K::TYPE_NAME.raw());
}

/// The arguments of a call, and its `)`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::then(old(p)@.toks, g::arguments(old(p)@.toks, old(p)@.pos), K::R_PAREN)),
    decreases old(p)@.left(), 32nat,
)]
fn call_arguments(p: &mut Parser<'_>) {
    proof! { reveal(g::arguments); reveal(g::passed); reveal(g::expr); }
    if at(p, K::STAR_TOKEN) {
        token_node(p, K::STAR_TOKEN, K::STAR);
    } else if !at(p, K::R_PAREN) {
        passed(p);
    }
    expect(p, K::R_PAREN, "expected `)` after the arguments");
}

/// `a, b, {map}`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::passed(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 31nat,
)]
fn passed(p: &mut Parser<'_>) {
    proof! { reveal(g::passed); reveal(g::expr); }
    proof_decl! { let ghost begun = p@; }
    expr(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
        invariant_except_break
            partly(
                p@,
                begun,
                g::passed(begun.toks, begun.pos),
                if !g::on(begun.toks, p@.pos, K::COMMA) {
                    Some(p@.pos)
                } else if g::on(begun.toks, p@.pos + 1, K::L_BRACE) {
                    g::map(begun.toks, p@.pos + 1)
                } else {
                    g::passed(begun.toks, p@.pos + 1)
                },
            ),
            p@.cut() || p@.errors != begun.errors || begun.pos < p@.pos,
        ensures
            ready(*p),
            eats(p@, begun, g::passed(begun.toks, begun.pos)),
        decreases p@.left(),
    ))]
    while eat(p, K::COMMA) {
        proof! { reveal(g::passed); reveal(g::expr); }
        if at(p, K::L_BRACE) {
            map_expression(p);
            break;
        }
        expr(p);
    }
}

/// `name(args)`, `` `name`(args) ``, `?param(args)`.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        live(*old(p)),
        g::on(old(p)@.toks, old(p)@.pos, K::WORD) || g::on(old(p)@.toks, old(p)@.pos, K::QUOTED_IDENT) || g::on(old(p)@.toks, old(p)@.pos, K::PARAM),
        g::on(old(p)@.toks, old(p)@.pos + 1, K::L_PAREN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::then(old(p)@.toks, g::arguments(old(p)@.toks, old(p)@.pos + 2), K::R_PAREN)),
    decreases old(p)@.left(), 0nat,
)]
fn function_call(p: &mut Parser<'_>) -> CompletedMarker {
    let m = p.start();
    if on(p, 0, K::PARAM) {
        token_node(p, K::PARAM, K::PARAMETER);
    } else if on(p, 0, K::QUOTED_IDENT) {
        token_node(p, K::QUOTED_IDENT, K::QUOTED_IDENTIFIER);
    } else {
        token_node(p, K::IDENT, K::IDENTIFIER);
    }
    p.bump();
    // A call is charged two levels (this and its argument's): its frames are
    // twice a parenthesis's, and `max_depth` is set for parentheses.
    if p.enter() {
        call_arguments(p);
        p.exit();
    }
    m.complete(p, K::FUNCTION_CALL.raw())
}

/// `{ "key": value, ... }`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::map(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 0nat,
)]
pub(super) fn map_expression(p: &mut Parser<'_>) {
    proof! { reveal(g::map); reveal(g::entries); }
    let m = p.start();
    if !at(p, K::L_BRACE) {
        p.error("expected `{`");
    } else if p.enter() {
        p.bump();
        if !at(p, K::R_BRACE) {
            entries(p);
        }
        expect(p, K::R_BRACE, "expected `}`");
        p.exit();
    }
    m.complete(p, K::MAP_EXPRESSION.raw());
}

/// `"key": value, ...`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::entries(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 2nat,
)]
fn entries(p: &mut Parser<'_>) {
    proof! { reveal(g::entries); reveal(g::entry); }
    proof_decl! { let ghost begun = p@; }
    entry(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            partly(
                p@,
                begun,
                g::entries(begun.toks, begun.pos),
                if g::on(begun.toks, p@.pos, K::COMMA) {
                    g::entries(begun.toks, p@.pos + 1)
                } else {
                    Some(p@.pos)
                },
            ),
            p@.cut() || p@.errors != begun.errors || begun.pos < p@.pos,
        decreases p@.left(),
    ))]
    while eat(p, K::COMMA) {
        proof! { reveal(g::entries); reveal(g::entry); }
        entry(p);
    }
}

/// `"key": value`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::entry(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn entry(p: &mut Parser<'_>) {
    proof! { reveal(g::entry); reveal(g::map); }
    let entry = p.start();
    if at(p, K::STRING_LIT) {
        token_node(p, K::STRING_LIT, K::STRING);
    } else {
        p.error("expected a string key");
    }
    expect(p, K::COLON, "expected `:` after the key");
    if at(p, K::L_BRACE) {
        map_expression(p);
    } else {
        signed_constant(p);
    }
    entry.complete(p, K::MAP_ENTRY.raw());
}

/// `_constant`: null, an interval, a number, a boolean, a parameter, a string or an array.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::constant(old(p)@.toks, old(p)@.pos)),
        r is None ==> final(p)@.cut() || final(p)@.errors.len() > old(p)@.errors.len(),
)]
pub(super) fn constant(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! { reveal(g::constant); }
    let kind = current(p);
    if is(kind, K::NUMBER_LIT) {
        let number = number(p);
        if !on(p, 0, K::WORD) || at_reserved(p) {
            return Some(number);
        }
        let m = number.precede(p);
        token_node(p, K::IDENT, K::TIME_UNIT);
        Some(m.complete(p, K::QUALIFIED_INTERVAL.raw()))
    } else if is(kind, K::STRING_LIT) {
        let m = p.start();
        p.bump();
        Some(m.complete(p, K::STRING.raw()))
    } else if at_value_param(p) {
        Some(parameter(p))
    } else if is(kind, K::L_BRACK) {
        Some(array(p))
    } else if at_literal(p) {
        Some(literal(p))
    } else {
        p.err_recover("expected a constant", RECOVERY);
        None
    }
}

/// `null`, `true` or `false`.
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@.steps(old(p)@))]
fn literal(p: &mut Parser<'_>) -> CompletedMarker {
    let text = p.current_text();
    let (token, node) = if spelled(text, K::NULL_KW) {
        (K::NULL_KW, K::NULL)
    } else if spelled(text, K::TRUE_KW) {
        (K::TRUE_KW, K::BOOLEAN)
    } else {
        (K::FALSE_KW, K::BOOLEAN)
    };
    let m = p.start();
    p.bump_as(token.raw());
    m.complete(p, node.raw())
}

/// A constant whose number may have a sign, after `:` in a match and in a map. Elsewhere in an
/// expression the sign is an operator, and a command that takes a constant takes no negative one.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::signed(old(p)@.toks, old(p)@.pos)),
)]
fn signed_constant(p: &mut Parser<'_>) {
    proof! { reveal(g::signed); }
    if !on_any(p, 0, &SIGNS) {
        constant(p);
        return;
    }
    let m = p.start();
    p.bump();
    if at(p, K::NUMBER_LIT) {
        constant(p);
    } else {
        p.error("expected a number");
    }
    m.complete(p, K::UNARY_EXPRESSION.raw());
}

/// Whether the parser is at a parameter that stands for a value: `??p` stands for a name, and is
/// an operand but no constant.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> live(*p),
        p@.cut() || r == g::value(p@.toks, p@.pos),
)]
fn at_value_param(p: &Parser<'_>) -> bool {
    on(p, 0, K::PARAM) && !is_name_param(p.current_text())
}

/// Whether the parameter `text` stands for a name. Trusted: Verus has no contract for the
/// comparison.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::names(text@))]
fn is_name_param(text: &str) -> bool {
    text.starts_with("??")
}

#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@.steps(old(p)@))]
fn parameter(p: &mut Parser<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    m.complete(p, K::PARAMETER.raw())
}

#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@.steps(old(p)@))]
fn number(p: &mut Parser<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    m.complete(p, K::NUMBER.raw())
}

/// `[1, 2]`, `["a"]`, `[true]`: values of one type.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        live(*old(p)),
        g::on(old(p)@.toks, old(p)@.pos, K::L_BRACK),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::constant(old(p)@.toks, old(p)@.pos)),
)]
fn array(p: &mut Parser<'_>) -> CompletedMarker {
    proof! { reveal(g::constant); }
    let m = p.start();
    p.bump();
    elements(p);
    expect(p, K::R_BRACK, "expected `]`");
    m.complete(p, K::ARRAY.raw())
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::elements(old(p)@.toks, old(p)@.pos, g::element(old(p)@.toks, old(p)@.pos))),
)]
fn elements(p: &mut Parser<'_>) {
    proof! { reveal(g::elements); }
    proof_decl! {
        let ghost begun = p@;
        let ghost kind = g::element(p@.toks, p@.pos);
    }
    let first = element(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            kind == g::element(begun.toks, begun.pos),
            p@.cut() || p@.errors != begun.errors || first == kind && kind is Some,
            partly(
                p@,
                begun,
                g::elements(begun.toks, begun.pos, kind),
                if g::on(begun.toks, p@.pos, K::COMMA) {
                    g::elements(begun.toks, p@.pos + 1, kind)
                } else {
                    Some(p@.pos)
                },
            ),
            p@.cut() || p@.errors != begun.errors || begun.pos < p@.pos,
        decreases p@.left(),
    ))]
    while eat(p, K::COMMA) {
        proof! { reveal(g::elements); }
        let next = element(p);
        if differ(first, next) {
            p.error("an array holds values of one type");
        }
    }
}

/// Whether two elements are both one, and of two kinds.
#[verus_spec(r => ensures r == (a is Some && b is Some && a != b))]
fn differ(a: Option<K>, b: Option<K>) -> bool {
    proof! { super::lemma_kinds(); }
    match (a, b) {
        (Some(a), Some(b)) => a.raw().0 != b.raw().0,
        _ => false,
    }
}

/// One element of an array, and what it is: a `NUMBER`, a `STRING` or a `BOOLEAN`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::element(old(p)@.toks, old(p)@.pos) is None { None } else if g::sign(old(p)@.toks, old(p)@.pos) { Some(old(p)@.pos + 2) } else { Some(old(p)@.pos + 1) }),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || r == g::element(old(p)@.toks, old(p)@.pos),
)]
fn element(p: &mut Parser<'_>) -> Option<K> {
    if on_any(p, 0, &SIGNS) {
        p.bump();
        if at(p, K::NUMBER_LIT) {
            number(p);
        } else {
            p.error("expected a number");
        }
        Some(K::NUMBER)
    } else if at(p, K::NUMBER_LIT) {
        number(p);
        Some(K::NUMBER)
    } else if at(p, K::STRING_LIT) {
        token_node(p, K::STRING_LIT, K::STRING);
        Some(K::STRING)
    } else if at_kw(p, K::TRUE_KW) || at_kw(p, K::FALSE_KW) {
        literal(p);
        Some(K::BOOLEAN)
    } else {
        p.err_recover("expected an array element", RECOVERY);
        None
    }
}

/// One part of a name: an identifier, a quoted identifier or a parameter.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::part(old(p)@.toks, old(p)@.pos, Reserved::Nothing) { Some(old(p)@.pos + 1) } else { None }),
)]
pub(super) fn name_part(p: &mut Parser<'_>) {
    proof! { reveal(g::reserves); }
    let kind = current(p);
    if is(kind, K::WORD) {
        token_node(p, K::IDENT, K::IDENTIFIER);
    } else if is(kind, K::QUOTED_IDENT) {
        token_node(p, K::QUOTED_IDENT, K::QUOTED_IDENTIFIER);
    } else if is(kind, K::PARAM) {
        token_node(p, K::PARAM, K::PARAMETER);
    } else {
        p.at(K::IDENT.raw());
        p.err_recover("expected a name", RECOVERY);
    }
}

/// `a.b.c`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::name(old(p)@.toks, old(p)@.pos, Reserved::Nothing)),
)]
pub(super) fn qualified_name(p: &mut Parser<'_>) -> CompletedMarker {
    proof! { reveal(g::name); }
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    name_part(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            partly(
                p@,
                begun,
                g::name(begun.toks, begun.pos, Reserved::Nothing),
                if g::on(begun.toks, p@.pos, K::DOT) {
                    g::name(begun.toks, p@.pos + 1, Reserved::Nothing)
                } else {
                    Some(p@.pos)
                },
            ),
            p@.cut() || p@.errors != begun.errors || begun.pos < p@.pos,
        decreases p@.left(),
    ))]
    while eat(p, K::DOT) {
        proof! { reveal(g::name); }
        name_part(p);
    }
    m.complete(p, K::QUALIFIED_NAME.raw())
}

/// `a*.b`: a name pattern, where a word may hold `*`. No part of it is one of the `reserved`
/// words: Elasticsearch lexes `as` in `RENAME`, and `with` in `ENRICH`, as the keyword wherever
/// it stands.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::pattern(old(p)@.toks, old(p)@.pos, reserved)),
)]
pub(super) fn name_pattern(p: &mut Parser<'_>, reserved: Reserved) {
    proof! { reveal(g::pattern); }
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    pattern_part(p, reserved);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            partly(
                p@,
                begun,
                g::pattern(begun.toks, begun.pos, reserved),
                if g::on(begun.toks, p@.pos, K::DOT) {
                    g::pattern(begun.toks, p@.pos + 1, reserved)
                } else {
                    Some(p@.pos)
                },
            ),
            p@.cut() || p@.errors != begun.errors || begun.pos < p@.pos,
        decreases p@.left(),
    ))]
    while eat(p, K::DOT) {
        proof! { reveal(g::pattern); }
        pattern_part(p, reserved);
    }
    m.complete(p, K::NAME_PATTERN.raw());
}

/// One part of a pattern: a parameter, or words and quoted names with nothing between them,
/// which Elasticsearch reads as one word (`` `my-field`* ``).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::piece(old(p)@.toks, old(p)@.pos, reserved)),
)]
fn pattern_part(p: &mut Parser<'_>, reserved: Reserved) {
    proof! { reveal(g::piece); }
    if on(p, 0, K::PARAM) {
        return token_node(p, K::PARAM, K::PARAMETER);
    }
    if !(on_any(p, 0, &TEXTS) && on_any(p, 1, &TEXTS) && p.touches(0)) {
        if on_any(p, 0, &TEXTS) && reserved.at(p) {
            return reserved_word(p);
        }
        return pattern_word(p);
    }
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    pattern_token(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            p@.follows(begun),
            p@.level(begun),
            p@.cut() || p@.errors == begun.errors && begun.pos < p@.pos && g::glued(
                begun.toks,
                begun.pos + 1,
            ) == g::glued(begun.toks, p@.pos),
        decreases p@.left(),
    ))]
    while on_any(p, 0, &TEXTS) && p.touches_previous() {
        proof! { reveal(g::piece); }
        pattern_token(p);
    }
    m.complete(p, K::ID_PATTERN.raw());
}

/// A part of a pattern that is one token: a quoted name, or text.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::text(old(p)@.toks, old(p)@.pos) { Some(old(p)@.pos + 1) } else { None }),
)]
pub(super) fn pattern_word(p: &mut Parser<'_>) {
    if on(p, 0, K::WORD) {
        token_node(p, K::ID_PATTERN_TEXT, K::ID_PATTERN);
    } else if on(p, 0, K::QUOTED_IDENT) {
        token_node(p, K::QUOTED_IDENT, K::QUOTED_IDENTIFIER);
    } else {
        p.at(K::ID_PATTERN_TEXT.raw());
        p.err_recover("expected a name pattern", RECOVERY);
    }
}

/// One token of an `IdPattern`: a quoted name, or text.
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@.steps(old(p)@))]
pub(super) fn pattern_token(p: &mut Parser<'_>) {
    if on(p, 0, K::QUOTED_IDENT) {
        p.bump();
    } else {
        p.bump_as(K::ID_PATTERN_TEXT.raw());
    }
}

/// An error at a keyword that stands where a name is expected.
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@.fails(old(p)@))]
pub(super) fn reserved_word(p: &mut Parser<'_>) {
    let message = quote_it(p.current_text());
    p.err_recover(message, RECOVERY);
}

/// The message for a keyword where a name is expected. Claims nothing: no proof reads a message.
#[inline(never)]
#[verus_verify(external_body)]
fn quote_it(word: &str) -> String {
    format!("`{word}` is a keyword here; quote a field with that name as `` `{word}` ``")
}

/// Whether the parser is at a word Elasticsearch's lexer reserves in an expression: after a
/// number they are keywords (or an error), never the unit of an interval; every other
/// word is a unit (`5 foo`, `5 from`, `5 minutes`). Checked against
/// Elastic's reference ES|QL parser for every keyword of the grammar after `EVAL x = 5`.
/// tree-sitter lexed by parser state and took some of these as units
/// (`LIMIT 1 LIKE`, `x > 1 on`), which Elasticsearch rejects.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> live(*p),
        p@.cut() || r == g::reserved(p@.toks, p@.pos),
)]
pub(super) fn at_reserved(p: &Parser<'_>) -> bool {
    proof! { reveal(g::reserved); }
    matches!(
        keyword(p),
        Some(
            K::AND_KW
                | K::ASC_KW
                | K::BY_KW
                | K::DESC_KW
                | K::FALSE_KW
                | K::FIRST_KW
                | K::IN_KW
                | K::IS_KW
                | K::LAST_KW
                | K::LIKE_KW
                | K::NOT_KW
                | K::NULL_KW
                | K::NULLS_KW
                | K::ON_KW
                | K::OR_KW
                | K::RLIKE_KW
                | K::TRUE_KW
                | K::WHERE_KW
                | K::WITH_KW
        )
    )
}

verus! {

broadcast use group_follows;

/// The level of `op`.
spec fn level_of(op: Infix) -> int {
    match op {
        Infix::Or => OR as int,
        Infix::And => AND as int,
        Infix::In { .. } => CONDITION as int,
        Infix::IsNull => CONDITION as int,
        Infix::Like { .. } => CONDITION as int,
        Infix::Comparison => COMPARISON as int,
        Infix::Additive => ADDITIVE as int,
        Infix::Multiplicative => MULTIPLICATIVE as int,
    }
}

/// Whether `op` is the operator that starts at `i`.
spec fn is_op(op: Infix, t: Seq<Tok>, i: int) -> bool {
    &&& g::operator(t, i) == level_of(op)
    &&& op matches Infix::In { not } ==> g::within(t, i) && not == g::negated(t, i)
    &&& op is IsNull ==> g::kw(t, i, K::IS_KW)
    &&& op matches Infix::Like { not } ==> g::like(t, i) && not == g::negated(t, i)
}

/// What is left, and more than that where the parse has ended: a tree that is full ends it between an
/// operand and its operator.
spec fn work(p: super::Cursor) -> int {
    if p.left() > 2 {
        p.left()
    } else {
        2
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::is_name_param;

    #[test]
    fn two_question_marks_start_a_parameter_for_a_name() {
        for text in ["??", "??p", "???"] {
            assert!(is_name_param(text), "{text}");
        }
        for text in ["", "?", "?p", "?p??", "p??", " ??"] {
            assert!(!is_name_param(text), "{text}");
        }
    }
}
