//! Expressions, by precedence: `or`, `and`, an equality, an ordering, `+ -`,
//! `* / %`, a string operator, a sign, then a primary with its `.member` and
//! `[index]`.
//! A chain of `or` (or `and`, `+`, `*`) is one node with all its operands.

use super::reserved::{self, Place};
use super::{P, statement, tabular};
#[cfg(verus_keep_ghost)]
use super::{bad, passed, read, reads, ready, tries, within};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{CompletedMarker, TokenSet};
#[cfg(verus_keep_ghost)]
use opentide_parse::{Cursor, Tok, group_follows};
use vstd::prelude::*;

#[verus_verify]
const AN_EXPRESSION: &str = "an expression";
#[verus_verify]
const MATERIALIZE_IN_SCALAR: &str = "`materialize` takes a tabular expression and is not a scalar function; if it is meant as a name, bracket it as ['materialize']";

#[verus_verify]
const NOT_WITHOUT_PARENS: &str =
    "`not` is a function: put what it negates in parentheses, as in `not(Account == \"x\")`";

/// An expression, or an error where one was expected. `false` when the
/// nesting limit was reached.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        r || final(p)@.cut(),
        reads(final(p)@, old(p)@, g::expr(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 23nat,
)]
pub(super) fn expr(p: &mut P<'_>) -> bool {
    proof! { reveal(g::expr); reveal(g::chain); }
    if !p.enter() {
        return false;
    }
    if chain(p, OR).is_none() {
        p.expected(AN_EXPRESSION);
    }
    p.exit();
    true
}

/// [`expr`] for a caller that goes on from the expression: what it parsed,
/// or `None` after the error where one was expected (or at the nesting limit).
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, r is Some, g::expr(old(p)@.toks, old(p)@.pos)),
        r is None ==> bad(final(p)@),
    decreases old(p)@.left(), 23nat,
)]
pub(super) fn expr_value(p: &mut P<'_>) -> Option<CompletedMarker> {
    proof! { reveal(g::expr); reveal(g::chain); }
    if !p.enter() {
        return None;
    }
    let value = chain(p, OR);
    if value.is_none() {
        p.expected(AN_EXPRESSION);
    }
    p.exit();
    value
}

/// Whether an expression can start at the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == starts(p@.toks, p@.pos),
)]
pub(super) fn at_expr_start(p: &P<'_>) -> bool {
    matches!(
        p.current(),
        K::STRING
            | K::NUMBER
            | K::TIMESPAN
            | K::TYPED_LITERAL
            | K::QUOTED_IDENT
            | K::L_PAREN
            | K::BOOLEAN
            | K::NULL_KW
            | K::DYNAMIC_KW
            | K::TOSCALAR_KW
            | K::MINUS
            | K::PLUS
    ) || p.name_at(0)
        || p.open_name_at(0)
}

/// The number of tokens of the literal that starts here, if one does: a run
/// of strings, a number and the sign that touches it, `datetime(...)`,
/// `true`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r matches Some(n) ==> p@.pos + n <= p@.toks.len(),
        p@.cut() || g::constant(p@.toks, p@.pos) == match r {
            Some(n) => Some(p@.pos + n),
            None => None,
        },
)]
fn literal_tokens(p: &P<'_>) -> Option<usize> {
    match p.current() {
        K::STRING => {
            proof! { p.0.lemma_length(); }
            let mut n = 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    ready(*p),
                    p@.live(),
                    1 <= n,
                    p@.pos + n <= p@.toks.len(),
                    p@.toks.len() <= usize::MAX,
                    p@.cut() || g::strings(p@.toks, p@.pos) == g::strings(p@.toks, p@.pos + n),
                ensures
                    p@.cut() || !g::on(p@.toks, p@.pos + n, K::STRING),
                decreases p@.toks.len() - n,
            ))]
            loop {
                if !matches!(p.nth(n), K::STRING) {
                    break;
                }
                n += 1;
            }
            Some(n)
        }
        K::NUMBER | K::TIMESPAN | K::TYPED_LITERAL | K::BOOLEAN => Some(1),
        K::MINUS | K::PLUS => {
            if matches!(p.nth(1), K::NUMBER | K::TIMESPAN) && p.touches(0) {
                Some(2)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The message for what is no literal at `place`.
#[verus_verify(external_body)]
fn not_a_literal(place: &str) -> String {
    format!(
        "{place} is a literal, such as `1`, `\"a\"` or `datetime(2024-01-01)`: Kusto computes nothing there"
    )
}

/// A literal, where Kusto computes nothing (`place`): `now()` or `1 + 1` in a
/// row of `datatable` is an error. What stands there is read as an expression
/// either way.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::literal(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 24nat,
)]
pub(super) fn literal(p: &mut P<'_>, place: &str) {
    proof! { reveal(g::call); }
    // `dynamic(...)` alone is read, so an operator after it is the caller's
    // error: a look past the group would cost a scan for each one.
    match p.current() {
        K::DYNAMIC_KW if matches!(p.nth(1), K::L_PAREN) => {
            dynamic_literal(p);
            return;
        }
        K::TYPEOF_KW if matches!(p.nth(1), K::L_PAREN) => {
            call(p, true);
            return;
        }
        _ => {}
    }
    proof! {
        if !p@.cut() {
            if g::literal(p@.toks, p@.pos) is Some {
                lemma_constant(p@.toks, p@.pos);
            }
            if !starts(p@.toks, p@.pos) && !g::on(p@.toks, p@.pos, K::STAR) {
                lemma_nothing(p@.toks, p@.pos);
            }
        }
    }
    let literal = match literal_tokens(p) {
        Some(n) => !p.value_goes_on(n),
        None => false,
    };
    if !literal && (at_expr_start(p) || matches!(p.current(), K::STAR)) {
        p.error(&not_a_literal(place));
    }
    expr(p);
}

/// The operator levels that chain, from the loosest. The comparisons, which
/// don't, are between `AND` and `ADDITIVE`.
#[verus_verify]
pub const OR: u8 = 1;
#[verus_verify]
pub const AND: u8 = 2;
#[verus_verify]
pub const ADDITIVE: u8 = 4;
#[verus_verify]
pub const MULTIPLICATIVE: u8 = 5;

#[verus_spec(ensures forall|k: u16| #[trigger] ADDITIVE_OPS@.contains(k) <==> k == K::PLUS.code() || k == K::MINUS.code())]
const ADDITIVE_OPS: TokenSet = K::set(&[K::PLUS, K::MINUS]);
#[verus_spec(ensures forall|k: u16| #[trigger] MULTIPLICATIVE_OPS@.contains(k) <==> k == K::STAR.code() || k == K::SLASH.code() || k == K::PERCENT.code())]
const MULTIPLICATIVE_OPS: TokenSet = K::set(&[K::STAR, K::SLASH, K::PERCENT]);

/// Whether an operator of `level` is at the cursor.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        level == OR || level == AND || level == ADDITIVE || level == MULTIPLICATIVE,
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        r ==> final(p)@.live(),
        final(p)@.cut() || r == g::operator(old(p)@.toks, old(p)@.pos, level as int),
)]
fn at_level(p: &mut P<'_>, level: u8) -> bool {
    match level {
        OR => p.at(K::OR_KW),
        AND => p.at(K::AND_KW),
        ADDITIVE => p.0.at_set(ADDITIVE_OPS),
        _ => p.0.at_set(MULTIPLICATIVE_OPS),
    }
}

/// An operand of `level`: what binds tighter.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        level == OR || level == AND || level == ADDITIVE || level == MULTIPLICATIVE,
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, r is Some, g::operand(old(p)@.toks, old(p)@.pos, level as int)),
    decreases old(p)@.left(), g::rank(level as int),
)]
fn operand(p: &mut P<'_>, level: u8) -> Option<CompletedMarker> {
    proof! { reveal(g::operand); reveal(g::chain); reveal(g::matched); }
    match level {
        OR => chain(p, AND),
        AND => negated(p),
        ADDITIVE => chain(p, MULTIPLICATIVE),
        _ => matched(p),
    }
}

/// One level of a flat chain: `operand (op operand)*` as one node.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        level == OR || level == AND || level == ADDITIVE || level == MULTIPLICATIVE,
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, r is Some, g::chain(old(p)@.toks, old(p)@.pos, level as int)),
    decreases old(p)@.left(), g::rank(level as int) + 1,
)]
fn chain(p: &mut P<'_>, level: u8) -> Option<CompletedMarker> {
    proof! { reveal(g::chain); reveal(g::operand); }
    proof_decl! { let ghost whole = g::chain(old(p)@.toks, old(p)@.pos, level as int); }
    let first = operand(p, level)?;
    if !at_level(p, level) {
        return Some(first);
    }
    let m = p.precede(first);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            level == OR || level == AND || level == ADDITIVE || level == MULTIPLICATIVE,
            whole == g::chain(old(p)@.toks, old(p)@.pos, level as int),
            p@.follows(old(p)@),
            bad(p@) || old(p)@.pos < p@.pos,
        invariant_except_break
            within(p@, old(p)@, whole, chained(p@.toks, p@.pos, level as int)),
        ensures
            reads(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::chain); reveal(g::operand); }
        if !at_level(p, level) {
            break;
        }
        p.bump();
        if operand(p, level).is_none() {
            p.expected(AN_EXPRESSION);
            break;
        }
    }
    let kind = match level {
        OR => K::OR_EXPR,
        AND => K::AND_EXPR,
        ADDITIVE => K::ADDITIVE_EXPR,
        _ => K::MULTIPLICATIVE_EXPR,
    };
    Some(p.done(m, kind))
}

/// Kusto's `not` is a function and no operator: `not(...)` is a call and a
/// bare `not` a name, both read by [`primary`] (#4788). The `not` of `not a`
/// is an error, and the comparison after it is read as if it were not there.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, r is Some, g::operand(old(p)@.toks, old(p)@.pos, AND as int)),
    decreases old(p)@.left(), 17nat,
)]
fn negated(p: &mut P<'_>) -> Option<CompletedMarker> {
    proof! { reveal(g::operand); reveal(g::comparison); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            bad(p@) || p@ == old(p)@,
            bad(old(p)@) || p@.cut() || !p@.failed() || refused_not(old(p)@.toks, old(p)@.pos),
        ensures
            bad(p@) || !refused_not(old(p)@.toks, old(p)@.pos),
        decreases p@.left(),
    ))]
    loop {
        if !(matches!(p.current(), K::NOT_KW) && operand_after_not(p)) {
            break;
        }
        p.0.err_and_bump(NOT_WITHOUT_PARENS);
    }
    comparison(p)
}

/// Whether the token after a `not` starts a value, so that the `not` is no
/// name: `not a`, `not "x"`. A sign does not, as `not - 1` subtracts from a
/// column named `not`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::operand_after_not(p@.toks, p@.pos + 1),
)]
fn operand_after_not(p: &P<'_>) -> bool {
    matches!(
        p.nth(1),
        K::IDENT
            | K::QUOTED_IDENT
            | K::STRING
            | K::NUMBER
            | K::TIMESPAN
            | K::TYPED_LITERAL
            | K::BOOLEAN
            | K::NULL_KW
            | K::DYNAMIC_KW
            | K::TOSCALAR_KW
            | K::NOT_KW
    ) || p.open_name_at(1)
}

/// `a == b`, `a in (..)`, `a between (x .. y)`, between two of [`ordered`]. Kusto
/// has three levels of comparisons, each used once: `a has "x" == true` compares
/// what `has` answers, and `a == b == c` is an error (#5346).
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, r is Some, g::comparison(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 16nat,
)]
fn comparison(p: &mut P<'_>) -> Option<CompletedMarker> {
    proof! { reveal(g::comparison); reveal(g::ordered); reveal(g::compared); reveal(g::list); reveal(g::range); }
    if at_star_equals(p) {
        let star = p.start();
        p.bump();
        let star = p.done(star, K::STAR_EXPR);
        return Some(equality(p, star));
    }
    let lhs = ordered(p)?;
    let (kind, list) = match p.current() {
        K::CMP_OP => {
            if is_equality(p.nth_text(0)) {
                return Some(equality(p, lhs));
            }
            return Some(lhs);
        }
        K::IN_KW => {
            if !matches!(p.nth(1), K::L_PAREN) {
                return Some(lhs);
            }
            (K::IN_EXPR, true)
        }
        K::SET_OP => (K::IN_EXPR, true),
        K::BETWEEN_OP => (K::BETWEEN_EXPR, false),
        _ => return Some(lhs),
    };
    let m = p.precede(lhs);
    p.bump();
    if list {
        expression_list(p);
    } else {
        range(p);
    }
    Some(p.done(m, kind))
}

/// Whether the `*` of `* == "x"` is here, the left side of the comparison.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::star_equals(p@.toks, p@.pos),
)]
fn at_star_equals(p: &P<'_>) -> bool {
    matches!(p.current(), K::STAR)
        && matches!(p.nth(1), K::CMP_OP)
        && reserved::same(p.nth_text(1), "==")
}

/// `lhs == rhs`, from its operator.
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::CMP_OP),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::ordered(old(p)@.toks, old(p)@.pos + 1)),
    decreases old(p)@.left(), if old(p)@.live() {
        0nat
    } else {
        16nat
    },
)]
fn equality(p: &mut P<'_>, lhs: CompletedMarker) -> CompletedMarker {
    let m = p.precede(lhs);
    p.bump();
    if ordered(p).is_none() {
        p.expected(AN_EXPRESSION);
    }
    p.done(m, K::COMPARISON_EXPR)
}

/// `a < b`, between two sums.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, r is Some, g::ordered(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 15nat,
)]
fn ordered(p: &mut P<'_>) -> Option<CompletedMarker> {
    proof! { reveal(g::ordered); reveal(g::chain); }
    let lhs = chain(p, ADDITIVE)?;
    if !(matches!(p.current(), K::CMP_OP) && is_ordering(p.nth_text(0))) {
        return Some(lhs);
    }
    let m = p.precede(lhs);
    p.bump();
    if chain(p, ADDITIVE).is_none() {
        p.expected(AN_EXPRESSION);
    }
    Some(p.done(m, K::COMPARISON_EXPR))
}

/// `==`, `!=` and `<>`.
#[verus_spec(r => ensures r == g::equality(op@))]
fn is_equality(op: &str) -> bool {
    reserved::same(op, "==") || reserved::same(op, "!=") || reserved::same(op, "<>")
}

/// The orderings.
#[verus_spec(r => ensures r == g::ordering(op@))]
fn is_ordering(op: &str) -> bool {
    reserved::same(op, "<")
        || reserved::same(op, "<=")
        || reserved::same(op, ">")
        || reserved::same(op, ">=")
}

/// Of the comparisons, those on strings: `has`, `=~`, `startswith`.
#[verus_spec(r => ensures r == (!g::equality(op@) && !g::ordering(op@)))]
fn is_string_operator(op: &str) -> bool {
    !is_equality(op) && !is_ordering(op)
}

/// `a has "x"`, `a matches regex "x"` and the search term `a : "x"`, between two
/// values, a sign included. Kusto's string operators bind tighter than its
/// arithmetic: `a has b + c` is `(a has b) + c` (#5346). The token is read with
/// `current`, not `at`: a missing operator's message names no `:`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, r is Some, g::matched(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 10nat,
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn matched(p: &mut P<'_>) -> Option<CompletedMarker> {
    proof! { reveal(g::matched); reveal(g::signed); }
    let lhs = unary(p)?;
    let regex = match p.current() {
        K::CMP_OP => {
            if !is_string_operator(p.nth_text(0)) {
                return Some(lhs);
            }
            false
        }
        K::COLON => false,
        K::MATCHES_KW => true,
        _ => return Some(lhs),
    };
    let m = p.precede(lhs);
    p.bump();
    if regex {
        p.expect(K::REGEX_KW);
    }
    if unary(p).is_none() {
        p.expected(AN_EXPRESSION);
    }
    Some(p.done(m, K::COMPARISON_EXPR))
}

/// A sign, once, then a primary: `--a` is an error.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, r is Some, g::signed(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 9nat,
)]
fn unary(p: &mut P<'_>) -> Option<CompletedMarker> {
    proof! { reveal(g::signed); reveal(g::value); }
    if !matches!(p.current(), K::MINUS | K::PLUS) {
        return primary(p);
    }
    let m = p.start();
    p.bump();
    // Kusto reads no `*` after a sign.
    if matches!(p.current(), K::STAR) || primary(p).is_none() {
        p.expected(AN_EXPRESSION);
    }
    Some(p.done(m, K::UNARY_EXPR))
}

/// [`postfix`], or a sign and one: no binary operator.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::signed(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 10nat,
)]
pub(super) fn signed(p: &mut P<'_>) {
    if unary(p).is_none() {
        p.expected(AN_EXPRESSION);
    }
}

/// A primary expression and its `.member`, `[index]`: no sign and no binary
/// operator (a legacy `render … title=` value), or an error.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::value(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 9nat,
)]
pub(super) fn postfix(p: &mut P<'_>) {
    if primary(p).is_none() {
        p.expected(AN_EXPRESSION);
    }
}

/// A primary expression and the `.member` and `[index]` that follow it.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, r is Some, g::value(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 8nat,
)]
fn primary(p: &mut P<'_>) -> Option<CompletedMarker> {
    proof! { reveal(g::value); reveal(g::primary); reveal(g::postfixes); }
    let head = head(p)?;
    Some(postfixes(p, head))
}

/// A primary expression, without what follows it.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, r is Some, g::primary(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 7nat,
)]
#[inline]
fn head(p: &mut P<'_>) -> Option<CompletedMarker> {
    proof! { reveal(g::primary); reveal(g::call); reveal(g::expr); reveal(g::dynamic); }
    Some(match p.current() {
        K::STRING => {
            let m = p.start();
            string_run(p);
            p.done(m, K::LITERAL)
        }
        K::NUMBER | K::TIMESPAN | K::TYPED_LITERAL | K::BOOLEAN | K::NULL_KW => {
            let m = p.start();
            p.bump();
            p.done(m, K::LITERAL)
        }
        K::DYNAMIC_KW if matches!(p.nth(1), K::L_PAREN) => dynamic_literal(p),
        K::TOSCALAR_KW if matches!(p.nth(1), K::L_PAREN) => toscalar(p),
        K::L_PAREN => {
            let m = p.start();
            p.bump();
            expr(p);
            p.expect(K::R_PAREN);
            p.done(m, K::PAREN_EXPR)
        }
        // `['strlen'](a)`: a function called by its bracketed name (#4879).
        K::QUOTED_IDENT if matches!(p.nth(1), K::L_PAREN) => function_call(p),
        K::QUOTED_IDENT => name_ref(p),
        // `mv-expand kind=array ['x']`: the same name in three tokens.
        K::L_BRACKET if p.open_name_at(0) => {
            if matches!(p.nth(3), K::L_PAREN) {
                function_call(p)
            } else {
                name_ref(p)
            }
        }
        // `* has "x"`: every column, as Kusto's term search takes it, on the
        // left of a string operator (`has`, `contains`, `startswith`, `=~`,
        // `matches regex`, ...) or the search term's `:`, and of nothing else:
        // not `!=`, `<` or `>=`, not `in` or `has_any`. `* == "x"` is
        // [`comparison`]'s.
        K::STAR if at_star(p) => {
            let m = p.start();
            p.bump();
            p.done(m, K::STAR_EXPR)
        }
        // In an expression, `dynamic` and `toscalar` only open
        // `dynamic(...)` and `toscalar(...)`: never a column, as in the old
        // grammar (found by the switch's full differential, seed 3).
        K::DYNAMIC_KW | K::TOSCALAR_KW => return None,
        // `materialize(...)` takes a tabular expression: a keyword of the
        // tabular grammar, never a scalar function (#1638). Kusto reports it
        // as a missing expression and hints at the bracketed name; the call
        // is still read, so that nothing after it is noise.
        K::MATERIALIZE_KW if matches!(p.nth(1), K::L_PAREN) => {
            p.error(MATERIALIZE_IN_SCALAR);
            function_call(p)
        }
        _ if p.name_at(0) => {
            if matches!(p.nth(1), K::L_PAREN) {
                if reserved::in_calls(p.nth_text(0)) {
                    let message = reserved::called_message(p.nth_text(0));
                    p.error(&message);
                }
                let typeof_ = matches!(p.current(), K::TYPEOF_KW);
                call(p, typeof_)
            } else if reserved::in_expressions(p.nth_text(0)) {
                // `T | project long`: Kusto reads no name there, and reports
                // the expression missing; the word is left to what follows.
                p.keyword_error();
                return None;
            } else {
                name_ref(p)
            }
        }
        _ if p.at_hyphen_keyword() => {
            p.keyword_error();
            return None;
        }
        _ => return None,
    })
}

/// Whether the `*` here is every column.
#[verus_spec(r =>
    requires
        ready(*p),
        p@.cut() || g::on(p@.toks, p@.pos, K::STAR),
    ensures
        p@.cut() || r == g::star(p@.toks, p@.pos),
)]
fn at_star(p: &P<'_>) -> bool {
    match p.nth(1) {
        K::MATCHES_KW | K::COLON => true,
        K::CMP_OP => is_string_operator(p.nth_text(1)),
        _ => false,
    }
}

/// A run of string literals (`"a" 'b' @"c"`), at its first: Kusto reads one
/// constant.
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::STRING),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, Some(g::strings(old(p)@.toks, old(p)@.pos))),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
pub(super) fn string_run(p: &mut P<'_>) {
    p.bump();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            old(p)@.live() ==> p@.left() < old(p)@.left(),
            bad(old(p)@) || p@.cut() || !p@.failed() && old(p)@.pos < p@.pos && g::strings(p@.toks, p@.pos)
                == g::strings(old(p)@.toks, old(p)@.pos),
        ensures
            bad(old(p)@) || p@.cut() || !g::on(p@.toks, p@.pos, K::STRING),
        decreases p@.left(),
    ))]
    loop {
        if !matches!(p.current(), K::STRING) {
            break;
        }
        p.bump();
    }
}

/// Every `.member` and `[index]` that follows `lhs`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        ends(final(p)@, old(p)@, g::postfixes(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 6nat,
)]
fn postfixes(p: &mut P<'_>, lhs: CompletedMarker) -> CompletedMarker {
    proof_decl! { let ghost whole = g::postfixes(old(p)@.toks, old(p)@.pos); }
    let mut lhs = lhs;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::postfixes(p@.toks, p@.pos)),
        ensures
            ready(*p),
            ends(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::postfixes); reveal(g::postfix); }
        lhs = match p.current() {
            K::L_BRACKET => index(p, lhs),
            // `step ['a']`: the lexer cuts a quoted name after a keyword, which
            // is a column here.
            K::QUOTED_IDENT => quoted_index(p, lhs),
            K::DOT => {
                if matches!(p.nth(1), K::L_BRACKET) {
                    index(p, lhs)
                } else {
                    member(p, lhs)
                }
            }
            _ => {
                proof! { assert(p@.cut() || g::postfix(p@.toks, p@.pos) == Some(p@.pos)); }
                break;
            }
        };
    }
    lhs
}

/// `lhs[index]`, or `lhs.['name']` and the call on it.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::L_BRACKET) || g::on(old(p)@.toks, old(p)@.pos, K::DOT) && g::on(old(p)@.toks, old(p)@.pos + 1, K::L_BRACKET),
    ensures
        ready(*final(p)),
        final(p)@.left() < old(p)@.left(),
        reads(final(p)@, old(p)@, g::postfix(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 5nat,
)]
fn index(p: &mut P<'_>, lhs: CompletedMarker) -> CompletedMarker {
    proof! { reveal(g::postfix); reveal(g::expr); reveal(g::call_rest); }
    let m = p.precede(lhs);
    // `a.['f'](1)` is `a.f(1)`; `a['f'](1)` is an error.
    let member = p.eat(K::DOT) && p.open_name_at(0);
    p.bump();
    expr(p);
    p.expect(K::R_BRACKET);
    let indexed = p.done(m, K::INDEX_EXPR);
    if member {
        member_call(p, indexed)
    } else {
        indexed
    }
}

/// `lhs['name']`, the index the lexer cut as one `QUOTED_IDENT`. The second
/// pass gives it its three tokens ([`super::parse`]).
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::QUOTED_IDENT),
    ensures
        ready(*final(p)),
        final(p)@.left() < old(p)@.left(),
        reads(final(p)@, old(p)@, g::postfix(old(p)@.toks, old(p)@.pos)),
)]
fn quoted_index(p: &mut P<'_>, lhs: CompletedMarker) -> CompletedMarker {
    proof! { reveal(g::postfix); }
    let m = p.precede(lhs);
    p.note();
    // One level, as the index's expression takes when it is cut in three: both
    // passes reach the nesting limit at the same place.
    if p.enter() {
        p.bump();
        p.exit();
    }
    p.done(m, K::INDEX_EXPR)
}

/// `lhs.name`, and the call on it.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::DOT) && !g::on(old(p)@.toks, old(p)@.pos + 1, K::L_BRACKET),
    ensures
        ready(*final(p)),
        final(p)@.left() < old(p)@.left(),
        reads(final(p)@, old(p)@, g::postfix(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 5nat,
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn member(p: &mut P<'_>, lhs: CompletedMarker) -> CompletedMarker {
    proof! { reveal(g::postfix); reveal(g::call_rest); }
    let m = p.precede(lhs);
    p.bump();
    let place = if matches!(p.nth(1), K::L_PAREN) {
        Place::Called
    } else {
        Place::Read
    };
    p.expect_name_at(place);
    let named = p.done(m, K::MEMBER_EXPR);
    member_call(p, named)
}

/// `a.b(1)`: Kusto reads a call on a member. `member` as it is where no `(`
/// follows it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        ends(final(p)@, old(p)@, g::call_rest(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 4nat,
)]
fn member_call(p: &mut P<'_>, member: CompletedMarker) -> CompletedMarker {
    proof! { reveal(g::call_rest); reveal(g::arguments); }
    if !matches!(p.current(), K::L_PAREN) {
        return member;
    }
    let call = p.precede(member);
    let args = p.start();
    p.bump();
    call_arguments(p);
    p.done(args, K::ARGUMENT_LIST);
    p.done(call, K::MEMBER_CALL_EXPR)
}

/// A name token of a graph edge, as a bare token (the edge's own `name`).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        passed(final(p)@, old(p)@),
)]
pub(super) fn name_ref_token(p: &mut P<'_>) {
    p.bump_any_name();
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        passed(final(p)@, old(p)@),
)]
pub(super) fn name_ref(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump_any_name();
    p.done(m, K::NAME_REF)
}

/// `name(arg, name = arg, *)`
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || g::on(old(p)@.toks, g::past_name(old(p)@.toks, old(p)@.pos), K::L_PAREN),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::call(old(p)@.toks, old(p)@.pos, false)),
    decreases old(p)@.left(), if old(p)@.live() {
        6nat
    } else {
        28nat
    },
)]
pub(super) fn function_call(p: &mut P<'_>) -> CompletedMarker {
    call(p, false)
}

/// [`function_call`], its arguments the names of types: `typeof(long)`,
/// `typeof(a: string)`.
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || g::on(old(p)@.toks, g::past_name(old(p)@.toks, old(p)@.pos), K::L_PAREN),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::call(old(p)@.toks, old(p)@.pos, typeof_)),
    decreases old(p)@.left(), if old(p)@.live() {
        5nat
    } else {
        27nat
    },
)]
pub(super) fn call(p: &mut P<'_>, typeof_: bool) -> CompletedMarker {
    proof! { reveal(g::call); reveal(g::arguments); }
    let m = p.start();
    p.bump_any_name();
    p.bump();
    if typeof_ {
        typeof_arguments(p);
    } else {
        call_arguments(p);
    }
    p.done(m, K::FUNCTION_CALL)
}

/// The arguments of a call after its `(`, and the closing `)`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::arguments(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
fn call_arguments(p: &mut P<'_>) {
    proof! { reveal(g::arguments); reveal(g::argument_list); }
    if !matches!(p.current(), K::R_PAREN) {
        proof_decl! {
            let ghost begun = p@;
            let ghost whole = g::argument_list(begun.toks, begun.pos);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                begun == old(p)@,
                begun.toks == p@.toks,
                p@.left() <= begun.left(),
            invariant_except_break
                ready(*p),
                within(p@, begun, whole, g::argument_list(p@.toks, p@.pos)),
            ensures
                ready(*p),
                reads(p@, begun, whole),
            decreases p@.left(),
        ))]
        loop {
            proof! { reveal(g::argument_list); reveal(g::argument); }
            argument(p);
            if !p.eat(K::COMMA) {
                break;
            }
        }
    }
    p.expect(K::R_PAREN);
}

/// Whether a scalar type's name is here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.cut() || p@.live(),
        p@.cut() || r == g::type_word(p@.toks, p@.pos),
)]
fn at_type(p: &P<'_>) -> bool {
    matches!(p.current(), K::DYNAMIC_KW) || reserved::is_type(p.nth_text(0), false)
}

/// What `typeof` takes: one type (`long`), or the columns of a table, `*`
/// among them (`*, a: string`); or nothing.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::types(old(p)@.toks, old(p)@.pos)),
)]
fn typeof_arguments(p: &mut P<'_>) {
    if matches!(p.current(), K::R_PAREN) {
        // `typeof()`
    } else if at_type(p) || (p.any_name_at(0) && matches!(p.nth(p.name_width(0)), K::R_PAREN)) {
        name_ref(p);
    } else if p.any_name_at(0) || matches!(p.current(), K::STAR) {
        proof_decl! {
            let ghost begun = p@;
            let ghost whole = g::typeof_columns(begun.toks, begun.pos);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                begun == old(p)@,
                begun.toks == p@.toks,
                p@.left() <= begun.left(),
            invariant_except_break
                ready(*p),
                within(p@, begun, whole, g::typeof_columns(p@.toks, p@.pos)),
            ensures
                ready(*p),
                reads(p@, begun, whole),
            decreases p@.left(),
        ))]
        loop {
            if matches!(p.current(), K::STAR) {
                let m = p.start();
                p.bump();
                p.done(m, K::STAR_ARG);
            } else if at_type(p) {
                p.expected("a column");
                break;
            } else {
                let m = p.start();
                p.expect_name_at(Place::Declared);
                p.expect(K::COLON);
                statement::type_(p);
                p.done(m, K::TABLE_COLUMN);
            }
            if !p.eat(K::COMMA) {
                break;
            }
        }
    } else {
        p.expected("a type");
    }
    p.expect(K::R_PAREN);
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::argument(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 25nat,
)]
fn argument(p: &mut P<'_>) {
    proof! { reveal(g::argument); reveal(g::argument_value); }
    if matches!(p.current(), K::STAR) && matches!(p.nth(1), K::COMMA | K::R_PAREN) {
        let m = p.start();
        p.bump();
        p.done(m, K::STAR_ARG);
    } else if matches!(p.nth(p.name_width(0)), K::EQ) && p.any_name_at(0) {
        named_argument(p);
    } else if matches!(
        p.current(),
        K::DATATABLE_KW | K::EXTERNALDATA_KW | K::EXTERNAL_DATA_KW
    ) {
        // A tabular literal, for a function's tabular parameter: Kusto takes
        // `datatable` and `externaldata` there, no other tabular expression
        // (#3462).
        if p.enter() {
            tabular::tabular_literal(p);
            p.exit();
        }
    } else {
        argument_value(p);
    }
}

/// `name = value`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::any_name(old(p)@.toks, old(p)@.pos) && g::on(old(p)@.toks, g::past_name(old(p)@.toks, old(p)@.pos), K::EQ),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, if g::reserved(old(p)@.toks, old(p)@.pos, Place::Declared) {
            None
        } else {
            g::argument_value(old(p)@.toks, g::past_name(old(p)@.toks, old(p)@.pos) + 1)
        }),
    decreases old(p)@.left(), 24nat,
)]
fn named_argument(p: &mut P<'_>) {
    let m = p.start();
    p.refuse_reserved(Place::Declared);
    p.bump_any_name();
    p.bump();
    argument_value(p);
    p.done(m, K::NAMED_ARGUMENT);
}

/// A table in parentheses of its own, or an expression.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::argument_value(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 24nat,
)]
fn argument_value(p: &mut P<'_>) {
    proof! { reveal(g::argument_value); reveal(g::expr); }
    if !table_argument(p) {
        expr(p);
    }
}

/// `f((T | where a == 1))`: a table that no value can be, in parentheses of
/// its own, for a function's tabular parameter. False where none starts.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        r == (g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN) && g::query_group(old(p)@.toks, old(p)@.pos)) || bad(final(p)@),
        r ==> reads(final(p)@, old(p)@, g::argument_value(old(p)@.toks, old(p)@.pos)),
        !r ==> final(p)@ == old(p)@,
    decreases old(p)@.left(), 23nat,
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn table_argument(p: &mut P<'_>) -> bool {
    proof! { reveal(g::argument_value); reveal(g::expr); }
    let table = matches!(p.current(), K::L_PAREN) && p.paren_is_query(0);
    if table && p.enter() {
        tabular::paren_tabular(p);
        p.exit();
    }
    table
}

/// `(a, b)`, or `(T | project x)`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::list(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 0nat,
)]
fn expression_list(p: &mut P<'_>) {
    proof! { reveal(g::list); reveal(g::exprs); }
    let m = p.start();
    let tabular = p.paren_is_tabular(0);
    if p.expect(K::L_PAREN) {
        if tabular {
            if p.enter() {
                tabular::tabular_expression(p);
                p.exit();
            }
        } else {
            // `in ()` is an error in Kusto: a set has at least one value.
            proof_decl! {
                let ghost begun = p@;
                let ghost whole = g::exprs(begun.toks, begun.pos);
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                begun.left() < old(p)@.left(),
                begun.toks == p@.toks,
                p@.left() <= begun.left(),
            invariant_except_break
                ready(*p),
                within(p@, begun, whole, g::exprs(p@.toks, p@.pos)),
            ensures
                ready(*p),
                reads(p@, begun, whole),
            decreases p@.left(),
        ))]
            loop {
                proof! { reveal(g::exprs); reveal(g::expr); }
                expr(p);
                if !p.eat(K::COMMA) {
                    break;
                }
            }
        }
        p.expect(K::R_PAREN);
    }
    p.done(m, K::EXPRESSION_LIST);
}

/// `(from .. to)`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::range(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 0nat,
)]
fn range(p: &mut P<'_>) {
    proof! { reveal(g::range); reveal(g::expr); }
    let m = p.start();
    if p.expect(K::L_PAREN) {
        expr(p);
        p.expect(K::DOT_DOT);
        expr(p);
        p.expect(K::R_PAREN);
    }
    p.done(m, K::RANGE);
}

/// `toscalar(T | ...)`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::TOSCALAR_KW) && g::on(old(p)@.toks, old(p)@.pos + 1, K::L_PAREN),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::primary(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 0nat,
)]
fn toscalar(p: &mut P<'_>) -> CompletedMarker {
    proof! { reveal(g::primary); }
    let m = p.start();
    p.bump();
    p.bump();
    if p.enter() {
        tabular::tabular_expression(p);
        p.exit();
    }
    p.expect(K::R_PAREN);
    p.done(m, K::TOSCALAR_EXPR)
}

/// `dynamic([1, "a"])`, `dynamic({"k": null})`, `dynamic(null)`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::DYNAMIC_KW) && g::on(old(p)@.toks, old(p)@.pos + 1, K::L_PAREN),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::dynamic(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 0nat,
)]
pub(super) fn dynamic_literal(p: &mut P<'_>) -> CompletedMarker {
    proof! { reveal(g::dynamic); reveal(g::json); }
    let m = p.start();
    p.bump();
    p.bump();
    if matches!(p.current(), K::R_PAREN) {
        p.expected("a value");
    } else if p.enter() {
        json_value(p);
        p.exit();
    }
    p.expect(K::R_PAREN);
    p.done(m, K::DYNAMIC_LITERAL)
}

/// Whether the typed literal `text` (`long(1)`) is of the type `word`. Trusted,
/// as the comparisons of texts are.
// unproved(library): `str::strip_prefix` has no contract in vstd; stated in full,
// and held by `the_trusted_reads_of_a_text_are_as_stated`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::literal_of(text@, word@))]
pub(super) fn literal_of(text: &str, word: &str) -> bool {
    text.strip_prefix(word)
        .is_some_and(|rest| rest.starts_with('('))
}

/// Whether a `-` may stand before the typed literal `text` inside
/// `dynamic(...)`.
#[verus_spec(r => ensures r == g::signed_json_type(text@))]
fn signed_json_type(text: &str) -> bool {
    literal_of(text, "double")
        || literal_of(text, "int64")
        || literal_of(text, "long")
        || literal_of(text, "real")
}

/// Whether the typed literal `text` may stand inside `dynamic(...)`: Kusto
/// takes no `int`.
#[verus_spec(r => ensures r == g::json_type(text@))]
fn json_type(text: &str) -> bool {
    signed_json_type(text)
        || literal_of(text, "bool")
        || literal_of(text, "date")
        || literal_of(text, "datetime")
        || literal_of(text, "decimal")
        || literal_of(text, "guid")
        || literal_of(text, "time")
        || literal_of(text, "timespan")
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::json(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn json_value(p: &mut P<'_>) {
    proof! { reveal(g::json); reveal(g::json_items); reveal(g::dynamic); }
    match p.current() {
        K::L_BRACKET => {
            let m = p.start();
            p.bump();
            json_items(p, false);
            p.done(m, K::JSON_ARRAY);
        }
        K::L_BRACE => {
            let m = p.start();
            p.bump();
            json_items(p, true);
            p.done(m, K::JSON_OBJECT);
        }
        K::DYNAMIC_KW if matches!(p.nth(1), K::L_PAREN) => {
            dynamic_literal(p);
        }
        K::TYPED_LITERAL if !json_type(p.nth_text(0)) => {
            p.expected("a JSON value");
        }
        K::STRING => {
            // Strings side by side are one (`dynamic('a' 'b')`).
            let m = p.start();
            string_run(p);
            // For the error here, if one is: another string could follow.
            p.at(K::STRING);
            p.done(m, K::JSON_SCALAR);
        }
        K::MINUS => {
            let m = p.start();
            p.bump();
            if matches!(p.current(), K::TYPED_LITERAL) && signed_json_type(p.nth_text(0)) {
                p.bump();
            } else {
                p.expect(K::NUMBER);
            }
            p.done(m, K::JSON_SCALAR);
        }
        K::NUMBER | K::TIMESPAN | K::TYPED_LITERAL | K::BOOLEAN | K::NULL_KW => {
            let m = p.start();
            p.bump();
            p.done(m, K::JSON_SCALAR);
        }
        _ => p.expected("a JSON value"),
    }
}

/// The values of an array, or the properties of an `object`, and what closes
/// it; or nothing before that: no comma ends the list, as in JSON.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, items(old(p)@.toks, old(p)@.pos, object)),
    decreases old(p)@.left(), 4nat,
)]
fn json_items(p: &mut P<'_>, object: bool) {
    let close = if object { K::R_BRACE } else { K::R_BRACKET };
    let empty = if object {
        matches!(p.current(), K::R_BRACE)
    } else {
        matches!(p.current(), K::R_BRACKET)
    };
    proof! { lemma_json_end(p@.toks, p@.pos, object); }
    if !empty && !p.at_eof() {
        proof_decl! {
            let ghost begun = p@;
            let ghost whole = g::json_items(begun.toks, begun.pos, object);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                begun == old(p)@,
                begun.toks == p@.toks,
                p@.left() <= begun.left(),
            invariant_except_break
                ready(*p),
                within(p@, begun, whole, g::json_items(p@.toks, p@.pos, object)),
            ensures
                ready(*p),
                reads(p@, begun, whole),
            decreases p@.left(),
        ))]
        loop {
            proof! { reveal(g::json_items); reveal(g::json_item); }
            if object {
                json_property(p);
            } else {
                proof! { lemma_json_item(p@.toks, p@.pos); }
                nested_json_value(p);
            }
            if !p.eat(K::COMMA) {
                break;
            }
        }
    }
    p.expect(close);
}

/// `"name": value`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::json_item(old(p)@.toks, old(p)@.pos, true)),
    decreases old(p)@.left(), 3nat,
)]
fn json_property(p: &mut P<'_>) {
    proof! { reveal(g::json_item); reveal(g::json); }
    let m = p.start();
    p.expect(K::STRING);
    p.expect(K::COLON);
    nested_json_value(p);
    p.done(m, K::JSON_PROPERTY);
}

/// A value inside another: one level deeper.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::json(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 2nat,
)]
fn nested_json_value(p: &mut P<'_>) {
    if p.enter() {
        json_value(p);
        p.exit();
    }
}

verus! {

broadcast use group_follows;

/// As [`reads`], of a rule that may be empty.
spec fn ends(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    within(new, old, end, Some(new.pos))
}

/// What a chain of `level` does after an operand that ends at `e`.
spec fn chained(t: Seq<Tok>, e: int, level: int) -> Option<int> {
    if g::operator(t, e, level) {
        g::chain(t, e + 1, level)
    } else {
        Some(e)
    }
}

/// Whether a `not` at `i` stands before what it negates, without parentheses.
spec fn refused_not(t: Seq<Tok>, i: int) -> bool {
    g::on(t, i, K::NOT_KW) && g::operand_after_not(t, i + 1)
}

/// What an array or an `object` holds, and what closes it.
spec fn items(t: Seq<Tok>, i: int, object: bool) -> Option<int> {
    let close = if object {
        K::R_BRACE
    } else {
        K::R_BRACKET
    };
    if g::on(t, i, close) {
        Some(i + 1)
    } else {
        g::then(t, g::json_items(t, i, object), close)
    }
}

/// Whether an expression can start at `i`, but for a `*`.
pub(crate) open spec fn starts(t: Seq<Tok>, i: int) -> bool {
    g::on(t, i, K::BOOLEAN) || g::on(t, i, K::NULL_KW) || g::on(t, i, K::DYNAMIC_KW) || g::on(
        t,
        i,
        K::TOSCALAR_KW,
    ) || g::on(t, i, K::STRING) || g::on(t, i, K::NUMBER) || g::on(t, i, K::TIMESPAN) || g::on(
        t,
        i,
        K::TYPED_LITERAL,
    ) || g::on(t, i, K::L_PAREN) || g::on(t, i, K::MINUS) || g::on(t, i, K::PLUS) || g::any_name(
        t,
        i,
    )
}

/// An item of an array is a value.
proof fn lemma_json_item(t: Seq<Tok>, i: int)
    ensures
        g::json_item(t, i, false) == g::json(t, i),
{
    reveal(g::json_item);
    reveal(g::json);
}

/// No item is past the last token.
proof fn lemma_json_end(t: Seq<Tok>, i: int, object: bool)
    ensures
        i >= t.len() || t[i].kind.0 == K::EOF.code() ==> g::json_items(t, i, object) is None,
{
    reveal(g::json_items);
    reveal(g::json_item);
    reveal(g::json);
    if i >= t.len() || t[i].kind.0 == K::EOF.code() {
        assert(g::json(t, i) is None);
        assert(g::json_item(t, i, object) is None);
    }
}

/// A run of strings has a first one, and ends in the text.
proof fn lemma_strings(t: Seq<Tok>, i: int)
    ensures
        i <= g::strings(t, i),
        g::on(t, i, K::STRING) ==> i < g::strings(t, i) <= t.len(),
    decreases g::left(t, i),
{
    if g::on(t, i, K::STRING) {
        lemma_strings(t, i + 1);
    }
}

/// A literal is an expression, and ends where it does: nothing goes on with it.
proof fn lemma_constant(t: Seq<Tok>, i: int)
    requires
        g::constant(t, i) matches Some(e) && !g::goes_on(t, e),
    ensures
        g::expr(t, i) == g::constant(t, i),
{
    reveal(g::expr);
    reveal(g::chain);
    reveal(g::operand);
    reveal(g::comparison);
    reveal(g::compared);
    reveal(g::ordered);
    reveal(g::matched);
    reveal(g::signed);
    reveal(g::value);
    reveal(g::primary);
    reveal(g::postfixes);
    reveal(g::postfix);
    let e = g::constant(t, i)->0;
    lemma_strings(t, i);
    let s = if g::on(t, i, K::MINUS) || g::on(t, i, K::PLUS) {
        i + 1
    } else {
        i
    };
    assert(g::primary(t, s) == Some(e));
    assert(g::postfix(t, e) == Some(e));
    assert(g::postfixes(t, e) == Some(e));
    assert(g::value(t, s) == Some(e));
    assert(g::signed(t, i) == Some(e));
    assert(g::matched(t, i) == Some(e));
    assert(g::operand(t, i, MULTIPLICATIVE as int) == Some(e));
    assert(g::chain(t, i, MULTIPLICATIVE as int) == Some(e));
    assert(g::operand(t, i, ADDITIVE as int) == Some(e));
    assert(g::chain(t, i, ADDITIVE as int) == Some(e));
    assert(g::ordered(t, i) == Some(e));
    assert(g::comparison(t, i) == Some(e));
    assert(g::operand(t, i, AND as int) == Some(e));
    assert(g::chain(t, i, AND as int) == Some(e));
    assert(g::operand(t, i, OR as int) == Some(e));
    assert(g::chain(t, i, OR as int) == Some(e));
}

/// Nothing starts at `i`: no expression is there.
proof fn lemma_nothing(t: Seq<Tok>, i: int)
    requires
        !starts(t, i),
        !g::on(t, i, K::STAR),
    ensures
        g::expr(t, i) is None,
{
    reveal(g::expr);
    reveal(g::chain);
    reveal(g::operand);
    reveal(g::comparison);
    reveal(g::compared);
    reveal(g::ordered);
    reveal(g::matched);
    reveal(g::signed);
    reveal(g::value);
    reveal(g::primary);
    reveal(g::postfixes);
    reveal(g::postfix);
    assert(g::primary(t, i) is None);
    assert(g::value(t, i) == None::<int>);
    assert(g::signed(t, i) == None::<int>);
    assert(g::matched(t, i) == None::<int>);
    assert(g::operand(t, i, MULTIPLICATIVE as int) == None::<int>);
    assert(g::chain(t, i, MULTIPLICATIVE as int) == None::<int>);
    assert(g::operand(t, i, ADDITIVE as int) == None::<int>);
    assert(g::chain(t, i, ADDITIVE as int) == None::<int>);
    assert(g::ordered(t, i) == None::<int>);
    assert(g::comparison(t, i) == None::<int>);
    assert(g::operand(t, i, AND as int) == None::<int>);
    assert(g::chain(t, i, AND as int) == None::<int>);
    assert(g::operand(t, i, OR as int) == None::<int>);
    assert(g::chain(t, i, OR as int) == None::<int>);
}

} // verus!
