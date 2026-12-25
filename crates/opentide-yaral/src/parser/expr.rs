//! Statements and expressions, by precedence climbing, in the order of the
//! tree-sitter grammar's `PREC`: `or`, `and`, `not`, comparisons (and `in`),
//! `+ -`, `* / %`, a sign, a quantified field. A chain of `or` (or `and`,
//! `+ -`, `* / %`) is one node with all its operands; comparisons nest to the
//! left, as `a = b = c` did.
//!
//! Statements are written one after the other, so an operator that can also
//! start a statement (`-`, `!`) is taken as a binary operator after an
//! operand, as the LR parser did.

use super::{ADDITIVE, AND, COMPARISON, MULTIPLICATIVE, OR, P};
#[cfg(verus_keep_ghost)]
use super::{UNARY, eats, read, ready, within};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::syntax::SyntaxKind as K;
use opentide_parse::CompletedMarker;
#[cfg(verus_keep_ghost)]
use opentide_parse::{Cursor, Tok, group_follows};
use vstd::prelude::*;

#[verus_verify]
const NOT_AN_EXPRESSION: &str = "expected an expression";

/// The level of the binary operator at the cursor, when it is one.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || g::operator(p@.toks, p@.pos) == match r {
            Some(level) => level as int,
            None => 0,
        },
        r matches Some(level) ==> p@.live() && OR <= level <= MULTIPLICATIVE && level != 3,
)]
fn infix(p: &P<'_>) -> Option<u8> {
    Some(match p.current() {
        K::OR_KW => OR,
        K::AND_KW => AND,
        K::EQ | K::NOT_EQ | K::LT | K::LT_EQ | K::GT | K::GT_EQ | K::IN_KW => COMPARISON,
        K::PLUS | K::MINUS => ADDITIVE,
        K::STAR | K::SLASH | K::PERCENT => MULTIPLICATIVE,
        _ => return None,
    })
}

/// Whether the token at the cursor is a binary operator of `level`.
#[verus_spec(r =>
    requires
        ready(*p),
        level > 0,
    ensures
        r ==> p@.live(),
        p@.cut() || r == (g::operator(p@.toks, p@.pos) == level),
)]
fn at_level(p: &P<'_>, level: u8) -> bool {
    match infix(p) {
        Some(found) => found == level,
        None => false,
    }
}

/// Whether a statement (an expression, or a join) can start here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::starts(p@.toks, p@.pos),
)]
pub(super) fn at_statement_start(p: &P<'_>) -> bool {
    matches!(
        p.current(),
        K::VAR_TOKEN
            | K::COUNT_TOKEN
            | K::REF_LIST_TOKEN
            | K::IDENT
            | K::STRING
            | K::RAW_STRING
            | K::REGEX_LIT
            | K::INTEGER
            | K::FLOAT
            | K::DURATION
            | K::TRUE_KW
            | K::FALSE_KW
            | K::WINDOW_START_KW
            | K::WINDOW_END_KW
            | K::L_PAREN
            | K::L_BRACK
            | K::MINUS
            | K::BANG
            | K::NOT_KW
            | K::ANY_KW
            | K::ALL_KW
            | K::IF_KW
    )
}

/// A statement: an expression, `cross join $a, $b` (`cross` is a keyword
/// wherever a statement starts), or `left join $e.a = %t.b` (`left` and
/// `right` are keywords only before `join`).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::statement(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn statement(p: &mut P<'_>) {
    if p.at_word(0, "cross") {
        cross_join(p);
    } else if p.at_word(1, "join") && p.at_word(0, "left") {
        outer_join(p, K::LEFT_KW);
    } else if p.at_word(1, "join") && p.at_word(0, "right") {
        outer_join(p, K::RIGHT_KW);
    } else {
        expr(p);
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::word(old(p)@.toks, old(p)@.pos, "cross"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::statement(old(p)@.toks, old(p)@.pos)),
)]
fn cross_join(p: &mut P<'_>) {
    let m = p.start();
    p.bump_word(K::CROSS_KW);
    if p.at_word(0, "join") {
        p.bump_word(K::JOIN_KW);
    } else {
        p.error("expected `join`");
    }
    proof_decl! { let ghost whole = g::statement(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::variables(p@.toks, p@.pos)),
            p@.cut() || old(p)@.pos < p@.pos,
        ensures
            ready(*p),
            eats(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        if p.at(K::VAR_TOKEN) {
            leaf(p, K::VARIABLE);
        } else {
            p.error("expected a variable such as `$e`");
        }
        if !p.eat(K::COMMA) {
            break;
        }
    }
    p.done(m, K::CROSS_JOIN);
}

/// `left join $e.a = $f.b`, `right join %table.a = $e.b`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        side.code() < K::ERROR.code(),
        old(p)@.cut() || !g::word(old(p)@.toks, old(p)@.pos, "cross"@) && (g::word(old(p)@.toks, old(p)@.pos, "left"@) || g::word(
            old(p)@.toks,
            old(p)@.pos,
            "right"@,
        )) && g::word(old(p)@.toks, old(p)@.pos + 1, "join"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::statement(old(p)@.toks, old(p)@.pos)),
)]
fn outer_join(p: &mut P<'_>, side: K) {
    let m = p.start();
    p.bump_word(side);
    p.bump_word(K::JOIN_KW);
    let on = p.start();
    if join_side(p) && p.expect(K::EQ) {
        join_side(p);
    }
    p.done(on, K::COMPARISON);
    p.done(m, K::OUTER_JOIN);
}

/// A side of an outer join: a field or a data table's column. `false` (and an
/// error) when none is there.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::side(old(p)@.toks, old(p)@.pos)),
        r || final(p)@.fails(old(p)@),
)]
fn join_side(p: &mut P<'_>) -> bool {
    // `current`, not `at`: the error of a wrong side is `field_ref`'s, not "expected a reference list".
    if !matches!(p.current(), K::REF_LIST_TOKEN) {
        return field_ref(p);
    }
    if !matches!(p.nth(1), K::DOT) {
        p.error("expected a data table's column such as `%table.column`");
        return false;
    }
    reference_list(p, false);
    true
}

/// An expression, or an error where one was expected. `false` when there was
/// none (or the nesting limit was reached).
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::expr(old(p)@.toks, old(p)@.pos, OR as int)),
        r || final(p)@.fails(old(p)@),
    decreases old(p)@.left(), 9nat,
)]
pub(super) fn expr(p: &mut P<'_>) -> bool {
    let found = expr_bp(p, OR).is_some();
    if !found {
        p.error(NOT_AN_EXPRESSION);
    }
    found
}

/// Operators of precedence `min` and above. What an operator made is an operand
/// only of one that binds no tighter: nothing arithmetic follows `a = b nocase`
/// or `a in %list`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        OR <= min <= UNARY,
    ensures
        ready(*final(p)),
        found(final(p)@, old(p)@, r is Some, g::expr(old(p)@.toks, old(p)@.pos, min as int)),
    decreases old(p)@.left(), 8nat,
)]
fn expr_bp(p: &mut P<'_>, min: u8) -> Option<CompletedMarker> {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = g::expr(t, p@.pos, min as int);
    }
    // The tightest operator that can still follow: a `not` took the others.
    let mut max = if matches!(p.current(), K::NOT_KW) {
        COMPARISON - 1
    } else {
        MULTIPLICATIVE
    };
    let first = prefix(p);
    proof! {
        if !p@.cut() {
            g::lemma_tightest(t, begun.pos, min as int);
        }
    }
    let mut lhs = first?;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            OR <= min <= UNARY,
            max <= MULTIPLICATIVE,
            whole == g::expr(t, begun.pos, min as int),
            within(p@, begun, whole, g::rest(t, p@.pos, min as int, max as int)),
            p@.cut() || p@.errors != begun.errors || begun.pos < p@.pos,
        ensures
            ready(*p),
            eats(p@, begun, whole),
        decreases p@.left(),
    ))]
    #[expect(
        clippy::while_let_loop,
        reason = "Verus has no `while let`: the loop carries its invariants"
    )]
    loop {
        proof_decl! { let ghost before = p@; }
        let Some(level) = infix(p) else {
            proof! {
                if !before.cut() {
                    g::lemma_rest_skip(t, before.pos, min as int, max as int, 0);
                }
            }
            break;
        };
        if level < min || level > max {
            proof! {
                if !before.cut() && max >= min {
                    g::lemma_rest_skip(t, before.pos, min as int, max as int, min - 1);
                }
            }
            break;
        }
        proof! {
            if !before.cut() {
                g::lemma_rest_skip(t, before.pos, min as int, max as int, level as int);
            }
        }
        lhs = if level == COMPARISON {
            comparison(p, lhs)
        } else {
            chain(p, lhs, level)
        };
        proof! {
            if !p@.cut() && level != COMPARISON {
                if let Some(e) = g::run(t, before.pos, level as int) {
                    g::lemma_run_end(t, before.pos, level as int);
                    g::lemma_rest_skip(t, e, min as int, level as int, level - 1);
                }
            }
        }
        max = level;
    }
    Some(lhs)
}

/// `a or b or c`, `a + b - c`: one node for the whole run of one level.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        OR <= level <= MULTIPLICATIVE,
        level != COMPARISON,
        level != 3,
        old(p)@.cut() || g::operator(old(p)@.toks, old(p)@.pos) == level,
    ensures
        ready(*final(p)),
        final(p)@.left() < old(p)@.left(),
        eats(final(p)@, old(p)@, g::run(old(p)@.toks, old(p)@.pos, level as int)),
    decreases old(p)@.left(), 0nat,
)]
fn chain(p: &mut P<'_>, lhs: CompletedMarker, level: u8) -> CompletedMarker {
    let kind = match level {
        OR => K::OR_EXPR,
        AND => K::AND_EXPR,
        _ => K::BINARY_EXPR,
    };
    let m = p.precede(lhs);
    proof_decl! {
        let ghost begun = old(p)@;
        let ghost t = p@.toks;
        let ghost whole = g::run(t, begun.pos, level as int);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            begun.live(),
            t == begun.toks,
            OR <= level <= MULTIPLICATIVE,
            level != COMPARISON,
            level != 3,
            whole == g::run(t, begun.pos, level as int),
        invariant_except_break
            within(p@, begun, whole, g::run(t, p@.pos, level as int)),
            p@.cut() || g::operator(t, p@.pos) == level,
            p@.left() < begun.left() || p@.live(),
        ensures
            ready(*p),
            p@.left() < begun.left(),
            eats(p@, begun, whole),
        decreases p@.left(),
    ))]
    loop {
        proof_decl! { let ghost turn = p@; }
        p.bump();
        if expr_bp(p, level + 1).is_none() {
            p.error(NOT_AN_EXPRESSION);
            proof! {
                assert(p@.cut() || g::step(t, turn.pos, level as int) is None);
            }
            break;
        }
        proof! {
            assert(p@.cut() || p@.errors != turn.errors || g::step(t, turn.pos, level as int)
                == Some(p@.pos));
        }
        if !at_level(p, level) {
            break;
        }
    }
    p.done(m, kind)
}

/// `a = b nocase`, `a in regex %list nocase`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::operator(old(p)@.toks, old(p)@.pos) == COMPARISON,
    ensures
        ready(*final(p)),
        final(p)@.left() < old(p)@.left(),
        eats(final(p)@, old(p)@, g::step(old(p)@.toks, old(p)@.pos, COMPARISON as int)),
    decreases old(p)@.left(), 0nat,
)]
fn comparison(p: &mut P<'_>, lhs: CompletedMarker) -> CompletedMarker {
    let m = p.precede(lhs);
    let kind = if p.eat(K::IN_KW) {
        if !p.eat(K::REGEX_KW) {
            p.eat(K::CIDR_KW);
        }
        list(p);
        K::IN_EXPR
    } else {
        p.bump();
        if expr_bp(p, ADDITIVE).is_none() {
            p.error(NOT_AN_EXPRESSION);
        }
        K::COMPARISON
    };
    p.eat(K::NOCASE_KW);
    p.done(m, kind)
}

/// The right side of `in`: `%list` or `%table.column`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::on(old(p)@.toks, old(p)@.pos, K::REF_LIST_TOKEN) {
            g::column(old(p)@.toks, old(p)@.pos + 1)
        } else {
            None
        }),
    decreases old(p)@.left(), 6nat,
)]
fn list(p: &mut P<'_>) {
    if p.at(K::REF_LIST_TOKEN) {
        reference_list(p, false);
    } else {
        p.error("expected a reference list such as `%list`");
    }
}

/// Prefix operators and primaries.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        found(final(p)@, old(p)@, r is Some, g::expr(old(p)@.toks, old(p)@.pos, UNARY as int)),
    decreases old(p)@.left(), 7nat,
)]
fn prefix(p: &mut P<'_>) -> Option<CompletedMarker> {
    if !p.enter() {
        return None;
    }
    proof! {
        let (t, i) = (p@.toks, p@.pos);
        if on_word(t, i) {
            assert(g::expr(t, i, UNARY as int) == g::operand(t, i));
        }
    }
    let done = match p.current() {
        K::NOT_KW => {
            let m = p.start();
            p.bump();
            if expr_bp(p, COMPARISON).is_none() {
                p.error(NOT_AN_EXPRESSION);
            }
            Some(p.done(m, K::NOT_EXPR))
        }
        K::MINUS | K::BANG => {
            let m = p.start();
            p.bump();
            if prefix(p).is_none() {
                p.error(NOT_AN_EXPRESSION);
            }
            Some(p.done(m, K::UNARY_EXPR))
        }
        K::ANY_KW | K::ALL_KW => Some(if matches!(p.nth(1), K::OF_KW) {
            of_expr(p)
        } else {
            quantified_field(p)
        }),
        K::INTEGER => Some(if matches!(p.nth(1), K::OF_KW) {
            of_expr(p)
        } else {
            leaf(p, K::LITERAL)
        }),
        _ => primary(p),
    };
    p.exit();
    done
}

/// `any of [$a, $b]`, `2 of [...]`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.pos + 1 < old(p)@.toks.len(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::array(old(p)@.toks, old(p)@.pos + 2)),
    decreases old(p)@.left(), 6nat,
)]
fn of_expr(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    p.bump();
    if p.at(K::L_BRACK) {
        array(p);
    } else {
        p.error("expected `[`");
    }
    p.done(m, K::OF_EXPR)
}

/// `any $e.ip`, `all $e.ip`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::field(old(p)@.toks, old(p)@.pos + 1)),
)]
fn quantified_field(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    field_ref(p);
    p.done(m, K::QUANTIFIED_FIELD)
}

/// A variable, a UDM path (`$e.a.b`) or a bare path (`a.b`). `false` (and an
/// error) when none is there.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::field(old(p)@.toks, old(p)@.pos)),
        r || final(p)@.fails(old(p)@),
)]
pub(super) fn field_ref(p: &mut P<'_>) -> bool {
    match p.current() {
        K::VAR_TOKEN => {
            variable(p);
            true
        }
        K::IDENT if is_accessor(p.nth(1)) => {
            bare_field(p);
            true
        }
        _ => {
            p.error("expected a field such as `$e.field`");
            false
        }
    }
}

#[verus_spec(r => ensures r == (kind == K::ACCESS_DOT || kind == K::INDEX_L_BRACK))]
pub(super) fn is_accessor(kind: K) -> bool {
    matches!(kind, K::ACCESS_DOT | K::INDEX_L_BRACK)
}

/// A variable, and the accessors after it: a `UdmField`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::path(old(p)@.toks, old(p)@.pos + 1)),
)]
fn variable(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    let var = p.done(m, K::VARIABLE);
    if !is_accessor(p.current()) {
        return var;
    }
    let m = p.precede(var);
    accessors(p);
    p.done(m, K::UDM_FIELD)
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::path(old(p)@.toks, old(p)@.pos + 1)),
)]
fn bare_field(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    accessors(p);
    p.done(m, K::BARE_FIELD)
}

/// `.segment` and `["key"]`, written with no blank before them.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::path(old(p)@.toks, old(p)@.pos)),
)]
fn accessors(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::path(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            whole == g::path(old(p)@.toks, old(p)@.pos),
            within(p@, old(p)@, whole, g::path(p@.toks, p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        let m = p.start();
        match p.current() {
            K::ACCESS_DOT => {
                p.bump();
                p.expect(K::FIELD_NAME);
                p.done(m, K::MEMBER);
            }
            K::INDEX_L_BRACK => {
                p.bump();
                if matches!(p.current(), K::STRING | K::RAW_STRING | K::INTEGER) {
                    p.bump();
                } else {
                    p.error("expected a string or an integer key");
                }
                p.expect(K::R_BRACK);
                p.done(m, K::INDEX);
            }
            _ => {
                p.abandon(m);
                return;
            }
        }
    }
}

#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        found(final(p)@, old(p)@, r is Some, g::primary(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 6nat,
)]
fn primary(p: &mut P<'_>) -> Option<CompletedMarker> {
    Some(match p.current() {
        K::L_PAREN => {
            let m = p.start();
            p.bump();
            expr(p);
            p.expect(K::R_PAREN);
            p.done(m, K::PAREN_EXPR)
        }
        K::VAR_TOKEN => variable(p),
        K::COUNT_TOKEN => leaf(p, K::COUNT_REF),
        K::REF_LIST_TOKEN => reference_list(p, true),
        K::IDENT => ident(p),
        K::IF_KW => if_expr(p),
        K::L_BRACK => array(p),
        K::STRING
        | K::RAW_STRING
        | K::REGEX_LIT
        | K::INTEGER
        | K::FLOAT
        | K::DURATION
        | K::TRUE_KW
        | K::FALSE_KW => leaf(p, K::LITERAL),
        K::WINDOW_START_KW | K::WINDOW_END_KW => leaf(p, K::WINDOW_BOUND),
        _ => return None,
    })
}

/// A token wrapped in a node of `kind`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.steps(old(p)@),
)]
pub(super) fn leaf(p: &mut P<'_>, kind: K) -> CompletedMarker {
    let m = p.start();
    p.bump();
    p.done(m, kind)
}

/// A name: a call (`count(x)`, `strings.to_lower(x)`), a bare path
/// (`principal.hostname`) or a bare name.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::primary(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 5nat,
)]
fn ident(p: &mut P<'_>) -> CompletedMarker {
    let call = matches!(p.nth(1), K::L_PAREN)
        || (matches!(p.nth(1), K::ACCESS_DOT)
            && matches!(p.nth(2), K::FIELD_NAME)
            && matches!(p.nth(3), K::L_PAREN));
    if call {
        function_call(p)
    } else if is_accessor(p.nth(1)) {
        bare_field(p)
    } else {
        leaf(p, K::NAME_REF)
    }
}

/// `name(args) nocase`, `namespace.name(args) nocase`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos + 1, K::L_PAREN) || g::qualified(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::primary(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 4nat,
)]
fn function_call(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    let name = p.start();
    p.bump();
    if p.at(K::ACCESS_DOT) {
        p.bump();
        p.bump();
    }
    p.done(name, K::FUNCTION_NAME);
    call_arguments(p);
    p.eat(K::NOCASE_KW);
    p.done(m, K::FUNCTION_CALL)
}

/// `(` arguments `)`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::arguments(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 3nat,
)]
fn call_arguments(p: &mut P<'_>) {
    if !p.expect(K::L_PAREN) {
        return;
    }
    if !p.at(K::R_PAREN) {
        let m = p.start();
        proof_decl! {
            let ghost begun = p@;
            let ghost whole = g::passed(p@.toks, p@.pos);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                begun.follows(old(p)@),
                begun.left() < old(p)@.left(),
                p@.left() <= begun.left(),
            invariant_except_break
                within(p@, begun, whole, g::passed(p@.toks, p@.pos)),
            ensures
                ready(*p),
                eats(p@, begun, whole),
            decreases p@.left(),
        ))]
        loop {
            argument(p);
            if !p.eat(K::COMMA) {
                break;
            }
        }
        p.done(m, K::ARGUMENTS);
    }
    p.expect(K::R_PAREN);
}

/// Whether a named argument (`name:` or `a.b.c:`) starts here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == (g::named(p@.toks, p@.pos) is Some),
)]
fn named_ahead(p: &P<'_>) -> bool {
    if !matches!(p.current(), K::IDENT) {
        return false;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.live(),
            0 < i,
            p@.pos + i <= p@.toks.len(),
            p@.cut() || g::on(p@.toks, p@.pos, K::IDENT),
            p@.cut() || g::path(p@.toks, p@.pos + 1) == g::path(p@.toks, p@.pos + i),
        decreases p@.toks.len() - i,
    ))]
    loop {
        proof! {
            p.0.lemma_length();
        }
        match p.nth(i) {
            K::ACCESS_DOT => {
                if !matches!(p.nth(i + 1), K::FIELD_NAME) {
                    return false;
                }
                i += 2;
            }
            K::INDEX_L_BRACK => {
                if !matches!(p.nth(i + 1), K::STRING | K::RAW_STRING | K::INTEGER)
                    || !matches!(p.nth(i + 2), K::R_BRACK)
                {
                    return false;
                }
                i += 3;
            }
            kind => return matches!(kind, K::COLON),
        }
    }
}

/// `name: value`, `a.b: value`, `name: *`, or an expression.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::argument(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 10nat,
)]
fn argument(p: &mut P<'_>) {
    if !named_ahead(p) {
        expr(p);
        return;
    }
    let m = p.start();
    let name = p.start();
    if is_accessor(p.nth(1)) {
        bare_field(p);
    } else {
        p.bump();
    }
    p.done(name, K::ARGUMENT_NAME);
    p.expect(K::COLON);
    if !p.eat(K::STAR) {
        expr(p);
    }
    p.done(m, K::NAMED_ARGUMENT);
}

/// `%list`, and with `call` allowed `%table.column` and `%table.fn(args)`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::REF_LIST_TOKEN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if call {
            g::primary(old(p)@.toks, old(p)@.pos)
        } else {
            g::column(old(p)@.toks, old(p)@.pos + 1)
        }),
    decreases old(p)@.left(), 5nat,
)]
fn reference_list(p: &mut P<'_>, call: bool) -> CompletedMarker {
    let list = leaf(p, K::REFERENCE_LIST);
    if !p.at(K::DOT) {
        return list;
    }
    let m = p.precede(list);
    p.bump();
    let is_call = call && matches!(p.current(), K::IDENT) && matches!(p.nth(1), K::L_PAREN);
    p.expect(K::IDENT);
    if is_call {
        call_arguments(p);
        p.done(m, K::TABLE_CALL)
    } else {
        p.done(m, K::DATA_TABLE_COLUMN)
    }
}

/// `if(condition, then[, else])`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::conditional(old(p)@.toks, old(p)@.pos + 1)),
    decreases old(p)@.left(), 5nat,
)]
fn if_expr(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    p.expect(K::L_PAREN);
    expr(p);
    if p.expect(K::COMMA) {
        expr(p);
        if p.eat(K::COMMA) {
            expr(p);
        }
    }
    p.expect(K::R_PAREN);
    p.done(m, K::IF_EXPR)
}

/// `[a, b,]`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::L_BRACK),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::array(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 5nat,
)]
pub(super) fn array(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    proof_decl! { let ghost whole = g::array(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() < old(p)@.left(),
        invariant_except_break
            within(p@, old(p)@, whole, g::elements(p@.toks, p@.pos)),
        ensures
            ready(*p),
            within(p@, old(p)@, whole, g::then(p@.toks, Some(p@.pos), K::R_BRACK)),
            p@.left() < old(p)@.left(),
        decreases p@.left(),
    ))]
    while !p.at(K::R_BRACK) {
        if !expr(p) || !p.eat(K::COMMA) {
            break;
        }
    }
    p.expect(K::R_BRACK);
    p.done(m, K::ARRAY_EXPR)
}

// What the functions above are proved against, with `crate::grammar`.
verus! {

broadcast use group_follows;

/// Whether token `i` is neither a `not` nor a sign.
spec fn on_word(t: Seq<Tok>, i: int) -> bool {
    !g::on(t, i, K::NOT_KW) && !g::on(t, i, K::MINUS) && !g::on(t, i, K::BANG)
}

/// What a function that may find no expression leaves: with none, it consumed
/// nothing, and the caller reports it.
spec fn found(new: Cursor, old: Cursor, some: bool, end: Option<int>) -> bool {
    if some {
        eats(new, old, end)
    } else {
        &&& new.follows(old)
        &&& new.level(old)
        &&& new.cut() || new.pos == old.pos && new.errors == old.errors && end is None
    }
}

} // verus!
