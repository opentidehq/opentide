//! Eval and where expressions, and `where` and `eval` themselves.
//!
//! Precedence, loosest first: `or`, `xor` < `and` < negation (`NOT not !`) <
//! comparison (`= == != < > <= >= LIKE IN`, not chained) < additive (`+ - .`) <
//! multiplicative (`* / %`) < sign (`- +`, over one primary) < primary. A run
//! of one level is one flat n-ary node (`a or b or c` is one `BIN_EXPR` with
//! five children), so a 20,000-term chain is not 20,000 levels deep; parentheses, calls and subsearches nest, and so does an
//! operator's operand that has operators of its own (see [`bin`]).
//!
//! Proved (docs/internal/proofs.md): each function reads the rule of [`crate::grammar`] its
//! contract names, but for a parse that hits a limit and says so.

use super::search;
use super::{eat, is, kind, leaf, on, reserved};
#[cfg(verus_keep_ghost)]
use super::{eats, lemma_kinds, ready, tried};
#[cfg(verus_keep_ghost)]
use crate::grammar::{self as g, SIGN};
use crate::syntax::SyntaxKind as K;
#[cfg(verus_keep_ghost)]
use opentide_parse::group_follows;
use opentide_parse::{CompletedMarker, Parser};
use vstd::prelude::*;

verus! {

broadcast use group_follows;

} // verus!

/// The levels of an expression, from the loosest.
#[verus_verify]
pub const OR: u8 = 1;
#[verus_verify]
pub const AND: u8 = 2;
#[verus_verify]
pub const NEGATION: u8 = 3;
#[verus_verify]
pub const COMPARISON: u8 = 4;
#[verus_verify]
pub const ADDITIVE: u8 = 5;
#[verus_verify]
pub const MULTIPLICATIVE: u8 = 6;

/// The level of the current token as an infix operator, and the kind it takes
/// in the tree.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || g::operator(p@.toks, p@.pos) == match r {
            Some((level, _)) => level as int,
            None => 0,
        },
        r matches Some((level, op)) ==> p@.live() && OR <= level <= MULTIPLICATIVE && level
            != NEGATION && (p@.cut() || (op is IN_KW) == g::word(p@.toks, p@.pos, "in"@)),
)]
fn infix(p: &Parser<'_>) -> Option<(u8, K)> {
    let kind = kind(p, 0);
    match kind {
        // Any case (#4691); the kinds of `And` and `Like` are the lower case's.
        K::IDENT => word_operator(p.current_text()),
        K::EQ | K::EQ2 | K::NE | K::LT | K::GT | K::LE | K::GE => Some((COMPARISON, kind)),
        K::PLUS | K::MINUS | K::DOT => Some((ADDITIVE, kind)),
        K::STAR | K::SLASH | K::PERCENT => Some((MULTIPLICATIVE, kind)),
        _ => None,
    }
}

/// The operator a word is.
#[verus_spec(r =>
    ensures
        g::word_operator(word@) == match r {
            Some((level, _)) => level as int,
            None => 0,
        },
        r matches Some((level, op)) ==> OR <= level <= COMPARISON && level != NEGATION && (op
            is IN_KW) == g::spells(word@, "in"@),
        r is None ==> !g::spells(word@, "in"@),
)]
fn word_operator(word: &str) -> Option<(u8, K)> {
    proof! {
        reveal(g::word_operator);
        g::lemma_words(word@);
    }
    if is(word, "or") {
        let upper = word == "OR";
        Some((OR, if upper { K::OR_KW } else { K::OR_LOWER_KW }))
    } else if is(word, "and") {
        let upper = word == "AND";
        Some((AND, if upper { K::AND_KW } else { K::AND_LOWER_KW }))
    } else if is(word, "in") {
        Some((COMPARISON, K::IN_KW))
    } else if is(word, "xor") {
        Some((OR, K::XOR_KW))
    } else if is(word, "like") {
        let upper = word == "LIKE";
        Some((
            COMPARISON,
            if upper { K::LIKE_KW } else { K::LIKE_LOWER_KW },
        ))
    } else {
        None
    }
}

/// `.25`, `.5e3`: a number with no digit before its point, the dot glued to the digits
/// (ESCU's `where ... AND .25 > (success/failure)`, #4030). Splunk reads it as
/// the number 0.25 wherever an operand is wanted, and `a.25` as `a` joined
/// to `25`, which the grammar's binary `.` still reads: this is only asked
/// where an operand starts.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::dotted_number(p@.toks, p@.pos),
)]
fn dotted_number(p: &Parser<'_>) -> bool {
    on(p, 0, K::DOT) && on(p, 1, K::NUMBER_TOKEN) && p.touches(0)
}

/// Whether an operand that a point before it would join starts `n` tokens ahead.
#[verus_spec(r =>
    requires
        ready(*p),
        n <= 2,
    ensures
        p@.cut() || r == g::joined_operand(p@.toks, p@.pos + n),
)]
fn joined_operand(p: &Parser<'_>, n: usize) -> bool {
    let kind = kind(p, n);
    match kind {
        K::L_PAREN
        | K::L_BRACKET
        | K::MACRO_TOKEN
        | K::NUMBER_TOKEN
        | K::STRING_TOKEN
        | K::TOKEN_NAME
        | K::TEMPLATE_NAME => true,
        K::IDENT => {
            let word = p.nth_text(n);
            let reserved = word == "AND" || word == "OR" || word == "NOT";
            word_operator(word).is_none()
                && (!reserved || word == "NOT" && on(p, n + 1, K::L_PAREN) && p.touches(n))
        }
        _ => false,
    }
}

/// The number at the current token, its digits (`g::number_end`): with the point that touches it
/// where no operand follows.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::NUMBER_TOKEN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, Some(g::number_end(old(p)@.toks, old(p)@.pos))),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn digits(p: &mut Parser<'_>) {
    let point = on(p, 1, K::DOT) && p.touches(0) && !joined_operand(p, 2);
    p.bump();
    if point {
        p.bump();
    }
}

/// An expression; `None` (and nothing consumed) when none starts here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(
            final(p)@,
            old(p)@,
            r is Some,
            g::expr(old(p)@.toks, old(p)@.pos, OR as int),
        ),
        final(p)@.cut() || (r is Some) == g::starts(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 4nat,
)]
pub(super) fn expression(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    bin(p, OR)
}

/// Operators of level `min` or tighter.
///
/// An operator's operand (`min` above `OR`) that has operators of its own is a
/// level of `max_depth`: it recurses into the tighter levels, and a chain
/// through every precedence inside each call (`f(a OR b AND NOT c == d + e *
/// -(`) recursed several frames a level unchecked and overflowed a 1 MB stack
/// (#1473). A plain operand (`x=[ subsearch ]`) costs nothing more.
#[expect(
    clippy::while_let_loop,
    reason = "the proof needs the parser as it was before the operator is read"
)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        OR <= min <= SIGN,
    ensures
        ready(*final(p)),
        tried(
            final(p)@,
            old(p)@,
            r is Some,
            g::expr(old(p)@.toks, old(p)@.pos, min as int),
        ),
        final(p)@.cut() || (r is Some) == g::starts(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 3nat,
)]
fn bin(p: &mut Parser<'_>, min: u8) -> Option<CompletedMarker> {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = g::expr(t, p@.pos, min as int);
    }
    let first = operand(p, min);
    proof! {
        if !p@.cut() {
            g::lemma_tightest(t, begun.pos, min as int);
        }
    }
    let (mut lhs, mut ceiling) = first?;
    let mut entered = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            OR <= min <= SIGN,
            ceiling <= MULTIPLICATIVE,
            p@.follows(begun),
            p@.cut() || p@.depth == begun.depth + if entered { 1int } else { 0 },
            whole == g::expr(t, begun.pos, min as int),
            p@.cut() || g::starts(t, begun.pos),
            p@.cut() || if p@.errors == begun.errors {
                begun.pos < p@.pos && whole == g::rest(t, p@.pos, min as int, ceiling as int)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            ready(*p),
            p@.follows(begun),
            p@.cut() || p@.depth == begun.depth + if entered { 1int } else { 0 },
            p@.cut() || g::starts(t, begun.pos),
            p@.cut() || if p@.errors == begun.errors {
                begun.pos < p@.pos && whole == Some(p@.pos)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    loop {
        proof_decl! { let ghost before = p@; }
        let Some((level, op)) = infix(p) else {
            proof! {
                if !before.cut() {
                    g::lemma_rest_skip(t, before.pos, min as int, ceiling as int, 0);
                }
            }
            break;
        };
        // An operator that binds tighter than the ones before is one their operand refused (a
        // second comparison, `a and b = c = d`), which no level of the grammar takes either.
        if level < min || level > ceiling {
            proof! {
                if !before.cut() && ceiling >= min {
                    g::lemma_rest_skip(t, before.pos, min as int, ceiling as int, min - 1);
                }
            }
            break;
        }
        proof! {
            if !before.cut() {
                g::lemma_rest_skip(t, before.pos, min as int, ceiling as int, level as int);
            }
        }
        if min > OR && !entered {
            if !p.enter() {
                return Some(lhs);
            }
            entered = true;
        }
        let m = lhs.precede(p);
        p.bump_as(op.raw());
        let mut complete = true;
        if level == COMPARISON {
            // Comparisons do not chain.
            if matches!(op, K::IN_KW) {
                values(p);
            } else {
                right(p, ADDITIVE);
            }
        } else {
            complete = run(p, level);
        }
        // Only a looser level may follow a run: `a and b == c` is no comparison's operand. A run that
        // misses an operand (`a and and b`) has said so, and goes on at its own level.
        ceiling = if complete { level - 1 } else { level };
        lhs = m.complete(p, K::BIN_EXPR.raw());
    }
    if entered {
        p.exit();
    }
    Some(lhs)
}

/// `operand (OPERATOR operand)*` after the first operator: one flat run of `level`, for `a + b - c`
/// is one node. Whether no operand is missing.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        OR <= level <= MULTIPLICATIVE,
        level != NEGATION,
        level != COMPARISON,
        old(p)@.cut() || old(p)@.pos > 0 && g::operator(old(p)@.toks, old(p)@.pos - 1) == level,
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::run(old(p)@.toks, old(p)@.pos - 1, level as int)),
        !r ==> final(p)@.cut() || final(p)@.errors.len() > old(p)@.errors.len(),
    decreases old(p)@.left(), 6nat,
)]
fn run(p: &mut Parser<'_>, level: u8) -> bool {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = g::run(t, p@.pos - 1, level as int);
    }
    let mut complete = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            OR <= level <= MULTIPLICATIVE,
            level != NEGATION,
            level != COMPARISON,
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            complete,
            p@.cut() || p@.pos > 0 && g::operator(t, p@.pos - 1) == level,
            p@.cut() || if p@.errors == begun.errors {
                whole == g::run(t, p@.pos - 1, level as int)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            ready(*p),
            eats(p@, begun, whole),
            !complete ==> p@.cut() || p@.errors.len() > begun.errors.len(),
        decreases p@.left(),
    ))]
    loop {
        if !right(p, level + 1) {
            complete = false;
            break;
        }
        match infix(p) {
            Some((next, op)) if next == level => p.bump_as(op.raw()),
            _ => {
                proof! {
                    assert(p@.cut() || g::run(t, p@.pos, level as int) == Some(p@.pos));
                }
                break;
            }
        }
    }
    complete
}

/// The operand after an operator; whether there is one.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        OR <= min <= SIGN,
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::expr(old(p)@.toks, old(p)@.pos, min as int)),
        !r ==> final(p)@.cut() || final(p)@.errors.len() > old(p)@.errors.len(),
    decreases old(p)@.left(), 5nat,
)]
fn right(p: &mut Parser<'_>, min: u8) -> bool {
    let found = bin(p, min).is_some();
    if !found {
        p.error("expected an expression after the operator");
    }
    found
}

/// What `IN` takes: `( a, len(b), c = 1 )`, expressions between commas, or none (measured on
/// Splunk 10.6.1); or a macro that expands to the list. A search's list, which has words and
/// blanks, is `search::value_list`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::values(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 5nat,
)]
fn values(p: &mut Parser<'_>) {
    if on(p, 0, K::L_PAREN) {
        if !p.enter() {
            return;
        }
        let m = p.start();
        p.bump();
        arguments(p, "expected a value");
        m.complete(p, K::EXPR_LIST.raw());
        p.exit();
    } else if on(p, 0, K::MACRO_TOKEN) {
        leaf(p, K::MACRO_CALL, K::MACRO_TOKEN);
    } else {
        p.error("expected a list of values after `IN`");
    }
}

/// `a, b)` or `)`: what follows the parenthesis of a call or a list. `missing` says what an empty
/// place wants.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::arguments(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 6nat,
)]
fn arguments(p: &mut Parser<'_>, missing: &str) {
    if !on(p, 0, K::R_PAREN) {
        proof_decl! {
            let ghost begun = p@;
            let ghost whole = g::list(begun.toks, begun.pos);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                begun.toks == old(p)@.toks,
                begun.left() <= old(p)@.left(),
                whole == g::list(begun.toks, begun.pos),
                p@.follows(begun),
                p@.level(begun),
            invariant_except_break
                p@.cut() || if p@.errors == begun.errors {
                    whole == g::list(begun.toks, p@.pos)
                } else {
                    p@.errors.len() > begun.errors.len() && whole is None
                },
            ensures
                ready(*p),
                eats(p@, begun, whole),
            decreases p@.left(),
        ))]
        loop {
            if expression(p).is_none() {
                p.error(missing);
                break;
            }
            if !eat(p, K::COMMA) {
                break;
            }
        }
    }
    if !eat(p, K::R_PAREN) {
        p.error("missing `)`");
    }
}

/// A negation over a comparison, a sign over one primary, or a primary; and the tightest operator
/// that may follow it.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        OR <= min <= SIGN,
    ensures
        ready(*final(p)),
        tried(
            final(p)@,
            old(p)@,
            r is Some,
            g::tightest(old(p)@.toks, old(p)@.pos, min as int),
        ),
        final(p)@.cut() || (r is Some) == g::starts(old(p)@.toks, old(p)@.pos),
        r matches Some((_, ceiling)) ==> ceiling <= MULTIPLICATIVE && (final(p)@.cut() || ceiling
            == g::ceiling(old(p)@.toks, old(p)@.pos, min as int)),
    decreases old(p)@.left(), 2nat,
)]
fn operand(p: &mut Parser<'_>, min: u8) -> Option<(CompletedMarker, u8)> {
    if let Some(negation) = negation(p) {
        let m = p.start();
        p.bump_as(negation.raw());
        // It takes the whole comparison: `NOT a = 2` is `NOT (a = 2)`, and only `and` or `or`
        // follows it (measured on Splunk 10.6.1). Each is a level of `max_depth`: `NOT NOT ...`
        // and `NOT f(NOT f(...` recurse.
        if p.enter() {
            right(p, COMPARISON);
            p.exit();
        }
        let ceiling = if min <= NEGATION { AND } else { MULTIPLICATIVE };
        return Some((m.complete(p, K::UNARY_EXPR.raw()), ceiling));
    }
    if on(p, 0, K::MINUS) || on(p, 0, K::PLUS) {
        // A sign takes one primary.
        let m = p.start();
        p.bump();
        if primary(p).is_none() {
            p.error("expected an expression after the operator");
        }
        return Some((m.complete(p, K::UNARY_EXPR.raw()), MULTIPLICATIVE));
    }
    let primary = primary(p)?;
    Some((primary, MULTIPLICATIVE))
}

/// Whether the current token is a name whose parenthesis touches it.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::touches_parenthesis(p@.toks, p@.pos),
)]
fn touches_parenthesis(p: &Parser<'_>) -> bool {
    on(p, 0, K::IDENT) && on(p, 1, K::L_PAREN) && p.touches(0)
}

/// Whether an operand starts with the name at the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::named(p@.toks, p@.pos),
)]
fn named(p: &Parser<'_>) -> bool {
    on(p, 0, K::IDENT) && (!reserved(p) || p.current_text() == "NOT" && touches_parenthesis(p))
}

/// The negation at the current token, as the kind it takes in the tree. Splunk reads the word in
/// any case, and reads `NOT(a=1)`, whose parenthesis touches it, as the call of a function it does
/// not have (measured on Splunk 10.6.1).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r is Some ==> p@.live(),
        p@.cut() || (r is Some) == g::negates(p@.toks, p@.pos),
)]
fn negation(p: &Parser<'_>) -> Option<K> {
    match kind(p, 0) {
        K::BANG => Some(K::BANG),
        K::IDENT => {
            let word = p.current_text();
            if !is(word, "not") || touches_parenthesis(p) {
                None
            } else if word == "NOT" {
                Some(K::NOT_KW)
            } else {
                Some(K::NOT_LOWER_KW)
            }
        }
        _ => None,
    }
}

#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r is Some, g::primary(old(p)@.toks, old(p)@.pos)),
        final(p)@.cut() || (r is Some) == g::opens(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 1nat,
)]
fn primary(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    match kind(p, 0) {
        K::L_PAREN => {
            if !p.enter() {
                return None;
            }
            let m = p.start();
            p.bump();
            if bin(p, OR).is_none() {
                p.error("expected an expression");
            }
            if !eat(p, K::R_PAREN) {
                p.error("missing `)`");
            }
            let done = m.complete(p, K::PAREN_EXPR.raw());
            p.exit();
            Some(done)
        }
        K::L_BRACKET => search::subsearch(p),
        K::MACRO_TOKEN => Some(leaf(p, K::MACRO_CALL, K::MACRO_TOKEN)),
        K::NUMBER_TOKEN => {
            let m = p.start();
            digits(p);
            Some(m.complete(p, K::NUMBER.raw()))
        }
        K::STRING_TOKEN => Some(leaf(p, K::STR, K::STRING_TOKEN)),
        K::TOKEN_NAME => Some(leaf(p, K::IDENTIFIER, K::TOKEN_NAME)),
        K::TEMPLATE_NAME => Some(leaf(p, K::IDENTIFIER, K::TEMPLATE_NAME)),
        K::DOT if dotted_number(p) => {
            let m = p.start();
            p.bump();
            digits(p);
            Some(m.complete(p, K::NUMBER.raw()))
        }
        K::IDENT if named(p) => Some(name_or_call(p)),
        _ => None,
    }
}

/// A name, a boolean, or a call (`f(`, `true()`).
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::name_or_call(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 0nat,
)]
pub(super) fn name_or_call(p: &mut Parser<'_>) -> CompletedMarker {
    let word = p.current_text();
    let boolean = word == "true" || word == "false" || word == "TRUE" || word == "FALSE";
    let call = on(p, 1, K::L_PAREN);
    let name_node = if boolean && !call {
        K::BOOLEAN
    } else {
        K::IDENTIFIER
    };
    let token = if boolean { K::BOOL_KW } else { K::IDENT };
    let name = leaf(p, name_node, token);
    if !call || !p.enter() {
        return name;
    }
    let m = name.precede(p);
    p.bump();
    arguments(p, "expected an argument");
    let done = m.complete(p, K::FUNCTION_CALL.raw());
    p.exit();
    done
}

/// `where [expression]`: no predicate keeps every row. A token no operand
/// starts with reads no expression, and no error.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::condition(old(p)@.toks, old(p)@.pos + 1)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
pub(super) fn where_command(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump_as(K::WHERE_KW.raw());
    expression(p);
    m.complete(p, K::WHERE_COMMAND.raw());
}

/// `eval name=expr, ...`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::assignments(old(p)@.toks, old(p)@.pos + 1)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 23nat,
)]
pub(super) fn eval_command(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump_as(K::EVAL_KW.raw());
    proof_decl! {
        let ghost begun = p@;
        let ghost whole = g::assignments(begun.toks, begun.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            whole == g::assignments(begun.toks, begun.pos),
            p@.left() <= old(p)@.left(),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == g::assignments(begun.toks, p@.pos)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            ready(*p),
            eats(p@, begun, whole),
        decreases p@.left(),
    ))]
    loop {
        item(p);
        if !eat(p, K::COMMA) {
            break;
        }
    }
    m.complete(p, K::EVAL_COMMAND.raw());
}

/// Whether the current token names a field `eval` can set.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::assignable(p@.toks, p@.pos),
)]
pub(super) fn at_assignable(p: &Parser<'_>) -> bool {
    on(p, 0, K::IDENT)
        || on(p, 0, K::DYNAMIC_NAME)
        || on(p, 0, K::TEMPLATE_NAME)
        || on(p, 0, K::STRING_TOKEN)
}

/// One assignment of `eval`, or `fieldformat`'s.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::item(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 22nat,
)]
pub(super) fn item(p: &mut Parser<'_>) {
    if on(p, 0, K::MACRO_TOKEN) {
        // A macro may stand for the whole assignment, for its name or for its start
        // (`` eval `set_risk`, x=1 ``): only its expansion tells, so what it leads is read as
        // an expression (#5018).
        expression(p);
    } else {
        assignment(p);
    }
}

/// `"=" expr`, after the name of an assignment.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::equated(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 17nat,
)]
fn equated(p: &mut Parser<'_>) {
    if eat(p, K::EQ) {
        if expression(p).is_none() {
            p.error("expected an expression");
        }
    } else {
        p.error("expected `=`");
    }
}

/// An assignment from its name on.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::assigned(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 18nat,
)]
fn assigned(p: &mut Parser<'_>) {
    let named = match kind(p, 0) {
        K::STRING_TOKEN => Some((K::STR, K::STRING_TOKEN)),
        K::IDENT => Some((K::IDENTIFIER, K::IDENT)),
        K::DYNAMIC_NAME => Some((K::IDENTIFIER, K::DYNAMIC_NAME)),
        K::TEMPLATE_NAME => Some((K::IDENTIFIER, K::TEMPLATE_NAME)),
        _ => None,
    };
    if let Some((node, token)) = named {
        leaf(p, node, token);
        equated(p);
    } else {
        p.error("expected a field name");
    }
}

/// An assignment, a `-` glued to its name included.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::assignment(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 19nat,
)]
fn signed(p: &mut Parser<'_>) {
    // `-time = _time`: a `-` glued to the name is part of it (ESCU's o365
    // searches, #4030); `- time` is not.
    if on(p, 0, K::MINUS) && on(p, 1, K::IDENT) && on(p, 2, K::EQ) && p.touches(0) {
        p.bump();
    }
    assigned(p);
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::assignment(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 21nat,
)]
fn assignment(p: &mut Parser<'_>) {
    let m = p.start();
    signed(p);
    m.complete(p, K::ASSIGNMENT.raw());
}

#[cfg(test)]
mod tests {
    use super::super::tests::render;

    /// `where NOT n=2` is `where NOT (n=2)`: Splunk keeps the rows where `n` is
    /// not 2, and those without it.
    #[test]
    fn a_negation_takes_the_whole_comparison() {
        for (source, negated) in [
            ("| where NOT a = 2 AND b = 3", "NOT a = 2"),
            ("| where not a + 1 = 2 or b = 3", "not a + 1 = 2"),
            ("| eval b=if(!a = 2, 1, 0)", "!a = 2"),
            ("| where NOT a IN (1, 2) AND b = 3", "NOT a IN (1, 2)"),
            ("| where NOT a LIKE \"x\"", "NOT a LIKE \"x\""),
            ("| where !a = 2", "!a = 2"),
            ("| where !(a = 2)", "!(a = 2)"),
            ("| where !match(a, \"b\") AND c = 3", "!match(a, \"b\")"),
            ("| where -a = 2", "-a"),
        ] {
            let tree = crate::syntax_tree(source).map(|root| {
                root.descendants()
                    .find(|n| n.kind() == crate::syntax::SyntaxKind::UNARY_EXPR)
                    .map(|n| n.text().to_string())
            });
            assert_eq!(tree, Some(Some(negated.to_owned())), "{source}");
        }
    }

    #[test]
    fn a_where_with_no_predicate_reads_no_expression() {
        assert!(render("| where").ends_with("--\n"), "{}", render("| where"));
        let out = render("| where | head 1");
        assert!(out.ends_with("--\n"), "{out}");
        assert_eq!(out.matches("BIN_EXPR@").count(), 0, "{out}");
    }

    #[test]
    fn precedence_and_flat_chains() {
        let out = render("| where a or b or c and d");
        assert!(out.ends_with("--\n"), "{out}");
        // `a or b or (c and d)`: the outer or is one node with five children.
        assert_eq!(out.matches("BIN_EXPR@").count(), 2, "{out}");
        let out = render("| eval x=a+b*c-d");
        assert!(out.ends_with("--\n"), "{out}");
        assert_eq!(out.matches("BIN_EXPR@").count(), 2, "{out}");
    }

    #[test]
    fn comparisons_do_not_chain_and_in_takes_a_list() {
        assert!(render("| where a<b").ends_with("--\n"));
        assert!(render("| where a<b<c").contains("unexpected token"));
        // A comparison after an `and` or `or` run does not chain either:
        // tree-sitter's comparison operands are additive expressions.
        for chained in [
            "| where a and b = c = d",
            "| where a or b < c > d",
            "| where a<b and c<d<e",
            "| eval x=a and b == c != d",
            "| where (a and b = c = d)",
        ] {
            assert!(!render(chained).ends_with("--\n"), "{chained}");
        }
        for valid in [
            "| where a<b and c<d",
            "| where a + b = c and d",
            "| where a * b = c or d = e",
            "| where a = b and c or d",
        ] {
            assert!(render(valid).ends_with("--\n"), "{valid}");
        }
        let out = render(r#"| where x IN ("a", b) and not y"#);
        assert!(out.contains("EXPR_LIST") && out.ends_with("--\n"), "{out}");
        let out = render("| where x IN `private_ranges` and not y");
        assert!(out.contains("MACRO_CALL") && out.ends_with("--\n"), "{out}");
        assert!(render("| where x IN y").contains("expected a list of values after `IN`"));
    }

    #[test]
    fn calls_booleans_and_templates() {
        let out = render("| eval a=if(x>1, true, false()), {f}=1, `m`");
        assert_eq!(out.matches("FUNCTION_CALL@").count(), 2, "{out}");
        assert_eq!(out.matches("BOOLEAN@").count(), 1, "{out}");
    }

    #[test]
    fn a_long_chain_stays_flat() {
        let source = format!("| where {}a", "a or ".repeat(30_000));
        let out = super::super::parse(&source);
        assert!(out.1.errors.is_empty(), "{:?}", out.1.errors.first());
    }
}
