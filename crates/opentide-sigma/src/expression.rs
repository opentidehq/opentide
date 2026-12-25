//! A condition's grammar as functions over [`opentide_parse::Parser`]: the words
//! `lexer::splice` cut a condition's scalar into (sigma-1.0, "Condition grammar").
//! `parser.rs` calls it where a condition stands.
//!
//! Precedence: `not` binds tightest, then `and`, then `or`. A run of `or`s and a run of
//! `and`s are each one flat node. Every rule that recurses (`not`, a parenthesis) calls
//! [`Parser::enter`].
//!
//! Proved (docs/internal/proofs.md): [`condition`] records an error exactly where
//! `crate::grammar`, the grammar as a specification, has no reading, but for a parse that hits
//! a limit and says so; that it leaves the nesting as it found it; and that it consumes a
//! condition's own tokens alone, so that an error hides no line below. Each function's contract names the rule it reads. A rule that finds no
//! operand reads nothing and returns `None`: the one around it says what is missing.

#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::model;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{CompletedMarker, Parser, TokenSet};
#[cfg(verus_keep_ghost)]
use opentide_parse::{Cursor, Tok, group_follows};
use vstd::prelude::*;

#[verus_verify]
const EXPECTED_CONDITION: &str = "expected a condition";
#[verus_verify]
const EXPECTED_AFTER_OR: &str = "expected a condition after `or`";
#[verus_verify]
const EXPECTED_AFTER_UPPER_OR: &str = "expected a condition after `OR`";
#[verus_verify]
const EXPECTED_AFTER_AND: &str = "expected a condition after `and`";
#[verus_verify]
const EXPECTED_AFTER_UPPER_AND: &str = "expected a condition after `AND`";
#[verus_verify]
const EXPECTED_AFTER_NOT: &str = "expected a condition after `not`";
#[verus_verify]
const EXPECTED_AFTER_PAREN: &str = "expected a condition after `(`";
#[verus_verify]
const MISSING_PAREN: &str = "missing `)`";
#[verus_verify]
const EXPECTED_END: &str = "unexpected in a condition";
#[verus_verify]
const BAD_QUANTIFIER: &str =
    "a quantifier is `1`, `any` or `all`: Sigma has no other number before `of`";
#[verus_verify]
const EXPECTED_PATTERN: &str = "expected `them` or a search identifier pattern after `of`";
#[verus_verify]
const EXPECTED_FUNCTION: &str =
    "expected an aggregation function (`count`, `min`, `max`, `avg`, `sum`) or `near`";
#[verus_verify]
const EXPECTED_FIELD: &str = "expected a field after `by`";
#[verus_verify]
const EXPECTED_NUMBER: &str = "expected a number";

/// The tokens of a condition other than the quote marks around it.
#[verus_spec(ensures CONDITION_TOKENS@ =~= g::pieces())]
pub(crate) const CONDITION_TOKENS: TokenSet = K::set(&[
    K::NAME,
    K::L_PAREN,
    K::R_PAREN,
    K::PIPE,
    K::LT,
    K::LT_EQ,
    K::GT,
    K::GT_EQ,
    K::EQ,
    K::COND_JUNK,
]);

/// The comparison operators of an aggregation.
#[verus_spec(ensures COMPARE@ =~= g::compares())]
const COMPARE: TokenSet = K::set(&[K::LT, K::LT_EQ, K::GT, K::GT_EQ, K::EQ]);

// ---- Helpers -------------------------------------------------------------------------------

/// Whether a condition's word says `word`. Trusted to compare what `model::word` reads, a
/// function of the text (`means`), with a `word` that holds no backslash: each is a literal of
/// this file. The keywords are lower case, as pySigma's `Keyword`s are, so `AND` is an
/// identifier where an operand stands.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == (g::means(text@) == word@))]
fn says(text: &str, word: &str) -> bool {
    debug_assert!(!word.contains('\\'), "a keyword has no escape");
    // Only a word cut out of a double-quoted condition holds a backslash (an escape), and it
    // starts with one or with the word's own first byte.
    text == word
        || (matches!(text.as_bytes().first(), Some(&first) if first == b'\\' || Some(&first) == word.as_bytes().first())
            && text.contains('\\')
            && model::word(text) == word)
}

/// Whether a condition's word is made of digits. Trusted as [`says`] is.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::digits(g::means(text@)))]
fn digits(text: &str) -> bool {
    model::word(text).bytes().all(|c| c.is_ascii_digit())
}

/// Whether the `n`th token ahead is a `kind`.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
        kind.code() < K::EOF.code(),
    ensures
        r ==> p@.live() && g::on(p@.toks, p@.pos + n, kind),
        !r ==> p@.cut() || !g::on(p@.toks, p@.pos + n, kind),
)]
fn on(p: &Parser<'_>, n: usize, kind: K) -> bool {
    p.nth(n).0 == kind.raw().0
}

/// Whether the current token's kind is in `set`.
#[verus_spec(r =>
    requires
        ready(*p),
        !set@.contains(K::EOF.code()),
    ensures
        r ==> p@.live() && g::on_any(p@.toks, p@.pos, set@),
        !r ==> p@.cut() || !g::on_any(p@.toks, p@.pos, set@),
)]
fn on_any(p: &Parser<'_>, set: TokenSet) -> bool {
    set.contains(p.nth(0))
}

/// Whether the `n`th token ahead is the word `text`, exactly.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::word(p@.toks, p@.pos + n, text@),
)]
fn word(p: &Parser<'_>, n: usize, text: &str) -> bool {
    on(p, n, K::NAME) && says(p.nth_text(n), text)
}

/// Whether a run of `or` goes on at the current token. HarfangLab's tenant reads `AND` and `OR`
/// as `and` and `or` between two operands (6.3.25), and the standard dialect's checks refuse
/// them (the parser never reads the dialect, ADR 0015). Only there: after an operand, a standard
/// rule never had a name, so no valid tree changes.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::or_at(p@.toks, p@.pos),
)]
fn or_at(p: &Parser<'_>) -> bool {
    word(p, 0, "or") || word(p, 0, "OR")
}

/// Whether a run of `and` goes on at the current token, as [`or_at`].
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::and_at(p@.toks, p@.pos),
)]
fn and_at(p: &Parser<'_>) -> bool {
    word(p, 0, "and") || word(p, 0, "AND")
}

/// Records an error at the current token. Out of line: the rules are on the stack once per
/// level of nesting, and the message would otherwise widen each frame (on the 1 MB stack of the
/// browser module, and Windows' larger debug frames: #4123).
#[cold]
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
        inside(final(p)@, old(p)@),
        final(p)@.pos == old(p)@.pos,
        final(p)@.left() <= old(p)@.left(),
)]
fn err(p: &mut Parser<'_>, message: &'static str) {
    p.error(message);
}

/// Consumes the current token when it is a `kind`.
#[verus_spec(
    requires
        ready(*old(p)),
        taken(kind.code()),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(g::past(old(p)@.toks, old(p)@.pos, kind))),
        inside(final(p)@, old(p)@),
        final(p)@.left() <= old(p)@.left(),
)]
fn skip(p: &mut Parser<'_>, kind: K) {
    if on(p, 0, kind) {
        p.bump();
    }
}

// ---- The condition -------------------------------------------------------------------------

/// The condition at the current token: an optional quote, the expression, an optional Sigma 1
/// aggregation, the quote. What is left of it after them is one error.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::condition(old(p)@.toks, old(p)@.pos)),
        inside(final(p)@, old(p)@),
)]
pub(crate) fn condition(p: &mut Parser<'_>) {
    skip(p, K::QUOTE);
    if or_expr(p).is_none() {
        err(p, EXPECTED_CONDITION);
    }
    if on(p, 0, K::PIPE) {
        aggregation(p);
    }
    if on_any(p, CONDITION_TOKENS) {
        rest(p);
    }
    // The closing quote: `splice` puts one after a quoted condition's pieces, and no other
    // condition is followed by a quote mark.
    skip(p, K::QUOTE);
}

/// The pieces no rule took, in one error node.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
        inside(final(p)@, old(p)@),
)]
fn rest(p: &mut Parser<'_>) {
    let junk = p.start();
    err(p, EXPECTED_END);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.fails(old(p)@),
            inside(p@, old(p)@),
        decreases p@.left(),
    ))]
    while on_any(p, CONDITION_TOKENS) {
        p.bump();
    }
    junk.complete(p, K::ERROR.raw());
}

/// `and_expr ("or" and_expr)*`, one flat node when there is an `or`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        offers(final(p)@, old(p)@, g::or_expr(old(p)@.toks, old(p)@.pos), r is Some),
    decreases old(p)@.left(), 4nat,
)]
fn or_expr(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    let first = and_expr(p)?;
    if !or_at(p) {
        return Some(first);
    }
    let m = first.precede(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            inside(p@, old(p)@),
            old(p)@.live() ==> p@.left() < old(p)@.left(),
        invariant_except_break
            p@.cut() || if p@.errors == old(p)@.errors {
                g::or_expr(old(p)@.toks, old(p)@.pos) == g::ors(p@.toks, p@.pos)
            } else {
                p@.errors.len() > old(p)@.errors.len() && g::or_expr(old(p)@.toks, old(p)@.pos) is None
            },
        ensures
            p@.reads(old(p)@, g::or_expr(old(p)@.toks, old(p)@.pos)),
            inside(p@, old(p)@),
        decreases p@.left(),
    ))]
    while or_at(p) {
        // The error names the operator as written: `OR` under HarfangLab.
        let lower = word(p, 0, "or");
        p.bump_as(K::OR_KW.raw());
        if and_expr(p).is_none() {
            err(
                p,
                if lower {
                    EXPECTED_AFTER_OR
                } else {
                    EXPECTED_AFTER_UPPER_OR
                },
            );
            break;
        }
    }
    Some(m.complete(p, K::OR_EXPR.raw()))
}

/// `not_expr ("and" not_expr)*`, one flat node when there is an `and`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        offers(final(p)@, old(p)@, g::and_expr(old(p)@.toks, old(p)@.pos), r is Some),
    decreases old(p)@.left(), 3nat,
)]
fn and_expr(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    let first = not_expr(p)?;
    if !and_at(p) {
        return Some(first);
    }
    let m = first.precede(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            inside(p@, old(p)@),
            old(p)@.live() ==> p@.left() < old(p)@.left(),
        invariant_except_break
            p@.cut() || if p@.errors == old(p)@.errors {
                g::and_expr(old(p)@.toks, old(p)@.pos) == g::ands(p@.toks, p@.pos)
            } else {
                p@.errors.len() > old(p)@.errors.len() && g::and_expr(old(p)@.toks, old(p)@.pos) is None
            },
        ensures
            p@.reads(old(p)@, g::and_expr(old(p)@.toks, old(p)@.pos)),
            inside(p@, old(p)@),
        decreases p@.left(),
    ))]
    while and_at(p) {
        let lower = word(p, 0, "and");
        p.bump_as(K::AND_KW.raw());
        if not_expr(p).is_none() {
            err(
                p,
                if lower {
                    EXPECTED_AFTER_AND
                } else {
                    EXPECTED_AFTER_UPPER_AND
                },
            );
            break;
        }
    }
    Some(m.complete(p, K::AND_EXPR.raw()))
}

/// `"not" not_expr | atom`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        offers(final(p)@, old(p)@, g::not_expr(old(p)@.toks, old(p)@.pos), r is Some),
    decreases old(p)@.left(), 2nat,
)]
fn not_expr(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    if !word(p, 0, "not") {
        return atom(p);
    }
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump_as(K::NOT_KW.raw());
    if not_expr(p).is_none() {
        err(p, EXPECTED_AFTER_NOT);
    }
    p.exit();
    Some(m.complete(p, K::NOT_EXPR.raw()))
}

/// A parenthesis, a quantifier with its `of`, or a name. `and` and `or` are no name.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        offers(final(p)@, old(p)@, g::atom(old(p)@.toks, old(p)@.pos), r is Some),
    decreases old(p)@.left(), 1nat,
)]
fn atom(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    if on(p, 0, K::L_PAREN) {
        paren(p)
    } else if on(p, 0, K::NAME) && !word(p, 0, "and") && !word(p, 0, "or") {
        Some(name(p))
    } else {
        None
    }
}

/// `"(" or_expr ")"`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        offers(final(p)@, old(p)@, g::atom(old(p)@.toks, old(p)@.pos), r is Some),
    decreases old(p)@.left(), 0nat,
)]
fn paren(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if or_expr(p).is_none() {
        err(p, EXPECTED_AFTER_PAREN);
    }
    if on(p, 0, K::R_PAREN) {
        p.bump();
    } else {
        err(p, MISSING_PAREN);
    }
    p.exit();
    Some(m.complete(p, K::PAREN_EXPR.raw()))
}

/// A name, or the quantifier of an `of` expression. Out of line, so that `atom`, on the stack at
/// every level of nesting, keeps a small frame (#4123).
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::NAME),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::name(old(p)@.toks, old(p)@.pos)),
)]
fn name(p: &mut Parser<'_>) -> CompletedMarker {
    // A run of digits reads as a quantifier so that `2 of x` is one error, at the number,
    // and not two operands in a row.
    let number = on(p, 0, K::NAME) && digits(p.nth_text(0));
    if (word(p, 0, "all") || word(p, 0, "any") || number) && word(p, 1, "of") {
        return of_expr(p);
    }
    let m = p.start();
    p.bump();
    m.complete(p, K::NAME_REF.raw())
}

/// `1 of selection*`, `all of them`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::quantifies(old(p)@.toks, old(p)@.pos) && g::word(
            old(p)@.toks,
            old(p)@.pos + 1,
            "of"@,
        ),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::name(old(p)@.toks, old(p)@.pos)),
)]
fn of_expr(p: &mut Parser<'_>) -> CompletedMarker {
    let m = p.start();
    let quantifier = if word(p, 0, "all") {
        K::ALL_KW
    } else if word(p, 0, "any") {
        K::ANY_KW
    } else {
        // pySigma's quantifiers are `1`, `any` and `all`: neither Sigma 2.1.0 nor pySigma has
        // `2 of`, and `01` is not `1`.
        if !word(p, 0, "1") {
            err(p, BAD_QUANTIFIER);
        }
        K::NUMBER
    };
    p.bump_as(quantifier.raw());
    p.bump_as(K::OF_KW.raw());
    if word(p, 0, "them") {
        p.bump_as(K::THEM_KW.raw());
    } else if on(p, 0, K::NAME) {
        p.bump();
    } else {
        err(p, EXPECTED_PATTERN);
    }
    m.complete(p, K::OF_EXPR.raw())
}

// ---- Sigma 1's aggregation -----------------------------------------------------------------

/// Sigma 1's `| count(field) by group > 5` and `| near a and b`, kept so the tree is whole.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::PIPE),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::aggregation(old(p)@.toks, old(p)@.pos)),
        inside(final(p)@, old(p)@),
)]
fn aggregation(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    if word(p, 0, "near") {
        p.bump_as(K::NEAR_KW.raw());
        if or_expr(p).is_none() {
            err(p, EXPECTED_CONDITION);
        }
    } else if word(p, 0, "count")
        || word(p, 0, "min")
        || word(p, 0, "max")
        || word(p, 0, "avg")
        || word(p, 0, "sum")
    {
        p.bump_as(K::AGG_FN.raw());
        arguments(p);
        by(p);
        compared(p);
    } else {
        err(p, EXPECTED_FUNCTION);
    }
    m.complete(p, K::AGGREGATION.raw());
}

/// `("(" name? ")")?`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::arguments(old(p)@.toks, old(p)@.pos)),
        inside(final(p)@, old(p)@),
)]
fn arguments(p: &mut Parser<'_>) {
    if on(p, 0, K::L_PAREN) {
        p.bump();
        skip(p, K::NAME);
        if on(p, 0, K::R_PAREN) {
            p.bump();
        } else {
            err(p, MISSING_PAREN);
        }
    }
}

/// `("by" name)?`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::by(old(p)@.toks, old(p)@.pos)),
        inside(final(p)@, old(p)@),
)]
fn by(p: &mut Parser<'_>) {
    if word(p, 0, "by") {
        p.bump_as(K::BY_KW.raw());
        if on(p, 0, K::NAME) {
            p.bump();
        } else {
            err(p, EXPECTED_FIELD);
        }
    }
}

/// `(compare name)?`: the name is the number it is compared with.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::compared(old(p)@.toks, old(p)@.pos)),
        inside(final(p)@, old(p)@),
)]
fn compared(p: &mut Parser<'_>) {
    if on_any(p, COMPARE) {
        p.bump();
        if on(p, 0, K::NAME) {
            p.bump_as(K::NUMBER.raw());
        } else {
            err(p, EXPECTED_NUMBER);
        }
    }
}

// The contract: what the code above is proved against, with `crate::grammar`. Ghost only, erased
// from a normal build.
verus! {

broadcast use group_follows;

/// No token has the kind that stands for the end.
pub(crate) open spec fn lexed(t: Seq<Tok>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).kind.0 != K::EOF.code()
}

/// What every rule needs, and keeps.
pub(crate) open spec fn ready(p: Parser<'_>) -> bool {
    p.wf() && p@.eof.0 == K::EOF.code() && lexed(p@.toks)
}

/// Whether a condition may hold a token of the kind `k`: its pieces, and the
/// quote marks around it.
pub(crate) open spec fn taken(k: u16) -> bool {
    g::pieces().contains(k) || k == K::QUOTE.code()
}

/// Every token read since `old` is a condition's, also after an error: the
/// lines and the documents below it are left to `parser.rs`.
pub(crate) open spec fn inside(new: Cursor, old: Cursor) -> bool {
    new.cut() || forall|i: int| old.pos <= i < new.pos ==> taken((#[trigger] new.toks[i]).kind.0)
}

/// `new` is what the parser is after reading a rule from `old`, which ends at
/// `end`, and it has consumed a token.
spec fn eats(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& new.reads(old, end)
    &&& inside(new, old)
    &&& old.live() ==> new.left() < old.left()
}

/// `new` is what the parser is after a rule that is asked for an operand at
/// `old`: it `found` one and read it, or none starts there, and nothing is
/// consumed and no error recorded.
spec fn offers(new: Cursor, old: Cursor, end: Option<int>, found: bool) -> bool {
    if found {
        eats(new, old, end)
    } else {
        &&& new.follows(old)
        &&& new.level(old)
        &&& new.left() <= old.left()
        &&& new.cut() || new.pos == old.pos && new.errors == old.errors && end is None
    }
}

} // verus!
