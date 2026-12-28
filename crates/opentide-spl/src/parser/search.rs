//! Search terms: what the base search, `search`, a subsearch and
//! `tstats ... where` share. Adjacent terms are ANDed; `AND` and `OR` sit
//! between two terms and `NOT` before one; the parse is flat, because it only
//! has to accept what Splunk accepts.
//!
//! Proved (docs/internal/proofs.md): each function reads the rule of [`crate::grammar`] its
//! contract names, but for a parse that hits a limit and says so.

use super::{
    Context, SUBSEARCH_WEIGHT_LEVELS, begin, close, eat, end, is, is_known_command, kind, leaf, on,
    pipeline, reserved,
};
#[cfg(verus_keep_ghost)]
use super::{eats, lemma_kinds, ready, tried};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
#[cfg(verus_keep_ghost)]
use crate::grammar::pipeline as gp;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{CompletedMarker, Marker, Parser};
#[cfg(verus_keep_ghost)]
use opentide_parse::{Cursor, group_follows, touching};
use vstd::prelude::*;

verus! {

broadcast use group_follows;

} // verus!

/// Whether a kind is a word that can name a field in a comparison, or be its value.
#[verus_spec(r => ensures r == g::word_kind(kind))]
fn is_word(kind: K) -> bool {
    matches!(
        kind,
        K::IDENT
            | K::NUMBER_TOKEN
            | K::STRING_TOKEN
            | K::GLOB_TOKEN
            | K::FIELD_WORD
            | K::SEARCH_WORD_TOKEN
            | K::CALL_WORD
    )
}

/// Whether a kind is an operator Splunk parses too, with or without a term on either side.
#[verus_spec(r => ensures r == g::loose_kind(kind))]
fn loose(kind: K) -> bool {
    matches!(
        kind,
        K::EQ2 | K::LT_GT | K::EQ_GT | K::EQ_LT | K::BANG_TILDE
    )
}

/// Whether the current token is a word of a search ([`g::search_word`]).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live() && g::search_word(p@.toks, p@.pos),
        p@.cut() || r == g::search_word(p@.toks, p@.pos),
)]
fn at_search_word(p: &Parser<'_>) -> bool {
    is_word(kind(p, 0))
}

/// Whether the current token is a loose operator: Splunk parses one with or without a term on
/// either side.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live() && g::loose(p@.toks, p@.pos),
        p@.cut() || r == g::loose(p@.toks, p@.pos),
)]
fn at_loose(p: &Parser<'_>) -> bool {
    matches!(
        kind(p, 0),
        K::EQ2 | K::LT_GT | K::EQ_GT | K::EQ_LT | K::BANG_TILDE
    )
}

/// Whether the `n`th token ahead compares a field with a value.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
    ensures
        r ==> p@.live() && g::compares(p@.toks, p@.pos + n),
        p@.cut() || r == g::compares(p@.toks, p@.pos + n),
)]
fn compares(p: &Parser<'_>, n: usize) -> bool {
    matches!(kind(p, n), K::EQ | K::NE | K::LT | K::GT | K::LE | K::GE)
}

/// The upper-case boolean operator at the current token, reserved in search: `a AND OR b` is an
/// error, and lower-case `and`, `or` and `not` are plain terms.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r matches Some(op) ==> p@.live() && (op is AND_KW || op is OR_KW || op is NOT_KW),
        p@.cut() || match r {
            Some(op) => if op is NOT_KW {
                g::exactly(p@.toks, p@.pos, "NOT"@)
            } else {
                g::connects(p@.toks, p@.pos) && !g::exactly(p@.toks, p@.pos, "NOT"@)
            },
            None => !g::reserved(p@.toks, p@.pos),
        },
)]
fn boolean(p: &Parser<'_>) -> Option<K> {
    if !on(p, 0, K::IDENT) {
        return None;
    }
    proof! {
        reveal_strlit("AND");
        reveal_strlit("OR");
        reveal_strlit("NOT");
        assert("AND"@[0] == 'A' && "OR"@[0] == 'O' && "NOT"@[0] == 'N');
    }
    let word = p.current_text();
    if word == "AND" {
        Some(K::AND_KW)
    } else if word == "OR" {
        Some(K::OR_KW)
    } else if word == "NOT" {
        Some(K::NOT_KW)
    } else {
        None
    }
}

/// Whether the current token is `IN`, a keyword after a word that can be a field.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::exactly(p@.toks, p@.pos, "IN"@),
)]
fn at_in(p: &Parser<'_>) -> bool {
    on(p, 0, K::IDENT) && p.current_text() == "IN"
}

/// Whether the token after the current one makes the word at it a field ([`g::compared`]).
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::compared(p@.toks, p@.pos + n),
)]
fn compared_at(p: &Parser<'_>, n: usize) -> bool {
    compares(p, n) || loose(kind(p, n)) || (on(p, n, K::IDENT) && p.nth_text(n) == "IN")
}

/// `by` or `groupby`, which ends the `where` of a `tstats` (any case), and is no field: `by=1` is
/// a term.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::by(p@.toks, p@.pos),
)]
#[inline]
fn at_by(p: &Parser<'_>) -> bool {
    if !on(p, 0, K::IDENT) {
        return false;
    }
    let word = p.current_text();
    (is(word, "by") || is(word, "groupby")) && !compared_at(p, 1)
}

/// That `by` where a term or a value should be: `a OR by b`, `a= by b`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::early_by(p@.toks, p@.pos),
)]
fn at_early_by(p: &Parser<'_>) -> bool {
    at_by(p) && !p.touches_previous()
}

/// The node and the keyword of the `TERM(` or `CASE(` at the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r is Some ==> p@.live(),
        p@.cut() || (r is Some) == g::directive(p@.toks, p@.pos),
)]
fn directive(p: &Parser<'_>) -> Option<(K, K)> {
    // The parenthesis first: most words have none, and need no look at their text.
    if !on(p, 1, K::L_PAREN) || !on(p, 0, K::IDENT) || !p.touches(0) {
        return None;
    }
    let word = p.current_text();
    if word == "TERM" {
        Some((K::TERM_CLAUSE, K::TERM_KW))
    } else if word == "CASE" {
        Some((K::CASE_CLAUSE, K::CASE_KW))
    } else {
        None
    }
}

/// Whether the current token starts a search term (a reserved boolean does
/// not).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::starts_term(p@.toks, p@.pos),
)]
fn starts_term(p: &Parser<'_>) -> bool {
    let kind = kind(p, 0);
    starts_term_kind(kind) && !(matches!(kind, K::IDENT) && reserved(p))
}

/// Whether a `kind` starts a term, when it is not a reserved boolean.
#[verus_spec(r =>
    ensures
        r == (g::word_kind(kind) || g::loose_kind(kind) || kind == K::MACRO_TOKEN || kind
            == K::L_PAREN || kind == K::L_BRACKET),
)]
fn starts_term_kind(kind: K) -> bool {
    is_word(kind)
        || matches!(
            kind,
            K::MACRO_TOKEN
                | K::L_PAREN
                | K::L_BRACKET
                | K::EQ2
                | K::LT_GT
                | K::EQ_GT
                | K::EQ_LT
                | K::BANG_TILDE
        )
}

/// Whether more of the stage follows the macro at the current token: a term, a reserved word or a
/// comma. Alone, the macro is the stage.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gp::goes_on(p@.toks, p@.pos),
)]
pub(super) fn goes_on_after_macro(p: &Parser<'_>) -> bool {
    let next = kind(p, 1);
    starts_term_kind(next) || matches!(next, K::COMMA)
}

/// Whether what follows the current word makes it a field, at the head of a stage.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gp::heads_comparison(p@.toks, p@.pos + 1),
)]
pub(super) fn heads_comparison(p: &Parser<'_>) -> bool {
    compares(p, 1)
        || loose(kind(p, 1))
        || (on(p, 1, K::IDENT) && p.nth_text(1) == "IN" && on(p, 2, K::L_PAREN))
}

/// Whether a subsearch body that starts here is search terms, not a command:
/// anything but a bare name or a macro (`[ foo ... ]` runs `foo`; `[ a=1 ]`
/// searches).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gp::bare(p@.toks, p@.pos),
)]
pub(super) fn starts_bare_head(p: &Parser<'_>) -> bool {
    if !on(p, 0, K::IDENT) {
        return starts_term(p) && !on(p, 0, K::MACRO_TOKEN);
    }
    matches!(boolean(p), Some(K::NOT_KW))
        || directive(p).is_some()
        || heads_comparison(p) && !is_known_command(p.current_text())
}

/// `search [expression]`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::search(old(p)@.toks, old(p)@.pos + 1, false, false)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 9nat,
)]
pub(super) fn search_command(p: &mut Parser<'_>) {
    let m = begin(p, K::SEARCH_KW);
    if starts_expression(p) {
        search_expression_plain(p);
    }
    end(p, m, K::SEARCH_COMMAND);
}

/// A macro that stands for a command, and what follows it: what its expansion makes of that, only
/// the macro says, so it is read as terms.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::search(old(p)@.toks, old(p)@.pos, false, false)),
    decreases old(p)@.left(), 8nat,
)]
pub(super) fn macro_stage(p: &mut Parser<'_>) {
    search_expression(p, K::MACRO_STAGE, false, false);
}

/// Terms with no `search` keyword. A query's first stage may start with a
/// bare word (`error`, `tstats count`); a subsearch's may not.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::search(old(p)@.toks, old(p)@.pos, false, false)),
    decreases old(p)@.left(), 8nat,
)]
pub(super) fn bare_search(p: &mut Parser<'_>) {
    search_expression(p, K::BARE_SEARCH, false, false);
}

/// Whether a search expression can start at the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::starts_search(p@.toks, p@.pos),
)]
pub(super) fn starts_expression(p: &Parser<'_>) -> bool {
    starts_term_kind(kind(p, 0))
}

/// A search expression: terms to the end of the stage.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::search(old(p)@.toks, old(p)@.pos, false, false)),
    decreases old(p)@.left(), 8nat,
)]
pub(super) fn search_expression_plain(p: &mut Parser<'_>) {
    search_expression(p, K::SEARCH_EXPRESSION, false, false);
}

/// The `where` of an `inputlookup`, where a comma ends a value. In a subsearch it does not, and
/// `check` says so.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::search(old(p)@.toks, old(p)@.pos, false, true)),
    decreases old(p)@.left(), 8nat,
)]
pub(super) fn search_expression_of_lookup(p: &mut Parser<'_>) {
    search_expression(p, K::SEARCH_EXPRESSION, false, true);
}

/// The `where` of a `tstats`, which stops at `by`; its commas are an `inputlookup`'s.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::search(old(p)@.toks, old(p)@.pos, true, true)),
    decreases old(p)@.left(), 8nat,
)]
pub(super) fn search_expression_before_by(p: &mut Parser<'_>) {
    search_expression(p, K::SEARCH_EXPRESSION, true, true);
}

/// `NOT`s and terms, `AND` and `OR` between them, as the children of one
/// node of `node`; an empty one when no term starts here.
///
/// A comma after a term is a separator that Splunk skips: ESCU's
/// `(a="x" b="y", c="z")` (#4030), `index=a, b=c` (#5106). Outside a group
/// (`free` is false), one that glues a word to a comparison's value is an error ([`glues`]).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::search(old(p)@.toks, old(p)@.pos, stop_by, free)),
    decreases old(p)@.left(), 7nat,
)]
fn search_expression(p: &mut Parser<'_>, node: K, stop_by: bool, free: bool) {
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    if starts_expression(p) {
        let complete = match boolean(p) {
            Some(K::AND_KW | K::OR_KW) => {
                p.err_and_bump("expected a search term before the operator");
                starts_negated(p)
            }
            _ => true,
        };
        if complete {
            terms(p, stop_by, free);
        }
    }
    m.complete(p, node.raw());
}

/// Whether a term starts here, or the `NOT` before one; else that is an error.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        r ==> final(p)@.quiet(old(p)@) && final(p)@.live(),
        !r ==> final(p)@.fails(old(p)@),
        final(p)@.cut() || r == (g::starts_term(old(p)@.toks, old(p)@.pos) || g::exactly(
            old(p)@.toks,
            old(p)@.pos,
            "NOT"@,
        )),
)]
fn starts_negated(p: &mut Parser<'_>) -> bool {
    let found = starts_term(p) || matches!(boolean(p), Some(K::NOT_KW));
    if !found {
        p.error("expected a search term");
    }
    found
}

/// The terms from a first one, or from the `NOT`s before it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::negated(old(p)@.toks, old(p)@.pos, stop_by, free)),
    decreases old(p)@.left(), 6nat,
)]
fn terms(p: &mut Parser<'_>, stop_by: bool, free: bool) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = g::negated(t, p@.pos, stop_by, free);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == g::negated(t, p@.pos, stop_by, free)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            ready(*p),
            p@.reads(begun, whole),
        decreases p@.left(),
    ))]
    loop {
        proof_with! { Ghost(stop_by), Ghost(free) }
        let found = negations(p);
        if !found {
            break;
        }
        let Some(term) = term(p, stop_by) else {
            p.error("expected a search term");
            break;
        };
        commas(
            p,
            free || matches!(term, Term::Other),
            matches!(term, Term::Quoted | Term::Called),
        );
        proof! {
            assert(p@.cut() || p@.errors != begun.errors || whole == g::more_terms(t, p@.pos, stop_by, free));
            assert(p@.cut() || p@.errors == begun.errors || whole is None);
        }
        if !starts_expression(p) || (stop_by && at_by(p)) {
            break;
        }
        if let Some(op @ (K::AND_KW | K::OR_KW)) = boolean(p) {
            boolean_node(p, op);
            if !starts_negated(p) {
                break;
            }
        }
    }
}

/// `NOT`s, and whether a term starts after them, or no `NOT` was there.
#[verus_spec(r =>
    with
        Ghost(stop): Ghost<bool>,
        Ghost(free): Ghost<bool>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        !r ==> final(p)@.fails(old(p)@),
        final(p)@.cut() || if r {
            &&& final(p)@.errors == old(p)@.errors
            &&& !g::exactly(final(p)@.toks, final(p)@.pos, "NOT"@)
            &&& g::negated(old(p)@.toks, old(p)@.pos, stop, free) == g::negated(
                old(p)@.toks,
                final(p)@.pos,
                stop,
                free,
            )
        } else {
            g::negated(old(p)@.toks, old(p)@.pos, stop, free) is None
        },
)]
fn negations(p: &mut Parser<'_>) -> bool {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = g::negated(t, p@.pos, stop, free);
    }
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == g::negated(t, begun.pos, stop, free),
            p@.follows(begun),
            p@.level(begun),
            p@.cut() || p@.errors == begun.errors,
            p@.cut() || if !any || g::starts_term(t, p@.pos) || g::exactly(t, p@.pos, "NOT"@) {
                whole == g::negated(t, p@.pos, stop, free)
            } else {
                whole is None
            },
        ensures
            p@.cut() || !g::exactly(t, p@.pos, "NOT"@),
        decreases p@.left(),
    ))]
    while matches!(boolean(p), Some(K::NOT_KW)) {
        boolean_node(p, K::NOT_KW);
        any = true;
    }
    if any && !starts_term(p) {
        p.error("expected a search term after `NOT`");
        return false;
    }
    true
}

/// The commas after a term.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::commas(old(p)@.toks, old(p)@.pos, free, apart)),
)]
fn commas(p: &mut Parser<'_>, free: bool, apart: bool) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = g::commas(t, p@.pos, free, apart);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == g::commas(t, begun.pos, free, apart),
            p@.follows(begun),
            p@.level(begun),
            p@.cut() || if p@.errors == begun.errors {
                whole == g::commas(t, p@.pos, free, apart)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || !g::on(t, p@.pos, K::COMMA),
        decreases p@.left(),
    ))]
    while on(p, 0, K::COMMA) {
        let glued = !free && glues(p) && !(apart && compared_at(p, 2));
        p.bump();
        if glued {
            p.error_with_advice(
                "a comma makes no list (write `field IN (a, b)`): expected a space",
            );
        }
    }
}

/// Whether the comma at the current token glues a word to the token before it. After a comparison
/// that is an error: Splunk refuses `a=x,b=y`, and reads `a=x,b` as `a=x` and the word `b`, or, when
/// it is the whole search, as `a="x,b"`. Its author meant a list, also in `a="x",b`; `a="x",b=y` is
/// two comparisons (`apart`). Between two words (`error,fatal`)
/// the comma is a separator like any other (#5116).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::glues(p@.toks, p@.pos),
)]
fn glues(p: &Parser<'_>) -> bool {
    if !p.touches_previous() || !p.touches(0) {
        return false;
    }
    match kind(p, 1) {
        K::IDENT => {
            let word = p.nth_text(1);
            !(word == "AND" || word == "OR" || word == "NOT")
        }
        K::NUMBER_TOKEN | K::GLOB_TOKEN | K::FIELD_WORD | K::SEARCH_WORD_TOKEN | K::CALL_WORD => {
            true
        }
        _ => false,
    }
}

#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@.steps(old(p)@))]
fn boolean_node(p: &mut Parser<'_>, kind: K) {
    leaf(p, K::SEARCH_BOOLEAN, kind);
}

/// What [`term`] read.
#[verus_verify]
#[derive(Clone, Copy)]
enum Term {
    /// `field=value`, or another operator and one value: a comma that touches it makes a list.
    Comparison,
    /// The same with a string as the value, which ends before a comma.
    Quoted,
    /// The same with a value that ends in empty parentheses, `f()`, and so does too.
    Called,
    /// Anything else, `field=TERM(a)` and `field=[search b]` too.
    Other,
}

verus! {

/// Whether `term` says of the term from `i` to `e` what a comma at `e` depends on.
spec fn told(term: Term, t: Seq<super::Tok>, i: int, e: int) -> bool {
    g::on(t, e, K::COMMA) ==> {
        &&& (term is Other) == !g::listing(t, i)
        &&& !(term is Other) ==> (term is Comparison) == !g::apart(t, i)
    }
}

} // verus!
/// One search term; `None` when the current token starts none.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r is Some, g::term(old(p)@.toks, old(p)@.pos, stop_by)),
        r is Some ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || (r matches Some(term) ==> told(
            term,
            old(p)@.toks,
            old(p)@.pos,
            final(p)@.pos,
        )),
    decreases old(p)@.left(), 5nat,
)]
fn term(p: &mut Parser<'_>, stop_by: bool) -> Option<Term> {
    if stop_by && at_early_by(p) {
        return None;
    }
    match kind(p, 0) {
        K::L_PAREN => group(p, stop_by),
        K::L_BRACKET => {
            subsearch(p);
        }
        K::MACRO_TOKEN => macro_call(p),
        kind if is_word(kind) => return Some(word_term(p, stop_by)),
        _ => {
            if !at_loose(p) {
                return None;
            }
            // A comparison with no field: `==1`.
            let m = p.start();
            p.bump();
            optional_value(p, stop_by);
            m.complete(p, K::FIELD_VALUE.raw());
        }
    }
    Some(Term::Other)
}

/// The term a word starts: a directive, a comparison, an `IN`, or the word.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::search_word(old(p)@.toks, old(p)@.pos),
        old(p)@.cut() || !(stop_by && g::early_by(old(p)@.toks, old(p)@.pos)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::term(old(p)@.toks, old(p)@.pos, stop_by)),
        final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || told(
            r,
            old(p)@.toks,
            old(p)@.pos,
            final(p)@.pos,
        ),
    decreases old(p)@.left(), 4nat,
)]
fn word_term(p: &mut Parser<'_>, stop_by: bool) -> Term {
    if let Some((node, keyword)) = directive(p) {
        directive_clause(p, node, keyword);
        return Term::Other;
    }
    if at_in(p) {
        p.error_with_advice("expected a field");
        word(p);
        return Term::Other;
    }
    let (field, called) = word(p);
    after_field(p, field, stop_by, called)
}

/// A name, number, string, wildcard, macro or other word, as its node, and whether it ends in empty
/// parentheses.
///
/// `*GetCurrent()*`: Splunk reads the empty parentheses glued to a word as part of it, and the word
/// glued after them (ESCU's `Processes.process=*GetCurrent()*`, #4030). The lexer cuts the word at
/// the `(`, but for a plain `x()`, a call word; a `(` that holds something (`*x(y*`) is still a
/// group, and still unbalanced.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left() && eats(
            final(p)@,
            old(p)@,
            Some(
                if g::on(old(p)@.toks, old(p)@.pos, K::MACRO_TOKEN) {
                    old(p)@.pos + 1
                } else {
                    g::word_end(old(p)@.toks, old(p)@.pos)
                },
            ),
        ),
        final(p)@.cut() || !(g::search_word(old(p)@.toks, old(p)@.pos) || g::on(
            old(p)@.toks,
            old(p)@.pos,
            K::MACRO_TOKEN,
        )) || r.1 == g::called(old(p)@.toks, old(p)@.pos),
)]
fn word(p: &mut Parser<'_>) -> (CompletedMarker, bool) {
    let kind = kind(p, 0);
    let empty = on(p, 1, K::L_PAREN) && on(p, 2, K::R_PAREN) && p.touches(0) && p.touches(1);
    let node = match kind {
        K::MACRO_TOKEN => K::MACRO_CALL,
        K::GLOB_TOKEN => K::GLOB,
        _ if empty => K::SEARCH_WORD,
        K::IDENT => K::IDENTIFIER,
        K::NUMBER_TOKEN => K::NUMBER,
        K::STRING_TOKEN => K::STR,
        _ => K::SEARCH_WORD,
    };
    let m = p.start();
    let called = if empty && !matches!(kind, K::MACRO_TOKEN) {
        glued(p)
    } else {
        p.bump();
        matches!(kind, K::CALL_WORD)
    };
    (m.complete(p, node.raw()), called)
}

/// A word's token and what is glued to it; whether that ends in empty parentheses.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
        old(p)@.live() ==> final(p)@.reads(
            old(p)@,
            Some(g::word_end(old(p)@.toks, old(p)@.pos)),
        ),
        final(p)@.cut() || !g::search_word(old(p)@.toks, old(p)@.pos) || r == g::called(
            old(p)@.toks,
            old(p)@.pos,
        ),
)]
fn glued(p: &mut Parser<'_>) -> bool {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
    }
    let mut glued = p.touches(0);
    let mut called = on(p, 0, K::CALL_WORD);
    p.bump();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            p@.follows(begun),
            p@.level(begun),
            begun.live() ==> p@.left() < begun.left(),
            p@.cut() || p@.errors == begun.errors,
            p@.cut() || !begun.live() || begun.pos < p@.pos && glued == touching(t, p@.pos - 1)
                && g::word_end(t, begun.pos) == g::glued_end(t, p@.pos),
            p@.cut() || !g::search_word(t, begun.pos) || called == (g::on(t, p@.pos - 1, K::CALL_WORD)
                || g::on(t, p@.pos - 1, K::R_PAREN)),
        ensures
            p@.cut() || !begun.live() || g::glued_end(t, p@.pos) == p@.pos,
        decreases p@.left(),
    ))]
    while glued && on(p, 0, K::L_PAREN) && on(p, 1, K::R_PAREN) && p.touches(0) {
        glued = p.touches(1);
        called = true;
        p.bump();
        p.bump();
        if glued
            && matches!(
                kind(p, 0),
                K::GLOB_TOKEN | K::IDENT | K::FIELD_WORD | K::SEARCH_WORD_TOKEN | K::NUMBER_TOKEN
            )
        {
            glued = p.touches(0);
            called = false;
            p.bump();
        }
    }
    called
}

/// After a word that can be a field: a comparison, `IN (...)`, or nothing (the word is a term).
/// Splunk takes no word that is `called`, `f()=1`, but before a loose operator.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::after_field(old(p)@.toks, old(p)@.pos, stop_by, called)),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || !g::on(
            old(p)@.toks,
            final(p)@.pos,
            K::COMMA,
        ) || if compares_here(old(p)@) {
            valued(r, old(p)@.toks, old(p)@.pos + 1)
        } else {
            r is Other
        },
    decreases old(p)@.left(), 4nat,
)]
fn after_field(p: &mut Parser<'_>, field: CompletedMarker, stop_by: bool, called: bool) -> Term {
    if called && !at_loose(p) && compared_at(p, 0) {
        p.error("a word that ends in `()` is no field: expected a name");
    }
    if compares(p, 0) {
        let m = compared(p, field, kind(p, 0));
        let read = comparison_value(p, stop_by);
        end(p, m, K::FIELD_VALUE);
        return read;
    }
    if at_loose(p) {
        let m = compared(p, field, kind(p, 0));
        let read = optional_value(p, stop_by);
        end(p, m, K::FIELD_VALUE);
        return read;
    }
    if at_in(p) {
        // After a word that can be a field, `IN` is a keyword: it wants its list.
        let m = compared(p, field, K::IN_KW);
        if on(p, 0, K::L_PAREN) {
            value_list_with(p, true);
        } else if on(p, 0, K::MACRO_TOKEN) {
            // A macro that expands to the list: ESCU's
            // `dest_ip IN `non_public_ip_blocks``.
            macro_call(p);
        } else {
            p.error("expected `(` after `IN`");
        }
        end(p, m, K::IN_CLAUSE);
    }
    Term::Other
}

/// The word that is compared, as a `FIELD_REF`, the node of the comparison opened before it, and
/// the operator, which is read as `kind`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.steps(old(p)@),
)]
fn compared(p: &mut Parser<'_>, field: CompletedMarker, kind: K) -> Marker {
    let field = field.precede(p);
    let m = field.complete(p, K::FIELD_REF.raw()).precede(p);
    p.bump_as(kind.raw());
    m
}

verus! {

/// Whether the value at `i` ends by itself, whatever touches it.
spec fn closes(t: Seq<super::Tok>, i: int) -> bool {
    g::directive(t, i) || g::on(t, i, K::L_BRACKET)
}

/// Whether what a value was read as is what the tokens at `i` say.
spec fn valued(read: Term, t: Seq<super::Tok>, i: int) -> bool {
    &&& (read is Other) == closes(t, i)
    &&& !(read is Other) ==> (read is Called) == g::called(t, i)
    &&& read is Quoted ==> g::on(t, i, K::STRING_TOKEN)
    &&& read is Comparison ==> !g::on(t, i, K::STRING_TOKEN)
}

/// Whether a comparison starts where the parser is.
spec fn compares_here(at: super::Cursor) -> bool {
    g::compares(at.toks, at.pos) || g::loose(at.toks, at.pos)
}

} // verus!
/// The value of a comparison. Splunk takes one, and refuses `a=(b)` and `a=("b", "c")`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(
            old(p)@,
            if g::starts_value(old(p)@.toks, old(p)@.pos) && !(stop_by && g::early_by(
                old(p)@.toks,
                old(p)@.pos,
            )) {
                g::value(old(p)@.toks, old(p)@.pos)
            } else {
                None
            },
        ),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || !g::on(
            old(p)@.toks,
            final(p)@.pos,
            K::COMMA,
        ) || valued(r, old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 5nat,
)]
fn comparison_value(p: &mut Parser<'_>, stop_by: bool) -> Term {
    if starts_value(p) && !(stop_by && at_early_by(p)) {
        return value_node(p);
    }
    if on(p, 0, K::L_PAREN) {
        p.error_with_advice("a comparison takes one value, not a list: write `field IN (a, b)`");
        let m = p.start();
        skipped(p);
        m.complete(p, K::FIELD_VALUE_RHS.raw());
    } else {
        p.error("missing the value of the comparison");
    }
    Term::Comparison
}

/// What stands in parentheses where nothing may, to its `)` or the end of the stage: the error is
/// said already.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
    decreases old(p)@.left(), 1nat,
)]
fn skipped(p: &mut Parser<'_>) {
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    let mut open = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            p@.follows(begun),
            p@.level(begun),
        decreases p@.left(),
    ))]
    while !p.at_eof() {
        match kind(p, 0) {
            K::PIPE | K::R_BRACKET => break,
            K::L_BRACKET => {
                subsearch(p);
                continue;
            }
            K::L_PAREN => open = open.saturating_add(1),
            K::R_PAREN => open = open.saturating_sub(1),
            _ => {}
        }
        p.bump();
        if open == 0 {
            break;
        }
    }
    m.complete(p, K::VALUE_LIST.raw());
}

/// A loose comparison's value, if there is one: the `by` that ends a tstats where is none.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::optional_value(old(p)@.toks, old(p)@.pos, stop_by)),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || !g::on(
            old(p)@.toks,
            final(p)@.pos,
            K::COMMA,
        ) || valued(r, old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 5nat,
)]
fn optional_value(p: &mut Parser<'_>, stop_by: bool) -> Term {
    if starts_value(p) && !(stop_by && at_early_by(p)) {
        value_node(p)
    } else {
        Term::Comparison
    }
}

/// Whether a value starts at the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::starts_value(p@.toks, p@.pos),
)]
fn starts_value(p: &Parser<'_>) -> bool {
    match kind(p, 0) {
        K::IDENT => !reserved(p) && !at_in(p),
        K::MACRO_TOKEN | K::L_BRACKET => true,
        kind => is_word(kind),
    }
}

/// The value of a comparison, in the node that tells it from the field.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::starts_value(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::value(old(p)@.toks, old(p)@.pos)),
        final(p)@.cut() || valued(r, old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 4nat,
)]
fn value_node(p: &mut Parser<'_>) -> Term {
    let found = directive(p);
    let m = p.start();
    let read = value(p, found);
    m.complete(p, K::FIELD_VALUE_RHS.raw());
    read
}

/// A value: the directive `found` at the current token, a subsearch, a macro or a word.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.live() && g::starts_value(old(p)@.toks, old(p)@.pos) && (found is Some)
            == g::directive(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || eats(final(p)@, old(p)@, g::value(old(p)@.toks, old(p)@.pos)),
        final(p)@.cut() || valued(r, old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 3nat,
)]
fn value(p: &mut Parser<'_>, found: Option<(K, K)>) -> Term {
    if let Some((node, keyword)) = found {
        directive_clause(p, node, keyword);
        return Term::Other;
    }
    if on(p, 0, K::L_BRACKET) {
        subsearch(p);
        return Term::Other;
    }
    let string = on(p, 0, K::STRING_TOKEN);
    let (_, called) = word(p);
    if called {
        Term::Called
    } else if string {
        Term::Quoted
    } else {
        Term::Comparison
    }
}

/// An option's list of values: `( a, "b" c )`, one comma at most between two.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        old(p)@.live() && g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN) ==> eats(
            final(p)@,
            old(p)@,
            g::value_list(old(p)@.toks, old(p)@.pos, false),
        ),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 7nat,
)]
pub(super) fn value_list(p: &mut Parser<'_>) {
    value_list_with(p, false);
}

/// `( a, "b" c )`: one or more values, one comma at most between two. A search's `IN` list
/// (`search`) may start with a comma and end in one: Splunk's search reads `x IN ("a*", "b*", )` and
/// `x IN (, "a*", "b*")` (ESCU's osquery and certify searches, #4030). `where` and `eval` read
/// neither.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        old(p)@.live() && g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN) ==> eats(
            final(p)@,
            old(p)@,
            g::value_list(old(p)@.toks, old(p)@.pos, search),
        ),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 6nat,
)]
fn value_list_with(p: &mut Parser<'_>, search: bool) {
    let m = p.start();
    p.bump();
    // `IN (, "a")`: the one comma before the first value.
    if search {
        eat(p, K::COMMA);
    }
    listed(p, search);
    m.complete(p, K::VALUE_LIST.raw());
}

/// One value of a list, when one is here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, g::listed_value(old(p)@.toks, old(p)@.pos, search)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == (g::starts_value(old(p)@.toks, old(p)@.pos) && (search
            || !g::directive(old(p)@.toks, old(p)@.pos) && !g::on(
            old(p)@.toks,
            old(p)@.pos,
            K::L_BRACKET,
        ))),
    decreases old(p)@.left(), 4nat,
)]
fn listed_value(p: &mut Parser<'_>, search: bool) -> bool {
    let found = directive(p);
    if starts_value(p) && (search || found.is_none() && !on(p, 0, K::L_BRACKET)) {
        let read = value(p, found);
        if search && matches!(read, Term::Called) {
            p.error("a list takes no word that ends in `()`: quote it");
        }
        true
    } else {
        false
    }
}

/// The values of a list, and its `)`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::listed(old(p)@.toks, old(p)@.pos, search)),
    decreases old(p)@.left(), 5nat,
)]
fn listed(p: &mut Parser<'_>, search: bool) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = g::listed(t, p@.pos, search);
    }
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == g::listed(t, begun.pos, search),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors != begun.errors {
                p@.errors.len() > begun.errors.len() && whole is None
            } else if any {
                whole == g::more_listed(t, p@.pos, search)
            } else {
                whole == g::listed(t, p@.pos, search)
            },
        ensures
            p@.cut() || if p@.errors != begun.errors {
                p@.errors.len() > begun.errors.len() && whole is None
            } else if any {
                whole == g::then(t, Some(p@.pos), K::R_PAREN)
            } else {
                whole is None
            },
        decreases p@.left(),
    ))]
    loop {
        let comma = any && eat(p, K::COMMA);
        if listed_value(p, search) {
            any = true;
        } else {
            if comma && !(search && on(p, 0, K::R_PAREN)) {
                p.error("expected a value after the comma");
            }
            break;
        }
    }
    if !any {
        p.error("expected a value");
    }
    close(p, K::R_PAREN, "missing `)`");
}

/// The value of `transaction`'s `startswith=` or `endswith=`, a search
/// filter: `(EventCode=4781)`, `event="post_request"`. `false` when it is
/// neither, and the value is an option's (`"text"`, `eval(...)`).
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, g::filter(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == (g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN) || g::filters(
            old(p)@.toks,
            old(p)@.pos,
        )),
    decreases old(p)@.left(), 5nat,
)]
pub(super) fn filter_value(p: &mut Parser<'_>) -> bool {
    if on(p, 0, K::L_PAREN) {
        group(p, false);
        true
    } else if at_search_word(p) && !on(p, 0, K::STRING_TOKEN) && compares(p, 1) {
        let (field, called) = word(p);
        after_field(p, field, false, called);
        true
    } else {
        false
    }
}

/// `( terms )`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::group(old(p)@.toks, old(p)@.pos, stop_by)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 4nat,
)]
fn group(p: &mut Parser<'_>, stop_by: bool) {
    if !p.enter() {
        return;
    }
    let m = p.start();
    p.bump();
    if starts_expression(p) {
        search_expression(p, K::SEARCH_EXPRESSION, stop_by, true);
    } else {
        p.error("expected a search term");
    }
    close(p, K::R_PAREN, "missing `)`");
    m.complete(p, K::SEARCH_GROUP.raw());
    p.exit();
}

/// Enters the levels of `max_depth` a subsearch costs: a level of it is
/// a pipeline, a stage, a command and a term, a few KB of stack in a debug
/// build, so a 1 MB stack holds fewer of them than of groups. `false` when a limit is hit.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        r ==> final(p)@.pos == old(p)@.pos && final(p)@.kept(old(p)@) && final(p)@.depth
            == old(p)@.depth + SUBSEARCH_WEIGHT_LEVELS,
        !r ==> final(p)@.cut() && final(p)@.left() < old(p)@.left(),
)]
fn enter_subsearch(p: &mut Parser<'_>) -> bool {
    let mut entered = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            old(p)@.live(),
            p@.follows(old(p)@),
            p@.pos == old(p)@.pos,
            p@.kept(old(p)@),
            0 <= entered <= SUBSEARCH_WEIGHT_LEVELS,
            p@.depth == old(p)@.depth + entered,
        decreases SUBSEARCH_WEIGHT_LEVELS - entered,
    ))]
    while entered < SUBSEARCH_WEIGHT_LEVELS {
        if !p.enter() {
            leave(p, entered);
            return false;
        }
        entered += 1;
    }
    true
}

/// Leaves as many `levels`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.quiet(Cursor { depth: final(p)@.depth, ..old(p)@ }),
        old(p)@.depth >= levels ==> final(p)@.depth == old(p)@.depth - levels,
)]
fn leave(p: &mut Parser<'_>, levels: u32) {
    let mut left = levels;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            left <= levels,
            p@ == (Cursor { depth: p@.depth, ..old(p)@ }),
            old(p)@.depth >= levels ==> p@.depth == old(p)@.depth - (levels - left),
        decreases left,
    ))]
    while left > 0 {
        p.exit();
        left -= 1;
    }
}

/// `[ pipeline ]`; `None` when a limit is hit.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::L_BRACKET),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r is Some, g::subsearch(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
        r is None ==> final(p)@.cut(),
    decreases old(p)@.left(), 0nat,
)]
pub(super) fn subsearch(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    if !enter_subsearch(p) {
        return None;
    }
    let m = begin(p, K::L_BRACKET);
    pipeline(p, Context::Subsearch);
    close(p, K::R_BRACKET, "missing `]`");
    let done = end(p, m, K::SUBSEARCH);
    leave(p, SUBSEARCH_WEIGHT_LEVELS);
    Some(done)
}

/// `TERM(` or `CASE(`, what is in it, and its `)`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.live() && g::directive(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || eats(final(p)@, old(p)@, g::text(old(p)@.toks, old(p)@.pos + 2)),
    decreases old(p)@.left(), 2nat,
)]
fn directive_clause(p: &mut Parser<'_>, node: K, keyword: K) {
    let m = p.start();
    p.bump_as(keyword.raw());
    p.bump();
    directive_text(p);
    m.complete(p, node.raw());
}

/// What is in a directive, to its first `)`, and the `)`. Splunk accepts one that is left open
/// (`TERM(EventID=4688` before a pipe), and expands a macro before it reads the directive.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::text(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
pub(super) fn directive_text(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = g::text(t, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == g::text(t, begun.pos),
            p@.follows(begun),
            p@.level(begun),
            p@.cut() || if p@.errors == begun.errors {
                whole == g::text(t, p@.pos)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || p@.errors != begun.errors || whole == if g::on(t, p@.pos, K::R_PAREN) {
                Some(p@.pos + 1)
            } else {
                Some(p@.pos)
            },
        decreases p@.left(),
    ))]
    loop {
        match kind(p, 0) {
            K::TERM_TEXT_TOKEN | K::L_PAREN => text_run(p),
            K::MACRO_TOKEN => macro_call(p),
            K::L_BRACKET => {
                subsearch(p);
            }
            _ => break,
        }
    }
    eat(p, K::R_PAREN);
}

/// The texts of a directive up to a macro or a subsearch, as one node.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::TERM_TEXT_TOKEN) || g::on(
            old(p)@.toks,
            old(p)@.pos,
            K::L_PAREN,
        ),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || final(p)@.errors == old(p)@.errors && g::text(
            old(p)@.toks,
            old(p)@.pos,
        ) == g::text(old(p)@.toks, final(p)@.pos),
)]
fn text_run(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
    }
    let m = p.start();
    p.bump();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            p@.follows(begun),
            p@.level(begun),
            p@.left() < begun.left(),
            p@.cut() || p@.errors == begun.errors && g::text(t, begun.pos) == g::text(t, p@.pos),
        decreases p@.left(),
    ))]
    while matches!(kind(p, 0), K::TERM_TEXT_TOKEN | K::L_PAREN) {
        p.bump();
    }
    m.complete(p, K::TERM_TEXT.raw());
}

#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@.steps(old(p)@))]
pub(super) fn macro_call(p: &mut Parser<'_>) {
    leaf(p, K::MACRO_CALL, K::MACRO_TOKEN);
}

#[cfg(test)]
mod tests {
    use super::super::tests::render;

    #[test]
    fn a_directive_takes_a_macro_alone() {
        for directive in ["TERM", "CASE", "PREFIX"] {
            let out = render(&format!("search {directive}(`ip(1)`) a"));
            assert!(out.ends_with("--\n"), "{out}");
            assert_eq!(out.matches("MACRO_CALL@").count(), 1, "{out}");
        }
    }

    #[test]
    fn terms_booleans_and_groups() {
        let out = render("search a AND (b OR c) NOT d");
        assert!(out.ends_with("--\n"), "{out}");
        assert_eq!(out.matches("SEARCH_BOOLEAN@").count(), 3, "{out}");
        assert_eq!(out.matches("SEARCH_GROUP@").count(), 1, "{out}");
    }

    #[test]
    fn comparisons_in_and_directives() {
        let out = render(r#"app IN ("a", "b") TERM(x=y) a==b c>=1 CASE(Ab"#);
        assert!(out.ends_with("--\n"), "{out}");
        for node in [
            "IN_CLAUSE",
            "VALUE_LIST",
            "TERM_CLAUSE",
            "TERM_TEXT",
            "CASE_CLAUSE",
        ] {
            assert!(out.contains(node), "{node} in {out}");
        }
        assert_eq!(out.matches("FIELD_VALUE@").count(), 2, "{out}");
    }

    #[test]
    fn in_takes_a_macro_that_expands_to_the_list() {
        // ESCU: `NOT (All_Traffic.dest_ip IN `non_public_ip_blocks`)`.
        let out = render("x=1 NOT (dest_ip IN `non_public_ip_blocks` OR dest IN `m`)");
        assert!(out.ends_with("--\n"), "{out}");
        assert_eq!(out.matches("IN_CLAUSE@").count(), 2, "{out}");
        assert_eq!(out.matches("MACRO_CALL@").count(), 2, "{out}");
        assert!(render("x IN y").contains("expected `(` after `IN`"));
    }

    #[test]
    fn a_subsearch_runs_a_leading_word_as_a_command() {
        let out = render("a [ foo b | c ] [ x=1 ]");
        assert_eq!(out.matches("UNKNOWN_COMMAND@").count(), 2, "{out}");
        assert_eq!(out.matches("BARE_SEARCH@").count(), 2, "{out}");
    }

    /// A command the grammar knows runs in a subsearch even where its word could be a field:
    /// `[ head=5 ]` is `head`, not the term `head=5`; an unknown word before `=` is a field.
    #[test]
    fn a_known_command_before_a_comparison_in_a_subsearch_is_the_command() {
        let out = render("a [ head=5 ]");
        assert_eq!(out.matches("BARE_SEARCH@").count(), 1, "{out}");
        assert_eq!(out.matches("FIELD_VALUE@").count(), 0, "{out}");
        let out = render("a [ hed=5 ]");
        assert_eq!(out.matches("BARE_SEARCH@").count(), 2, "{out}");
        assert_eq!(out.matches("FIELD_VALUE@").count(), 1, "{out}");
    }

    /// The word after `*x()` is the term's only when glued to the `)`: after a space it is a
    /// term of its own.
    #[test]
    fn only_a_word_glued_after_empty_parentheses_is_the_terms() {
        let glued = render("a=*x()y b");
        let apart = render("a=*x() y");
        assert!(glued.ends_with("--\n"), "{glued}");
        assert!(apart.ends_with("--\n"), "{apart}");
        assert!(glued.contains("GLOB@2..7"), "{glued}");
        assert!(glued.contains("IDENT@8..9 \"b\""), "{glued}");
        assert!(apart.contains("GLOB@2..6"), "{apart}");
        assert!(apart.contains("IDENTIFIER@7..8"), "{apart}");
    }

    #[test]
    fn a_missing_close_is_one_error() {
        let out = render("a (b");
        assert!(out.contains("missing `)`"), "{out}");
    }
}
