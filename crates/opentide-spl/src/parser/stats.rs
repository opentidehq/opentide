//! The stats family (`stats`, `chart`, `geostats`, ...) and `tstats`: options,
//! aggregates (each with an optional `as` alias, separated by spaces or
//! commas), then `over` and `by` clauses that may carry options. Which option
//! a command takes is the analysis's business (`command-options.toml`); the
//! grammar accepts any `name=value`.

use super::expr;
use super::search;
use super::{begin, close, eat, end, is, kind, leaf, on, reserved};
#[cfg(verus_keep_ghost)]
use super::{eats, lemma_kinds, ready, tried};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
#[cfg(verus_keep_ghost)]
use crate::grammar::pipeline as gp;
#[cfg(verus_keep_ghost)]
use crate::grammar::stats as gs;
#[cfg(verus_keep_ghost)]
use crate::grammar::words as w;
#[cfg(verus_keep_ghost)]
use crate::parser::expr::OR;
use crate::syntax::SyntaxKind as K;
#[cfg(verus_keep_ghost)]
use opentide_parse::Cursor;
use opentide_parse::{CompletedMarker, Parser};
#[cfg(verus_keep_ghost)]
use opentide_parse::{Tok, group_follows};
use vstd::prelude::*;

verus! {

broadcast use group_follows;

} // verus!

/// Whether the current token is the word `word` (any case), the way the
/// grammar's `kw()` tokens read.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == w::keyword(p@.toks, p@.pos, word@),
)]
pub(super) fn kw(p: &Parser<'_>, word: &str) -> bool {
    (on(p, 0, K::IDENT) || on(p, 0, K::FIELD_WORD)) && is(p.current_text(), word)
}

/// Whether the clause of `tstats` starts here: `by`, or `groupby`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gs::tstats_grouping(p@.toks, p@.pos),
)]
#[inline]
fn at_tstats_grouping(p: &Parser<'_>) -> bool {
    if !(on(p, 0, K::IDENT) || on(p, 0, K::FIELD_WORD)) {
        return false;
    }
    let word = p.current_text();
    is(word, "by") || is(word, "groupby")
}

/// Whether the stage ends here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        !r ==> p@.live(),
        p@.cut() || r == w::stage_end(p@.toks, p@.pos),
)]
pub(super) fn at_stage_end(p: &Parser<'_>) -> bool {
    proof! { reveal(super::lexed); }
    p.at_eof() || on(p, 0, K::PIPE) || on(p, 0, K::R_BRACKET) || on(p, 0, K::R_PAREN)
}

/// A name that is no number: a name, a field word (`a-b`, `{}.Id`), or any
/// other word. Splunk takes every word of a command's arguments for a field
/// name, whatever its characters (`größe`, `a\b`, `-time`, #5043).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == w::name(p@.toks, p@.pos),
)]
pub(super) fn at_name(p: &Parser<'_>) -> bool {
    (on(p, 0, K::IDENT) || on(p, 0, K::FIELD_WORD) || on(p, 0, K::SEARCH_WORD_TOKEN))
        && !reserved(p)
}

/// A plain name (`identifier` in the grammar): no field word, no number.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == w::identifier(p@.toks, p@.pos),
)]
fn at_ident(p: &Parser<'_>) -> bool {
    on(p, 0, K::IDENT) && !reserved(p)
}

/// A field name, which Splunk lets start with a digit (`0=f`, `sort 0 a`).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == w::field(p@.toks, p@.pos),
)]
pub(super) fn at_field(p: &Parser<'_>) -> bool {
    at_name(p) || on(p, 0, K::NUMBER_TOKEN)
}

#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == w::option(p@.toks, p@.pos),
)]
pub(super) fn at_option(p: &Parser<'_>) -> bool {
    // The `=` first: most words have none after them.
    on(p, 1, K::EQ) && at_field(p)
}

/// `"Display Name"`: a field name in double quotes. In single quotes a name with a space is two
/// words to a command's arguments (`'Display` and `Name'`), so such a string is none.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == w::quoted_name(p@.toks, p@.pos),
)]
pub(super) fn at_quoted_name(p: &Parser<'_>) -> bool {
    if !on(p, 0, K::STRING_TOKEN) {
        return false;
    }
    let text = p.current_text();
    !text.is_empty() && text.get_char(0) == '"'
}

/// The name before an option's `=`: a word, or a field in quotes.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, Some(w::option_name_end(old(p)@.toks, old(p)@.pos))),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
pub(super) fn option_name(p: &mut Parser<'_>) {
    if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        name_leaf(p);
    }
}

/// An option in a stats command, where `by`, `over`, `from` and `where` are
/// keywords: `by=1` is not an option.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gs::stats_option_at(p@.toks, p@.pos),
)]
fn at_stats_option(p: &Parser<'_>) -> bool {
    at_option(p) && !(kw(p, "by") || kw(p, "over") || kw(p, "from") || kw(p, "where"))
}

/// Whether a call starts here: a name and `(`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == w::call(p@.toks, p@.pos),
)]
pub(super) fn at_call(p: &Parser<'_>) -> bool {
    on(p, 0, K::IDENT) && on(p, 1, K::L_PAREN)
}

/// The keyword `PREFIX`, which wants its `(`. In another case it is the
/// keyword only in `tstats` and with one, where the lexer reads what it holds
/// as raw text: `by prefix` groups by a field, and `stats` has no `prefix`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gs::prefix_at(p@.toks, p@.pos),
        !p@.cut() && r ==> w::field(p@.toks, p@.pos),
)]
#[inline]
fn at_prefix(p: &Parser<'_>) -> bool {
    if !on(p, 0, K::IDENT) {
        return false;
    }
    let word = p.current_text();
    proof! {
        reveal(g::spells);
        if gs::prefix_at(p@.toks, p@.pos) {
            gs::lemma_prefix_is_a_field(p@.toks, p@.pos);
        }
    }
    // The length first, which rules out most names. In another case it wants its `(` and its text.
    is(word, "PREFIX")
        && (word == "PREFIX" || (on(p, 1, K::L_PAREN) && on(p, 2, K::TERM_TEXT_TOKEN)))
}

/// Every comma here.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(w::comma_run(old(p)@.toks, old(p)@.pos))),
)]
pub(super) fn commas(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            p@.follows(begun),
            p@.level(begun),
            p@.cut() || p@.errors == begun.errors && w::comma_run(t, p@.pos) == w::comma_run(
                t,
                begun.pos,
            ),
        ensures
            p@.cut() || !g::on(t, p@.pos, K::COMMA),
        decreases p@.left(),
    ))]
    while eat(p, K::COMMA) {}
}

/// The commas of a list that may also start with one. Before its first item (`any` is false) a
/// comma is valid, but not worth naming in an error's expected set, so a miss is not recorded.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(w::comma_run(old(p)@.toks, old(p)@.pos))),
)]
pub(super) fn list_commas(p: &mut Parser<'_>, any: bool) {
    if any {
        commas(p);
    } else {
        proof_decl! {
            let ghost begun = p@;
            let ghost t = p@.toks;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                begun == old(p)@,
                t == begun.toks,
                p@.follows(begun),
                p@.level(begun),
                p@.cut() || p@.errors == begun.errors && w::comma_run(t, p@.pos) == w::comma_run(
                    t,
                    begun.pos,
                ),
            ensures
                p@.cut() || !g::on(t, p@.pos, K::COMMA),
            decreases p@.left(),
        ))]
        while on(p, 0, K::COMMA) {
            p.bump();
        }
    }
}

/// The current field name as an identifier node.
///
/// A single quote inside the name or glued to its end, which closes nothing,
/// is part of it: Splunk reads `fields - count'` and removes the field
/// `count'` (ESCU's `detect_windows_dns_sigred_via_zeek`, #4030), and
/// `by user's` groups by `user's` (#5043). A quote that opens a string
/// (`'count'`) is a string token, never a stray one.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
        old(p)@.live() ==> eats(
            final(p)@,
            old(p)@,
            Some(w::name_end(old(p)@.toks, old(p)@.pos)),
        ),
)]
pub(super) fn name_leaf(p: &mut Parser<'_>) -> CompletedMarker {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
    }
    // The lexer cuts a command's word at a quote: past one, the word goes on.
    let mut quoted = p.current_text() == "'";
    proof! {
        reveal_strlit("'");
        if !begun.cut() && begun.live() {
            assert(quoted == w::lone_quote(t, begun.pos));
        }
    }
    let m = p.start();
    let kind = name_kind(p.current());
    p.bump_as(kind);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            p@.follows(begun),
            p@.level(begun),
            begun.live() ==> p@.left() < begun.left(),
            p@.cut() || p@.errors == begun.errors,
            p@.cut() || !begun.live() || begun.pos < p@.pos && w::name_end(t, begun.pos)
                == w::glued_name(t, p@.pos, quoted),
        ensures
            p@.cut() || !begun.live() || w::glued_name(t, p@.pos, quoted) == p@.pos,
        decreases p@.left(),
    ))]
    while p.touches_previous() && (p.current_text() == "'" || (quoted && at_word_token(p))) {
        proof! { reveal_strlit("'"); }
        quoted = true;
        p.bump();
    }
    m.complete(p, K::IDENTIFIER.raw())
}

/// Whether the current token is a word: a name, a number or any other.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == w::word_token(p@.toks, p@.pos),
)]
fn at_word_token(p: &Parser<'_>) -> bool {
    on(p, 0, K::IDENT)
        || on(p, 0, K::FIELD_WORD)
        || on(p, 0, K::NUMBER_TOKEN)
        || on(p, 0, K::SEARCH_WORD_TOKEN)
}

/// The kind a name's token has in the tree: a word of any characters is a
/// field word there.
#[verus_spec(r =>
    ensures
        r.0 == if kind.0 == K::SEARCH_WORD_TOKEN.code() {
            K::FIELD_WORD.code()
        } else {
            kind.0
        },
)]
pub(super) fn name_kind(kind: rowan::SyntaxKind) -> rowan::SyntaxKind {
    if kind.0 == K::SEARCH_WORD_TOKEN.raw().0 {
        K::FIELD_WORD.raw()
    } else {
        kind
    }
}

/// `PREFIX(dst=)`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, w::prefix_clause(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 2nat,
)]
pub(super) fn prefix_clause(p: &mut Parser<'_>) {
    proof! {
        w::lemma_text(p@.toks, p@.pos + 2);
    }
    let m = begin(p, K::PREFIX_KW);
    if eat(p, K::L_PAREN) {
        search::directive_text(p);
    } else {
        p.error("expected `(` after `PREFIX`");
    }
    end(p, m, K::PREFIX_CLAUSE);
}

/// What follows `name=`: a call, string, number, boolean, name, wildcard,
/// search word, macro or value list. `false`, with nothing read, when no value
/// starts here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, w::option_value(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == w::starts_option_value(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 8nat,
)]
pub(super) fn option_value(p: &mut Parser<'_>) -> bool {
    match kind(p, 0) {
        K::L_PAREN => search::value_list(p),
        K::MACRO_TOKEN => search::macro_call(p),
        _ if reserved(p) => return false,
        K::IDENT => {
            expr::name_or_call(p);
        }
        K::FIELD_WORD => {
            name_leaf(p);
        }
        K::NUMBER_TOKEN => {
            leaf(p, K::NUMBER, K::NUMBER_TOKEN);
        }
        K::STRING_TOKEN => {
            leaf(p, K::STR, K::STRING_TOKEN);
        }
        K::GLOB_TOKEN => {
            leaf(p, K::GLOB, K::GLOB_TOKEN);
        }
        K::SEARCH_WORD_TOKEN => {
            leaf(p, K::SEARCH_WORD, K::SEARCH_WORD_TOKEN);
        }
        K::CALL_WORD => {
            leaf(p, K::SEARCH_WORD, K::CALL_WORD);
        }
        _ => return false,
    }
    true
}

/// `name=value`.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, w::command_option(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 7nat,
)]
pub(super) fn command_option(p: &mut Parser<'_>) {
    proof! {
        if p@.live() {
            w::lemma_name_end(p@.toks, p@.pos);
        }
    }
    let m = p.start();
    option_name(p);
    p.bump();
    if !option_value(p) {
        p.error("missing the value of the option");
    }
    m.complete(p, K::COMMAND_OPTION.raw());
}

/// One argument of an aggregate call. `false`, with nothing read, when none starts here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, gs::argument(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == gs::argument_at(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 3nat,
)]
fn aggregate_argument(p: &mut Parser<'_>) -> bool {
    if at_prefix(p) {
        prefix_clause(p);
    } else if at_call(p) {
        expr::name_or_call(p);
    } else if at_field(p) {
        name_leaf(p);
    } else if on(p, 0, K::GLOB_TOKEN) {
        leaf(p, K::GLOB, K::GLOB_TOKEN);
    } else if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        return false;
    }
    true
}

/// A call of an aggregate, at its name.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || w::call(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gs::call_rest(old(p)@.toks, old(p)@.pos + 2)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 6nat,
)]
fn stats_call(p: &mut Parser<'_>) {
    let call = p.start();
    leaf(p, K::IDENTIFIER, K::IDENT);
    p.bump();
    call_rest(p);
    call.complete(p, K::FUNCTION_CALL.raw());
}

/// What an aggregate starts with, before its alias. `false`, with nothing read, when none starts
/// here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, gs::item_head(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == gs::item_at(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 7nat,
)]
fn item_head(p: &mut Parser<'_>) -> bool {
    if at_call(p) && super::at_word(p, "eval") {
        expr::name_or_call(p);
    } else if at_call(p) {
        stats_call(p);
    } else if at_ident(p) {
        name_leaf(p);
    } else {
        proof! {
            if !p@.cut() {
                assert(!w::call(p@.toks, p@.pos));
                assert(!w::identifier(p@.toks, p@.pos));
                assert(gs::item_head(p@.toks, p@.pos) is None);
            }
        }
        return false;
    }
    true
}

/// `count`, `dc(src) as c`, `values(*) as *`, `min(eval(if(...))) as e`.
/// `false`, with nothing read, when none starts here.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, gs::item(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == gs::item_at(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 8nat,
)]
fn aggregate_item(p: &mut Parser<'_>) -> bool {
    let m = p.start();
    if !item_head(p) {
        m.abandon(p);
        return false;
    }
    alias(p);
    m.complete(p, K::AGGREGATE_ITEM.raw());
    true
}

/// The arguments of an aggregate and their `)`, after the `(`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::call_rest(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 5nat,
)]
fn call_rest(p: &mut Parser<'_>) {
    if !on(p, 0, K::R_PAREN) {
        proof_decl! {
            let ghost begun = p@;
            let ghost t = p@.toks;
            let ghost whole = gs::arguments(t, p@.pos);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                begun == old(p)@,
                t == begun.toks,
                whole == gs::arguments(t, begun.pos),
                p@.follows(begun),
                p@.level(begun),
            invariant_except_break
                p@.cut() || if p@.errors == begun.errors {
                    whole == gs::arguments(t, p@.pos)
                } else {
                    p@.errors.len() > begun.errors.len() && whole is None
                },
            ensures
                p@.cut() || if p@.errors == begun.errors {
                    whole == Some(p@.pos)
                } else {
                    p@.errors.len() > begun.errors.len() && whole is None
                },
            decreases p@.left(),
        ))]
        loop {
            if !aggregate_argument(p) {
                p.error("expected an argument");
                break;
            }
            if !eat(p, K::COMMA) {
                break;
            }
        }
    }
    close(p, K::R_PAREN, "missing `)`");
}

/// The name after `as`.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::aliased(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 6nat,
)]
fn aliased(p: &mut Parser<'_>) {
    if at_field(p) {
        let kind = p.current();
        let name = p.start();
        p.bump_as(name_kind(kind));
        let name = name.complete(p, K::IDENTIFIER.raw());
        // `as aceFlags(inheritance)`: Splunk takes a parenthesis glued to
        // the alias into its name (ESCU's AdminSDHolder searches, #4030).
        if on(p, 0, K::L_PAREN) && p.touches_previous() {
            glued_alias(p, name);
        }
    } else if on(p, 0, K::GLOB_TOKEN) {
        leaf(p, K::GLOB, K::GLOB_TOKEN);
    } else if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        p.error("expected a name after `as`");
    }
}

/// `as` and the name of the result, when `as` is here.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::alias(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 7nat,
)]
fn alias(p: &mut Parser<'_>) {
    if !kw(p, "as") {
        return;
    }
    p.bump_as(K::AS_KW.raw());
    aliased(p);
}

/// The `( ... )` glued to an alias, with the alias as one call-shaped name.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::glued_rest(old(p)@.toks, old(p)@.pos + 1)),
    decreases old(p)@.left(), 5nat,
)]
fn glued_alias(p: &mut Parser<'_>, name: CompletedMarker) {
    proof! { reveal_with_fuel(gs::glued_rest, 2); }
    let call = name.precede(p);
    p.bump();
    glued_rest(p);
    call.complete(p, K::FUNCTION_CALL.raw());
}

/// What the parenthesis glued to an alias holds, and its `)`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::glued_rest(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 4nat,
)]
pub(super) fn glued_rest(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gs::glued_rest(t, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gs::glued_rest(t, begun.pos),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gs::glued_rest(t, p@.pos)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == g::then(t, Some(p@.pos), K::R_PAREN)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    loop {
        if on(p, 0, K::R_PAREN) || !aggregate_argument(p) {
            break;
        }
        if !eat(p, K::COMMA) {
            break;
        }
    }
    close(p, K::R_PAREN, "missing `)`");
}

/// A field of `by` or `over`. `false`, with nothing read, when none starts here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, gs::by_field(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == gs::by_field_at(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 6nat,
)]
fn by_field(p: &mut Parser<'_>) -> bool {
    if at_prefix(p) {
        prefix_clause(p);
    } else if at_field(p) {
        named_field(p);
    } else if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else if on(p, 0, K::MACRO_TOKEN) {
        search::macro_call(p);
    } else if on(p, 0, K::L_BRACKET) {
        search::subsearch(p);
    } else {
        return false;
    }
    true
}

/// A field of `by` or `over`, with a parenthesis glued to its name: `by sum(b)` groups by the
/// field an earlier `stats sum(b)` made. `by prefix(c)` is left an error: `prefix(` in lower case
/// is `PREFIX` to `tstats` alone, and nobody groups by a field of that name.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gs::named_field(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 5nat,
)]
pub(super) fn named_field(p: &mut Parser<'_>) {
    proof! {
        if p@.live() {
            w::lemma_name_end(p@.toks, p@.pos);
        }
    }
    // The first word, read before the name moves past it.
    let ident = on(p, 0, K::IDENT);
    let word = p.current_text();
    let name = name_leaf(p);
    if on(p, 0, K::L_PAREN) && p.touches_previous() && !(ident && is(word, "prefix")) {
        let call = name.precede(p);
        p.bump();
        glued_rest(p);
        call.complete(p, K::FUNCTION_CALL.raw());
    }
}

/// The options of `tstats` before the first field of `by`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::leading(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 22nat,
)]
fn leading_options(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gs::leading(t, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gs::leading(t, begun.pos),
            p@.follows(begun),
            p@.level(begun),
            p@.cut() || if p@.errors == begun.errors {
                whole == gs::leading(t, p@.pos)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || !gs::stats_option_at(t, p@.pos),
        decreases p@.left(),
    ))]
    while at_stats_option(p) {
        command_option(p);
        eat(p, K::COMMA);
    }
}

/// `by a, b span=1h`: fields, with options among or after them. In a chart,
/// a `where` ends it.
///
/// `tstats` also takes options before the first field: Splunk reads
/// `by span=1h _time` (ESCU's port scan searches, #4030). `stats` refuses
/// them ("The argument 'span=1h' is invalid"), so they are `tstats`' alone.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(
            final(p)@,
            old(p)@,
            gs::by_clause(old(p)@.toks, old(p)@.pos, chart, options_lead),
        ),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 25nat,
)]
fn by_clause(p: &mut Parser<'_>, chart: bool, options_lead: bool) {
    let m = begin(p, K::BY_KW);
    if options_lead {
        leading_options(p);
    }
    by_fields(p, chart);
    end(p, m, K::BY_CLAUSE);
}

/// The fields of `by`, and the options among them.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gs::by_fields(old(p)@.toks, old(p)@.pos, chart)),
    decreases old(p)@.left(), 24nat,
)]
fn by_fields(p: &mut Parser<'_>, chart: bool) {
    proof! {
        w::lemma_comma_run(p@.toks, p@.pos);
    }
    list_commas(p, false);
    if !by_field(p) {
        p.error("expected a field after `by`");
    }
    by_rest(p, chart);
}

/// What follows the first field of `by`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::by_rest(old(p)@.toks, old(p)@.pos, chart)),
    decreases old(p)@.left(), 23nat,
)]
fn by_rest(p: &mut Parser<'_>, chart: bool) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gs::by_rest(t, p@.pos, chart);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gs::by_rest(t, begun.pos, chart),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gs::by_rest(t, p@.pos, chart)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == Some(p@.pos)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    while by_next(p, chart) {}
}

/// One more option, run of commas or field of `by`; whether there was one.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        r ==> final(p)@.left() < old(p)@.left(),
        tried(
            final(p)@,
            old(p)@,
            gs::by_goes_on(old(p)@.toks, old(p)@.pos, chart),
            if gs::by_goes_on(old(p)@.toks, old(p)@.pos, chart) {
                gs::by_next(old(p)@.toks, old(p)@.pos, chart)
            } else {
                None
            },
        ),
        final(p)@.cut() || r == gs::by_goes_on(old(p)@.toks, old(p)@.pos, chart),
    decreases old(p)@.left(), 22nat,
)]
fn by_next(p: &mut Parser<'_>, chart: bool) -> bool {
    if at_stats_option(p) {
        stats_option(p);
        true
    } else if on(p, 0, K::COMMA) {
        by_after_commas(p, chart);
        true
    } else {
        !(chart && kw(p, "where")) && by_field(p)
    }
}

/// The commas here, and the field after them.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::COMMA),
    ensures
        ready(*final(p)),
        final(p)@.left() < old(p)@.left(),
        eats(final(p)@, old(p)@, gs::by_after_commas(old(p)@.toks, old(p)@.pos, chart)),
    decreases old(p)@.left(), 21nat,
)]
fn by_after_commas(p: &mut Parser<'_>, chart: bool) {
    // The first comma by itself: the list goes on because it was read.
    proof! {
        w::lemma_comma_run(p@.toks, p@.pos + 1);
    }
    p.bump();
    commas(p);
    // An option is no field, and in a chart a `where` ends them.
    if !(at_stats_option(p) || chart && kw(p, "where")) {
        by_field(p);
    }
}

/// Options and the commas between them; says whether it read an option.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.cut() || match gs::options(old(p)@.toks, old(p)@.pos, false) {
            Some((e, any)) => final(p)@.errors == old(p)@.errors && final(p)@.pos == e && r == any,
            None => final(p)@.errors.len() > old(p)@.errors.len(),
        },
    decreases old(p)@.left(), 23nat,
)]
fn options_and_commas(p: &mut Parser<'_>) -> bool {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gs::options(t, p@.pos, false);
    }
    let mut options = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gs::options(t, begun.pos, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gs::options(t, p@.pos, options)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == Some((p@.pos, options))
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    loop {
        let option = at_stats_option(p);
        if !option_or_commas(p) {
            break;
        }
        options = options || option;
    }
    options
}

/// One option, or the commas here; whether there was one.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        r ==> final(p)@.left() < old(p)@.left(),
        tried(
            final(p)@,
            old(p)@,
            r,
            if r {
                gs::option_or_commas(old(p)@.toks, old(p)@.pos)
            } else {
                None
            },
        ),
        final(p)@.cut() || r == (gs::stats_option_at(old(p)@.toks, old(p)@.pos) || g::on(
            old(p)@.toks,
            old(p)@.pos,
            K::COMMA,
        )),
    decreases old(p)@.left(), 22nat,
)]
fn option_or_commas(p: &mut Parser<'_>) -> bool {
    if at_stats_option(p) {
        stats_option(p);
        true
    } else if on(p, 0, K::COMMA) {
        proof! {
            w::lemma_comma_run(p@.toks, p@.pos + 1);
        }
        p.bump();
        commas(p);
        true
    } else {
        false
    }
}

/// `over` and `by`, after the aggregates.
///
/// `chart` takes commas around the field of `over`, and no `by` for it
/// ("An x-axis field value is expected after the 'over' keyword", Splunk
/// 10.6.1).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::clauses(old(p)@.toks, old(p)@.pos, chart)),
    decreases old(p)@.left(), 27nat,
)]
fn tail(p: &mut Parser<'_>, chart: bool) {
    if kw(p, "over") {
        over_clause(p);
    }
    if kw(p, "by") {
        by_clause(p, chart, false);
    }
}

/// `over field`, with the options after it.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gs::over_clause(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 25nat,
)]
fn over_clause(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost t = p@.toks;
        let ghost at = p@.pos;
    }
    let m = begin(p, K::OVER_KW);
    list_commas(p, false);
    proof! {
        w::lemma_comma_run(t, at + 1);
    }
    if kw(p, "by") || !by_field(p) {
        p.error("expected a field after `over`");
    }
    options_and_commas(p);
    end(p, m, K::OVER_CLAUSE);
}

/// `where count in top5`, `where sum < 10`, at the end of a chart, with the
/// chart's options anywhere in it, or `where limit=5` with options alone.
/// Splunk has no other comparison here ("Option '>=' is invalid").
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gs::chart_where(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 26nat,
)]
fn chart_where(p: &mut Parser<'_>) {
    let m = begin(p, K::WHERE_KW);
    if options_and_commas(p) && at_stage_end(p) {
        end(p, m, K::CHART_WHERE);
        return;
    }
    picked(p);
    end(p, m, K::CHART_WHERE);
}

/// The comparison after an aggregate and the options after it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::bounded(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 24nat,
)]
fn bounded(p: &mut Parser<'_>) {
    limit(p);
    options_and_commas(p);
}

/// The aggregate, the comparison and the options after them.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::picked(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 25nat,
)]
fn picked(p: &mut Parser<'_>) {
    subject(p);
    bounded(p);
}

/// The aggregate a chart's `where` picks by.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::subject(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn subject(p: &mut Parser<'_>) {
    if at_call(p) {
        expr::name_or_call(p);
    } else if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else if at_field(p) {
        name_leaf(p);
    } else {
        p.error("expected an aggregate after `where`");
    }
}

/// `in top5` or `< 10`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::limit(old(p)@.toks, old(p)@.pos)),
)]
fn limit(p: &mut Parser<'_>) {
    if kw(p, "in") || kw(p, "notin") {
        let word = if kw(p, "in") {
            K::IN_LOWER_KW
        } else {
            K::NOTIN_KW
        };
        p.bump_as(word.raw());
        if at_field(p) {
            name_leaf(p);
        } else {
            p.error("expected `top<n>` or `bottom<n>`");
        }
    } else if on(p, 0, K::LT) || on(p, 0, K::GT) {
        p.bump();
        if !threshold(p) {
            p.error("expected a number");
        }
    } else {
        p.error("expected `in`, `notin`, `<` or `>`");
    }
}

/// What a chart's `where` compares with: `5`, `-5`, `1e5`, `"5"`, or a plain word. Which of
/// them is a number, the arguments' check says.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(
            final(p)@,
            old(p)@,
            r,
            gs::threshold(old(p)@.toks, old(p)@.pos),
        ),
)]
fn threshold(p: &mut Parser<'_>) -> bool {
    if at_ident(p) {
        name_leaf(p);
    } else if on(p, 0, K::NUMBER_TOKEN) {
        leaf(p, K::NUMBER, K::NUMBER_TOKEN);
    } else if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else if on(p, 0, K::FIELD_WORD) {
        leaf(p, K::SEARCH_WORD, K::FIELD_WORD);
    } else if on(p, 0, K::SEARCH_WORD_TOKEN) {
        leaf(p, K::SEARCH_WORD, K::SEARCH_WORD_TOKEN);
    } else {
        return false;
    }
    true
}

/// Whether the option here is `streamstats`' `reset_before` or `reset_after`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gs::reset_at(p@.toks, p@.pos),
)]
fn at_reset_option(p: &Parser<'_>) -> bool {
    if !on(p, 0, K::IDENT) {
        return false;
    }
    let word = p.current_text();
    is(word, "reset_before") || is(word, "reset_after")
}

/// An option of a stats command: `name=value`, or a `reset_...=` condition.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gs::stats_option(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn stats_option(p: &mut Parser<'_>) {
    proof! {
        if p@.live() {
            w::lemma_name_end(p@.toks, p@.pos);
        }
    }
    if at_reset_option(p) {
        reset_option(p);
    } else {
        command_option(p);
    }
}

/// `reset_after=(a=1)`, `reset_before="a=1"`, `reset_after=a==0`: the value is
/// a condition in the language of `eval`. Splunk ends it at a blank that
/// neither a parenthesis nor a quote holds; one that goes on past such a blank
/// is read whole, and `crate::arguments` refuses it.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(
            final(p)@,
            old(p)@,
            g::expr(
                old(p)@.toks,
                w::option_name_end(old(p)@.toks, old(p)@.pos) + 1,
                OR as int,
            ),
        ),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 5nat,
)]
fn reset_option(p: &mut Parser<'_>) {
    proof! {
        if p@.live() {
            w::lemma_name_end(p@.toks, p@.pos);
        }
    }
    let m = p.start();
    option_name(p);
    p.bump();
    if expr::expression(p).is_none() {
        p.error("expected a condition");
    }
    m.complete(p, K::COMMAND_OPTION.raw());
}

/// The aggregates of a stats-family command, with the options among them; says
/// whether it read an aggregate, and whether an option.
///
/// To `stats` and its like a `by` is the clause also with no aggregate before
/// it (`stats by host` groups). A chart needs one.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.cut() || match gs::aggregates(
            old(p)@.toks,
            old(p)@.pos,
            family == Family::Chart,
            family == Family::Stats,
            false,
            false,
        ) {
            Some((e, any, options)) => final(p)@.errors == old(p)@.errors && final(p)@.pos == e && r
                == (any, options),
            None => final(p)@.errors.len() > old(p)@.errors.len(),
        },
    decreases old(p)@.left(), 26nat,
)]
fn aggregates(p: &mut Parser<'_>, family: Family) -> (bool, bool) {
    let chart = matches!(family, Family::Chart);
    let groups = matches!(family, Family::Stats);
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gs::aggregates(t, p@.pos, chart, groups, false, false);
    }
    let mut any = false;
    let mut options = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            chart == (family == Family::Chart),
            groups == (family == Family::Stats),
            whole == gs::aggregates(t, begun.pos, chart, groups, false, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gs::aggregates(t, p@.pos, chart, groups, any, options)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == Some((p@.pos, any, options))
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    loop {
        proof! {
            w::lemma_comma_run(t, p@.pos);
        }
        // Commas separate aggregates and may lead the list.
        list_commas(p, any);
        // Once an aggregate precedes (a comma or not), `by`, `over` and a
        // chart's `where` are the clauses, not more aggregates.
        if at_stage_end(p)
            || (any && kw(p, "over"))
            || ((any || groups) && kw(p, "by"))
            || (any && chart && kw(p, "where"))
        {
            break;
        }
        let option = at_stats_option(p);
        if !aggregate(p) {
            break;
        }
        any = any || !option;
        options = options || option;
    }
    (any, options)
}

/// One option, macro or aggregate; whether there was one.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        r ==> final(p)@.left() < old(p)@.left(),
        tried(
            final(p)@,
            old(p)@,
            gs::aggregate_at(old(p)@.toks, old(p)@.pos),
            if gs::aggregate_at(old(p)@.toks, old(p)@.pos) {
                gs::aggregate(old(p)@.toks, old(p)@.pos)
            } else {
                None
            },
        ),
        final(p)@.cut() || r == gs::aggregate_at(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 22nat,
)]
fn aggregate(p: &mut Parser<'_>) -> bool {
    if at_stats_option(p) {
        stats_option(p);
        true
    } else if on(p, 0, K::MACRO_TOKEN) {
        search::macro_call(p);
        true
    } else {
        aggregate_item(p)
    }
}

/// `stats`, `chart`, `geostats` and their variants; `name` is the command.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(
            final(p)@,
            old(p)@,
            gs::stats_command(old(p)@.toks, old(p)@.pos, gp::charts(name@), gp::geo(name@)),
        ),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 30nat,
)]
pub(super) fn stats_command(p: &mut Parser<'_>, name: &str) {
    let (family, keyword) = if is(name, "chart")
        || is(name, "timechart")
        || is(name, "sichart")
        || is(name, "sitimechart")
    {
        (Family::Chart, K::CHART_KW)
    } else if is(name, "geostats") {
        (Family::Geostats, K::GEOSTATS_KW)
    } else {
        (Family::Stats, K::STATS_KW)
    };
    let m = begin(p, keyword);
    // `stats` with no arguments at all is accepted (it keeps every row).
    if !(matches!(family, Family::Stats) && at_stage_end(p)) {
        stats_arguments(p, family);
    }
    end(p, m, K::STATS_COMMAND);
}

/// The aggregates, and the error when there are none where one is needed.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.cut() || match gs::aggregates(old(p)@.toks, old(p)@.pos, family == Family::Chart, family == Family::Stats, false, false) {
            Some((a, any, some)) => final(p)@.pos == a && if any || family == Family::Stats && w::keyword(
                old(p)@.toks,
                a,
                "by"@,
            ) || family == Family::Geostats && some {
                final(p)@.errors == old(p)@.errors
            } else {
                final(p)@.errors.len() > old(p)@.errors.len()
            },
            None => final(p)@.errors.len() > old(p)@.errors.len(),
        },
    decreases old(p)@.left(), 27nat,
)]
fn needed_aggregates(p: &mut Parser<'_>, family: Family) {
    let (any, options) = aggregates(p, family);
    let grouped = matches!(family, Family::Stats) && kw(p, "by");
    // geostats takes options and no aggregate at all.
    if !(any || grouped || matches!(family, Family::Geostats) && options) {
        p.error("expected an aggregate");
    }
}

/// What follows the command of the stats family: aggregates and clauses.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(
            old(p)@,
            gs::stats_arguments(
                old(p)@.toks,
                old(p)@.pos,
                family == Family::Chart,
                family == Family::Geostats,
            ),
        ),
    decreases old(p)@.left(), 29nat,
)]
fn stats_arguments(p: &mut Parser<'_>, family: Family) {
    let chart = matches!(family, Family::Chart);
    needed_aggregates(p, family);
    proof_decl! { let ghost mid = p@; }
    arguments_end(p, chart);
    proof! {
        lemma_stats_arguments(
            old(p)@,
            mid,
            p@,
            chart,
            family == Family::Geostats,
        );
    }
}

verus! {

/// The aggregates to `mid` and what follows them to `new` are the arguments.
proof fn lemma_stats_arguments(old: Cursor, mid: Cursor, new: Cursor, chart: bool, geo: bool)
    requires
        mid.follows(old),
        mid.level(old),
        mid.cut() || match gs::aggregates(old.toks, old.pos, chart, !chart && !geo, false, false) {
            Some((a, any, some)) => mid.pos == a && if any || !chart && !geo && w::keyword(
                old.toks,
                a,
                "by"@,
            ) || geo && some {
                mid.errors == old.errors
            } else {
                mid.errors.len() > old.errors.len()
            },
            None => mid.errors.len() > old.errors.len(),
        },
        new.reads(mid, gs::arguments_end(mid.toks, mid.pos, chart)),
    ensures
        new.reads(old, gs::stats_arguments(old.toks, old.pos, chart, geo)),
{
}

} // verus!

/// What follows the aggregates: the clauses, and a chart's `where`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::arguments_end(old(p)@.toks, old(p)@.pos, chart)),
    decreases old(p)@.left(), 28nat,
)]
fn arguments_end(p: &mut Parser<'_>, chart: bool) {
    tail(p, chart);
    if chart && kw(p, "where") {
        chart_where(p);
    }
}

#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Family {
    Stats,
    Chart,
    Geostats,
}

/// The options only tstats has: keywords, so they want their `=`. In another
/// case than lower they are options only with one.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r is Some ==> p@.live(),
        p@.cut() || (r is Some) == gs::tstats_keyword_at(p@.toks, p@.pos),
)]
#[inline]
fn tstats_keyword(p: &Parser<'_>) -> Option<K> {
    if !on(p, 0, K::IDENT) {
        return None;
    }
    let word = p.current_text();
    let valued = on(p, 1, K::EQ);
    if word == "summariesonly" || valued && super::is(word, "summariesonly") {
        Some(K::SUMMARIESONLY_KW)
    } else if word == "prestats" || valued && super::is(word, "prestats") {
        Some(K::PRESTATS_KW)
    } else if word == "allow_old_summaries" || valued && super::is(word, "allow_old_summaries") {
        Some(K::ALLOW_OLD_SUMMARIES_KW)
    } else if word == "fillnull_value" || valued && super::is(word, "fillnull_value") {
        Some(K::FILLNULL_VALUE_KW)
    } else {
        None
    }
}

/// `prestats=t` and the other options that are keywords.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(
            final(p)@,
            old(p)@,
            if g::on(old(p)@.toks, old(p)@.pos + 1, K::EQ) {
                w::option_value(old(p)@.toks, old(p)@.pos + 2)
            } else {
                None
            },
        ),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 6nat,
)]
fn tstats_option(p: &mut Parser<'_>, keyword: K) {
    let m = begin(p, keyword);
    if eat(p, K::EQ) {
        if !option_value(p) {
            p.error("missing the value of the option");
        }
    } else {
        p.error("expected `=`");
    }
    end(p, m, K::TSTATS_OPTION);
}

/// Macros and options before or after tstats's aggregates.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::preamble(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 22nat,
)]
fn tstats_preamble(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gs::preamble(t, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gs::preamble(t, begun.pos),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gs::preamble(t, p@.pos)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == Some(p@.pos)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    loop {
        if on(p, 0, K::MACRO_TOKEN) {
            search::macro_call(p);
        } else if let Some(keyword) = tstats_keyword(p) {
            tstats_option(p, keyword);
        } else if at_stats_option(p) {
            command_option(p);
        } else {
            break;
        }
    }
}

/// The aggregates of `tstats`: one comma at most between two, none leading or
/// trailing; `count, by a` groups.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::measures(old(p)@.toks, old(p)@.pos, false)),
    decreases old(p)@.left(), 22nat,
)]
fn measures(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gs::measures(t, p@.pos, false);
    }
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gs::measures(t, begun.pos, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gs::measures(t, p@.pos, any)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == if any {
                    Some(p@.pos)
                } else {
                    None::<int>
                }
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    loop {
        let comma = any && eat(p, K::COMMA);
        // `by` and `groupby` are never aggregates here ("Missing aggregates to perform").
        if at_tstats_grouping(p) {
            break;
        }
        if at_stage_end(p)
            || at_stats_option(p)
            || tstats_keyword(p).is_some()
            || (!comma && (kw(p, "from") || kw(p, "where")))
            || on(p, 0, K::MACRO_TOKEN)
        {
            if comma {
                p.error("expected an aggregate after the comma");
            }
            break;
        }
        if !aggregate_item(p) {
            if comma {
                p.error("expected an aggregate after the comma");
            }
            break;
        }
        any = true;
    }
    if !any {
        p.error("expected an aggregate");
    }
}

/// `from datamodel=x` or `from x`, when `from` is here.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::model(old(p)@.toks, old(p)@.pos)),
)]
fn from_model(p: &mut Parser<'_>) {
    if !kw(p, "from") {
        return;
    }
    p.bump_as(K::FROM_KW.raw());
    // `datamodel` is a keyword here, and wants its `=`.
    if super::at_word(p, "datamodel") {
        p.bump_as(K::DATAMODEL_KW.raw());
        close(p, K::EQ, "expected `=`");
    }
    if at_field(p) {
        name_leaf(p);
    } else if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        p.error("expected a data model");
    }
}

/// The terms after the `where` of a `tstats`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::where_terms(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 10nat,
)]
fn where_terms(p: &mut Parser<'_>) {
    if !search::starts_expression(p) {
        p.error("expected a search term");
    }
    search::search_expression_before_by(p);
}

/// `where` and its search, when `where` is here.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::filtered(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 11nat,
)]
fn where_search(p: &mut Parser<'_>) {
    if !kw(p, "where") {
        return;
    }
    p.bump_as(K::WHERE_KW.raw());
    proof_decl! { let ghost mid = p@; }
    where_terms(p);
    proof! {
        let t = old(p)@.toks;
        let i = old(p)@.pos;
        if !p@.cut() {
            assert(mid.pos == i + 1);
            assert(mid.toks == t);
            assert(gs::filtered(t, i) == gs::where_terms(t, i + 1));
        }
    }
}

/// `tstats [options] aggregates [from datamodel=x] [where terms] [by|groupby ...]`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gs::tstats_command(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 29nat,
)]
pub(super) fn tstats_command(p: &mut Parser<'_>) {
    let m = begin(p, K::TSTATS_KW);
    counted(p);
    narrowed(p);
    end(p, m, K::TSTATS_COMMAND);
}

/// The aggregates of `tstats`, with the options before and after them.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::counted(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 27nat,
)]
fn counted(p: &mut Parser<'_>) {
    tstats_preamble(p);
    measures(p);
    tstats_preamble(p);
}

/// The `where` and the `by` after what a `tstats` counts in.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::restricted(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 27nat,
)]
fn restricted(p: &mut Parser<'_>) {
    where_search(p);
    if at_tstats_grouping(p) {
        by_clause(p, false, true);
    }
}

/// The data model of `tstats`, its `where` and its `by`.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gs::narrowed(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
fn narrowed(p: &mut Parser<'_>) {
    from_model(p);
    restricted(p);
}

#[cfg(test)]
mod tests {
    use super::super::tests::render;

    /// A quote glued to a name belongs to it, with what is glued to the quote;
    /// a word after a space is another name.
    #[test]
    fn a_name_takes_a_quote_glued_to_it_and_no_other_word() {
        let out = render("| fields a'");
        assert!(out.contains("IDENTIFIER@9..11"), "{out}");
        assert!(out.ends_with("--\n"), "{out}");
        let out = render("| fields a'b'c");
        assert!(out.contains("IDENTIFIER@9..14"), "{out}");
        assert!(out.ends_with("--\n"), "{out}");
        for source in ["| fields a '", r"| fields a \x", "| fields a é"] {
            let out = render(source);
            assert!(out.contains("IDENTIFIER@9..10"), "{source}: {out}");
            assert!(out.contains("IDENTIFIER@11.."), "{source}: {out}");
            assert!(out.ends_with("--\n"), "{source}: {out}");
        }
    }

    #[test]
    fn stats_with_options_aliases_and_by() {
        let out = render("| stats count, dc(src) as c values(*) as * by host span=1h");
        assert!(out.ends_with("--\n"), "{out}");
        assert_eq!(out.matches("AGGREGATE_ITEM@").count(), 3, "{out}");
        assert_eq!(out.matches("BY_CLAUSE@").count(), 1, "{out}");
        assert!(render("| stats").ends_with("--\n"));
        assert!(render("| stats limit=5").contains("expected an aggregate"));
        // `by` first is the aggregate, as in Splunk.
        assert!(render("| stats by x").ends_with("--\n"));
    }

    #[test]
    fn chart_where_and_geostats() {
        assert!(render("| timechart span=1h count by host where count in top5").ends_with("--\n"));
        assert!(render("| chart count over a by b where count > 10").ends_with("--\n"));
        assert!(render("| geostats latfield=lat count").ends_with("--\n"));
        assert!(render("| geostats").contains("expected an aggregate"));
    }

    #[test]
    fn tstats_preamble_from_where_and_prefix() {
        let q =
            "| tstats `m` summariesonly=t count where index=a x=1 by PREFIX(dst=), _time span=1h";
        let out = render(q);
        assert!(out.ends_with("--\n"), "{out}");
        for node in [
            "TSTATS_OPTION",
            "SEARCH_EXPRESSION",
            "PREFIX_CLAUSE",
            "BY_CLAUSE",
        ] {
            assert!(out.contains(node), "{node}: {out}");
        }
        assert!(render("| tstats count from datamodel=Endpoint.Processes").ends_with("--\n"));
    }
}
