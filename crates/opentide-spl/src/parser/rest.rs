//! The rest of the commands: `join`, `lookup`, `inputlookup`, `outputlookup`,
//! `foreach`, `spath`, `tojson`, the commands the catalog knows and the grammar
//! has no rule for, and the commands it does not know at all (an unknown
//! command is a diagnostic of the analysis, never a syntax error). Their
//! arguments are permissive on purpose: a known command must never be a
//! syntax error because its arguments are not modelled; command-specific
//! checks belong to the analysis (`command-options.toml`).
//!
//! Each function reads the rule of [`crate::grammar::rest`] that its contract names.

use super::expr;
use super::search;
use super::stats::{
    at_call, at_field, at_name, at_option, at_quoted_name, at_stage_end, command_option,
    glued_rest, kw, name_leaf, named_field, option_name, option_value,
};
use super::{at_word, begin, close, eat, end, is, kind, leaf, on, reserved};
#[cfg(verus_keep_ghost)]
use super::{eats, ready, tried};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
#[cfg(verus_keep_ghost)]
use crate::grammar::rest as gr;
#[cfg(verus_keep_ghost)]
use crate::grammar::stats as gs;
#[cfg(verus_keep_ghost)]
use crate::grammar::words as w;
use crate::syntax::SyntaxKind as K;
use opentide_parse::Parser;
#[cfg(verus_keep_ghost)]
use opentide_parse::group_follows;
use vstd::prelude::*;

verus! {

broadcast use group_follows;

} // verus!

/// Whether `word` has a rule of its own in this module.
#[verus_spec(r => ensures r == gr::named(word@))]
pub(super) fn is_rest_command(word: &str) -> bool {
    is(word, "join")
        || is(word, "lookup")
        || is(word, "inputlookup")
        || is(word, "outputlookup")
        || is(word, "foreach")
        || is(word, "spath")
        || is(word, "tojson")
}

/// Whether `word` is a command of the catalog that has no rule of its own.
#[verus_spec(r => ensures r == gr::catalogued(word@))]
pub(super) fn is_catalogued(word: &str) -> bool {
    is_optional(word) || is_needy(word)
}

/// `(option | ",")*`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::options(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 30nat,
)]
fn options(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gr::options(t, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gr::options(t, begun.pos),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gr::options(t, p@.pos)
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
        if at_option(p) {
            command_option(p);
        } else if on(p, 0, K::COMMA) {
            p.bump();
        } else {
            break;
        }
    }
}

/// A table or a path: a name, a quoted name, a macro or a subsearch. `false`, with nothing read,
/// when none starts here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, gr::table(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == gr::table_at(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 20nat,
)]
fn table(p: &mut Parser<'_>) -> bool {
    if at_field(p) {
        name_leaf(p);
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

/// A field of a lookup, `foreach` or `tojson`: a name, with the parenthesis that touches it, or a
/// quoted name. `false`, with nothing read, when none starts here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, gr::column(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == gr::column_at(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 20nat,
)]
fn column(p: &mut Parser<'_>) -> bool {
    if at_field(p) {
        named_field(p);
    } else if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        return false;
    }
    true
}

/// The options before a table, and the table.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::led_table(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 35nat,
)]
fn led_table(p: &mut Parser<'_>) {
    options(p);
    if !table(p) {
        p.error("expected a lookup table");
    }
}

/// Whether `text`, a word or a string with its quotes, names a dataset: `lookup:users`. Trusted:
/// Verus has no contract for the comparison.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == gr::names_dataset(text@))]
fn names_dataset(text: &str) -> bool {
    let name = text.strip_prefix('"').unwrap_or(text);
    ["datamodel:", "lookup:", "inputlookup:", "savedsearch:"]
        .iter()
        .any(|of| name.starts_with(of))
}

/// Whether the dataset of a `join` starts here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gr::dataset_at(p@.toks, p@.pos),
)]
fn at_dataset(p: &Parser<'_>) -> bool {
    (at_name(p) || on(p, 0, K::STRING_TOKEN)) && names_dataset(p.current_text())
}

/// `lookup:users`, `datamodel:"A.B"`, `"savedsearch:x"`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, Some(gr::dataset_end(old(p)@.toks, old(p)@.pos))),
        final(p)@.left() < old(p)@.left(),
)]
fn dataset(p: &mut Parser<'_>) {
    proof! {
        w::lemma_name_end(p@.toks, p@.pos);
    }
    let m = p.start();
    if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        name_leaf(p);
        if p.touches_previous() && on(p, 0, K::STRING_TOKEN) {
            leaf(p, K::STR, K::STRING_TOKEN);
        }
    }
    m.complete(p, K::JOIN_DATASET.raw());
}

/// `join [options and fields] (dataset | [ subsearch ])`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::joined(old(p)@.toks, old(p)@.pos + 1, false)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 40nat,
)]
fn join(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump_as(K::JOIN_KW.raw());
    joined(p);
    m.complete(p, K::JOIN_COMMAND.raw());
}

/// What follows `join`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::joined(old(p)@.toks, old(p)@.pos, false)),
    decreases old(p)@.left(), 30nat,
)]
fn joined(p: &mut Parser<'_>) {
    let mut open = false;
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gr::joined(t, p@.pos, false);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gr::joined(t, begun.pos, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gr::joined(t, p@.pos, open)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == gr::source(t, p@.pos, open)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    loop {
        if at_option(p) {
            command_option(p);
        } else if on(p, 0, K::COMMA) {
            p.bump();
        } else if at_dataset(p) {
            break;
        } else if on(p, 0, K::MACRO_TOKEN) {
            search::macro_call(p);
            open = true;
        } else if at_field(p) {
            named_field(p);
        } else if at_quoted_name(p) {
            leaf(p, K::STR, K::STRING_TOKEN);
        } else {
            break;
        }
    }
    if at_dataset(p) {
        dataset(p);
    } else if on(p, 0, K::L_BRACKET) {
        search::subsearch(p);
    } else if !open {
        p.error("expected a subsearch");
    }
}

/// Whether the `output` or `outputnew` of a `lookup` is here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gr::output_at(p@.toks, p@.pos),
)]
fn at_output(p: &Parser<'_>) -> bool {
    kw(p, "output") || kw(p, "outputnew")
}

/// `output` or `outputnew` and what a `lookup` gives back, when one is here.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::outputs(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 31nat,
)]
fn outputs(p: &mut Parser<'_>) {
    if at_output(p) {
        let word = if kw(p, "output") {
            K::OUTPUT_KW
        } else {
            K::OUTPUTNEW_KW
        };
        p.bump_as(word.raw());
        proof_decl! { let ghost mid = p@; }
        lookup_fields(p, true, false);
        proof! {
            let t = old(p)@.toks;
            let i = old(p)@.pos;
            if !p@.cut() {
                assert(mid.pos == i + 1);
                assert(mid.toks == t);
                assert(gr::outputs(t, i) == gr::columns(t, i + 1, true, false));
            }
        }
    }
}

/// A lookup's table, its fields and what it gives back.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::looked_up(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 39nat,
)]
fn looked_up(p: &mut Parser<'_>) {
    // A macro or a subsearch may stand for the fields too.
    let stands = on(p, 0, K::MACRO_TOKEN) || on(p, 0, K::L_BRACKET);
    if !table(p) {
        p.error("expected a lookup table");
    }
    lookup_fields(p, false, stands);
    outputs(p);
}

/// `lookup [options] table field [as alias], ... [output|outputnew fields]`:
/// no argument at all keeps every row.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::lookup(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 40nat,
)]
fn lookup(p: &mut Parser<'_>) {
    let m = begin(p, K::LOOKUP_KW);
    if !at_stage_end(p) {
        options(p);
        looked_up(p);
    }
    end(p, m, K::LOOKUP_COMMAND);
}

/// `a as b, c`: lookup fields with commas and options anywhere; stops at `output`. Before it
/// there must be a field, unless something stood for them.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::columns(old(p)@.toks, old(p)@.pos, outputs, stands)),
    decreases old(p)@.left(), 30nat,
)]
fn lookup_fields(p: &mut Parser<'_>, outputs: bool, stands: bool) {
    let mut any = stands;
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gr::columns(t, p@.pos, outputs, stands);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gr::columns(t, begun.pos, outputs, stands),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gr::columns(t, p@.pos, outputs, any)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == if any || outputs { Some(p@.pos) } else { None }
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    loop {
        // After `output` a field may be called `output`.
        if !outputs && at_output(p) {
            break;
        } else if on(p, 0, K::COMMA) {
            p.bump();
        } else if at_option(p) {
            command_option(p);
        } else if on(p, 0, K::MACRO_TOKEN) {
            search::macro_call(p);
            any = true;
        } else if on(p, 0, K::L_BRACKET) {
            search::subsearch(p);
            any = true;
        } else if lookup_field(p) {
            any = true;
        } else {
            break;
        }
    }
    if !any && !outputs {
        p.error("expected a lookup field");
    }
}

/// `as name` after a field of a `lookup`, when it is here.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::renamed(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 21nat,
)]
fn column_alias(p: &mut Parser<'_>) {
    if kw(p, "as") {
        let alias = p.start();
        p.bump_as(K::AS_KW.raw());
        if on(p, 0, K::MACRO_TOKEN) {
            search::macro_call(p);
        } else if !column(p) {
            p.error("expected a name after `as`");
        }
        alias.complete(p, K::LOOKUP_ALIAS.raw());
    }
}

/// `a as b`: a field of the table, and the event's. `false`, with nothing read, when none starts
/// here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, gr::matched(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == gr::column_at(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 22nat,
)]
fn lookup_field(p: &mut Parser<'_>) -> bool {
    let item = p.start();
    if !column(p) {
        item.abandon(p);
        return false;
    }
    column_alias(p);
    item.complete(p, K::LOOKUP_FIELD.raw());
    true
}

/// The options and subsearches after the table of an `inputlookup`, and its `where`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::limited(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 31nat,
)]
fn limited(p: &mut Parser<'_>) {
    limits(p);
    filtered(p);
}

/// The table of an `inputlookup` and what follows it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::led_limited(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 36nat,
)]
fn led_limited(p: &mut Parser<'_>) {
    led_table(p);
    limited(p);
}

/// `inputlookup [options] table [options|subsearch]* [where terms]`. With
/// no table it is accepted only as the first stage of a search, and only
/// when nothing follows it in the stage.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::inputlookup(old(p)@.toks, old(p)@.pos, first)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 40nat,
)]
fn inputlookup(p: &mut Parser<'_>, first: bool) {
    let m = begin(p, K::INPUTLOOKUP_KW);
    // `inputlookup` alone, as the first stage, is the one form with no table.
    if !(first && at_stage_end(p)) {
        led_limited(p);
    }
    end(p, m, K::INPUTLOOKUP_COMMAND);
}

/// The options and subsearches after the table of an `inputlookup`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::limits(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 30nat,
)]
fn limits(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gr::limits(t, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gr::limits(t, begun.pos),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gr::limits(t, p@.pos)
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
        if at_option(p) && !kw(p, "where") {
            command_option(p);
        } else if on(p, 0, K::COMMA) {
            p.bump();
        } else if on(p, 0, K::L_BRACKET) {
            search::subsearch(p);
        } else {
            break;
        }
    }
}

/// `where` and the terms of a search, when `where` is here.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::filtered(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 30nat,
)]
fn filtered(p: &mut Parser<'_>) {
    if kw(p, "where") {
        p.bump_as(K::WHERE_KW.raw());
        proof_decl! { let ghost mid = p@; }
        lookup_terms(p);
        proof! {
            let t = old(p)@.toks;
            let i = old(p)@.pos;
            if !p@.cut() {
                assert(mid.pos == i + 1);
                assert(mid.toks == t);
                assert(w::keyword(t, i, "where"@));
                assert(gr::filtered(t, i) == gr::lookup_terms(t, i + 1));
            }
            assert(p@.follows(old(p)@));
            assert(p@.level(old(p)@));
            assert(p@.reads(old(p)@, gr::filtered(t, i)));
        }
    }
}

/// The terms after that `where`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::lookup_terms(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 29nat,
)]
fn lookup_terms(p: &mut Parser<'_>) {
    proof! { reveal(super::lexed); }
    if !search::starts_expression(p) {
        p.error("expected a search term");
    }
    search::search_expression_of_lookup(p);
}

/// `outputlookup [options] table [options]`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::outputlookup(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 40nat,
)]
fn outputlookup(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump_as(K::OUTPUTLOOKUP_KW.raw());
    led_table(p);
    options(p);
    m.complete(p, K::OUTPUTLOOKUP_COMMAND.raw());
}

/// `foreach fields [options] [ body ]`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::templated(old(p)@.toks, old(p)@.pos + 1, false, false)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 40nat,
)]
fn foreach(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump_as(K::FOREACH_KW.raw());
    templated(p);
    m.complete(p, K::FOREACH_COMMAND.raw());
}

/// What follows `foreach`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::templated(old(p)@.toks, old(p)@.pos, false, false)),
    decreases old(p)@.left(), 30nat,
)]
fn templated(p: &mut Parser<'_>) {
    let mut any = false;
    let mut open = false;
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gr::templated(t, p@.pos, false, false);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gr::templated(t, begun.pos, false, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gr::templated(t, p@.pos, any, open)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == gr::body(t, p@.pos, any, open)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    loop {
        proof! {
            assert(p@.pos + 0 == p@.pos);
        }
        if at_option(p) {
            command_option(p);
        } else if on(p, 0, K::COMMA) {
            p.bump();
        } else if on(p, 0, K::MACRO_TOKEN) {
            search::macro_call(p);
            any = true;
            open = true;
        } else if on(p, 0, K::GLOB_TOKEN) {
            leaf(p, K::GLOB, K::GLOB_TOKEN);
            any = true;
        } else if column(p) {
            any = true;
        } else {
            break;
        }
    }
    if !any {
        p.error("expected a field");
    }
    if on(p, 0, K::L_BRACKET) {
        search::subsearch(p);
    } else if !open {
        p.error("expected a subsearch");
    }
}

/// `spath [options, paths, macros, subsearches]`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::paths(old(p)@.toks, old(p)@.pos + 1)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 40nat,
)]
fn spath(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump_as(K::SPATH_KW.raw());
    paths(p);
    m.complete(p, K::SPATH_COMMAND.raw());
}

/// What follows `spath`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::paths(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 30nat,
)]
fn paths(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gr::paths(t, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gr::paths(t, begun.pos),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gr::paths(t, p@.pos)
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
        if at_option(p) {
            command_option(p);
        } else if on(p, 0, K::COMMA) {
            p.bump();
        } else if !table(p) {
            break;
        }
    }
}

/// `tojson [options, fields, calls]`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::members(old(p)@.toks, old(p)@.pos + 1)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 40nat,
)]
fn tojson(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump_as(K::TOJSON_KW.raw());
    members(p);
    m.complete(p, K::TOJSON_COMMAND.raw());
}

/// What follows `tojson`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::members(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 30nat,
)]
fn members(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gr::members(t, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gr::members(t, begun.pos),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gr::members(t, p@.pos)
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
        proof! {
            assert(p@.pos + 0 == p@.pos);
        }
        if at_option(p) {
            command_option(p);
        } else if at_call(p) {
            typed_field(p);
        } else if at_field(p) {
            name_leaf(p);
        } else if on(p, 0, K::COMMA) {
            p.bump();
        } else if on(p, 0, K::GLOB_TOKEN) {
            leaf(p, K::GLOB, K::GLOB_TOKEN);
        } else if on(p, 0, K::STRING_TOKEN) {
            leaf(p, K::STR, K::STRING_TOKEN);
        } else if on(p, 0, K::MACRO_TOKEN) {
            search::macro_call(p);
        } else {
            break;
        }
    }
}

/// `auto(user*)`: the type of `tojson`'s one field, or of the fields a wildcard matches.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::typed(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 25nat,
)]
fn typed_field(p: &mut Parser<'_>) {
    let m = p.start();
    leaf(p, K::IDENTIFIER, K::IDENT);
    p.bump();
    if on(p, 0, K::GLOB_TOKEN) {
        leaf(p, K::GLOB, K::GLOB_TOKEN);
    } else if on(p, 0, K::MACRO_TOKEN) {
        search::macro_call(p);
    } else {
        // `auto()` is a type for no field: Splunk takes it.
        column(p);
    }
    close(p, K::R_PAREN, "missing `)`");
    m.complete(p, K::FUNCTION_CALL.raw());
}

/// The commands with a rule of their own here.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::IDENT) && name@ == old(p)@.toks[old(p)@.pos].text,
        gr::named(name@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::command(old(p)@.toks, old(p)@.pos, first)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 41nat,
)]
pub(super) fn command(p: &mut Parser<'_>, name: &str, first: bool) {
    if is(name, "join") {
        join(p);
    } else if is(name, "lookup") {
        lookup(p);
    } else if is(name, "inputlookup") {
        inputlookup(p, first);
    } else if is(name, "outputlookup") {
        outputlookup(p);
    } else if is(name, "foreach") {
        foreach(p);
    } else if is(name, "spath") {
        spath(p);
    } else {
        tojson(p);
    }
}

/// Whether the current token starts an argument of a command with no rule.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gr::argument_at(p@.toks, p@.pos),
)]
fn at_argument(p: &Parser<'_>) -> bool {
    on(p, 0, K::IDENT)
        || on(p, 0, K::FIELD_WORD)
        || on(p, 0, K::NUMBER_TOKEN)
        || on(p, 0, K::STRING_TOKEN)
        || on(p, 0, K::GLOB_TOKEN)
        || on(p, 0, K::SEARCH_WORD_TOKEN)
        || on(p, 0, K::CALL_WORD)
        || on(p, 0, K::MACRO_TOKEN)
        || on(p, 0, K::L_BRACKET)
        || on(p, 0, K::COMMA)
}

/// Whether the next token is a comparison's operator, and no `=`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gr::unequal(p@.toks, p@.pos + 1),
)]
fn before_unequal(p: &Parser<'_>) -> bool {
    on(p, 1, K::NE) || on(p, 1, K::LT) || on(p, 1, K::GT) || on(p, 1, K::LE) || on(p, 1, K::GE)
}

/// The arguments of a command with no rule: any run of the loose forms. With `filters`
/// (`transaction`), `startswith=` and `endswith=` take a search filter. With `fields` (`convert`,
/// `addtotals`), a call holds fields: `ctime(*ttime)` (ESCU's Okta searches, #4030), `sum(*)`.
/// With `clause` (`inputcsv`), a `where` ends them.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::arguments(old(p)@.toks, old(p)@.pos, filters, fields, clause)),
    decreases old(p)@.left(), 30nat,
)]
fn arguments(p: &mut Parser<'_>, filters: bool, fields: bool, clause: bool) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gr::arguments(t, p@.pos, filters, fields, clause);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gr::arguments(t, begun.pos, filters, fields, clause),
            p@.follows(begun),
            p@.level(begun),
                p@.cut() || if p@.errors == begun.errors {
                whole == gr::arguments(t, p@.pos, filters, fields, clause)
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
    while at_argument(p) && !(clause && kw(p, "where")) {
        argument(p, filters, fields);
    }
}

/// An argument that is a call.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || w::call(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::called(old(p)@.toks, old(p)@.pos, fields)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 24nat,
)]
fn called(p: &mut Parser<'_>, fields: bool) {
    if fields {
        let call = p.start();
        leaf(p, K::IDENTIFIER, K::IDENT);
        p.bump();
        if on(p, 0, K::MACRO_TOKEN) {
            search::macro_call(p);
            close(p, K::R_PAREN, "missing `)`");
        } else if on(p, 0, K::TEMPLATE_NAME) {
            leaf(p, K::IDENTIFIER, K::TEMPLATE_NAME);
            close(p, K::R_PAREN, "missing `)`");
        } else {
            glued_rest(p);
        }
        call.complete(p, K::FUNCTION_CALL.raw());
    } else {
        expr::name_or_call(p);
    }
}

/// One argument, in quotes too where a field is compared or set.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || gr::argument_at(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::argument(old(p)@.toks, old(p)@.pos, filters, fields)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 25nat,
)]
fn argument(p: &mut Parser<'_>, filters: bool, fields: bool) {
    let quoted = at_quoted_name(p);
    if on(p, 0, K::L_BRACKET) {
        search::subsearch(p);
    } else if filters && at_option(p) && (at_word(p, "startswith") || at_word(p, "endswith")) {
        filter_option(p);
    } else if at_option(p) || (quoted && on(p, 1, K::EQ)) {
        command_option(p);
    } else if (quoted || at_name(p)) && before_unequal(p) {
        comparison(p);
    } else if at_call(p) {
        called(p, fields);
    } else {
        word(p);
    }
}

/// An argument that is one word, a macro or a comma.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || gr::argument_at(old(p)@.toks, old(p)@.pos) && !g::on(
            old(p)@.toks,
            old(p)@.pos,
            K::L_BRACKET,
        ),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, Some(gr::word_argument_end(old(p)@.toks, old(p)@.pos))),
        final(p)@.left() < old(p)@.left(),
)]
fn word(p: &mut Parser<'_>) {
    proof! {
        w::lemma_name_end(p@.toks, p@.pos);
    }
    if reserved(p) {
        let text = p.current_text();
        let word = if text == "AND" {
            K::AND_KW
        } else if text == "OR" {
            K::OR_KW
        } else {
            K::NOT_KW
        };
        leaf(p, K::SEARCH_BOOLEAN, word);
    } else if on(p, 0, K::IDENT) || on(p, 0, K::FIELD_WORD) {
        name_leaf(p);
    } else if on(p, 0, K::MACRO_TOKEN) {
        search::macro_call(p);
    } else if on(p, 0, K::COMMA) {
        p.bump();
    } else {
        let (node, token) = match kind(p, 0) {
            K::STRING_TOKEN => (K::STR, K::STRING_TOKEN),
            K::GLOB_TOKEN => (K::GLOB, K::GLOB_TOKEN),
            K::NUMBER_TOKEN => (K::NUMBER, K::NUMBER_TOKEN),
            K::CALL_WORD => (K::SEARCH_WORD, K::CALL_WORD),
            _ => (K::SEARCH_WORD, K::SEARCH_WORD_TOKEN),
        };
        leaf(p, node, token);
    }
}

/// `startswith=(EventCode=4781)`, `endswith=event="create_user"`: a search
/// filter, else any option's value (`startswith="text"`, `eval(...)`).
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::filter_option(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 20nat,
)]
fn filter_option(p: &mut Parser<'_>) {
    proof! {
        w::lemma_name_end(p@.toks, p@.pos);
    }
    let m = p.start();
    name_leaf(p);
    p.bump();
    if !search::filter_value(p) && !option_value(p) {
        p.error("missing the value of the option");
    }
    m.complete(p, K::COMMAND_OPTION.raw());
}

/// `x!=y`, `"a b">5`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, w::command_option(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 20nat,
)]
fn comparison(p: &mut Parser<'_>) {
    proof! {
        w::lemma_name_end(p@.toks, p@.pos);
    }
    let m = p.start();
    option_name(p);
    p.bump();
    if !option_value(p) {
        p.error("missing the value of the comparison");
    }
    m.complete(p, K::COMPARISON.raw());
}

/// A command the catalog knows, or none it knows: the name and loose
/// arguments. The commands that need arguments say so when there are none.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::IDENT) && name@ == old(p)@.toks[old(p)@.pos].text,
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::catalog(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 40nat,
)]
pub(super) fn catalog_or_unknown(p: &mut Parser<'_>, name: &str) {
    let known = is_catalogued(name);
    let m = p.start();
    if known {
        leaf(p, K::CATALOG_COMMAND_NAME, K::CATALOG_COMMAND_WORD);
    } else {
        leaf(p, K::IDENTIFIER, K::IDENT);
    }
    if is(name, "metasearch") {
        if search::starts_expression(p) {
            let list = p.start();
            search::search_expression_plain(p);
            list.complete(p, K::ARGUMENT_LIST.raw());
        }
    } else if is(name, "fieldformat") {
        let list = p.start();
        formatted(p);
        list.complete(p, K::ARGUMENT_LIST.raw());
    } else {
        argument_list(p, name);
    }
    // What no argument takes (`| a=b`: a name, then `=`) is left to the
    // pipeline, which reports it once and skips to the next pipe.
    let node = if known {
        K::CATALOG_COMMAND
    } else {
        K::UNKNOWN_COMMAND
    };
    m.complete(p, node.raw());
}

/// The assignment of `fieldformat`. What `eval` takes is read as `eval`'s; else the name is all
/// that is before the `=`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gr::formatted(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 35nat,
)]
fn formatted(p: &mut Parser<'_>) {
    if on(p, 0, K::MACRO_TOKEN) || expr::at_assignable(p) && on(p, 1, K::EQ) {
        proof! {
            if !p@.cut() && !g::on(p@.toks, p@.pos, K::MACRO_TOKEN) {
                gr::lemma_one_word_name(p@.toks, p@.pos);
            }
        }
        expr::item(p);
        return;
    }
    proof_decl! {
        let ghost t = p@.toks;
        let ghost at = p@.pos;
    }
    let m = p.start();
    if ends_format_name(p) {
        p.error("expected a field name");
    } else {
        let name = p.start();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                t == old(p)@.toks,
                at == old(p)@.pos,
                p@.follows(old(p)@),
                p@.level(old(p)@),
                p@.cut() || !gr::ends_format_name(t, at),
                p@.cut() || p@.errors == old(p)@.errors && at <= p@.pos && gr::format_name_end(t, at)
                    == gr::format_name_end(t, p@.pos),
            ensures
                p@.cut() || gr::ends_format_name(t, p@.pos),
            decreases p@.left(),
        ))]
        while !ends_format_name(p) {
            p.bump_as(K::IDENT.raw());
        }
        name.complete(p, K::FORMAT_NAME.raw());
    }
    if !eat(p, K::EQ) {
        p.error("expected `=`");
    } else if expr::expression(p).is_none() {
        p.error("expected an expression");
    }
    m.complete(p, K::FORMAT_ASSIGNMENT.raw());
}

/// Whether the name of a `fieldformat` ends here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        !r ==> p@.live(),
        p@.cut() || r == gr::ends_format_name(p@.toks, p@.pos),
)]
fn ends_format_name(p: &Parser<'_>) -> bool {
    proof! { reveal(super::lexed); }
    p.at_eof()
        || on(p, 0, K::EQ)
        || on(p, 0, K::PIPE)
        || on(p, 0, K::L_BRACKET)
        || on(p, 0, K::R_BRACKET)
}

/// The arguments of the command `name`, as one node when there are any.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gr::argument_list(old(p)@.toks, old(p)@.pos, name@)),
    decreases old(p)@.left(), 35nat,
)]
fn argument_list(p: &mut Parser<'_>, name: &str) {
    let clause = is(name, "inputcsv");
    if at_argument(p) && !(clause && kw(p, "where")) {
        let list = p.start();
        arguments(p, is(name, "transaction"), is_of_fields(name), clause);
        if clause {
            filtered(p);
        }
        list.complete(p, K::ARGUMENT_LIST.raw());
    } else if is_needy(name) {
        p.error("this command needs arguments");
    }
}

/// Whether `word` is one of the commands whose arguments are fields, which may have a wildcard.
#[verus_spec(r => ensures r == gr::of_fields(word@))]
fn is_of_fields(word: &str) -> bool {
    is(word, "convert")
        || is(word, "addtotals")
        || is(word, "addcoltotals")
        || is(word, "filldown")
        || is(word, "fieldsummary")
}

/// Whether `word` is one of the commands of the catalog that run with no argument.
#[verus_spec(r => ensures r == gr::optional(word@))]
fn is_optional(word: &str) -> bool {
    is(word, "makeresults")
        || is(word, "datamodel")
        || is(word, "loadjob")
        || is(word, "metasearch")
        || is(word, "mpreview")
        || is(word, "pivot")
        || is(word, "eventcount")
        || is(word, "dbinspect")
        || is(word, "walklex")
        || is(word, "searchtxn")
        || is(word, "addtotals")
        || is(word, "anomalydetection")
        || is(word, "filldown")
        || is(word, "convert")
        || is(word, "reltime")
        || is(word, "addinfo")
        || is(word, "xmlkv")
        || is(word, "extract")
        || is(word, "kv")
        || is(word, "erex")
        || is(word, "kvform")
        || is(word, "multikv")
        || is(word, "untable")
        || is(word, "tags")
        || is(word, "xpath")
        || is(word, "xmlunescape")
        || is(word, "format")
        || is(word, "union")
        || is(word, "reverse")
        || is(word, "cluster")
        || is(word, "outlier")
        || is(word, "fieldsummary")
        || is(word, "transpose")
        || is(word, "uniq")
        || is(word, "localop")
        || is(word, "noop")
        || is(word, "redistribute")
        || is(word, "require")
        || is(word, "collect")
        || is(word, "delete")
        || is(word, "sendemail")
        || is(word, "outputcsv")
        || is(word, "kmeans")
        || is(word, "highlight")
        || is(word, "history")
        || is(word, "geom")
        || is(word, "makecontinuous")
        || is(word, "localize")
        || is(word, "scrub")
        || is(word, "abstract")
        || is(word, "addcoltotals")
        || is(word, "anomalies")
        || is(word, "anomalousvalue")
        || is(word, "associate")
        || is(word, "bucketdir")
        || is(word, "correlate")
        || is(word, "diff")
        || is(word, "findtypes")
        || is(word, "folderize")
        || is(word, "geomfilter")
        || is(word, "iconify")
        || is(word, "meventcollect")
        || is(word, "msearch")
        || is(word, "outputtext")
        || is(word, "overlap")
        || is(word, "predict")
        || is(word, "rtorder")
        || is(word, "sendalert")
        || is(word, "tscollect")
        || is(word, "typelearner")
        || is(word, "typer")
}

/// Whether `word` is one of those that need an argument.
#[verus_spec(r => ensures r == gr::needy(word@))]
fn is_needy(word: &str) -> bool {
    is(word, "metadata")
        || is(word, "from")
        || is(word, "rest")
        || is(word, "inputcsv")
        || is(word, "gentimes")
        || is(word, "savedsearch")
        || is(word, "multisearch")
        || is(word, "set")
        || is(word, "top")
        || is(word, "rare")
        || is(word, "transaction")
        || is(word, "xyseries")
        || is(word, "contingency")
        || is(word, "mvcombine")
        || is(word, "sitop")
        || is(word, "sirare")
        || is(word, "timewrap")
        || is(word, "regex")
        || is(word, "replace")
        || is(word, "setfields")
        || is(word, "fieldformat")
        || is(word, "nomv")
        || is(word, "strcat")
        || is(word, "bin")
        || is(word, "bucket")
        || is(word, "rangemap")
        || is(word, "iplocation")
        || is(word, "fromjson")
        || is(word, "append")
        || is(word, "appendcols")
        || is(word, "appendpipe")
        || is(word, "selfjoin")
        || is(word, "return")
        || is(word, "map")
        || is(word, "concurrency")
        || is(word, "script")
        || is(word, "mcollect")
        || is(word, "accum")
        || is(word, "analyzefields")
        || is(word, "arules")
        || is(word, "autoregress")
        || is(word, "cofilter")
        || is(word, "delta")
        || is(word, "gauge")
        || is(word, "trendline")
        || is(word, "typeahead")
}

#[cfg(test)]
mod tests {
    use super::names_dataset;

    /// [`names_dataset`] is trusted by the proof: it is `grammar::rest::names_dataset`, which
    /// takes one `"` off the start and then one of the four types and its `:`, as written, over
    /// every text of up to five of the pieces that could make or break one.
    #[test]
    fn the_trusted_read_of_a_dataset_is_as_stated() {
        fn stated(text: &str) -> bool {
            let chars: Vec<char> = text.chars().collect();
            let name = match chars.split_first() {
                Some(('"', rest)) => rest,
                _ => &chars[..],
            };
            ["datamodel:", "lookup:", "inputlookup:", "savedsearch:"]
                .iter()
                .any(|of| {
                    let of: Vec<char> = of.chars().collect();
                    name.len() >= of.len() && name[..of.len()] == of[..]
                })
        }
        let pieces = [
            "\"",
            "'",
            ":",
            "x",
            " ",
            "é",
            "data",
            "model",
            "input",
            "lookup",
            "savedsearch",
            "Lookup",
        ];
        let mut texts = vec![String::new()];
        let mut last = texts.clone();
        for _ in 0..5 {
            last = last
                .iter()
                .flat_map(|head| pieces.iter().map(move |piece| format!("{head}{piece}")))
                .collect();
            texts.extend_from_slice(&last);
        }
        let mut named = 0;
        for text in &texts {
            assert_eq!(names_dataset(text), stated(text), "{text:?}");
            named += usize::from(stated(text));
        }
        assert!(named > 1000, "{named} of {} name a dataset", texts.len());

        for text in [
            "lookup:users",
            "\"savedsearch:x\"",
            "datamodel:",
            "\"inputlookup:t.csv",
            "datamodel:\"A.B\"",
        ] {
            assert!(names_dataset(text), "{text}");
        }
        for text in [
            "",
            "\"",
            "lookup",
            "lookups:users",
            "Lookup:users",
            "DATAMODEL:A",
            "\"\"lookup:users",
            "'lookup:users'",
            " lookup:users",
            "from:lookup:users",
        ] {
            assert!(!names_dataset(text), "{text}");
        }
    }
}
