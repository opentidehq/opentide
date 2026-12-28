//! The commands that take field lists and options: `table`, `fields`,
//! `rename`, `dedup`, `sort`, `head`, `tail`, `rex`, `fillnull`, `mvexpand`
//! and `makemv`. A list is entries separated by spaces or commas; Splunk
//! reads a comma as a separator, so it takes a doubled or trailing one.
//!
//! A name is every token up to a blank or a comma, as Splunk cuts the
//! arguments of these commands: `table sum(bytes)`, `fields a>b`.

use super::expr;
use super::search;
use super::stats::{
    at_call, at_field, at_name as at_a_name, at_option, at_quoted_name, at_stage_end,
    command_option, kw, list_commas, name_kind, name_leaf, option_name, option_value,
};
use super::{at_name, at_word, begin, close, eat, end, is, kind, leaf, on};
#[cfg(verus_keep_ghost)]
use super::{eats, lemma_kinds, ready, tried};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
#[cfg(verus_keep_ghost)]
use crate::grammar::table as gt;
#[cfg(verus_keep_ghost)]
use crate::grammar::words as w;
#[cfg(verus_keep_ghost)]
use crate::parser::expr::OR;
use crate::syntax::SyntaxKind as K;
use opentide_parse::Parser;
#[cfg(verus_keep_ghost)]
use opentide_parse::{group_follows, touching};
use vstd::prelude::*;

verus! {

broadcast use group_follows;

/// What no word goes on with. This and the next four say how far a token may be glued into a word
/// (see [`glue`]): each takes what the ones before it take.
pub const NO: u8 = 0;

/// In a name.
pub const NAME: u8 = 1;

/// In a name of `rename`.
pub const RENAMED: u8 = 2;

/// In a pattern without quotes.
pub const PATTERN: u8 = 3;

/// In parentheses.
pub const INSIDE: u8 = 4;

} // verus!

/// Whether `word` names a command of this module, in any case.
#[verus_spec(r => ensures r == gt::named(word@))]
pub(super) fn is_table_command(word: &str) -> bool {
    is(word, "table")
        || is(word, "fields")
        || is(word, "rename")
        || is(word, "dedup")
        || is(word, "sort")
        || is(word, "head")
        || is(word, "tail")
        || is(word, "rex")
        || is(word, "fillnull")
        || is(word, "mvexpand")
        || is(word, "makemv")
}

/// Reads the command at the current token, whose word is `name`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        name@ == old(p)@.toks[old(p)@.pos].text,
        gt::named(name@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::command(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 22nat,
)]
pub(super) fn command(p: &mut Parser<'_>, name: &str) {
    if is(name, "table") {
        table_command(p);
    } else if is(name, "fields") {
        fields_command(p);
    } else if is(name, "rename") {
        rename_command(p);
    } else if is(name, "dedup") {
        dedup_command(p);
    } else if is(name, "sort") {
        sort_command(p);
    } else if is(name, "head") {
        head_command(p);
    } else if is(name, "tail") {
        tail_command(p);
    } else if is(name, "rex") {
        rex_command(p);
    } else if is(name, "fillnull") {
        fillnull_command(p);
    } else if is(name, "mvexpand") {
        mvexpand_command(p);
    } else {
        makemv_command(p);
    }
}

/// `table`, at its word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        g::word(old(p)@.toks, old(p)@.pos, "table"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::table(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn table_command(p: &mut Parser<'_>) {
    let m = begin(p, K::TABLE_KW);
    if !field_list(p) {
        p.error("expected a field");
    }
    end(p, m, K::TABLE_COMMAND);
}

/// `fields`, at its word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        g::word(old(p)@.toks, old(p)@.pos, "fields"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::fields_command(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn fields_command(p: &mut Parser<'_>) {
    let m = begin(p, K::FIELDS_KW);
    if on(p, 0, K::MINUS) || on(p, 0, K::PLUS) {
        p.bump();
    }
    field_list(p);
    end(p, m, K::FIELDS_COMMAND);
}

/// `rename`, at its word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        g::word(old(p)@.toks, old(p)@.pos, "rename"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::renamings(old(p)@.toks, old(p)@.pos + 1, false)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn rename_command(p: &mut Parser<'_>) {
    let m = begin(p, K::RENAME_KW);
    rename(p);
    end(p, m, K::RENAME_COMMAND);
}

/// `dedup`, at its word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        g::word(old(p)@.toks, old(p)@.pos, "dedup"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::dedup(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn dedup_command(p: &mut Parser<'_>) {
    let m = begin(p, K::DEDUP_KW);
    dedup(p);
    end(p, m, K::DEDUP_COMMAND);
}

/// `sort`, at its word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        g::word(old(p)@.toks, old(p)@.pos, "sort"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::sort(old(p)@.toks, old(p)@.pos + 1, false, false)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn sort_command(p: &mut Parser<'_>) {
    let m = begin(p, K::SORT_KW);
    sort(p);
    end(p, m, K::SORT_COMMAND);
}

/// `head`, at its word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        g::word(old(p)@.toks, old(p)@.pos, "head"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::head(old(p)@.toks, old(p)@.pos + 1, false)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn head_command(p: &mut Parser<'_>) {
    let m = begin(p, K::HEAD_KW);
    head(p);
    end(p, m, K::HEAD_COMMAND);
}

/// `tail`, at its word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        g::word(old(p)@.toks, old(p)@.pos, "tail"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::tail(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn tail_command(p: &mut Parser<'_>) {
    let m = begin(p, K::TAIL_KW);
    tail(p);
    end(p, m, K::TAIL_COMMAND);
}

/// `rex`, at its word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        g::word(old(p)@.toks, old(p)@.pos, "rex"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::rex(old(p)@.toks, old(p)@.pos + 1, false)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn rex_command(p: &mut Parser<'_>) {
    let m = begin(p, K::REX_KW);
    rex(p);
    end(p, m, K::REX_COMMAND);
}

/// `fillnull`, at its word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        g::word(old(p)@.toks, old(p)@.pos, "fillnull"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::fillnull(old(p)@.toks, old(p)@.pos + 1)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn fillnull_command(p: &mut Parser<'_>) {
    let m = begin(p, K::FILLNULL_KW);
    fillnull(p);
    end(p, m, K::FILLNULL_COMMAND);
}

/// `mvexpand`, at its word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        g::word(old(p)@.toks, old(p)@.pos, "mvexpand"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::mvexpand(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn mvexpand_command(p: &mut Parser<'_>) {
    let m = begin(p, K::MVEXPAND_KW);
    mvexpand(p);
    end(p, m, K::MVEXPAND_COMMAND);
}

/// `makemv`, at its word.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::IDENT),
        g::word(old(p)@.toks, old(p)@.pos, "makemv"@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::makemv(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 21nat,
)]
fn makemv_command(p: &mut Parser<'_>) {
    let m = begin(p, K::MAKEMV_KW);
    makemv(p);
    end(p, m, K::MAKEMV_COMMAND);
}

// ---- Words that run on

/// In what the current token may be glued to the one before it: [`NAME`] in any word, [`RENAMED`],
/// [`PATTERN`] or [`INSIDE`] parentheses alone, and [`NO`] in none.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r != NO ==> p@.live(),
        p@.cut() || r == gt::glue(p@.toks, p@.pos),
)]
fn glue(p: &Parser<'_>) -> u8 {
    proof! {
        reveal(super::lexed);
        reveal_strlit("'");
        p.lemma_length();
    }
    // A quote alone, where there is a token: a parser that stalled has none.
    if p.current_text() == "'" && !p.at_eof() {
        return NAME;
    }
    match kind(p, 0) {
        K::IDENT
        | K::FIELD_WORD
        | K::NUMBER_TOKEN
        | K::SEARCH_WORD_TOKEN
        | K::CALL_WORD
        | K::GLOB_TOKEN
        | K::DYNAMIC_NAME
        | K::TOKEN_NAME
        | K::TEMPLATE_NAME
        | K::LT
        | K::GT
        | K::LT_GT
        | K::BANG
        | K::BANG_TILDE
        | K::PLUS
        | K::MINUS
        | K::STAR
        | K::SLASH
        | K::PERCENT
        | K::DOT => NAME,
        K::EQ | K::EQ2 | K::NE | K::LE | K::GE | K::EQ_GT | K::EQ_LT | K::PREFIX_FIELD => RENAMED,
        K::STRING_TOKEN => PATTERN,
        K::MACRO_TOKEN | K::TERM_TEXT_TOKEN => INSIDE,
        _ => NO,
    }
}

/// Whether the current token goes on with a word that takes what is glued up to `most`, inside
/// parentheses (`inside`) or not.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || forall|depth: int|
            inside == (depth > 0) ==> r == #[trigger] gt::goes_on(p@.toks, p@.pos, depth, most),
)]
fn goes_on(p: &Parser<'_>, inside: bool, most: u8) -> bool {
    if on(p, 0, K::L_PAREN) {
        return true;
    }
    if inside && on(p, 0, K::R_PAREN) {
        return true;
    }
    let glue = glue(p);
    glue != NO && (inside || glue <= most)
}

/// What a word that runs on is made of, for its node.
#[verus_verify]
#[derive(Clone, Copy)]
struct Word {
    /// It is one token.
    single: bool,
    /// It has a wildcard.
    wild: bool,
}

/// Reads the word at the current token, to the first blank or comma: `sum(b)`, `a>b`,
/// `count(eval(a=1))`. `most` says what it takes outside of parentheses.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::run(old(p)@.toks, old(p)@.pos, most)),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn run(p: &mut Parser<'_>, most: u8) -> Word {
    proof! { p.lemma_length(); }
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gt::run(t, p@.pos, most);
    }
    let mut word = Word {
        single: true,
        wild: on(p, 0, K::GLOB_TOKEN),
    };
    let mut depth: usize = 0;
    if on(p, 0, K::L_PAREN) {
        depth = 1;
    }
    let kind = name_kind(p.current());
    p.bump_as(kind);
    proof! { p.lemma_length(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            begun.cut() || begun.live(),
            0 <= begun.pos,
            t == begun.toks,
            t.len() <= usize::MAX,
            whole == gt::run(t, begun.pos, most),
            p@.follows(begun),
            p@.level(begun),
            begun.live() ==> p@.left() < begun.left(),
            p@.live() ==> depth <= p@.pos,
            p@.cut() || p@.errors == begun.errors && begun.pos < p@.pos && whole == gt::run_on(
                t,
                p@.pos,
                depth as int,
                most,
            ),
        ensures
            p@.cut() || whole == if depth == 0 {
                Some(p@.pos)
            } else {
                None::<int>
            },
        decreases p@.left(),
    ))]
    while p.touches_previous() && goes_on(p, depth > 0, most) {
        proof! {
            p.lemma_length();
            assert(depth <= p@.pos < t.len());
        }
        proof_decl! {
            let ghost at = p@.pos;
            let ghost was = depth as int;
        }
        proof! {
            if !p@.cut() {
                assert(gt::goes_on(t, at, was, most));
                assert(touching(t, at - 1));
                assert(gt::run_on(t, at, was, most) == gt::run_on(
                    t,
                    at + 1,
                    gt::deeper(t, at, was),
                    most,
                ));
            }
        }
        if on(p, 0, K::L_PAREN) {
            depth += 1;
        } else if on(p, 0, K::R_PAREN) {
            depth = depth.saturating_sub(1);
        } else if on(p, 0, K::GLOB_TOKEN) || on(p, 0, K::STAR) {
            word.wild = true;
        }
        let kind = name_kind(p.current());
        p.bump_as(kind);
        word.single = false;
        proof! {
            if !p@.cut() {
                assert(p@.pos == at + 1);
                assert(depth as int == gt::deeper(t, at, was));
            }
        }
    }
    if depth > 0 {
        p.error("a blank or a comma ends this name before its `)`: write it in double quotes");
    }
    word
}

/// A name with what is glued to it, as one node: a wildcard where it has one.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::run(old(p)@.toks, old(p)@.pos, most)),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn name(p: &mut Parser<'_>, most: u8) {
    let m = p.start();
    let word = run(p, most);
    let node = if word.wild { K::GLOB } else { K::IDENTIFIER };
    m.complete(p, node.raw());
}

// ---- Fields

/// A name, wildcard, quoted name or macro, as a node. `false` when the
/// current token is none.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, gt::field_name(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == gt::field_at(old(p)@.toks, old(p)@.pos),
)]
fn field_name(p: &mut Parser<'_>) -> bool {
    if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else if on(p, 0, K::MACRO_TOKEN) {
        search::macro_call(p);
    } else if at_field(p) || on(p, 0, K::GLOB_TOKEN) {
        name(p, NAME);
    } else {
        return false;
    }
    true
}

/// `a, b*, "c"`: one or more fields, with any number of commas before,
/// between and after them, as Splunk takes them (#5084).
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.cut() || match gt::fields(old(p)@.toks, old(p)@.pos, false) {
            Some((e, any)) => final(p)@.errors == old(p)@.errors && final(p)@.pos == e && r == any,
            None => final(p)@.errors.len() > old(p)@.errors.len(),
        },
)]
fn field_list(p: &mut Parser<'_>) -> bool {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gt::fields(t, p@.pos, false);
    }
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gt::fields(t, begun.pos, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gt::fields(t, p@.pos, any)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == Some((p@.pos, any))
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    loop {
        if on(p, 0, K::COMMA) {
            p.bump();
        } else if field_name(p) {
            any = true;
        } else {
            break;
        }
    }
    any
}

// ---- `rename`

/// Whether a name that `rename` takes starts here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gt::renamed_at(p@.toks, p@.pos),
)]
fn at_renamed(p: &Parser<'_>) -> bool {
    at_field(p)
        || on(p, 0, K::GLOB_TOKEN)
        || on(p, 0, K::STRING_TOKEN)
        || on(p, 0, K::MACRO_TOKEN)
        || on(p, 0, K::PREFIX_FIELD)
}

/// The old name or the new one, or a macro that stands for it. `false`, with nothing read, when
/// none starts here.
///
/// A quoted name may run on with no space, as Splunk reads one word: `"Processes".*` is the
/// wildcard `Processes.*` (ESCU's searches write it through `drop_dm_object_name("Processes")`,
/// which renames `$object$.* AS *`).
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, gt::renamed(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == gt::renamed_at(old(p)@.toks, old(p)@.pos),
)]
fn renamed(p: &mut Parser<'_>) -> bool {
    if !at_renamed(p) {
        return false;
    }
    read_renamed(p);
    true
}

/// The name that starts here, for [`renamed`] and for [`renaming`], which know that one does.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.live(),
        old(p)@.cut() || gt::renamed_at(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::renamed(old(p)@.toks, old(p)@.pos)),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn read_renamed(p: &mut Parser<'_>) {
    if on(p, 0, K::MACRO_TOKEN) {
        search::macro_call(p);
    } else if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
        if p.touches_previous() && goes_on(p, false, RENAMED) {
            name(p, RENAMED);
        }
    } else {
        name(p, RENAMED);
    }
}

/// Whether token `n` from here ends its word: `as"b"` is one word, and no `as`. A macro may start
/// with a blank.
#[verus_spec(r =>
    requires
        ready(*p),
        n <= 1,
    ensures
        p@.cut() || r == gt::ends_word(p@.toks, p@.pos + n),
)]
fn ends_word(p: &Parser<'_>, n: usize) -> bool {
    !p.touches(n)
        || on(p, n + 1, K::COMMA)
        || on(p, n + 1, K::MACRO_TOKEN)
        || on(p, n + 1, K::PIPE)
        || on(p, n + 1, K::R_BRACKET)
        || on(p, n + 1, K::R_PAREN)
}

/// Whether the arrow `->` stands here by itself: in `a->b` it is part of a name.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gt::arrow(p@.toks, p@.pos),
)]
fn at_arrow(p: &Parser<'_>) -> bool {
    proof! { reveal_strlit("-"); }
    p.current_text() == "-" && on(p, 1, K::GT) && p.touches(0) && ends_word(p, 1)
}

/// `as`, `to` or `->` between two names. `false`, with nothing read, when none is here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || final(p)@.errors == old(p)@.errors && final(p)@.pos == old(p)@.pos
            + gt::separator(old(p)@.toks, old(p)@.pos) && r == (gt::separator(old(p)@.toks, old(p)@.pos) > 0),
)]
fn separator(p: &mut Parser<'_>) -> bool {
    if (kw(p, "as") || kw(p, "to")) && ends_word(p, 0) {
        p.bump_as(K::AS_KW.raw());
    } else if at_arrow(p) {
        p.bump_as(K::AS_KW.raw());
        p.bump_as(K::AS_KW.raw());
    } else {
        return false;
    }
    true
}

/// `a as b`, `a to b`, `a -> b`. A macro may stand for all of it.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || gt::renamed_at(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::renaming(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
)]
fn renaming(p: &mut Parser<'_>) {
    let item = p.start();
    let unknown = on(p, 0, K::MACRO_TOKEN);
    read_renamed(p);
    list_commas(p, true);
    if separator(p) {
        list_commas(p, false);
        if !renamed(p) {
            p.error("expected a new name after `as`");
        }
    } else if unknown {
        item.abandon(p);
        return;
    } else {
        p.error("expected `as`");
    }
    item.complete(p, K::RENAME_ITEM.raw());
}

/// `rename a as b, DNS.* as *`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::renamings(old(p)@.toks, old(p)@.pos, false)),
)]
fn rename(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gt::renamings(t, p@.pos, false);
    }
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gt::renamings(t, begun.pos, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gt::renamings(t, p@.pos, any)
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
        proof! { w::lemma_comma_run(t, p@.pos); }
        list_commas(p, any);
        if !at_renamed(p) {
            break;
        }
        renaming(p);
        any = true;
    }
    if !any {
        p.error("expected a field to rename");
    }
}

// ---- `dedup` and `sort`

/// `keepevents`, `keepempty` and `consecutive` are keywords of `dedup`.
/// In another case than lower, the word is the option only with its `=`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r is Some ==> p@.live(),
        p@.cut() || (r is Some) == gt::dedup_option_at(p@.toks, p@.pos),
)]
fn dedup_keyword(p: &Parser<'_>) -> Option<K> {
    if !on(p, 0, K::IDENT) {
        return None;
    }
    let valued = at_option(p);
    if at_name(p, "keepevents") || valued && at_word(p, "keepevents") {
        Some(K::KEEPEVENTS_KW)
    } else if at_name(p, "keepempty") || valued && at_word(p, "keepempty") {
        Some(K::KEEPEMPTY_KW)
    } else if at_name(p, "consecutive") || valued && at_word(p, "consecutive") {
        Some(K::CONSECUTIVE_KW)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::dedup_option(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 1nat,
)]
fn dedup_option(p: &mut Parser<'_>, keyword: K) {
    let m = begin(p, keyword);
    if eat(p, K::EQ) {
        dedup_value(p);
    } else {
        p.error("expected `=`");
    }
    end(p, m, K::DEDUP_OPTION);
}

/// The value of an option of `dedup`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::dedup_value(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn dedup_value(p: &mut Parser<'_>) {
    // A boolean, which Splunk also takes as `1`, `0` and in quotes. Which name is one is the
    // analysis's business.
    if on(p, 0, K::IDENT) {
        expr::name_or_call(p);
    } else if on(p, 0, K::NUMBER_TOKEN) {
        leaf(p, K::NUMBER, K::NUMBER_TOKEN);
    } else if at_quoted_name(p) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        p.error("expected a value");
    }
}

/// `dedup [n] fields [sortby keys]`, with options anywhere.
#[verus_spec(
    requires
        ready(*old(p)),
        // The word of the command was read.
        old(p)@.cut() || old(p)@.pos > 0,
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::dedup(old(p)@.toks, old(p)@.pos - 1)),
    decreases old(p)@.left(), 6nat,
)]
fn dedup(p: &mut Parser<'_>) {
    dedup_fields(p);
    sorted_by(p);
}

/// The `sortby` of `dedup`, when it is here.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::sorted_by(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 5nat,
)]
fn sorted_by(p: &mut Parser<'_>) {
    if at_word(p, "sortby") {
        p.bump_as(K::SORTBY_KW.raw());
        sortby(p);
    }
}

/// The count, the options and the fields of `dedup`.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::dedup_fields(old(p)@.toks, old(p)@.pos, false, false)),
    decreases old(p)@.left(), 2nat,
)]
fn dedup_fields(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gt::dedup_fields(t, p@.pos, false, false);
    }
    let mut counted = false;
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gt::dedup_fields(t, begun.pos, false, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gt::dedup_fields(t, p@.pos, counted, any)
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
        if on(p, 0, K::COMMA) {
            p.bump();
        } else if let Some(keyword) = dedup_keyword(p) {
            dedup_option(p, keyword);
        } else if !counted && !any && on(p, 0, K::NUMBER_TOKEN) {
            leaf(p, K::NUMBER, K::NUMBER_TOKEN);
            counted = true;
        } else if at_word(p, "sortby") || !field_name(p) {
            break;
        } else {
            any = true;
        }
    }
    if !any {
        p.error("expected a field");
    }
}

/// One term of `sortby`, when one is here.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, gt::sort_term(old(p)@.toks, old(p)@.pos, any)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == (any && gt::dedup_option_at(old(p)@.toks, old(p)@.pos)
            || gt::key_at(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 3nat,
)]
fn sort_term(p: &mut Parser<'_>, any: bool) -> bool {
    let keyword = if any { dedup_keyword(p) } else { None };
    if let Some(keyword) = keyword {
        dedup_option(p, keyword);
        true
    } else {
        sort_item(p)
    }
}

/// The keys of `sortby`, and the options after the first.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::sortby(old(p)@.toks, old(p)@.pos, false)),
    decreases old(p)@.left(), 4nat,
)]
fn sortby(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gt::sortby(t, p@.pos, false);
    }
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gt::sortby(t, begun.pos, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gt::sortby(t, p@.pos, any)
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
        if on(p, 0, K::COMMA) {
            p.bump();
        } else if sort_term(p, any) {
            any = true;
        } else {
            break;
        }
    }
    if !any {
        p.error("expected a sort key");
    }
}

/// Whether a key's type and its parenthesis are here: `num(`. Any other name with a parenthesis is
/// a field's.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gt::typed(p@.toks, p@.pos),
)]
fn at_typed(p: &Parser<'_>) -> bool {
    at_call(p)
        && p.touches(0)
        && (at_word(p, "auto") || at_word(p, "num") || at_word(p, "str") || at_word(p, "ip"))
}

/// `+x`, `-x`, `x`, `"x y"`, `num(x)`; a sign wants its key.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r, gt::signed_key(old(p)@.toks, old(p)@.pos)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == gt::key_at(old(p)@.toks, old(p)@.pos),
    decreases old(p)@.left(), 2nat,
)]
fn sort_item(p: &mut Parser<'_>) -> bool {
    let m = p.start();
    let signed = on(p, 0, K::PLUS) || on(p, 0, K::MINUS);
    if signed {
        proof! { w::lemma_comma_run(p@.toks, p@.pos + 1); }
        p.bump();
        list_commas(p, false);
    }
    proof! {
        if gt::typed(p@.toks, p@.pos) {
            gt::lemma_typed_is_a_field(p@.toks, p@.pos);
        }
    }
    if at_typed(p) {
        expr::name_or_call(p);
    } else if at_field(p) {
        name(p, NAME);
    } else if at_quoted_name(p) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else if signed {
        p.error("expected a field after the sign");
    } else {
        m.abandon(p);
        return false;
    }
    m.complete(p, K::SORT_ITEM.raw());
    true
}

/// Whether `desc` or `d` is here: after a key it turns the order.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gt::turns(p@.toks, p@.pos),
)]
fn at_turn(p: &Parser<'_>) -> bool {
    kw(p, "desc") || kw(p, "d")
}

/// `sort [n] keys [desc]`, with options anywhere.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::sort(old(p)@.toks, old(p)@.pos, false, false)),
    decreases old(p)@.left(), 9nat,
)]
fn sort(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gt::sort(t, p@.pos, false, false);
    }
    let mut counted = false;
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gt::sort(t, begun.pos, false, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gt::sort(t, p@.pos, counted, any)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == if any && gt::turns(t, p@.pos) {
                    gt::options(t, p@.pos + 1)
                } else if any {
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
        if on(p, 0, K::COMMA) {
            p.bump();
        } else if at_option(p) {
            command_option(p);
        } else if !counted && !any && on(p, 0, K::NUMBER_TOKEN) {
            leaf(p, K::NUMBER, K::NUMBER_TOKEN);
            counted = true;
        } else if any && at_turn(p) || !sort_item(p) {
            break;
        } else {
            any = true;
        }
    }
    if !any {
        p.error("expected a sort key");
    } else if at_turn(p) {
        let keyword = if kw(p, "desc") { K::DESC_KW } else { K::D_KW };
        p.bump_as(keyword.raw());
        options(p);
    }
}

/// Options, with commas anywhere.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::options(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 8nat,
)]
fn options(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gt::options(t, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gt::options(t, begun.pos),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gt::options(t, p@.pos)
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
        if on(p, 0, K::COMMA) {
            p.bump();
        } else if at_option(p) {
            command_option(p);
        } else {
            break;
        }
    }
}

// ---- `head` and `tail`

/// Whether an option of `head` is here. Another name with a `=` is a comparison:
/// `head user="root"`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gt::head_option_at(p@.toks, p@.pos),
)]
fn at_head_option(p: &Parser<'_>) -> bool {
    at_option(p) && (at_word(p, "limit") || at_word(p, "null") || at_word(p, "keeplast"))
}

/// Whether the count of `head` is here: a number, but not where it starts the condition, as in
/// `head 1. > 0`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gt::counts(p@.toks, p@.pos),
)]
fn at_count(p: &Parser<'_>) -> bool {
    on(p, 0, K::NUMBER_TOKEN) && !on(p, 1, K::GT) && !(on(p, 1, K::DOT) && p.touches(0))
}

/// `head [n | expression]`, with options before it and after: `head null=t (count > 5)`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::head(old(p)@.toks, old(p)@.pos, false)),
    decreases old(p)@.left(), 21nat,
)]
fn head(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gt::head(t, p@.pos, false);
    }
    let mut until = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gt::head(t, begun.pos, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gt::head(t, p@.pos, until)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            p@.cut() || if p@.errors == begun.errors {
                whole == Some(p@.pos)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        // A condition or a count is read once, also where the parser gave up.
        decreases p@.left(), if until {
            0nat
        } else {
            1nat
        },
    ))]
    loop {
        if on(p, 0, K::COMMA) {
            p.bump();
        } else if at_head_option(p) {
            word_option(p);
        } else if until || at_stage_end(p) {
            break;
        } else if at_count(p) {
            leaf(p, K::NUMBER, K::NUMBER_TOKEN);
            until = true;
        } else if expr::expression(p).is_none() {
            break;
        } else {
            until = true;
        }
    }
}

/// An option of `head` or `rex`. Its value is one word: in `null=t (x > 5)` the parenthesis is the
/// condition, and in `offset_field=o (?<n>.)` the pattern.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || !g::on(old(p)@.toks, old(p)@.pos, K::STRING_TOKEN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::word_option(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 7nat,
)]
fn word_option(p: &mut Parser<'_>) {
    proof! { w::lemma_name_end(p@.toks, p@.pos); }
    let m = p.start();
    option_name(p);
    p.bump();
    if at_a_name(p) {
        name_leaf(p);
    } else if !option_value(p) {
        p.error("missing the value of the option");
    }
    m.complete(p, K::COMMAND_OPTION.raw());
}

/// `tail [n | limit=n]`.
#[verus_spec(
    requires
        ready(*old(p)),
        // The word of the command was read.
        old(p)@.cut() || old(p)@.pos > 0,
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::tail(old(p)@.toks, old(p)@.pos - 1)),
    decreases old(p)@.left(), 8nat,
)]
fn tail(p: &mut Parser<'_>) {
    proof! { w::lemma_comma_run(p@.toks, p@.pos); }
    list_commas(p, false);
    if at_word(p, "limit") && at_option(p) {
        command_option(p);
        list_commas(p, false);
    } else if on(p, 0, K::NUMBER_TOKEN) {
        leaf(p, K::NUMBER, K::NUMBER_TOKEN);
        list_commas(p, false);
    }
}

// ---- `rex`

/// `rex "pattern"`, with options before it and after.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::rex(old(p)@.toks, old(p)@.pos, false)),
    decreases old(p)@.left(), 8nat,
)]
fn rex(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gt::rex(t, p@.pos, false);
    }
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gt::rex(t, begun.pos, false),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gt::rex(t, p@.pos, any)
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
        if on(p, 0, K::COMMA) {
            p.bump();
        } else if at_option(p) && at_word(p, "field") {
            rex_field(p);
        } else if at_rex_option(p) {
            word_option(p);
        } else if !any && goes_on(p, false, PATTERN) {
            pattern(p);
            any = true;
        } else {
            break;
        }
    }
    if !any {
        p.error("expected a regular expression");
    }
}

/// `field=`, which names a field: a name or a quoted name.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || !g::on(old(p)@.toks, old(p)@.pos, K::STRING_TOKEN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::rex_field(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
)]
fn rex_field(p: &mut Parser<'_>) {
    proof! { w::lemma_name_end(p@.toks, p@.pos); }
    let m = p.start();
    name_leaf(p);
    p.bump();
    if at_a_name(p) || on(p, 0, K::GLOB_TOKEN) {
        name(p, NAME);
    } else if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        p.error("expected a field name");
    }
    m.complete(p, K::COMMAND_OPTION.raw());
}

/// Whether an option of `rex` is here, beside `field`. Another name with a `=` is a pattern:
/// `rex user="(?<name>.*)"`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gt::rex_option_at(p@.toks, p@.pos),
)]
fn at_rex_option(p: &Parser<'_>) -> bool {
    at_option(p) && (at_word(p, "mode") || at_word(p, "max_match") || at_word(p, "offset_field"))
}

/// The pattern: a string, or a word of nearly any characters, `(?<user>\w+)`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gt::run(old(p)@.toks, old(p)@.pos, PATTERN)),
        final(p)@.left() < old(p)@.left(),
)]
fn pattern(p: &mut Parser<'_>) {
    let m = p.start();
    let quoted = on(p, 0, K::STRING_TOKEN);
    let word = run(p, PATTERN);
    let node = if quoted && word.single {
        K::STR
    } else {
        K::SEARCH_WORD
    };
    m.complete(p, node.raw());
}

// ---- `fillnull`, `mvexpand` and `makemv`

/// `fillnull [value=x] [fields]`: everything optional.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::fillnull(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 8nat,
)]
fn fillnull(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gt::fillnull(t, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gt::fillnull(t, begun.pos),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gt::fillnull(t, p@.pos)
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
        if on(p, 0, K::COMMA) {
            p.bump();
        } else if at_option(p) {
            command_option(p);
        } else if !field_name(p) {
            break;
        }
    }
}

/// The one field of `mvexpand`, in quotes or not.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::expanded(old(p)@.toks, old(p)@.pos)),
)]
fn expanded(p: &mut Parser<'_>) {
    if at_field(p) {
        name(p, NAME);
    } else if on(p, 0, K::STRING_TOKEN) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        p.error("expected a field");
    }
}

/// `(field)` of `mvexpand`, with no blank inside: Splunk takes `( a )` for three words.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::enclosed(old(p)@.toks, old(p)@.pos)),
)]
fn enclosed(p: &mut Parser<'_>) {
    let glued = p.touches(0);
    p.bump();
    expanded(p);
    if !glued || on(p, 0, K::R_PAREN) && !p.touches_previous() {
        p.error("write no blank between the parentheses and the field");
    }
    close(p, K::R_PAREN, "missing `)`");
}

/// `mvexpand [options] field [options]`, `mvexpand(field)`.
#[verus_spec(
    requires
        ready(*old(p)),
        // The word of the command was read.
        old(p)@.cut() || old(p)@.pos > 0,
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::mvexpand(old(p)@.toks, old(p)@.pos - 1)),
    decreases old(p)@.left(), 10nat,
)]
fn mvexpand(p: &mut Parser<'_>) {
    options(p);
    expanded_options(p);
}

/// The field of `mvexpand` and the options after it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::expanded_options(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 9nat,
)]
fn expanded_options(p: &mut Parser<'_>) {
    expansion(p);
    options(p);
}

/// The field of `mvexpand`, in parentheses or not.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::expansion(old(p)@.toks, old(p)@.pos)),
)]
fn expansion(p: &mut Parser<'_>) {
    if on(p, 0, K::L_PAREN) {
        enclosed(p);
    } else {
        expanded(p);
    }
}

/// `makemv [delim="x"] [options] field`; `delim` is a keyword.
#[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
#[verus_spec(
    requires
        ready(*old(p)),
        // The word of the command was read.
        old(p)@.cut() || old(p)@.pos > 0,
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::makemv(old(p)@.toks, old(p)@.pos - 1)),
    decreases old(p)@.left(), 9nat,
)]
fn makemv(p: &mut Parser<'_>) {
    makemv_options(p);
    if at_field(p) {
        name(p, NAME);
    } else if at_quoted_name(p) {
        leaf(p, K::STR, K::STRING_TOKEN);
    } else {
        p.error("expected a field");
    }
    makemv_options(p);
}

/// Whether `delim` is here, a keyword of `makemv`. In another case than lower it is one only with
/// its `=`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == gt::delim_at(p@.toks, p@.pos),
)]
fn at_delim(p: &Parser<'_>) -> bool {
    at_name(p, "delim") || (at_word(p, "delim") && at_option(p))
}

/// The options of `makemv`, which stand before its field or after it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gt::makemv_options(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 8nat,
)]
fn makemv_options(p: &mut Parser<'_>) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gt::makemv_options(t, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gt::makemv_options(t, begun.pos),
            p@.follows(begun),
            p@.level(begun),
        invariant_except_break
            p@.cut() || if p@.errors == begun.errors {
                whole == gt::makemv_options(t, p@.pos)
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
        if on(p, 0, K::COMMA) {
            p.bump();
        } else if at_delim(p) {
            p.bump_as(K::DELIM_KW.raw());
            if !eat(p, K::EQ) {
                p.error("expected `=`");
            } else if !option_value(p) {
                p.error("expected a string");
            }
        } else if at_option(p) {
            command_option(p);
        } else {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::render;

    #[test]
    fn field_lists_take_commas_anywhere() {
        assert!(render("| table a, , b*, \"c\" `m`,").ends_with("--\n"));
        assert!(render("| table").contains("expected a field"));
        assert!(render("| fields - a, b").ends_with("--\n"));
        assert!(render("| fields").ends_with("--\n"));
    }

    /// Splunk 10.6.1 runs each of these (#5084).
    #[test]
    fn quoted_names_and_extra_commas() {
        for valid in [
            r#"| sort "Display Name""#,
            r#"| sort 0 - "Display Name", +b"#,
            r#"| sort -"Display Name" desc"#,
            "| sort a,",
            "| sort ,a,,b",
            "| dedup a, b,",
            "| dedup ,a sortby -b,,c,",
            "| table ,a",
            "| fields - ,a",
            "| rename ,a as b",
            "| mvexpand a,",
            r#"| makemv delim="," "Display Name""#,
            "| makemv a,",
            "| head 10,",
            "| spath a,",
            "| stats count by ,a",
            r#"| join "Display Name", b [ search c ]"#,
            r#"| regex "Display Name"="x""#,
            r#"| regex "Display Name"!="x""#,
            r#"| fieldformat "Display Name"="x""#,
        ] {
            let out = render(valid);
            assert!(out.ends_with("--\n"), "{valid}: {out}");
        }
        // Splunk runs these too, as something else than they say.
        for refused in [
            "| sort 'b c'",
            "| join 'b c' [ search c ]",
            "| stats count by a*",
            "| eval ,a=1",
            "| eval a=1,,b=2",
            "| table ,",
            "| sort ,",
        ] {
            let out = render(refused);
            assert!(!out.ends_with("--\n"), "{refused}: {out}");
        }
    }

    #[test]
    fn rename_dedup_sort_and_the_small_ones() {
        assert!(render("| rename a as b, DNS.* as *").ends_with("--\n"));
        assert!(render("| rename a").contains("expected `as`"));
        // A quoted name with the rest of the word glued to it, as ESCU's
        // `drop_dm_object_name("Processes")` expands: one name to Splunk.
        for glued in [
            r#"| rename "Processes".* AS *"#,
            r#"| rename "Web".* as *, a.* as "b".*"#,
        ] {
            let out = render(glued);
            assert!(out.ends_with("--\n"), "{glued}: {out}");
        }
        // A name glued on is the rest of the word too; `as` with a space is still the keyword.
        assert!(render(r#"| rename "a"b as c"#).ends_with("--\n"));
        // Glued to the quote, `as` is a part of the name, as to Splunk.
        assert!(render(r#"| rename "a"as c"#).contains("expected `as`"));
        // With a space it is two names, the second without its `as`.
        assert!(render(r#"| rename "Processes" .* AS *"#).contains("expected `as`"));
        assert!(render("| dedup 2 keepempty=true a b sortby -c").ends_with("--\n"));
        // An option's value is a name, a number or a text: which is a boolean, the analysis says.
        assert!(render("| dedup keepevents=x a").ends_with("--\n"));
        assert!(render("| dedup keepevents=1 a sortby b, keepempty=\"t\" c").ends_with("--\n"));
        assert!(render("| dedup keepevents=a-b a").contains("expected a value"));
        assert!(render("| sort 0 -a, +b num(c) desc").ends_with("--\n"));
        assert!(render("| sort limit=0 a d").ends_with("--\n"));
        assert!(render("| head 5 keeplast=t").ends_with("--\n"));
        assert!(render("| rex field=_raw max_match=0 \"(?<x>.)\"").ends_with("--\n"));
        assert!(render("| rex field=_raw").contains("expected a regular expression"));
        assert!(render("| fillnull value=0 a b").ends_with("--\n"));
        assert!(render("| mvexpand(x)").ends_with("--\n"));
        assert!(render("| mvexpand \"t{}\" limit=2").ends_with("--\n"));
        assert!(render("| makemv delim=\",\" x").ends_with("--\n"));
    }
}
