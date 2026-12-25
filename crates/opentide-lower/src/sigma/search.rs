//! A rule's searches, and its conditions over them, as predicates.
use opentide_core::ByteSpan;
use opentide_core::datasets::glob_matches;
use opentide_sigma::rule::{Condition, Expr, Of, Search};
use vstd::prelude::*;

use super::comes::ask_event;
#[cfg(verus_keep_ghost)]
use super::comes::{comes, condition_say};
use super::entry::put;
use super::field::{field, plain_keywords};
#[cfg(verus_keep_ghost)]
use super::meaning;
use crate::form::{Predicate, Why};
use crate::session::Session;
use crate::words::Dialect;

/// The most searches that the names and patterns of a rule's conditions may stand for. Past it,
/// each condition is a box.
const MOST: usize = 2_000;

/// How deep the operators of a condition may nest: a module nests 64 levels, and each operator
/// takes two. Past it, what is inside is a box.
pub(super) const DEEP: usize = 12;

/// How deep the lists of a search may. Past it, what is inside is a box.
const LISTS: usize = 4;

/// The conditions of a rule or a filter, each as a predicate.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@.len() == all@.len(),
        forall|i: int| 0 <= i < r@.len() ==> comes(#[trigger] r@[i], dialect, condition_say(searches@, all@, i)),
        final(s).named() == old(s).named(),
)]
pub(super) fn conditions(
    s: &mut Session<'_>,
    dialect: Dialect,
    searches: &[Search],
    all: &[Condition],
) -> Vec<Predicate> {
    let many = too_many(searches, all);
    let mut out = Vec::with_capacity(all.len());
    let mut n = 0;
    while n < all.len() {
        out.push(if many {
            ask_event(s, "condition", Why::Unsupported, all[n].at)
        } else {
            expression(s, dialect, searches, &all[n].expr, 0)
        });
        n += 1;
    }
    out
}

/// Whether the conditions of a rule stand for more searches than are lowered.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::too_many(searches@, all@),
)]
pub(super) fn too_many(searches: &[Search], all: &[Condition]) -> bool {
    let mut room = MOST;
    let mut n = 0;
    while n < all.len() {
        match room_after(searches, &all[n].expr, room) {
            Some(left) => room = left,
            None => return true,
        }
        n += 1;
    }
    false
}

/// How many more searches there is room for after those of an expression; `None` for too many.
fn room_after(searches: &[Search], of: &Expr, room: usize) -> Option<usize> {
    match of {
        Expr::Or(_, parts) | Expr::And(_, parts) => {
            let mut room = room;
            let mut n = 0;
            while n < parts.len() {
                room = room_after(searches, &parts[n], room)?;
                n += 1;
            }
            Some(room)
        }
        Expr::Not(_, part) => room_after(searches, part, room),
        Expr::Selector { pattern, .. } => {
            room.checked_sub(reached(searches, pattern.as_deref()).len())
        }
        Expr::Name(_) => room.checked_sub(1),
        Expr::Unread(_) => Some(room),
    }
}

/// The searches that a pattern reaches, by their places: every one for `them`, and one that starts
/// with `_` only for a pattern that does.
pub(super) fn reached(searches: &[Search], pattern: Option<&str>) -> Vec<usize> {
    let mut out = Vec::new();
    let mut n = 0;
    while n < searches.len() {
        if reaches(pattern, &searches[n].name.text) {
            out.push(n);
        }
        n += 1;
    }
    out
}

/// Whether a pattern reaches a search identifier.
fn reaches(pattern: Option<&str>, name: &str) -> bool {
    match pattern {
        None => !is_hidden(name),
        Some(pattern) => glob_matches(pattern, name) && (!is_hidden(name) || is_hidden(pattern)),
    }
}

/// Whether a name starts with `_`.
fn is_hidden(name: &str) -> bool {
    name.starts_with('_')
}

/// The first search of a name, by its place.
pub(super) fn first(searches: &[Search], name: &str) -> Option<usize> {
    let mut n = 0;
    while n < searches.len() {
        if searches[n].name.text == name {
            return Some(n);
        }
        n += 1;
    }
    None
}

/// An expression over the search identifiers.
fn expression(
    s: &mut Session<'_>,
    dialect: Dialect,
    searches: &[Search],
    of: &Expr,
    deep: usize,
) -> Predicate {
    match of {
        Expr::Or(at, _) | Expr::And(at, _) | Expr::Not(at, _) if deep >= DEEP => {
            ask_event(s, "condition", Why::Unsupported, *at)
        }
        Expr::Or(at, parts) => {
            let made = expressions(s, dialect, searches, parts, deep + 1);
            put(s, Predicate::some_of(made), *at)
        }
        Expr::And(at, parts) => {
            let made = expressions(s, dialect, searches, parts, deep + 1);
            put(s, Predicate::all(made), *at)
        }
        Expr::Not(at, part) => {
            let made = expression(s, dialect, searches, part, deep + 1);
            put(s, Predicate::not(made), *at)
        }
        Expr::Name(name) => match first(searches, &name.text) {
            Some(n) => named(s, dialect, &searches[n], name.at),
            None => ask_event(s, &name.text, Why::Unresolved, name.at),
        },
        Expr::Selector { at, every, pattern } => {
            selected(s, dialect, searches, pattern.as_deref(), *every, *at)
        }
        Expr::Unread(at) => ask_event(s, "condition", Why::Unsupported, *at),
    }
}

/// The parts of an operator.
fn expressions(
    s: &mut Session<'_>,
    dialect: Dialect,
    searches: &[Search],
    parts: &[Expr],
    deep: usize,
) -> Vec<Predicate> {
    let mut out = Vec::with_capacity(parts.len());
    let mut n = 0;
    while n < parts.len() {
        out.push(expression(s, dialect, searches, &parts[n], deep));
        n += 1;
    }
    out
}

/// `1 of ...` and `all of ...`.
fn selected(
    s: &mut Session<'_>,
    dialect: Dialect,
    searches: &[Search],
    pattern: Option<&str>,
    every: bool,
    at: ByteSpan,
) -> Predicate {
    let found = reached(searches, pattern);
    if found.is_empty() {
        return ask_event(s, pattern.unwrap_or("them"), Why::Unresolved, at);
    }
    let mut made = Vec::with_capacity(found.len());
    let mut n = 0;
    while n < found.len() {
        made.push(named(s, dialect, &searches[found[n]], at));
        n += 1;
    }
    if made.len() == 1
        && let Some(one) = made.pop()
    {
        return one;
    }
    let made = if every {
        Predicate::all(made)
    } else {
        Predicate::some_of(made)
    };
    put(s, made, at)
}

/// What a search identifier stands for, where a condition names it.
fn named(s: &mut Session<'_>, dialect: Dialect, of: &Search, at: ByteSpan) -> Predicate {
    s.enter(&of.name.text, at, "query");
    let made = search(s, dialect, &of.of, 0);
    s.leave();
    made
}

/// What a search looks for.
fn search(s: &Session<'_>, dialect: Dialect, of: &Of, deep: usize) -> Predicate {
    match of {
        Of::Every(at, fields) => {
            if fields.len() == 1 {
                return field(s, dialect, &fields[0]);
            }
            let mut made = Vec::with_capacity(fields.len());
            let mut n = 0;
            while n < fields.len() {
                made.push(field(s, dialect, &fields[n]));
                n += 1;
            }
            put(s, Predicate::all(made), *at)
        }
        Of::Either(at, items) => {
            if items.len() == 1 {
                return search(s, dialect, &items[0], deep);
            }
            if deep >= LISTS && items.len() > 1 {
                return ask_event(s, "search", Why::Unsupported, *at);
            }
            let mut made = Vec::with_capacity(items.len());
            let mut n = 0;
            while n < items.len() {
                made.push(search(s, dialect, &items[n], deep + 1));
                n += 1;
            }
            put(s, Predicate::some_of(made), *at)
        }
        Of::Keywords(at, values) => plain_keywords(s, values, *at),
        Of::Unread(at) => ask_event(s, "search", Why::Unsupported, *at),
    }
}
