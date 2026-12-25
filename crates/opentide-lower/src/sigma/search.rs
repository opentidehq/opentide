//! A rule's searches, and its conditions over them, as predicates.
use opentide_core::ByteSpan;
use opentide_core::datasets::glob_matches;
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::Field;
use opentide_sigma::rule::{Condition, Expr, Of, Search};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::comes::_VERUS_VERIFIED_ask_event;
use super::comes::ask_event;
#[cfg(verus_keep_ghost)]
use super::comes::{
    Each, Says, all_say, any_say, comes, condition_say, each_comes, entry_say, expression_say,
    lemma_comes_all, lemma_comes_any, lemma_comes_not, lemma_comes_put, lemma_comes_wider,
    lemma_one_of, list_say, nth_say, outcomes, product_say, search_say, the_event, turned,
};
use super::entry::put;
#[cfg(verus_keep_ghost)]
use super::field::_VERUS_VERIFIED_plain_keywords;
use super::field::{field, plain_keywords};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, event, product_says};
use crate::form::{Predicate, Why};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, all_of, any_of};
use crate::words::Dialect;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

/// The most searches that the names and patterns of a rule's conditions may stand for. Past it,
/// each condition is a box.
#[verus_verify]
const MOST: usize = 2_000;

/// How deep the operators of a condition may nest: a module nests 64 levels, and each operator
/// takes two. Past it, what is inside is a box.
#[verus_verify]
pub(super) const DEEP: usize = 12;

/// How deep the lists of a search may. Past it, what is inside is a box.
#[verus_verify]
const LISTS: usize = 4;

/// The conditions of a rule or a filter, each as a predicate.
#[verus_spec(r =>
    ensures
        r@.len() == all@.len(),
        forall|i: int|
            0 <= i < r@.len() ==> comes(
                #[trigger] r@[i],
                dialect,
                condition_say(searches@, all@, i),
            ),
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
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            out@.len() == n,
            many == meaning::too_many(searches@, all@),
            forall|i: int|
                0 <= i < n ==> comes(
                    #[trigger] out@[i],
                    dialect,
                    condition_say(searches@, all@, i),
                ),
            s.named() == old(s).named(),
        decreases all@.len() - n
    ))]
    while n < all.len() {
        let one = if many {
            proof_with!(Ghost(dialect));
            let one = ask_event(s, "condition", Why::Unsupported, all[n].at);
            proof! {
                let says = condition_say(searches@, all@, n as int);
                lemma_of_the_event(one, dialect, "condition"@, says);
            }
            one
        } else {
            let one = expression(s, dialect, searches, &all[n].expr, 0);
            proof! {
                let from = expression_say(searches@, all@[n as int].expr, 0);
                lemma_comes_wider(one, dialect, from, condition_say(searches@, all@, n as int));
            }
            one
        };
        out.push(one);
        n += 1;
    }
    out
}

/// Whether the conditions of a rule stand for more searches than are lowered.
#[verus_spec(r =>
    ensures
        r == meaning::too_many(searches@, all@),
)]
pub(super) fn too_many(searches: &[Search], all: &[Condition]) -> bool {
    let mut room = MOST;
    let mut n = 0;
    proof_decl! { let ghost counts = of_conditions(searches@, all@); }
    proof! {
        lemma_too_many(searches@, all@);
        assert(counts.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            counts == of_conditions(searches@, all@),
            meaning::too_many(searches@, all@) == (meaning::sum_of(counts) > MOST),
            meaning::sum_of(counts.take(n as int)) + room == MOST,
        decreases all@.len() - n
    ))]
    while n < all.len() {
        proof! {
            lemma_sum_step(counts, n as int);
            lemma_sum_prefix(counts, n + 1);
        }
        match room_after(searches, &all[n].expr, room) {
            Some(left) => room = left,
            None => return true,
        }
        n += 1;
    }
    proof! { assert(counts.take(n as int) =~= counts); }
    false
}

/// How many more searches there is room for after those of an expression; `None` for too many.
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_spec(r =>
    ensures
        match r {
            Some(left) => left + meaning::stands_for_many(searches@, *of) == room,
            None => meaning::stands_for_many(searches@, *of) > room,
        },
    decreases of,
)]
fn room_after(searches: &[Search], of: &Expr, room: usize) -> Option<usize> {
    match of {
        Expr::Or(_, parts) | Expr::And(_, parts) => {
            proof_decl! { let ghost (given, counts) = (room, of_parts(searches@, parts@)); }
            proof! {
                lemma_of_parts(searches@, *of, *parts);
                assert(counts.take(0) =~= Seq::empty());
            }
            let mut room = room;
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= parts@.len(),
                    counts == of_parts(searches@, parts@),
                    meaning::stands_for_many(searches@, *of) == meaning::sum_of(counts),
                    meaning::sum_of(counts.take(n as int)) + room == given,
                decreases parts@.len() - n
            ))]
            while n < parts.len() {
                proof! {
                    lemma_sum_step(counts, n as int);
                    lemma_sum_prefix(counts, n + 1);
                }
                room = room_after(searches, &parts[n], room)?;
                n += 1;
            }
            proof! { assert(counts.take(n as int) =~= counts); }
            Some(room)
        }
        Expr::Not(_, part) => room_after(searches, part, room),
        Expr::Selector { pattern, .. } => {
            room.checked_sub(reached(searches, borrowed(pattern.as_ref())).len())
        }
        Expr::Name(_) => room.checked_sub(1),
        Expr::Unread(_) => Some(room),
    }
}

/// The pattern of a selector, borrowed.
#[verus_spec(r =>
    ensures
        pattern_text(r) == meaning::pattern_of(match pattern {
            Some(pattern) => Some(*pattern),
            None => None,
        }),
)]
fn borrowed(pattern: Option<&String>) -> Option<&str> {
    // The prover has no contract for `Option::as_deref`.
    match pattern {
        Some(pattern) => Some(pattern.as_str()),
        None => None,
    }
}

/// The searches that a pattern reaches, by their places: every one for `them`, and one that starts
/// with `_` only for a pattern that does.
#[verus_spec(r =>
    ensures
        r@.len() == meaning::reached(searches@, pattern_text(pattern)).len(),
        forall|i: int|
            0 <= i < r@.len() ==> {
                &&& (#[trigger] r@[i]) < searches@.len()
                &&& r@[i] == meaning::reached(searches@, pattern_text(pattern))[i]
            },
)]
pub(super) fn reached(searches: &[Search], pattern: Option<&str>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut n = 0;
    proof! { assert(searches@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= searches@.len(),
            out@.len() == meaning::reached(searches@.take(n as int), pattern_text(pattern)).len(),
            forall|i: int|
                0 <= i < out@.len() ==> {
                    &&& (#[trigger] out@[i]) < n
                    &&& out@[i]
                        == meaning::reached(searches@.take(n as int), pattern_text(pattern))[i]
                },
        decreases searches@.len() - n
    ))]
    while n < searches.len() {
        proof! { assert(searches@.take(n + 1).drop_last() =~= searches@.take(n as int)); }
        if reaches(pattern, &searches[n].name.text) {
            out.push(n);
        }
        n += 1;
    }
    proof! { assert(searches@.take(n as int) =~= searches@); }
    out
}

/// Whether a pattern reaches a search identifier.
#[verus_spec(r =>
    ensures
        r == meaning::reaches(pattern_text(pattern), name@),
)]
fn reaches(pattern: Option<&str>, name: &str) -> bool {
    match pattern {
        None => !is_hidden(name),
        Some(pattern) => glob_matches(pattern, name) && (!is_hidden(name) || is_hidden(pattern)),
    }
}

/// Whether a name starts with `_`.
#[verus_spec(r =>
    ensures
        r == (name@.len() > 0 && name@[0] == '_'),
)]
fn is_hidden(name: &str) -> bool {
    matches!(name.chars().next(), Some('_'))
}

/// The first search of a name, by its place.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => meaning::is_named(searches@, name@, n as int),
            None => forall|n: int| !meaning::is_named(searches@, name@, n),
        },
)]
pub(super) fn first(searches: &[Search], name: &str) -> Option<usize> {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= searches@.len(),
            forall|i: int| 0 <= i < n ==> (#[trigger] searches@[i]).name.text@ != name@,
        decreases searches@.len() - n
    ))]
    while n < searches.len() {
        if searches[n].name.text.as_str() == name {
            return Some(n);
        }
        n += 1;
    }
    None
}

/// An expression over the search identifiers.
#[verus_spec(r =>
    ensures
        comes(r, dialect, expression_say(searches@, *of, deep as nat)),
        final(s).named() == old(s).named(),
    decreases *of,
)]
fn expression(
    s: &mut Session<'_>,
    dialect: Dialect,
    searches: &[Search],
    of: &Expr,
    deep: usize,
) -> Predicate {
    proof_decl! { let ghost says = expression_say(searches@, *of, deep as nat); }
    match of {
        // An operator below the depth that is lowered: the prover takes no guard on `|`.
        Expr::Or(at, _) if deep >= DEEP => {
            proof_with!(Ghost(dialect), Ghost(says));
            unlowered(s, *at)
        }
        Expr::And(at, _) if deep >= DEEP => {
            proof_with!(Ghost(dialect), Ghost(says));
            unlowered(s, *at)
        }
        Expr::Not(at, _) if deep >= DEEP => {
            proof_with!(Ghost(dialect), Ghost(says));
            unlowered(s, *at)
        }
        Expr::Or(at, parts) => {
            let made = expressions(s, dialect, searches, parts, deep + 1);
            proof_decl! {
                let ghost made_are = made@;
                let ghost each = parts_say(searches@, parts@, (deep + 1) as nat);
            }
            let any = Predicate::some_of(made);
            let r = put(s, any, *at);
            proof! {
                lemma_parts_come(made_are, dialect, searches@, parts@, (deep + 1) as nat);
                lemma_comes_any(any, made_are, dialect, each);
                lemma_comes_put(r, any, dialect, any_say(made_are.len(), each));
                lemma_or(searches@, *of, *parts, deep as nat);
                lemma_comes_wider(r, dialect, any_say(made_are.len(), each), says);
            }
            r
        }
        Expr::And(at, parts) => {
            let made = expressions(s, dialect, searches, parts, deep + 1);
            proof_decl! {
                let ghost made_are = made@;
                let ghost each = parts_say(searches@, parts@, (deep + 1) as nat);
            }
            let all = Predicate::all(made);
            let r = put(s, all, *at);
            proof! {
                lemma_parts_come(made_are, dialect, searches@, parts@, (deep + 1) as nat);
                lemma_comes_all(all, made_are, dialect, each);
                lemma_comes_put(r, all, dialect, all_say(made_are.len(), each));
                lemma_and(searches@, *of, *parts, deep as nat);
                lemma_comes_wider(r, dialect, all_say(made_are.len(), each), says);
            }
            r
        }
        Expr::Not(at, part) => {
            let made = expression(s, dialect, searches, part, deep + 1);
            proof_decl! { let ghost from = expression_say(searches@, **part, (deep + 1) as nat); }
            proof_decl! { let ghost made_is = made; }
            let not = Predicate::not(made);
            let r = put(s, not, *at);
            proof! {
                lemma_comes_not(not, made_is, dialect, from);
                lemma_comes_put(r, not, dialect, turned(from));
                lemma_comes_wider(r, dialect, turned(from), says);
            }
            r
        }
        Expr::Name(name) => match first(searches, &name.text) {
            Some(n) => {
                let r = named(s, dialect, &searches[n], name.at);
                proof! {
                    lemma_name(searches@, *of, name.text@, n as int, deep as nat);
                    lemma_comes_wider(r, dialect, search_say(searches@[n as int].of, 0), says);
                }
                r
            }
            None => {
                proof_with!(Ghost(dialect));
                let r = ask_event(s, &name.text, Why::Unresolved, name.at);
                proof! { lemma_of_the_event(r, dialect, name.text@, says); }
                r
            }
        },
        Expr::Selector { at, every, pattern } => {
            proof_with!(Ghost(*of), Ghost(deep as nat));
            selected(
                s,
                dialect,
                searches,
                borrowed(pattern.as_ref()),
                *every,
                *at,
            )
        }
        Expr::Unread(at) => {
            proof_with!(Ghost(dialect), Ghost(says));
            unlowered(s, *at)
        }
    }
}

/// A part of a condition that is not lowered, as a product is asked about it.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
        Ghost(says): Ghost<Says>,
    requires
        forall|q: Asked| #[trigger] says(q) == product_says(q, "condition"@, seq![event(q)]),
    ensures
        comes(r, dialect, says),
)]
fn unlowered(s: &Session<'_>, at: ByteSpan) -> Predicate {
    proof_with!(Ghost(dialect));
    let r = ask_event(s, "condition", Why::Unsupported, at);
    proof! { lemma_of_the_event(r, dialect, "condition"@, says); }
    r
}

/// The parts of an operator.
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_spec(r =>
    ensures
        r@.len() == parts@.len(),
        forall|i: int|
            0 <= i < r@.len() ==> comes(
                #[trigger] r@[i],
                dialect,
                expression_say(searches@, parts@[i], deep as nat),
            ),
        final(s).named() == old(s).named(),
    decreases parts@,
)]
fn expressions(
    s: &mut Session<'_>,
    dialect: Dialect,
    searches: &[Search],
    parts: &[Expr],
    deep: usize,
) -> Vec<Predicate> {
    let mut out = Vec::with_capacity(parts.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            out@.len() == n,
            forall|i: int|
                0 <= i < n ==> comes(
                    #[trigger] out@[i],
                    dialect,
                    expression_say(searches@, parts@[i], deep as nat),
                ),
            s.named() == old(s).named(),
        decreases parts@.len() - n
    ))]
    while n < parts.len() {
        out.push(expression(s, dialect, searches, &parts[n], deep));
        n += 1;
    }
    out
}

/// `1 of ...` and `all of ...`.
#[verus_spec(r =>
    with
        Ghost(of): Ghost<Expr>,
        Ghost(deep): Ghost<nat>,
    requires
        of matches Expr::Selector { every: e, pattern: p, .. } && e == every
            && meaning::pattern_of(p) == pattern_text(pattern),
    ensures
        comes(r, dialect, expression_say(searches@, of, deep)),
        final(s).named() == old(s).named(),
)]
fn selected(
    s: &mut Session<'_>,
    dialect: Dialect,
    searches: &[Search],
    pattern: Option<&str>,
    every: bool,
    at: ByteSpan,
) -> Predicate {
    let found = reached(searches, pattern);
    proof_decl! {
        let ghost says = expression_say(searches@, of, deep);
        let ghost places = meaning::reached(searches@, pattern_text(pattern));
    }
    if found.is_empty() {
        let name = pattern.unwrap_or("them");
        proof_with!(Ghost(dialect));
        let r = ask_event(s, name, Why::Unresolved, at);
        proof! {
            lemma_selector(searches@, of, pattern_text(pattern), every, deep);
            lemma_of_the_event(r, dialect, name@, says);
        }
        return r;
    }
    if found.len() == 1 {
        let one = named(s, dialect, &searches[found[0]], at);
        proof! {
            lemma_selector(searches@, of, pattern_text(pattern), every, deep);
            lemma_selected_one(one, dialect, searches@, pattern_text(pattern), every, says);
        }
        return one;
    }
    let mut made = Vec::with_capacity(found.len());
    let mut n = 0;
    proof_decl! { let ghost each = picked_say(searches@, places); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= found@.len(),
            made@.len() == n,
            found@.len() == places.len(),
            forall|i: int|
                0 <= i < found@.len() ==> {
                    &&& (#[trigger] found@[i]) < searches@.len()
                    &&& found@[i] == places[i]
                },
            each == picked_say(searches@, places),
            forall|i: int| 0 <= i < n ==> comes(#[trigger] made@[i], dialect, nth_say(each, i)),
            s.named() == old(s).named(),
        decreases found@.len() - n
    ))]
    while n < found.len() {
        let one = named(s, dialect, &searches[found[n]], at);
        proof! {
            let from = search_say(searches@[places[n as int]].of, 0);
            lemma_comes_wider(one, dialect, from, nth_say(each, n as int));
        }
        made.push(one);
        n += 1;
    }
    proof_decl! { let ghost made_are = made@; }
    let joined = if every {
        Predicate::all(made)
    } else {
        Predicate::some_of(made)
    };
    let r = put(s, joined, at);
    proof! {
        lemma_selector(searches@, of, pattern_text(pattern), every, deep);
        let from = if every {
            lemma_comes_all(joined, made_are, dialect, each);
            all_say(made_are.len(), each)
        } else {
            lemma_comes_any(joined, made_are, dialect, each);
            any_say(made_are.len(), each)
        };
        lemma_comes_put(r, joined, dialect, from);
        lemma_selected_many(r, dialect, searches@, pattern_text(pattern), every, from, says);
    }
    r
}

/// What a search identifier stands for, where a condition names it.
#[verus_spec(r =>
    ensures
        comes(r, dialect, search_say(of.of, 0)),
        final(s).named() == old(s).named(),
)]
fn named(s: &mut Session<'_>, dialect: Dialect, of: &Search, at: ByteSpan) -> Predicate {
    s.enter(&of.name.text, at, "query");
    let made = search(s, dialect, &of.of, 0);
    s.leave();
    made
}

/// What a search looks for.
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_spec(r =>
    requires
        deep <= LISTS,
    ensures
        comes(r, dialect, search_say(*of, deep as nat)),
    decreases *of,
)]
#[expect(
    clippy::too_many_lines,
    reason = "one arm for each kind of search, each with its proof"
)]
fn search(s: &Session<'_>, dialect: Dialect, of: &Of, deep: usize) -> Predicate {
    // The lemmas below say what each kind of search says; the meaning itself is not needed here.
    verus_exec_expr! { { hide(meaning::search); hide(meaning::entry_says); } };
    proof_decl! { let ghost says = search_say(*of, deep as nat); }
    match of {
        Of::Every(at, fields) => {
            proof_decl! { let ghost each = entries_say(fields@); }
            if fields.len() == 1 {
                let r = field(s, dialect, &fields[0]);
                proof! { lemma_every_one(r, dialect, *of, *fields, deep as nat); }
                return r;
            }
            let mut made = Vec::with_capacity(fields.len());
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= fields@.len(),
                    made@.len() == n,
                    each == entries_say(fields@),
                    forall|i: int|
                        0 <= i < n ==> comes(#[trigger] made@[i], dialect, nth_say(each, i)),
                decreases fields@.len() - n
            ))]
            while n < fields.len() {
                let one = field(s, dialect, &fields[n]);
                proof! {
                    let from = entry_say(fields@[n as int]);
                    lemma_comes_wider(one, dialect, from, nth_say(each, n as int));
                }
                made.push(one);
                n += 1;
            }
            proof_decl! { let ghost made_are = made@; }
            let all = Predicate::all(made);
            let r = put(s, all, *at);
            proof! {
                lemma_comes_all(all, made_are, dialect, each);
                lemma_comes_put(r, all, dialect, all_say(made_are.len(), each));
                lemma_every(*of, *fields, deep as nat);
                lemma_comes_wider(r, dialect, all_say(made_are.len(), each), says);
            }
            r
        }
        Of::Either(at, items) => {
            if items.len() == 1 {
                let r = search(s, dialect, &items[0], deep);
                proof! { lemma_either_one(r, dialect, *of, *items, deep as nat); }
                return r;
            }
            if deep >= LISTS && items.len() > 1 {
                proof_with!(Ghost(dialect));
                let r = ask_event(s, "search", Why::Unsupported, *at);
                proof! {
                    reveal(meaning::search);
                    lemma_of_the_event(r, dialect, "search"@, says);
                }
                return r;
            }
            proof_decl! {
                let ghost below = if items@.len() > 1 { deep as nat + 1 } else { deep as nat };
                let ghost each = items_say(items@, below);
            }
            let mut made = Vec::with_capacity(items.len());
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= items@.len(),
                    made@.len() == n,
                    items@.len() != 1,
                    items@.len() > 1 ==> deep < LISTS && below == deep + 1,
                    each == items_say(items@, below),
                    forall|i: int|
                        0 <= i < n ==> comes(#[trigger] made@[i], dialect, nth_say(each, i)),
                decreases items@.len() - n
            ))]
            while n < items.len() {
                let one = search(s, dialect, &items[n], deep + 1);
                proof! {
                    let from = search_say(items@[n as int], below);
                    lemma_comes_wider(one, dialect, from, nth_say(each, n as int));
                }
                made.push(one);
                n += 1;
            }
            proof_decl! { let ghost made_are = made@; }
            let any = Predicate::some_of(made);
            let r = put(s, any, *at);
            proof! {
                lemma_comes_any(any, made_are, dialect, each);
                lemma_comes_put(r, any, dialect, any_say(made_are.len(), each));
                lemma_either_many(*of, *items, deep as nat, below);
                lemma_comes_wider(r, dialect, any_say(made_are.len(), each), says);
            }
            r
        }
        Of::Keywords(at, values) => {
            proof_with!(Ghost(dialect));
            let r = plain_keywords(s, values, *at);
            proof! {
                reveal(meaning::search);
                lemma_comes_wider(r, dialect, list_say(values@), says);
            }
            r
        }
        Of::Unread(at) => {
            proof_with!(Ghost(dialect));
            let r = ask_event(s, "search", Why::Unsupported, *at);
            proof! {
                reveal(meaning::search);
                lemma_of_the_event(r, dialect, "search"@, says);
            }
            r
        }
    }
}

verus! {

/// The text of a pattern that is borrowed.
pub(super) open spec fn pattern_text(pattern: Option<&str>) -> Option<Text> {
    match pattern {
        Some(pattern) => Some(pattern@),
        None => None,
    }
}

/// How many searches each condition stands for.
spec fn of_conditions(searches: Seq<Search>, all: Seq<Condition>) -> Seq<nat> {
    Seq::new(all.len(), |i: int| meaning::stands_for_many(searches, all[i].expr))
}

/// How many searches each part of an operator stands for.
spec fn of_parts(searches: Seq<Search>, parts: Seq<Expr>) -> Seq<nat> {
    Seq::new(parts.len(), |i: int| meaning::stands_for_many(searches, parts[i]))
}

// `meaning` writes the sequences it joins with closures of its own, which the prover takes for
// other sequences than those written here. That what has the same items joins to the same is said
// of every one, so that it is found for those too.
/// What `all` of the same outcomes comes to.
proof fn lemma_all_alike(of: Seq<May>)
    ensures
        forall|other: Seq<May>| alike(other, of) ==> #[trigger] all_of(other) == all_of(of),
{
    assert forall|other: Seq<May>| alike(other, of) implies #[trigger] all_of(other) == all_of(
        of,
    ) by {
        assert(other =~= of);
    }
}

/// What `any` of the same outcomes comes to.
proof fn lemma_any_alike(of: Seq<May>)
    ensures
        forall|other: Seq<May>| alike(other, of) ==> #[trigger] any_of(other) == any_of(of),
{
    assert forall|other: Seq<May>| alike(other, of) implies #[trigger] any_of(other) == any_of(
        of,
    ) by {
        assert(other =~= of);
    }
}

/// The sum of the same numbers.
proof fn lemma_sum_alike(of: Seq<nat>)
    ensures
        forall|other: Seq<nat>|
            alike(other, of) ==> #[trigger] meaning::sum_of(other) == meaning::sum_of(of),
{
    assert forall|other: Seq<nat>| alike(other, of) implies #[trigger] meaning::sum_of(other)
        == meaning::sum_of(of) by {
        assert(other =~= of);
    }
}

/// Whether two sequences have the same items.
spec fn alike<A>(a: Seq<A>, b: Seq<A>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i]
}

/// What too many searches are, in these words.
proof fn lemma_too_many(searches: Seq<Search>, all: Seq<Condition>)
    ensures
        meaning::too_many(searches, all) == (meaning::sum_of(of_conditions(searches, all)) > MOST),
{
    let theirs = all.map_values(|c: Condition| meaning::stands_for_many(searches, c.expr));
    assert(theirs =~= of_conditions(searches, all));
}

/// An operator stands for what its parts do.
proof fn lemma_of_parts(searches: Seq<Search>, of: Expr, parts: Vec<Expr>)
    requires
        match of {
            Expr::Or(_, p) | Expr::And(_, p) => p == parts,
            _ => false,
        },
    ensures
        meaning::stands_for_many(searches, of) == meaning::sum_of(of_parts(searches, parts@)),
{
    lemma_sum_alike(of_parts(searches, parts@));
}

/// One more number of a sum.
proof fn lemma_sum_step(of: Seq<nat>, n: int)
    requires
        0 <= n < of.len(),
    ensures
        meaning::sum_of(of.take(n + 1)) == meaning::sum_of(of.take(n)) + of[n],
{
    assert(of.take(n + 1).drop_last() =~= of.take(n));
}

/// The first numbers of a sum are no more than all of them.
proof fn lemma_sum_prefix(of: Seq<nat>, n: int)
    requires
        0 <= n <= of.len(),
    ensures
        meaning::sum_of(of.take(n)) <= meaning::sum_of(of),
    decreases of.len() - n,
{
    if n < of.len() {
        lemma_sum_step(of, n);
        lemma_sum_prefix(of, n + 1);
    } else {
        assert(of.take(n) =~= of);
    }
}

/// What a product says of the event, asked by this name, is what is said.
proof fn lemma_of_the_event(r: Predicate, dialect: Dialect, name: Text, says: Says)
    requires
        comes(r, dialect, product_say(name, the_event())),
        forall|q: Asked| #[trigger] says(q) == product_says(q, name, seq![event(q)]),
    ensures
        comes(r, dialect, says),
{
    lemma_comes_wider(r, dialect, product_say(name, the_event()), says);
}

/// What each part of an operator says.
spec fn parts_say(searches: Seq<Search>, parts: Seq<Expr>, deep: nat) -> Each {
    |q: Asked, i: int| meaning::expression(q, searches, parts[i], deep)
}

/// Each part comes to what it says.
proof fn lemma_parts_come(
    made: Seq<Predicate>,
    dialect: Dialect,
    searches: Seq<Search>,
    parts: Seq<Expr>,
    deep: nat,
)
    requires
        made.len() == parts.len(),
        forall|i: int|
            0 <= i < made.len() ==> comes(
                #[trigger] made[i],
                dialect,
                expression_say(searches, parts[i], deep),
            ),
    ensures
        each_comes(made, dialect, parts_say(searches, parts, deep)),
{
    let each = parts_say(searches, parts, deep);
    assert forall|i: int| 0 <= i < made.len() implies comes(
        #[trigger] made[i],
        dialect,
        nth_say(each, i),
    ) by {
        let from = expression_say(searches, parts[i], deep);
        lemma_comes_wider(made[i], dialect, from, nth_say(each, i));
    }
}

/// `or` says one of what its parts say.
proof fn lemma_or(searches: Seq<Search>, of: Expr, parts: Vec<Expr>, deep: nat)
    requires
        of matches Expr::Or(_, p) && p == parts,
        deep < DEEP,
    ensures
        forall|q: Asked, f| #[trigger]
            any_say(parts@.len(), parts_say(searches, parts@, deep + 1))(q)(f) ==> expression_say(
                searches,
                of,
                deep,
            )(q)(f),
{
    let each = parts_say(searches, parts@, deep + 1);
    assert forall|q: Asked, f| #[trigger] any_say(parts@.len(), each)(q)(f) implies expression_say(
        searches,
        of,
        deep,
    )(q)(f) by {
        lemma_any_alike(outcomes(q, parts@.len(), each));
    }
}

/// `and` says all of what its parts say.
proof fn lemma_and(searches: Seq<Search>, of: Expr, parts: Vec<Expr>, deep: nat)
    requires
        of matches Expr::And(_, p) && p == parts,
        deep < DEEP,
    ensures
        forall|q: Asked, f| #[trigger]
            all_say(parts@.len(), parts_say(searches, parts@, deep + 1))(q)(f) ==> expression_say(
                searches,
                of,
                deep,
            )(q)(f),
{
    let each = parts_say(searches, parts@, deep + 1);
    assert forall|q: Asked, f| #[trigger] all_say(parts@.len(), each)(q)(f) implies expression_say(
        searches,
        of,
        deep,
    )(q)(f) by {
        lemma_all_alike(outcomes(q, parts@.len(), each));
    }
}

/// A name says what the first search of it does.
proof fn lemma_name(searches: Seq<Search>, of: Expr, name: Text, n: int, deep: nat)
    requires
        of matches Expr::Name(word) && word.text@ == name,
        meaning::is_named(searches, name, n),
    ensures
        forall|q: Asked| #[trigger]
            expression_say(searches, of, deep)(q) == meaning::search(q, searches[n].of, 0),
{
    let m = choose|m: int| meaning::is_named(searches, name, m);
    assert(meaning::is_named(searches, name, m));
    if m < n {
        assert(searches[m].name.text@ != name);
    }
    if n < m {
        assert(searches[n].name.text@ != name);
    }
    assert forall|q: Asked| #[trigger]
        expression_say(searches, of, deep)(q) == meaning::search(q, searches[n].of, 0) by {}
}

/// What each of the searches at some places says.
spec fn picked_say(searches: Seq<Search>, places: Seq<int>) -> Each {
    |q: Asked, i: int| meaning::search(q, searches[places[i]].of, 0)
}

/// What a selector says: of the searches that its pattern reaches, all or one, and a product's
/// answer where it reaches none.
spec fn selector(q: Asked, searches: Seq<Search>, pattern: Option<Text>, every: bool) -> May {
    let places = meaning::reached(searches, pattern);
    let says = outcomes(q, places.len(), picked_say(searches, places));
    if places.len() == 0 {
        product_says(
            q,
            match pattern {
                Some(p) => p,
                None => "them"@,
            },
            seq![event(q)],
        )
    } else if every {
        all_of(says)
    } else {
        any_of(says)
    }
}

/// An expression that is a selector says that.
proof fn lemma_selector(
    searches: Seq<Search>,
    of: Expr,
    pattern: Option<Text>,
    every: bool,
    deep: nat,
)
    requires
        of matches Expr::Selector { every: e, pattern: p, .. } && e == every && meaning::pattern_of(
            p,
        ) == pattern,
    ensures
        forall|q: Asked| #[trigger]
            expression_say(searches, of, deep)(q) == selector(q, searches, pattern, every),
{
    assert forall|q: Asked| #[trigger]
        expression_say(searches, of, deep)(q) == selector(q, searches, pattern, every) by {
        let places = meaning::reached(searches, pattern);
        let theirs = places.map_values(|n: int| meaning::search(q, searches[n].of, 0));
        assert(theirs =~= outcomes(q, places.len(), picked_say(searches, places)));
    }
}

/// One search that a selector reaches is what it says.
proof fn lemma_selected_one(
    r: Predicate,
    dialect: Dialect,
    searches: Seq<Search>,
    pattern: Option<Text>,
    every: bool,
    says: Says,
)
    requires
        meaning::reached(searches, pattern).len() == 1,
        comes(r, dialect, search_say(searches[meaning::reached(searches, pattern)[0]].of, 0)),
        forall|q: Asked| #[trigger] says(q) == selector(q, searches, pattern, every),
    ensures
        comes(r, dialect, says),
{
    let places = meaning::reached(searches, pattern);
    let from = search_say(searches[places[0]].of, 0);
    assert forall|q: Asked, f| q.regex == dialect && #[trigger] from(q)(f) implies says(q)(f) by {
        let each = outcomes(q, places.len(), picked_say(searches, places));
        lemma_one_of(each, f);
        assert(says(q) == selector(q, searches, pattern, every));
    }
    lemma_comes_wider(r, dialect, from, says);
}

/// All or one of the searches that a selector reaches is what it says.
proof fn lemma_selected_many(
    r: Predicate,
    dialect: Dialect,
    searches: Seq<Search>,
    pattern: Option<Text>,
    every: bool,
    from: Says,
    says: Says,
)
    requires
        meaning::reached(searches, pattern).len() > 0,
        comes(r, dialect, from),
        ({
            let places = meaning::reached(searches, pattern);
            let each = picked_say(searches, places);
            from == if every {
                all_say(places.len(), each)
            } else {
                any_say(places.len(), each)
            }
        }),
        forall|q: Asked| #[trigger] says(q) == selector(q, searches, pattern, every),
    ensures
        comes(r, dialect, says),
{
    assert forall|q: Asked, f| q.regex == dialect && #[trigger] from(q)(f) implies says(q)(f) by {
        assert(says(q) == selector(q, searches, pattern, every));
    }
    lemma_comes_wider(r, dialect, from, says);
}

/// What each entry of a map says.
spec fn entries_say(fields: Seq<Field>) -> Each {
    |q: Asked, i: int| meaning::entry_says(q, fields[i])
}

/// What each item of a list of maps says.
spec fn items_say(items: Seq<Of>, deep: nat) -> Each {
    |q: Asked, i: int| meaning::search(q, items[i], deep)
}

/// A map of one entry says what that does.
proof fn lemma_every_one(r: Predicate, dialect: Dialect, of: Of, fields: Vec<Field>, deep: nat)
    requires
        of matches Of::Every(_, f) && f == fields,
        fields@.len() == 1,
        comes(r, dialect, entry_say(fields@[0])),
    ensures
        comes(r, dialect, search_say(of, deep)),
{
    hide(meaning::entry_says);
    let (from, says) = (entry_say(fields@[0]), search_say(of, deep));
    assert forall|q: Asked, f| q.regex == dialect && #[trigger] from(q)(f) implies says(q)(f) by {
        let each = outcomes(q, fields@.len(), entries_say(fields@));
        lemma_all_alike(each);
        lemma_one_of(each, f);
    }
    lemma_comes_wider(r, dialect, from, says);
}

/// A map says all of what its entries say.
proof fn lemma_every(of: Of, fields: Vec<Field>, deep: nat)
    requires
        of matches Of::Every(_, f) && f == fields,
    ensures
        forall|q: Asked, f| #[trigger]
            all_say(fields@.len(), entries_say(fields@))(q)(f) ==> search_say(of, deep)(q)(f),
{
    hide(meaning::entry_says);
    let each = entries_say(fields@);
    assert forall|q: Asked, f| #[trigger] all_say(fields@.len(), each)(q)(f) implies search_say(
        of,
        deep,
    )(q)(f) by {
        lemma_all_alike(outcomes(q, fields@.len(), each));
    }
}

/// A list of one map says what that does.
proof fn lemma_either_one(r: Predicate, dialect: Dialect, of: Of, items: Vec<Of>, deep: nat)
    requires
        of matches Of::Either(_, i) && i == items,
        items@.len() == 1,
        comes(r, dialect, search_say(items@[0], deep)),
    ensures
        comes(r, dialect, search_say(of, deep)),
{
    let (from, says) = (search_say(items@[0], deep), search_say(of, deep));
    assert forall|q: Asked, f| q.regex == dialect && #[trigger] from(q)(f) implies says(q)(f) by {
        let each = outcomes(q, items@.len(), items_say(items@, deep));
        lemma_any_alike(each);
        lemma_one_of(each, f);
    }
    lemma_comes_wider(r, dialect, from, says);
}

/// A list of maps says one of what they say, down to the depth that is lowered.
proof fn lemma_either_many(of: Of, items: Vec<Of>, deep: nat, below: nat)
    requires
        of matches Of::Either(_, i) && i == items,
        items@.len() != 1,
        items@.len() > 1 ==> deep < LISTS && below == deep + 1,
        items@.len() <= 1 ==> below == deep,
    ensures
        forall|q: Asked, f| #[trigger]
            any_say(items@.len(), items_say(items@, below))(q)(f) ==> search_say(of, deep)(q)(f),
{
    let each = items_say(items@, below);
    assert forall|q: Asked, f| #[trigger] any_say(items@.len(), each)(q)(f) implies search_say(
        of,
        deep,
    )(q)(f) by {
        lemma_any_alike(outcomes(q, items@.len(), each));
    }
}

} // verus!
