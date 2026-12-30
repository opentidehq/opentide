//! The steps of a sequence or a sample: their events, their keys, and what the other
//! steps ask of those.
//!
//! Verus: pending #5241
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::Says;
use opentide_eql::reading::{Expr, Key, Term as Written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::category_field;
#[cfg(verus_keep_ghost)]
use super::condition::{asked_of, renamed};
#[cfg(verus_keep_ghost)]
use super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::meaning::steps::{
    Log, asked_at, asks_same, bare, bare_is_part, conjuncts as conjuncts_said, conjuncts_in,
    field_of, fields_of, has_required, is_asked as is_asked_part, is_carried, is_event_of,
    is_of_asked, is_of_step, is_required, is_rewritten, is_rewritten_part, key_value, key_values,
    keys_at, meets_asked, meets_carried, names_of, parts_of, place, place_of, reads_only, time_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, is_of, matches, selects, value_of};
#[cfg(verus_keep_ghost)]
use super::nodes::{
    apart_from, apart_from_one, held, is_apart_from, is_same_time, lemma_apart, lemma_order_said,
    lemma_side_gives, name_of_step, order_said, row_at, tells_always, tie_column, time_column,
    time_field,
};
#[cfg(verus_keep_ghost)]
use super::parts::named;
use super::parts::{asked_place, conjuncts};
#[cfg(verus_keep_ghost)]
use super::read::{
    Asks, both, drafts, events_of, every, lemma_filter, lemma_same, lemma_source, passes,
};
use super::{Work, in_category};
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Op, Order, Plan, Predicate, Term, Why};
use crate::index::test;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::says_order;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each_says, lemma_dressed_term, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_all_tells, lemma_plain_gives, lemma_present_tells, one_meets, tells, tests, there,
    true_when, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::{Dir, MissingKey, Place};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::same_says;

/// The keys of a sequence or a sample.
#[verus_verify]
pub(super) struct By {
    /// What they are.
    pub(super) terms: Vec<Term>,
    /// Whether an event has to have each.
    pub(super) needed: Vec<bool>,
    /// The field of each.
    pub(super) names: Vec<Option<String>>,
}

/// A condition of a step that reads nothing but its keys: the first it names.
#[verus_verify]
pub(super) struct KeyAsked<'e> {
    pub(super) step: usize,
    pub(super) place: usize,
    pub(super) name: String,
    pub(super) part: &'e Expr,
}

/// The category of a step that is one of its keys.
#[verus_verify]
pub(super) struct KeyedCategory<'e> {
    pub(super) step: usize,
    pub(super) place: usize,
    pub(super) name: &'e str,
}

#[verus_verify]
impl Work<'_, '_> {
    /// The steps whose category is one of their keys: its place among them.
    #[verus_spec(r =>
        with
            Ghost(shared): Ghost<Seq<Key>>,
            Ghost(terms): Ghost<Seq<Written>>,
        requires
            reads(all@, terms),
            keys@.len() == terms.len(),
            forall|j: int|
                0 <= j < terms.len() ==> is_named(
                    (#[trigger] keys@[j]).names@,
                    keys_at(shared, terms[j]),
                ),
            are_fields(shared, terms),
        ensures
            are_categories(r@, category_field(self.context), shared, terms),
    )]
    pub(super) fn category_keys<'e>(
        &self,
        all: &[&'e Written],
        keys: &[By],
    ) -> Vec<KeyedCategory<'e>> {
        let field = self.category();
        proof_decl! { let ghost wanted = category_field(self.context); }
        let mut found: Vec<KeyedCategory<'e>> = Vec::new();
        let mut step = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                step <= terms.len(),
                reads(all@, terms),
                keys@.len() == terms.len(),
                field@ == wanted,
                forall|j: int|
                    0 <= j < terms.len() ==> is_named(
                        (#[trigger] keys@[j]).names@,
                        keys_at(shared, terms[j]),
                    ),
                are_fields(shared, terms),
                forall|k: int|
                    0 <= k < found@.len() ==> is_category(#[trigger] found@[k], wanted, shared, terms),
                forall|j: int|
                    0 <= j < step && !terms[j].missing && is_keyed(wanted, shared, #[trigger] terms[j])
                        ==> exists|k: int| 0 <= k < found@.len() && (#[trigger] found@[k]).step == j,
            decreases terms.len() - step,
        ))]
        while step < all.len() && step < keys.len() {
            let term = all[step];
            let category = match &term.events {
                Some(events) => events.category.as_ref(),
                None => None,
            };
            let place = position_of(&keys[step].names, field);
            proof_decl! { let ghost was = found@; }
            proof! { lemma_keyed(wanted, shared, terms, step as int, keys@[step as int].names@, place); }
            if let (false, Some(category), Some(place)) = (term.missing, category, place) {
                found.push(KeyedCategory {
                    step,
                    place,
                    name: category.name.as_str(),
                });
                proof! { assert(found@[found@.len() - 1].step == step); }
            }
            proof! {
                assert forall|j: int|
                    0 <= j < step + 1 && !terms[j].missing && is_keyed(wanted, shared, #[trigger] terms[j])
                    implies exists|k: int| 0 <= k < found@.len() && (#[trigger] found@[k]).step == j by {
                    if j < step {
                        let k = choose|k: int| 0 <= k < was.len() && (#[trigger] was[k]).step == j;
                        assert(found@[k] == was[k]);
                    } else {
                        assert(found@[found@.len() - 1].step == j);
                    }
                }
            }
            step += 1;
        }
        found
    }

    /// The events of a step that are of the categories the other steps ask of
    /// this key.
    #[verus_spec(r =>
        with
            Ghost(shared): Ghost<Seq<Key>>,
            Ghost(terms): Ghost<Seq<Written>>,
            Ghost(so_far): Ghost<Asks>,
        requires
            drafts(plan, self.names(), so_far),
            self.lower.renamed is None,
            step < terms.len(),
            !terms[step as int].missing,
            is_named(by.names@, keys_at(shared, terms[step as int])),
            are_fields(shared, terms),
            are_paired(shared, terms),
            have_brackets(terms),
            asks_no_time(category_field(self.context), shared, terms, step as int),
            are_categories(asked@, category_field(self.context), shared, terms),
            forall|w: World, row: Record|
                admits(w.module, w.env) && #[trigger] so_far(w, row) ==> is_of_asked(
                    self.log_of(w),
                    shared,
                    terms[step as int],
                    terms[step as int],
                    row,
                ),
        ensures
            drafts(r, self.names(), both(so_far, self.of_asked(shared, terms, step as int))),
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of it is the proof of the loops"
    )]
    pub(super) fn with_categories(
        &self,
        plan: Plan,
        step: usize,
        by: &By,
        asked: &[KeyedCategory<'_>],
    ) -> Plan {
        proof_decl! {
            let ghost wanted = category_field(self.context);
            let ghost names = self.names();
            let ghost mine = names_of(keys_at(shared, terms[step as int]));
        }
        // What the step asks itself is in its own brackets.
        let mut done: Vec<(usize, &str)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= asked@.len(),
                forall|d: int|
                    0 <= d < done@.len() ==> is_own_done(asked@, step as int, #[trigger] done@[d]),
            decreases asked@.len() - i,
        ))]
        while i < asked.len() {
            if asked[i].step == step {
                done.push((asked[i].place, asked[i].name));
                proof! { assert(is_done_by(asked@[i as int], done@[done@.len() - 1])); }
            }
            i += 1;
        }
        let mut plan = plan;
        proof_decl! { let ghost mut now = so_far; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= asked@.len(),
                drafts(plan, names, now),
                names == self.names(),
                self.lower.renamed is None,
                wanted == category_field(self.context),
                mine == names_of(keys_at(shared, terms[step as int])),
                step < terms.len(),
                !terms[step as int].missing,
                is_named(by.names@, keys_at(shared, terms[step as int])),
                are_fields(shared, terms),
                are_paired(shared, terms),
                have_brackets(terms),
                asks_no_time(wanted, shared, terms, step as int),
                are_categories(asked@, wanted, shared, terms),
                forall|w: World, row: Record|
                    admits(w.module, w.env) && #[trigger] so_far(w, row) ==> is_of_asked(
                        self.log_of(w),
                        shared,
                        terms[step as int],
                        terms[step as int],
                        row,
                    ),
                forall|w: World, row: Record|
                    admits(w.module, w.env) ==> #[trigger] now(w, row) == (so_far(w, row) && self.meets_keys(
                        mine,
                        asked@,
                        i as int,
                    )(w, row)),
                forall|d: int|
                    0 <= d < done@.len() ==> is_own_done(asked@, step as int, #[trigger] done@[d])
                        || is_done_before(asked@, i as int, done@[d]),
            decreases asked@.len() - i,
        ))]
        while i < asked.len() {
            let of = &asked[i];
            proof_decl! {
                let ghost (was, before) = (now, done@);
                let ghost one = asked@[i as int];
            }
            proof! {
                assert(is_category(one, wanted, shared, terms));
                lemma_category_place(one, wanted, shared, terms, step as int);
            }
            let seen = is_done(&done, of.place, of.name);
            if let (Some(Some(key)), false) = (by.names.get(of.place), seen) {
                done.push((of.place, of.name));
                let column = self.lower.column(key);
                proof_decl! { let ghost of_column = column; }
                let holds = in_category(column, of.name);
                proof_decl! { let ghost (input, meets) = (plan, holds); }
                plan = plan.filter(holds);
                proof! {
                    let is = self.is_at(key@, one.name@);
                    assert(key@ == mine[one.place as int]);
                    lemma_in_category(*self, meets, of_column, key@, one.name@);
                    lemma_filter(plan, input, meets, names, was, is);
                    assert forall|w: World, row: Record| #[trigger] is(w, row) == self.key_met(mine, asked@, i as int, w, row) by {}
                    now = both(was, is);
                    assert(is_done_by(one, done@[done@.len() - 1]));
                    assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] now(w, row) == (
                    so_far(w, row) && self.meets_keys(mine, asked@, i + 1)(w, row)) by {
                        lemma_meets_more(*self, mine, asked@, i as int, w, row);
                    }
                }
            } else {
                proof! {
                    assert(by.names@[one.place as int] is Some);
                    assert(seen);
                    let d = choose|d: int| 0 <= d < done@.len() && is_done_by(one, #[trigger] done@[d]);
                    assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] now(w, row) == (
                    so_far(w, row) && self.meets_keys(mine, asked@, i + 1)(w, row)) by {
                        lemma_meets_more(*self, mine, asked@, i as int, w, row);
                        if now(w, row) {
                            if is_done_before(asked@, i as int, done@[d]) {
                                let k = choose|k: int| 0 <= k < i && is_done_by(#[trigger] asked@[k], done@[d]);
                                assert(self.key_met(mine, asked@, k, w, row));
                            } else {
                                let k = choose|k: int| 0 <= k < asked@.len() && (#[trigger] asked@[k]).step == step
                                    && is_done_by(asked@[k], done@[d]);
                                lemma_own_category(*self, w, row, asked@[k], shared, terms, step as int);
                            }
                        }
                    }
                }
            }
            proof! {
                assert forall|d: int| 0 <= d < done@.len() implies is_own_done(asked@, step as int, #[trigger] done@[d])
                    || is_done_before(asked@, i + 1, done@[d]) by {
                    if d < before.len() {
                        assert(done@[d] == before[d]);
                        if is_done_before(asked@, i as int, before[d]) {
                            let k = choose|k: int| 0 <= k < i && is_done_by(#[trigger] asked@[k], before[d]);
                            assert(is_done_by(asked@[k], done@[d]));
                        }
                    } else {
                        assert(is_done_by(asked@[i as int], done@[d]));
                    }
                }
            }
            i += 1;
        }
        proof! {
            let all = both(so_far, self.of_asked(shared, terms, step as int));
            assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] now(w, row) == all(w, row) by {
                if so_far(w, row) {
                    lemma_of_asked(*self, w, row, asked@, shared, terms, step as int);
                }
            }
            lemma_same(plan, names, now, all);
        }
        plan
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// Whether a sequence has a step or `until` without brackets, a key that is no field, keys
    /// that do not pair up, or a category asked of a key that is `@timestamp`. Elasticsearch
    /// refuses each.
    #[verus_spec(r =>
        with
            Ghost(shared): Ghost<Seq<Key>>,
            Ghost(terms): Ghost<Seq<Written>>,
        requires
            reads(all@, terms),
            keys@.len() == terms.len(),
            forall|j: int|
                0 <= j < terms.len() ==> is_named(
                    (#[trigger] keys@[j]).names@,
                    keys_at(shared, terms[j]),
                ),
            until is Some <==> last is Some,
            until matches Some(until) ==> is_named(last->0.names@, keys_at(shared, *until)),
        ensures
            r == !is_regular_over(
                category_field(self.context),
                shared,
                terms,
                and_until(
                    terms,
                    match until {
                        Some(until) => Some(*until),
                        None => None,
                    },
                ),
            ),
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of it is the proof of the loops"
    )]
    pub(super) fn is_irregular(
        &self,
        all: &[&Written],
        keys: &[By],
        until: Option<&Written>,
        last: Option<&By>,
    ) -> bool {
        proof_decl! {
            let ghost wanted = category_field(self.context);
            let ghost every = and_until(
                terms,
                match until {
                    Some(until) => Some(*until),
                    None => None,
                },
            );
        }
        let count = if !keys.is_empty() {
            keys[0].names.len()
        } else if let Some(last) = last {
            last.names.len()
        } else {
            proof! { assert(every =~= Seq::empty()); }
            return false;
        };
        proof! {
            assert(count == keys_at(shared, every[0]).len()) by {
                if terms.len() > 0 {
                    assert(every[0] == terms[0]);
                    assert(is_named(keys@[0].names@, keys_at(shared, terms[0])));
                }
            }
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= terms.len(),
                reads(all@, terms),
                keys@.len() == terms.len(),
                wanted == category_field(self.context),
                every == and_until(
                    terms,
                    match until {
                        Some(until) => Some(*until),
                        None => None,
                    },
                ),
                forall|j: int|
                    0 <= j < terms.len() ==> is_named(
                        (#[trigger] keys@[j]).names@,
                        keys_at(shared, terms[j]),
                    ),
                terms.len() <= every.len(),
                forall|j: int| 0 <= j < terms.len() ==> #[trigger] every[j] == terms[j],
                count == keys_at(shared, every[0]).len(),
                forall|j: int| 0 <= j < n ==> is_sound(shared, #[trigger] every[j], count as int),
            decreases terms.len() - n,
        ))]
        while n < all.len() && n < keys.len() {
            proof! { assert(every[n as int] == terms[n as int]); }
            if is_odd(all[n], &keys[n], count) {
                proof! {
                    lemma_odd(shared, *all@[n as int], terms[n as int], keys@[n as int].names@, count as int);
                    lemma_not_regular(wanted, shared, terms, every, n as int, count as int);
                }
                return true;
            }
            proof! { lemma_odd(shared, *all@[n as int], terms[n as int], keys@[n as int].names@, count as int); }
            n += 1;
        }
        if let (Some(until), Some(last)) = (until, last) {
            let odd = is_odd(until, last, count);
            proof! {
                assert(every[terms.len() as int] == *until);
                lemma_odd(shared, *until, *until, last.names@, count as int);
            }
            if odd {
                proof! { lemma_not_regular(wanted, shared, terms, every, terms.len() as int, count as int); }
                return true;
            }
        }
        proof! {
            assert forall|j: int| 0 <= j < every.len() implies is_sound(shared, #[trigger] every[j], count as int) by {
                if j >= terms.len() {
                    assert(until is Some && every[j] == *until->0);
                }
            }
            lemma_sound(shared, every, count as int);
            assert forall|j: int, i: int|
                0 <= j < terms.len() && 0 <= i < keys_at(shared, terms[j]).len() implies (#[trigger] keys_at(
                shared,
                terms[j],
            )[i]).field is Some by {
                assert(every[j] == terms[j]);
                assert(keys_at(shared, every[j])[i].field is Some);
            }
        }
        let field = self.category();
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= terms.len(),
                field@ == wanted,
                wanted == category_field(self.context),
                every == and_until(
                    terms,
                    match until {
                        Some(until) => Some(*until),
                        None => None,
                    },
                ),
                reads(all@, terms),
                keys@.len() == terms.len(),
                forall|k: int|
                    0 <= k < terms.len() ==> is_named(
                        (#[trigger] keys@[k]).names@,
                        keys_at(shared, terms[k]),
                    ),
                terms.len() <= every.len(),
                forall|k: int| 0 <= k < terms.len() ==> #[trigger] every[k] == terms[k],
                have_brackets(every),
                are_fields(shared, every),
                are_fields(shared, terms),
                are_paired(shared, every),
                forall|k: int, n: int|
                    0 <= k < j && 0 <= n < terms.len() && !terms[k].missing && is_keyed(wanted, shared, terms[k])
                        ==> #[trigger] names_of(keys_at(shared, terms[n]))[place(
                        names_of(keys_at(shared, #[trigger] terms[k])),
                        wanted,
                    )] != "@timestamp"@,
            decreases terms.len() - j,
        ))]
        while j < all.len() && j < keys.len() {
            let term = all[j];
            let categorised = match &term.events {
                Some(events) => events.category.is_some(),
                None => false,
            };
            proof! {
                assert(every[j as int] == terms[j as int]);
                lemma_names(shared, terms[j as int], keys@[j as int].names@);
            }
            if !term.missing && categorised {
                let at = position_of(&keys[j].names, field);
                proof! {
                    lemma_keyed(wanted, shared, terms, j as int, keys@[j as int].names@, at);
                }
                if let Some(at) = at {
                    let mut m = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            m <= terms.len(),
                            j < terms.len(),
                            wanted == category_field(self.context),
                every == and_until(
                    terms,
                    match until {
                        Some(until) => Some(*until),
                        None => None,
                    },
                ),
                            reads(all@, terms),
                            !terms[j as int].missing,
                            is_keyed(wanted, shared, terms[j as int]),
                            at == place(names_of(keys_at(shared, terms[j as int])), wanted),
                            keys@.len() == terms.len(),
                            forall|k: int|
                                0 <= k < terms.len() ==> is_named(
                                    (#[trigger] keys@[k]).names@,
                                    keys_at(shared, terms[k]),
                                ),
                            terms.len() <= every.len(),
                            forall|k: int| 0 <= k < terms.len() ==> #[trigger] every[k] == terms[k],
                            are_fields(shared, every),
                            are_paired(shared, every),
                            at < keys_at(shared, terms[j as int]).len(),
                            forall|n: int|
                                0 <= n < m ==> #[trigger] names_of(keys_at(shared, terms[n]))[at as int]
                                    != "@timestamp"@,
                        decreases terms.len() - m,
                    ))]
                    while m < keys.len() {
                        proof! {
                            assert(every[m as int] == terms[m as int]);
                            assert(every[j as int] == terms[j as int]);
                            assert(keys_at(shared, every[m as int]).len() == keys_at(shared, every[j as int]).len());
                            lemma_names(shared, terms[m as int], keys@[m as int].names@);
                        }
                        if at < keys[m].names.len() && named_as(&keys[m].names[at], "@timestamp") {
                            proof! {
                                assert(names_of(keys_at(shared, terms[m as int]))[at as int] == "@timestamp"@);
                                assert(!asks_no_time(wanted, shared, terms, m as int));
                            }
                            return true;
                        }
                        m += 1;
                    }
                }
            }
            j += 1;
        }
        proof! {
            assert forall|n: int| 0 <= n < terms.len() implies #[trigger] asks_no_time(wanted, shared, terms, n) by {}
        }
        false
    }
}

/// Whether a step has no brackets, another number of keys of its own, or a key that is no field.
#[verus_spec(r =>
    ensures
        r == !(term.events is Some && by.names@.len() == count && forall|i: int|
            0 <= i < by.names@.len() ==> (#[trigger] by.names@[i]) is Some),
)]
fn is_odd(term: &Written, by: &By, count: usize) -> bool {
    if term.events.is_none() || by.names.len() != count {
        return true;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by.names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] by.names@[k]) is Some,
        decreases by.names@.len() - i,
    ))]
    while i < by.names.len() {
        if by.names[i].is_none() {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a name is this one.
#[verus_spec(r => ensures r == is_name(*name, field@))]
#[expect(clippy::ref_option, reason = "`is_name` reads the option itself")]
fn named_as(name: &Option<String>, field: &str) -> bool {
    match name {
        Some(name) => name.as_str() == field,
        None => false,
    }
}

/// The place of the first name that is this one.
#[verus_spec(r =>
    ensures
        match r {
            Some(p) => {
                &&& p < names@.len()
                &&& is_name(names@[p as int], field@)
                &&& forall|q: int| 0 <= q < p ==> !is_name(#[trigger] names@[q], field@)
            },
            None => forall|q: int| 0 <= q < names@.len() ==> !is_name(#[trigger] names@[q], field@),
        },
)]
pub(super) fn position_of(names: &[Option<String>], field: &str) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|q: int| 0 <= q < i ==> !is_name(#[trigger] names@[q], field@),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        match &names[i] {
            Some(name) if name.as_str() == field => return Some(i),
            _ => {}
        }
        i += 1;
    }
    None
}

/// Whether a category is asked of a key already.
#[verus_spec(r =>
    ensures
        r == exists|d: int|
            0 <= d < done@.len() && (#[trigger] done@[d]).0 == place && done@[d].1@ == name@,
)]
fn is_done(done: &[(usize, &str)], place: usize, name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= done@.len(),
            forall|d: int|
                0 <= d < i ==> !((#[trigger] done@[d]).0 == place && done@[d].1@ == name@),
        decreases done@.len() - i,
    ))]
    while i < done.len() {
        if done[i].0 == place && done[i].1 == name {
            return true;
        }
        i += 1;
    }
    false
}

#[verus_verify]
impl Work<'_, '_> {
    /// Whether a row is of another time than those of some steps.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < steps@.len() ==> (#[trigger] steps@[i] matches Some(n) ==> n < usize::MAX),
        ensures
            tells_always(r.formal(), apart_from(time_column(self.context), steps@)),
    )]
    #[expect(clippy::too_many_lines, reason = "most of it is the proof of the loop")]
    pub(super) fn at_other_times(&self, steps: &[Option<usize>]) -> Predicate {
        let time = self.time();
        let mut each: Vec<Predicate> = Vec::new();
        proof_decl! { let ghost mut seen = Seq::<usize>::empty(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= steps@.len(),
                time@ == time_column(self.context),
                forall|k: int| 0 <= k < steps@.len() ==> (#[trigger] steps@[k] matches Some(n) ==> n < usize::MAX),
                each@.len() == seen.len(),
                forall|k: int| 0 <= k < each@.len() ==> tells_always(
                    (#[trigger] each@[k]).formal(),
                    apart_from_one(time@, seen[k] as int),
                ),
                forall|k: int| 0 <= k < seen.len() ==> steps@.take(i as int).contains(Some(#[trigger] seen[k])),
                forall|j: int| 0 <= j < i ==> (#[trigger] steps@[j] matches Some(n) ==> seen.contains(n)),
            decreases steps@.len() - i,
        ))]
        while i < steps.len() {
            proof_decl! { let ghost was = seen; }
            if let Some(n) = steps[i] {
                let other = Term::field(&time, Some(&step_name(n + 1)));
                let own = Term::field(&time, None);
                proof_decl! { let ghost (theirs, mine) = (other, own); }
                let same = test(own, Op::Eq(None), vec![other]);
                proof_decl! { let ghost equal = same; }
                let apart = Predicate::not(same);
                proof_decl! { let ghost holds = apart_from_one(time@, n as int); }
                proof! {
                    assert forall|p: means::Predicate, w: World, at: Scope|
                        #![trigger says(apart.formal(), p), tells(w, p, at, holds(w, at))]
                        says(apart.formal(), p) implies tells(w, p, at, holds(w, at)) by {
                        let q = *p->Not_0;
                        assert(says(equal.formal(), q));
                        assert(tests(q, mine, Op::Eq(None), seq![theirs]));
                        let t = q->Test_0;
                        let (a, b) = (held(at.row, time@), held(row_at(at, n as int), time@));
                        assert(says_term(mine.formal(), t.test));
                        lemma_plain_gives(w, t.test, at, a);
                        assert(says_term(seq![theirs][0].formal(), t.values[0]));
                        lemma_side_gives(w, t.values[0], at, time@, name_of_step(n as int), b);
                        lemma_apart(w, t, at, a, b);
                    }
                    assert(tells_always(apart.formal(), holds));
                    seen = seen.push(n);
                }
                each.push(apart);
                proof! {
                    assert(steps@.take(i + 1) =~= steps@.take(i as int).push(Some(n)));
                    assert forall|k: int| 0 <= k < seen.len() implies steps@.take(i + 1).contains(Some(#[trigger] seen[k])) by {
                        if k < was.len() {
                            let j = steps@.take(i as int).index_of(Some(was[k]));
                            assert(steps@.take(i + 1)[j] == Some(seen[k]));
                        } else {
                            assert(steps@.take(i + 1)[i as int] == Some(seen[k]));
                        }
                    }
                    assert forall|j: int| 0 <= j < i + 1 implies (#[trigger] steps@[j] matches Some(m) ==> seen.contains(m)) by {
                        if j < i {
                            if let Some(m) = steps@[j] {
                                let k = was.index_of(m);
                                assert(seen[k] == m);
                            }
                        } else {
                            assert(seen[was.len() as int] == n);
                        }
                    }
                }
            } else {
                proof! {
                    assert(steps@.take(i + 1) =~= steps@.take(i as int).push(None));
                    assert forall|k: int| 0 <= k < seen.len() implies steps@.take(i + 1).contains(Some(#[trigger] seen[k])) by {
                        let j = steps@.take(i as int).index_of(Some(seen[k]));
                        assert(steps@.take(i + 1)[j] == Some(seen[k]));
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost parts = each@; }
        let r = Predicate::all(each);
        proof! {
            let time = time_column(self.context);
            assert forall|p: means::Predicate, w: World, at: Scope|
                #![trigger says(r.formal(), p), tells(w, p, at, apart_from(time, steps@)(w, at))]
                says(r.formal(), p) implies tells(w, p, at, apart_from(time, steps@)(w, at)) by {
                let ps = p->All_0;
                let hold = Seq::new(parts.len(), |k: int| !is_same_time(w, held(at.row, time), held(row_at(at, seen[k] as int), time)));
                assert forall|k: int| 0 <= k < ps.len() implies tells(w, #[trigger] ps[k], at, hold[k]) by {
                    assert(says(parts[k].formal(), ps[k]));
                    assert(tells(w, ps[k], at, apart_from_one(time, seen[k] as int)(w, at)));
                }
                lemma_all_tells(w, ps, at, hold);
                assert((forall|k: int| 0 <= k < hold.len() ==> hold[k]) == is_apart_from(w, at, time, steps@)) by {
                    if forall|k: int| 0 <= k < hold.len() ==> hold[k] {
                        assert forall|j: int| 0 <= j < steps@.len() && (#[trigger] steps@[j]) is Some implies !is_same_time(
                            w, held(at.row, time), held(row_at(at, steps@[j]->0 as int), time)) by {
                            let k = seen.index_of(steps@[j]->0);
                            assert(hold[k]);
                        }
                    }
                    if is_apart_from(w, at, time, steps@) {
                        assert forall|k: int| 0 <= k < hold.len() implies hold[k] by {
                            assert(steps@.take(i as int).contains(Some(seen[k])));
                            let j = steps@.take(i as int).index_of(Some(seen[k]));
                            assert(steps@[j] is Some);
                        }
                    }
                }
            }
        }
        r
    }

    /// The column of the time.
    #[verus_spec(r =>
        ensures
            r@ == time_column(self.context),
    )]
    pub(super) fn time(&self) -> String {
        column_named(self.context.timestamp.unwrap_or("@timestamp"))
    }

    /// The column of the field that breaks ties, where the request names one.
    #[verus_spec(r =>
        ensures
            match r {
                Some(name) => Some(name@),
                None => None,
            } == tie_column(self.context),
    )]
    #[expect(
        clippy::manual_map,
        reason = "the proof reads the match, not a closure"
    )]
    pub(super) fn breaker(&self) -> Option<String> {
        match self.context.tiebreaker {
            Some(name) => Some(column_named(name)),
            None => None,
        }
    }

    /// The order of the events: their time, and the field that breaks ties. The events
    /// that lack that field are first or last among those of their time.
    #[verus_spec(r =>
        ensures
            forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
                says_order(r.formal(), o) ==> o == means::Choice::Set(order_said(self.context, untied)),
    )]
    pub(super) fn ordered(&self, untied: Place) -> Order {
        let mut keys = vec![(
            Term::field(&self.time(), None),
            Choice::of(Dir::Asc),
            Choice::of(Place::First),
        )];
        proof_decl! { let ghost first = keys@[0]; }
        if let Some(name) = self.breaker() {
            let by = Term::field(&name, None);
            keys.push((by, Choice::of(Dir::Asc), Choice::of(untied)));
        }
        let r = Order(keys);
        proof! {
            assert forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
                says_order(r.formal(), o) implies o == means::Choice::Set(order_said(self.context, untied)) by {
                lemma_order_said(r, self.context, untied, o);
            }
        }
        r
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// The keys of a step: those of the whole query first, then its own.
    #[verus_spec(r =>
        requires
            self.lower.renamed is None,
        ensures
            is_by(*self, r, shared@ + own@),
    )]
    pub(super) fn keys(&self, shared: &[Key], own: &[Key]) -> By {
        let mut by = By {
            terms: Vec::new(),
            needed: Vec::new(),
            names: Vec::new(),
        };
        let mut i = 0;
        proof! { assert(by.needed@ =~= own_needed(shared@.take(0))); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= shared@.len(),
                self.lower.renamed is None,
                is_by(*self, by, shared@.take(i as int)),
            decreases shared@.len() - i,
        ))]
        while i < shared.len() {
            proof_with! { Ghost(shared@.take(i as int)) }
            self.add_key(&mut by, &shared[i]);
            proof! { assert(shared@.take(i + 1) =~= shared@.take(i as int).push(shared@[i as int])); }
            i += 1;
        }
        proof! {
            assert(shared@.take(i as int) =~= shared@);
            assert(shared@ + own@.take(0) =~= shared@);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= own@.len(),
                self.lower.renamed is None,
                is_by(*self, by, shared@ + own@.take(i as int)),
            decreases own@.len() - i,
        ))]
        while i < own.len() {
            proof_with! { Ghost(shared@ + own@.take(i as int)) }
            self.add_key(&mut by, &own[i]);
            proof! {
                assert(shared@ + own@.take(i + 1)
                    =~= (shared@ + own@.take(i as int)).push(own@[i as int]));
            }
            i += 1;
        }
        proof! { assert(own@.take(i as int) =~= own@); }
        by
    }

    /// One key more.
    #[verus_spec(
        with
            Ghost(before): Ghost<Seq<Key>>,
        requires
            self.lower.renamed is None,
            is_by(*self, *old(by), before),
        ensures
            is_by(*self, *final(by), before.push(*key)),
    )]
    fn add_key(&self, by: &mut By, key: &Key) {
        let term = match &key.field {
            Some(field) => {
                let term = self.lower.column(&field.name);
                by.needed.push(!field.optional);
                by.names.push(Some(field.name.clone()));
                proof! {
                    assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] worth(
                        w, term, at, key_value(self.log_of(w), *key, at.row)) by {
                        let q = asked_of(w, self.lower.of_ecs(), self.lower.source@, renamed(self.lower.renamed), at.row);
                        assert(renamed(self.lower.renamed) =~= Seq::empty());
                        assert(self.lower.fits(q, w, at));
                        assert(key_value(self.log_of(w), *key, at.row) == value_of(q, field.name@));
                    }
                    assert(is_key_term(*self, term, *key));
                }
                term
            }
            // Elasticsearch takes only fields.
            None => {
                by.needed.push(false);
                by.names.push(None);
                Term::boxed(Boxed::new(
                    "by",
                    Why::Unsupported,
                    vec![Argument::Of(Term::text(&key.text))],
                ))
            }
        };
        proof_decl! { let ghost plain = term; }
        let term = term.at(key.at, &[]);
        proof! {
            if key.field is Some {
                lemma_placed_key(*self, term, plain, *key);
            }
        }
        by.terms.push(term);
        proof! {
            let keys = before.push(*key);
            assert(by.needed@ =~= own_needed(keys));
            assert forall|i: int| 0 <= i < keys.len() && (#[trigger] keys[i]).field is Some implies is_key_term(
                *self, by.terms@[i], keys[i]) by {
                if i < before.len() {
                    assert(keys[i] == before[i]);
                    assert(by.terms@[i] == old(by).terms@[i]);
                }
            }
        }
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// The events of a step, with the keys the query says each has.
    #[verus_spec(r =>
        requires
            old(self).lower.renamed is None,
            by.names@.len() == by.needed@.len(),
        ensures
            final(self).goes_on(*old(self)),
            drafts(r, old(self).names(), old(self).step_asks(*term, *by, optional, timed)),
    )]
    pub(super) fn step(&mut self, term: &Written, by: &By, optional: bool, timed: bool) -> Plan {
        proof_decl! {
            let ghost was = *self;
            let ghost names = self.names();
            let ghost asks = self.step_asks(*term, *by, optional, timed);
            let ghost mut so = every();
        }
        let plan = match &term.events {
            Some(events) => {
                let plan = self.events(events);
                proof! { so = was.met(*events); }
                plan
            }
            None => {
                let plan = self.source();
                proof! { lemma_source(plan, names); }
                plan
            }
        };
        let plan = match self.context.timestamp {
            // Only a sequence needs the time of its events.
            Some(name) if timed && name != "@timestamp" => {
                let column = self.lower.column(name);
                proof_decl! { let ghost of = column; }
                let has = Predicate::present(column);
                proof_decl! { let ghost (input, meets) = (plan, has); }
                let plan = plan.filter(has);
                proof! {
                    let timing = self.has_value(name@);
                    lemma_presence(*self, meets, of, name@);
                    lemma_filter(plan, input, meets, names, so, timing);
                    so = both(so, timing);
                }
                plan
            }
            _ => plan,
        };
        let have = self.has_needed(by);
        proof_decl! { let ghost wanted = needed_names(*by, by.names@.len() as int); }
        proof! {
            assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] asks(w, row) == (
                so(w, row) && (optional ==> self.has_all(wanted)(w, row))) by {
                assert(renamed(was.lower.renamed) =~= Seq::empty());
                assert(self.log_of(w) == was.log_of(w));
                assert(self.has_every(*by)(w, row) == self.has_all(wanted)(w, row));
                assert(so(w, row) == was.step_asks(*term, *by, false, timed)(w, row));
            }
        }
        if !optional || have.is_empty() {
            proof! { lemma_same(plan, names, so, asks); }
            return plan;
        }
        proof_decl! { let ghost parts = have@; }
        let all = Predicate::all(have);
        proof_decl! { let ghost (input, meets) = (plan, all); }
        let plan = plan.filter(all);
        proof! {
            let has = self.has_all(wanted);
            lemma_all_present(*self, meets, parts, wanted);
            lemma_filter(plan, input, meets, names, so, has);
            lemma_same(plan, names, both(so, has), asks);
        }
        plan
    }

    /// Whether an event has each key it needs.
    #[verus_spec(r =>
        requires
            self.lower.renamed is None,
            by.names@.len() == by.needed@.len(),
        ensures
            r@.len() == needed_names(*by, by.names@.len() as int).len(),
            forall|i: int|
                0 <= i < r@.len() ==> passes(
                    #[trigger] r@[i],
                    self.has_value(needed_names(*by, by.names@.len() as int)[i]),
                ),
            forall|w: World, row: Record| #[trigger]
                self.has_every(*by)(w, row) == self.has_all(
                    needed_names(*by, by.names@.len() as int),
                )(w, row),
    )]
    pub(super) fn has_needed(&self, by: &By) -> Vec<Predicate> {
        let mut have: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= by.names@.len(),
                self.lower.renamed is None,
                by.names@.len() == by.needed@.len(),
                have@.len() == needed_names(*by, i as int).len(),
                forall|k: int| 0 <= k < have@.len() ==> passes(
                    #[trigger] have@[k],
                    self.has_value(needed_names(*by, i as int)[k]),
                ),
            decreases by.names@.len() - i,
        ))]
        while i < by.names.len() {
            if let (Some(name), true) = (&by.names[i], by.needed[i]) {
                let column = self.lower.column(name);
                proof_decl! { let ghost of = column; }
                let has = Predicate::present(column);
                proof! { lemma_presence(*self, has, of, name@); }
                have.push(has);
            }
            i += 1;
        }
        proof! {
            assert forall|w: World, row: Record| #[trigger]
                self.has_every(*by)(w, row) == self.has_all(needed_names(*by, by.names@.len() as int))(w, row) by {
                lemma_needed_names(*self, *by, by.names@.len() as int, w, row);
            }
        }
        have
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// The events of a step that meet what the others ask of their keys.
    #[verus_spec(r =>
        with
            Ghost(shared): Ghost<Seq<Key>>,
            Ghost(terms): Ghost<Seq<Written>>,
            Ghost(so_far): Ghost<Asks>,
        requires
            drafts(plan, old(self).names(), so_far),
            old(self).lower.renamed is None,
            step < terms.len(),
            !terms[step as int].missing,
            is_named(by.names@, keys_at(shared, terms[step as int])),
            are_fields(shared, terms),
            are_paired(shared, terms),
            are_parts(asked@, shared, terms),
        ensures
            final(self).goes_on(*old(self)),
            drafts(r, old(self).names(), both(so_far, old(self).meets_entries(shared, terms, asked@, step as int))),
    )]
    pub(super) fn with_keys(
        &mut self,
        plan: Plan,
        step: usize,
        by: &By,
        asked: &[KeyAsked<'_>],
    ) -> Plan {
        proof_decl! {
            let ghost was = *self;
            let ghost names = self.names();
            let ghost mine = names_of(keys_at(shared, terms[step as int]));
            let ghost mut now = so_far;
        }
        let mut plan = plan;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= asked@.len(),
                drafts(plan, names, now),
                self.goes_on(was),
                was.lower.renamed is None,
                mine == names_of(keys_at(shared, terms[step as int])),
                step < terms.len(),
                is_named(by.names@, keys_at(shared, terms[step as int])),
                are_fields(shared, terms),
                are_paired(shared, terms),
                are_parts(asked@, shared, terms),
                forall|w: World, row: Record|
                    admits(w.module, w.env) ==> #[trigger] now(w, row) == (so_far(w, row) && was.meets_others(
                        mine,
                        asked@,
                        step as int,
                        i as int,
                    )(w, row)),
            decreases asked@.len() - i,
        ))]
        while i < asked.len() {
            let of = &asked[i];
            proof_decl! {
                let ghost one = asked@[i as int];
                let ghost before = now;
            }
            proof! {
                assert(is_part_as(one, shared, terms));
                lemma_asked_key(one, shared, terms, step as int);
                assert(by.names@[one.place as int] is Some);
            }
            // What the step asks itself is not asked again.
            let mine_too = is_own(asked, step, of);
            if let (Some(Some(own)), false) = (by.names.get(of.place), mine_too) {
                self.lower.renamed = Some((of.name.clone(), own.clone()));
                proof_decl! { let ghost asking = self.lower; }
                let holds = self.lower.filter(of.part);
                self.lower.renamed = None;
                proof_decl! { let ghost (input, meets) = (plan, holds); }
                plan = plan.filter(holds);
                proof! {
                    let is = was.meets_one(mine, one);
                    assert(own@ == mine[one.place as int]);
                    assert forall|p: means::Predicate, w: World, at: Scope|
                        #![trigger says(meets.formal(), p), tells(w, p, at, is(w, at.row))]
                        says(meets.formal(), p) && admits(w.module, w.env) implies tells(w, p, at, is(w, at.row)) by {
                        let q = asked_of(w, asking.of_ecs(), asking.source@, renamed(asking.renamed), at.row);
                        assert(renamed(asking.renamed) =~= seq![(one.name@, mine[one.place as int])]);
                        assert(asking.fits(q, w, at));
                        assert(q == asked_at(was.log_of(w), seq![(one.name@, mine[one.place as int])], at.row));
                    }
                    lemma_filter(plan, input, meets, names, before, is);
                    now = both(before, is);
                }
            }
            proof! {
                assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] now(w, row) == (
                so_far(w, row) && was.meets_others(mine, asked@, step as int, i + 1)(w, row)) by {
                    lemma_others_more(was, mine, asked@, step as int, i as int, w, row);
                }
            }
            i += 1;
        }
        proof! {
            let all = both(so_far, was.meets_entries(shared, terms, asked@, step as int));
            assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] now(w, row) == all(w, row) by {}
            lemma_same(plan, names, now, all);
        }
        plan
    }
}

/// Whether a step asks this itself.
#[verus_spec(r =>
    ensures
        r == asks_itself(asked@, step as int, *of),
)]
fn is_own(asked: &[KeyAsked<'_>], step: usize, of: &KeyAsked<'_>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= asked@.len(),
            forall|m: int| 0 <= m < i ==> !is_asked_by(#[trigger] asked@[m], step as int, *of),
        decreases asked@.len() - i,
    ))]
    while i < asked.len() {
        let one = &asked[i];
        if one.step == step && one.place == of.place && one.part.same(of.part) {
            return true;
        }
        i += 1;
    }
    false
}

/// The name of a step: its number, from 1.
#[verus_spec(r =>
    ensures
        r@ == decimal(n as nat),
)]
pub(super) fn step_name(n: usize) -> String {
    let mut out = String::new();
    super::value::decimal(n as u64, &mut out);
    proof! { assert(out@ =~= decimal(n as nat)); }
    out
}

/// Asks each step with an event for the keys that one of them needs: Elasticsearch takes the
/// `?` of a key only where each of them has it.
#[verus_spec(
    with
        Ghost(shared): Ghost<Seq<Key>>,
        Ghost(terms): Ghost<Seq<Written>>,
    requires
        reads(all@, terms),
        old(keys)@.len() == terms.len(),
        forall|j: int|
            0 <= j < terms.len() ==> (#[trigger] old(keys)@[j]).needed@ == own_needed(
                keys_at(shared, terms[j]),
            ),
    ensures
        final(keys)@.len() == old(keys)@.len(),
        forall|j: int|
            0 <= j < terms.len() ==> (#[trigger] final(keys)@[j]).names == old(keys)@[j].names
                && final(keys)@[j].terms == old(keys)@[j].terms,
        forall|j: int|
            0 <= j < terms.len() && terms[j].missing ==> (#[trigger] final(keys)@[j]).needed@
                == old(keys)@[j].needed@,
        are_paired(shared, terms) ==> forall|j: int|
            0 <= j < terms.len() ==> (#[trigger] final(keys)@[j]).needed@ == needed_of(
                shared,
                terms,
                j,
            ),
)]
#[expect(
    clippy::too_many_lines,
    reason = "most of it is the proof of the loops"
)]
pub(super) fn need_alike(all: &[&Written], keys: &mut [By]) {
    // The keys that all steps have.
    let mut count = if keys.is_empty() {
        0
    } else {
        keys[0].needed.len()
    };
    let mut n = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= n,
            keys@ == old(keys)@,
            forall|k: int| 0 <= k < n && k < keys@.len() ==> count <= (#[trigger] keys@[k]).needed@.len(),
            keys@.len() > 0 ==> exists|k: int| 0 <= k < keys@.len() && count == (#[trigger] keys@[k]).needed@.len(),
            keys@.len() == 0 ==> count == 0,
        decreases keys@.len() - n,
    ))]
    while n < keys.len() {
        if keys[n].needed.len() < count {
            count = keys[n].needed.len();
        }
        n += 1;
    }
    let mut place = 0;
    proof! {
        assert forall|k: int| 0 <= k < terms.len() implies #[trigger] alike_upto(shared, terms, k, 0, keys@[k].needed@) by {
            assert(keys@[k] == old(keys)@[k]);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            place <= count,
            reads(all@, terms),
            keys@.len() == terms.len(),
            old(keys)@.len() == terms.len(),
            forall|k: int| 0 <= k < keys@.len() ==> count <= (#[trigger] keys@[k]).needed@.len(),
            keys@.len() > 0 ==> exists|k: int| 0 <= k < keys@.len() && count == (#[trigger] keys@[k]).needed@.len(),
            forall|k: int| 0 <= k < terms.len() ==> (#[trigger] keys@[k]).names == old(keys)@[k].names
                && keys@[k].terms == old(keys)@[k].terms,
            forall|k: int| 0 <= k < terms.len() ==> #[trigger] alike_upto(shared, terms, k, place as int, keys@[k].needed@),
        decreases count - place,
    ))]
    while place < count {
        proof! {
            assert forall|k: int| 0 <= k < terms.len() implies place < (#[trigger] keys_at(shared, terms[k])).len()
                && keys@[k].needed@[place as int] == own_needed(keys_at(shared, terms[k]))[place as int] by {
                assert(alike_upto(shared, terms, k, place as int, keys@[k].needed@));
                assert(count <= keys@[k].needed@.len());
            }
        }
        proof_with! { Ghost(terms) }
        let any = needed_by_one(all, keys, place);
        proof! {
            assert(any == is_required(shared, terms, place as int)) by {
                if any {
                    let k = choose|k: int| 0 <= k < terms.len() && !(#[trigger] terms[k]).missing && keys@[k].needed@[place as int];
                    assert(place < keys_at(shared, terms[k]).len());
                }
                if is_required(shared, terms, place as int) {
                    let k = choose|k: int|
                        0 <= k < terms.len() && !(#[trigger] terms[k]).missing && 0 <= place < keys_at(shared, terms[k]).len()
                            && (keys_at(shared, terms[k])[place as int].field matches Some(field) && !field.optional);
                    assert(place < keys_at(shared, terms[k]).len());
                    assert(keys@[k].needed@[place as int]);
                }
            }
        }
        proof_decl! { let ghost was = keys@; }
        if any {
            proof_with! { Ghost(terms) }
            need(all, keys, place);
        }
        proof! {
            assert forall|k: int| 0 <= k < terms.len() implies #[trigger] alike_upto(shared, terms, k, place + 1, keys@[k].needed@) by {
                assert(alike_upto(shared, terms, k, place as int, was[k].needed@));
                assert(place < keys_at(shared, terms[k]).len());
                assert(was[k].needed@[place as int] == own_needed(keys_at(shared, terms[k]))[place as int]);
                if !any && !terms[k].missing {
                    assert(!was[k].needed@[place as int]);
                }
            }
        }
        proof! {
            if keys@.len() > 0 {
                let m = choose|m: int| 0 <= m < was.len() && count == (#[trigger] was[m]).needed@.len();
                assert(alike_upto(shared, terms, m, place + 1, keys@[m].needed@));
                assert(alike_upto(shared, terms, m, place as int, was[m].needed@));
                assert(count == keys@[m].needed@.len());
            }
        }
        place += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < terms.len() && terms[j].missing implies (#[trigger] keys@[j]).needed@
            == old(keys)@[j].needed@ by {
            assert(alike_upto(shared, terms, j, place as int, keys@[j].needed@));
            assert(keys@[j].needed@ =~= own_needed(keys_at(shared, terms[j])));
        }
        if are_paired(shared, terms) {
            assert forall|j: int| 0 <= j < terms.len() implies (#[trigger] keys@[j]).needed@ == needed_of(shared, terms, j) by {
                assert(alike_upto(shared, terms, j, place as int, keys@[j].needed@));
                let m = choose|m: int| 0 <= m < keys@.len() && count == (#[trigger] keys@[m]).needed@.len();
                assert(alike_upto(shared, terms, m, place as int, keys@[m].needed@));
                assert(keys_at(shared, terms[m]).len() == keys_at(shared, terms[j]).len());
                assert(keys@[j].needed@ =~= needed_of(shared, terms, j));
            }
        }
    }
}

/// The keys of `until`, of which it needs a value where it names them without `?` and a
/// step with an event needs one. An event without such a value ends nothing (measured on
/// Elasticsearch 9.5.6).
#[verus_spec(r =>
    with
        Ghost(shared): Ghost<Seq<Key>>,
        Ghost(terms): Ghost<Seq<Written>>,
    requires
        reads(all@, terms),
        keys@.len() == terms.len(),
        forall|k: int|
            0 <= k < terms.len() ==> (#[trigger] keys@[k]).needed@ == needed_of(shared, terms, k),
        forall|k: int|
            0 <= k < terms.len() ==> (#[trigger] keys_at(shared, terms[k])).len()
                == until.needed@.len(),
    ensures
        r.names == until.names,
        r.terms == until.terms,
        r.needed@ == Seq::new(
            until.needed@.len(),
            |p: int| until.needed@[p] && is_required(shared, terms, p),
        ),
)]
pub(super) fn until_needs(all: &[&Written], keys: &[By], until: By) -> By {
    proof_decl! { let ghost (was, before) = (until.needed@, until); }
    let mut until = until;
    let count = until.needed.len();
    let mut place = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            place <= count,
            count == was.len(),
            reads(all@, terms),
            keys@.len() == terms.len(),
            forall|k: int|
                0 <= k < terms.len() ==> (#[trigger] keys@[k]).needed@ == needed_of(shared, terms, k),
            forall|k: int|
                0 <= k < terms.len() ==> (#[trigger] keys_at(shared, terms[k])).len() == count,
            until.names == before.names,
            until.terms == before.terms,
            until.needed@.len() == count,
            forall|p: int|
                0 <= p < count ==> #[trigger] until.needed@[p] == if p < place {
                    was[p] && is_required(shared, terms, p)
                } else {
                    was[p]
                },
        decreases count - place,
    ))]
    while place < count {
        proof! {
            assert forall|k: int| 0 <= k < keys@.len() implies place < (#[trigger] keys@[k]).needed@.len() by {
                assert(keys_at(shared, terms[k]).len() == count);
            }
        }
        proof_with! { Ghost(terms) }
        let any = needed_by_one(all, keys, place);
        proof! {
            assert(any == is_required(shared, terms, place as int)) by {
                if any {
                    let k = choose|k: int| 0 <= k < terms.len() && !(#[trigger] terms[k]).missing && keys@[k].needed@[place as int];
                    assert(keys_at(shared, terms[k]).len() == count);
                }
                if is_required(shared, terms, place as int) {
                    let k = choose|k: int|
                        0 <= k < terms.len() && !(#[trigger] terms[k]).missing && 0 <= place < keys_at(shared, terms[k]).len()
                            && (keys_at(shared, terms[k])[place as int].field matches Some(field) && !field.optional);
                    assert(keys@[k].needed@[place as int]);
                }
            }
        }
        if until.needed[place] && !any {
            until.needed[place] = false;
        }
        place += 1;
    }
    proof! {
        assert(until.needed@ =~= Seq::new(
            was.len(),
            |p: int| was[p] && is_required(shared, terms, p),
        ));
    }
    until
}

/// Whether a step with an event needs the key in this place.
#[verus_spec(r =>
    with
        Ghost(terms): Ghost<Seq<Written>>,
    requires
        reads(all@, terms),
        keys@.len() == terms.len(),
        forall|k: int| 0 <= k < keys@.len() ==> place < (#[trigger] keys@[k]).needed@.len(),
    ensures
        r == exists|k: int|
            0 <= k < terms.len() && !(#[trigger] terms[k]).missing && keys@[k].needed@[place as int],
)]
fn needed_by_one(all: &[&Written], keys: &[By], place: usize) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= terms.len(),
            reads(all@, terms),
            keys@.len() == terms.len(),
            forall|k: int| 0 <= k < keys@.len() ==> place < (#[trigger] keys@[k]).needed@.len(),
            forall|k: int| 0 <= k < n ==> (#[trigger] terms[k]).missing || !keys@[k].needed@[place as int],
        decreases terms.len() - n,
    ))]
    while n < all.len() {
        if !all[n].missing && keys[n].needed[place] {
            return true;
        }
        n += 1;
    }
    false
}

/// Makes every step with an event need the key in this place.
#[verus_spec(
    with
        Ghost(terms): Ghost<Seq<Written>>,
    requires
        reads(all@, terms),
        old(keys)@.len() == terms.len(),
        forall|k: int| 0 <= k < old(keys)@.len() ==> place < (#[trigger] old(keys)@[k]).needed@.len(),
    ensures
        final(keys)@.len() == old(keys)@.len(),
        forall|k: int|
            0 <= k < terms.len() ==> (#[trigger] final(keys)@[k]).names == old(keys)@[k].names
                && final(keys)@[k].terms == old(keys)@[k].terms && final(keys)@[k].needed@ == if terms[k].missing {
                old(keys)@[k].needed@
            } else {
                old(keys)@[k].needed@.update(place as int, true)
            },
)]
fn need(all: &[&Written], keys: &mut [By], place: usize) {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= terms.len(),
            reads(all@, terms),
            keys@.len() == terms.len(),
            old(keys)@.len() == terms.len(),
            forall|k: int| 0 <= k < old(keys)@.len() ==> place < (#[trigger] old(keys)@[k]).needed@.len(),
            forall|k: int| n <= k < terms.len() ==> #[trigger] keys@[k] == old(keys)@[k],
            forall|k: int| 0 <= k < n ==> (#[trigger] keys@[k]).names == old(keys)@[k].names
                && keys@[k].terms == old(keys)@[k].terms && keys@[k].needed@ == if terms[k].missing {
                    old(keys)@[k].needed@
                } else {
                    old(keys)@[k].needed@.update(place as int, true)
                },
        decreases terms.len() - n,
    ))]
    while n < all.len() {
        if !all[n].missing {
            keys[n].needed[place] = true;
        }
        n += 1;
    }
}

/// Adds the parts of one step that are asked of the keys.
#[verus_spec(
    with
        Ghost(shared): Ghost<Seq<Key>>,
        Ghost(terms): Ghost<Seq<Written>>,
    requires
        step < terms.len(),
        !terms[step as int].missing,
        parts@.len() == parts_of(terms[step as int]).len(),
        forall|m: int|
            0 <= m < parts@.len() ==> *#[trigger] parts@[m] == parts_of(terms[step as int])[m].2,
        is_named(names@, keys_at(shared, terms[step as int])),
        are_fields(shared, terms),
        are_parts(old(found)@, shared, terms),
    ensures
        old(found)@.len() <= final(found)@.len(),
        forall|k: int| 0 <= k < old(found)@.len() ==> final(found)@[k] == #[trigger] old(found)@[k],
        are_parts(final(found)@, shared, terms),
        none_rewritten(shared, terms) ==> forall|k: int|
            old(found)@.len() <= k < final(found)@.len() ==> is_carried_as(
                #[trigger] final(found)@[k],
                shared,
                terms,
            ),
        none_rewritten(shared, terms) ==> forall|m: int| #[trigger]
            is_carried(shared, terms[step as int], m) ==> is_found(
                final(found)@,
                shared,
                terms,
                step as int,
                m,
            ),
)]
fn of_step<'e>(
    step: usize,
    parts: &[&'e Expr],
    names: &[Option<String>],
    found: &mut Vec<KeyAsked<'e>>,
) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            step < terms.len(),
            !terms[step as int].missing,
            i <= parts@.len(),
            parts@.len() == parts_of(terms[step as int]).len(),
            forall|m: int| 0 <= m < parts@.len() ==> *#[trigger] parts@[m] == parts_of(terms[step as int])[m].2,
            is_named(names@, keys_at(shared, terms[step as int])),
            are_fields(shared, terms),
            are_parts(found@, shared, terms),
            old(found)@.len() <= found@.len(),
            forall|k: int| 0 <= k < old(found)@.len() ==> found@[k] == #[trigger] old(found)@[k],
            none_rewritten(shared, terms) ==> forall|k: int|
                old(found)@.len() <= k < found@.len() ==> is_carried_as(#[trigger] found@[k], shared, terms),
            none_rewritten(shared, terms) ==> forall|m: int|
                0 <= m < i && #[trigger] is_carried(shared, terms[step as int], m)
                    ==> is_found(found@, shared, terms, step as int, m),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        let part = parts[i];
        proof_decl! { let ghost before = found@; }
        proof! { lemma_part(shared, terms, step as int, i as int, names@); }
        if let Some(place) = asked_place(part, names) {
            proof! { lemma_first_key(shared, terms, step as int, i as int, names@); }
            if let Some(Some(name)) = names.get(place) {
                found.push(KeyAsked {
                    step,
                    place,
                    name: name.clone(),
                    part,
                });
                proof! {
                    let one = found@[found@.len() - 1];
                    assert(stands_for(one, shared, terms, step as int, i as int));
                    assert(is_part_as(one, shared, terms));
                    if none_rewritten(shared, terms) {
                        assert(is_carried_as(one, shared, terms));
                    }
                }
            }
        }
        proof! {
            assert forall|m: int| #[trigger]
                is_found(before, shared, terms, step as int, m) implies is_found(
                found@, shared, terms, step as int, m) by {
                lemma_still_found(before, found@, shared, terms, step as int, m);
            }
            if none_rewritten(shared, terms) && is_carried(shared, terms[step as int], i as int) {
                assert(stands_for(found@[found@.len() - 1], shared, terms, step as int, i as int));
            }
        }
        i += 1;
    }
}

/// What the steps ask of nothing but their keys. Elasticsearch asks each of every
/// step, which matters where an event has several values of a key. Where it reads
/// several keys, the first it names is the other step's own there, and the others
/// keep their names. A missing event asks nothing.
#[verus_spec(r =>
    with
        Ghost(shared): Ghost<Seq<Key>>,
        Ghost(terms): Ghost<Seq<Written>>,
    requires
        reads(all@, terms),
        keys@.len() == terms.len(),
        forall|j: int|
            0 <= j < terms.len() ==> is_named(
                (#[trigger] keys@[j]).names@,
                keys_at(shared, terms[j]),
            ),
        are_fields(shared, terms),
    ensures
        are_parts(r@, shared, terms),
        none_rewritten(shared, terms) ==> are_asked(r@, shared, terms),
)]
pub(super) fn of_keys<'e>(all: &[&'e Written], keys: &[By]) -> Vec<KeyAsked<'e>> {
    let mut found: Vec<KeyAsked<'e>> = Vec::new();
    let mut step = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            step <= terms.len(),
            reads(all@, terms),
            keys@.len() == terms.len(),
            forall|j: int|
                0 <= j < terms.len() ==> is_named(
                    (#[trigger] keys@[j]).names@,
                    keys_at(shared, terms[j]),
                ),
            are_fields(shared, terms),
            are_parts(found@, shared, terms),
            none_rewritten(shared, terms) ==> forall|k: int|
                0 <= k < found@.len() ==> is_carried_as(#[trigger] found@[k], shared, terms),
            none_rewritten(shared, terms) ==> forall|j: int, i: int|
                0 <= j < step && !terms[j].missing && #[trigger] is_carried(shared, terms[j], i)
                    ==> is_found(found@, shared, terms, j, i),
        decreases terms.len() - step,
    ))]
    while step < all.len() && step < keys.len() {
        proof_decl! { let ghost first = found@; }
        if !all[step].missing {
            let parts = conjuncts(all[step]);
            proof! { assert(parts@.len() == parts_of(terms[step as int]).len()); }
            proof_with! { Ghost(shared), Ghost(terms) }
            of_step(step, &parts, &keys[step].names, &mut found);
            proof! {
                assert forall|j: int, m: int|
                    0 <= j < terms.len() && #[trigger] is_found(first, shared, terms, j, m) implies is_found(
                    found@, shared, terms, j, m) by {
                    lemma_still_found(first, found@, shared, terms, j, m);
                }
                if none_rewritten(shared, terms) {
                    assert forall|k: int| 0 <= k < found@.len() implies is_carried_as(
                        #[trigger] found@[k],
                        shared,
                        terms,
                    ) by {
                        if k < first.len() {
                            assert(found@[k] == first[k]);
                        }
                    }
                }
            }
        }
        step += 1;
    }
    proof! {
        assert forall|j: int, i: int|
            none_rewritten(shared, terms) && 0 <= j < terms.len() && !terms[j].missing
                && #[trigger] is_carried(shared, terms[j], i)
            implies exists|k: int| 0 <= k < found@.len() && stands_for(#[trigger] found@[k], shared, terms, j, i) by {
            assert(is_found(found@, shared, terms, j, i));
        }
    }
    found
}

/// The field a key is, or its text where it is none.
#[verus_spec(r =>
    ensures
        r@ == name_is(*key),
)]
pub(super) fn name_of(key: &Key) -> &str {
    match &key.field {
        Some(field) => &field.name,
        None => &key.text,
    }
}

/// `?field`: a key that an event may be without.
#[verus_spec(r => ensures r == is_optional(*key))]
pub(super) fn optional_key(key: &Key) -> bool {
    match &key.field {
        Some(field) => field.optional,
        None => false,
    }
}

/// Whether one of some keys may be missing (`?user.id`).
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < keys@.len() && is_optional(#[trigger] keys@[i]),
)]
pub(super) fn any_optional(keys: &[Key]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            forall|k: int| 0 <= k < i ==> !is_optional(#[trigger] keys@[k]),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        if optional_key(&keys[i]) {
            proof! { assert(is_optional(keys@[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a key of the query or of one of some steps may be missing.
#[verus_spec(r =>
    with
        Ghost(terms): Ghost<Seq<Written>>,
    requires
        reads(all@, terms),
    ensures
        r == has_optional_key(shared@, terms),
        !r ==> none_optional(shared@, terms),
)]
pub(super) fn may_be_missing(shared: &[Key], all: &[&Written]) -> bool {
    if any_optional(shared) {
        return true;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= terms.len(),
            reads(all@, terms),
            forall|i: int| 0 <= i < shared@.len() ==> !is_optional(#[trigger] shared@[i]),
            forall|j: int, i: int|
                0 <= j < n && 0 <= i < terms[j].by@.len() ==> !is_optional(
                    #[trigger] terms[j].by@[i],
                ),
            forall|j: int, i: int|
                0 <= j < n && 0 <= i < keys_at(shared@, terms[j]).len() ==> !is_optional(
                    #[trigger] keys_at(shared@, terms[j])[i],
                ),
        decreases terms.len() - n,
    ))]
    while n < all.len() {
        if any_optional(&all[n].by) {
            proof! { assert(all@[n as int].by@ == terms[n as int].by@); }
            return true;
        }
        proof! {
            assert forall|i: int| 0 <= i < keys_at(shared@, terms[n as int]).len() implies !is_optional(
                #[trigger] keys_at(shared@, terms[n as int])[i],
            ) by {
                let own = terms[n as int].by@;
                assert(all@[n as int].by@ == own);
                if i < shared@.len() {
                    assert(keys_at(shared@, terms[n as int])[i] == shared@[i]);
                } else {
                    assert(keys_at(shared@, terms[n as int])[i] == own[i - shared@.len()]);
                }
            }
            assert(all@[n as int].by@ == terms[n as int].by@);
        }
        n += 1;
    }
    false
}

/// What an event without a key does: it has the key "none" where a key may be missing.
#[verus_spec(r =>
    ensures
        r.formal() == if optional {
            MissingKey::Same.formal()
        } else {
            MissingKey::Drop.formal()
        },
)]
pub(super) fn missing_key(optional: bool) -> Choice<MissingKey> {
    if optional {
        Choice::of(MissingKey::Same)
    } else {
        Choice::of(MissingKey::Drop)
    }
}

/// The column of a field of the request.
#[verus_spec(r =>
    ensures
        r@ == column_of(name@),
)]
fn column_named(name: &str) -> String {
    if name == "@timestamp" {
        "$time".to_owned()
    } else {
        stored(name)
    }
}

verus! {

/// The field a key is, or its text where it is none.
pub(super) open(super) spec fn name_is(key: Key) -> Seq<char> {
    match key.field {
        Some(field) => field.name@,
        None => key.text@,
    }
}

// The log of a run.
impl Work<'_, '_> {
    /// The log that a run shows this query.
    pub(super) open(super) spec fn log_of(self, w: World) -> Log {
        Log {
            env: w.env,
            own: w.module.tokenizers,
            now: w.run.now,
            ecs: self.lower.of_ecs(),
            query: self.lower.source@,
            events: events_of(w, self.names()),
            category: category_field(self.context),
            timestamp: time_field(self.context),
            tiebreaker: match self.context.tiebreaker {
                Some(name) => Some(name@),
                None => None,
            },
        }
    }
}

/// A condition is asked of the same by the log of a run as where a module reads the row.
pub(super) proof fn lemma_asked_in_log(
    work: Work,
    w: World,
    renamed: Seq<(Seq<char>, Seq<char>)>,
    row: Record,
)
    ensures
        asked_at(work.log_of(w), renamed, row) == asked_of(
            w,
            work.lower.of_ecs(),
            work.lower.source@,
            renamed,
            row,
        ),
{
}

// The keys of a step.
/// Whether some names are those of some keys, none for a key that is no field.
pub(super) open(super) spec fn is_named(names: Seq<Option<String>>, keys: Seq<Key>) -> bool {
    &&& names.len() == keys.len()
    &&& forall|i: int|
        #![trigger keys[i]]
        #![trigger names[i]]
        0 <= i < keys.len() ==> match keys[i].field {
            Some(field) => names[i] matches Some(name) && name@ == field.name@,
            None => names[i] is None,
        }
}

/// Which keys have to have a value as they are written: a field without `?`.
pub(super) open(super) spec fn own_needed(keys: Seq<Key>) -> Seq<bool> {
    keys.map_values(|key: Key| key.field matches Some(field) && !field.optional)
}

/// Whether a term reads what a key holds.
pub(super) open(super) spec fn is_key_term(work: Work, term: Term, key: Key) -> bool {
    forall|w: World, at: Scope|
        admits(w.module, w.env) ==> #[trigger] worth(
            w,
            term,
            at,
            key_value(work.log_of(w), key, at.row),
        )
}

/// Whether these are the keys of a step as they are read. Nothing is said of the term of a
/// key that is no field.
pub(super) open(super) spec fn is_by(work: Work, by: By, keys: Seq<Key>) -> bool {
    &&& is_named(by.names@, keys)
    &&& by.needed@ == own_needed(keys)
    &&& by.terms@.len() == keys.len()
    &&& forall|i: int|
        0 <= i < keys.len() && (#[trigger] keys[i]).field is Some ==> is_key_term(
            work,
            by.terms@[i],
            keys[i],
        )
}

/// A place changes nothing of what a term reads.
proof fn lemma_placed_key(work: Work, placed: Term, term: Term, key: Key)
    requires
        is_key_term(work, term, key),
        dressed(placed.formal(), term.formal()),
    ensures
        is_key_term(work, placed, key),
{
    assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] worth(
        w,
        placed,
        at,
        key_value(work.log_of(w), key, at.row),
    ) by {
        let v = key_value(work.log_of(w), key, at.row);
        assert(worth(w, term, at, v));
        assert forall|x: means::Term| #[trigger] says_term(placed.formal(), x) implies gives(
            w,
            x,
            at,
            v,
        ) by {
            lemma_dressed_term(placed.formal(), term.formal(), x);
        }
    }
}

/// Whether every step has as many keys as every other.
pub(super) open(super) spec fn are_paired(shared: Seq<Key>, terms: Seq<Written>) -> bool {
    forall|j: int, k: int|
        0 <= j < terms.len() && 0 <= k < terms.len() ==> (#[trigger] keys_at(
            shared,
            terms[j],
        )).len() == (#[trigger] keys_at(shared, terms[k])).len()
}

/// The keys that a step has to have a value of, once the steps agree: a step with an event
/// those that one of them needs, a missing event those it needs itself.
pub(super) open(super) spec fn needed_of(shared: Seq<Key>, terms: Seq<Written>, j: int) -> Seq<
    bool,
> {
    if terms[j].missing {
        own_needed(keys_at(shared, terms[j]))
    } else {
        Seq::new(keys_at(shared, terms[j]).len(), |p: int| is_required(shared, terms, p))
    }
}

/// The same after the first `place` keys are asked about.
spec fn alike_upto(
    shared: Seq<Key>,
    terms: Seq<Written>,
    j: int,
    place: int,
    needed: Seq<bool>,
) -> bool {
    let own = own_needed(keys_at(shared, terms[j]));
    &&& needed.len() == own.len()
    &&& forall|p: int|
        0 <= p < needed.len() ==> #[trigger] needed[p] == if p < place && !terms[j].missing {
            is_required(shared, terms, p)
        } else {
            own[p]
        }
}

// What a step asks of an event by itself.
impl Work<'_, '_> {
    /// Whether an event has a value of a field.
    pub(super) open(super) spec fn has_value(self, name: Seq<char>) -> Asks {
        |w: World, row: Record| there(field_of(self.log_of(w), name, row))
    }

    /// Whether an event has a value of each of some fields.
    pub(super) open(super) spec fn has_all(self, names: Seq<Seq<char>>) -> Asks {
        |w: World, row: Record|
            forall|i: int|
                0 <= i < names.len() ==> there(field_of(self.log_of(w), #[trigger] names[i], row))
    }

    /// Whether an event has a value of each key that is needed.
    pub(super) open(super) spec fn has_every(self, by: By) -> Asks {
        |w: World, row: Record|
            forall|k: int|
                0 <= k < by.names@.len() && (#[trigger] by.names@[k]) is Some && by.needed@[k]
                    ==> there(field_of(self.log_of(w), by.names@[k]->0@, row))
    }

    /// What a step asks of an event without the other steps: its category and condition, a
    /// time where a sequence reads another field for it, and the keys it needs where one may
    /// be missing.
    pub(super) open(super) spec fn step_asks(
        self,
        term: Written,
        by: By,
        optional: bool,
        timed: bool,
    ) -> Asks {
        |w: World, row: Record|
            {
                &&& term.events matches Some(events) ==> matches(
                    asked_at(self.log_of(w), Seq::empty(), row),
                    category_field(self.context),
                    events,
                )
                &&& timed && (self.context.timestamp matches Some(name) && name@ != "@timestamp"@)
                    ==> there(field_of(self.log_of(w), time_field(self.context), row))
                &&& optional ==> self.has_every(by)(w, row)
            }
    }
}

/// The fields of the needed keys among the first `n`.
pub(super) open(super) spec fn needed_names(by: By, n: int) -> Seq<Seq<char>>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if by.names@[n - 1] is Some && by.needed@[n - 1] {
        needed_names(by, n - 1).push(by.names@[n - 1]->0@)
    } else {
        needed_names(by, n - 1)
    }
}

proof fn lemma_needed_names(work: Work, by: By, n: int, w: World, row: Record)
    requires
        0 <= n <= by.names@.len(),
    ensures
        work.has_all(needed_names(by, n))(w, row) == forall|k: int|
            0 <= k < n && (#[trigger] by.names@[k]) is Some && by.needed@[k] ==> there(
                field_of(work.log_of(w), by.names@[k]->0@, row),
            ),
    decreases n,
{
    if n > 0 {
        lemma_needed_names(work, by, n - 1, w, row);
        let before = needed_names(by, n - 1);
        let now = needed_names(by, n);
        let log = work.log_of(w);
        if work.has_all(now)(w, row) {
            assert forall|k: int|
                0 <= k < n && (#[trigger] by.names@[k]) is Some && by.needed@[k] implies there(
                field_of(log, by.names@[k]->0@, row),
            ) by {
                if k < n - 1 {
                    assert forall|i: int| 0 <= i < before.len() implies there(
                        field_of(log, #[trigger] before[i], row),
                    ) by {
                        assert(now[i] == before[i]);
                    }
                } else {
                    assert(now[before.len() as int] == by.names@[k]->0@);
                }
            }
        }
        if forall|k: int|
            0 <= k < n && (#[trigger] by.names@[k]) is Some && by.needed@[k] ==> there(
                field_of(log, by.names@[k]->0@, row),
            ) {
            assert forall|i: int| 0 <= i < now.len() implies there(
                field_of(log, #[trigger] now[i], row),
            ) by {
                if i < before.len() {
                    assert(now[i] == before[i]);
                } else {
                    assert(by.names@[n - 1] is Some);
                }
            }
        }
    }
}

/// `present` of a field's column is true where the event has a value of the field.
proof fn lemma_presence(work: Work, r: Predicate, column: Term, name: Seq<char>)
    requires
        work.lower.renamed is None,
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                column.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        forall|q: Asked, w: World, at: Scope|
            #![trigger work.lower.fits(q, w, at), worth(w, column, at, value_of(q, name))]
            work.lower.fits(q, w, at) ==> worth(w, column, at, value_of(q, name)),
    ensures
        passes(r, work.has_value(name)),
{
    assert forall|p: means::Predicate, w: World, at: Scope|
        #![trigger says(r.formal(), p), tells(w, p, at, work.has_value(name)(w, at.row))]
        says(r.formal(), p) && admits(w.module, w.env) implies tells(
        w,
        p,
        at,
        work.has_value(name)(w, at.row),
    ) by {
        let q = asked_of(
            w,
            work.lower.of_ecs(),
            work.lower.source@,
            renamed(work.lower.renamed),
            at.row,
        );
        assert(renamed(work.lower.renamed) =~= Seq::empty());
        assert(work.lower.fits(q, w, at));
        let v = value_of(q, name);
        assert(worth(w, column, at, v));
        assert(field_of(work.log_of(w), name, at.row) == v);
        let x = p->Present_0;
        assert(gives(w, x, at, v));
        lemma_present_tells(w, x, at, v);
    }
}

/// `all` of the presences of some fields is true where the event has a value of each.
proof fn lemma_all_present(work: Work, r: Predicate, of: Seq<Predicate>, names: Seq<Seq<char>>)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(of, ps)),
        of.len() == names.len(),
        forall|i: int| 0 <= i < of.len() ==> passes(#[trigger] of[i], work.has_value(names[i])),
    ensures
        passes(r, work.has_all(names)),
{
    assert forall|p: means::Predicate, w: World, at: Scope|
        #![trigger says(r.formal(), p), tells(w, p, at, work.has_all(names)(w, at.row))]
        says(r.formal(), p) && admits(w.module, w.env) implies tells(
        w,
        p,
        at,
        work.has_all(names)(w, at.row),
    ) by {
        let ps = p->All_0;
        let hold = Seq::new(of.len(), |i: int| there(field_of(work.log_of(w), names[i], at.row)));
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            assert(passes(of[i], work.has_value(names[i])));
            assert(says(of[i].formal(), ps[i]));
            assert(tells(w, ps[i], at, work.has_value(names[i])(w, at.row)));
        }
        lemma_all_tells(w, ps, at, hold);
        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == work.has_all(names)(w, at.row))
            by {
            if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
                assert forall|i: int| 0 <= i < names.len() implies there(
                    field_of(work.log_of(w), #[trigger] names[i], at.row),
                ) by {
                    assert(hold[i]);
                }
            }
        }
    }
}

// The categories that are keys.
/// Whether every step has its brackets.
pub(super) open(super) spec fn have_brackets(terms: Seq<Written>) -> bool {
    forall|j: int| 0 <= j < terms.len() ==> (#[trigger] terms[j]).events is Some
}

/// Whether every key of every step is a field.
pub(super) open(super) spec fn are_fields(shared: Seq<Key>, terms: Seq<Written>) -> bool {
    forall|j: int, i: int|
        0 <= j < terms.len() && 0 <= i < keys_at(shared, terms[j]).len() ==> (#[trigger] keys_at(
            shared,
            terms[j],
        )[i]).field is Some
}

/// Whether the field of the category is one of the keys of a step that names a category.
pub(super) open(super) spec fn is_keyed(field: Seq<char>, shared: Seq<Key>, term: Written) -> bool {
    &&& term.events matches Some(events) && events.category is Some
    &&& names_of(keys_at(shared, term)).contains(field)
}

/// Whether no category is asked of a key that is `@timestamp`, which a module reads as the
/// time.
pub(super) open(super) spec fn asks_no_time(
    field: Seq<char>,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
) -> bool {
    forall|j: int|
        0 <= j < terms.len() && !terms[j].missing && is_keyed(field, shared, #[trigger] terms[j])
            ==> names_of(keys_at(shared, terms[n]))[place(
            names_of(keys_at(shared, terms[j])),
            field,
        )] != "@timestamp"@
}

/// Whether this is the category of a step that is one of its keys.
pub(super) open(super) spec fn is_category(
    one: KeyedCategory,
    field: Seq<char>,
    shared: Seq<Key>,
    terms: Seq<Written>,
) -> bool {
    &&& one.step < terms.len()
    &&& !terms[one.step as int].missing
    &&& is_keyed(field, shared, terms[one.step as int])
    &&& one.name@ == terms[one.step as int].events->0.category->0.name@
    &&& one.place == place(names_of(keys_at(shared, terms[one.step as int])), field)
}

/// Whether these are the categories that are keys, each step's with an event.
pub(super) open(super) spec fn are_categories(
    all: Seq<KeyedCategory>,
    field: Seq<char>,
    shared: Seq<Key>,
    terms: Seq<Written>,
) -> bool {
    &&& forall|k: int| 0 <= k < all.len() ==> is_category(#[trigger] all[k], field, shared, terms)
    &&& forall|j: int|
        0 <= j < terms.len() && !terms[j].missing && is_keyed(field, shared, #[trigger] terms[j])
            ==> exists|k: int| 0 <= k < all.len() && (#[trigger] all[k]).step == j
}

impl Work<'_, '_> {
    /// Whether an event is of a category, by a field.
    pub(super) open(super) spec fn is_at(self, field: Seq<char>, name: Seq<char>) -> Asks {
        |w: World, row: Record| is_of(asked_at(self.log_of(w), Seq::empty(), row), field, name)
    }

    /// Whether an event of step `n` is of the categories that the steps with an event ask of
    /// their keys.
    pub(super) open(super) spec fn of_asked(
        self,
        shared: Seq<Key>,
        terms: Seq<Written>,
        n: int,
    ) -> Asks {
        |w: World, row: Record|
            forall|j: int|
                0 <= j < terms.len() && !(#[trigger] terms[j]).missing ==> is_of_asked(
                    self.log_of(w),
                    shared,
                    terms[j],
                    terms[n],
                    row,
                )
    }

    /// Whether an event is of the category at place `k`, read by the key of its place.
    spec fn key_met(
        self,
        mine: Seq<Seq<char>>,
        asked: Seq<KeyedCategory>,
        k: int,
        w: World,
        row: Record,
    ) -> bool {
        is_of(
            asked_at(self.log_of(w), Seq::empty(), row),
            mine[asked[k].place as int],
            asked[k].name@,
        )
    }

    /// The same of each of the first `n`.
    spec fn meets_keys(self, mine: Seq<Seq<char>>, asked: Seq<KeyedCategory>, n: int) -> Asks {
        |w: World, row: Record|
            forall|k: int| 0 <= k < n ==> #[trigger] self.key_met(mine, asked, k, w, row)
    }
}

/// Whether a name is this one.
pub(super) closed spec fn is_name(name: Option<String>, field: Seq<char>) -> bool {
    name matches Some(name) && name@ == field
}

/// Whether a category and its key are those of one.
spec fn is_done_by(one: KeyedCategory, done: (usize, &str)) -> bool {
    one.place == done.0 && one.name@ == done.1@
}

spec fn is_own_done(asked: Seq<KeyedCategory>, step: int, done: (usize, &str)) -> bool {
    exists|k: int|
        0 <= k < asked.len() && (#[trigger] asked[k]).step == step && is_done_by(asked[k], done)
}

spec fn is_done_before(asked: Seq<KeyedCategory>, n: int, done: (usize, &str)) -> bool {
    exists|k: int| 0 <= k < n && is_done_by(#[trigger] asked[k], done)
}

/// Where a name is first, among some that have it.
proof fn lemma_place(names: Seq<Seq<char>>, name: Seq<char>, p: int)
    requires
        0 <= p < names.len(),
        names[p] == name,
        forall|q: int| 0 <= q < p ==> #[trigger] names[q] != name,
    ensures
        place(names, name) == p,
    decreases names.len(),
{
    if p > 0 {
        assert(names[0] != name);
        let rest = names.drop_first();
        assert forall|q: int| 0 <= q < p - 1 implies #[trigger] rest[q] != name by {
            assert(rest[q] == names[q + 1]);
        }
        lemma_place(rest, name, p - 1);
    }
}

/// The first place of a name that is among some names holds it.
proof fn lemma_found(names: Seq<Seq<char>>, name: Seq<char>)
    requires
        names.contains(name),
    ensures
        0 <= place(names, name) < names.len(),
        names[place(names, name)] == name,
    decreases names.len(),
{
    if names[0] != name {
        let rest = names.drop_first();
        let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
        assert(rest[i - 1] == name);
        lemma_found(rest, name);
    }
}

/// What the names of a step say of the field of the category.
proof fn lemma_keyed(
    field: Seq<char>,
    shared: Seq<Key>,
    terms: Seq<Written>,
    j: int,
    names: Seq<Option<String>>,
    at: Option<usize>,
)
    requires
        0 <= j < terms.len(),
        is_named(names, keys_at(shared, terms[j])),
        are_fields(shared, terms),
        match at {
            Some(p) => {
                &&& p < names.len()
                &&& is_name(names[p as int], field)
                &&& forall|q: int| 0 <= q < p ==> !is_name(#[trigger] names[q], field)
            },
            None => forall|q: int| 0 <= q < names.len() ==> !is_name(#[trigger] names[q], field),
        },
    ensures
        at is Some <==> names_of(keys_at(shared, terms[j])).contains(field),
        at matches Some(p) ==> p == place(names_of(keys_at(shared, terms[j])), field),
{
    let keys = keys_at(shared, terms[j]);
    let of = names_of(keys);
    assert forall|i: int| 0 <= i < keys.len() implies (#[trigger] of[i] == field) == is_name(
        names[i],
        field,
    ) by {
        assert(keys_at(shared, terms[j])[i].field is Some);
        assert(of[i] == keys[i].field->0.name@);
    }
    match at {
        Some(p) => {
            assert(of[p as int] == field);
            lemma_place(of, field, p as int);
        },
        None => {
            if of.contains(field) {
                let i = choose|i: int| 0 <= i < of.len() && of[i] == field;
                assert(!is_name(names[i], field));
            }
        },
    }
}

/// The place of a category is one of the keys of every step.
proof fn lemma_category_place(
    one: KeyedCategory,
    field: Seq<char>,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
)
    requires
        is_category(one, field, shared, terms),
        are_paired(shared, terms),
        asks_no_time(field, shared, terms, n),
        0 <= n < terms.len(),
    ensures
        one.place < keys_at(shared, terms[n]).len(),
        names_of(keys_at(shared, terms[n]))[one.place as int] != "@timestamp"@,
{
    let j = one.step as int;
    lemma_found(names_of(keys_at(shared, terms[j])), field);
    assert(keys_at(shared, terms[j]).len() == keys_at(shared, terms[n]).len());
    assert(terms[j] == terms[one.step as int]);
}

/// What a step asks itself is what it asks in its brackets.
proof fn lemma_own_category(
    work: Work,
    w: World,
    row: Record,
    one: KeyedCategory,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
)
    requires
        is_category(one, category_field(work.context), shared, terms),
        one.step == n,
        is_of_asked(work.log_of(w), shared, terms[n], terms[n], row),
    ensures
        is_of(
            asked_at(work.log_of(w), Seq::empty(), row),
            names_of(keys_at(shared, terms[n]))[one.place as int],
            one.name@,
        ),
{
}

proof fn lemma_meets_more(
    work: Work,
    mine: Seq<Seq<char>>,
    asked: Seq<KeyedCategory>,
    n: int,
    w: World,
    row: Record,
)
    requires
        0 <= n < asked.len(),
    ensures
        work.meets_keys(mine, asked, n + 1)(w, row) == (work.meets_keys(mine, asked, n)(w, row)
            && work.key_met(mine, asked, n, w, row)),
{
}

/// The categories of the keys, all of them, are what `is_of_asked` says of every step.
proof fn lemma_of_asked(
    work: Work,
    w: World,
    row: Record,
    asked: Seq<KeyedCategory>,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
)
    requires
        are_categories(asked, category_field(work.context), shared, terms),
        have_brackets(terms),
    ensures
        work.of_asked(shared, terms, n)(w, row) == work.meets_keys(
            names_of(keys_at(shared, terms[n])),
            asked,
            asked.len() as int,
        )(w, row),
{
    let field = category_field(work.context);
    let log = work.log_of(w);
    let mine = names_of(keys_at(shared, terms[n]));
    let keys = work.meets_keys(mine, asked, asked.len() as int)(w, row);
    if work.of_asked(shared, terms, n)(w, row) {
        assert forall|k: int| 0 <= k < asked.len() implies #[trigger] work.key_met(
            mine,
            asked,
            k,
            w,
            row,
        ) by {
            assert(is_category(asked[k], field, shared, terms));
            let j = asked[k].step as int;
            assert(is_of_asked(log, shared, terms[j], terms[n], row));
        }
    }
    if keys {
        assert forall|j: int|
            0 <= j < terms.len() && !(#[trigger] terms[j]).missing implies is_of_asked(
            log,
            shared,
            terms[j],
            terms[n],
            row,
        ) by {
            assert(terms[j].events is Some);
            if is_keyed(field, shared, terms[j]) {
                let k = choose|k: int| 0 <= k < asked.len() && (#[trigger] asked[k]).step == j;
                assert(is_category(asked[k], field, shared, terms));
                assert(work.key_met(mine, asked, k, w, row));
            }
        }
    }
}

/// A test of the category by a key's column is true where the event is of it by that field.
proof fn lemma_in_category(work: Work, r: Predicate, column: Term, key: Seq<char>, name: Seq<char>)
    requires
        work.lower.renamed is None,
        key != "@timestamp"@,
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, column, at, v)]
            worth(w, column, at, v) ==> true_when(
                w,
                r,
                at,
                one_meets(
                    w.env,
                    w.module.tokenizers,
                    means::Op::Eq,
                    Case::Exact,
                    v,
                    seq![Value::Str(name)],
                ),
            ),
        forall|q: Asked, w: World, at: Scope|
            #![trigger work.lower.fits(q, w, at), worth(w, column, at, value_of(q, key))]
            work.lower.fits(q, w, at) ==> worth(w, column, at, value_of(q, key)),
    ensures
        passes(r, work.is_at(key, name)),
{
    assert forall|p: means::Predicate, w: World, at: Scope|
        #![trigger says(r.formal(), p), tells(w, p, at, work.is_at(key, name)(w, at.row))]
        says(r.formal(), p) && admits(w.module, w.env) implies tells(
        w,
        p,
        at,
        work.is_at(key, name)(w, at.row),
    ) by {
        let q = asked_of(
            w,
            work.lower.of_ecs(),
            work.lower.source@,
            renamed(work.lower.renamed),
            at.row,
        );
        assert(renamed(work.lower.renamed) =~= Seq::empty());
        assert(work.lower.fits(q, w, at));
        let v = value_of(q, key);
        assert(worth(w, column, at, v));
        assert(column_of(key) == doubled(key));
    }
}

// What is asked of the keys.
/// Whether no step with an event has a part that Elasticsearch may read otherwise than the
/// meaning says.
pub(super) open(super) spec fn none_rewritten(shared: Seq<Key>, terms: Seq<Written>) -> bool {
    forall|j: int|
        0 <= j < terms.len() && !terms[j].missing ==> !is_rewritten(shared, #[trigger] terms[j])
}

/// Whether this is part `i` of step `j`, asked of the key it names first.
pub(super) open(super) spec fn stands_for(
    one: KeyAsked,
    shared: Seq<Key>,
    terms: Seq<Written>,
    j: int,
    i: int,
) -> bool {
    &&& one.step == j
    &&& *one.part == parts_of(terms[j])[i].2
    &&& one.place == place_of(shared, terms[j], i)
    &&& one.name@ == fields_of(parts_of(terms[j])[i].0)[0]
}

/// Whether this is a part that a step with an event carries to the others.
pub(super) open(super) spec fn is_carried_as(
    one: KeyAsked,
    shared: Seq<Key>,
    terms: Seq<Written>,
) -> bool {
    &&& one.step < terms.len()
    &&& !terms[one.step as int].missing
    &&& exists|i: int|
        is_carried(shared, terms[one.step as int], i) && #[trigger] stands_for(
            one,
            shared,
            terms,
            one.step as int,
            i,
        )
}

/// Whether this is a part of a step with an event, asked of the key it names first, which
/// reads keys alone.
pub(super) open(super) spec fn is_part_as(
    one: KeyAsked,
    shared: Seq<Key>,
    terms: Seq<Written>,
) -> bool {
    &&& one.step < terms.len()
    &&& !terms[one.step as int].missing
    &&& exists|i: int|
        0 <= i < parts_of(terms[one.step as int]).len() && #[trigger] stands_for(
            one,
            shared,
            terms,
            one.step as int,
            i,
        ) && reads_only(
            parts_of(terms[one.step as int])[i].0,
            names_of(keys_at(shared, terms[one.step as int])),
        )
}

/// Whether each of these is such a part.
pub(super) open(super) spec fn are_parts(
    all: Seq<KeyAsked>,
    shared: Seq<Key>,
    terms: Seq<Written>,
) -> bool {
    forall|k: int| 0 <= k < all.len() ==> is_part_as(#[trigger] all[k], shared, terms)
}

/// Whether these are the parts that are carried, all of them and no others.
pub(super) open(super) spec fn are_asked(
    all: Seq<KeyAsked>,
    shared: Seq<Key>,
    terms: Seq<Written>,
) -> bool {
    &&& forall|k: int| 0 <= k < all.len() ==> is_carried_as(#[trigger] all[k], shared, terms)
    &&& forall|j: int, i: int|
        0 <= j < terms.len() && !terms[j].missing && #[trigger] is_carried(shared, terms[j], i)
            ==> exists|k: int|
            0 <= k < all.len() && stands_for(#[trigger] all[k], shared, terms, j, i)
}

spec fn is_found(
    all: Seq<KeyAsked>,
    shared: Seq<Key>,
    terms: Seq<Written>,
    j: int,
    i: int,
) -> bool {
    exists|k: int| 0 <= k < all.len() && stands_for(#[trigger] all[k], shared, terms, j, i)
}

proof fn lemma_still_found(
    before: Seq<KeyAsked>,
    all: Seq<KeyAsked>,
    shared: Seq<Key>,
    terms: Seq<Written>,
    j: int,
    i: int,
)
    requires
        is_found(before, shared, terms, j, i),
        before.len() <= all.len(),
        forall|k: int| 0 <= k < before.len() ==> all[k] == #[trigger] before[k],
    ensures
        is_found(all, shared, terms, j, i),
{
    let k = choose|k: int|
        0 <= k < before.len() && stands_for(#[trigger] before[k], shared, terms, j, i);
    assert(all[k] == before[k]);
}

impl Work<'_, '_> {
    /// Whether an event of step `n` meets every part that is asked of the keys.
    pub(super) open(super) spec fn meets_all(
        self,
        shared: Seq<Key>,
        terms: Seq<Written>,
        n: int,
    ) -> Asks {
        |w: World, row: Record|
            forall|j: int, i: int|
                0 <= j < terms.len() && !terms[j].missing && is_carried(shared, terms[j], i)
                    ==> #[trigger] meets_asked(self.log_of(w), shared, terms, n, j, i, row)
    }

    /// Whether an event of step `n` meets every entry that the step does not ask itself.
    pub(super) closed spec fn meets_entries(
        self,
        shared: Seq<Key>,
        terms: Seq<Written>,
        asked: Seq<KeyAsked>,
        n: int,
    ) -> Asks {
        self.meets_others(names_of(keys_at(shared, terms[n])), asked, n, asked.len() as int)
    }

    /// Whether an event meets one of them, read for a step with these keys.
    spec fn meets_one(self, mine: Seq<Seq<char>>, one: KeyAsked) -> Asks {
        |w: World, row: Record|
            selects(
                asked_at(self.log_of(w), seq![(one.name@, mine[one.place as int])], row),
                *one.part,
            )
    }

    /// Whether an event meets the one at place `k`, where step `step` does not ask it itself.
    spec fn other_met(
        self,
        mine: Seq<Seq<char>>,
        asked: Seq<KeyAsked>,
        step: int,
        k: int,
        w: World,
        row: Record,
    ) -> bool {
        !asks_itself(asked, step, asked[k]) ==> self.meets_one(mine, asked[k])(w, row)
    }

    /// The same of each of the first `n`.
    spec fn meets_others(
        self,
        mine: Seq<Seq<char>>,
        asked: Seq<KeyAsked>,
        step: int,
        n: int,
    ) -> Asks {
        |w: World, row: Record|
            forall|k: int| 0 <= k < n ==> #[trigger] self.other_met(mine, asked, step, k, w, row)
    }
}

/// Whether one that is asked is this one, asked by step `step`.
spec fn is_asked_by(one: KeyAsked, step: int, of: KeyAsked) -> bool {
    &&& one.step == step
    &&& one.place == of.place
    &&& same_says(*one.part, *of.part)
}

spec fn asks_itself(asked: Seq<KeyAsked>, step: int, of: KeyAsked) -> bool {
    exists|m: int| 0 <= m < asked.len() && is_asked_by(#[trigger] asked[m], step, of)
}

proof fn lemma_others_more(
    work: Work,
    mine: Seq<Seq<char>>,
    asked: Seq<KeyAsked>,
    step: int,
    n: int,
    w: World,
    row: Record,
)
    requires
        0 <= n < asked.len(),
    ensures
        work.meets_others(mine, asked, step, n + 1)(w, row) == (work.meets_others(
            mine,
            asked,
            step,
            n,
        )(w, row) && work.other_met(mine, asked, step, n, w, row)),
{
}

/// The parts of a condition are each what is said by the part as it is written.
proof fn lemma_conjuncts_bare(e: Expr)
    ensures
        forall|i: int|
            0 <= i < conjuncts_said(e).len() ==> (#[trigger] conjuncts_said(e)[i]).0 == bare(
                conjuncts_said(e)[i].2,
            ).0,
    decreases e, 0nat,
{
    bare_is_part(e);
    let (core, negated) = bare(e);
    match core.says {
        Says::And(of) if !negated => {
            lemma_conjuncts_bare_in(of, of@.len());
            assert(conjuncts_said(e) == conjuncts_in(of, of@.len()));
        },
        _ => {
            assert(conjuncts_said(e) =~= seq![(core, negated, e)]);
        },
    }
}

proof fn lemma_conjuncts_bare_in(of: Vec<Expr>, n: nat)
    ensures
        forall|i: int|
            0 <= i < conjuncts_in(of, n).len() ==> (#[trigger] conjuncts_in(of, n)[i]).0 == bare(
                conjuncts_in(of, n)[i].2,
            ).0,
    decreases of, n,
{
    if n != 0 && n <= of@.len() {
        lemma_conjuncts_bare_in(of, (n - 1) as nat);
        lemma_conjuncts_bare(of@[n - 1]);
        let front = conjuncts_in(of, (n - 1) as nat);
        let last = conjuncts_said(of@[n - 1]);
        assert(conjuncts_in(of, n) == front + last);
        assert forall|i: int| 0 <= i < conjuncts_in(of, n).len() implies (#[trigger] conjuncts_in(
            of,
            n,
        )[i]).0 == bare(conjuncts_in(of, n)[i].2).0 by {
            if i < front.len() {
                assert(conjuncts_in(of, n)[i] == front[i]);
            } else {
                assert(conjuncts_in(of, n)[i] == last[i - front.len()]);
            }
        }
    }
}

/// What a part of a step's condition is to `asked_place`.
proof fn lemma_part(
    shared: Seq<Key>,
    terms: Seq<Written>,
    j: int,
    i: int,
    names: Seq<Option<String>>,
)
    requires
        0 <= j < terms.len(),
        0 <= i < parts_of(terms[j]).len(),
        !terms[j].missing,
        is_named(names, keys_at(shared, terms[j])),
        are_fields(shared, terms),
    ensures
        bare(parts_of(terms[j])[i].2).0 == parts_of(terms[j])[i].0,
        named(names) == names_of(keys_at(shared, terms[j])),
        forall|m: int| 0 <= m < names.len() ==> #[trigger] names[m] is Some,
        none_rewritten(shared, terms) ==> !is_rewritten_part(
            parts_of(terms[j])[i].0,
            names_of(keys_at(shared, terms[j])),
        ),
{
    let term = terms[j];
    let keys = keys_at(shared, term);
    let condition = term.events->0.condition->0;
    assert(term.events is Some && term.events->0.condition is Some);
    assert(parts_of(term) == conjuncts_said(condition));
    lemma_conjuncts_bare(condition);
    assert forall|m: int| 0 <= m < names.len() implies #[trigger] names[m] is Some by {
        assert(keys_at(shared, terms[j])[m].field is Some);
    }
    assert(named(names) =~= names_of(keys)) by {
        assert forall|m: int| 0 <= m < names.len() implies #[trigger] named(names)[m] == names_of(
            keys,
        )[m] by {
            assert(keys_at(shared, terms[j])[m].field is Some);
        }
    }
    if none_rewritten(shared, terms) {
        assert(!is_rewritten(shared, terms[j]));
        assert(!is_rewritten_part(conjuncts_said(condition)[i].0, names_of(keys)));
    }
}

/// The key that a part of keys alone names first is in its place.
proof fn lemma_first_key(
    shared: Seq<Key>,
    terms: Seq<Written>,
    j: int,
    i: int,
    names: Seq<Option<String>>,
)
    requires
        0 <= j < terms.len(),
        0 <= i < parts_of(terms[j]).len(),
        is_named(names, keys_at(shared, terms[j])),
        are_fields(shared, terms),
    ensures
        ({
            let part = parts_of(terms[j])[i].0;
            let of = names_of(keys_at(shared, terms[j]));
            reads_only(part, of) ==> {
                let p = place(of, fields_of(part)[0]);
                &&& 0 <= p < names.len()
                &&& names[p] matches Some(name) && name@ == fields_of(part)[0]
            }
        }),
{
    let part = parts_of(terms[j])[i].0;
    let keys = keys_at(shared, terms[j]);
    let of = names_of(keys);
    if reads_only(part, of) {
        assert(of.contains(fields_of(part)[0]));
        lemma_found(of, fields_of(part)[0]);
        let p = place(of, fields_of(part)[0]);
        assert(keys_at(shared, terms[j])[p].field is Some);
        assert(of[p] == keys[p].field->0.name@);
    }
}

/// The key a carried part is read by is one of every step's.
proof fn lemma_asked_key(one: KeyAsked, shared: Seq<Key>, terms: Seq<Written>, n: int)
    requires
        is_part_as(one, shared, terms),
        are_paired(shared, terms),
        0 <= n < terms.len(),
    ensures
        one.place < keys_at(shared, terms[n]).len(),
{
    let j = one.step as int;
    let i = choose|i: int|
        0 <= i < parts_of(terms[j]).len() && #[trigger] stands_for(one, shared, terms, j, i)
            && reads_only(parts_of(terms[j])[i].0, names_of(keys_at(shared, terms[j])));
    let part = parts_of(terms[j])[i].0;
    let of = names_of(keys_at(shared, terms[j]));
    assert(of.contains(fields_of(part)[0]));
    lemma_found(of, fields_of(part)[0]);
    assert(keys_at(shared, terms[j]).len() == keys_at(shared, terms[n]).len());
}

/// Where each part is met, so is each that a step does not ask itself.
proof fn lemma_meets_others(
    work: Work,
    w: World,
    row: Record,
    asked: Seq<KeyAsked>,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
    k: int,
)
    requires
        are_asked(asked, shared, terms),
        0 <= n < terms.len(),
        !terms[n].missing,
        0 <= k < asked.len(),
        work.meets_all(shared, terms, n)(w, row),
    ensures
        work.other_met(names_of(keys_at(shared, terms[n])), asked, n, k, w, row),
{
    if asks_itself(asked, n, asked[k]) {
        return;
    }
    let log = work.log_of(w);
    let one = asked[k];
    assert(is_carried_as(one, shared, terms));
    let j = one.step as int;
    let i = choose|i: int|
        is_carried(shared, terms[j], i) && #[trigger] stands_for(one, shared, terms, j, i);
    assert(meets_asked(log, shared, terms, n, j, i, row));
    if exists|own: int| #[trigger] asks_same(shared, terms[n], own, terms[j], i) {
        let own = choose|own: int| #[trigger] asks_same(shared, terms[n], own, terms[j], i);
        assert(is_carried(shared, terms[n], own));
        let m = choose|m: int|
            0 <= m < asked.len() && stands_for(#[trigger] asked[m], shared, terms, n, own);
        assert(is_asked_by(asked[m], n, one));
    }
    assert(meets_carried(log, shared, terms[j], i, terms[n], row));
}

/// Where each part that a step does not ask itself is met, each part is.
proof fn lemma_meets_each(
    work: Work,
    w: World,
    row: Record,
    asked: Seq<KeyAsked>,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
    j: int,
    i: int,
)
    requires
        are_asked(asked, shared, terms),
        0 <= n < terms.len(),
        !terms[n].missing,
        0 <= j < terms.len(),
        !terms[j].missing,
        is_carried(shared, terms[j], i),
        work.meets_others(names_of(keys_at(shared, terms[n])), asked, n, asked.len() as int)(
            w,
            row,
        ),
    ensures
        meets_asked(work.log_of(w), shared, terms, n, j, i, row),
{
    let log = work.log_of(w);
    let k = choose|k: int|
        0 <= k < asked.len() && stands_for(#[trigger] asked[k], shared, terms, j, i);
    if asks_itself(asked, n, asked[k]) {
        let m = choose|m: int|
            0 <= m < asked.len() && is_asked_by(#[trigger] asked[m], n, asked[k]);
        assert(is_carried_as(asked[m], shared, terms));
        let own = choose|own: int|
            is_carried(shared, terms[n], own) && #[trigger] stands_for(
                asked[m],
                shared,
                terms,
                n,
                own,
            );
        assert(asks_same(shared, terms[n], own, terms[j], i));
    } else {
        assert(work.other_met(names_of(keys_at(shared, terms[n])), asked, n, k, w, row));
        assert(meets_carried(log, shared, terms[j], i, terms[n], row));
    }
}

/// Asking each part that a step does not ask itself is what `meets_asked` says of all.
pub(super) proof fn lemma_meets_all(
    work: Work,
    w: World,
    row: Record,
    asked: Seq<KeyAsked>,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
)
    requires
        are_asked(asked, shared, terms),
        0 <= n < terms.len(),
        !terms[n].missing,
    ensures
        work.meets_all(shared, terms, n)(w, row) == work.meets_entries(shared, terms, asked, n)(
            w,
            row,
        ),
{
    let mine = names_of(keys_at(shared, terms[n]));
    let others = work.meets_others(mine, asked, n, asked.len() as int)(w, row);
    if work.meets_all(shared, terms, n)(w, row) {
        assert forall|k: int|
            0 <= k < asked.len() && !asks_itself(asked, n, asked[k]) implies selects(
            asked_at(
                work.log_of(w),
                seq![((#[trigger] asked[k]).name@, mine[asked[k].place as int])],
                row,
            ),
            *asked[k].part,
        ) by {
            lemma_meets_others(work, w, row, asked, shared, terms, n, k);
        }
    }
    if others {
        assert forall|j: int, i: int|
            0 <= j < terms.len() && !terms[j].missing && is_carried(
                shared,
                terms[j],
                i,
            ) implies #[trigger] meets_asked(work.log_of(w), shared, terms, n, j, i, row) by {
            lemma_meets_each(work, w, row, asked, shared, terms, n, j, i);
        }
    }
}

/// What the entries ask is the same in two states of one query that show the same log.
pub(super) proof fn lemma_same_entries(
    one: Work,
    two: Work,
    w: World,
    row: Record,
    shared: Seq<Key>,
    terms: Seq<Written>,
    asked: Seq<KeyAsked>,
    n: int,
)
    requires
        one.log_of(w) == two.log_of(w),
    ensures
        one.meets_entries(shared, terms, asked, n)(w, row) == two.meets_entries(
            shared,
            terms,
            asked,
            n,
        )(w, row),
{
    let mine = names_of(keys_at(shared, terms[n]));
    let len = asked.len() as int;
    if one.meets_others(mine, asked, n, len)(w, row) {
        assert forall|k: int| 0 <= k < len implies #[trigger] two.other_met(
            mine,
            asked,
            n,
            k,
            w,
            row,
        ) by {
            assert(one.other_met(mine, asked, n, k, w, row));
        }
    }
    if two.meets_others(mine, asked, n, len)(w, row) {
        assert forall|k: int| 0 <= k < len implies #[trigger] one.other_met(
            mine,
            asked,
            n,
            k,
            w,
            row,
        ) by {
            assert(two.other_met(mine, asked, n, k, w, row));
        }
    }
}

// The steps as they are read.
/// Whether a step is read as another: all of it but `runs`.
pub(super) open(super) spec fn same_step(one: Written, other: Written) -> bool {
    &&& one.at == other.at
    &&& one.events == other.events
    &&& one.by == other.by
    &&& one.missing == other.missing
}

/// Whether the steps that a function is given are read as these.
pub(super) open(super) spec fn reads(all: Seq<&Written>, terms: Seq<Written>) -> bool {
    &&& all.len() == terms.len()
    &&& forall|j: int|
        #![trigger all[j]]
        #![trigger terms[j]]
        0 <= j < terms.len() ==> same_step(*all[j], terms[j])
}

// What Elasticsearch takes.
/// The steps and, after them, `until`.
pub(super) open(super) spec fn and_until(terms: Seq<Written>, until: Option<Written>) -> Seq<
    Written,
> {
    match until {
        Some(until) => terms.push(until),
        None => terms,
    }
}

/// `whole::is_regular` of these steps, and of the same with `until`.
pub(super) open(super) spec fn is_regular_over(
    field: Seq<char>,
    shared: Seq<Key>,
    terms: Seq<Written>,
    every: Seq<Written>,
) -> bool {
    &&& have_brackets(every)
    &&& are_fields(shared, every)
    &&& are_paired(shared, every)
    &&& forall|n: int| 0 <= n < terms.len() ==> #[trigger] asks_no_time(field, shared, terms, n)
}

/// A step with its brackets, this many keys of its own, and no key but fields.
spec fn is_sound(shared: Seq<Key>, term: Written, count: int) -> bool {
    &&& term.events is Some
    &&& keys_at(shared, term).len() == count
    &&& forall|i: int|
        0 <= i < keys_at(shared, term).len() ==> (#[trigger] keys_at(shared, term)[i]).field is Some
}

/// What `is_odd` finds of the names of a step's keys is what its keys are.
proof fn lemma_odd(
    shared: Seq<Key>,
    read: Written,
    term: Written,
    names: Seq<Option<String>>,
    count: int,
)
    requires
        same_step(read, term),
        is_named(names, keys_at(shared, term)),
    ensures
        (read.events is Some && names.len() == count && forall|i: int|
            0 <= i < names.len() ==> (#[trigger] names[i]) is Some) == is_sound(
            shared,
            term,
            count,
        ),
{
    let keys = keys_at(shared, term);
    if forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i]) is Some {
        assert forall|i: int| 0 <= i < keys.len() implies (#[trigger] keys[i]).field is Some by {
            assert(names[i] is Some);
        }
    }
    if forall|i: int| 0 <= i < keys.len() ==> (#[trigger] keys[i]).field is Some {
        assert forall|i: int| 0 <= i < names.len() implies (#[trigger] names[i]) is Some by {
            assert(keys[i].field is Some);
        }
    }
}

/// A step that is not sound, where another has that many keys, is not as Elasticsearch takes.
proof fn lemma_not_regular(
    field: Seq<char>,
    shared: Seq<Key>,
    terms: Seq<Written>,
    every: Seq<Written>,
    n: int,
    count: int,
)
    requires
        0 <= n < every.len(),
        count == keys_at(shared, every[0]).len(),
        !is_sound(shared, every[n], count),
    ensures
        !is_regular_over(field, shared, terms, every),
{
    if is_regular_over(field, shared, terms, every) {
        assert(every[n].events is Some);
        assert(keys_at(shared, every[n]).len() == keys_at(shared, every[0]).len());
        assert forall|i: int| 0 <= i < keys_at(shared, every[n]).len() implies (#[trigger] keys_at(
            shared,
            every[n],
        )[i]).field is Some by {}
    }
}

proof fn lemma_sound(shared: Seq<Key>, every: Seq<Written>, count: int)
    requires
        forall|j: int| 0 <= j < every.len() ==> is_sound(shared, #[trigger] every[j], count),
    ensures
        have_brackets(every),
        are_fields(shared, every),
        are_paired(shared, every),
{
    assert forall|j: int| 0 <= j < every.len() implies (#[trigger] every[j]).events is Some by {
        assert(is_sound(shared, every[j], count));
    }
    assert forall|j: int, i: int|
        0 <= j < every.len() && 0 <= i < keys_at(shared, every[j]).len() implies (
    #[trigger] keys_at(shared, every[j])[i]).field is Some by {
        assert(is_sound(shared, every[j], count));
    }
    assert forall|j: int, k: int| 0 <= j < every.len() && 0 <= k < every.len() implies (
    #[trigger] keys_at(shared, every[j])).len() == (#[trigger] keys_at(shared, every[k])).len() by {
        assert(is_sound(shared, every[j], count));
        assert(is_sound(shared, every[k], count));
    }
}

/// The names of keys that are fields are those fields.
proof fn lemma_names(shared: Seq<Key>, term: Written, names: Seq<Option<String>>)
    requires
        is_named(names, keys_at(shared, term)),
    ensures
        names_of(keys_at(shared, term)).len() == names.len(),
        forall|i: int|
            0 <= i < names.len() && (#[trigger] names[i]) is Some ==> names_of(
                keys_at(shared, term),
            )[i] == names[i]->0@,
{
    let keys = keys_at(shared, term);
    assert forall|i: int| 0 <= i < names.len() && (#[trigger] names[i]) is Some implies names_of(
        keys,
    )[i] == names[i]->0@ by {
        assert(names[i] == names[i]);
    }
}

// What the events of a step are.
/// Whether a key is a field with `?`.
pub(super) open(super) spec fn is_optional(key: Key) -> bool {
    key.field matches Some(field) && field.optional
}

/// Whether no key of any step may be missing: none has a `?`.
pub(super) open(super) spec fn none_optional(shared: Seq<Key>, terms: Seq<Written>) -> bool {
    forall|j: int, i: int|
        0 <= j < terms.len() && 0 <= i < keys_at(shared, terms[j]).len() ==> ((#[trigger] keys_at(
            shared,
            terms[j],
        )[i]).field matches Some(field) ==> !field.optional)
}

/// Whether a key of the query or of one of some steps may be missing.
pub(super) open(super) spec fn has_optional_key(shared: Seq<Key>, terms: Seq<Written>) -> bool {
    ||| exists|i: int| 0 <= i < shared.len() && is_optional(#[trigger] shared[i])
    ||| exists|j: int, i: int|
        0 <= j < terms.len() && 0 <= i < terms[j].by@.len() && is_optional(
            #[trigger] terms[j].by@[i],
        )
}

/// Whether a value has no list and no null in it, as the rows of an index are: lists in
/// lists and nulls in lists are taken apart.
pub(super) open(super) spec fn is_flat(v: Value) -> bool {
    v matches Value::List(items) ==> forall|m: int|
        0 <= m < items.len() ==> !((#[trigger] items[m]) is List) && !(items[m] is Missing)
}

/// Whether what an event holds under each of some keys is so.
pub(super) open(super) spec fn are_taken_apart(log: Log, keys: Seq<Key>, row: Record) -> bool {
    forall|i: int| 0 <= i < keys.len() ==> is_flat(key_value(log, #[trigger] keys[i], row))
}

/// Whether an event has a value to join by under each of some keys.
pub(super) open(super) spec fn has_keys(log: Log, keys: Seq<Key>, row: Record) -> bool {
    forall|i: int| 0 <= i < keys.len() ==> (#[trigger] key_values(log, keys[i], row)).len() > 0
}

impl Work<'_, '_> {
    /// What the plan of step `n` of a sequence asks of an event.
    pub(super) open(super) spec fn event_asks(
        self,
        shared: Seq<Key>,
        terms: Seq<Written>,
        n: int,
        by: By,
        optional: bool,
    ) -> Asks {
        |w: World, row: Record|
            {
                &&& self.step_asks(terms[n], by, optional, true)(w, row)
                &&& !terms[n].missing ==> self.of_asked(shared, terms, n)(w, row) && self.meets_all(
                    shared,
                    terms,
                    n,
                )(w, row)
            }
    }
}

impl Work<'_, '_> {
    /// What the plan of step `n` asks of an event where `asked` are the parts that are asked
    /// of the keys: `event_asks` where they are all that are carried.
    pub(super) open(super) spec fn entry_asks(
        self,
        shared: Seq<Key>,
        terms: Seq<Written>,
        n: int,
        by: By,
        optional: bool,
        asked: Seq<KeyAsked>,
    ) -> Asks {
        |w: World, row: Record|
            {
                &&& self.step_asks(terms[n], by, optional, true)(w, row)
                &&& !terms[n].missing ==> self.of_asked(shared, terms, n)(w, row)
                    && self.meets_entries(shared, terms, asked, n)(w, row)
            }
    }
}

/// What the plan of `until` asks of an event, with a value of every key, is what makes it an
/// event of `until`.
pub(super) proof fn lemma_is_until(
    work: Work,
    w: World,
    row: Record,
    shared: Seq<Key>,
    until: Written,
    by: By,
)
    requires
        until.events is Some,
        time_of(work.log_of(w), row) is Some,
    ensures
        (work.step_asks(until, by, false, true)(w, row) && has_keys(
            work.log_of(w),
            keys_at(shared, until),
            row,
        )) == is_event_of(work.log_of(w), shared, until, row),
{
    assert(there(field_of(work.log_of(w), time_field(work.context), row)));
}

/// What the plan of `until` asks of an event is what makes it an event of `until`, where
/// `until` is asked for a value of the keys that it names without `?` and a step requires,
/// and no event that it asks for lacks a value of another such key.
pub(super) proof fn lemma_until_asks(
    work: Work,
    w: World,
    row: Record,
    shared: Seq<Key>,
    terms: Seq<Written>,
    until: Written,
    by: By,
    optional: bool,
)
    requires
        until.events is Some,
        time_of(work.log_of(w), row) is Some,
        are_fields(shared, seq![until]),
        is_named(by.names@, keys_at(shared, until)),
        by.needed@ == Seq::new(
            keys_at(shared, until).len(),
            |p: int| own_needed(keys_at(shared, until))[p] && is_required(shared, terms, p),
        ),
        are_taken_apart(work.log_of(w), keys_at(shared, until), row),
        matches(
            asked_at(work.log_of(w), Seq::empty(), row),
            category_field(work.context),
            until.events->0,
        ) ==> forall|p: int|
            0 <= p < keys_at(shared, until).len() && !is_required(shared, terms, p) ==> (
            #[trigger] key_values(work.log_of(w), keys_at(shared, until)[p], row)).len() > 0,
    ensures
        (work.step_asks(until, by, optional, true)(w, row) && (!optional ==> has_keys(
            work.log_of(w),
            keys_at(shared, until),
            row,
        ))) == is_event_of(work.log_of(w), shared, until, row),
{
    let log = work.log_of(w);
    let keys = keys_at(shared, until);
    let every = seq![until];
    assert(every[0] == until);
    lemma_is_until(work, w, row, shared, until, by);
    assert(work.step_asks(until, by, optional, true)(w, row) == (work.step_asks(
        until,
        by,
        false,
        true,
    )(w, row) && (optional ==> work.has_every(by)(w, row))));
    if optional && work.step_asks(until, by, false, true)(w, row) {
        if has_keys(log, keys, row) {
            assert forall|k: int|
                0 <= k < by.names@.len() && (#[trigger] by.names@[k]) is Some
                    && by.needed@[k] implies there(field_of(log, by.names@[k]->0@, row)) by {
                assert(keys_at(shared, every[0])[k].field is Some);
                assert(!is_optional(keys[k]));
                assert(key_values(log, keys[k], row).len() > 0);
                lemma_held(log, keys[k], row);
            }
        }
        if work.has_every(by)(w, row) {
            assert forall|k: int| 0 <= k < keys.len() implies (#[trigger] key_values(
                log,
                keys[k],
                row,
            )).len() > 0 by {
                assert(keys_at(shared, every[0])[k].field is Some);
                lemma_held(log, keys[k], row);
                if !is_optional(keys[k]) && is_required(shared, terms, k) {
                    assert(by.names@[k] is Some && by.needed@[k]);
                    assert(there(field_of(log, by.names@[k]->0@, row)));
                    assert(is_flat(key_value(log, keys[k], row)));
                }
            }
        }
    }
}

/// What a step asks in its brackets is what `is_of_asked` says it asks of itself.
pub(super) proof fn lemma_asks_own(
    work: Work,
    w: World,
    row: Record,
    shared: Seq<Key>,
    term: Written,
    by: By,
    optional: bool,
    timed: bool,
)
    requires
        term.events is Some,
        work.step_asks(term, by, optional, timed)(w, row),
    ensures
        is_of_asked(work.log_of(w), shared, term, term, row),
{
    let names = names_of(keys_at(shared, term));
    let field = category_field(work.context);
    if names.contains(field) {
        lemma_found(names, field);
    }
}

/// What is held under a key that is a field, without what is no value.
spec fn joined(log: Log, key: Key, row: Record) -> Seq<Value> {
    let value = key_value(log, key, row);
    if there(value) {
        listed(one(value)).filter(|v: Value| there(v))
    } else {
        Seq::empty()
    }
}

/// A key has values where its field has one, and each is one.
proof fn lemma_held(log: Log, key: Key, row: Record)
    ensures
        key_values(log, key, row) == if joined(log, key, row).len() == 0 && (key.field matches Some(
            field,
        ) && field.optional) {
            seq![Value::Missing]
        } else {
            joined(log, key, row)
        },
        joined(log, key, row).len() > 0 ==> there(key_value(log, key, row)),
        forall|m: int|
            0 <= m < joined(log, key, row).len() ==> there(#[trigger] joined(log, key, row)[m]),
        is_flat(key_value(log, key, row)) && there(key_value(log, key, row)) ==> joined(
            log,
            key,
            row,
        ).len() > 0,
{
    let value = key_value(log, key, row);
    let of = listed(one(value));
    let stays = |v: Value| there(v);
    assert forall|m: int| 0 <= m < joined(log, key, row).len() implies there(
        #[trigger] joined(log, key, row)[m],
    ) by {
        of.lemma_filter_pred(stays, m);
    }
    if is_flat(value) && there(value) {
        reveal_with_fuel(one, 3);
        match value {
            Value::List(items) => {
                assert(items.len() > 0) by {
                    if items.len() == 0 {
                        assert(items =~= Seq::empty());
                    }
                }
                assert(!(items[0] is List) && !(items[0] is Missing));
                if items.len() == 1 {
                    assert(one(value) == items[0]);
                    assert(of =~= seq![items[0]]);
                } else {
                    assert(of == items);
                }
            },
            _ => {
                assert(of =~= seq![value]);
            },
        }
        assert(stays(of[0]));
        of.lemma_filter_contains(stays, 0);
    }
}

/// What the plan of a step asks of an event, with a value of every key, is what makes it an
/// event of the step.
pub(super) proof fn lemma_is_step(
    work: Work,
    w: World,
    row: Record,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
    by: By,
    optional: bool,
)
    requires
        0 <= n < terms.len(),
        have_brackets(terms),
        are_fields(shared, terms),
        !optional ==> none_optional(shared, terms),
        is_named(by.names@, keys_at(shared, terms[n])),
        by.needed@ == needed_of(shared, terms, n),
        time_of(work.log_of(w), row) is Some,
        are_taken_apart(work.log_of(w), keys_at(shared, terms[n]), row),
    ensures
        (work.event_asks(shared, terms, n, by, optional)(w, row) && has_keys(
            work.log_of(w),
            keys_at(shared, terms[n]),
            row,
        )) == is_of_step(work.log_of(w), shared, terms, n, row),
{
    let log = work.log_of(w);
    let term = terms[n];
    let keys = keys_at(shared, term);
    assert(term.events is Some);
    assert(is_event_of(log, shared, term, row) == (matches(
        asked_at(log, Seq::empty(), row),
        category_field(work.context),
        term.events->0,
    ) && has_keys(log, keys, row)));
    if has_keys(log, keys, row) {
        assert(there(field_of(log, time_field(work.context), row)));
        if !term.missing {
            if optional {
                if work.has_every(by)(w, row) {
                    lemma_required_of(work, w, row, shared, terms, n, by);
                }
            } else {
                lemma_required_all(log, row, shared, terms, n);
            }
            if has_required(log, shared, terms, term, row) {
                lemma_every_of(work, w, row, shared, terms, n, by);
            }
        } else {
            lemma_every_own(work, w, row, shared, terms, n, by);
        }
    }
}

/// An event that has each needed key has a value of each key that a step makes it have.
pub(super) proof fn lemma_required_of(
    work: Work,
    w: World,
    row: Record,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
    by: By,
)
    requires
        0 <= n < terms.len(),
        !terms[n].missing,
        are_fields(shared, terms),
        is_named(by.names@, keys_at(shared, terms[n])),
        by.needed@ == needed_of(shared, terms, n),
        are_taken_apart(work.log_of(w), keys_at(shared, terms[n]), row),
        work.has_every(by)(w, row),
    ensures
        has_required(work.log_of(w), shared, terms, terms[n], row),
{
    let log = work.log_of(w);
    let keys = keys_at(shared, terms[n]);
    assert forall|i: int| 0 <= i < keys.len() && is_required(shared, terms, i) implies exists|
        v: Value,
    |
        there(v) && #[trigger] key_values(log, keys_at(shared, terms[n])[i], row).contains(v) by {
        assert(keys_at(shared, terms[n])[i].field is Some);
        assert(by.names@[i] is Some && by.needed@[i]);
        assert(there(field_of(log, by.names@[i]->0@, row)));
        assert(is_flat(key_value(log, keys[i], row)));
        lemma_held(log, keys[i], row);
        assert(joined(log, keys[i], row).len() > 0);
        let v = joined(log, keys[i], row)[0];
        assert(key_values(log, keys[i], row) == joined(log, keys[i], row));
        assert(there(v));
        assert(key_values(log, keys_at(shared, terms[n])[i], row)[0] == v);
        assert(key_values(log, keys_at(shared, terms[n])[i], row).contains(v));
    }
}

/// Where no key may be missing, a value of every key is one of each that is required.
pub(super) proof fn lemma_required_all(
    log: Log,
    row: Record,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
)
    requires
        0 <= n < terms.len(),
        are_fields(shared, terms),
        none_optional(shared, terms),
        has_keys(log, keys_at(shared, terms[n]), row),
    ensures
        has_required(log, shared, terms, terms[n], row),
{
    let keys = keys_at(shared, terms[n]);
    assert forall|i: int| 0 <= i < keys.len() && is_required(shared, terms, i) implies exists|
        v: Value,
    |
        there(v) && #[trigger] key_values(log, keys_at(shared, terms[n])[i], row).contains(v) by {
        assert(keys_at(shared, terms[n])[i].field is Some);
        assert(key_values(log, keys[i], row).len() > 0);
        lemma_held(log, keys[i], row);
        assert(joined(log, keys[i], row).len() > 0);
        let v = joined(log, keys[i], row)[0];
        assert(key_values(log, keys[i], row) == joined(log, keys[i], row));
        assert(there(v));
        assert(key_values(log, keys_at(shared, terms[n])[i], row)[0] == v);
        assert(key_values(log, keys_at(shared, terms[n])[i], row).contains(v));
    }
}

/// An event with a value of each required key has each needed one.
pub(super) proof fn lemma_every_of(
    work: Work,
    w: World,
    row: Record,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
    by: By,
)
    requires
        0 <= n < terms.len(),
        !terms[n].missing,
        are_fields(shared, terms),
        is_named(by.names@, keys_at(shared, terms[n])),
        by.needed@ == needed_of(shared, terms, n),
        has_required(work.log_of(w), shared, terms, terms[n], row),
    ensures
        work.has_every(by)(w, row),
{
    let log = work.log_of(w);
    let keys = keys_at(shared, terms[n]);
    assert forall|k: int|
        0 <= k < by.names@.len() && (#[trigger] by.names@[k]) is Some
            && by.needed@[k] implies there(field_of(log, by.names@[k]->0@, row)) by {
        assert(keys_at(shared, terms[n])[k].field is Some);
        assert(is_required(shared, terms, k));
        let v = choose|v: Value|
            there(v) && #[trigger] key_values(log, keys_at(shared, terms[n])[k], row).contains(v);
        lemma_held(log, keys[k], row);
        assert(joined(log, keys[k], row).len() > 0) by {
            if joined(log, keys[k], row).len() == 0 {
                let of = key_values(log, keys[k], row);
                let m = choose|m: int| 0 <= m < of.len() && of[m] == v;
                assert(v == Value::Missing);
            }
        }
    }
}

/// A missing event needs its own keys alone, which it has where it has a value of every key.
proof fn lemma_every_own(
    work: Work,
    w: World,
    row: Record,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
    by: By,
)
    requires
        0 <= n < terms.len(),
        terms[n].missing,
        are_fields(shared, terms),
        is_named(by.names@, keys_at(shared, terms[n])),
        by.needed@ == needed_of(shared, terms, n),
        has_keys(work.log_of(w), keys_at(shared, terms[n]), row),
    ensures
        work.has_every(by)(w, row),
{
    let log = work.log_of(w);
    let keys = keys_at(shared, terms[n]);
    assert forall|k: int|
        0 <= k < by.names@.len() && (#[trigger] by.names@[k]) is Some
            && by.needed@[k] implies there(field_of(log, by.names@[k]->0@, row)) by {
        assert(keys_at(shared, terms[n])[k].field is Some);
        assert(by.needed@[k] == own_needed(keys)[k]);
        assert(key_values(log, keys[k], row).len() > 0);
        lemma_held(log, keys[k], row);
    }
}

} // verus!
