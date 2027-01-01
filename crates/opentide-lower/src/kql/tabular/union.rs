//! `union`: its legs, and the columns that have several types among them.
//!
//! A `union` whose tables give no name two types is proved to give the rows of each
//! ([`crate::kql::united`]), with the names of `withsource`, or with `kind=inner` of the columns
//! that every table has. Where a name has two types, and with neither, it is a column for each
//! ([`crate::kql::typed_names`]). The rest is not yet.
//!
//! Verus: pending #5243

#[cfg(verus_keep_ghost)]
use crate::kql::sourced::hand;
use std::collections::BTreeSet;
use std::rc::Rc;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::beside::_VERUS_VERIFIED_first_free;
use super::beside::{add_shared, first_free, names_of, with_number};
use super::columns::list_of;
use super::sources::writes;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};
use crate::kql::copies::Copies;
#[cfg(verus_keep_ghost)]
use crate::kql::distinct::is_field;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::joined::{clashes, in_all, leg_name, leg_names};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::rows::has_column;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::rows::names_of as names_read;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::values::type_name;
#[cfg(verus_keep_ghost)]
use crate::kql::shared_columns::held;
#[cfg(verus_keep_ghost)]
use crate::kql::sourced::names_of_query;
#[cfg(verus_keep_ghost)]
use crate::kql::staged::{is_typed, looks_typed, typed_as, typed_split};
#[cfg(verus_keep_ghost)]
use crate::kql::tagged::{all_tagged, is_map, is_tagged, lemma_tag_free, names_legs, tags_of};
use crate::kql::tree::{Leg, Union};
#[cfg(verus_keep_ghost)]
use crate::kql::tree::{Primary, Stands};
#[cfg(verus_keep_ghost)]
use crate::kql::typed_names::{
    clashing, closed, is_leg, is_legs, is_retyped, lemma_flat_columns, lemma_leg_split,
    lemma_splits_next, lemma_splits_one, lemma_unknown_listed, splits_part,
};
#[cfg(verus_keep_ghost)]
use crate::kql::typed_names::{
    columns_of, flat, lemma_typing_all, lemma_typing_new, lemma_typing_next, lemma_typing_none,
    lemma_typing_there, listed, lists_name, named_types, plain_of, typing, untaken,
};
#[cfg(verus_keep_ghost)]
use crate::kql::typed_names::{each_found, is_split_up, plainly, sets_moved};
use crate::kql::types::{Columns, Table, Type};
#[cfg(verus_keep_ghost)]
use crate::kql::united::{
    all_bare, columns_seen, gathers, has_renamed, is_one_more, is_split, is_together, is_union_of,
    is_unshared, lemma_gathers_none, lemma_gathers_one, lemma_merges_clash, lemma_merges_new,
    lemma_merges_next, lemma_merges_none, lemma_merges_same, lemma_no_union, lemma_typed_union,
    lemma_union_past, lemma_union_split, lemma_united, merges, plans_of, puts_texts, walks_union,
};
#[cfg(verus_keep_ghost)]
use crate::kql::united::{is_kept, reads_names};
use crate::kql::{Kql, MOST_WORK, looked_up};
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair, nodes::is_node};
use crate::words::BoxRows;
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;

/// A name nobody has yet: itself, or with the first number that makes it one.
pub(super) fn fresh(name: &str, taken: impl Fn(&str) -> bool) -> String {
    if !taken(name) {
        return name.to_owned();
    }
    let mut n = 1_usize;
    loop {
        let one = format!("{name}{n}");
        if !taken(&one) {
            return one;
        }
        n += 1;
    }
}

/// Names numbered apart, as Kusto does: the first of several that are one keeps its name, and
/// each after it gets the first number that makes it none of them all.
pub(super) fn apart(names: &[String]) -> Vec<String> {
    let mut taken: BTreeSet<String> = names.iter().cloned().collect();
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    let mut out: Vec<String> = Vec::new();
    for name in names {
        if seen.insert(name) {
            out.push(name.clone());
            continue;
        }
        let one = fresh(name, |n| taken.contains(n));
        taken.insert(one.clone());
        out.push(one);
    }
    out
}

/// A column of a `union` that has one name and several types in its legs, for
/// one of those types.
#[verus_verify]
pub(in crate::kql) struct Split {
    pub(in crate::kql) of: String,
    pub(in crate::kql) ty: Type,
    /// Its name after the `union`.
    pub(in crate::kql) now: String,
}

/// Those columns. A name that a leg has already, one of `before`, gets a number.
fn by_type(all: &[(String, Vec<Type>)], before: &[String]) -> Vec<Split> {
    let taken: BTreeSet<String> = before.iter().cloned().collect();
    all.iter()
        .filter(|(_, types)| types.len() > 1)
        .flat_map(|(of, types)| types.iter().map(move |ty| (of, *ty)))
        .map(|(of, ty)| {
            let plain = typed_name(of, ty);
            let now = if writes(&taken, &plain) {
                first_free(&plain, &taken)
            } else {
                plain
            };
            Split {
                of: of.clone(),
                ty,
                now,
            }
        })
        .collect()
}

/// What a leg of a `union` sets, and what it then drops, for its columns to have
/// the names they have after it. `all` are the columns the `union` keeps.
fn renamed_by_type(
    leg: &Table,
    all: &[(String, Vec<Type>)],
    split: &[Split],
) -> (Vec<(String, Term)>, Vec<String>) {
    let mut set = Vec::new();
    let mut gone = Vec::new();
    for (now, ty) in &leg.columns {
        let was = leg.before(now);
        if !all.iter().any(|(name, _)| name == was) {
            // `kind=inner` leaves it out.
            continue;
        }
        let mut named = split.iter().filter(|one| one.of == was).peekable();
        let to = if named.peek().is_none() {
            was
        } else if let Some(one) = named.find(|one| one.ty == *ty) {
            one.now.as_str()
        } else {
            // Of a type nobody knows, it is neither. Under its old name, a later
            // stage would take it for a column of that name.
            gone.push(now.clone());
            continue;
        };
        if to != now {
            set.push((to.to_owned(), Term::field(now, None)));
            gone.push(now.clone());
        }
    }
    (set, gone)
}

/// Where some columns have this name.
#[verus_spec(r =>
    ensures
        match r {
            Some(k) => k < columns@.len() && known(columns@)[k as int] == (name@, columns@[k as int].1),
            None => forall|k: int|
                0 <= k < columns@.len() ==> (#[trigger] known(columns@)[k]).0 != name@,
        },
)]
fn place_of(columns: &[(String, Type)], name: &str) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] known(columns@)[k]).0 != name@,
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if columns[i].0.as_str() == name {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Puts the columns of one more table of a `union` beside those of the tables before it.
/// Not where a name has two types then.
#[verus_spec(r =>
    requires
        i < of@.len(),
        merges(columns_seen(of@), i as nat, 0, known(old(all)@)),
    ensures
        r ==> merges(columns_seen(of@), (i + 1) as nat, 0, known(final(all)@)),
        !r ==> exists|name: Seq<char>| #[trigger] clashes(columns_seen(of@), name),
)]
fn puts_beside(all: &mut Columns, of: &[Table], i: usize) -> bool {
    let columns = &of[i].columns;
    let mut m = 0;
    proof! { assert(columns_seen(of@)[i as int] == known(columns@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < of@.len(),
            m <= columns@.len(),
            columns_seen(of@)[i as int] == known(columns@),
            merges(columns_seen(of@), i as nat, m as nat, known(all@)),
        decreases columns@.len() - m,
    ))]
    while m < columns.len() {
        let (name, ty) = (&columns[m].0, columns[m].1);
        proof! { assert(known(columns@)[m as int] == (name@, ty)); }
        match place_of(all, name) {
            Some(k) => {
                if !all[k].1.is(ty) {
                    proof! {
                        lemma_merges_clash(columns_seen(of@), i as nat, m as nat, known(all@), k as int);
                    }
                    return false;
                }
                proof! {
                    lemma_merges_same(columns_seen(of@), i as nat, m as nat, known(all@), k as int);
                }
            }
            None => {
                proof! {
                    lemma_merges_new(columns_seen(of@), i as nat, m as nat, known(all@), (name@, ty));
                }
                proof_decl! { let ghost was = all@; }
                all.push((name.clone(), ty));
                proof! { assert(known(all@) =~= known(was).push((name@, ty))); }
            }
        }
        m += 1;
    }
    proof! { lemma_merges_next(columns_seen(of@), i as nat, known(all@)); }
    true
}

#[verus_verify]
impl Kql<'_> {
    /// `union`: the rows of every leg. Columns of one name and two types become
    /// two, `a_long` and `a_string`, or `a_long1` where a leg has an `a_long`.
    #[verus_spec(r =>
        ensures
            walks_union(*old(self), input, *final(self), r, *of),
        decreases *of, 2nat,
    )]
    #[expect(clippy::too_many_lines, reason = "each way out has its lemma")]
    pub(super) fn union(&mut self, of: &Union, input: Option<Table>, at: ByteSpan) -> Table {
        proof_decl! { let ghost given = input; }
        if names_nothing(of) {
            let r = self.nameless(input, at);
            proof! { lemma_no_union(*old(self), given, *self, r, *of); }
            return r;
        }
        let first = input.is_some();
        let mut tables: Vec<Table> = Vec::new();
        if let Some(input) = input {
            tables.push(input);
        }
        proof! {
            assert(tables@ =~= match given {
                Some(t) => seq![t],
                None => Seq::empty(),
            });
            lemma_gathers_none(*self, given, tables@, of.legs@);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.legs@.len(),
                given == input,
                first == (given is Some),
                tables@.len() == i + if first { 1int } else { 0 },
                gathers(*old(self), given, *self, tables@, of.legs@, i as nat),
            decreases of.legs@.len() - i,
        ))]
        while i < of.legs.len() {
            if self.is_too_much() {
                let r = Self::nowhere(Plan::values(Vec::new(), Vec::new()));
                proof! { lemma_union_past(*old(self), given, *self, tables@, *self, r, *of, i as nat); }
                return r;
            }
            proof_decl! { let ghost was = *self; }
            // What was too large for a module stays so, whatever a leg does.
            let large = self.s.take_large();
            proof_decl! { let ghost clean = *self; }
            let table = self.primary(&of.legs[i].of);
            proof_decl! { let ghost done = *self; }
            self.s.again_large(large);
            proof! {
                lemma_gathers_one(
                    *old(self), given, was, tables@, clean, done, table, *self, of.legs@, i as nat,
                );
            }
            tables.push(table);
            i += 1;
        }
        proof_decl! { let ghost (mid, all) = (*self, tables@); }
        // `kind=inner` with `withsource`, or of a table whose columns are not all known, is
        // not proved.
        if of.inner && (of.tag.is_some() || any_open(&tables)) {
            let r = self.mixed_union(of, tables, first);
            proof! { lemma_union_split(*old(self), given, mid, all, *self, r, *of); }
            return r;
        }
        let Some(columns) = self.beside(&tables, of) else {
            // The names of several types alone, without `withsource` or `kind=inner`.
            if of.tag.is_none() && !of.inner && !some_renamed(&tables) {
                let before = self.work;
                let Some(list) = self.typed_list(&tables) else {
                    let r = Self::nowhere(Plan::values(Vec::new(), Vec::new()));
                    proof! {
                        lemma_union_past(
                            *old(self), given, mid, all, *self, r, *of, of.legs@.len(),
                        );
                    }
                    return r;
                };
                proof_decl! { let ghost listing = listed(list@); }
                if let Some(list) = all_known(list) {
                    let r = self.by_names_and_types(tables, list);
                    proof! { lemma_typed_union(*old(self), given, mid, all, *self, r, *of); }
                    return r;
                }
                proof! {
                    let k = choose|k: int|
                        0 <= k < listing.len() && (#[trigger] listing[k]).1.len() > 1
                            && listing[k].1.contains(Type::Unknown);
                    lemma_unknown_listed(columns_seen(all), k);
                }
                self.work = before;
            }
            let r = self.mixed_union(of, tables, first);
            proof! { lemma_union_split(*old(self), given, mid, all, *self, r, *of); }
            return r;
        };
        if self.is_too_much() {
            let r = Self::nowhere(Plan::values(Vec::new(), Vec::new()));
            proof! {
                lemma_union_past(*old(self), given, mid, all, *self, r, *of, of.legs@.len());
            }
            return r;
        }
        proof_decl! { let ghost apart = known(columns@); }
        let (tables, columns) = match &of.tag {
            Some(tag) => named_by_table(of, tag, tables, columns, first),
            None => (tables, columns),
        };
        proof_decl! { let ghost put = tables@; }
        let columns = if of.inner {
            shared(&tables, columns)
        } else {
            columns
        };
        let r = self.together(tables, columns, of.inner);
        proof! { lemma_united(*old(self), given, mid, all, put, apart, *self, r, *of); }
        r
    }

    /// The columns of some tables beside each other, each name once. None where a name has two
    /// types, a column has a name that a `union` gave it, or the column of `withsource` is not one
    /// more.
    #[verus_spec(r =>
        ensures
            *final(self) == (Kql { work: final(self).work, ..*old(self) }),
            final(self).work >= old(self).work,
            match r {
                Some(columns) => final(self).work < MOST_WORK ==> merges(
                    columns_seen(tables@),
                    tables@.len(),
                    0,
                    known(columns@),
                ) && is_one_more(tables@, of.tag),
                None => is_split(tables@, of.tag) && (of.tag is None ==> old(self).work < MOST_WORK),
            },
    )]
    fn beside(&mut self, tables: &[Table], of: &Union) -> Option<Columns> {
        let before = self.work;
        let mut all: Columns = Vec::new();
        proof! {
            assert(known(all@) =~= Seq::empty());
            lemma_merges_none(columns_seen(tables@));
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= tables@.len(),
                before == old(self).work,
                *self == (Kql { work: self.work, ..*old(self) }),
                self.work >= old(self).work,
                merges(columns_seen(tables@), i as nat, 0, known(all@)),
            decreases tables@.len() - i,
        ))]
        while i < tables.len() {
            self.takes_looked_up(tables[i].columns.len(), all.len());
            if self.is_too_much() {
                return Some(all);
            }
            // Both ways count from here again.
            if any_renamed(&tables[i]) || !puts_beside(&mut all, tables, i) {
                self.work = before;
                return None;
            }
            i += 1;
        }
        let apart = match &of.tag {
            Some(tag) => {
                proof! { lemma_tag_free(columns_seen(tables@), known(all@), tag@); }
                tables.len() > 1 && place_of(&all, tag).is_none()
            }
            None => true,
        };
        if !apart {
            self.work = before;
            return None;
        }
        Some(all)
    }

    /// The names of the columns of some tables, each once with the types that they give it,
    /// both in the order they first stand. None where too much was looked up.
    #[verus_spec(r =>
        ensures
            *final(self) == (Kql { work: final(self).work, ..*old(self) }),
            final(self).work >= old(self).work,
            r matches Some(all) ==> listed(all@) == named_types(columns_seen(tables@)),
            r is None ==> final(self).work >= MOST_WORK,
    )]
    fn typed_list(&mut self, tables: &[Table]) -> Option<Vec<(String, Vec<Type>)>> {
        proof_decl! { let ghost of = columns_seen(tables@); }
        let mut all: Vec<(String, Vec<Type>)> = Vec::new();
        proof! {
            assert(listed(all@) =~= Seq::empty());
            lemma_typing_none(of);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= tables@.len(),
                of == columns_seen(tables@),
                *self == (Kql { work: self.work, ..*old(self) }),
                self.work >= old(self).work,
                typing(of, i as nat, 0, listed(all@)),
            decreases tables@.len() - i,
        ))]
        while i < tables.len() {
            self.takes_looked_up(tables[i].columns.len(), all.len());
            if self.is_too_much() {
                return None;
            }
            types_beside(&mut all, tables, i);
            i += 1;
        }
        proof! { lemma_typing_all(of, listed(all@)); }
        Some(all)
    }

    /// The rows of some tables where a name has several types: a column for each.
    #[verus_spec(r =>
        requires
            listed(all@) == named_types(columns_seen(tables@)),
        ensures
            final(self).s == old(self).s,
            final(self).work == old(self).work,
            untaken(listed(all@)) && closed(names_of_query(*old(self).names), listed(all@)) ==> {
                &&& *final(self) == *old(self)
                &&& is_retyped(*old(self).names, tables@, r)
            },
    )]
    fn by_names_and_types(&mut self, tables: Vec<Table>, all: Vec<(String, Vec<Type>)>) -> Table {
        proof_decl! {
            let ghost (of, list, before) = (tables@, listed(all@), *self);
            let ghost seen = columns_seen(of);
            let ghost good = untaken(list) && closed(names_of_query(hand(before).2), list);
        }
        let (columns, split) = self.columns_by_type(&all);
        let open = any_open(&tables);
        let mut copies = Copies::under(&tables);
        let mut plans: Vec<Plan> = Vec::with_capacity(tables.len());
        proof! { lemma_flat_columns(seen); }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == of,
                seen == columns_seen(of),
                plans@.len() == iter.index(),
                good ==> splits_part(split@, named_types(seen), named_types(seen).len() as int, 0),
                good ==> plainly(split@),
                good ==> forall|i: int|
                    0 <= i < plans@.len() && (#[trigger] of[i]).copies.keeps_none()
                        && of[i].order@.len() == 0 ==> is_leg(of[i].plan.formal(), seen, i, plans@[i].formal()),
        ))]
        for leg in tables {
            proof_decl! { let ghost (i, given) = (plans@.len() as int, leg); }
            let leg = Self::unordered(leg);
            proof_decl! { let ghost input = leg.plan.formal(); }
            let (set, gone) = renamed_typed(&leg.columns, &split);
            proof! {
                assert(of[i] == given);
                assert(seen[i] == known(given.columns@));
                if good && given.copies.keeps_none() && given.order@.len() == 0 {
                    lemma_leg_split(seen, split@, i);
                }
            }
            proof_decl! { let ghost (sets, goes) = (set@, gone@); }
            let plan = if set.is_empty() && gone.is_empty() {
                leg.plan
            } else {
                leg.plan.remapped(set, gone)
            };
            proof! {
                if good && given.copies.keeps_none() && given.order@.len() == 0 {
                    let moved = seen[i].filter(clashing(seen));
                    assert(goes.map_values(|n: String| n@).len() == goes.len());
                    assert(names_read(moved).len() == moved.len());
                    assert(input == given.plan.formal());
                    assert(sets_moved(sets, moved));
                    if moved.len() > 0 {
                        assert(is_node(
                            plan.formal(),
                            "map"@,
                            seq![("input"@, input), ("set"@, each_pair(sets)), ("drop"@, each(goes))],
                        ));
                    }
                    assert(is_leg(input, seen, i, plan.formal()));
                }
            }
            plans.push(plan);
        }
        proof_decl! { let ghost parts = plans@; }
        let alone = plans.len() == 1;
        let plan = match plans.pop() {
            Some(one) if alone => one,
            Some(last) => {
                plans.push(last);
                proof! { assert(plans@ =~= parts); }
                Plan::union(plans)
            }
            None => Plan::values(Vec::new(), Vec::new()),
        };
        proof_decl! { let ghost under = plan.formal(); }
        let mut table = Table::new(plan, columns, open);
        table.split = pairs_of(split);
        // A column for one of several types is set through a term.
        copies.forget_renamed(&table.split);
        if alone {
            table.copies = copies;
            table
        } else {
            let mut r = self.never_missing(table);
            r.copies = copies;
            proof! {
                if good && all_bare(of) && of.len() > 1 {
                    assert(is_node(under, "union"@, seq![("inputs"@, each(parts))]));
                    assert(puts_texts(*self.names, under, known(r.columns@), r.plan.formal()));
                    assert(is_legs(under, of, parts));
                }
            }
            r
        }
    }

    /// The columns of such a `union`, and those that are for one of several types.
    #[verus_spec(r =>
        ensures
            *final(self) == (Kql { names: final(self).names, ..*old(self) }),
            untaken(listed(all@)) ==> known(r.0@) == flat(listed(all@), all@.len()),
            untaken(listed(all@)) ==> splits_part(r.1@, listed(all@), all@.len() as int, 0),
            untaken(listed(all@)) && closed(names_of_query(*old(self).names), listed(all@))
                ==> *final(self) == *old(self),
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "the invariants of its two loops are most of it"
    )]
    fn columns_by_type(&mut self, all: &[(String, Vec<Type>)]) -> (Columns, Vec<Split>) {
        // A name that some table has is not free for a column of one type.
        let mut before: Columns = Vec::with_capacity(all.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                before@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] before@[k]).0@ == all@[k].0@,
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            before.push((all[i].0.clone(), Type::Str));
            i += 1;
        }
        let none: Columns = Vec::new();
        let taken = names_of(&before, &none);
        proof! {
            vstd::std_specs::vec::axiom_spec_len(&before);
            assert(known(before@) + known(none@) =~= known(before@));
            assert forall|x: Seq<char>| #[trigger]
                has_column(known(before@), x) implies lists_name(listed(all@), x) by {
                let k = choose|k: int|
                    0 <= k < known(before@).len() && (#[trigger] known(before@)[k]).0 == x;
                assert(before@[k].0@ == all@[k].0@);
                assert(listed(all@)[k].0 == x);
            }
        }
        let mut columns: Columns = Vec::new();
        let mut split: Vec<Split> = Vec::new();
        let mut n = 0;
        proof_decl! { let ghost list = listed(all@); }
        proof! { assert(known(columns@) =~= flat(list, 0)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= all@.len(),
                list == listed(all@),
                *self == (Kql { names: self.names, ..*old(self) }),
                known(before@).len() < u128::MAX,
                forall|x: Seq<char>| #[trigger]
                    names_of_query(taken).contains(x) <==> has_column(known(before@), x),
                forall|x: Seq<char>| #[trigger]
                    has_column(known(before@), x) ==> lists_name(list, x),
                untaken(list) ==> known(columns@) == flat(list, n as nat),
                untaken(list) ==> splits_part(split@, list, n as int, 0),
                untaken(list) && closed(names_of_query(hand(*old(self)).2), list) ==> *self == *old(
                    self,
                ),
            decreases all@.len() - n,
        ))]
        while n < all.len() {
            let (name, types) = (&all[n].0, &all[n].1);
            proof_decl! { let ghost was = known(columns@); }
            proof! { assert(list[n as int] == (name@, types@)); }
            if types.len() == 1 {
                columns.push((name.clone(), types[0]));
                proof! {
                    assert(known(columns@) =~= was + columns_of(list[n as int]));
                    if untaken(list) {
                        lemma_splits_next(split@, list, n as int, 0);
                    }
                }
                n += 1;
                continue;
            }
            let mut j = 0;
            proof! { assert(known(columns@) =~= was + columns_of(list[n as int]).take(0)); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n < all@.len(),
                    j <= types@.len(),
                    types@.len() != 1,
                    list == listed(all@),
                    list[n as int] == (name@, types@),
                    *self == (Kql { names: self.names, ..*old(self) }),
                    known(before@).len() < u128::MAX,
                    forall|x: Seq<char>| #[trigger]
                        names_of_query(taken).contains(x) <==> has_column(known(before@), x),
                    forall|x: Seq<char>| #[trigger]
                        has_column(known(before@), x) ==> lists_name(list, x),
                    untaken(list) ==> known(columns@) == was + columns_of(list[n as int]).take(j as int),
                    untaken(list) ==> splits_part(split@, list, n as int, j as int),
                    untaken(list) && closed(names_of_query(hand(*old(self)).2), list) ==> *self
                        == *old(self),
                decreases types@.len() - j,
            ))]
            while j < types.len() {
                let ty = types[j];
                proof_decl! { let ghost here = known(columns@); }
                let plain = typed_name(name, ty);
                let now = if writes(&taken, &plain) {
                    proof_with! { Ghost(known(before@)) }
                    first_free(&plain, &taken)
                } else {
                    plain
                };
                proof! {
                    if untaken(list) {
                        assert(list[n as int].1[j as int] == ty);
                        assert(!lists_name(list, plain_of(name@, ty)));
                        assert(now@ == plain_of(name@, ty));
                    }
                }
                // A later stage that names the one column names those that it becomes. Only a
                // text is set where a row has none, so no other needs to be named. Where the
                // proof covers this, the query writes the new name already.
                if ty.is(Type::Str) && writes(&self.names, name) && !writes(&self.names, &now) {
                    proof! {
                        if untaken(list) && closed(names_of_query(hand(*old(self)).2), list) {
                            assert(list[n as int].1[j as int] == Type::Str);
                            assert(list[n as int].1.contains(Type::Str));
                        }
                    }
                    add_shared(&mut self.names, &now);
                }
                proof_decl! { let ghost entries = split@; }
                columns.push((now.clone(), ty));
                split.push(Split {
                    of: name.clone(),
                    ty,
                    now,
                });
                proof! {
                    if untaken(list) {
                        assert(split@.drop_last() =~= entries);
                        lemma_splits_one(entries, split@, list, n as int, j as int);
                    }
                    let all_of = columns_of(list[n as int]);
                    assert(all_of[j as int] == (plain_of(name@, ty), ty));
                    assert(all_of.take(j + 1) =~= all_of.take(j as int).push(all_of[j as int]));
                    if untaken(list) {
                        assert(known(columns@) =~= here.push(all_of[j as int]));
                    }
                }
                j += 1;
            }
            proof! {
                assert(columns_of(list[n as int]).take(j as int) =~= columns_of(list[n as int]));
                if untaken(list) {
                    lemma_splits_next(split@, list, n as int, j as int);
                }
            }
            n += 1;
        }
        (columns, split)
    }

    /// The rows of some tables that give no name two types, with these columns.
    #[verus_spec(r =>
        ensures
            known(r.columns@) == known(columns@),
            is_together(*self.names, tables@, inner, r),
    )]
    fn together(&self, tables: Vec<Table>, columns: Columns, inner: bool) -> Table {
        proof_decl! { let ghost of = tables@; }
        let copies = Copies::under(&tables);
        let mut plans: Vec<Plan> = Vec::with_capacity(tables.len());
        let mut open = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == of,
                plans@.len() == iter.index(),
                open == exists|i: int| 0 <= i < iter.index() && (#[trigger] of[i]).open,
                forall|i: int|
                    0 <= i < plans@.len() && (#[trigger] of[i]).copies.keeps_none()
                        && of[i].order@.len() == 0 ==> plans@[i] == of[i].plan,
        ))]
        for table in tables {
            open = open || table.open;
            plans.push(Self::unordered(table).plan);
        }
        proof! {
            if all_bare(of) {
                assert(plans@ =~= plans_of(of));
            }
        }
        let alone = plans.len() == 1;
        match plans.pop() {
            Some(plan) if alone => {
                let plan = if inner { keeping(plan, &columns) } else { plan };
                let mut r = Table::new(plan, columns, open);
                r.copies = copies;
                return r;
            }
            Some(last) => plans.push(last),
            None => {}
        }
        proof! {
            if all_bare(of) {
                assert(plans@ =~= plans_of(of));
            }
        }
        let plan = Plan::union(plans);
        proof_decl! { let ghost under = plan.formal(); }
        let plan = if inner { keeping(plan, &columns) } else { plan };
        proof_decl! { let ghost j = plan.formal(); }
        let mut r = self.never_missing(Table::new(plan, columns, open));
        r.copies = copies;
        proof! {
            assert(puts_texts(*self.names, j, known(r.columns@), r.plan.formal()));
            if all_bare(of) {
                assert(is_node(under, "union"@, seq![("inputs"@, each(plans_of(of)))]));
                assert(is_union_of(j, of, inner, known(r.columns@)));
            }
        }
        r
    }

    /// The rows of the tables of a `union` whose columns are not all what they were.
    #[verus_spec(
        ensures
            final(self).s == old(self).s,
            final(self).given == old(self).given,
            final(self).work >= old(self).work,
    )]
    fn mixed_union(&mut self, of: &Union, tables: Vec<Table>, first: bool) -> Table {
        let alone = tables.len() == 1;
        let (r, parts) = mixed(of, tables, first, self.work, &mut self.names);
        self.takes(parts);
        if alone { r } else { self.never_missing(r) }
    }

    /// One whose `withsource` has no name.
    // unproved(pending #5243): a stage that is not lowered
    #[verus_verify(external_body)]
    fn nameless(&mut self, input: Option<Table>, at: ByteSpan) -> Table {
        // The column has no name, so no module says it.
        match input {
            Some(input) => self.unlowered("union", at, input, BoxRows::Any),
            None => self.no_table("union", at),
        }
    }
}

/// Whether `withsource` names a column "".
#[verus_spec(r =>
    ensures
        r ==> (of.tag matches Some(tag) && tag@.len() == 0),
)]
fn names_nothing(of: &Union) -> bool {
    proof! { reveal_strlit(""); }
    match &of.tag {
        Some(tag) => tag.as_str() == "",
        None => false,
    }
}

/// Whether some column of a table has a name that a `union` gave it.
#[verus_spec(r =>
    ensures
        r == has_renamed(*of),
)]
fn any_renamed(of: &Table) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.split@.len(),
            forall|m: int, k: int|
                0 <= m < of.columns@.len() && 0 <= k < i ==> (#[trigger] of.split@[k]).0@ != (
                #[trigger] of.columns@[m]).0@,
        decreases of.split@.len() - i,
    ))]
    while i < of.split.len() {
        let there = place_of(&of.columns, &of.split[i].0);
        if there.is_some() {
            return true;
        }
        proof! {
            assert forall|m: int| 0 <= m < of.columns@.len() implies of.split@[i as int].0@ != (
            #[trigger] of.columns@[m]).0@ by {
                assert(known(of.columns@)[m].0 != of.split@[i as int].0@);
            }
        }
        i += 1;
    }
    false
}

/// Whether some table has a column with a name that a `union` gave it.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < tables@.len() && has_renamed(#[trigger] tables@[i]),
)]
fn some_renamed(tables: &[Table]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
            forall|k: int| 0 <= k < i ==> !has_renamed(#[trigger] tables@[k]),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        if any_renamed(&tables[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether some types have this one.
#[verus_spec(r =>
    ensures
        r == types@.contains(ty),
)]
fn has_type(types: &[Type], ty: Type) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= types@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] types@[k] != ty,
        decreases types@.len() - i,
    ))]
    while i < types.len() {
        if types[i].is(ty) {
            proof! { assert(types@[i as int] == ty); }
            return true;
        }
        i += 1;
    }
    false
}

/// Puts the names and types of one more table of a `union` beside those of the tables before.
#[verus_spec(
    requires
        i < tables@.len(),
        typing(columns_seen(tables@), i as nat, 0, listed(old(all)@)),
    ensures
        typing(columns_seen(tables@), (i + 1) as nat, 0, listed(final(all)@)),
)]
fn types_beside(all: &mut Vec<(String, Vec<Type>)>, tables: &[Table], i: usize) {
    proof_decl! { let ghost of = columns_seen(tables@); }
    let columns = &tables[i].columns;
    proof! { assert(of[i as int] == known(columns@)); }
    let mut m = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < tables@.len(),
            of == columns_seen(tables@),
            of[i as int] == known(columns@),
            m <= columns@.len(),
            typing(of, i as nat, m as nat, listed(all@)),
        decreases columns@.len() - m,
    ))]
    while m < columns.len() {
        let (name, ty) = (&columns[m].0, columns[m].1);
        proof_decl! { let ghost was = listed(all@); }
        proof! { assert(of[i as int][m as int] == (name@, ty)); }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= all@.len(),
                was == listed(all@),
                forall|j: int| 0 <= j < k ==> (#[trigger] was[j]).0 != name@,
            ensures
                k <= all@.len(),
                was == listed(all@),
                forall|j: int| 0 <= j < k ==> (#[trigger] was[j]).0 != name@,
                k < all@.len() ==> was[k as int].0 == name@,
            decreases all@.len() - k,
        ))]
        while k < all.len() {
            if all[k].0.as_str() == name.as_str() {
                break;
            }
            k += 1;
        }
        if k < all.len() {
            if !has_type(&all[k].1, ty) {
                let (named, mut types) = all.remove(k);
                types.push(ty);
                all.insert(k, (named, types));
                proof! {
                    assert(listed(all@) =~= was.update(k as int, (name@, was[k as int].1.push(ty))));
                }
            }
            proof! { lemma_typing_there(of, i as nat, m as nat, was, listed(all@), k as int); }
        } else {
            let types = vec![ty];
            all.push((name.clone(), types));
            proof! {
                assert(types@ =~= seq![ty]);
                assert(listed(all@) =~= was.push((name@, seq![ty])));
                lemma_typing_new(of, i as nat, m as nat, was);
            }
        }
        m += 1;
    }
    proof! { lemma_typing_next(of, i as nat, listed(all@)); }
}

/// The list, where there is one and no name of several types has a type that nobody knows.
#[verus_verify]
#[verus_spec(r =>
    ensures
        match r {
            Some(list) => list@ == all@,
            None => exists|k: int|
                0 <= k < listed(all@).len() && (#[trigger] listed(all@)[k]).1.len() > 1 && listed(
                    all@,
                )[k].1.contains(Type::Unknown),
        },
)]
fn all_known(all: Vec<(String, Vec<Type>)>) -> Option<Vec<(String, Vec<Type>)>> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i].1.len() > 1 && has_type(&all[i].1, Type::Unknown) {
            proof! { assert(listed(all@)[i as int].1 == all@[i as int].1@); }
            return None;
        }
        i += 1;
    }
    Some(all)
}

/// The name of a column for one of several types.
// unproved(library): texts as one
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        ty != Type::Unknown ==> r@ == name@ + "_"@ + type_name(ty),
)]
fn typed_name(name: &str, ty: Type) -> String {
    format!("{name}_{}", ty.name())
}

/// What a leg of such a `union` sets, and what it then drops.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r.1@.map_values(|n: String| n@) == names_read(known(columns@).filter(is_split_up(split@))),
        plainly(split@) && each_found(split@, known(columns@)) ==> sets_moved(
            r.0@,
            known(columns@).filter(is_split_up(split@)),
        ),
)]
#[expect(
    clippy::too_many_lines,
    reason = "the invariants of its loops are most of it"
)]
fn renamed_typed(
    columns: &[(String, Type)],
    split: &[Split],
) -> (Vec<(String, Term)>, Vec<String>) {
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut gone: Vec<String> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost keep = is_split_up(split@); }
    proof! {
        reveal(Seq::filter);
        assert(known(columns@).take(0).filter(keep) =~= Seq::empty());
        assert(gone@.map_values(|n: String| n@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            keep == is_split_up(split@),
            gone@.map_values(|n: String| n@) == names_read(
                known(columns@).take(i as int).filter(keep),
            ),
            plainly(split@) && each_found(split@, known(columns@)) ==> sets_moved(
                set@,
                known(columns@).take(i as int).filter(keep),
            ),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let (now, ty) = (&columns[i].0, columns[i].1);
        let mut named = false;
        let mut to: Option<&String> = None;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= split@.len(),
                named == exists|s: int| 0 <= s < k && (#[trigger] split@[s]).of@ == now@,
                to matches Some(to) ==> named && exists|s: int|
                    0 <= s < split@.len() && (#[trigger] split@[s]).of@ == now@ && split@[s].ty
                        == ty && split@[s].now@ == to@,
                to is None ==> forall|s: int|
                    0 <= s < k && (#[trigger] split@[s]).of@ == now@ ==> split@[s].ty != ty,
            decreases split@.len() - k,
        ))]
        while k < split.len() {
            if split[k].of.as_str() == now.as_str() {
                named = true;
                if to.is_none() && split[k].ty.is(ty) {
                    to = Some(&split[k].now);
                }
            }
            k += 1;
        }
        proof_decl! { let ghost (sets, goes) = (set@, gone@); }
        if named {
            if let Some(to) = to {
                set.push((to.clone(), Term::field(now, None)));
            }
            gone.push(now.clone());
        }
        proof! {
            reveal(Seq::filter);
            let c = (now@, ty);
            let (before, after) = (
                known(columns@).take(i as int),
                known(columns@).take(i + 1),
            );
            assert(known(columns@)[i as int] == c);
            assert(after.drop_last() =~= before);
            assert(after.last() == c);
            assert(named == keep(c));
            if named {
                assert(after.filter(keep) =~= before.filter(keep).push(c));
                assert(gone@.map_values(|n: String| n@) =~= goes.map_values(|n: String| n@).push(
                    now@,
                ));
                assert(names_read(after.filter(keep)) =~= names_read(before.filter(keep)).push(
                    now@,
                ));
            } else {
                assert(after.filter(keep) =~= before.filter(keep));
            }
            if plainly(split@) && each_found(split@, known(columns@)) && named {
                assert(keep(known(columns@)[i as int]));
                assert(to is Some);
                let t = to->0@;
                let s = choose|s: int|
                    0 <= s < split@.len() && (#[trigger] split@[s]).of@ == now@ && split@[s].ty
                        == ty && split@[s].now@ == t;
                assert(t == plain_of(now@, ty));
                let left = before.filter(keep);
                assert forall|m: int| 0 <= m < set@.len() implies (#[trigger] set@[m]).0@
                    == plain_of(after.filter(keep)[m].0, after.filter(keep)[m].1) && is_field(
                    set@[m].1,
                    after.filter(keep)[m].0,
                ) by {
                    if m < left.len() {
                        assert(set@[m] == sets[m]);
                        assert(after.filter(keep)[m] == left[m]);
                    }
                }
            }
        }
        i += 1;
    }
    proof! { assert(known(columns@).take(i as int) =~= known(columns@)); }
    (set, gone)
}

/// The new names with those that they were made of.
#[verus_verify]
#[verus_spec(r =>
    ensures
        plainly(split@) ==> typed_split(r@),
)]
fn pairs_of(split: Vec<Split>) -> Vec<(String, String)> {
    let mut pairs: Vec<(String, String)> = Vec::with_capacity(split.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= split@.len(),
            pairs@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] pairs@[k]).0@ == split@[k].now@,
        decreases split@.len() - i,
    ))]
    while i < split.len() {
        pairs.push((split[i].now.clone(), split[i].of.clone()));
        i += 1;
    }
    proof! {
        if plainly(split@) {
            assert forall|k: int| 0 <= k < pairs@.len() implies is_typed(
                (#[trigger] pairs@[k]).0@,
            ) by {
                let s = split@[k];
                assert(s.now@ == plain_of(s.of@, s.ty));
                assert(typed_as(s.of@, s.ty, None) == s.now@);
                assert(looks_typed(s.now@, s.ty));
            }
        }
    }
    pairs
}

/// Whether some table has columns that are not all known.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < tables@.len() && (#[trigger] tables@[i]).open,
)]
fn any_open(tables: &[Table]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
            forall|k: int| 0 <= k < i ==> !(#[trigger] tables@[k]).open,
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        if tables[i].open {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether every table has a column of this name.
#[verus_spec(r =>
    ensures
        r == in_all(columns_seen(tables@), name@),
)]
fn has_all(tables: &[Table], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
            forall|k: int| 0 <= k < i ==> has_column(#[trigger] columns_seen(tables@)[k], name@),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        proof! { assert(columns_seen(tables@)[i as int] == known(tables@[i as int].columns@)); }
        if place_of(&tables[i].columns, name).is_none() {
            proof! { assert(!has_column(columns_seen(tables@)[i as int], name@)); }
            return false;
        }
        i += 1;
    }
    true
}

/// Of some columns, those that every table has.
#[verus_spec(r =>
    ensures
        known(r@) == known(columns@).filter(held(columns_seen(tables@))),
)]
fn shared(tables: &[Table], columns: Columns) -> Columns {
    proof_decl! { let ghost keep = held(columns_seen(tables@)); }
    let mut left: Columns = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(known(left@) =~= known(columns@).take(0).filter(keep));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            keep == held(columns_seen(tables@)),
            known(left@) == known(columns@).take(i as int).filter(keep),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof_decl! { let ghost was = left@; }
        let there = has_all(tables, &columns[i].0);
        if there {
            left.push((columns[i].0.clone(), columns[i].1));
        }
        proof! {
            reveal(Seq::filter);
            let more = known(columns@).take(i + 1);
            assert(more.drop_last() =~= known(columns@).take(i as int));
            assert(more.last() == (columns@[i as int].0@, columns@[i as int].1));
            if there {
                assert(known(left@) =~= known(was).push(more.last()));
            }
        }
        i += 1;
    }
    proof! { assert(known(columns@).take(i as int) =~= known(columns@)); }
    left
}

/// A plan of some rows with these columns alone.
#[verus_spec(r =>
    ensures
        is_kept(plan.formal(), known(columns@), r.formal()),
)]
fn keeping(plan: Plan, columns: &Columns) -> Plan {
    let mut names: Vec<String> = Vec::with_capacity(columns.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            names@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ == columns@[k].0@,
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        names.push(columns[i].0.clone());
        i += 1;
    }
    proof! {
        assert(names@.map_values(|n: String| n@) =~= names_read(known(columns@)));
        assert(reads_names(names@, known(columns@)));
    }
    plan.project(Vec::new(), names)
}

/// The tables of a `union`, the first of them the one before it where `first`, each row with
/// the name of its table in one column more. That column is the first.
#[verus_spec(r =>
    requires
        of.tag matches Some(named) && named@ == tag@,
        tables@.len() == of.legs@.len() + if first { 1int } else { 0 },
    ensures
        known(r.1@) == seq![(tag@, Type::Str)] + known(columns@),
        names_legs(of.legs@) ==> all_tagged(tables@, r.0@, tags_of(first, *of)),
)]
fn named_by_table(
    of: &Union,
    tag: &str,
    tables: Vec<Table>,
    mut columns: Columns,
    first: bool,
) -> (Vec<Table>, Columns) {
    proof_decl! {
        let ghost (from, was) = (tables@, columns@);
        let ghost names = leg_names(*of, if first { Some("union_arg0"@) } else { None });
    }
    let mut named: Vec<Table> = Vec::with_capacity(tables.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == from,
            from.len() == of.legs@.len() + if first { 1int } else { 0 },
            names == leg_names(*of, if first { Some("union_arg0"@) } else { None }),
            named@.len() == iter.index(),
            names_legs(of.legs@) ==> forall|i: int|
                0 <= i < named@.len() ==> is_tagged(from[i], #[trigger] named@[i], tag@, names[i]),
    ))]
    for table in tables {
        let name = called(&of.legs, named.len(), first);
        proof_decl! { let ghost one = table; }
        let table = Kql::unordered(table);
        proof_decl! { let ghost input = table.plan.formal(); }
        let set = vec![(tag.to_owned(), Term::text(&name))];
        proof_decl! { let ghost pairs = set@; }
        let plan = table.plan.map(set);
        proof! {
            assert(is_map(plan.formal(), input, pairs));
        }
        let mut table = Table { plan, ..table };
        table.copies.forget(tag);
        proof! {
            let i = named@.len() as int;
            assert(from[i] == one);
            if names_legs(of.legs@) {
                assert(is_tagged(one, table, tag@, names[i]));
            }
        }
        named.push(table);
    }
    columns.insert(0, (tag.to_owned(), Type::Str));
    proof! {
        assert(known(columns@) =~= seq![(tag@, Type::Str)] + known(was));
    }
    (named, columns)
}

/// What the column of `withsource` says of a table of the `union`: its name, or its number.
#[verus_spec(r =>
    requires
        i < legs@.len() + if first { 1int } else { 0 },
    ensures
        first && i == 0 ==> r@ == "union_arg0"@,
        !(first && i == 0) ==> ({
            let k = if first { i - 1 } else { i as int };
            (legs@[k].called is None ==> !(legs@[k].of.is matches Primary::Named(n) && n.stands is Nothing))
                ==> r@ == leg_name(legs@[k], i as nat)
        }),
)]
fn called(legs: &[Leg], i: usize, first: bool) -> String {
    if first && i == 0 {
        return "union_arg0".to_owned();
    }
    let leg = if first { &legs[i - 1] } else { &legs[i] };
    match &leg.called {
        Some(name) => name.clone(),
        None => with_number("union_arg", i as u128),
    }
}

/// The rows of the tables, the first of them the one before the `union` where `first`, with
/// how much was looked up. A name of two types is two columns, whose names the query then
/// writes where it wrote that one; `kind=inner` keeps the columns that every table has;
/// `withsource` names the table of each row.
// unproved(pending #5243): names of two types with `kind=inner`, `withsource` or an unknown type,
// or beside a column that an earlier `union` named; `kind=inner` with `withsource` or of a table
// whose columns are not all known; `withsource` of one table alone, or with a name that a table
// has
#[verus_verify(external_body)]
fn mixed(
    of: &Union,
    tables: Vec<Table>,
    first: bool,
    work: usize,
    names: &mut Rc<BTreeSet<String>>,
) -> (Table, usize) {
    let names = Rc::make_mut(names);
    let numbered = |i: usize| format!("union_arg{i}");
    let called: Vec<String> = (0..tables.len())
        .map(|i| {
            let leg = if first { i.checked_sub(1) } else { Some(i) };
            leg.and_then(|leg| of.legs.get(leg)?.called.clone())
                .unwrap_or_else(|| numbered(i))
        })
        .collect();
    let inner = of.inner;
    let open = tables.iter().any(|t| t.open);
    let mut parts = 0_usize;
    let mut all: Vec<(String, Vec<Type>)> = Vec::new();
    for leg in &tables {
        parts = parts.saturating_add(looked_up(leg.columns.len(), all.len()));
        if work.saturating_add(parts) >= MOST_WORK {
            let nothing = Plan::values(Vec::new(), Vec::new());
            return (Table::new(nothing, Vec::new(), true), parts);
        }
        for (name, ty) in leg.named_before() {
            match all.iter_mut().find(|(n, _)| n == name) {
                Some((_, types)) if types.contains(&ty) || ty == Type::Unknown => {}
                Some((_, types)) if *types == [Type::Unknown] => *types = vec![ty],
                Some((_, types)) => types.push(ty),
                None => all.push((name.to_owned(), vec![ty])),
            }
        }
    }
    let before: Vec<String> = all.iter().map(|(name, _)| name.clone()).collect();
    if inner && !open {
        all.retain(|(name, types)| {
            let has = |t: &Table| t.named_before().any(|(n, _)| n == name);
            types.len() == 1 && tables.iter().all(has)
        });
    }
    let split = by_type(&all, &before);
    for one in &split {
        // A later stage that names `a` names the two that it becomes. Only texts matter:
        // `never_missing` and `events_known` read `names` for those alone.
        if one.ty == Type::Str && names.contains(&one.of) {
            names.insert(one.now.clone());
        }
    }
    let mut copies = Copies::under(&tables);
    let mut plans = Vec::new();
    for (name, leg) in called.iter().zip(tables) {
        let leg = Kql::unordered(leg);
        let (mut set, gone) = renamed_by_type(&leg, &all, &split);
        if let Some(tag) = &of.tag {
            set.push((tag.clone(), Term::text(name)));
        }
        // What is set through a term has no list.
        for (now, _) in &set {
            copies.forget(now);
        }
        plans.push(if set.is_empty() && gone.is_empty() {
            leg.plan
        } else {
            let plan = leg.plan.map(set);
            if gone.is_empty() {
                plan
            } else {
                plan.with("drop", list_of(&gone))
            }
        });
    }
    let mut columns: Columns = Vec::new();
    if let Some(tag) = &of.tag {
        columns.push((tag.clone(), Type::Str));
    }
    for (name, types) in all {
        match types.as_slice() {
            [one] => columns.push((name, *one)),
            _ => {
                let of = split.iter().filter(|one| one.of == name);
                columns.extend(of.map(|one| (one.now.clone(), one.ty)));
            }
        }
    }
    let alone = plans.len() == 1;
    let plan = match plans.pop() {
        Some(one) if alone => one,
        Some(last) => {
            plans.push(last);
            Plan::union(plans)
        }
        None => Plan::values(Vec::new(), Vec::new()),
    };
    let plan = if inner && !open {
        plan.project(Vec::new(), columns.iter().map(|(n, _)| n.clone()).collect())
    } else {
        plan
    };
    let mut table = Table::new(plan, columns, open);
    table.split = split.into_iter().map(|one| (one.now, one.of)).collect();
    table.copies = copies;
    (table, parts)
}

#[cfg(test)]
mod tests {
    use super::{Type, Union, by_type, names_nothing, typed_name};
    use crate::kql::looked_up;

    #[test]
    fn a_column_for_one_of_several_types_has_the_type_after_its_name() {
        assert_eq!(typed_name("a", Type::Long), "a_long");
        assert_eq!(typed_name("At", Type::Time), "At_datetime");
    }

    #[test]
    fn a_name_that_a_table_has_already_gets_a_number() {
        let all = vec![("a".to_owned(), vec![Type::Long, Type::Str])];
        let before = vec!["a".to_owned(), "a_long".to_owned()];
        let split = by_type(&all, &before);
        assert_eq!(split[0].now, "a_long1");
        assert_eq!(split[1].now, "a_string");
    }

    #[test]
    fn a_tag_with_no_name_names_nothing() {
        let of = |tag: Option<&str>| Union {
            inner: false,
            tag: tag.map(str::to_owned),
            legs: Vec::new(),
        };
        assert!(names_nothing(&of(Some(""))));
        assert!(!names_nothing(&of(Some("t"))));
        assert!(!names_nothing(&of(None)));
    }

    #[test]
    fn columns_are_looked_for_among_those_before_them() {
        assert_eq!(looked_up(0, 5), 0);
        assert_eq!(looked_up(3, 0), 3);
        assert_eq!(looked_up(2, 128), 4);
    }
}
