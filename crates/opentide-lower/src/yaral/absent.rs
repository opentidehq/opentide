//! Events that `condition` lets be absent, and how they are joined.
//!
//! An absent event has no values, so a condition on it says nothing. What is
//! joined with the events that have to be there is thus tested against what it
//! shares with the others that are there, and against no absent one.
//!
//! Where two that may be absent share nothing but what an event that has to be
//! there has too, the joins may come in any order. Two that are also tested
//! against each other may each fit the rest and not one another. Then a row has
//! the one or the other, whichever comes first, so they are joined once in each
//! order, and each order keeps the rows that no other gives.
//!
//! Nothing is proved here. Those that are not tested against each other are joined by
//! `yaral::apart`, which is proved. What is known of the others by hand and by cases is in the
//! row of `yaral::absent_all` of `docs/internal/proofs.md`.
//!
//! Verus: pending #5246

use std::collections::BTreeSet;

use opentide_core::ByteSpan;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

#[cfg(verus_keep_ghost)]
use super::joins::all_lack;
use super::query::{Conjunct, Events};
use super::{Ctx, Lowering, Placeholder};
use crate::form::{Op, Predicate, Term};
use crate::words::Truth;

/// The most events that are joined in each order: of so many, every set is a
/// part of a circle, which the orders that start at each of them go around.
const TOGETHER: usize = 3;

/// The most copies of a join that the orders of all of them make.
const COPIES: usize = 6;

/// Inputs in the order of their joins, each with the conditions of its join.
pub(super) type Chain = Vec<(usize, Vec<Predicate>)>;

impl Conjunct<'_> {
    /// The sets of inputs that may all be absent, of each of which the condition
    /// needs one.
    // unproved(pending #5246): it gives an iterator adapter
    pub(super) fn open<'c>(
        &'c self,
        optional: &'c BTreeSet<usize>,
    ) -> impl Iterator<Item = &'c BTreeSet<usize>> {
        self.needs.iter().filter(|set| set.is_subset(optional))
    }
}

verus! {

/// What `Lowering::meets` answers of two inputs; nothing is said of it.
pub(super) uninterp spec fn meets_said(
    l: Lowering,
    events: Events,
    one: usize,
    other: usize,
) -> bool;

} // verus!

#[verus_verify]
impl Lowering<'_, '_> {
    /// Whether a condition says something of both inputs: a variable that both
    /// have by conditions of their own, a key of their join, or a condition that
    /// needs one and the other.
    // unproved(pending #5246): its answer is only named: `shared` gives iterator adapters over `Named` and `BTreeMap`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == meets_said(*self, *events, one, other),
    )]
    pub(super) fn meets(&self, events: &Events, one: usize, other: usize) -> bool {
        self.shared(one, other).next().is_some()
            || events.pairs.iter().any(|pair| {
                (pair.left, pair.right) == (one, other) || (pair.left, pair.right) == (other, one)
            })
            || events.wheres.iter().any(|conjunct| {
                let needs = &conjunct.needs;
                needs.iter().any(|set| {
                    set.contains(&one) && needs.iter().any(|of| of != set && of.contains(&other))
                })
            })
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// Whether every input that has a variable may be absent.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&self.optional) ==> r == all_lack(*self, *found),
    )]
    pub(super) fn is_open(&self, found: &Placeholder) -> bool {
        self.all_may_lack(found)
    }
}

impl Lowering<'_, '_> {
    /// The variables that two inputs have by conditions of their own.
    // unproved(pending #5246): it gives iterator adapters over `Named` and `BTreeMap`
    fn shared(&self, one: usize, other: usize) -> impl Iterator<Item = (&String, &Placeholder)> {
        (self.placeholders.iter())
            .filter(move |(_, found)| {
                let by = (found.by.get(&one), found.by.get(&other));
                matches!(by, (Some(one), Some(other)) if one != other)
            })
            .map(|(name, found)| (name, found))
    }

    /// Whether two inputs that may be absent are tested against each other, and
    /// not only against those that have to be there: by a condition, or as an
    /// entity and an event with a time.
    // unproved(pending #5246): it calls `asked` and `timed_pair`, which have no contract
    fn linked(&self, events: &Events, one: usize, other: usize) -> bool {
        self.timed_pair(one, other).is_some() || self.asked(events, one, other)
    }

    /// Whether a condition that needs two inputs that may be absent is tested of
    /// them, and of none that has to be there in place of one.
    // unproved(pending #5246): iterator adapters over `shared` and the sets of a conjunct
    fn asked(&self, events: &Events, one: usize, other: usize) -> bool {
        self.shared(one, other)
            .any(|(_, found)| self.is_open(found))
            || events.wheres.iter().any(|conjunct| {
                let with = |input: usize| {
                    conjunct
                        .open(&self.optional)
                        .filter(move |set| set.contains(&input))
                };
                with(one).any(|set| with(other).any(|of| of != set))
            })
    }

    /// Whether an input that may be absent is joined with one that has to be
    /// there.
    // unproved(pending #5246): iterator adapters over `shared` and the sets of a conjunct
    fn tied(&self, events: &Events, input: usize) -> bool {
        let needed = |other: &usize| !self.optional.contains(other);
        (0..self.inputs.len())
            .filter(needed)
            .any(|other| self.shared(input, other).next().is_some())
            || events.pairs.iter().any(|pair| {
                pair.left == input && needed(&pair.right)
                    || pair.right == input && needed(&pair.left)
            })
            || events.wheres.iter().any(|conjunct| {
                let with = |set: &BTreeSet<usize>| !set.contains(&input) && set.iter().any(needed);
                conjunct.needs.iter().any(with)
                    && conjunct
                        .open(&self.optional)
                        .any(|set| set.contains(&input))
            })
    }

    /// The inputs that may be absent, in the order of `order`: those that are
    /// tested against each other, also by way of others, together.
    // unproved(pending #5246): `partition` of the inputs left, by `linked`
    fn together(&self, events: &Events, order: &[usize]) -> Vec<Vec<usize>> {
        let absent = order.iter().filter(|input| self.optional.contains(input));
        let mut left: Vec<usize> = absent.copied().collect();
        let mut groups = Vec::new();
        while !left.is_empty() {
            let mut group = vec![left.remove(0)];
            let mut n = 0;
            while let Some(&one) = group.get(n) {
                let (new, rest): (Vec<usize>, Vec<usize>) = left
                    .iter()
                    .partition(|other| self.linked(events, one, **other));
                group.extend(new);
                left = rest;
                n += 1;
            }
            groups.push(group);
        }
        groups
    }

    /// What of the events that may be absent has no translation.
    // unproved(pending #5246): iterator adapters over `Named` and the groups of `together`
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    pub(super) fn unjoined(&self, events: &Events, order: &[usize]) -> Option<&'static str> {
        if self.placeholders.iter().any(|(_, found)| found.apart) {
            return Some("a variable of absent events that others can make without them");
        }
        if self.all_optional() {
            return None;
        }
        let groups = self.together(events, order);
        let mut several = groups.iter().filter(|group| group.len() > 1);
        // Where the other is absent, no page says which events this one is. For an
        // entity or a variable the condition page asks for an event that has to
        // be there.
        if several.clone().any(|group| {
            group.iter().any(|input| {
                !self.tied(events, *input)
                    && group
                        .iter()
                        .any(|of| of != input && self.asked(events, *input, *of))
            })
        }) {
            return Some("an absent event joined only with one that may be absent");
        }
        let copies: usize = several.clone().map(Vec::len).product();
        (several.any(|group| group.len() > TOGETHER) || copies > COPIES)
            .then_some("many absent events joined with each other")
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The joins of events that may be absent, of which some are tested against each other. Where
    /// there are several chains, each is made of the rows so far, and all their rows
    /// together are what the next has: see [`Self::keeps`].
    // unproved(pending #5246): it claims nothing
    #[verus_verify(external_body)]
    pub(super) fn chains_around(&mut self, events: &Events, order: &[usize]) -> Vec<Vec<Chain>> {
        let mut groups = if self.all_optional() {
            Vec::new()
        } else {
            self.together(events, order)
        };
        let apart: BTreeSet<usize> = groups.iter().flatten().copied().collect();
        let first = order.iter().filter(|input| !apart.contains(input));
        groups.insert(0, first.copied().collect());
        let mut taken: Vec<usize> = Vec::new();
        let mut out = Vec::new();
        for (n, group) in groups.into_iter().enumerate() {
            // The first of the groups has one order.
            let orders = if n == 0 { 1 } else { group.len() };
            let mut chains = Vec::new();
            for start in 0..orders {
                let mut around = group.clone();
                around.rotate_left(start);
                let mut chain = Chain::new();
                for (n, input) in around.iter().enumerate() {
                    let near = around.get(..n).unwrap_or_default();
                    let near = if orders == 1 { &[] } else { near };
                    let mut there = taken.clone();
                    there.extend(around.get(..=n).unwrap_or_default());
                    let mut wheres = self.wheres(events, *input, &there);
                    wheres.extend(self.wheres_near(events, *input, near));
                    chain.push((*input, wheres));
                }
                chains.push(chain);
            }
            taken.extend(group);
            out.push(chains);
        }
        out
    }
}

impl Lowering<'_, '_> {
    /// The conditions on several inputs that the join of `input` with those that
    /// are `there` can test: with the last that has to be there, or with each
    /// that may be absent.
    // unproved(pending #5246): iterator adapters that collect `BTreeSet`s
    fn wheres(&mut self, events: &Events, input: usize, there: &[usize]) -> Vec<Predicate> {
        let mut wheres = Vec::new();
        for conjunct in &events.wheres {
            let is_there = |one: &usize| there.contains(one);
            let open: Vec<_> = conjunct.open(&self.optional).collect();
            let last = if open.is_empty() {
                conjunct.reads.contains(&input) && conjunct.reads.iter().all(is_there)
            } else {
                open.iter().any(|set| set.contains(&input))
                    && open.iter().all(|set| set.iter().any(is_there))
            };
            if !last {
                continue;
            }
            let others: Vec<BTreeSet<usize>> = open
                .into_iter()
                .filter(|set| !set.contains(&input))
                .map(|set| set.iter().filter(|one| is_there(one)).copied().collect())
                .collect();
            let test = self.truth(conjunct.part, Ctx::Where { right: input }, 0);
            wheres.push(self.unless_absent(&others, input, test));
        }
        wheres
    }

    /// The tests of `input` against those of its group that are joined before
    /// it: a variable that none has that must be there, and the time in which an
    /// entity holds.
    // unproved(pending #5246): it walks `Named` and `BTreeMap` in place
    fn wheres_near(&mut self, events: &Events, input: usize, near: &[usize]) -> Vec<Predicate> {
        let at = self.inputs.get(input).map_or(ByteSpan::new(0, 0), |i| i.at);
        let at = self.session.place(at);
        let mut wheres = Vec::new();
        for (name, found) in self.placeholders.iter() {
            let by = found.by.get(&input);
            let have: BTreeSet<usize> = near
                .iter()
                .filter(|one| found.by.contains_key(one))
                .copied()
                .collect();
            if by.is_none()
                || !self.is_open(found)
                || have.iter().all(|one| found.by.get(one) == by)
            {
                continue;
            }
            let [left, right] = ["left", "right"].map(|side| {
                let key = Term::field(&format!("$ph.{name}"), Some(side)).at(at, &[]);
                self.search_key(key, self.typed_placeholder(name), at)
            });
            let same = Predicate::test(left, Op::Eq(None), vec![right], Truth::False)
                .both_missing(Truth::True)
                .at(at, &[]);
            wheres.push(self.unless_absent(&[have], input, same));
        }
        for other in near {
            if let Some((entity, event)) = self.timed_pair(input, *other) {
                let holds = self.held(events, entity, event, input);
                wheres.push(self.unless_absent(&[BTreeSet::from([*other])], input, holds));
            }
            if self.may_be_one(input, *other) {
                wheres.push(self.not_one(*other, input));
            }
        }
        wheres
    }

    /// `test`, or true where all of one of the sets are absent on the left of the
    /// join that adds `right`.
    // unproved(pending #5246): what a row of the join says where a set is absent is not written
    fn unless_absent(&self, sets: &[BTreeSet<usize>], right: usize, test: Predicate) -> Predicate {
        if sets.is_empty() {
            return test;
        }
        let at = self.inputs.get(right).map_or(ByteSpan::new(0, 0), |i| i.at);
        let at = self.session.place(at);
        let mut any: Vec<Predicate> = Vec::new();
        for set in sets {
            let absent = set.iter().map(|one| {
                Predicate::not(Predicate::present(self.there(*one, Ctx::Where { right })))
                    .at(at, &[])
            });
            any.push(Predicate::all(absent.collect()).at(at, &[]));
        }
        any.push(test);
        Predicate::some_of(any).at(at, &[])
    }

    /// The rows that a chain keeps, of several that go around one circle: those
    /// where the events that are there start with the first of the chain. The
    /// first chain also has the rows with none and with all of them.
    // unproved(pending #5246): what the rows of all chains together keep is not written
    pub(super) fn keeps(&self, n: usize, chain: &Chain, at: ByteSpan) -> Predicate {
        let there = |input: usize| Predicate::present(self.there(input, Ctx::Above)).at(at, &[]);
        let absent = |input: usize| {
            Predicate::not(Predicate::present(self.there(input, Ctx::Above))).at(at, &[])
        };
        let inputs: Vec<usize> = chain.iter().map(|(input, _)| *input).collect();
        let keeps: Vec<Predicate> = match (n, inputs.as_slice()) {
            (0, _) => inputs
                .windows(2)
                .filter_map(|two| match two {
                    [before, one] => {
                        Some(Predicate::some_of(vec![absent(*one), there(*before)]).at(at, &[]))
                    }
                    _ => None,
                })
                .collect(),
            (_, [first, .., last]) => vec![there(*first), absent(*last)],
            _ => Vec::new(),
        };
        Predicate::all(keeps).at(at, &[])
    }
}
