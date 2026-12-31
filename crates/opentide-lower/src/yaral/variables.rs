//! The variables of `events`: which conditions define them, and of which event
//! each is read.
//!
//! Events that share a variable are joined on it, so a variable has one value
//! in a joined row, whichever event it is read of. That holds only for an event
//! that is there: one that `condition` lets be absent has no value. So a
//! variable is read of an event that has to be there, where one has it.
//!
//! The order of the lines has no meaning. So a definition made of variables
//! alone is said of every event that has them all: it gives the variable where
//! the event has it not, and is a test where it has. Where such an event may be
//! absent and others have the variables together, it is also a test of those.
//! A variable that only absent events have, and that others can make without
//! them, has a value that no join carries, so the query is a box.
//!
//! What is proved: which lines `Lowering::definitions` uses ([`used_told`]), by [`super::given`],
//! and that `reads_of` has the inputs whose fields a part reads. What it writes for them is not.
//!
//! Verus: pending #5246

use std::collections::{BTreeMap, BTreeSet};

use opentide_yaral::reading::{Kind, Part, Query};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

use super::given::{Side, Step, both, steps_of};
#[cfg(verus_keep_ghost)]
use super::given::{lemma_used, side_right, some_reads, step_right, used_told};
#[cfg(verus_keep_ghost)]
use super::parts::preorder;
use super::query::{Events, bare_variable, counted, placeholder_names, said};
use super::{Ctx, Lowering, Placeholder, walk};

#[verus_verify]
impl Lowering<'_, '_> {
    /// Gives the variables to the inputs, and finds the events that may be absent.
    // unproved(pending #5246): it claims nothing
    #[verus_verify(external_body)]
    fn give(&mut self, parts: &Query, sides: &[Side], steps: &[Step]) {
        for step in steps.iter().filter(|step| step.gives) {
            if let Some(side) = sides.get(step.side) {
                let found = self.placeholders.or_default(side.name.clone());
                found.inputs.push(step.input);
                found.by.insert(step.input, side.condition);
            }
        }
        self.kinds_of(sides);
        self.find_optional(parts);
        let optional = &self.optional;
        for found in self.placeholders.values_mut() {
            found.inputs.sort_by_key(|input| optional.contains(input));
        }
        self.find_apart(parts, sides);
    }

    /// Writes the column of each variable that a step gives, and the test of each other step.
    // unproved(pending #5246): it claims nothing
    #[verus_verify(external_body)]
    fn define_all(
        &mut self,
        conditions: &[&Part],
        sides: &[Side],
        steps: &[Step],
        out: &mut Events,
    ) {
        for step in steps {
            let Some(side) = sides.get(step.side) else {
                continue;
            };
            let Some(condition) = conditions.get(side.condition) else {
                continue;
            };
            if step.gives {
                self.define(side, step.input, condition, out);
            } else {
                let test = self.truth(condition, Ctx::Below(step.input), 0);
                if let Some(filters) = out.filters.get_mut(step.input) {
                    filters.push(test);
                }
            }
        }
    }

    /// Binds the variables of `events`, `$x = $e.field`, and finds the events
    /// that may be absent, which the conditions are read by. Which conditions
    /// were definitions.
    #[verus_spec(r =>
        ensures
            used_told(*old(self), conditions@, r@),
    )]
    pub(super) fn definitions(
        &mut self,
        parts: &Query,
        conditions: &[&Part],
        out: &mut Events,
    ) -> Vec<bool> {
        proof_decl! { let ghost was = *self; }
        let sides = self.sides(conditions);
        let steps = steps_of(&sides, self.inputs.len(), &self.outcomes);
        self.give(parts, &sides, &steps);
        proof! {
            assert forall|n: int| 0 <= n < sides@.len() implies #[trigger] sides@[n].condition
                < conditions@.len() && btree_set_inv(&sides@[n].fields) by {
                assert(side_right(was, conditions@, sides@[n]));
            }
            assert forall|k: int| 0 <= k < steps@.len() implies (#[trigger] steps@[k]).side
                < sides@.len() by {
                assert(step_right(sides@, steps@.take(k), steps@[k]));
            }
        }
        let used = self.used_by(conditions, &sides, &steps);
        self.define_all(conditions, &sides, &steps, out);
        proof! {
            assert(used@.len() == used.len());
            lemma_used(was, conditions@, sides@, steps@, used@);
        }
        used
    }

    /// Whether a condition on variables that is said of `input`, and of the others
    /// that have them all, needs no other: the input has to be there, or where
    /// none of those is there, one of the variables has no value.
    // unproved(pending #5246): it claims nothing
    #[verus_verify(external_body)]
    pub(super) fn settles(&self, input: usize, condition: &Part) -> bool {
        if !self.optional.contains(&input) {
            return true;
        }
        let on = self.having_all(condition);
        placeholder_names(condition)
            .iter()
            .filter_map(|name| self.placeholders.get(name))
            .any(|found| found.inputs.iter().all(|of| on.contains(of)))
    }

    /// The inputs an expression reads: those of its fields, and one that has
    /// each variable: the same for all, but not one that may be absent where
    /// each variable is also of one that has to be there.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&r),
            forall|i: usize| #[trigger] some_reads(*self, preorder(*part), i) ==> r@.contains(i),
    )]
    pub(super) fn reads_of(&self, part: &Part) -> BTreeSet<usize> {
        let fields = self.fields_of(part);
        let others = self.reads_beside(part, &fields);
        let all = both(&fields, &others);
        proof! {
            assert forall|i: usize| #[trigger] some_reads(*self, preorder(*part), i) implies all@.contains(i) by {
                assert(fields@.contains(i));
            }
        }
        all
    }

    /// The inputs that an expression reads variables of, beside those of its fields.
    // unproved(pending #5246): it claims nothing
    #[verus_verify(external_body)]
    fn reads_beside(&self, part: &Part, fields: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut reads = fields.clone();
        let names = placeholder_names(part);
        if reads.is_empty()
            && names
                .iter()
                .any(|name| self.placeholders.contains_key(name))
        {
            let one = self.having_all(part).into_iter().next();
            reads.extend(one.filter(|input| self.settles(*input, part)));
        }
        for found in names.iter().filter_map(|name| self.placeholders.get(name)) {
            if !found.inputs.iter().any(|input| reads.contains(input)) {
                reads.extend(found.inputs.first());
            }
        }
        reads
    }

    /// The inputs that a condition which reads no field is said of: one that has
    /// to be there, or else each that it can be said of.
    // unproved(pending #5246): it claims nothing
    #[verus_verify(external_body)]
    pub(super) fn said_of(&self, part: &Part) -> Vec<usize> {
        let mut on = self.having_all(part);
        if on
            .first()
            .is_some_and(|first| !self.optional.contains(first))
        {
            on.truncate(1);
        }
        on
    }
}

impl Lowering<'_, '_> {
    /// Marks a variable that only events have that may be absent, where one of
    /// its definitions can have a value without any of them. It has that value
    /// there, and no event gives it. That is seen only where something else
    /// reads the variable, or two such definitions have to agree.
    // unproved(pending #5246)
    fn find_apart(&mut self, parts: &Query, sides: &[Side]) {
        let mut without: BTreeMap<&str, BTreeSet<usize>> = BTreeMap::new();
        let mut defined: BTreeMap<&str, BTreeSet<usize>> = BTreeMap::new();
        for side in sides {
            let name = side.name.as_str();
            // `$q = $r` also reads `$q`, for `$r`.
            if bare_variable(side.other).is_none() {
                defined.entry(name).or_default().insert(side.condition);
            }
            let needs = self.needs_of(side.other);
            let apart = self.placeholders.get(name).is_some_and(|found| {
                let own = |set: &BTreeSet<usize>| set.iter().all(|i| found.inputs.contains(i));
                self.is_open(found) && !needs.is_empty() && !needs.iter().any(own)
            });
            if apart {
                without.entry(name).or_default().insert(side.condition);
            }
        }
        for (name, without) in without {
            let read = parts_of(parts)
                .flat_map(walk)
                .filter(|part| counted(part).is_some_and(|(of, _)| of == name))
                .count();
            let defined = defined.get(name).map_or(0, BTreeSet::len);
            if (read > defined || without.len() > 1)
                && let Some(found) = self.placeholders.get_mut(name)
            {
                found.apart = true;
            }
        }
    }

    /// What the variables hold: their type, their zero value and whether a
    /// function makes them. Variables that a condition says are equal have one
    /// type and one zero value. Which of them drops it is said of each alone, as
    /// the page has it: one that is assigned to a function does not.
    // unproved(pending #5246)
    fn kinds_of(&mut self, sides: &[Side]) {
        let mut readers: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (n, side) in sides.iter().enumerate() {
            for name in &side.by {
                readers.entry(name).or_default().push(n);
            }
        }
        // A side is looked at again once what it reads holds something else, so
        // the order of the lines has no part in it.
        let mut open: BTreeSet<usize> = (0..sides.len()).collect();
        while let Some(side) = open.pop_first().and_then(|n| sides.get(n)) {
            let field = matches!(side.other.is, Kind::Field(_));
            let copied = bare_variable(side.other);
            let one = match &copied {
                Some(other) => self.placeholders.get(other).cloned().unwrap_or_default(),
                None => {
                    let located = if field { self.locate(side.other) } else { None };
                    Placeholder {
                        zero: located.map(|(_, path)| path.zero),
                        typed: self.typed_so_far(side.other),
                        ..Placeholder::default()
                    }
                }
            };
            let Some(found) = self.placeholders.get_mut(&side.name) else {
                continue;
            };
            found.made |= !field && copied.is_none();
            if found.holds(&one) {
                open.extend(readers.get(side.name.as_str()).into_iter().flatten());
            }
        }
    }

    /// The column of an input that has the variable a condition defines.
    // unproved(pending #5246)
    fn define(&mut self, side: &Side, input: usize, condition: &Part, out: &mut Events) {
        let value = self.value(side.other, Ctx::Below(input), 0);
        if let Some(bound) = out.bound.get_mut(input) {
            bound.push((format!("$ph.{}", side.name), value, condition.at));
        }
    }

    /// The inputs that have every variable a part reads, those that have to be
    /// there first. Every input, where it reads none.
    // unproved(pending #5246)
    fn having_all(&self, part: &Part) -> Vec<usize> {
        let names = placeholder_names(part);
        let mut found = names.iter().filter_map(|name| self.placeholders.get(name));
        let Some(first) = found.next() else {
            let mut all: Vec<usize> = (0..self.inputs.len()).collect();
            all.sort_by_key(|input| self.optional.contains(input));
            return all;
        };
        let mut on = first.inputs.clone();
        for found in found {
            on.retain(|input| found.inputs.contains(input));
        }
        on
    }

    /// The inputs that a part has to have an event of to have a value, one of each
    /// set: that of a field, and any that has the variable.
    // unproved(pending #5246)
    pub(super) fn needs_of(&self, part: &Part) -> Vec<BTreeSet<usize>> {
        let fields = self.fields_of(part).into_iter();
        let mut needs: Vec<_> = fields.map(|input| BTreeSet::from([input])).collect();
        for name in placeholder_names(part) {
            if let Some(found) = self.placeholders.get(&name) {
                needs.push(found.inputs.iter().copied().collect());
            }
        }
        needs
    }
}

impl Placeholder {
    /// Takes over the type and the zero value of another definition. Whether
    /// that changes them.
    fn holds(&mut self, other: &Self) -> bool {
        let zero = least(self.zero.clone(), other.zero.clone());
        let typed = least(self.typed, other.typed);
        let changes = zero != self.zero || typed != self.typed;
        self.zero = zero;
        self.typed = typed;
        changes
    }
}

/// Every expression of a query, but those of `options`, `setup` and `unselect`,
/// which read no variable.
// unproved(pending #5246)
fn parts_of(parts: &Query) -> impl Iterator<Item = &Part> {
    let lines = [
        &parts.events,
        &parts.outcome,
        &parts.condition,
        &parts.export,
    ];
    let lists = parts.dedup.iter().chain(&parts.select);
    (lines.into_iter().flatten().filter_map(said))
        .chain(parts.matched.iter().flat_map(|section| &section.by))
        .chain(lists.flat_map(|section| &section.of))
        .chain((parts.order.iter().flat_map(|section| &section.by)).map(|(part, _)| part))
}

/// The lesser of two, or the one that there is.
fn least<T: Ord>(one: Option<T>, other: Option<T>) -> Option<T> {
    one.into_iter().chain(other).min()
}
