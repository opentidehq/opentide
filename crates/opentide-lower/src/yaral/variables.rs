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
//! What is proved: which lines `Lowering::definitions` uses ([`used_told`]), by [`super::given`];
//! which input it gives which variable to, and the columns and tests that it writes for the lines
//! ([`definitions_told`], in `yaral::marked`); and that `reads_of` has the inputs whose fields a
//! part reads.
//!
//! Verus: pending #5246

use std::collections::{BTreeMap, BTreeSet};

#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Path;
use opentide_yaral::reading::{Kind, Part, Query};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

#[cfg(verus_keep_ghost)]
use super::exists::lacks;
#[cfg(verus_keep_ghost)]
use super::expr::covered;
#[cfg(verus_keep_ghost)]
use super::expr::lemma_still;
#[cfg(verus_keep_ghost)]
use super::fields::Raw;
use super::fields::Zero;
#[cfg(verus_keep_ghost)]
use super::fits::grows;
#[cfg(verus_keep_ghost)]
use super::fits::{input_of, located, read_typing};
use super::given::{Side, Step, both, readers_of, steps_of};
#[cfg(verus_keep_ghost)]
use super::given::{lemma_used, side_right, some_reads, step_right, used_told};
#[cfg(verus_keep_ghost)]
use super::joins::kept_well;
use super::kinds::Typed;
#[cfg(verus_keep_ghost)]
use super::marked::{
    Writing, absent_found, all_had, defined_by, definitions_told, each_read, has_all_of, has_each,
    lemma_absent_kept, lemma_all_below, lemma_column_told, lemma_known_had, lemma_marks_over,
    lemma_no_mark, lemma_none_written, lemma_one_column, lemma_one_had, lemma_one_mark,
    lemma_one_test, lemma_room, lemma_same_had, lemma_same_marks, lemma_test_told, marks, names_in,
    same_marks, some_known, steps_covered, writes, writes_told,
};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::step_of;
#[cfg(verus_keep_ghost)]
use super::own::{names_only, zero_is};
#[cfg(verus_keep_ghost)]
use super::parts::preorder;
use super::query::{Events, bare_variable, counted, placeholder_names, said};
#[cfg(verus_keep_ghost)]
use super::spelled::{below_root, without_graph};
use super::{Ctx, Lowering, Placeholder, walk};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

#[verus_verify]
impl Lowering<'_, '_> {
    /// Gives the variables to the inputs, and finds the events that may be absent.
    #[verus_spec(
        requires
            forall|k: int| 0 <= k < steps@.len() ==> (#[trigger] steps@[k]).side < sides@.len()
                && steps@[k].input < old(self).inputs@.len(),
        ensures
            old(self).placeholders.entries().len() == 0 ==> all_had(
                final(self).placeholders.entries(),
                old(self).inputs@.len() as int,
            ),
            *final(self) == (Lowering {
                placeholders: final(self).placeholders,
                optional: final(self).optional,
                ..*old(self)
            }),
            old(self).placeholders.entries().len() == 0 ==> marks(
                final(self).placeholders.entries(),
                sides@,
                steps@,
                steps@.len() as int,
            ),
            absent_found(*final(self), parts.condition@),
            old(self).placeholders.entries().len() == 0 ==> zeros_known(*final(self), sides@),
    )]
    fn give(&mut self, parts: &Query, sides: &[Side], steps: &[Step]) {
        proof_decl! { let ghost none = self.placeholders.entries().len() == 0; }
        self.mark(sides, steps);
        proof_decl! { let ghost first = self.placeholders.entries(); }
        proof_decl! { let ghost marked = *self; }
        self.kinds_of(sides);
        proof_decl! { let ghost second = self.placeholders.entries(); }
        proof! {
            if none {
                lemma_same_marks(first, second, sides@, steps@, steps@.len() as int);
                lemma_same_had(first, second, self.inputs@.len() as int);
            }
        }
        proof_decl! { let ghost asked = *self; }
        self.optional = self.optional_of(parts);
        self.there_first();
        proof_decl! { let ghost third = self.placeholders.entries(); }
        proof! {
            if none {
                lemma_same_marks(second, third, sides@, steps@, steps@.len() as int);
                lemma_same_had(second, third, self.inputs@.len() as int);
            }
        }
        let apart = self.apart_of(parts, sides);
        self.set_apart(apart.as_slice());
        proof! {
            if none {
                lemma_same_marks(third, self.placeholders.entries(), sides@, steps@, steps@.len() as int);
                lemma_same_had(third, self.placeholders.entries(), self.inputs@.len() as int);
            }
            lemma_marks_over(second, third, self.placeholders.entries());
            lemma_absent_kept(asked, *self, parts.condition@);
            if none {
                lemma_zeros_known(marked, *self, sides@, first, second, third,
                    self.placeholders.entries());
            }
        }
    }

    /// The inputs that may have no event.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&r),
            forall|i: usize| #[trigger]
                r@.contains(i) <==> i < self.inputs@.len() && lacks(*self, parts.condition@, i),
    )]
    fn optional_of(&self, parts: &Query) -> BTreeSet<usize> {
        self.find_optional(parts)
    }

    /// The variables that are [`Placeholder::apart`].
    // unproved(pending #5246): it claims nothing: `find_apart` fills and walks `BTreeMap`s
    #[verus_verify(external_body)]
    fn apart_of(&self, parts: &Query, sides: &[Side]) -> Vec<String> {
        self.find_apart(parts, sides)
    }

    /// Gives each variable to the inputs that a step gives it to.
    #[verus_spec(
        requires
            forall|k: int| 0 <= k < steps@.len() ==> (#[trigger] steps@[k]).side < sides@.len()
                && steps@[k].input < old(self).inputs@.len(),
        ensures
            old(self).placeholders.entries().len() == 0 ==> all_had(
                final(self).placeholders.entries(),
                old(self).inputs@.len() as int,
            ),
            *final(self) == (Lowering { placeholders: final(self).placeholders, ..*old(self) }),
            old(self).placeholders.entries().len() == 0 ==> marks(
                final(self).placeholders.entries(),
                sides@,
                steps@,
                steps@.len() as int,
            ),
            old(self).placeholders.entries().len() == 0 ==> unzeroed(
                final(self).placeholders.entries(),
            ),
    )]
    fn mark(&mut self, sides: &[Side], steps: &[Step]) {
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= steps@.len(),
                forall|k: int| 0 <= k < steps@.len() ==> (#[trigger] steps@[k]).side < sides@.len()
                    && steps@[k].input < old(self).inputs@.len(),
                old(self).placeholders.entries().len() == 0 ==> all_had(
                    self.placeholders.entries(),
                    old(self).inputs@.len() as int,
                ),
                *self == (Lowering { placeholders: self.placeholders, ..*old(self) }),
                old(self).placeholders.entries().len() == 0 ==> marks(
                    self.placeholders.entries(),
                    sides@,
                    steps@,
                    k as int,
                ),
                old(self).placeholders.entries().len() == 0 ==> unzeroed(
                    self.placeholders.entries(),
                ),
            decreases steps@.len() - k,
        ))]
        while k < steps.len() {
            let step = &steps[k];
            proof_decl! { let ghost had = self.placeholders.entries(); }
            proof! {
                if old(self).placeholders.entries().len() == 0 && !step.gives {
                    lemma_no_mark(had, sides@, steps@, k as int);
                }
            }
            if step.gives {
                let side = &sides[step.side];
                let n = self
                    .placeholders
                    .place_for(side.name.clone(), Placeholder::none());
                proof_decl! { let ghost mid = self.placeholders.entries(); }
                let found = self.placeholders.at_mut(n);
                found.give(step.input, side.condition);
                proof! {
                    if old(self).placeholders.entries().len() == 0 {
                        assert(unzeroed(mid));
                        assert(unzeroed(self.placeholders.entries()));
                    }
                    if old(self).placeholders.entries().len() == 0 {
                        lemma_room(had, mid, side.name@, n as int, sides@, steps@, k as int);
                        lemma_one_mark(mid, self.placeholders.entries(), n as int, sides@, steps@, k as int);
                        lemma_one_had(had, mid, self.placeholders.entries(), n as int, step.input, self.inputs@.len() as int);
                    }
                }
            }
            k += 1;
        }
    }

    /// Puts the inputs of each variable that may have no event behind the others.
    #[verus_spec(
        ensures
            *final(self) == (Lowering { placeholders: final(self).placeholders, ..*old(self) }),
            same_marks(old(self).placeholders.entries(), final(self).placeholders.entries()),
            same_zeros(old(self).placeholders.entries(), final(self).placeholders.entries()),
    )]
    fn there_first(&mut self) {
        let many = self.placeholders.all().len();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= many,
                many == self.placeholders.entries().len(),
                *self == (Lowering { placeholders: self.placeholders, ..*old(self) }),
                same_marks(old(self).placeholders.entries(), self.placeholders.entries()),
                same_zeros(old(self).placeholders.entries(), self.placeholders.entries()),
            decreases many - n,
        ))]
        while n < many {
            let inputs = there_first(
                self.placeholders.all()[n].1.inputs.as_slice(),
                &self.optional,
            );
            let found = self.placeholders.at_mut(n);
            found.inputs = inputs;
            n += 1;
        }
    }

    /// Marks some variables as [`Placeholder::apart`].
    #[verus_spec(
        ensures
            *final(self) == (Lowering { placeholders: final(self).placeholders, ..*old(self) }),
            same_marks(old(self).placeholders.entries(), final(self).placeholders.entries()),
            same_zeros(old(self).placeholders.entries(), final(self).placeholders.entries()),
    )]
    fn set_apart(&mut self, names: &[String]) {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= names@.len(),
                *self == (Lowering { placeholders: self.placeholders, ..*old(self) }),
                same_marks(old(self).placeholders.entries(), self.placeholders.entries()),
                same_zeros(old(self).placeholders.entries(), self.placeholders.entries()),
            decreases names@.len() - n,
        ))]
        while n < names.len() {
            if let Some(at) = self.placeholders.find(names[n].as_str()) {
                let found = self.placeholders.at_mut(at);
                found.apart = true;
            }
            n += 1;
        }
    }

    /// What the variables hold: their type, their zero value and whether a
    /// function makes them. Variables that a condition says are equal have one
    /// type and one zero value. Which of them drops it is said of each alone, as
    /// the page has it: one that is assigned to a function does not.
    #[verus_spec(
        ensures
            *final(self) == (Lowering { placeholders: final(self).placeholders, ..*old(self) }),
            same_marks(old(self).placeholders.entries(), final(self).placeholders.entries()),
            all_fields(sides@) ==> zeros_from(
                *old(self),
                sides@,
                old(self).placeholders.entries(),
                final(self).placeholders.entries(),
            ),
            all_fields(sides@) ==> same_made(
                old(self).placeholders.entries(),
                final(self).placeholders.entries(),
            ),
            all_fields(sides@) && named_once(old(self).placeholders.entries()) ==> zeroed(
                *old(self),
                sides@,
                final(self).placeholders.entries(),
                Seq::new(sides@.len(), |n: int| false),
            ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::while_let_loop,
            reason = "the proof reads the flags before one is taken"
        )
    )]
    fn kinds_of(&mut self, sides: &[Side]) {
        let readers = readers_of(sides);
        // A side is looked at again once what it reads holds something else, so
        // the order of the lines has no part in it.
        let mut open = all_open(sides.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == (Lowering { placeholders: self.placeholders, ..*old(self) }),
                same_marks(old(self).placeholders.entries(), self.placeholders.entries()),
                all_fields(sides@) ==> zeros_from(
                    *old(self),
                    sides@,
                    old(self).placeholders.entries(),
                    self.placeholders.entries(),
                ),
                open@.len() == sides@.len(),
                all_fields(sides@) ==> same_made(
                    old(self).placeholders.entries(),
                    self.placeholders.entries(),
                ),
                all_fields(sides@) && named_once(old(self).placeholders.entries()) ==> zeroed(
                    *old(self),
                    sides@,
                    self.placeholders.entries(),
                    open@,
                ),
            ensures
                forall|i: int| 0 <= i < open@.len() ==> !#[trigger] open@[i],
        ))]
        loop {
            proof_decl! { let ghost looked = open@; }
            let Some(n) = first_open(&mut open) else {
                break;
            };
            let side = &sides[n];
            let field = matches!(side.other.is, Kind::Field(_));
            let copied = bare_variable(side.other);
            let made = !field && copied.is_none();
            let (zero, typed) = match &copied {
                Some(other) => match self.placeholders.get(other.as_str()) {
                    Some(one) => (one.zero.clone(), one.typed),
                    None => (None, None),
                },
                None => {
                    let located = if field { self.locate(side.other) } else { None };
                    let zero = match located {
                        Some((_, path)) => Some(path.zero),
                        None => None,
                    };
                    (zero, self.typed_so_far(side.other))
                }
            };
            let Some(at) = self.placeholders.find(side.name.as_str()) else {
                proof! {
                    if all_fields(sides@) && named_once(old(self).placeholders.entries()) {
                        assert(open@ =~= looked.update(n as int, false));
                    }
                }
                continue;
            };
            proof! {
                assert(located_side(*old(self), sides@[n as int]) ==> zero is Some);
            }
            proof_decl! { let ghost (had, given) = (self.placeholders.entries(), zero); }
            proof! {
                if all_fields(sides@) {
                    assert(sides@[n as int].other.is is Field);
                    assert(given matches Some(z) ==> from_side(*old(self), sides@, sides@[n as int].name@, z));
                }
            }
            let found = self.placeholders.at_mut(at);
            found.made = found.made || made;
            let (zero, typed, changes) = held_with(found, zero, typed);
            found.zero = zero;
            found.typed = typed;
            proof! {
                if all_fields(sides@) {
                    lemma_one_zero(*old(self), sides@, old(self).placeholders.entries(), had,
                        self.placeholders.entries(), at as int, sides@[n as int].name@, given);
                    if named_once(old(self).placeholders.entries()) {
                        lemma_one_zeroed(*old(self), sides@, old(self).placeholders.entries(), had,
                            self.placeholders.entries(), looked, n as int, at as int, given);
                    }
                }
            }
            if changes {
                open_again(&mut open, readers.get(side.name.as_str()));
            }
        }
        proof! {
            assert(open@ =~= Seq::new(sides@.len(), |n: int| false));
        }
    }

    /// Writes the column of each variable that a step gives, and the test of each other step.
    #[verus_spec(
        requires
            forall|k: int| 0 <= k < steps@.len() ==> (#[trigger] steps@[k]).side < sides@.len()
                && steps@[k].input < old(out).bound@.len() && steps@[k].input < old(out).filters@.len(),
            forall|n: int| 0 <= n < sides@.len() ==> (#[trigger] sides@[n]).condition < conditions@.len(),
        ensures
            exists|by: Writing| #[trigger] writes(sides@, steps@, steps@.len() as int, *old(out), *final(out), by)
                && (steps_covered(*old(self), conditions@, sides@, steps@) ==> writes_told(
                    *old(self), *final(self), conditions@, sides@, steps@, *old(out), *final(out), by)),
    )]
    fn define_all(
        &mut self,
        conditions: &[&Part],
        sides: &[Side],
        steps: &[Step],
        out: &mut Events,
    ) {
        proof_decl! {
            let ghost was = *self;
            let ghost had = *out;
            let ghost lines = conditions@;
            let ghost all = steps_covered(was, lines, sides@, steps@);
        }
        proof! { lemma_still(was); }
        proof_decl! { let ghost mut by = lemma_none_written(was, lines, sides@, steps@, had); }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= steps@.len(),
                lines == conditions@,
                forall|k: int| 0 <= k < steps@.len() ==> (#[trigger] steps@[k]).side < sides@.len()
                    && steps@[k].input < had.bound@.len() && steps@[k].input < had.filters@.len(),
                forall|n: int| 0 <= n < sides@.len() ==> (#[trigger] sides@[n]).condition < conditions@.len(),
                all == steps_covered(was, lines, sides@, steps@),
                grows(was, was),
                writes(sides@, steps@, k as int, had, *out, by),
                all ==> writes_told(was, *self, lines, sides@, steps@, had, *out, by),
            decreases steps@.len() - k,
        ))]
        while k < steps.len() {
            let step = &steps[k];
            let side = &sides[step.side];
            let condition = conditions[side.condition];
            proof_decl! { let ghost (from, so_far, old_by) = (*self, *out, by); }
            proof! { assert(all ==> covered(*sides@[steps@[k as int].side as int].other, 0)); }
            if step.gives {
                let value = self.value(side.other, Ctx::Below(step.input), 0);
                let column = column_named(side.name.as_str());
                out.bound[step.input].push((column, value, condition.at));
                proof! {
                    by = lemma_one_column(sides@, steps@, k as int, had, so_far, *out, old_by);
                    if all {
                        lemma_still(*self);
                        lemma_column_told(was, from, *self, lines, sides@, steps@, k as int, had, so_far, *out, old_by, by);
                    }
                }
            } else {
                let test = self.truth(condition, Ctx::Below(step.input), 0);
                out.filters[step.input].push(test);
                proof! {
                    by = lemma_one_test(sides@, steps@, k as int, had, so_far, *out, old_by);
                    if all {
                        lemma_still(*self);
                        lemma_test_told(was, from, *self, lines, sides@, steps@, k as int, had, so_far, *out, old_by, by);
                    }
                }
            }
            k += 1;
        }
    }

    /// Binds the variables of `events`, `$x = $e.field`, and finds the events
    /// that may be absent, which the conditions are read by. Which conditions
    /// were definitions.
    #[verus_spec(r =>
        requires
            old(out).bound@.len() == old(self).inputs@.len(),
            old(out).filters@.len() == old(self).inputs@.len(),
        ensures
            used_told(*old(self), conditions@, r@),
            definitions_told(*old(self), *final(self), conditions@, parts.condition@, *old(out), *final(out)),
    )]
    pub(super) fn definitions(
        &mut self,
        parts: &Query,
        conditions: &[&Part],
        out: &mut Events,
    ) -> Vec<bool> {
        proof_decl! { let ghost (was, had) = (*self, *out); }
        let sides = self.sides(conditions);
        let steps = steps_of(&sides, self.inputs.len(), &self.outcomes);
        proof! {
            assert forall|k: int| 0 <= k < steps@.len() implies (#[trigger] steps@[k]).side
                < sides@.len() by {
                assert(step_right(sides@, steps@.take(k), steps@[k]));
            }
        }
        self.give(parts, &sides, &steps);
        proof_decl! { let ghost mid = *self; }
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
            let by = choose|by: Writing| #[trigger] writes(sides@, steps@, steps@.len() as int, had, *out, by)
                && (steps_covered(mid, conditions@, sides@, steps@) ==> writes_told(
                    mid, *self, conditions@, sides@, steps@, had, *out, by));
            let by = Writing { said: parts.condition@, ..by };
            assert(writes(sides@, steps@, steps@.len() as int, had, *out, by));
            assert(steps_covered(mid, conditions@, sides@, steps@) ==> writes_told(
                mid, *self, conditions@, sides@, steps@, had, *out, by));
            assert(defined_by(was, mid, *self, conditions@, had, *out, sides@, steps@, by));
        }
        used
    }

    /// Whether a condition on variables that is said of `input`, and of the others
    /// that have them all, needs no other: the input has to be there, or where
    /// none of those is there, one of the variables has no value.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&self.optional) ==> r == (!self.optional@.contains(input)
                || has_a_narrow_one(*self, names_in(preorder(*condition)))),
    )]
    pub(super) fn settles(&self, input: usize, condition: &Part) -> bool {
        proof! { broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp; }
        if !self.optional.contains(&input) {
            return true;
        }
        let on = self.having_all(condition);
        let names = placeholder_names(condition);
        proof_decl! { let ghost said = names_in(preorder(*condition)); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= names@.len(),
                said == names@.map_values(|name: String| name@),
                btree_set_inv(&self.optional) ==> self.optional@.contains(input),
                said == names_in(preorder(*condition)),
                has_all_of(*self, said, said.len() as int, on@),
                forall|k: int| 0 <= k < n ==> !is_narrow(*self, said, #[trigger] said[k]),
            decreases names@.len() - n,
        ))]
        while n < names.len() {
            proof! { assert(said[n as int] == names@[n as int]@); }
            if let Some(found) = self.placeholders.get(names[n].as_str()) {
                let within = every_in(&found.inputs, &on);
                proof! {
                    assert(some_known(*self, said, said.len() as int));
                    if within {
                        assert forall|j: int| 0 <= j < found.inputs@.len() implies has_each(
                            *self,
                            said,
                            said.len() as int,
                            #[trigger] found.inputs@[j],
                        ) by {
                            assert(on@.contains(found.inputs@[j]));
                        }
                        assert(is_narrow(*self, said, said[n as int]));
                    } else {
                        let j = choose|j: int|
                            0 <= j < found.inputs@.len() && !on@.contains(
                                #[trigger] found.inputs@[j],
                            );
                        assert(!has_each(*self, said, said.len() as int, found.inputs@[j]));
                    }
                }
                if within {
                    return true;
                }
            }
            n += 1;
        }
        false
    }

    /// The inputs an expression reads: those of its fields, and one that has
    /// each variable: the same for all, but not one that may be absent where
    /// each variable is also of one that has to be there.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&r),
            all_had(self.placeholders.entries(), self.inputs@.len() as int) ==> each_read(
                *self,
                names_in(preorder(*part)),
                names_in(preorder(*part)).len() as int,
                r@,
            ),
            forall|i: usize| #[trigger] some_reads(*self, preorder(*part), i) ==> r@.contains(i),
            names_in(preorder(*part)).len() == 0 ==> forall|i: usize| #[trigger]
                r@.contains(i) ==> some_reads(*self, preorder(*part), i),
    )]
    pub(super) fn reads_of(&self, part: &Part) -> BTreeSet<usize> {
        let fields = self.fields_of(part);
        let others = self.reads_beside(part, &fields);
        let all = both(&fields, &others);
        proof! {
            assert forall|i: usize| #[trigger] some_reads(*self, preorder(*part), i) implies all@.contains(i) by {
                assert(fields@.contains(i));
            }
            let names = names_in(preorder(*part));
            if all_had(self.placeholders.entries(), self.inputs@.len() as int) {
                assert forall|k: int| 0 <= k < names.len() implies (self.placeholders.at(#[trigger] names[k]) matches Some(of)
                    ==> exists|i: usize| #[trigger] of.inputs@.contains(i) && all@.contains(i)) by {
                    if let Some(of) = self.placeholders.at(names[k]) {
                        let i = choose|i: usize| #[trigger] of.inputs@.contains(i) && others@.contains(i);
                        assert(of.inputs@.contains(i) && all@.contains(i));
                    }
                }
            }
        }
        all
    }

    /// The inputs that an expression reads variables of, and those of its fields.
    #[verus_spec(r =>
        requires
            btree_set_inv(fields),
        ensures
            btree_set_inv(&r),
            all_had(self.placeholders.entries(), self.inputs@.len() as int) ==> each_read(
                *self,
                names_in(preorder(*part)),
                names_in(preorder(*part)).len() as int,
                r@,
            ),
            names_in(preorder(*part)).len() == 0 ==> forall|i: usize| #[trigger]
                r@.contains(i) ==> fields@.contains(i),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus does not read let chains")
    )]
    fn reads_beside(&self, part: &Part, fields: &BTreeSet<usize>) -> BTreeSet<usize> {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>()) by {
                reveal(vstd::laws_cmp::obeys_cmp_ord);
            }
        }
        let mut reads = both(fields, &BTreeSet::new());
        let names = placeholder_names(part);
        proof_decl! { let ghost said = names_in(preorder(*part)); }
        proof! { assert(said.len() == names@.len()); }
        if reads.is_empty() && self.knows_some(names.as_slice()) {
            let all = self.having_all(part);
            if !all.is_empty() && self.settles(all[0], part) {
                reads.insert(all[0]);
            }
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= names@.len(),
                said == names@.map_values(|name: String| name@),
                btree_set_inv(&reads),
                said.len() == 0 ==> forall|i: usize| #[trigger] reads@.contains(i) ==> fields@.contains(i),
                vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>(),
                all_had(self.placeholders.entries(), self.inputs@.len() as int) ==> each_read(
                    *self, said, n as int, reads@),
            decreases names@.len() - n,
        ))]
        while n < names.len() {
            proof! { broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp; }
            proof_decl! { let ghost was = reads@; }
            proof! {
                assert(said[n as int] == names@[n as int]@);
                if all_had(self.placeholders.entries(), self.inputs@.len() as int) {
                    lemma_known_had(*self, said[n as int]);
                }
            }
            if let Some(found) = self.placeholders.get(names[n].as_str()) {
                if !some_in(found.inputs.as_slice(), &reads) && !found.inputs.is_empty() {
                    reads.insert(found.inputs[0]);
                    proof! { assert(found.inputs@.contains(found.inputs@[0]) && reads@.contains(found.inputs@[0])); }
                }
            }
            proof! {
                if all_had(self.placeholders.entries(), self.inputs@.len() as int) {
                    assert forall|k: int| 0 <= k < n + 1 implies (self.placeholders.at(#[trigger] said[k]) matches Some(of)
                        ==> exists|i: usize| #[trigger] of.inputs@.contains(i) && reads@.contains(i)) by {
                        if k < n {
                            if let Some(of) = self.placeholders.at(said[k]) {
                                let i = choose|i: usize| #[trigger] of.inputs@.contains(i) && was.contains(i);
                                assert(of.inputs@.contains(i) && reads@.contains(i));
                            }
                        }
                    }
                }
            }
            n += 1;
        }
        reads
    }

    /// Whether one of some names is a variable of `events`.
    #[verus_spec(r =>
        ensures
            names@.len() == 0 ==> !r,
    )]
    fn knows_some(&self, names: &[String]) -> bool {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= names@.len(),
            decreases names@.len() - n,
        ))]
        while n < names.len() {
            if self.placeholders.contains_key(names[n].as_str()) {
                return true;
            }
            n += 1;
        }
        false
    }

    /// The inputs that a condition which reads no field is said of: one that has
    /// to be there, or else each that it can be said of.
    #[verus_spec(r =>
        ensures
            all_had(self.placeholders.entries(), self.inputs@.len() as int) ==> forall|i: usize|
                #[trigger] r@.contains(i) ==> i < self.inputs@.len(),
            r@.len() == 0 ==> exists|on: Seq<usize>| #[trigger] has_all_of(
                *self,
                names_in(preorder(*part)),
                names_in(preorder(*part)).len() as int,
                on,
            ) && on.len() == 0,
    )]
    pub(super) fn said_of(&self, part: &Part) -> Vec<usize> {
        let mut on = self.having_all(part);
        proof_decl! { let ghost all = on@; }
        proof! {
            if all_had(self.placeholders.entries(), self.inputs@.len() as int) {
                assert forall|i: usize| #[trigger] all.contains(i) implies i < self.inputs@.len() by {
                    lemma_all_below(*self, names_in(preorder(*part)), all, i);
                }
            }
        }
        if !on.is_empty() && !self.optional.contains(&on[0]) {
            on.truncate(1);
            proof! {
                assert forall|i: usize| #[trigger] on@.contains(i) implies all.contains(i) by {
                    assert(i == all[0]);
                }
            }
        }
        on
    }

    /// The inputs that have every variable a part reads, those that have to be
    /// there first. Every input, where it reads none.
    #[verus_spec(r =>
        ensures
            has_all_of(*self, names_in(preorder(*part)), names_in(preorder(*part)).len() as int, r@),
    )]
    fn having_all(&self, part: &Part) -> Vec<usize> {
        let names = placeholder_names(part);
        proof_decl! { let ghost said = names_in(preorder(*part)); }
        let mut on: Vec<usize> = Vec::new();
        let mut known = false;
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= names@.len(),
                said == names@.map_values(|name: String| name@),
                known == some_known(*self, said, n as int),
                known ==> forall|i: usize| #[trigger] on@.contains(i) <==> has_each(*self, said, n as int, i),
            decreases names@.len() - n,
        ))]
        while n < names.len() {
            proof! { assert(said[n as int] == names@[n as int]@); }
            proof! {
                assert forall|i: usize| #[trigger] has_each(*self, said, n + 1, i) == (has_each(*self, said, n as int, i)
                    && (self.placeholders.at(said[n as int]) matches Some(of) ==> of.inputs@.contains(i))) by {}
                assert(some_known(*self, said, n + 1) == (some_known(*self, said, n as int)
                    || self.placeholders.at(said[n as int]) is Some)) by {
                    if some_known(*self, said, n as int) {
                        let k = choose|k: int| 0 <= k < n && self.placeholders.at(#[trigger] said[k]) is Some;
                        assert(self.placeholders.at(said[k]) is Some);
                    }
                }
            }
            if let Some(found) = self.placeholders.get(names[n].as_str()) {
                on = if known {
                    in_both(on.as_slice(), found.inputs.as_slice())
                } else {
                    in_both(found.inputs.as_slice(), found.inputs.as_slice())
                };
                known = true;
            }
            n += 1;
        }
        if known {
            return on;
        }
        let all = all_below(self.inputs.len());
        there_first(all.as_slice(), &self.optional)
    }
}

impl Lowering<'_, '_> {
    /// The variables that only events have that may be absent, where one of
    /// their definitions can have a value without any of them. Such a variable has
    /// that value there, and no event gives it. That is seen only where something
    /// else reads the variable, or two such definitions have to agree.
    // unproved(pending #5246): it fills and walks `BTreeMap`s in place
    fn find_apart(&self, parts: &Query, sides: &[Side]) -> Vec<String> {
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
        let mut found = Vec::new();
        for (name, without) in without {
            let read = parts_of(parts)
                .flat_map(walk)
                .filter(|part| counted(part).is_some_and(|(of, _)| of == name))
                .count();
            let defined = defined.get(name).map_or(0, BTreeSet::len);
            if read > defined || without.len() > 1 {
                found.push(name.to_owned());
            }
        }
        found
    }
}

#[verus_verify]
impl Placeholder {
    /// A variable that no input has.
    #[verus_spec(r =>
        ensures
            kept_well(r),
            r.by@ == Map::<usize, usize>::empty(),
            r.inputs@.len() == 0,
            r.zero is None,
            !r.made,
    )]
    fn none() -> Self {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        let r = Self {
            inputs: Vec::new(),
            by: BTreeMap::new(),
            made: false,
            zero: None,
            typed: None,
            apart: false,
        };
        proof! { assert(r.by@.dom() =~= r.inputs@.to_set()); }
        r
    }

    /// Gives it to an input, by a condition.
    #[verus_spec(
        ensures
            kept_well(*old(self)) ==> kept_well(*final(self)) && final(self).by@ == old(self).by@.insert(input, by),
            final(self).inputs@ == old(self).inputs@.push(input),
            final(self).zero == old(self).zero,
            final(self).made == old(self).made,
    )]
    fn give(&mut self, input: usize, by: usize) {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>()) by {
                reveal(vstd::laws_cmp::obeys_cmp_ord);
            }
        }
        proof_decl! { let ghost was = *self; }
        self.inputs.push(input);
        self.by.insert(input, by);
        proof! {
            if kept_well(was) {
                assert(self.by@ == was.by@.insert(input, by));
                assert forall|i: usize| self.inputs@.contains(i) == (i == input || #[trigger] was.inputs@.contains(i)) by {
                    if was.inputs@.contains(i) {
                        let k = choose|k: int| 0 <= k < was.inputs@.len() && was.inputs@[k] == i;
                        assert(self.inputs@[k] == i);
                    }
                    assert(self.inputs@[was.inputs@.len() as int] == input);
                }
                assert(self.by@.dom() =~= self.inputs@.to_set());
            }
        }
    }
}

verus! {

/// Whether each side assigns a field, as in a query where no line copies a placeholder or
/// assigns what a function gives.
pub(super) open spec fn all_fields(sides: Seq<Side>) -> bool {
    forall|n: int| 0 <= n < sides.len() ==> (#[trigger] sides[n]).other.is is Field
}

/// The steps of a path below its root, as the lowering reads them.
pub(super) open spec fn read_below(l: Lowering, path: Path) -> Seq<Raw> {
    match input_of(l, path.of@) {
        Some(i) => if path.of@.len() == 0 {
            below_root(path.steps@)
        } else {
            without_graph(l.inputs@[i].source is Graph, below_root(path.steps@))
        },
        None => below_root(path.steps@),
    }
}

/// Whether a zero value is the one of the type that a field has in the schema, as the meaning
/// types it, for a path of names alone.
pub(super) open spec fn zero_typed(l: Lowering, path: Path, zero: Zero) -> bool {
    names_only(read_below(l, path).map_values(|step: Raw| step_of(step))) ==> zero_is(
        zero,
        read_typing(l, path),
    )
}

/// Whether a zero value is that of a field which a side assigns to a name.
pub(super) open spec fn from_side(l: Lowering, sides: Seq<Side>, name: Text, zero: Zero) -> bool {
    exists|n: int|
        0 <= n < sides.len() && (#[trigger] sides[n]).name@ == name && (
        sides[n].other.is matches Kind::Field(path) && zero_typed(l, path, zero))
}

/// Whether each variable has the zero value that it had, or that of a field assigned to it.
pub(super) open spec fn zeros_from(
    l: Lowering,
    sides: Seq<Side>,
    was: Seq<(String, Placeholder)>,
    is: Seq<(String, Placeholder)>,
) -> bool {
    &&& was.len() == is.len()
    &&& forall|k: int|
        #![trigger is[k]]
        0 <= k < is.len() ==> is[k].0 == was[k].0 && (is[k].1.zero == was[k].1.zero || (
        is[k].1.zero matches Some(z) && from_side(l, sides, is[k].0@, z)))
}

/// One variable changes to its own zero value or to that of a side of its name.
proof fn lemma_one_zero(
    l: Lowering,
    sides: Seq<Side>,
    was: Seq<(String, Placeholder)>,
    had: Seq<(String, Placeholder)>,
    is: Seq<(String, Placeholder)>,
    at: int,
    name: Text,
    given: Option<Zero>,
)
    requires
        zeros_from(l, sides, was, had),
        0 <= at < had.len(),
        is.len() == had.len(),
        forall|k: int| 0 <= k < is.len() && k != at ==> #[trigger] is[k] == had[k],
        is[at].0 == had[at].0,
        had[at].0@ == name,
        is[at].1.zero == had[at].1.zero || is[at].1.zero == given,
        is[at].1.zero is None ==> had[at].1.zero is None,
        given matches Some(z) ==> from_side(l, sides, name, z),
    ensures
        zeros_from(l, sides, was, is),
{
    assert forall|k: int| #![trigger is[k]] 0 <= k < is.len() implies is[k].0 == was[k].0 && (
    is[k].1.zero == was[k].1.zero || (is[k].1.zero matches Some(z) && from_side(
        l,
        sides,
        is[k].0@,
        z,
    ))) by {
        assert(had[k].0 == was[k].0);
    }
}

/// Whether each side assigns a field, and the query had no placeholder before: each placeholder
/// is made by no function, its zero value is that of one of its fields, and it has one where a
/// field of it is found.
pub(super) open spec fn zeros_known(l: Lowering, sides: Seq<Side>) -> bool {
    all_fields(sides) ==> forall|k: int|
        #![trigger l.placeholders.entries()[k]]
        0 <= k < l.placeholders.entries().len() ==> {
            let (name, found) = l.placeholders.entries()[k];
            &&& !found.made
            &&& found.zero matches Some(z) ==> from_side(l, sides, name@, z)
            &&& (exists|n: int|
                0 <= n < sides.len() && (#[trigger] sides[n]).name@ == name@ && located_side(
                    l,
                    sides[n],
                )) ==> found.zero is Some
        }
}

/// Whether a side assigns a field that is found (`Lowering::locate`).
pub(super) open spec fn located_side(l: Lowering, side: Side) -> bool {
    side.other.is matches Kind::Field(path) && located(l, path) is Some
}

/// Whether no placeholder has a zero value or is made by a function.
pub(super) open spec fn unzeroed(all: Seq<(String, Placeholder)>) -> bool {
    forall|k: int| 0 <= k < all.len() ==> (#[trigger] all[k]).1.zero is None && !all[k].1.made
}

/// Whether each placeholder is made by a function in one list where it is in the other.
pub(super) open spec fn same_made(
    a: Seq<(String, Placeholder)>,
    b: Seq<(String, Placeholder)>,
) -> bool {
    a.len() == b.len() && forall|k: int|
        0 <= k < a.len() ==> (#[trigger] b[k]).1.made == a[k].1.made
}

/// Whether the zero values and what functions make are the same.
pub(super) open spec fn same_zeros(
    a: Seq<(String, Placeholder)>,
    b: Seq<(String, Placeholder)>,
) -> bool {
    a.len() == b.len() && forall|k: int|
        0 <= k < a.len() ==> (#[trigger] b[k]).1.made == a[k].1.made && b[k].1.zero == a[k].1.zero
}

/// Whether no two have one name.
pub(super) open spec fn named_once(all: Seq<(String, Placeholder)>) -> bool {
    forall|a: int, b: int|
        0 <= a < b < all.len() ==> (#[trigger] all[a]).0@ != (#[trigger] all[b]).0@
}

/// Whether the variable of each side that has been looked at, and whose field is found, has a
/// zero value.
spec fn zeroed(
    l: Lowering,
    sides: Seq<Side>,
    all: Seq<(String, Placeholder)>,
    open: Seq<bool>,
) -> bool {
    forall|n: int, k: int|
        #![trigger sides[n], all[k]]
        0 <= n < sides.len() && 0 <= k < all.len() && !open[n] && all[k].0@ == sides[n].name@
            && located_side(l, sides[n]) ==> all[k].1.zero is Some
}

/// One side is looked at, and its variable takes a zero value where there is one.
proof fn lemma_one_zeroed(
    l: Lowering,
    sides: Seq<Side>,
    was: Seq<(String, Placeholder)>,
    had: Seq<(String, Placeholder)>,
    is: Seq<(String, Placeholder)>,
    open: Seq<bool>,
    n: int,
    at: int,
    given: Option<Zero>,
)
    requires
        zeros_from(l, sides, was, had),
        named_once(was),
        zeroed(l, sides, had, open),
        open.len() == sides.len(),
        0 <= n < sides.len(),
        0 <= at < had.len(),
        is.len() == had.len(),
        forall|k: int| 0 <= k < is.len() && k != at ==> #[trigger] is[k] == had[k],
        is[at].0 == had[at].0,
        had[at].0@ == sides[n].name@,
        had[at].1.zero is Some ==> is[at].1.zero is Some,
        given is Some ==> is[at].1.zero is Some,
        located_side(l, sides[n]) ==> given is Some,
    ensures
        zeroed(l, sides, is, open.update(n, false)),
{
    let now = open.update(n, false);
    assert forall|m: int, k: int|
        #![trigger sides[m], is[k]]
        0 <= m < sides.len() && 0 <= k < is.len() && !now[m] && is[k].0@ == sides[m].name@
            && located_side(l, sides[m]) implies is[k].1.zero is Some by {
        assert(had[k].0 == was[k].0);
        assert(had[at].0 == was[at].0);
        assert(is[k].0 == had[k].0);
        if m == n {
            if k < at {
                assert(was[k].0@ != was[at].0@);
            } else if at < k {
                assert(was[at].0@ != was[k].0@);
            }
        } else if k != at {
            assert(had[k].1.zero is Some);
        } else {
            assert(had[at].1.zero is Some);
        }
    }
}

/// What `give` makes of the zero values: `kinds_of` gives them, and no step behind it changes
/// them.
proof fn lemma_zeros_known(
    marked: Lowering,
    is: Lowering,
    sides: Seq<Side>,
    first: Seq<(String, Placeholder)>,
    second: Seq<(String, Placeholder)>,
    third: Seq<(String, Placeholder)>,
    last: Seq<(String, Placeholder)>,
)
    requires
        marked.inputs == is.inputs,
        last == is.placeholders.entries(),
        unzeroed(first),
        all_fields(sides) ==> zeros_from(marked, sides, first, second),
        all_fields(sides) ==> same_made(first, second),
        all_fields(sides) ==> zeroed(marked, sides, second, Seq::new(sides.len(), |n: int| false)),
        same_marks(second, third),
        same_zeros(second, third),
        same_marks(third, last),
        same_zeros(third, last),
    ensures
        zeros_known(is, sides),
{
    if all_fields(sides) {
        assert forall|k: int| #![trigger last[k]] 0 <= k < last.len() implies {
            let (name, found) = last[k];
            &&& !found.made
            &&& found.zero matches Some(z) ==> from_side(is, sides, name@, z)
            &&& (exists|n: int|
                0 <= n < sides.len() && (#[trigger] sides[n]).name@ == name@ && located_side(
                    is,
                    sides[n],
                )) ==> found.zero is Some
        } by {
            assert(third[k].0 == second[k].0 && last[k].0 == third[k].0);
            assert(second[k].0 == first[k].0);
            assert(first[k].1.zero is None && !first[k].1.made);
            let (name, found) = last[k];
            if let Some(z) = found.zero {
                assert(second[k].1.zero == found.zero);
                assert(from_side(marked, sides, name@, z));
                lemma_from_side(marked, is, sides, name@, z);
            }
            if exists|n: int|
                0 <= n < sides.len() && (#[trigger] sides[n]).name@ == name@ && located_side(
                    is,
                    sides[n],
                ) {
                let n = choose|n: int|
                    0 <= n < sides.len() && (#[trigger] sides[n]).name@ == name@ && located_side(
                        is,
                        sides[n],
                    );
                assert(located_side(marked, sides[n]));
                assert(second[k].1.zero is Some);
            }
        }
    }
}

/// A zero value is a side's by the inputs alone.
proof fn lemma_from_side(a: Lowering, b: Lowering, sides: Seq<Side>, name: Text, zero: Zero)
    requires
        a.inputs == b.inputs,
        from_side(a, sides, name, zero),
    ensures
        from_side(b, sides, name, zero),
{
    let n = choose|n: int|
        0 <= n < sides.len() && (#[trigger] sides[n]).name@ == name && (
        sides[n].other.is matches Kind::Field(path) && zero_typed(a, path, zero));
    assert(sides[n].other.is matches Kind::Field(path) && zero_typed(b, path, zero));
}

} // verus!

/// The type and the zero value of a variable with those of another definition, and whether that
/// changes them. The zero value is that of one of the two, and of one that there is.
#[verus_spec(r =>
    ensures
        r.0 == found.zero || r.0 == zero,
        r.0 is None ==> found.zero is None && zero is None,
)]
fn held_with(
    found: &Placeholder,
    zero: Option<Zero>,
    typed: Option<Typed>,
) -> (Option<Zero>, Option<Typed>, bool) {
    let zero = least(zero_of(found), zero);
    let typed = least(found.typed, typed);
    let changes = zero != found.zero || typed != found.typed;
    (zero, typed, changes)
}

/// A copy of the zero value of a variable.
// unproved(library): a derived `clone`, which Verus does not read
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == found.zero,
)]
fn zero_of(found: &Placeholder) -> Option<Zero> {
    found.zero.clone()
}

/// Every side, to look at.
#[verus_spec(r =>
    ensures
        r@.len() == sides,
        forall|n: int| 0 <= n < r@.len() ==> #[trigger] r@[n],
)]
fn all_open(sides: usize) -> Vec<bool> {
    let mut open: Vec<bool> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= sides,
            open@.len() == n,
            forall|k: int| 0 <= k < n ==> #[trigger] open@[k],
        decreases sides - n,
    ))]
    while n < sides {
        open.push(true);
        n += 1;
    }
    open
}

/// Takes the first side to look at.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => n < old(open)@.len() && old(open)@[n as int]
                && final(open)@ == old(open)@.update(n as int, false),
            None => final(open)@ == old(open)@ && forall|i: int|
                0 <= i < old(open)@.len() ==> !#[trigger] old(open)@[i],
        },
)]
fn first_open(open: &mut [bool]) -> Option<usize> {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= open@.len(),
            open@ == old(open)@,
            forall|i: int| 0 <= i < n ==> !#[trigger] open@[i],
        decreases open@.len() - n,
    ))]
    while n < open.len() {
        if open[n] {
            open[n] = false;
            return Some(n);
        }
        n += 1;
    }
    None
}

/// Looks at some sides again.
#[verus_spec(
    ensures
        final(open)@.len() == old(open)@.len(),
        forall|i: int| 0 <= i < old(open)@.len() && old(open)@[i] ==> #[trigger] final(open)@[i],
)]
fn open_again(open: &mut [bool], readers: Option<&Vec<usize>>) {
    if let Some(of) = readers {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of@.len(),
                open@.len() == old(open)@.len(),
                forall|i: int| 0 <= i < old(open)@.len() && old(open)@[i] ==> #[trigger] open@[i],
            decreases of@.len() - n,
        ))]
        while n < of.len() {
            let reader = of[n];
            if reader < open.len() {
                open[reader] = true;
            }
            n += 1;
        }
    }
}

/// The inputs that have to have an event, and then the others, each in their order.
#[verus_spec(r =>
    ensures
        forall|i: usize| r@.contains(i) == inputs@.contains(i),
)]
fn there_first(inputs: &[usize], optional: &BTreeSet<usize>) -> Vec<usize> {
    let mut there: Vec<usize> = Vec::new();
    let mut absent: Vec<usize> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= inputs@.len(),
            forall|k: int| 0 <= k < n ==> there@.contains(#[trigger] inputs@[k]) || absent@.contains(inputs@[k]),
            forall|k: int| 0 <= k < there@.len() ==> inputs@.contains(#[trigger] there@[k]),
            forall|k: int| 0 <= k < absent@.len() ==> inputs@.contains(#[trigger] absent@[k]),
        decreases inputs@.len() - n,
    ))]
    while n < inputs.len() {
        let input = inputs[n];
        proof_decl! { let ghost (a, b) = (there@, absent@); }
        if optional.contains(&input) {
            absent.push(input);
            proof! { assert(absent@[b.len() as int] == input); }
        } else {
            there.push(input);
            proof! { assert(there@[a.len() as int] == input); }
        }
        proof! {
            assert forall|k: int| 0 <= k < n + 1 implies there@.contains(#[trigger] inputs@[k]) || absent@.contains(inputs@[k]) by {
                if k < n {
                    if a.contains(inputs@[k]) {
                        let m = choose|m: int| 0 <= m < a.len() && a[m] == inputs@[k];
                        assert(there@[m] == inputs@[k]);
                    } else {
                        let m = choose|m: int| 0 <= m < b.len() && b[m] == inputs@[k];
                        assert(absent@[m] == inputs@[k]);
                    }
                }
            }
        }
        n += 1;
    }
    proof_decl! { let ghost (a, b) = (there@, absent@); }
    there.append(&mut absent);
    proof! {
        assert(there@ =~= a + b);
        assert forall|i: usize| there@.contains(i) == inputs@.contains(i) by {
            if a.contains(i) {
                let m = choose|m: int| 0 <= m < a.len() && a[m] == i;
                assert(there@[m] == i);
            }
            if b.contains(i) {
                let m = choose|m: int| 0 <= m < b.len() && b[m] == i;
                assert(there@[a.len() + m] == i);
            }
        }
    }
    there
}

/// Every input.
#[verus_spec(r =>
    ensures
        forall|i: usize| #[trigger] r@.contains(i) <==> i < many,
)]
fn all_below(many: usize) -> Vec<usize> {
    let mut all: Vec<usize> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= many,
            all@.len() == n,
            forall|k: int| 0 <= k < n ==> #[trigger] all@[k] == k,
        decreases many - n,
    ))]
    while n < many {
        all.push(n);
        n += 1;
    }
    proof! {
        assert forall|i: usize| i < many implies #[trigger] all@.contains(i) by {
            assert(all@[i as int] == i);
        }
    }
    all
}

/// The inputs of one list that are in the other, in their order.
#[verus_spec(r =>
    ensures
        forall|i: usize| #[trigger] r@.contains(i) <==> one@.contains(i) && other@.contains(i),
)]
fn in_both(one: &[usize], other: &[usize]) -> Vec<usize> {
    let mut all: Vec<usize> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= one@.len(),
            forall|k: int| 0 <= k < n && other@.contains(#[trigger] one@[k]) ==> all@.contains(one@[k]),
            forall|k: int| 0 <= k < all@.len() ==> one@.contains(#[trigger] all@[k]) && other@.contains(all@[k]),
        decreases one@.len() - n,
    ))]
    while n < one.len() {
        proof_decl! { let ghost was = all@; }
        if is_in(other, one[n]) {
            all.push(one[n]);
            proof! {
                assert(all@[was.len() as int] == one@[n as int]);
                assert forall|k: int| 0 <= k < n + 1 && other@.contains(#[trigger] one@[k]) implies all@.contains(one@[k]) by {
                    if k < n {
                        let m = choose|m: int| 0 <= m < was.len() && was[m] == one@[k];
                        assert(all@[m] == one@[k]);
                    }
                }
            }
        }
        n += 1;
    }
    all
}

/// Whether an input is in a list.
#[verus_spec(r =>
    ensures
        r == all@.contains(input),
)]
fn is_in(all: &[usize], input: usize) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            forall|k: int| 0 <= k < n ==> #[trigger] all@[k] != input,
        decreases all@.len() - n,
    ))]
    while n < all.len() {
        if all[n] == input {
            return true;
        }
        n += 1;
    }
    false
}

/// Whether one of some inputs is in a set.
#[verus_spec(r =>
    requires
        btree_set_inv(set),
    ensures
        r ==> exists|i: usize| #[trigger] all@.contains(i) && set@.contains(i),
)]
fn some_in(all: &[usize], set: &BTreeSet<usize>) -> bool {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>()) by {
            reveal(vstd::laws_cmp::obeys_cmp_ord);
        }
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            btree_set_inv(set),
            vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>(),
        decreases all@.len() - n,
    ))]
    while n < all.len() {
        proof! { broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp; }
        if set.contains(&all[n]) {
            proof! { assert(all@.contains(all@[n as int])); }
            return true;
        }
        n += 1;
    }
    false
}

/// The column of a variable.
#[verus_spec(r =>
    ensures
        r@ == "$ph."@ + name@,
)]
pub(super) fn column_named(name: &str) -> String {
    let mut column = "$ph.".to_owned();
    column.push_str(name);
    column
}

verus! {

/// Whether the inputs that have a variable each have every variable of some names.
pub(super) open spec fn is_narrow(l: Lowering, names: Seq<Text>, name: Text) -> bool {
    l.placeholders.at(name) matches Some(of) && forall|j: int|
        0 <= j < of.inputs@.len() ==> has_each(
            l,
            names,
            names.len() as int,
            #[trigger] of.inputs@[j],
        )
}

/// Whether one of some names is such a variable.
pub(super) open spec fn has_a_narrow_one(l: Lowering, names: Seq<Text>) -> bool {
    exists|k: int| 0 <= k < names.len() && is_narrow(l, names, #[trigger] names[k])
}

} // verus!

/// Whether each of some inputs is among others.
#[verus_spec(r =>
    ensures
        r == forall|j: int| 0 <= j < of@.len() ==> on@.contains(#[trigger] of@[j]),
)]
fn every_in(of: &[usize], on: &[usize]) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            forall|k: int| 0 <= k < j ==> on@.contains(#[trigger] of@[k]),
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= on@.len(),
                j < of@.len(),
                forall|k: int| 0 <= k < i ==> #[trigger] on@[k] != of@[j as int],
            decreases on@.len() - i,
        ))]
        while i < on.len() && on[i] != of[j] {
            i += 1;
        }
        if i == on.len() {
            proof! { assert(!on@.contains(of@[j as int])); }
            return false;
        }
        proof! { assert(on@[i as int] == of@[j as int]); }
        j += 1;
    }
    true
}

/// Every expression of a query, but those of `options`, `setup` and `unselect`,
/// which read no variable.
// unproved(pending #5246): it gives an iterator adapter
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
#[verus_spec(r =>
    ensures
        r == one || r == other,
        r is None ==> one is None && other is None,
)]
fn least<T: Ord>(one: Option<T>, other: Option<T>) -> Option<T> {
    match (one, other) {
        (Some(one), Some(other)) => Some(if other < one { other } else { one }),
        (one, None) => one,
        (None, other) => other,
    }
}
