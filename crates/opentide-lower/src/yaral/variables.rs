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
//! the event has it not, and is a test where it has.
//!
//! Verus: pending #5246

use std::collections::{BTreeMap, BTreeSet};

use opentide_yaral::reading::{Kind, Part, Query, Sign};

use super::expr::is_literal;
use super::query::{Events, bare_variable, placeholder_names, variables_of};
use super::{Ctx, Lowering};

/// A condition read as the definition of a variable: `$name = other`.
struct Side<'p> {
    /// The place of the condition in the list.
    condition: usize,
    name: String,
    other: &'p Part,
    /// The variables that `other` reads.
    by: Vec<String>,
    /// The inputs whose fields `other` reads.
    fields: BTreeSet<usize>,
}

/// What a condition that defines a variable is on one input.
struct Step {
    side: usize,
    input: usize,
    /// Whether it gives the variable there. Else the input has the variable
    /// already, and this is a test of it.
    gives: bool,
}

impl Lowering<'_, '_> {
    /// Binds the variables of `events`, `$x = $e.field`, and finds the events
    /// that may be absent, which the conditions are read by. Which conditions
    /// were definitions.
    // unproved(pending #5246)
    pub(super) fn definitions(
        &mut self,
        parts: &Query,
        conditions: &[&Part],
        out: &mut Events,
    ) -> Vec<bool> {
        let sides = self.sides(conditions);
        let steps = self.steps(&sides);
        for step in steps.iter().filter(|step| step.gives) {
            if let Some(side) = sides.get(step.side) {
                let found = self.placeholders.entry(side.name.clone()).or_default();
                found.inputs.push(step.input);
            }
        }
        self.find_optional(parts);
        let optional = &self.optional;
        for found in self.placeholders.values_mut() {
            found.inputs.sort_by_key(|input| optional.contains(input));
        }
        let mut used = vec![false; conditions.len()];
        for step in &steps {
            let Some(side) = sides.get(step.side) else {
                continue;
            };
            let Some(condition) = conditions.get(side.condition) else {
                continue;
            };
            if let Some(used) = used.get_mut(side.condition) {
                *used = true;
            }
            if step.gives {
                self.define(side, step.input, condition, out);
            } else {
                let test = self.truth(condition, Ctx::Below(step.input), 0);
                if let Some(filters) = out.filters.get_mut(step.input) {
                    filters.push(test);
                }
            }
        }
        used
    }

    /// What each condition may define, by what: read once, as a chain of
    /// definitions written backwards takes a turn for each.
    // unproved(pending #5246)
    fn sides<'p>(&self, conditions: &[&'p Part]) -> Vec<Side<'p>> {
        let mut sides = Vec::new();
        for (condition, part) in conditions.iter().enumerate() {
            let Kind::Compare(left, Sign::Eq, right, false) = &part.is else {
                continue;
            };
            for (side, other) in [(left, right), (right, left)] {
                let Some(name) = bare_variable(side) else {
                    continue;
                };
                let by = placeholder_names(other);
                if self.is_event_variable(&name)
                    || self.outcomes.contains(&name)
                    || is_literal(other)
                    || by.contains(&name)
                {
                    continue;
                }
                let fields = self.fields_of(other);
                sides.push(Side {
                    condition,
                    name,
                    other,
                    by,
                    fields,
                });
            }
        }
        sides
    }

    /// Which condition gives which variable to which input, or tests it there,
    /// each after those that it reads.
    // unproved(pending #5246)
    fn steps(&self, sides: &[Side]) -> Vec<Step> {
        let mut readers: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        // The sides to look at, on which input: again once it has a variable
        // that the side reads.
        let mut open: BTreeSet<(usize, usize)> = BTreeSet::new();
        for (n, side) in sides.iter().enumerate() {
            for name in &side.by {
                readers.entry(name).or_default().push(n);
            }
            open.extend(side.fields.iter().map(|input| (n, *input)));
        }
        let mut held: BTreeSet<(&str, usize)> = BTreeSet::new();
        let mut said: BTreeSet<(usize, usize)> = BTreeSet::new();
        let mut steps = Vec::new();
        while let Some((n, input)) = open.pop_first() {
            let Some(side) = sides.get(n) else {
                continue;
            };
            // An outcome is of no event.
            let known = side.fields.iter().all(|of| *of == input)
                && side.by.iter().all(|name| {
                    held.contains(&(name.as_str(), input)) || self.outcomes.contains(name)
                });
            if !known || !said.insert((side.condition, input)) {
                continue;
            }
            let gives = held.insert((&side.name, input));
            steps.push(Step {
                side: n,
                input,
                gives,
            });
            if gives {
                let readers = readers.get(side.name.as_str()).into_iter().flatten();
                open.extend(readers.map(|reader| (*reader, input)));
            }
        }
        steps
    }

    /// The column of an input that has the variable a condition defines.
    // unproved(pending #5246)
    fn define(&mut self, side: &Side, input: usize, condition: &Part, out: &mut Events) {
        let other = side.other;
        let made = !matches!(other.is, Kind::Field(_)) && bare_variable(other).is_none();
        let zero = match &other.is {
            Kind::Field(_) => self.locate(other).map(|(_, p)| p.zero),
            _ => bare_variable(other)
                .and_then(|x| self.placeholders.get(&x))
                .and_then(|p| p.zero.clone()),
        };
        let typed = self.typed(other);
        let value = self.value(other, Ctx::Below(input), 0);
        if let Some(bound) = out.bound.get_mut(input) {
            bound.push((format!("$ph.{}", side.name), value, condition.at));
        }
        let found = self.placeholders.entry(side.name.clone()).or_default();
        found.made |= made;
        found.typed.get_or_insert(typed);
        if found.zero.is_none() {
            found.zero = zero;
        }
    }

    /// The inputs whose fields or columns a part reads itself.
    // unproved(pending #5246)
    pub(super) fn fields_of(&self, part: &Part) -> BTreeSet<usize> {
        let mut found = Vec::new();
        variables_of(part, &mut found);
        found
            .iter()
            .filter_map(|(name, _)| self.input_named(name))
            .collect()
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

    /// The inputs an expression reads: those of its fields, and one that has
    /// each variable.
    // unproved(pending #5246)
    pub(super) fn reads_of(&self, part: &Part) -> BTreeSet<usize> {
        let mut reads = self.fields_of(part);
        let names = placeholder_names(part);
        let mut found = names
            .iter()
            .filter_map(|name| self.placeholders.get(name))
            .peekable();
        if reads.is_empty() && found.peek().is_some() {
            reads.extend(self.having_all(part).first());
        }
        for found in found {
            if !found.inputs.iter().any(|input| reads.contains(input)) {
                reads.extend(found.inputs.first());
            }
        }
        reads
    }

    /// The inputs that a condition which reads no field is said of: one that has
    /// to be there, or else each that it can be said of.
    // unproved(pending #5246)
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
