//! The variables of `events`: which conditions define them, and of which event
//! each is read.
//!
//! Events that share a variable are joined on it, so a variable has one value
//! in a joined row, whichever event it is read of. That holds only for an event
//! that is there: one that `condition` lets be absent has no value. So a
//! variable is read of an event that has to be there, where one has it, and
//! else a condition on it is said of each event that has it.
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
        // Which events may be absent depends on the events that a variable of
        // `condition` is of, and not on which of them it is read of.
        let mut steps = self.steps(&sides, conditions.len());
        self.bind(&sides, &steps);
        self.find_optional(parts);
        if !self.optional.is_empty() {
            steps = self.steps(&sides, conditions.len());
            self.bind(&sides, &steps);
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

    /// Which condition gives which variable to which input, each after those
    /// that it reads.
    ///
    /// One that reads variables alone could be said of each input that has them.
    /// It is said of one that has to be there. Where each may be absent it is
    /// said of all, once no other condition is left.
    // unproved(pending #5246)
    fn steps(&self, sides: &[Side], conditions: usize) -> Vec<Step> {
        let mut held: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        let mut steps = Vec::new();
        let mut done = vec![false; conditions];
        let mut said: BTreeSet<(usize, usize)> = BTreeSet::new();
        let mut last = false;
        loop {
            let mut progress = false;
            for (n, side) in sides.iter().enumerate() {
                if done.get(side.condition).copied().unwrap_or(true) {
                    continue;
                }
                let on = self.known_on(side, &held);
                let Some(&first) = on.first() else {
                    continue;
                };
                let has = held.entry(&side.name).or_default();
                if !side.fields.is_empty() || !self.optional.contains(&first) {
                    if has.contains(&first) {
                        continue;
                    }
                    has.push(first);
                    steps.push(Step {
                        side: n,
                        input: first,
                        gives: true,
                    });
                    if let Some(done) = done.get_mut(side.condition) {
                        *done = true;
                    }
                    progress = true;
                } else if last {
                    for input in on {
                        if !said.insert((side.condition, input)) {
                            continue;
                        }
                        let gives = !has.contains(&input);
                        if gives {
                            has.push(input);
                        }
                        steps.push(Step {
                            side: n,
                            input,
                            gives,
                        });
                        progress = true;
                    }
                }
            }
            if !progress && last {
                return steps;
            }
            last = !progress;
        }
    }

    /// The inputs on which all that a definition reads is known, those that have
    /// to be there first.
    // unproved(pending #5246)
    fn known_on(&self, side: &Side, held: &BTreeMap<&str, Vec<usize>>) -> Vec<usize> {
        let mut on: Option<Vec<usize>> = match side.fields.len() {
            0 => None,
            1 => Some(side.fields.iter().copied().collect()),
            _ => return Vec::new(),
        };
        for name in &side.by {
            let has = held.get(name.as_str()).filter(|has| !has.is_empty());
            match (has, &mut on) {
                (Some(has), Some(on)) => on.retain(|input| has.contains(input)),
                (Some(has), None) => on = Some(has.clone()),
                // An outcome is of no event.
                (None, _) if self.outcomes.contains(name) => {}
                (None, _) => return Vec::new(),
            }
        }
        self.there_first(on.unwrap_or_default())
    }

    /// These inputs, those that have to have an event before the others.
    fn there_first(&self, mut inputs: Vec<usize>) -> Vec<usize> {
        inputs.sort_by_key(|input| self.optional.contains(input));
        inputs
    }

    /// The variables with the inputs that have them.
    // unproved(pending #5246)
    fn bind(&mut self, sides: &[Side], steps: &[Step]) {
        self.placeholders.clear();
        for step in steps {
            let Some(side) = sides.get(step.side) else {
                continue;
            };
            let found = self.placeholders.entry(side.name.clone()).or_default();
            if step.gives {
                found.inputs.push(step.input);
            }
            if side.fields.is_empty() {
                found.of.extend(side.by.iter().cloned());
            }
        }
        let optional = &self.optional;
        for found in self.placeholders.values_mut() {
            found.inputs.sort_by_key(|input| optional.contains(input));
        }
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
        let mut on: Vec<usize> = (0..self.inputs.len()).collect();
        for name in placeholder_names(part) {
            if let Some(found) = self.placeholders.get(&name) {
                on.retain(|input| found.inputs.contains(input));
            }
        }
        self.there_first(on)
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
