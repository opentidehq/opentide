//! `setup`: what a rule changes in the entity graph before it reads it.
//!
//! Only that a query without `setup` changes nothing is proved. Verus: the rest is pending #5246

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Change, Does, Kind, Part, Query, Sign};
use vstd::prelude::*;

use super::Lowering;
use super::expr::conjuncts_of;
use super::fields::{self, Source, Step};
use crate::form::{Argument, Boxed, Choice, Keys, Plan, Term, Why};
use crate::words::{BoxRows, JoinKind, ListKey, MissingKey};

/// The table of `graph_exclude`, and the fields and columns that are equal.
// unproved(pending #5246): no spec says what a `graph_exclude` joins on, and it uses `all`
fn exclusion(join: &Part) -> Option<(String, Vec<(String, String)>)> {
    let mut keys = Vec::new();
    let mut tables = Vec::new();
    for part in conjuncts_of(join) {
        let Kind::Compare(left, Sign::Eq, right, false) = &part.is else {
            return None;
        };
        let ((Kind::Field(field), Kind::Column(table, column))
        | (Kind::Column(table, column), Kind::Field(field))) = (&left.is, &right.is)
        else {
            return None;
        };
        // A field without a variable is no entity's.
        if field.of.is_empty() {
            return None;
        }
        let (root, raw) = fields::root_of(&field.steps);
        let steps = fields::walk(root, raw).steps;
        if !steps.iter().all(|s| matches!(s, Step::Field { .. })) {
            return None;
        }
        tables.push(table.clone());
        keys.push((fields::written(&steps), column.clone()));
    }
    let table = tables.pop()?;
    tables.iter().all(|t| *t == table).then_some((table, keys))
}

#[verus_verify]
impl<'a> Lowering<'a, '_> {
    /// Keeps the operations of `setup` for the entity variables they are about.
    #[verus_spec(
        ensures
            parts.setup@.len() == 0 ==> *final(self) == *old(self),
    )]
    pub(super) fn read_setup(&mut self, parts: &'a Query) {
        if parts.setup.is_empty() {
            return;
        }
        self.keep_setup(parts);
    }

    /// The same where there is a `setup`.
    // unproved(pending #5246): it filters an `Option` by closures and compares `Source`s with `==`
    #[verus_verify(external_body)]
    fn keep_setup(&mut self, parts: &'a Query) {
        for operation in &parts.setup {
            if operation.does == Does::Nothing {
                self.session
                    .leave_out(operation.at, "`setup` has operations on the graph alone");
                continue;
            }
            let input = operation
                .variable
                .as_ref()
                .and_then(|name| self.input_named(name))
                .filter(|i| {
                    self.inputs
                        .get(*i)
                        .is_some_and(|i| i.source == Source::Graph)
                });
            match input {
                Some(input) => {
                    self.session.stage(operation.at);
                    self.setup.push((input, operation));
                }
                None => self.session.leave_out(
                    operation.at,
                    "no event of the query is an entity of the graph this changes",
                ),
            }
        }
    }
}

impl Lowering<'_, '_> {
    /// The entity graph as an input reads it, after its operations, and the
    /// columns these need of it.
    // unproved(pending #5246): it sorts and dedups the table's columns by iterator adapters
    pub(super) fn graph(&self, input: usize, mut columns: Vec<String>, at: ByteSpan) -> Plan {
        let mine: Vec<&Change> = self
            .setup
            .iter()
            .filter(|(of, _)| *of == input)
            .map(|(_, operation)| *operation)
            .collect();
        let excluded = |operation: &Change| match &operation.does {
            Does::Exclude(Some(join)) => exclusion(join),
            Does::Exclude(None) | Does::Override | Does::Append | Does::Nothing => None,
        };
        for operation in &mine {
            for (field, _) in excluded(operation).into_iter().flat_map(|(_, keys)| keys) {
                if !columns.contains(&field) {
                    columns.push(field);
                }
            }
        }
        let mut plan = Plan::reference("graph", columns).at(at, &[]);
        for operation in mine {
            let place = self.session.place(operation.at);
            plan = if let Some((table, keys)) = excluded(operation) {
                let mut names: Vec<String> = keys.iter().map(|(_, c)| c.clone()).collect();
                names.sort();
                names.dedup();
                let table = Plan::reference(&table, names).at(place, &[]);
                let on = keys
                    .iter()
                    .map(|(field, column)| {
                        let side = |name: &str| Term::field(name, None).at(place, &[]);
                        (side(field), side(column))
                    })
                    .collect();
                // One address of an entity in the table is a match.
                let on = Keys::By(
                    on,
                    Choice::of(MissingKey::Alone),
                    Some(Choice::of(ListKey::Each)),
                );
                Plan::join(JoinKind::Anti, plan, table, on)
            } else {
                // A `graph_exclude` that is not read is named as an override is.
                let name = if operation.does == Does::Append {
                    "graph_append"
                } else {
                    "graph_override"
                };
                let text = self.session.written(operation.at);
                let args = vec![Argument::Of(Term::text(text).at(place, &[]))];
                Plan::boxed(
                    Boxed::new(name, Why::Unsupported, args),
                    vec![plan],
                    BoxRows::Any,
                )
            }
            .at(place, &[]);
        }
        plan
    }
}
