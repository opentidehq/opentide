//! `setup`: what a rule changes in the entity graph before it reads it.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_yaral::SyntaxNode;
use opentide_yaral::ast::{self, Expr, GraphOperation};

use super::expr::{accessors, chain, unparen};
use super::fields::{self, Source, Step};
use super::query::{Parts, counted};
use super::{Lowering, span};
use crate::form::{Argument, Boxed, Choice, Keys, Plan, Term, Why};
use crate::seal::Connective;
use crate::words::{BoxRows, JoinKind, ListKey, MissingKey};

/// The entity variable an operation is about.
fn variable(of: &SyntaxNode) -> Option<String> {
    of.descendants()
        .filter_map(ast::Variable::cast)
        .find_map(|v| Some(counted(&Expr::Variable(v))?.0))
}

/// The table of `graph_exclude`, and the fields and columns that are equal.
fn exclusion(of: &ast::GraphJoin) -> Option<(String, Vec<(String, String)>)> {
    if of.name()?.text() != "graph_exclude" {
        return None;
    }
    let mut keys = Vec::new();
    let mut tables = Vec::new();
    for part in chain(&of.join()?, Connective::All) {
        let Expr::Comparison(c) = part else {
            return None;
        };
        if c.op()?.text() != "=" || c.nocase_token().is_some() {
            return None;
        }
        let (field, column) = match (unparen(c.left()?), unparen(c.right()?)) {
            (Expr::UdmField(f), Expr::DataTableColumn(t))
            | (Expr::DataTableColumn(t), Expr::UdmField(f)) => (f, t),
            _ => return None,
        };
        let raw = accessors(field.accessors());
        let (root, raw) = fields::root_of(&raw);
        let steps = fields::walk(root, raw).steps;
        if !steps.iter().all(|s| matches!(s, Step::Field { .. })) {
            return None;
        }
        let table = column.table()?.reference_list_token()?;
        tables.push(table.text().trim_start_matches('%').to_owned());
        keys.push((fields::written(&steps), column.column()?.text().to_owned()));
    }
    let table = tables.pop()?;
    tables.iter().all(|t| *t == table).then_some((table, keys))
}

impl Lowering<'_, '_> {
    /// Keeps the operations of `setup` for the entity variables they are about.
    pub(super) fn read_setup(&mut self, parts: &Parts) {
        for section in &parts.setup {
            for operation in section.graph_operations() {
                let input = variable(operation.syntax())
                    .and_then(|name| self.input_named(&name))
                    .filter(|i| {
                        self.inputs
                            .get(*i)
                            .is_some_and(|i| i.source == Source::Graph)
                    });
                match input {
                    Some(input) => {
                        self.session.stage(span(operation.syntax()));
                        self.setup.push((input, operation));
                    }
                    None => self.session.leave_out(
                        span(operation.syntax()),
                        "no event of the query is an entity of the graph this changes",
                    ),
                }
            }
            for statement in section.statements() {
                self.session.leave_out(
                    span(statement.syntax()),
                    "`setup` has operations on the graph alone",
                );
            }
        }
    }

    /// The entity graph as an input reads it, after its operations, and the
    /// columns these need of it.
    pub(super) fn graph(&self, input: usize, mut columns: Vec<String>, at: ByteSpan) -> Plan {
        let mine: Vec<&GraphOperation> = self
            .setup
            .iter()
            .filter(|(of, _)| *of == input)
            .map(|(_, operation)| operation)
            .collect();
        let excluded = |operation: &GraphOperation| match operation {
            GraphOperation::GraphJoin(join) => exclusion(join),
            GraphOperation::GraphAppend(_) => None,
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
            let place = self.session.place(span(operation.syntax()));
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
                let name = match operation {
                    GraphOperation::GraphAppend(_) => "graph_append",
                    GraphOperation::GraphJoin(_) => "graph_override",
                };
                let text = operation.syntax().text().to_string();
                let args = vec![Argument::Of(Term::text(&text).at(place, &[]))];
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
