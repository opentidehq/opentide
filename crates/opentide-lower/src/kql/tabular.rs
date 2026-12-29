//! Tables: a pipeline as a plan, stage by stage.
//!
//! Verus: pending #5243

use std::rc::Rc;

use vstd::prelude::*;

use super::convert::as_text;
#[cfg(verus_keep_ghost)]
use super::frame::{walks_stages, walks_tabular};
use super::tree::{Does, Keeps, Stage, Tabular};
use super::types::{Table, Type};
use super::{Kql, copies};
use crate::form::{Agg, Aggregate, Keys, Term, under};
use crate::words::{BoxRows, OnEmpty};

mod columns;
mod expand;
mod join;
mod parse;
mod sources;
mod summarize;
mod union;

/// Why a sort is not in a module.
const NO_ORDER: &str = "the order of the rows changes no alert, and nothing after it reads it";

/// A column an item of a list gives: its name, its value, its type, and whether
/// it is only a column of the input under its own name.
pub(super) struct Item {
    pub(super) name: String,
    pub(super) term: Term,
    pub(super) ty: Type,
    pub(super) plain: bool,
}

/// The column of a `search` that says which table a row is of.
pub(super) const TABLE: &str = "$table";

/// The column of the row that a term is, if it is one.
pub(super) fn field_of(term: &Term) -> Option<&str> {
    let of = term.draft();
    under(of, "field")
        .filter(|_| under(of, "of").is_none())
        .and_then(as_text)
}

/// Whether a term is a column of the row, by this name.
pub(super) fn reads(term: &Term, name: &str) -> bool {
    field_of(term) == Some(name)
}

#[verus_verify]
impl Kql<'_> {
    /// A pipeline.
    // TEMPORARY(kql-whole): proved by K8
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            walks_tabular(*old(self), *final(self), *of, r),
        decreases *of, 1nat,
    )]
    pub(super) fn tabular(&mut self, of: &Tabular) -> Table {
        let table = self.source(&of.source);
        self.stages(&of.stages, table)
    }

    /// The stages after a table.
    // TEMPORARY(kql-whole): proved by K8
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            walks_stages(*old(self), *final(self), of@, table, r),
    )]
    pub(super) fn stages(&mut self, of: &[Stage], mut table: Table) -> Table {
        let wanted = Rc::new(copies::wanted(of));
        for stage in of {
            if self.is_too_much() {
                return table;
            }
            let at = self.s.place(stage.at);
            table = Self::let_go(table, false);
            table.copies.want(&wanted);
            if let Does::As(name, number) = &stage.is {
                table = self.named_as(stage.at, name, *number, table);
                table.split.clear();
                continue;
            }
            table = self.stage(stage, table);
            // A function that ends in a `union` leaves one at the end as well.
            if !matches!(stage.is, Does::Union(_) | Does::Invoke(_)) {
                table.split.clear();
            }
            table.plan = table.plan.at(at, self.s.via());
            table.plan = self.s.eased(table.plan);
            self.takes_plans();
        }
        Self::let_go(table, true)
    }
}

impl Kql<'_> {
    pub(super) fn stage(&mut self, of: &Stage, table: Table) -> Table {
        let at = of.at;
        match &of.is {
            Does::Where(predicate) => self.filtered(table, predicate.as_ref()),
            Does::Extend(items) => self.extended(table, items),
            Does::Serialize => {
                self.s.leave_out(at, "it changes no row");
                table
            }
            Does::Project(items) => {
                let (table, items, _) = self.over(table, |kql, row| kql.items(items, row));
                Self::projected(table, items)
            }
            Does::Fewer(keeps, columns) => self.fewer(table, columns, *keeps, at),
            Does::Reorder => {
                self.s
                    .leave_out(at, "the order of the columns changes no alert");
                table
            }
            Does::Rename(pairs) => self.renamed(table, pairs, at),
            Does::Count(name) => {
                let table = Self::unordered(table);
                let plan = table.plan.group(
                    Keys::None,
                    vec![Aggregate::new(name, Agg::Rows)],
                    OnEmpty::Row,
                );
                Table::new(plan, vec![(name.clone(), Type::Long)], false)
            }
            Does::Distinct(all, items) => self.distinct(table, *all, items, at),
            Does::Take(word, count) => {
                // Which rows a sample takes, no order says.
                let table = if word == "sample" {
                    Self::unordered(table)
                } else {
                    table
                };
                self.first(table, count.as_ref(), word, at)
            }
            Does::Top(count, by) => {
                let table = self.sorted(table, by.as_slice());
                let table = self.first(table, count.as_ref(), "top", at);
                if self.ordered {
                    table
                } else {
                    Self::without_order(table)
                }
            }
            Does::Sort(by) => {
                if !self.ordered {
                    self.s.leave_out(at, NO_ORDER);
                    return table;
                }
                self.sorted(table, by)
            }
            Does::SampleDistinct(count, column) => {
                self.sample_distinct(table, count.as_ref(), column.as_ref(), at)
            }
            Does::Render => {
                self.s.leave_out(at, "it draws the rows and changes none");
                table
            }
            Does::As(name, number) => self.named_as(at, name, *number, table),
            Does::Union(union) => self.union(union, Some(table), at),
            Does::Summarize(aggs, keys) => self.summarized(table, aggs, keys, at),
            Does::Join(join) => self.joined(table, join, at),
            Does::Expand(lists) => self.expanded_rows(table, lists, at),
            Does::Apply(lists, stages, names) => self.applied(table, lists, stages, names, at),
            Does::Parse(parse) => self.parsed(table, parse, at),
            Does::ParseKv(given) => {
                let names: Vec<String> = given.iter().map(|(n, _)| n.clone()).collect();
                let mut table = self.unlowered("parse-kv", at, table, BoxRows::Each);
                table.plan = table.plan.sets(names);
                for (name, ty) in given {
                    table.set(name, *ty);
                }
                self.never_missing(table)
            }
            Does::Search(exact, predicate) => match predicate {
                Some(predicate) => self.searched(table, predicate, *exact),
                None => table,
            },
            Does::Invoke(call) => self.invoked(table, call, at),
            Does::Unread(name, keeps) => {
                let rows = match keeps {
                    Keeps::Each => BoxRows::Each,
                    Keeps::Any => BoxRows::Any,
                };
                self.unlowered(name, at, table, rows)
            }
        }
    }
}
