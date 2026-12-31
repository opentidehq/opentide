//! Tables: a pipeline as a plan, stage by stage.
//!
//! Verus: pending #5243

use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::convert::as_text;
#[cfg(verus_keep_ghost)]
use super::extended::walks_extend;
#[cfg(verus_keep_ghost)]
use super::narrowed::lemma_narrowed;
#[cfg(verus_keep_ghost)]
use super::projected::walks_project;
#[cfg(verus_keep_ghost)]
use super::renamed::{lemma_refused, lemma_renamed};
#[cfg(verus_keep_ghost)]
use super::sourced::{lemma_pipeline, walks_tabular};
#[cfg(verus_keep_ghost)]
use super::staged::{
    lemma_begun, lemma_eased, lemma_ended, lemma_one_more, lemma_same_rows, lemma_where_stage,
    so_far, walks_stage, walks_stages,
};
use super::tree::{Does, Keeps, Stage, Tabular};
use super::types::{Table, Type};
use super::{Kql, copies};
use crate::form::{Agg, Aggregate, Keys, Term, under};
use crate::words::{BoxRows, OnEmpty};

mod added;
mod chosen;
mod columns;
mod expand;
mod join;
mod narrowed;
mod parse;
mod renamed;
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
    #[verus_spec(r =>
        ensures
            old(self).level < super::MOST_LEVELS ==> walks_tabular(*old(self), *final(self), r, *of),
    )]
    pub(super) fn tabular(&mut self, of: &Tabular) -> Table {
        let table = self.source(&of.source);
        proof_decl! { let ghost (mid, first) = (*self, table); }
        let r = self.stages(&of.stages, table);
        proof! {
            if old(self).level < super::MOST_LEVELS {
                lemma_pipeline(*old(self), mid, first, *self, r, *of);
            }
        }
        r
    }

    /// The stages after a table.
    #[verus_spec(r =>
        ensures
            walks_stages(*old(self), table, *final(self), r, of@),
            final(self).s.large().len() >= old(self).s.large().len(),
    )]
    pub(super) fn stages(&mut self, of: &[Stage], table: Table) -> Table {
        let wanted = copies::wanted(of);
        let mut made = table;
        let mut i = 0;
        proof! { lemma_begun(*self, made, of@, wanted is Some); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                self.s.large().len() >= old(self).s.large().len(),
                so_far(*old(self), table, *self, made, of@, i as nat, wanted is Some),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            if self.is_too_much() {
                proof! {
                    lemma_ended(*old(self), table, *self, made, made, of@, i as nat, wanted is Some);
                }
                return made;
            }
            proof_decl! { let ghost (was, before) = (*self, made); }
            // What was too large for a module stays so, whatever a stage does.
            let large = self.s.take_large();
            proof_decl! { let ghost clean = *self; }
            made = self.one_stage(&of[i], made, &wanted);
            proof_decl! { let ghost done = *self; }
            self.s.again_large(large);
            proof! {
                lemma_one_more(
                    *old(self), table, was, before, clean, done, *self, made, of@, i as nat,
                    wanted is Some,
                );
            }
            i += 1;
        }
        proof_decl! { let ghost last = made; }
        let r = Self::let_go(made, true);
        proof! {
            lemma_ended(*old(self), table, *self, last, r, of@, i as nat, wanted is Some);
        }
        r
    }

    /// A stage, with its place, and what is counted of it.
    #[verus_spec(r =>
        ensures
            wanted is None ==> walks_stage(*old(self), table, *final(self), r, *of),
    )]
    fn one_stage(&mut self, of: &Stage, table: Table, wanted: &copies::Wanted) -> Table {
        let at = self.s.place(of.at);
        proof_decl! { let ghost given = table; }
        let mut table = Self::let_go(table, false);
        table.copies.want(wanted);
        if let Does::As(name, number) = &of.is {
            return self.as_named(of.at, name, *number, table);
        }
        proof_decl! { let ghost (was, before) = (*self, table); }
        let mut made = self.stage(of, table);
        proof_decl! { let ghost (done, bare) = (*self, made); }
        // A function that ends in a `union` leaves one at the end as well.
        if !matches!(of.is, Does::Union(_) | Does::Invoke(_)) {
            made.split.clear();
        }
        let placed = made.plan.at(at, self.s.via());
        proof_decl! { let ghost set = placed; }
        let plan = self.s.eased(placed);
        let r = Table { plan, ..made };
        self.takes_plans();
        proof! {
            if wanted is None {
                lemma_eased(was, given, before, done, bare, set, *self, r, *of);
            }
        }
        r
    }

    /// `as`, after which the next `union` is another.
    // unproved(pending #5243): a name for rows
    #[verus_verify(external_body)]
    fn as_named(&mut self, at: ByteSpan, name: &str, number: Option<usize>, table: Table) -> Table {
        let mut table = self.named_as(at, name, number, table);
        table.split.clear();
        table
    }

    /// A stage.
    #[verus_spec(r =>
        ensures
            walks_stage(*old(self), table, *final(self), r, *of),
    )]
    pub(super) fn stage(&mut self, of: &Stage, table: Table) -> Table {
        proof_decl! { let ghost was = table; }
        let at = of.at;
        match &of.is {
            Does::Where(predicate) => {
                let r = self.filtered(table, predicate.as_ref());
                proof! { lemma_where_stage(*old(self), was, *self, r, *of); }
                r
            }
            Does::Serialize => {
                self.s.leave_out(at, "it changes no row");
                proof! { lemma_same_rows(*old(self), was, *self, *of); }
                table
            }
            Does::Reorder => {
                self.s
                    .leave_out(at, "the order of the columns changes no alert");
                proof! { lemma_same_rows(*old(self), was, *self, *of); }
                table
            }
            Does::Render => {
                self.s.leave_out(at, "it draws the rows and changes none");
                proof! { lemma_same_rows(*old(self), was, *self, *of); }
                table
            }
            Does::Project(items) if chosen::are_own(items) => {
                let r = self.chosen(table, items);
                proof! { assert(walks_project(*old(self), was, *self, r, items@)); }
                r
            }
            Does::Fewer(keep, columns) if narrowed::are_names(columns) => {
                let r = narrowed::narrowed(table, columns, *keep);
                proof! { lemma_narrowed(*self, was, r, columns@, *keep, *of); }
                r
            }
            Does::Rename(pairs) => {
                if renamed::can_rename(&table.columns, pairs) {
                    let r = renamed::renamed(table, pairs);
                    proof! { lemma_renamed(*self, was, r, pairs@, *of); }
                    r
                } else {
                    proof! { lemma_refused(was.columns@, pairs@); }
                    self.other_stage(of, table)
                }
            }
            Does::Extend(items) if added::are_new(items) => {
                let r = self.added(table, items);
                proof! { assert(walks_extend(*old(self), was, *self, r, items@)); }
                r
            }
            _ => self.other_stage(of, table),
        }
    }

    /// Every stage that is not proved yet.
    // unproved(pending #5243): the stages that add, group or join
    #[verus_verify(external_body)]
    fn other_stage(&mut self, of: &Stage, table: Table) -> Table {
        let at = of.at;
        match &of.is {
            Does::Where(_) | Does::Serialize | Does::Reorder | Does::Render => table,
            Does::Extend(items) => self.extended(table, items),
            Does::Project(items) => {
                let (table, items, _) = self.over(table, |kql, row| kql.items(items, row));
                Self::projected(table, items)
            }
            Does::Fewer(keeps, columns) => self.fewer(table, columns, *keeps, at),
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
