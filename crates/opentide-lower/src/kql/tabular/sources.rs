//! Tables' sources: a name, a call, `print`, `datatable`, `range`, `externaldata`, `search`, and what a
//! `let` of a table or a function stands for.
//!
//! Verus: pending #5243

use std::collections::BTreeSet;

use vstd::prelude::*;

use super::printed::print_names;
use super::{Item, SEARCHED};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument as BoxArgument, Boxed, Constant, Plan, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::kql::calling_tables::{
    is_own_table, lemma_called_source, lemma_full_inside, lemma_no_room, lemma_too_much,
    lemma_unfit,
};
use crate::kql::convert::{converted, one_row, suffixed, text_of, unset, whole_of};
#[cfg(verus_keep_ghost)]
use crate::kql::datatable::{
    cells_of, is_written, lemma_a_cell_more, lemma_all_full, lemma_no_cells, lemma_no_more_apart,
    lemma_one_more_apart, lemma_one_more_cell, lemma_place_next, lemma_written_any, place,
};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{goes_on, known, reads_alike};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::joined::texts_among;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::rows::has_column;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::{
    Kept, all_kept, clock_name, named_apart, part_columns, texts_kept, with_suffixed,
    workspace_columns,
};
#[cfg(verus_keep_ghost)]
use crate::kql::printed::is_printed;
#[cfg(verus_keep_ghost)]
use crate::kql::ranged::{
    are_points, is_points_table, is_values, lemma_a_point, lemma_one_more_point,
    lemma_points_boxed, lemma_points_written,
};
use crate::kql::scalar::Row;
#[cfg(verus_keep_ghost)]
use crate::kql::sourced::{
    at_hand, catalog_lists, catalog_says, first_kept, hand, hunts, is_again, is_made_of, knows,
    lemma_begins, lemma_hand_kept, lemma_let_table, lemma_not_covered, lemma_one_text,
    lemma_own_column, lemma_own_first, lemma_own_named, lemma_read_again, lemma_reads_events,
    lemma_source_placed, lemma_table_named, lemma_text_or_empty, lemma_workspace, names_of_query,
    reads_events, reads_kept, reads_made, sets_kept, spelled_of, walks_let_table, walks_source,
    walks_tabular,
};
#[cfg(verus_keep_ghost)]
use crate::kql::staged::{is_typed, numbers_on, typed_split};
use crate::kql::tree::{
    Argument, Body, Call, Expr, Gives, Name, Of, Primary, Says, Search, Source, Stands, Tabular,
};
use crate::kql::types::{Columns, Table, Type};
#[cfg(verus_keep_ghost)]
use crate::kql::united::{lemma_union_source, puts_texts};
use crate::kql::{Held, Kql, Made, tree};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, worth};
use crate::words::BoxRows;
use opentide_core::ByteSpan;
use opentide_kql::{CatalogRef, Dialect, catalog};
#[cfg(verus_keep_ghost)]
use opentide_semantics::{env::Scope, meaning::World, value::Value};

/// Whether columns have a name each, and each another, and so many values fill whole rows:
/// Kusto refuses any other `datatable`.
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no contract for `is_multiple_of`"
)]
#[verus_spec(r =>
    ensures
        r == (columns@.len() > 0 && values as int % columns@.len() as int == 0 && named_apart(columns@)),
)]
fn are_full(columns: &[(String, Type)], values: usize) -> bool {
    if columns.is_empty() || values % columns.len() != 0 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            named_apart(columns@.take(i as int)),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let name = columns[i].0.as_str();
        if name.is_empty() || has_among(columns, i, name) {
            proof! { lemma_no_more_apart(columns@, i as int); }
            return false;
        }
        proof! { lemma_one_more_apart(columns@, i as int); }
        i += 1;
    }
    proof! { assert(columns@.take(i as int) =~= columns@); }
    true
}

/// The names of some columns, and the columns themselves for the table.
#[verus_spec(r =>
    ensures
        r.0@.len() == columns@.len(),
        forall|i: int| 0 <= i < r.0@.len() ==> (#[trigger] r.0@[i])@ == columns@[i].0@,
        known(r.1@) == known(columns@),
)]
fn names_of(columns: &[(String, Type)]) -> (Vec<String>, Columns) {
    let mut names: Vec<String> = Vec::with_capacity(columns.len());
    let mut all: Columns = Vec::with_capacity(columns.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i == names@.len() == all@.len() <= columns@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] names@[j])@ == columns@[j].0@,
            forall|j: int| 0 <= j < i ==> (#[trigger] all@[j]).0@ == columns@[j].0@ && all@[j].1 == columns@[j].1,
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        names.push(columns[i].0.clone());
        all.push((columns[i].0.clone(), columns[i].1));
        i += 1;
    }
    proof! { assert(known(all@) =~= known(columns@)); }
    (names, all)
}

/// A text column, `""` where a row has none.
#[verus_spec(r =>
    ensures
        reads_kept(r, Kept { name: column@, of: column@, is_text: true }),
)]
fn text_or_empty(column: &str) -> Term {
    let (value, other) = (Term::field(column, None), Term::text(""));
    proof_decl! { let ghost (a, b) = (value, other); }
    let args = vec![value, other];
    proof! { assert(args@ =~= seq![a, b]); }
    let r = Term::call("coalesce", args);
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::empty());
        assert forall|w: World, at: Scope| #[trigger] worth(w, b, at, Value::Str(Seq::empty())) by {
            lemma_text_worth(w, b, at, Seq::empty());
        }
        lemma_text_or_empty(r, a, b, column@);
    }
    r
}

/// A column of the event's row under another name.
#[verus_spec(r =>
    ensures
        reads_kept(r, Kept { name: of@, of: of@, is_text: false }),
)]
fn own_column(of: &str) -> Term {
    let r = Term::field(of, None);
    proof! { lemma_own_column(r, of@); }
    r
}

/// Whether some columns have this name.
#[verus_spec(r =>
    ensures
        r == has_column(known(columns@), name@),
)]
fn has(columns: &[(String, Type)], name: &str) -> bool {
    proof! { assert(known(columns@).take(columns@.len() as int) =~= known(columns@)); }
    has_among(columns, columns.len(), name)
}

/// Whether one of the first `n` columns has this name.
#[verus_spec(r =>
    requires
        n <= columns@.len(),
    ensures
        r == has_column(known(columns@).take(n as int), name@),
)]
fn has_among(columns: &[(String, Type)], n: usize, name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n <= columns@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] columns@[k]).0@ != name@,
        decreases n - i,
    ))]
    while i < n {
        if columns[i].0.as_str() == name {
            proof! { assert(known(columns@).take(n as int)[i as int].0 == name@); }
            return true;
        }
        i += 1;
    }
    proof! {
        let first = known(columns@).take(n as int);
        assert forall|k: int| 0 <= k < first.len() implies (#[trigger] first[k]).0 != name@ by {
            assert(columns@[k].0@ != name@);
        }
    }
    false
}

/// Puts a column at the end.
#[verus_spec(
    ensures
        known(final(columns)@) == known(old(columns)@).push((name@, ty)),
)]
fn push_column(columns: &mut Columns, name: &str, ty: Type) {
    columns.push((name.to_owned(), ty));
    proof! { assert(known(columns@) =~= known(old(columns)@).push((name@, ty))); }
}

/// The columns of a table that the catalogue knows all of, the first of each name. None of a
/// name of several tables, of a parser, and of a table whose own columns a workspace adds to.
// unproved(library): the catalogue's data
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(columns) => catalog_says(*catalog, table@) == Some(known(columns@)),
            None => catalog_says(*catalog, table@) is None,
        },
)]
pub(in crate::kql) fn columns_known(catalog: &CatalogRef, table: &str) -> Option<Columns> {
    if catalog.asim_parser(table).is_some() {
        return None;
    }
    all_columns(catalog, table)
}

/// The columns of a table, or of a parser, that the catalogue knows all of.
fn all_columns(catalog: &CatalogRef, table: &str) -> Option<Columns> {
    if table.contains('*') || table.ends_with("_CL") {
        return None;
    }
    let columns = columns_listed(catalog, table);
    (!columns.is_empty()).then_some(columns)
}

/// The columns that the catalogue has for a table, the first of each name.
fn columns_listed(catalog: &CatalogRef, table: &str) -> Columns {
    let mut columns: Columns = Vec::new();
    for c in catalog.columns_for_table(table) {
        if !columns.iter().any(|(n, _)| *n == c.name.to_string()) {
            let ty = c.type_name.as_deref().map_or(Type::Unknown, Type::named);
            columns.push((c.name.to_string(), ty));
        }
    }
    columns
}

/// The name that a source is and its columns, where it stands for nothing of the query and
/// the catalogue knows all its columns.
#[verus_spec(r =>
    ensures
        match r {
            Some((name, columns)) => of.is == Primary::Named(*name) && name.stands is Nothing
                && catalog_says(*catalog, name.text@) == Some(known(columns@)),
            None => match of.is {
                Primary::Named(n) => n.stands is Nothing ==> catalog_says(*catalog, n.text@) is None,
                _ => true,
            },
        },
)]
fn known_table<'t>(catalog: &CatalogRef, of: &'t Source) -> Option<(&'t Name, Columns)> {
    match &of.is {
        Primary::Named(name) => match name.stands {
            Stands::Nothing => match columns_known(catalog, &name.text) {
                Some(columns) => Some((name, columns)),
                None => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// The columns that the catalogue has for one table that it does not know all of.
// unproved(library): the catalogue's data
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(columns) => catalog_lists(*catalog, table@) == Some(known(columns@)),
            None => catalog_lists(*catalog, table@) is None,
        },
)]
pub(in crate::kql) fn columns_partly(catalog: &CatalogRef, table: &str) -> Option<Columns> {
    if table.contains('*')
        || catalog.asim_parser(table).is_some()
        || all_columns(catalog, table).is_some()
    {
        return None;
    }
    Some(columns_listed(catalog, table))
}

/// The same of a source: its name, where it stands for nothing of the query, and the columns
/// that the catalogue has for it.
#[verus_spec(r =>
    ensures
        match r {
            Some((name, columns)) => of.is == Primary::Named(*name) && name.stands is Nothing
                && catalog_lists(*catalog, name.text@) == Some(known(columns@)),
            None => match of.is {
                Primary::Named(n) => n.stands is Nothing ==> catalog_lists(*catalog, n.text@) is None,
                _ => true,
            },
        },
)]
fn part_table<'t>(catalog: &CatalogRef, of: &'t Source) -> Option<(&'t Name, Columns)> {
    match &of.is {
        Primary::Named(name) => match name.stands {
            Stands::Nothing => match columns_partly(catalog, &name.text) {
                Some(columns) => Some((name, columns)),
                None => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// What a module says it read of the context: the columns of a table.
// unproved(no-promise): it is for a person
#[verus_verify(external_body)]
fn columns_read(table: &str) -> String {
    format!("columns::{table}")
}

/// Whether the tables are those of advanced hunting, where some have their time as
/// `Timestamp`.
// unproved(library): the catalogue's data
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == hunts(*catalog),
)]
fn is_hunting(catalog: &CatalogRef) -> bool {
    catalog.profile == Dialect::Defender
}

/// What the plan of a `let` is called.
// unproved(no-promise): which name a plan has is for a person; that no other has it is proved
#[verus_verify(external_body)]
fn let_name(name: &str) -> String {
    format!("let::{name}")
}

/// What the plan of a `materialize` is called.
// unproved(no-promise): which name a plan has is for a person; that no other has it is proved
#[verus_verify(external_body)]
fn once_name(number: usize) -> String {
    format!("materialize::{number}")
}

/// The same columns again.
#[verus_spec(r =>
    ensures
        known(r@) == known(columns@),
)]
fn copied(columns: &[(String, Type)]) -> Columns {
    let mut out: Columns = Vec::with_capacity(columns.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            known(out@) =~= known(columns@).take(i as int),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof_decl! { let ghost was = out@; }
        out.push((columns[i].0.clone(), columns[i].1));
        proof! {
            assert(known(out@) =~= known(was).push(known(columns@)[i as int]));
        }
        i += 1;
    }
    proof! { assert(known(out@) =~= known(columns@)); }
    out
}

/// The names that a table keeps for a `union`, once more.
#[verus_spec(r =>
    ensures
        typed_split(r@) == typed_split(of@),
)]
fn copied_split(of: &[(String, String)]) -> Vec<(String, String)> {
    let mut copy: Vec<(String, String)> = Vec::with_capacity(of.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            copy@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] copy@[k]).0@ == of@[k].0@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        copy.push((of[i].0.clone(), of[i].1.clone()));
        i += 1;
    }
    proof! {
        if typed_split(of@) {
            assert forall|k: int| 0 <= k < copy@.len() implies is_typed(
                (#[trigger] copy@[k]).0@,
            ) by {
                assert(is_typed(of@[k].0@));
            }
        }
        if typed_split(copy@) {
            assert forall|k: int| 0 <= k < of@.len() implies is_typed((#[trigger] of@[k]).0@) by {
                assert(is_typed(copy@[k].0@));
            }
        }
    }
    copy
}

/// What a `let` of a table became.
#[verus_spec(r =>
    ensures
        is_made_of(r, plan@, *table),
)]
fn made_of_table(plan: String, table: &Table) -> Made {
    let order = if table.order.is_empty() {
        Vec::new()
    } else {
        table.order.clone()
    };
    let split = copied_split(&table.split);
    Made {
        plan,
        columns: copied(&table.columns),
        open: table.open,
        order,
        split,
        copies: table.copies.again(),
    }
}

/// Whether a name is one that the query writes.
// unproved(library): a set of the standard library
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == names_of_query(*names).contains(name@),
)]
pub(super) fn writes(names: &BTreeSet<String>, name: &str) -> bool {
    names.contains(name)
}

/// The same names, in a set of their own.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        names_of_query(r) == names_of_query(*names),
)]
pub(super) fn same_names(names: &BTreeSet<String>) -> BTreeSet<String> {
    names.clone()
}

/// Whether a name of the query is this one, or this one with a number after it.
// unproved(library): a set of the standard library
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == exists|name: Seq<char>| #[trigger]
            names_of_query(*names).contains(name) && numbers_on(of@, name),
)]
pub(super) fn any_numbers_on(names: &BTreeSet<String>, of: &str) -> bool {
    names.iter().any(|name| is_numbered(of, name))
}

/// Whether a name is another one, or that one with a number after it.
// unproved(library): the texts of the standard library
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == numbers_on(of@, name@),
)]
fn is_numbered(of: &str, name: &str) -> bool {
    name.strip_prefix(of)
        .is_some_and(|rest| rest.bytes().all(|one| one.is_ascii_digit()))
}

/// The names of a set, one after the other.
// unproved(library): a set of the standard library
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@.map_values(|n: &String| n@) == spelled_of(*names),
)]
fn spelled(names: &BTreeSet<String>) -> Vec<&String> {
    names.iter().collect()
}

#[verus_verify]
impl Kql<'_> {
    /// A table, or what stands for one, in its place.
    #[verus_spec(r =>
        ensures
            walks_source(*old(self), *final(self), r, *of),
        decreases *of, 4nat,
    )]
    pub(super) fn source(&mut self, of: &Source) -> Table {
        if self.level >= crate::kql::MOST_LEVELS {
            self.s.too_large(of.at);
            return self.no_table("a table this deep", of.at);
        }
        let level = self.level;
        self.level = level + 1;
        proof_decl! { let ghost deeper = *self; }
        let place = self.s.place(of.at);
        let table = self.primary(of);
        proof_decl! { let ghost (done, bare) = (*self, table); }
        let plan = table.plan.at(place, self.s.via());
        self.level = level;
        let r = Table { plan, ..table };
        proof! { lemma_source_placed(*old(self), deeper, done, bare, *self, r, *of); }
        r
    }

    /// What a pipeline begins with, or a leg of a `union`.
    #[verus_spec(r =>
        ensures
            walks_source(*old(self), *final(self), r, *of),
        decreases *of, 3nat,
    )]
    pub(super) fn primary(&mut self, of: &Source) -> Table {
        if let Some((name, columns)) = known_table(&self.catalog, of) {
            proof_decl! { let ghost given = columns@; }
            let r = self.events_known(&name.text, columns);
            proof! {
                assert forall|q: Asked| #[trigger] knows(*self, q) implies workspace_columns(q, name.text@) == Some(known(given)) by {
                    assert((q.catalog)(name.text@) == catalog_says(*self.catalog, name.text@));
                }
            }
            proof! { lemma_workspace(*old(self), *self, r, *of, name.text@, given); }
            return r;
        }
        if let Some((name, listed)) = part_table(&self.catalog, of) {
            proof_decl! { let ghost given = known(listed@); }
            let r = self.events_partly(&name.text, &name.text, listed);
            proof! {
                assert forall|q: Asked| #[trigger] knows(*old(self), q) implies workspace_columns(q, name.text@) == Some(known(r.columns@)) by {
                    assert((q.catalog)(name.text@) == catalog_says(*old(self).catalog, name.text@));
                    assert((q.listed)(name.text@) == catalog_lists(*old(self).catalog, name.text@));
                }
                lemma_workspace(*old(self), *self, r, *of, name.text@, r.columns@);
            }
            return r;
        }
        match &of.is {
            Primary::Print(items) => {
                if let Some(names) = print_names(items) {
                    let r = self.one_printed(items, names);
                    proof! { assert(is_printed(*of, items@)); }
                    return r;
                }
            }
            Primary::Named(name) => {
                if let Some(r) = self.table_of_let(name) {
                    proof! { lemma_begins(*old(self), *self, r, *of); }
                    return r;
                }
            }
            Primary::Of(inner) => {
                let r = self.tabular(inner);
                proof! { lemma_begins(*old(self), *self, r, *of); }
                return r;
            }
            Primary::Once(inner) => {
                let r = self.made_once(inner, of.at);
                proof! { lemma_begins(*old(self), *self, r, *of); }
                return r;
            }
            // Of any other, Kusto refuses the table.
            Primary::Written(columns, values) if are_full(columns, values.len()) => {
                return self.written(columns, values);
            }
            Primary::Points(name, from, to, step) => {
                return self.points(of, name, from, to, step);
            }
            Primary::Union(union) => {
                let r = self.union(union, None, of.at);
                proof! { lemma_union_source(*old(self), *self, r, *of); }
                return r;
            }
            Primary::Call(_) => {
                if let Some(r) = self.called_source(of) {
                    return r;
                }
            }
            _ => {}
        }
        proof! { lemma_not_covered(*self, *of); }
        self.other_primary(of)
    }

    /// `datatable (…) […]`, its values in turn, so many to a row.
    #[verus_spec(r =>
        requires
            columns@.len() > 0,
            values@.len() % columns@.len() == 0,
        ensures
            forall|of: Source| is_written(of, columns@, values@) ==> #[trigger] walks_source(*old(self), *final(self), r, of),
        decreases values@, 1nat,
    )]
    fn written(&mut self, columns: &[(String, Type)], values: &[Expr]) -> Table {
        let mut row = Row::nothing();
        proof_decl! { let ghost none = row; }
        let made = self.values(values, &mut row);
        proof_decl! { let ghost all = made@; }
        let rows = self.cells(columns, made);
        let (names, all_columns) = names_of(columns);
        proof_decl! { let ghost (named, cells) = (names@, rows@); }
        let r = Table::new(Plan::values(names, rows), all_columns, false).sourced();
        proof! { lemma_written_any(*old(self), *self, none, row, r, named, columns@, values@, all, cells); }
        r
    }

    /// The rows of some values, each converted to its column's type.
    #[verus_spec(r =>
        requires
            columns@.len() > 0,
            made@.len() % columns@.len() == 0,
            forall|i: int| 0 <= i < made@.len() ==> plainly((#[trigger] made@[i]).0.formal()),
        ensures
            r@.len() == made@.len() / columns@.len(),
            cells_of(*self, columns@, made@, r@, Seq::empty()),
    )]
    fn cells(&self, columns: &[(String, Type)], made: Vec<(Term, Type)>) -> Vec<Vec<Term>> {
        let width = columns.len();
        let mut rows: Vec<Vec<Term>> = Vec::with_capacity(made.len() / width);
        let mut row: Vec<Term> = Vec::with_capacity(width);
        proof_decl! { let ghost all = made@; }
        proof! { lemma_no_cells(*self, columns@, all); assert(rows@ =~= Seq::empty() && row@ =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == all,
                width == columns@.len() > 0,
                row@.len() < width,
                place(rows@.len() as int, row@.len() as int, width as int) == iter.index(),
                forall|i: int| 0 <= i < all.len() ==> plainly((#[trigger] all[i]).0.formal()),
                cells_of(*self, columns@, all, rows@, row@),
        ))]
        for (term, from) in made {
            proof_decl! { let ghost (i, was, before) = (place(rows@.len() as int, row@.len() as int, width as int), row@, rows@); }
            let cell = converted(self.s.followed(), term, from, columns[row.len()].1);
            row.push(cell);
            proof! {
                lemma_a_cell_more(*self, columns@, all, before, was, cell);
                lemma_place_next(before.len() as int, was.len() as int, width as int);
            }
            if row.len() == width {
                proof! { lemma_one_more_cell(*self, columns@, all, before, row@, row); }
                rows.push(row);
                row = Vec::with_capacity(width);
                proof! { assert(row@ =~= Seq::empty()); }
            }
        }
        proof! {
            lemma_all_full(rows@.len() as int, row@.len() as int, width as int, all.len() as int);
            assert(row@ =~= Seq::empty());
        }
        rows
    }

    /// A call of a function of the query's own whose body is a table, as a
    /// pipeline begins with it; as [`Self::table_function`] has it, but that
    /// what the parameters were given ends with the call.
    #[verus_spec(r =>
        ensures
            match r {
                Some(r) => walks_source(*old(self), *final(self), r, *of),
                None => *final(self) == *old(self)
                    && (of.is matches Primary::Call(e) ==> !is_own_table(*e)),
            },
        decreases *of, 2nat,
    )]
    fn called_source(&mut self, of: &Source) -> Option<Table> {
        let Primary::Call(e) = &of.is else {
            return None;
        };
        let Says::Call(call) = &e.says else {
            return None;
        };
        let Stands::Let(one) = &call.stands else {
            return None;
        };
        let Of::Function(function) = &one.of else {
            return None;
        };
        let Body::Table(body) = &function.body else {
            return None;
        };
        proof_decl! { let ghost k = *self; }
        let name = call.name.as_str();
        if self.is_too_much() {
            let r = self.too_many(name, call.at, Vec::new());
            proof! { lemma_too_much(k, *self, r, *of); }
            return Some(r);
        }
        let held = self.given.len();
        let marked = self.s.marks();
        let row = Row::nothing();
        let fits = self.entered(one.at, function, call, None, &row);
        if !fits {
            let r = self.too_many(name, call.at, Vec::new());
            proof! { lemma_unfit(k, row, *self, *self, r, *of, **e, *call); }
            return Some(r);
        }
        proof_decl! { let ghost inner = *self; }
        if !self.may_expand() {
            self.s.too_large(call.at);
            let r = self.too_many(name, call.at, Vec::new());
            proof! { lemma_no_room(k, row, inner, *self, r, *of, **e, *call); }
            return Some(r);
        }
        if self.is_too_much() || self.s.marks() != marked {
            // A part of an argument had no room: nothing is known of the parameters.
            self.given.truncate(held);
            let r = self.too_many(name, call.at, Vec::new());
            proof! { lemma_full_inside(k, row, inner, *self, r, *of, **e, *call); }
            return Some(r);
        }
        self.enter(name, call.at);
        proof_decl! { let ghost begun = *self; }
        let mut table = self.tabular(body);
        proof_decl! { let ghost (done, bare) = (*self, table); }
        if function.is_view {
            // To Kusto, a view's `union` is not one with the `union` around it.
            table.split.clear();
        }
        self.s.leave();
        proof_decl! { let ghost left = *self; }
        self.takes_all_of(table.plan.draft());
        proof_decl! { let ghost taken = *self; }
        self.given.truncate(held);
        proof! {
            assert(hand(left) == hand(done));
            assert forall|u: Asked| at_hand(hand(done), u) implies #[trigger] at_hand(hand(*self), u) by {
                assert(at_hand(hand(taken), u));
                assert(hand(*self) == hand(taken));
            }
            lemma_called_source(k, row, inner, begun, done, *self, bare, table, *of, **e, *call, *body);
        }
        Some(table)
    }

    /// The table that a name stands for, where it is a `let` of one.
    #[verus_spec(r =>
        ensures
            match r {
                Some(r) => name.stands matches Stands::Let(one) && one.of matches Of::Table(value)
                    && walks_let_table(*old(self), *final(self), r, *one, value),
                None => *final(self) == *old(self)
                    && (name.stands matches Stands::Let(one) ==> !(one.of is Table)),
            },
        decreases *name, 8nat,
    )]
    fn table_of_let(&mut self, name: &Name) -> Option<Table> {
        match &name.stands {
            Stands::Let(one) => match &one.of {
                Of::Table(value) => Some(self.made_table(one, value, name.at)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The table of a `let`: made at its first use, and read by its name after.
    #[verus_spec(r =>
        ensures
            walks_let_table(*old(self), *final(self), r, *one, *value),
        decreases *value, 7nat,
    )]
    fn made_table(&mut self, one: &tree::Let, value: &Tabular, at: ByteSpan) -> Table {
        self.uses(one.at);
        if let Some(table) = self.made_already(one) {
            proof! { lemma_read_again(*old(self), *self, table, *one, *value); }
            return table;
        }
        if !self.may_expand() {
            self.s.too_large(at);
            return self.too_many(&one.name, at, Vec::new());
        }
        // What it stands for is in no expansion but those its `let` is in.
        let kept = self.s.step_out(self.depth(one));
        proof_decl! { let ghost begun = *self; }
        let mut table = self.tabular(value);
        proof_decl! { let ghost (mid, first) = (*self, table); }
        self.s.step_in(kept);
        let name = self.free_name(let_name(&one.name), at);
        table.plan = self.s.plan(&name, table.plan, false);
        proof! {
            lemma_hand_kept(mid, *self);
            lemma_table_named(begun, mid, first, *self, table, name@, *value);
        }
        proof_decl! { let ghost done = *self; }
        self.keep_made(one, name, &table);
        proof! {
            lemma_let_table(
                *old(self), begun, mid, first, done, *self, table, name@, *one, *value,
                self.made@.last(),
            );
        }
        table
    }

    /// `materialize`: its pipeline by a name, made once however many read it.
    #[verus_spec(r =>
        ensures
            walks_tabular(*old(self), *final(self), r, *of),
        decreases *of, 6nat,
    )]
    fn made_once(&mut self, of: &Tabular, at: ByteSpan) -> Table {
        let mut table = self.tabular(of);
        proof_decl! { let ghost (mid, first) = (*self, table); }
        let number = self.number();
        let name = self.free_name(once_name(number), at);
        table.plan = self.s.plan(&name, table.plan, true);
        table.split.clear();
        proof! {
            lemma_hand_kept(mid, *self);
            lemma_table_named(*old(self), mid, first, *self, table, name@, *of);
        }
        table
    }

    /// The table of a `let` that was made before, by the name of its plan.
    #[verus_spec(r =>
        ensures
            r matches Some(r) ==> is_again(self.made@, *one, r),
    )]
    fn made_already(&self, one: &tree::Let) -> Option<Table> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.made@.len(),
            decreases self.made@.len() - i,
        ))]
        while i < self.made.len() {
            let (at, made) = &self.made[i];
            if *at == one.at.start {
                let mut table =
                    Table::new(Plan::named(&made.plan), copied(&made.columns), made.open);
                if !made.order.is_empty() {
                    let order = made.order.clone();
                    table.order = order;
                }
                if !made.split.is_empty() {
                    table.split = copied_split(&made.split);
                }
                table.copies = made.copies.again();
                proof! {
                    let one_made = self.made@[i as int];
                    assert(one_made.0 == one.at.start);
                    assert(refers(table.plan.formal(), one_made.1.plan@));
                    assert(is_made_of(one_made.1, one_made.1.plan@, table));
                    assert(reads_made(one_made.1, table));
                }
                return Some(table);
            }
            i += 1;
        }
        None
    }

    /// The table of a `let` is kept for the places that read it after this one.
    #[verus_spec(
        ensures
            *final(self) == (Kql { made: final(self).made, ..*old(self) }),
            final(self).made@.len() == old(self).made@.len() + 1,
            final(self).made@ == old(self).made@.push(final(self).made@.last()),
            final(self).made@.last().0 == one.at.start,
            is_made_of(final(self).made@.last().1, plan@, *table),
    )]
    fn keep_made(&mut self, one: &tree::Let, plan: String, table: &Table) {
        self.made.push((one.at.start, made_of_table(plan, table)));
    }

    /// The events of a table whose columns the catalogue knows.
    #[verus_spec(r =>
        ensures
            r.columns == columns,
            !r.open,
            r.order@.len() == 0,
            r.split@.len() == 0,
            r.split@.len() == 0,
            r.copies.keeps_none(),
            forall|q: Asked| #[trigger] knows(*self, q) ==> reads_events(
                r.plan.formal(),
                name@,
                all_kept(q, known(columns@)),
            ),
    )]
    fn events_known(&self, name: &str, columns: Columns) -> Table {
        // The columns every table has are the module's own.
        let clock = if is_hunting(&self.catalog) && has(&columns, "Timestamp") {
            "Timestamp"
        } else {
            "TimeGenerated"
        };
        let mut set: Vec<(String, Term)> = Vec::new();
        if writes(&self.names, clock) && has(&columns, clock) {
            set.push((clock.to_owned(), own_column("$time")));
        }
        if writes(&self.names, "Type") && has(&columns, "Type") {
            set.push(("Type".to_owned(), own_column("$source")));
        }
        proof_decl! { let ghost first = set@; }
        proof! { lemma_own_first(*self, known(columns@), clock@, set@); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                forall|q: Asked| #[trigger] knows(*self, q) ==> sets_kept(
                    set@,
                    first_kept(q, known(columns@)) + texts_kept(q, known(columns@), i as nat),
                ),
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            let column = &columns[i];
            proof_decl! { let ghost before = set@; }
            if column.1.is(Type::Str)
                && column.0.as_str() != "Type"
                && writes(&self.names, &column.0)
            {
                set.push((column.0.clone(), text_or_empty(&column.0)));
            }
            proof! {
                assert(known(columns@)[i as int] == (column.0@, column.1));
                if set@ != before {
                    assert(set@.drop_last() =~= before);
                }
                lemma_one_text(*self, known(columns@), i as nat, before, set@);
            }
            i += 1;
        }
        let names = vec![name.to_owned()];
        proof! { assert(names@.map_values(|n: String| n@) =~= seq![name@]); }
        let plan = Plan::source(names.as_slice());
        proof_decl! { let ghost (source, all) = (plan, set@); }
        let plan = if set.is_empty() { plan } else { plan.map(set) };
        proof! { lemma_reads_events(*self, plan, source, name@, known(columns@), all); }
        Table::new(plan, columns, false).sourced()
    }

    /// The events of a table of which the catalogue knows some columns, or none.
    #[verus_spec(r =>
        ensures
            goes_on(*old(self), *final(self)),
            r.open,
            r.order@.len() == 0,
            r.split@.len() == 0,
            r.copies.keeps_none(),
            forall|q: Asked| #[trigger] knows(*old(self), q) ==> {
                &&& known(r.columns@) == part_columns(q, known(listed@))
                &&& reads_events(r.plan.formal(), name@, all_kept(q, known(r.columns@)))
            },
    )]
    fn events_partly(&mut self, name: &str, table: &str, listed: Columns) -> Table {
        let columns = self.columns_named(listed);
        let r = self.events_known(name, columns);
        self.s.used(columns_read(table));
        Table { open: true, ..r }
    }

    /// The columns of such a table: those that the catalogue has, those that every table has,
    /// and each that the query reads with its type at its end.
    #[verus_spec(r =>
        ensures
            forall|q: Asked| #[trigger] knows(*self, q) ==> known(r@) == part_columns(q, known(listed@)),
    )]
    fn columns_named(&self, listed: Columns) -> Columns {
        let clock = if is_hunting(&self.catalog) && has(&listed, "Timestamp") {
            "Timestamp"
        } else {
            "TimeGenerated"
        };
        let mut columns = listed;
        if writes(&self.names, clock) && !has(&columns, clock) {
            push_column(&mut columns, clock, Type::Time);
        }
        if writes(&self.names, "Type") && !has(&columns, "Type") {
            push_column(&mut columns, "Type", Type::Str);
        }
        proof! { lemma_own_named(*self, known(listed@), clock@, known(columns@)); }
        // The names differ from each other, so each is looked for only among the
        // columns from before them, not among all that they add.
        let (names, before) = (spelled(&self.told), columns.len());
        proof_decl! { let ghost (all, own) = (names@.map_values(|n: &String| n@), known(columns@)); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                before == own.len() <= columns@.len(),
                all == names@.map_values(|n: &String| n@),
                known(columns@).take(before as int) == own,
                known(columns@) == with_suffixed(all, own, i as nat),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            let name = names[i].as_str();
            proof! { assert(all[i as int] == name@); }
            let ty = suffixed(name);
            if !matches!(ty, Type::Unknown) && !has_among(&columns, before, name) {
                proof_decl! { let ghost was = known(columns@); }
                push_column(&mut columns, name, ty);
                proof! { assert(was.push((name@, ty)).take(before as int) =~= was.take(before as int)); }
            }
            i += 1;
        }
        columns
    }
}

#[verus_verify]
impl Kql<'_> {
    /// The same table, each text the query names being `""` where there is none.
    #[verus_spec(r =>
        ensures
            r == (Table { plan: r.plan, ..table }),
            puts_texts(
                *self.names,
                table.plan.formal(),
                known(table.columns@),
                r.plan.formal(),
            ),
    )]
    pub(super) fn never_missing(&self, table: Table) -> Table {
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= table.columns@.len(),
                sets_kept(
                    set@,
                    texts_among(names_of_query(*self.names), known(table.columns@), i as nat),
                ),
            decreases table.columns@.len() - i,
        ))]
        while i < table.columns.len() {
            let column = &table.columns[i];
            proof_decl! { let ghost before = set@; }
            if column.1.is(Type::Str) && writes(&self.names, &column.0) {
                set.push((column.0.clone(), text_or_empty(&column.0)));
            }
            proof! {
                assert(known(table.columns@)[i as int] == (column.0@, column.1));
                if set@ != before {
                    assert(set@.drop_last() =~= before);
                    assert forall|k: int| 0 <= k < before.len() implies set@[k] == #[trigger] before[k] by {
                        assert(set@.drop_last()[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        if set.is_empty() {
            table
        } else {
            let plan = table.plan.map(set);
            Table { plan, ..table }
        }
    }

    /// Every other table that a pipeline begins with.
    // unproved(pending #5243): tables of calls, `print`, `search`
    #[verus_verify(external_body)]
    fn other_primary(&mut self, of: &Source) -> Table {
        eprintln!("UNCOV source {} ::: {}", match &of.is { Primary::Named(n)=>format!("named {}",n.text),Primary::Elsewhere(..)=>"elsewhere".to_owned(),Primary::Of(_)=>"of".to_owned(),Primary::Once(_)=>"once".to_owned(),Primary::Print(_)=>"print".to_owned(),_=>"other".to_owned()}, of.at.start);
        let at = of.at;
        match &of.is {
            Primary::Named(name) => self.table_named(&name.text, name.at, &name.stands),
            Primary::Elsewhere(name, table) => self.events(name, table),
            Primary::Of(inner) => self.tabular(inner),
            Primary::Once(inner) => self.made_once(inner, at),
            Primary::Print(items) => self.printed(items),
            Primary::PrintsSeveral => {
                let one = Table::new(one_row(), Vec::new(), false).sourced();
                self.unlowered("print", at, one, BoxRows::Any)
            }
            Primary::Union(union) => self.union(union, None, at),
            // `primary` takes those of full rows; `datatable () []` is one too, of none.
            Primary::Written(columns, values) if columns.is_empty() && values.is_empty() => {
                Table::new(Plan::values(Vec::new(), Vec::new()), Vec::new(), false).sourced()
            }
            Primary::Written(..) => self.no_table("datatable", at),
            Primary::External(columns, files) => self.external(columns, files, at),
            Primary::Points(name, from, to, step) => self.points(of, name, from, to, step),
            Primary::Call(of) | Primary::Qualified(of) => match of.call() {
                Some(call) => self.table_call(call),
                None => self.no_table("a call", of.at),
            },
            Primary::Search(search) => self.search(search, at),
            Primary::Value(value) => self.value_table(value),
            Primary::Unread(name) => self.no_table(name, at),
        }
    }

    /// What a name stands for, where too much is made already.
    #[verus_spec(
        ensures
            final(self).s == old(self).s,
            final(self).work >= old(self).work,
            reads_alike(*old(self), *final(self)),
    )]
    fn too_many(&mut self, name: &str, at: ByteSpan, inputs: Vec<Plan>) -> Table {
        // It is a function or a `let` of the query, or no name of one.
        let mut of = self.called(at);
        let mut definitions = self.definitions(name, usize::MAX);
        of.append(&mut definitions);
        let of = Boxed::new(name, Why::Unsupported, of);
        let plan = Plan::boxed(of, inputs, BoxRows::Any).at(self.s.place(at), self.s.via());
        Self::nowhere(plan)
    }

    /// A table nobody can make of the query's text.
    #[verus_spec(
        ensures
            final(self).s == old(self).s,
            final(self).work >= old(self).work,
    )]
    pub(super) fn no_table(&mut self, name: &str, at: ByteSpan) -> Table {
        let of = Boxed::new(name, Why::Unsupported, self.whole_text(at));
        let plan = Plan::boxed(of, Vec::new(), BoxRows::Any).at(self.s.place(at), self.s.via());
        Self::nowhere(plan)
    }
}

impl Kql<'_> {
    /// `print`: one row, of its items.
    fn printed(&mut self, of: &[tree::Item]) -> Table {
        let one = Table::new(one_row(), Vec::new(), false).sourced();
        let mut items = Vec::new();
        for (n, item) in of.iter().enumerate() {
            let mut row = Row::nothing();
            let default = format!("print_{n}");
            items.push(match &item.gives {
                Gives::Named(name, value) => self.assignment(name, value.as_ref(), &mut row),
                Gives::Unnamed(of) => {
                    let (term, ty) = self.term(of, &mut row);
                    Item {
                        name: default,
                        term,
                        ty,
                        plain: false,
                    }
                }
                Gives::Several(..) => self.whole_item(item.at, &default),
            });
        }
        Self::projected(one, items)
    }

    /// `externaldata`: a table by the name of its file.
    fn external(&mut self, columns: &[(String, Type)], files: &[Expr], at: ByteSpan) -> Table {
        let name = match files {
            [] => Some("externaldata".to_owned()),
            [file] => {
                let (term, _) = self.term(file, &mut Row::nothing());
                text_of(&term).filter(|n| !n.is_empty()).map(str::to_owned)
            }
            _ => None,
        };
        let Some(name) = name else {
            // A reference has the name of one file.
            return self.no_table("externaldata", at);
        };
        let names = columns.iter().map(|(n, _)| n.clone()).collect();
        let table = Table::new(Plan::reference(&name, names), columns.to_vec(), false);
        self.never_missing(table.sourced())
    }

    /// A value, or the name of a table in parentheses, where a table stands.
    fn value_table(&mut self, value: &Expr) -> Table {
        if let Some(table) = self.table_of(value) {
            return table;
        }
        let (term, ty) = self.term(value, &mut Row::nothing());
        let one = Table::new(one_row(), Vec::new(), false).sourced();
        let name = "print_0".to_owned();
        Self::projected(
            one,
            vec![Item {
                name,
                term,
                ty,
                plain: false,
            }],
        )
    }

    /// `search` and `find` at the beginning of a pipeline.
    pub(super) fn search(&mut self, of: &Search, at: ByteSpan) -> Table {
        let operator = if of.finds { "find" } else { "search" };
        let asks = of.asks.as_ref().map(|asks| (asks, of.exact));
        let found = self.searched_tables(&of.tables, operator, asks, at);
        let tag = || of.tag.clone().unwrap_or_else(|| "source_".to_owned());
        let found = if of.finds {
            found.with_column(&tag(), Term::field(SEARCHED, None), Type::Str)
        } else {
            Self::table_named_first(found, Term::field(SEARCHED, None))
        };
        let Some(columns) = of.gives.as_ref().filter(|columns| !columns.is_empty()) else {
            return found;
        };
        let mut columns = columns.clone();
        if of.finds {
            columns.insert(0, (tag(), Type::Str));
        }
        let items = columns
            .into_iter()
            .map(|(name, ty)| {
                let from = found.find(&name).unwrap_or(Type::Unknown);
                let term = Term::field(&name, None);
                if ty == Type::Unknown || ty == from {
                    return Item {
                        name,
                        term,
                        ty: from,
                        plain: true,
                    };
                }
                let term = self.converted(term, from, ty);
                Item {
                    name,
                    term,
                    ty,
                    plain: false,
                }
            })
            .collect();
        Self::projected(found, items)
    }

    /// An expression as a table, where it is one.
    pub(in crate::kql) fn table_of(&mut self, of: &Expr) -> Option<Table> {
        match &of.says {
            Says::Name(name) => {
                let value = match &name.stands {
                    Stands::Given(number) => matches!(self.held(*number), Some(Held::Value(..))),
                    Stands::Let(one) => match one.of {
                        Of::Value(_) => !self.is_table(&name.text, &name.stands),
                        Of::Unset(_) => true,
                        Of::Table(_) | Of::Function(_) => false,
                    },
                    Stands::Nothing => false,
                };
                (!value).then(|| self.table_named(&name.text, name.at, &name.stands))
            }
            Says::Call(call) | Says::Not(call) if self.gives_table(call) => {
                Some(self.table_call(call))
            }
            _ => None,
        }
    }

    /// Whether a name stands for a table.
    pub(in crate::kql) fn is_table(&self, name: &str, stands: &Stands) -> bool {
        self.kinds(|kinds| kinds.is_table(name, stands))
    }

    pub(super) fn gives_table(&self, call: &Call) -> bool {
        self.kinds(|kinds| kinds.gives_table(&call.name, &call.stands))
    }

    /// Whether what stands where a table does may give one, where it is a call.
    pub(in crate::kql) fn may_be_table(&self, of: &Expr) -> bool {
        of.call()
            .is_none_or(|call| self.kinds(|kinds| kinds.may_be_table(&call.name, &call.stands)))
    }

    /// The table a name stands for: a `let`, or a table of the workspace.
    pub(in crate::kql) fn table_named(
        &mut self,
        name: &str,
        at: ByteSpan,
        stands: &Stands,
    ) -> Table {
        match stands {
            Stands::Given(number) => match self.held(*number) {
                Some(Held::Rows(plan, columns, open, order, copies)) => Table {
                    order: order.clone(),
                    copies: copies.again(),
                    ..Table::new(plan.again(), columns.clone(), *open)
                },
                Some(Held::Value(term, _)) => {
                    let term = term.again();
                    Self::not_a_table(name, term)
                }
                // An `as` whose rows are not made: its stage is a box, or an
                // argument written after this one is made first.
                None => self.no_table(name, at),
            },
            Stands::Let(one) => match &one.of {
                Of::Table(value) => self.made_table(one, value, at),
                Of::Value(value) => {
                    self.uses(one.at);
                    if !self.may_expand() {
                        self.s.too_large(at);
                        return self.too_many(&one.name, at, Vec::new());
                    }
                    self.enter(&format!("let::{name}"), at);
                    let table = match self.table_of(value) {
                        Some(table) => table,
                        None => self.no_table(name, value.outer),
                    };
                    self.s.leave();
                    table
                }
                Of::Function(_) => {
                    let call = Call::bare(name, at, stands);
                    self.table_function(name, at, &call, None)
                }
                Of::Unset(_) => Self::not_a_table(name, unset(&one.name)),
            },
            Stands::Nothing => self.of_workspace(name),
        }
    }

    /// A value where a table stands.
    fn not_a_table(name: &str, value: Term) -> Table {
        let of = Boxed::new(name, Why::Unsupported, vec![BoxArgument::Of(value)]);
        Self::nowhere(Plan::boxed(of, Vec::new(), BoxRows::Any))
    }

    /// A name that the query gives to nothing.
    fn of_workspace(&mut self, name: &str) -> Table {
        if self.catalog.asim_parser(name).is_some() {
            return self.parser(name, Vec::new());
        }
        self.events(name, name)
    }

    /// The events of a table: `name` as the query writes it, `table` its own.
    pub(super) fn events(&mut self, name: &str, table: &str) -> Table {
        if let Some(columns) = all_columns(&self.catalog, table) {
            return self.events_known(name, columns);
        }
        if table.contains('*') {
            return Table {
                open: true,
                ..self.events_known(name, self.columns_named(Vec::new()))
            };
        }
        let listed = columns_listed(&self.catalog, table);
        self.events_partly(name, table, listed)
    }

    /// The rows of an ASIM parser, a function of the workspace: nobody's text
    /// defines it here, but its columns are its schema's.
    pub(super) fn parser(&mut self, name: &str, args: Vec<BoxArgument>) -> Table {
        let columns: Columns = catalog::asim()
            .schema_of(name)
            .map(|(_, schema)| {
                schema
                    .columns
                    .iter()
                    .map(|c| (c.name.clone(), Type::named(&c.type_name)))
                    .collect()
            })
            .unwrap_or_default();
        let plan = Plan::boxed(
            Boxed::new(name, Why::Unresolved, args),
            Vec::new(),
            BoxRows::Any,
        );
        self.s.used(format!("function::{name}"));
        self.never_missing(Table::new(plan, columns, true).sourced())
    }

    /// A call that gives a table.
    fn table_call(&mut self, of: &Call) -> Table {
        let at = of.at;
        let name = of.name.as_str();
        if of.stands.function().is_some() {
            return self.table_function(name, at, of, None);
        }
        let mut given = Vec::new();
        for arg in &of.args {
            match arg {
                Argument::Named(named, value, _) => {
                    if let Some(value) = value {
                        let (term, _) = self.term(value, &mut Row::nothing());
                        given.push(BoxArgument::Named(named.clone(), term));
                    }
                }
                Argument::Of(value) => {
                    let (term, _) = self.term(value, &mut Row::nothing());
                    given.push(BoxArgument::Of(term));
                }
                other => {
                    given.extend(self.whole_text(other.at()));
                }
            }
        }
        let first = match given.first() {
            Some(BoxArgument::Of(term)) => text_of(term).map(str::to_owned),
            _ => None,
        };
        match (name, first) {
            ("table", Some(table)) => self.table_named(&table, at, of.reach.find(&stored(&table))),
            ("_GetWatchlist", Some(alias)) => {
                // Its columns are the tenant's: any name here that is nothing else.
                let columns: Vec<String> = self
                    .names
                    .iter()
                    .filter(|n| {
                        self.catalog.function(n).is_none()
                            && self.catalog.table(n).is_none()
                            && !self.bound.contains(*n)
                            && !matches!(n.as_str(), "_GetWatchlist" | "kind" | "SearchKey")
                    })
                    .cloned()
                    .chain(["SearchKey".to_owned()])
                    .collect();
                self.s.used(format!("columns::watchlist::{alias}"));
                Table::new(
                    Plan::reference(&format!("watchlist::{alias}"), columns),
                    Vec::new(),
                    true,
                )
                .sourced()
            }
            _ if self.catalog.asim_parser(name).is_some() => self.parser(name, given),
            _ => {
                let why = if self.catalog.function(name).is_some() {
                    Why::Unsupported
                } else {
                    self.s.used(format!("function::{name}"));
                    Why::Unresolved
                };
                let plan = Plan::boxed(Boxed::new(name, why, given), Vec::new(), BoxRows::Any)
                    .at(self.s.place(at), self.s.via());
                Self::nowhere(plan)
            }
        }
    }

    /// A function the query defines, as a table. With `piped`, the table before
    /// `invoke` is its first argument.
    pub(super) fn table_function(
        &mut self,
        name: &str,
        at: ByteSpan,
        call: &Call,
        piped: Option<Table>,
    ) -> Table {
        let before: Vec<Plan> = piped.iter().map(|t| t.plan.again()).collect();
        let Some((one, function)) = call.stands.function() else {
            return self.too_many(name, at, before);
        };
        if self.is_too_much() || !self.entered(one.at, function, call, piped, &Row::nothing()) {
            return self.too_many(name, at, before);
        }
        if !self.may_expand() {
            self.s.too_large(at);
            return self.too_many(name, at, before);
        }
        self.enter(name, at);
        let mut table = match &function.body {
            Body::Table(body) => self.tabular(body),
            Body::Value(body) => match self.table_of(body) {
                Some(table) => table,
                None => self.too_many(name, at, before),
            },
            Body::Nothing => self.too_many(name, at, before),
        };
        if function.is_view {
            // To Kusto, a view's `union` is not one with the `union` around it.
            table.split.clear();
        }
        self.s.leave();
        self.takes_all_of(table.plan.draft());
        table
    }
}

/// Whether the points from `a` to `b` by `by` are few enough to write out.
#[verus_spec(r =>
    requires
        by > 0,
    ensures
        b - a < 10_000 * by ==> r,
)]
fn are_few(a: i64, b: i64, by: i64) -> bool {
    if b < a {
        return true;
    }
    let far = b.checked_sub(a).unwrap_or(i64::MAX);
    #[expect(clippy::cast_sign_loss, reason = "both are above 0")]
    let (d, c) = (far as u64, by as u64);
    proof! {
        if b - a < 10_000 * by {
            assert(d / c < 10_000) by (nonlinear_arith)
                requires d < 10_000 * c, c > 0;
        }
    }
    d / c < 10_000
}

/// The table of the points from `a` to `b` by `by`, each a constant.
#[verus_spec(r =>
    requires
        by > 0,
    ensures
        is_points_table(r, name@, ty, a as int, b as int, by as int),
)]
fn written_points(name: &str, ty: Type, a: i64, b: i64, by: i64) -> Table {
    let mut rows: Vec<Vec<Term>> = Vec::new();
    let mut at = a;
    proof! { assert(0 * by == 0) by (nonlinear_arith); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            by > 0,
            are_points(rows@, a as int, by as int),
            rows@.len() > 0 ==> a + (rows@.len() - 1) * by <= b,
        invariant_except_break
            at == a + rows@.len() * by,
        ensures
            b + by <= i64::MAX ==> a + rows@.len() * by > b,
        decreases i64::MAX - at,
    ))]
    while at <= b {
        proof_decl! { let ghost (was, n) = (rows@, rows@.len() as int); }
        let point = Term::constant(Constant::Int(at));
        proof! { lemma_a_point(point, at); }
        rows.push(vec![point]);
        proof! {
            assert(rows@.drop_last() =~= was);
            lemma_one_more_point(was, rows@, a as int, by as int);
            assert((n + 1) * by == n * by + by) by (nonlinear_arith);
        }
        match at.checked_add(by) {
            Some(next) => at = next,
            None => break,
        }
    }
    let names = vec![name.to_owned()];
    let columns = vec![(name.to_owned(), ty)];
    proof! { assert(known(columns@) =~= seq![(name@, ty)]); }
    proof_decl! { let ghost (named, made) = (names@, rows@); }
    let r = Table::new(Plan::values(names, rows), columns, false);
    proof! {
        assert(named[0]@ == name@);
        assert(is_values(r.plan.formal(), named, made));
    }
    r
}

#[verus_verify]
impl Kql<'_> {
    /// `range x from a to b step c`, its points written out where they are few.
    #[verus_spec(r =>
        requires
            of.is matches Primary::Points(n, x, y, z) && n@ == name@ && *x == *from && *y == *to
                && *z == *step,
        ensures
            walks_source(*old(self), *final(self), r, *of),
        decreases *of, 1nat,
    )]
    fn points(&mut self, of: &Source, name: &str, from: &Expr, to: &Expr, step: &Expr) -> Table {
        let mut row = Row::nothing();
        proof_decl! { let ghost (k0, r0) = (*self, row); }
        let first = self.term(from, &mut row);
        proof_decl! { let ghost (k1, r1) = (*self, row); }
        let last = self.term(to, &mut row);
        proof_decl! { let ghost (k2, r2) = (*self, row); }
        let by = self.term(step, &mut row);
        proof_decl! {
            let ghost (k3, r3) = (*self, row);
            let ghost made = (first, last, by);
        }
        let ty = first.1;
        let ends = (whole_of(&first.0), whole_of(&last.0), whole_of(&by.0));
        match ends {
            (Some(a), Some(b), Some(c)) if c > 0 && are_few(a, b, c) => {
                let r = written_points(name, ty, a, b, c);
                proof! {
                    lemma_points_written(k0, k1, k2, k3, r0, r1, r2, r3, r, *of, made, a, b, c);
                }
                return r;
            }
            _ => {}
        }
        let table = self.boxed_points(name, [first, last, by], ty, of.at);
        proof! { lemma_points_boxed(k0, k1, k2, k3, r0, r1, r2, r3, table, *of, made); }
        table
    }

    /// A `range` that is not written out.
    // unproved(pending #5243): claims nothing, and `lemma_points_boxed` proves that no
    // `range` that is covered comes here while there is room
    #[verus_verify(external_body)]
    fn boxed_points(&self, name: &str, of: [(Term, Type); 3], ty: Type, at: ByteSpan) -> Table {
        let args = of.into_iter().map(|(t, _)| BoxArgument::Of(t)).collect();
        let plan = Plan::boxed(
            Boxed::new("range", Why::Unsupported, args),
            Vec::new(),
            BoxRows::Any,
        )
        .sets(vec![name.to_owned()])
        .at(self.s.place(at), self.s.via());
        Table::new(plan, vec![(name.to_owned(), ty)], false)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::{columns_known, columns_partly, columns_read, is_hunting, spelled, writes};
    use crate::kql::types::Type;
    use crate::kql::{Catalog, Dialect};

    #[test]
    fn the_catalogue_says_the_columns_of_a_table_it_knows_all_of() {
        let sentinel = Catalog::for_workspace(Dialect::Sentinel, "");
        let columns = columns_known(&sentinel, "SigninLogs").unwrap();
        let of = |name: &str| columns.iter().find(|(n, _)| n == name).map(|(_, ty)| *ty);
        assert_eq!(of("TimeGenerated"), Some(Type::Time));
        assert_eq!(of("UserPrincipalName"), Some(Type::Str));
        assert_eq!(of("Nothing"), None);
        let names: BTreeSet<&String> = columns.iter().map(|(n, _)| n).collect();
        assert_eq!(names.len(), columns.len(), "each name once");
        for table in ["*", "Signin*", "Mine_CL", "Nowhere", "", "_Im_Dns", "imDns"] {
            assert!(columns_known(&sentinel, table).is_none(), "{table}");
        }
    }

    #[test]
    fn of_a_table_it_does_not_know_in_full_the_catalogue_says_what_it_has() {
        let sentinel = Catalog::for_workspace(Dialect::Sentinel, "");
        for table in ["Mine_CL", "Nowhere", ""] {
            assert_eq!(
                columns_partly(&sentinel, table),
                Some(Vec::new()),
                "{table}"
            );
        }
        // One it knows all of, several, and a parser.
        for table in ["SigninLogs", "*", "Signin*", "_Im_Dns", "imDns"] {
            assert!(columns_partly(&sentinel, table).is_none(), "{table}");
        }
    }

    #[test]
    fn the_names_of_a_query_come_each_once() {
        let names = BTreeSet::from(["b_s".to_owned(), "a".to_owned(), "b_s".to_owned()]);
        assert_eq!(spelled(&names), ["a", "b_s"]);
        assert_eq!(columns_read("Mine_CL"), "columns::Mine_CL");
    }

    #[test]
    fn only_defender_has_the_tables_of_advanced_hunting() {
        assert!(is_hunting(&Catalog::for_workspace(Dialect::Defender, "")));
        assert!(!is_hunting(&Catalog::for_workspace(Dialect::Sentinel, "")));
    }

    #[test]
    fn a_query_writes_a_name_in_its_own_case() {
        let names = BTreeSet::from(["Account".to_owned()]);
        assert!(writes(&names, "Account"));
        assert!(!writes(&names, "account") && !writes(&names, "Accoun") && !writes(&names, ""));
    }
}
