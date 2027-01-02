//! Tables: a pipeline as a plan, stage by stage.
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::session::{is_named, refers};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::anew::covered::walks_anew;
#[cfg(verus_keep_ghost)]
use super::anew::shaped::lemma_anew_stage;
#[cfg(verus_keep_ghost)]
use super::applied_plan::{lemma_beyond_open, lemma_chosen_none, lemma_chosen_stage, walks_chosen};
#[cfg(verus_keep_ghost)]
use super::applied_where::is_added;
use super::convert::as_text;
#[cfg(verus_keep_ghost)]
use super::counted::lemma_counted;
#[cfg(verus_keep_ghost)]
use super::cut::lemma_cut;
#[cfg(verus_keep_ghost)]
use super::distinct::lemma_distinct;
#[cfg(verus_keep_ghost)]
use super::frame::{known, walks_terms};
#[cfg(verus_keep_ghost)]
use super::matched::lemma_join_stage;
#[cfg(verus_keep_ghost)]
use super::narrowed::{lemma_narrowed, lemma_reordered};
#[cfg(verus_keep_ghost)]
use super::picked::alone::{Alone, is_walked_alone, lemma_alone};
#[cfg(verus_keep_ghost)]
use super::picked::beside::{Walked, is_walked_beside, lemma_beside};
#[cfg(verus_keep_ghost)]
use super::picked::lemma_picked;
#[cfg(verus_keep_ghost)]
use super::picked::{greatest_of, picked_by, shown_of};
#[cfg(verus_keep_ghost)]
use super::placed::{lemma_kept_placed, lemma_resolved, lemma_spread_names, lemma_spread_placed};
#[cfg(verus_keep_ghost)]
use super::renamed::lemma_renamed;
#[cfg(verus_keep_ghost)]
use super::scalar::Row;
#[cfg(verus_keep_ghost)]
use super::sourced::{lemma_hand_kept, lemma_pipeline, names_of_query, walks_tabular};
#[cfg(verus_keep_ghost)]
use super::spread::spread_columns;
#[cfg(verus_keep_ghost)]
use super::staged::{
    hides_told, lemma_begun, lemma_eased, lemma_ended, lemma_items_stage, lemma_one_more,
    lemma_open, lemma_open_number, lemma_rewrite_stage, lemma_same_rows, lemma_walked,
    lemma_where_stage, so_far, walks_stage_by, walks_stages,
};
use super::tree::{Does, Expand, Keeps, Stage, Tabular};
use super::types::{Table, Type};
#[cfg(verus_keep_ghost)]
use super::united::lemma_union_stage;
use super::{Kql, copies};
use crate::form::{Term, under};
use crate::words::BoxRows;
#[cfg(verus_keep_ghost)]
use lists::_VERUS_VERIFIED_number_name;

mod added;
pub(in crate::kql) mod after;
mod alone;
mod anew;
mod applied;
mod around;
pub(in crate::kql) mod asks;
mod beside;
mod chosen;
pub(super) mod columns;
mod computed;
pub(super) mod cut;
mod distinct;
mod expand;
pub(super) mod grouped;
mod held;
mod join;
mod kept;
mod keyed;
pub(in crate::kql) mod less;
mod lists;
mod narrowed;
mod parse;
pub(in crate::kql) mod parse_regex;
mod parse_typed;
pub(in crate::kql) mod picked;
mod picks_alone;
mod picks_beside;
mod printed;
mod projected;
mod renamed;
mod sources;
mod summarize;
mod top;
pub(super) mod union;

/// Why a sort is not in a module.
#[verus_verify]
const NO_ORDER: &str = "the order of the rows changes no alert, and nothing after it reads it";

/// A column an item of a list gives: its name, its value, its type, and whether
/// it is only a column of the input under its own name.
pub(super) struct Item {
    pub(super) name: String,
    pub(super) term: Term,
    pub(super) ty: Type,
    pub(super) plain: bool,
}

/// The column of a `search` that says which table a row is of: `$table`, which its result has.
#[verus_verify]
pub(super) const TABLE: &str = "$$table";

/// The same while the rows are still looked through, and for a `find`, which gives it under
/// another name: a column of the module's own, in which no search of a whole row looks.
pub(super) const SEARCHED: &str = "$table";

/// The column of the row that a term is, if it is one.
pub(super) fn field_of(term: &Term) -> Option<&str> {
    let of = term.draft();
    under(of, "field")
        .or(under(of, "held"))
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
            walks_tabular(*old(self), *final(self), r, *of),
        decreases *of, 5nat,
    )]
    pub(super) fn tabular(&mut self, of: &Tabular) -> Table {
        let ordered = self.ordered;
        let table = self.source(&of.source);
        proof_decl! { let ghost (mid, first) = (*self, table); }
        let r = self.stages(&of.stages, table, ordered);
        proof! { lemma_pipeline(*old(self), mid, first, *self, r, *of); }
        r
    }

    /// The stages after a table, of a query of which something may read the order of the rows
    /// or not.
    #[verus_spec(r =>
        ensures
            walks_stages(ordered, *old(self), table, *final(self), r, of@),
            final(self).s.large().len() >= old(self).s.large().len(),
        decreases *of, 9nat,
    )]
    #[expect(clippy::ptr_arg, reason = "a proof that the walk ends reads the `Vec`")]
    pub(super) fn stages(&mut self, of: &Vec<Stage>, table: Table, ordered: bool) -> Table {
        let wanted = copies::wanted(of);
        let mut made = table;
        let mut i = 0;
        proof! { lemma_begun(ordered, *self, made, of@, wanted is Some); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                self.s.large().len() >= old(self).s.large().len(),
                so_far(ordered, *old(self), table, *self, made, of@, i as nat, wanted is Some),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            if self.is_too_much() {
                proof! {
                    lemma_ended(ordered, *old(self), table, *self, made, made, of@, i as nat, wanted is Some);
                }
                return made;
            }
            proof_decl! { let ghost (was, before) = (*self, made); }
            // What was too large for a module stays so, whatever a stage does.
            let large = self.s.take_large();
            proof_decl! { let ghost clean = *self; }
            made = self.one_stage(&of[i], made, &wanted, ordered);
            proof_decl! { let ghost done = *self; }
            self.s.again_large(large);
            proof! {
                lemma_one_more(
                    ordered, *old(self), table, was, before, clean, done, *self, made, of@, i as nat,
                    wanted is Some,
                );
            }
            i += 1;
        }
        proof_decl! { let ghost last = made; }
        let r = Self::let_go(made, true);
        proof! {
            lemma_ended(ordered, *old(self), table, *self, last, r, of@, i as nat, wanted is Some);
        }
        r
    }

    /// A stage, with its place, and what is counted of it.
    #[verus_spec(r =>
        ensures
            wanted is None ==> walks_stage_by(ordered, *old(self), table, *final(self), r, *of),
        decreases *of, 8nat,
    )]
    fn one_stage(
        &mut self,
        of: &Stage,
        table: Table,
        wanted: &copies::Wanted,
        ordered: bool,
    ) -> Table {
        let at = self.s.place(of.at);
        proof_decl! { let ghost given = table; }
        let mut table = Self::let_go(table, false);
        table.copies.want(wanted);
        // It gives its rows a plan of their own, with no place, and the next `union` is
        // another.
        if let Does::As(..) = &of.is {
            proof_decl! { let ghost (was, before) = (*self, table); }
            let mut r = self.stage(of, table, ordered);
            proof_decl! { let ghost (done, bare) = (*self, r); }
            r.split.clear();
            proof! {
                if wanted is None {
                    lemma_eased(ordered, was, given, before, done, bare, bare.plan, *self, r, *of);
                }
            }
            return r;
        }
        proof_decl! { let ghost (was, before) = (*self, table); }
        // What the stage adds is all that is read otherwise after it.
        let had = held::root(&table.plan, wanted);
        let mut made = self.stage(of, table, ordered);
        proof_decl! { let ghost (done, bare) = (*self, made); }
        // A function that ends in a `union` leaves one at the end as well.
        if !matches!(of.is, Does::Union(_) | Does::Invoke(_) | Does::Listed(_)) {
            made.split.clear();
        }
        let placed = made.plan.at(at, self.s.via());
        proof_decl! { let ghost set = placed; }
        // Before `eased`, which may put the plan away under a name.
        let held = held::where_wanted(
            Table {
                plan: placed,
                ..made
            },
            &of.is,
            wanted,
            &had,
        );
        let plan = self.s.eased(held.plan);
        proof_decl! { let ghost named = *self; }
        let r = Table { plan, ..held };
        self.takes_plans();
        proof! {
            lemma_hand_kept(done, named);
            assert(self.s.named() == named.s.named() && r.plan == plan);
            if wanted is None {
                if r.plan != set || named.s.named() != done.s.named() {
                    let name = choose|name: Seq<char>|
                        !is_named(done.s.named(), name) && name != "main"@ && named.s.named()
                            == done.s.named().push((name, set.formal())) && #[trigger] refers(
                            plan.formal(),
                            name,
                        );
                    assert(refers(r.plan.formal(), name));
                }
                lemma_eased(ordered, was, given, before, done, bare, set, *self, r, *of);
            }
        }
        r
    }

    /// A `where` or an `extend` of `mv-apply`'s pipeline, as a stage of a query: no stage of
    /// these comes back here, so the walk of `mv-apply` needs no measure to end.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "the proof's word for what is said of the walk"
        )
    )]
    #[verus_spec(r =>
        requires
            is_added(*of),
        ensures
            walks_stage_by(ordered, *old(self), table, *final(self), r, *of),
        decreases *of, 7nat,
    )]
    pub(super) fn added_stage(&mut self, of: &Stage, table: Table, ordered: bool) -> Table {
        proof_decl! { let ghost was = table; }
        match &of.is {
            Does::Where(predicate) => {
                let r = self.filtered(table, predicate.as_ref());
                proof! {
                    lemma_where_stage(*old(self), was, *self, r, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Extend(items) if added::are_new(items) => {
                let r = self.added(table, items);
                proof! {
                    lemma_items_stage(*old(self), was, *self, r, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Extend(items) if added::are_given(items) => {
                let r = self.rewritten(table, items);
                proof! {
                    lemma_rewrite_stage(*old(self), was, *self, r, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            _ => {
                let r = self.other_stage(of, table);
                proof! { lemma_open(ordered, *old(self), was, *self, r, *of); }
                r
            }
        }
    }

    /// A stage.
    #[verus_spec(r =>
        ensures
            walks_stage_by(ordered, *old(self), table, *final(self), r, *of),
        decreases *of, 7nat,
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each stage, half of them its proof"
    )]
    pub(super) fn stage(&mut self, of: &Stage, table: Table, ordered: bool) -> Table {
        proof_decl! { let ghost was = table; }
        let at = of.at;
        match &of.is {
            Does::Where(predicate) => {
                let r = self.filtered(table, predicate.as_ref());
                proof! {
                    lemma_where_stage(*old(self), was, *self, r, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Serialize => {
                self.s.leave_out(at, "it changes no row");
                proof! {
                    lemma_same_rows(*old(self), was, *self, *of);
                    lemma_walked(ordered, *old(self), was, *self, was, *of);
                }
                table
            }
            Does::Reorder(columns, _) => {
                self.s
                    .leave_out(at, "the order of the columns changes no alert");
                if narrowed::are_known(&table.columns, columns) {
                    let r = narrowed::reordered(table, columns);
                    proof! {
                        lemma_reordered(*old(self), was, *self, r, columns@, *of);
                        lemma_walked(ordered, *old(self), was, *self, r, *of);
                    }
                    r
                } else {
                    let r = self.other_stage(of, table);
                    proof! { lemma_open(ordered, *old(self), was, *self, r, *of); }
                    r
                }
            }
            Does::Render => {
                self.s.leave_out(at, "it draws the rows and changes none");
                proof! {
                    lemma_same_rows(*old(self), was, *self, *of);
                    lemma_walked(ordered, *old(self), was, *self, was, *of);
                }
                table
            }
            Does::Project(items) if chosen::are_own(items) => {
                let r = self.chosen(table, items);
                proof! {
                    lemma_items_stage(*old(self), was, *self, r, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Fewer(keep, columns) if narrowed::are_names(columns) => {
                let r = narrowed::narrowed(table, columns, *keep);
                proof! {
                    lemma_narrowed(*self, was, r, columns@, *keep, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Rename(pairs) => {
                if renamed::can_rename(&table.columns, pairs) {
                    let r = renamed::renamed(table, pairs);
                    proof! {
                        lemma_renamed(*self, was, r, pairs@, *of);
                        lemma_walked(ordered, *old(self), was, *self, r, *of);
                    }
                    r
                } else {
                    let r = self.other_stage(of, table);
                    proof! { lemma_open(ordered, *old(self), was, *self, r, *of); }
                    r
                }
            }
            Does::Extend(items) if added::are_new(items) => {
                let r = self.added(table, items);
                proof! {
                    lemma_items_stage(*old(self), was, *self, r, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Extend(items) if added::are_given(items) => {
                let r = self.rewritten(table, items);
                proof! {
                    lemma_rewrite_stage(*old(self), was, *self, r, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Parse(parse) => {
                let r = self.parsed(table, parse, at);
                proof! {
                    lemma_items_stage(*old(self), was, *self, r, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::ParseKv(given) => {
                let r = self.keyed(table, given, at);
                proof! {
                    lemma_items_stage(*old(self), was, *self, r, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Extend(_) | Does::Project(_) | Does::Fewer(..) => {
                let r = self.other_stage(of, table);
                proof! { lemma_open(ordered, *old(self), was, *self, r, *of); }
                r
            }
            _ => self.rows_stage(of, table, ordered),
        }
    }

    /// A stage that counts, cuts or orders rows, or has those of other tables too.
    #[verus_spec(r =>
        requires
            !(of.is is Extend),
            !(of.is is Project),
            !(of.is is Parse),
            !(of.is is ParseKv),
            !(of.is is Fewer),
            !(of.is is Rename),
            !(of.is is Where),
            !(of.is is Serialize),
            !(of.is is Reorder),
            !(of.is is Render),
        ensures
            walks_stage_by(ordered, *old(self), table, *final(self), r, *of),
        decreases *of, 6nat,
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each stage, half of them its proof"
    )]
    fn rows_stage(&mut self, of: &Stage, table: Table, ordered: bool) -> Table {
        proof_decl! { let ghost was = table; }
        let at = of.at;
        match &of.is {
            Does::Count(name) => {
                let r = cut::counted(table, name);
                proof! {
                    lemma_counted(*self, was, r, name@, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Distinct(all, items) => {
                let Some(columns) = distinct::columns_of(&table, *all, items) else {
                    let r = self.other_stage(of, table);
                    proof! { lemma_open(ordered, *old(self), was, *self, r, *of); }
                    return r;
                };
                proof! { assert(known(columns@).len() > 0); }
                let r = distinct::one_of_each(table, *all, columns);
                proof! {
                    lemma_distinct(*self, was, r, *all, items@, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Summarize(aggs, keys) => {
                if !grouped::are_told(keys, aggs) {
                    if picked::is_picked(&table, keys, aggs) {
                        let r = self.picked_rows(table, keys, aggs, of);
                        proof! {
                            let (row0, row1, made) = choose|row0: Row, row1: Row, made: Seq<(Term, Type)>|
                                {
                                    &&& picked::is_row_of(row0, was)
                                    &&& #[trigger] walks_terms(*old(self), row0, *self, row1, picked::picked_values(keys@, aggs@), made)
                                    &&& was.copies.keeps_none() && was.order@.len() == 0 ==> picked::makes_picked(
                                        was,
                                        r,
                                        picked::per_of(made, shown_of(aggs@)),
                                        made.last().0,
                                        greatest_of(aggs@),
                                        picked_by(keys@, aggs@),
                                        shown_of(aggs@),
                                    )
                                };
                            lemma_picked(*old(self), was, row0, *self, row1, *of, made, r);
                            lemma_walked(ordered, *old(self), was, *self, r, *of);
                        }
                        return r;
                    }
                    if picks_beside::is_picked_beside(&table, keys, aggs) {
                        let r = self.picks_beside_rows(table, keys, aggs, of);
                        proof! {
                            let walked = choose|walked: Walked|
                                #[trigger] is_walked_beside(*old(self), was, *self, r, keys@, aggs@, walked);
                            lemma_beside(*old(self), was, *self, *of, walked, r);
                            lemma_walked(ordered, *old(self), was, *self, r, *of);
                        }
                        return r;
                    }
                    if picks_alone::is_picked_alone(&table, keys, aggs) {
                        let r = self.picks_alone_rows(table, keys, aggs, of);
                        proof! {
                            let walked = choose|walked: Alone|
                                #[trigger] is_walked_alone(*old(self), was, *self, r, keys@, aggs@, walked);
                            lemma_alone(*old(self), was, *self, *of, walked, r);
                            lemma_walked(ordered, *old(self), was, *self, r, *of);
                        }
                        return r;
                    }
                    if let Some(taken) = around::taken(keys, aggs) {
                        let r = self.around_rows(table, keys, aggs, taken, of);
                        proof! { lemma_walked(ordered, *old(self), was, *self, r, *of); }
                        return r;
                    }
                    let r = self.other_stage(of, table);
                    proof! { lemma_open(ordered, *old(self), was, *self, r, *of); }
                    return r;
                }
                let r = self.grouped(table, keys, aggs, of);
                proof! { lemma_walked(ordered, *old(self), was, *self, r, *of); }
                r
            }
            Does::Take(word, count) => {
                let r = self.taken(table, count.as_ref(), word, at);
                proof! {
                    lemma_cut(*old(self), was, *self, r, word@, *count, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Top(count, by) if !ordered && table.order.is_empty() => {
                let Some(named) = top::keys_named(by) else {
                    let r = self.other_stage(of, table);
                    proof! { lemma_open(ordered, *old(self), was, *self, r, *of); }
                    return r;
                };
                let r = self.topped(table, count.as_ref(), by, &named, of);
                proof! { lemma_walked(ordered, *old(self), was, *self, r, *of); }
                r
            }
            Does::Union(union) => {
                let r = self.union(union, Some(table), at);
                proof! {
                    lemma_union_stage(*old(self), was, *self, r, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Join(join) => {
                let r = self.joined(table, join, at);
                proof! {
                    lemma_join_stage(*old(self), was, *self, r, *of);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Expand(expand) => {
                if self.hides_told(&table, expand) {
                    let r = self.other_stage(of, table);
                    proof! { lemma_open_number(ordered, *old(self), was, *self, r, *of); }
                    return r;
                }
                let Some(pairs) = lists::lists_by_name(&table, expand) else {
                    // Lists with a type are kept beside their elements.
                    if let Some(pairs) = kept::lists_to_keep(&table, expand) {
                        let then = lists::casts_of(self.s.followed(), expand, &pairs);
                        proof_decl! {
                            let ghost columns = spread_columns(known(table.columns@), *expand, expand.lists@.len());
                        }
                        proof! {
                            lemma_spread_names(known(table.columns@), *expand, pairs@);
                            vstd::std_specs::vec::axiom_spec_len(&table.columns);
                            vstd::std_specs::vec::axiom_spec_len(&pairs);
                        }
                        let number = {
                            proof_with! { Ghost(columns) }
                            lists::number_name(&table.columns, &pairs, expand.index.as_ref())
                        };
                        let r = kept::spread_kept(table, expand, pairs, then, number.as_ref());
                        proof! {
                            lemma_resolved(columns, *expand, number);
                            lemma_kept_placed(*self, was, r, *expand, *of, number);
                            lemma_walked(ordered, *old(self), was, *self, r, *of);
                        }
                        return r;
                    }
                    if computed::are_computed_apart(&table, expand) {
                        let r = self.computed(table, expand);
                        proof! { lemma_walked(ordered, *old(self), was, *self, r, *of); }
                        return r;
                    }
                    let r = self.other_stage(of, table);
                    proof! { lemma_open(ordered, *old(self), was, *self, r, *of); }
                    return r;
                };
                let then = lists::casts_of(self.s.followed(), expand, &pairs);
                // The number's name is found over the columns as the lists leave them.
                proof_decl! {
                    let ghost columns = spread_columns(known(table.columns@), *expand, expand.lists@.len());
                }
                proof! {
                    lemma_spread_names(known(table.columns@), *expand, pairs@);
                    vstd::std_specs::vec::axiom_spec_len(&table.columns);
                    vstd::std_specs::vec::axiom_spec_len(&pairs);
                }
                let number = {
                    proof_with! { Ghost(columns) }
                    lists::number_name(&table.columns, &pairs, expand.index.as_ref())
                };
                let r = lists::spread(table, expand, pairs, then, number.as_ref());
                proof! {
                    lemma_resolved(columns, *expand, number);
                    lemma_spread_placed(*self, was, r, *expand, *of, number);
                    lemma_walked(ordered, *old(self), was, *self, r, *of);
                }
                r
            }
            Does::Sort(_) if !ordered => {
                self.s.leave_out(at, NO_ORDER);
                proof! {
                    lemma_same_rows(*old(self), was, *self, *of);
                    lemma_walked(ordered, *old(self), was, *self, was, *of);
                }
                table
            }
            Does::Search(exact, asks, called) => {
                self.search_stage(of, table, *exact, asks.as_ref(), called, ordered)
            }
            Does::As(name, number) => {
                let r = self.named_as(at, name, *number, table);
                proof! {
                    if *number is None {
                        lemma_same_rows(*old(self), was, *self, *of);
                        lemma_walked(ordered, *old(self), was, *self, r, *of);
                    } else {
                        lemma_open(ordered, *old(self), was, *self, r, *of);
                    }
                }
                r
            }
            Does::Apply(lists, stages, _) => {
                if applied::reads_beyond(&self.names, stages) {
                    let r = self.other_stage(of, table);
                    proof! { lemma_beyond_open(ordered, *old(self), was, *self, r, *of); }
                    return r;
                }
                let read = self.ordered;
                let made = {
                    proof_with! { Ghost(*of) }
                    self.applied_chosen(table, lists, stages, at, read)
                };
                let table = match made {
                    Ok(r) => {
                        proof! {
                            assert(walks_chosen(read, *old(self), was, *self, Ok(r), *of));
                            lemma_chosen_stage(ordered, *old(self), was, *self, Ok(r), r, *of);
                        }
                        return r;
                    }
                    Err(table) => table,
                };
                proof! { assert(walks_chosen(read, *old(self), was, *old(self), Err(was), *of)); }
                let made = {
                    proof_with! { Ghost(*of) }
                    self.applied_anew(table, lists, stages, at, read)
                };
                match made {
                    Ok(r) => {
                        proof! {
                            assert(walks_anew(read, *old(self), was, *self, Ok(r), *of));
                            lemma_anew_stage(ordered, *old(self), was, *self, r, *of);
                        }
                        r
                    }
                    Err(table) => {
                        let r = self.other_stage(of, table);
                        proof! {
                            assert(walks_anew(read, *old(self), was, *old(self), Err(was), *of));
                            lemma_chosen_none(ordered, *old(self), was, was, *self, r, *of);
                        }
                        r
                    }
                }
            }
            _ => {
                let r = self.other_stage(of, table);
                proof! { lemma_open(ordered, *old(self), was, *self, r, *of); }
                r
            }
        }
    }

    /// Whether the number of an `mv-expand` may meet a column that nobody lists.
    #[verus_spec(r =>
        ensures
            r == hides_told(names_of_query(*self.told), table.open, *of),
    )]
    fn hides_told(&self, table: &Table, of: &Expand) -> bool {
        match &of.index {
            Some(index) => table.open && sources::any_numbers_on(&self.told, index),
            None => false,
        }
    }

    /// Every stage that is not proved yet.
    // unproved(pending #5243): the stages that aggregate or spread, and what is not covered of the rest
    #[verus_verify(external_body)]
    fn other_stage(&mut self, of: &Stage, table: Table) -> Table {
        let at = of.at;
        eprintln!("UNCOV stage {} ::: {}", match &of.is { Does::Where(_)=>"where",Does::Extend(_)=>"extend",Does::Serialize=>"serialize",Does::Project(_)=>"project",Does::Fewer(..)=>"fewer",Does::Reorder(..)=>"reorder",Does::Rename(_)=>"rename",Does::Count(_)=>"count",Does::Distinct(..)=>"distinct",Does::Take(..)=>"take",Does::Top(..)=>"top",Does::Sort(_)=>"sort",Does::SampleDistinct(..)=>"sampled",Does::Render=>"render",Does::As(..)=>"as",Does::Union(_)=>"union",Does::Summarize(..)=>"summarize",Does::Join(_)=>"join",Does::Expand(_)=>"expand",Does::Apply(..)=>"apply",Does::Parse(_)=>"parse",Does::ParseKv(_)=>"parsekv",Does::Search(..)=>"search",Does::Invoke(_)=>"invoke",Does::Listed(_)=>"listed",Does::Unread(..)=>"unread"}, at.start);
        match &of.is {
            Does::Where(_)
            | Does::Serialize
            | Does::Render
            | Does::Parse(_)
            | Does::ParseKv(_)
            | Does::Listed(_) => table,
            Does::Reorder(columns, ranks) => Self::ranked(table, columns, ranks),
            Does::Extend(items) => self.extended(table, items),
            Does::Project(items) => {
                let (table, items, _) = self.over(table, |kql, row| kql.items(items, row));
                Self::projected(table, items)
            }
            Does::Fewer(keeps, columns) => self.fewer(table, columns, *keeps, at),
            Does::Rename(pairs) => self.renamed(table, pairs, at),
            Does::Count(name) => cut::counted(table, name),
            Does::Distinct(all, items) => self.distinct(table, *all, items, at),
            Does::Take(word, count) => self.taken(table, count.as_ref(), word, at),
            Does::Top(count, by) => {
                let table = self.sorted(table, by);
                let table = self.first(table, count.as_ref(), "top", at);
                if self.ordered {
                    table
                } else {
                    Self::without_order(table)
                }
            }
            Does::Sort(by) => self.sorted(table, by),
            Does::SampleDistinct(count, column) => {
                self.sample_distinct(table, count.as_ref(), column.as_ref(), at)
            }
            Does::As(name, number) => self.named_as(at, name, *number, table),
            Does::Union(union) => self.union(union, Some(table), at),
            Does::Summarize(aggs, keys) => self.summarized(table, aggs, keys, at),
            Does::Join(join) => self.joined(table, join, at),
            Does::Expand(lists) => self.expanded_rows(table, lists, at),
            Does::Apply(lists, stages, names) => self.applied(table, lists, stages, names, at),
            Does::Search(exact, predicate, called) => {
                self.any_search_stage(table, predicate.as_ref(), *exact, called, at)
            }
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
