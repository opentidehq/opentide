//! `mv-apply` of one plain column of lists (#5243): the expansions that are proved. What the
//! proof is said of is in `kql::spread` and `kql::applied_plan`.
//!
//! Verus: pending #5243

use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::computed::{as_hidden, column_as};
use super::lists::{casts_of, lists_by_name, spread};
use crate::esql::value::stored;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::MOST_WORK;
#[cfg(verus_keep_ghost)]
use crate::kql::applied_plan::{is_applied_by, is_applied_column};
#[cfg(verus_keep_ghost)]
use crate::kql::applied_plan::{lemma_applied_walk, lemma_stages_ended, walks_applied};
use crate::kql::applied_term::listed_column;
#[cfg(verus_keep_ghost)]
use crate::kql::cast::{are_casts, casts_in};
#[cfg(verus_keep_ghost)]
use crate::kql::computed::{all_hidden, as_list, hides_as, lemma_as_list};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::spread::{are_lists, are_pairs, lemma_spread, list_of, makes, name_of};
#[cfg(verus_keep_ghost)]
use crate::kql::staged::{
    lemma_eased, lemma_no_stage, lemma_one_more, lemma_walked, so_far, walks_first, walks_stage,
    walks_stages,
};
#[cfg(verus_keep_ghost)]
use crate::kql::tree::Does;
use crate::kql::tree::{Expand, Expr, Gives, Says, Stage};
use crate::kql::types::Table;
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

/// The column's list is set in a column of its own, as the computed lists are, the expansion
/// reads that, and it goes again.
#[verus_verify]
#[verus_spec(r =>
    requires
        of.lists@.len() == 1,
        of.lists@[0].0.gives is Unnamed,
        of.lists@[0].1 is None,
        of.index is None,
        of.limit is None,
        list_of(of.lists@[0].0) == Some(name@),
        forall|x: means::Term| #[trigger] says_term(read.formal(), x) ==> x == means::Term::Field(
            name@,
            None,
        ),
    ensures
        forall|rows: RowsSay| table.copies.keeps_none() && table.order@.len() == 0
            ==> #[trigger] is_applied_column(table, r, *of, name@, rows),
)]
pub(super) fn applied_column(table: Table, of: &Expand, name: &str, read: Term) -> Table {
    proof_decl! { let ghost was = table; }
    let item = &of.lists[0].0;
    let lists = vec![(column_as(item, name, &as_hidden(name)), None)];
    let over = Expand {
        as_arrays: of.as_arrays,
        index: None,
        lists,
        limit: None,
        copied: of.copied,
    };
    let set = vec![(as_hidden(name), listed_column(read, name))];
    let pairs = vec![(as_hidden(name), name.to_owned())];
    let gone = vec![as_hidden(name)];
    proof_decl! { let ghost (sets, names) = (set@, gone@); }
    proof! {
        lemma_as_list(name@, name@);
        assert(name_of(of.lists@[0].0) == name@);
        assert(hides_as(*of, 0) == as_list(name@));
        assert(makes(pairs@[0], over.lists@[0].0));
        assert(are_pairs(pairs@, over));
    }
    let plan = table.plan.map(set);
    let table = Table { plan, ..table };
    proof_decl! { let ghost first = table.plan.formal(); }
    let table = spread(table, &over, pairs, Vec::new());
    proof_decl! { let ghost second = table.plan.formal(); }
    let plan = table.plan.without(gone);
    let r = Table { plan, ..table };
    proof! {
        assert forall|rows: RowsSay| was.copies.keeps_none() && was.order@.len() == 0
            implies #[trigger] is_applied_column(was, r, *of, name@, rows) by {
            reveal_with_fuel(casts_in, 2);
            assert(are_casts(Seq::empty(), over, rows, 1));
            assert(names.map_values(|n: String| n@) =~= all_hidden(*of));
            assert(is_applied_by(was, r, *of, over, sets, names, first, second, name@, rows));
        }
    }
    r
}

/// The pairs of the one list of an `mv-apply` that is expanded where it is, as `mv-expand`
/// expands it: a `dynamic` column that has its lists, under its own name, with no number, no
/// limit and no type.
pub(super) fn direct_column(table: &Table, of: &Expand) -> Option<Vec<(String, String)>> {
    let [(item, None)] = of.lists.as_slice() else {
        return None;
    };
    let Gives::Unnamed(Expr {
        says: Says::Name(one),
        ..
    }) = &item.gives
    else {
        return None;
    };
    let name = one.text.as_str();
    let as_it_is = of.index.is_none()
        && of.limit.is_none()
        && !table.open
        && table.copies.has_list(name)
        && table.copies.source(name) == name
        && stored(name) == name;
    if as_it_is {
        lists_by_name(table, of)
    } else {
        None
    }
}

#[verus_verify]
impl Kql<'_> {
    /// That expansion, by the walk of `mv-expand`.
    #[verus_spec(r =>
        requires
            are_lists(known(table.columns@), *of),
            are_pairs(pairs@, *of),
            of.limit is None,
        ensures
            forall|s: Stage| (s.is matches Does::Expand(x) && x == *of)
                ==> #[trigger] walks_stage(*self, table, *self, r, s),
    )]
    pub(super) fn applied_in_place(
        &self,
        table: Table,
        of: &Expand,
        pairs: Vec<(String, String)>,
    ) -> Table {
        proof_decl! { let ghost was = table; }
        let then = casts_of(self.s.followed(), of, &pairs);
        let r = spread(table, of, pairs, then);
        proof! {
            assert forall|s: Stage| (s.is matches Does::Expand(x) && x == *of)
                implies #[trigger] walks_stage(*self, was, *self, r, s) by {
                lemma_spread(*self, was, r, *of, s);
            }
        }
        r
    }

    /// The stages of an `mv-apply` that only add: each walked as a stage of a query is, with
    /// its place, and no order at the end.
    #[verus_spec(r =>
        ensures
            walks_stages(ordered, *old(self), table, *final(self), r, of@),
            final(self).s.large().len() >= old(self).s.large().len(),
    )]
    pub(super) fn stages_in_place(&mut self, of: &[Stage], table: Table, ordered: bool) -> Table {
        let mut made = table;
        let mut i = 0;
        proof! { lemma_no_stage(ordered, *self, made, of@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                self.s.large().len() >= old(self).s.large().len(),
                walks_first(ordered, *old(self), table, *self, made, of@, i as nat),
            ensures
                i == of@.len() || self.work >= MOST_WORK,
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            // Nothing of such a module is kept, as in `stages`.
            if self.is_too_much() {
                break;
            }
            let at = self.s.place(of[i].at);
            proof_decl! { let ghost (was, before) = (*self, made); }
            // What was too large for a module stays so, whatever a stage does.
            let large = self.s.take_large();
            proof_decl! { let ghost clean = *self; }
            let next = self.stage(&of[i], made, ordered);
            proof_decl! { let ghost (done, bare) = (*self, next); }
            let placed = next.plan.at(at, self.s.via());
            proof_decl! { let ghost set = placed; }
            let plan = self.s.eased(placed);
            made = Table { plan, ..next };
            proof_decl! { let ghost eased = *self; }
            self.s.again_large(large);
            proof! {
                lemma_eased(ordered, clean, before, before, done, bare, set, eased, made, of@[i as int]);
                reveal(so_far);
                lemma_one_more(
                    ordered, *old(self), table, was, before, clean, eased, *self, made, of@, i as nat,
                    false,
                );
            }
            i += 1;
        }
        proof_decl! { let ghost last = made; }
        let r = Self::without_order(made);
        proof! {
            lemma_stages_ended(ordered, *old(self), table, *self, last, r, of@, i as nat);
        }
        r
    }

    /// `mv-apply` of a column by its name that only adds: the expansion in place, and its
    /// stages.
    #[verus_spec(r =>
        requires
            are_lists(known(table.columns@), *of),
            are_pairs(pairs@, *of),
            of.limit is None,
        ensures
            forall|s: Stage| (s.is matches Does::Apply(x, then, _) && x == *of && then@ == stages@)
                ==> #[trigger] walks_applied(ordered, *old(self), table, *final(self), r, s),
    )]
    pub(super) fn applied_and_staged(
        &mut self,
        table: Table,
        of: &Expand,
        stages: &[Stage],
        at: ByteSpan,
        pairs: Vec<(String, String)>,
        ordered: bool,
    ) -> Table {
        proof_decl! {
            let ghost (k, from) = (*self, table);
            let ghost expands = Stage { is: Does::Expand(*of), at };
        }
        let table = self.applied_in_place(table, of, pairs);
        proof_decl! { let ghost bare = table; }
        proof! {
            assert(walks_stage(k, from, k, bare, expands));
            lemma_walked(ordered, k, from, k, bare, expands);
        }
        let plan = table.plan.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost set = plan; }
        let mid = Table { plan, ..table };
        proof! { lemma_eased(ordered, k, from, from, k, bare, set, k, mid, expands); }
        let r = self.stages_in_place(stages, mid, ordered);
        proof! {
            assert forall|s: Stage| (s.is matches Does::Apply(x, then, _) && x == *of && then@ == stages@)
                implies #[trigger] walks_applied(ordered, k, from, *self, r, s) by {
                lemma_applied_walk(ordered, k, from, mid, *self, r, *of, stages@, s, expands);
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;

    use super::direct_column;
    use crate::form::Plan;
    use crate::kql::copies::Copies;
    use crate::kql::tree::{Expand, Expr, Gives, Item, Name, Says, Stands};
    use crate::kql::types::{Table, Type};

    /// `mv-apply` of the column of this name, with a number for each element or without one.
    fn of(name: &str, index: Option<&str>) -> Expand {
        let at = ByteSpan::new(0, 0);
        let name = Name {
            text: name.to_owned(),
            at,
            stands: Stands::Nothing,
        };
        let says = Says::Name(name);
        let expr = Expr {
            at,
            outer: at,
            says,
        };
        let item = Item {
            at,
            gives: Gives::Unnamed(expr),
        };
        Expand {
            as_arrays: false,
            index: index.map(str::to_owned),
            lists: vec![(item, None)],
            limit: None,
            copied: false,
        }
    }

    /// A column that is as the source has it is expanded where it is. One that has no list, a
    /// numbered expansion and one of a table that may have other columns are not.
    #[test]
    fn a_column_as_it_came_is_expanded_where_it_is() {
        let table = |open| {
            let columns = vec![("d".to_owned(), Type::Dyn)];
            let plan = Plan::reference("T", vec!["d".to_owned()]);
            let mut table = Table::new(plan, columns, open);
            table.copies = Copies::of_source();
            table
        };
        let pairs = direct_column(&table(false), &of("d", None)).expect("the column as it is");
        assert_eq!(pairs, [("d".to_owned(), "d".to_owned())]);
        assert!(direct_column(&table(false), &of("d", Some("i"))).is_none());
        assert!(direct_column(&table(true), &of("d", None)).is_none());
        let mut set = table(false);
        set.set("d", Type::Dyn);
        assert!(direct_column(&set, &of("d", None)).is_none());
    }
}
