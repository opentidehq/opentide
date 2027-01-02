//! `extend` whose items each name a new column: the walk that is proved (#5243). What the
//! proof is said of is in `kql::extended`.
//!
//! Verus: pending #5243
use vstd::prelude::*;

use crate::form::Term;
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::{
    all_new, is_new, is_wider, item_name, lemma_beside, lemma_extended, may_be_column as may_be,
    sets_so, typed_so, values_in, walks_beside, walks_extend,
};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{known, lemma_one_more_term, walks_terms};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::shapes::set_columns;
#[cfg(verus_keep_ghost)]
use crate::kql::runs::{By, at};
use crate::kql::scalar::Row;
use crate::kql::tree::{Argument, Expr, Gives, Item, Says, Stands};
use crate::kql::types::{Columns, Table};

/// Whether the lowering of a value may be no more than the column of this name: the name
/// itself, one that a `let` or a function stands for, or a call that is given it. Set to
/// itself, a column would lose a list of one.
#[verus_spec(r =>
    ensures
        r == may_be(*of, name@),
    decreases *of,
)]
pub(super) fn may_be_column(of: &Expr, name: &str) -> bool {
    match &of.says {
        Says::Name(one) => !matches!(one.stands, Stands::Nothing) || one.text.as_str() == name,
        Says::Plus(of) => may_be_column(of, name),
        Says::Call(call) => {
            let of_the_query = !matches!(call.stands, Stands::Nothing);
            let by_name =
                call.name.as_str() == "column_ifexists" || call.name.as_str() == "columnifexists";
            if of_the_query || by_name || call.args.is_empty() {
                return true;
            }
            some_may_be(&call.args, name)
        }
        Says::Literal(_)
        | Says::All(_)
        | Says::Any(_)
        | Says::Not(_)
        | Says::Compare(..)
        | Says::Between(..)
        | Says::Chain(..)
        | Says::Minus(_)
        | Says::Member(..) => false,
        _ => true,
    }
}

/// Whether some argument may be the column, or is no value.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < of@.len() && match #[trigger] of@[i] {
            Argument::Of(a) => may_be(a, name@),
            _ => true,
        },
    decreases of@,
)]
fn some_may_be(of: &[Argument], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            forall|j: int| 0 <= j < i ==> (#[trigger] of@[j] matches Argument::Of(a) && !may_be(a, name@)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost one = of@[i as int]; }
        match &of[i] {
            Argument::Of(value) => {
                if may_be_column(value, name) {
                    return true;
                }
            }
            _ => return true,
        }
        i += 1;
    }
    false
}

/// The column that an item names, where it gives it a value that is not the column itself.
#[verus_spec(r =>
    ensures
        r is Some == is_new(*of),
        r matches Some(name) ==> name@ == item_name(*of),
)]
fn new_column(of: &Item) -> Option<&String> {
    match &of.gives {
        Gives::Named(name, Some(value)) => {
            if may_be_column(value, name) {
                None
            } else {
                Some(name)
            }
        }
        _ => None,
    }
}

/// Whether each item names a column of its own and gives it such a value.
#[verus_spec(r =>
    ensures
        r == all_new(of@),
)]
pub(super) fn are_new(of: &[Item]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all_new(of@.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let Some(name) = new_column(&of[i]) else {
            proof! { assert(!is_new(of@[i as int])); }
            return false;
        };
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < of@.len(),
                name@ == item_name(of@[i as int]),
                all_new(of@.take(i as int)),
                forall|n: int| 0 <= n < j ==> item_name(#[trigger] of@[n]) != name@,
            decreases i - j,
        ))]
        while j < i {
            proof! { assert(of@.take(i as int)[j as int] == of@[j as int]); }
            let Some(other) = new_column(&of[j]) else {
                return false;
            };
            if other.as_str() == name.as_str() {
                return false;
            }
            j += 1;
        }
        proof! {
            let more = of@.take(i + 1);
            assert forall|n: int| 0 <= n < more.len() implies is_new(#[trigger] more[n]) by {
                if n < i {
                    assert(of@.take(i as int)[n] == more[n]);
                }
            }
            assert forall|a: int, b: int| 0 <= a < b < more.len() implies item_name(#[trigger] more[a]) != item_name(#[trigger] more[b]) by {
                assert(more[a] == of@[a]);
                if b < i {
                    assert(of@.take(i as int)[a] == more[a] && of@.take(i as int)[b] == more[b]);
                }
            }
        }
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    true
}

#[verus_verify]
impl Kql<'_> {
    /// `extend` with such items: each value reads the row before all of them.
    #[verus_spec(r =>
        requires
            all_new(of@),
        ensures
            walks_extend(*old(self), table, *final(self), r, of@),
            walks_beside(*old(self), table, *final(self), r, of@),
            // So it does with rows that have their places ([`crate::kql::runs`]).
            forall|none: By| none@.len() == 0 ==> walks_extend(
                *old(self), #[trigger] at(table, none, true), *final(self), at(r, none, true), of@,
            ),
            r.order == table.order,
        decreases of@,
    )]
    pub(super) fn added(&mut self, table: Table, of: &[Item]) -> Table {
        proof_decl! { let ghost was = table; }
        let mut row = Row::of(&table);
        row.windows = Some(Vec::new());
        proof_decl! {
            let ghost row0 = row;
            let ghost mut made: Seq<(Term, crate::kql::types::Type)> = Seq::empty();
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut columns: Columns = Vec::new();
        let mut i = 0;
        proof! { assert(walks_terms(*self, row0, *self, row, values_in(of@).take(0), made)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                all_new(of@),
                sets_so(set@, of@.take(i as int), made),
                typed_so(columns@, of@.take(i as int), made),
                walks_terms(*old(self), row0, *self, row, values_in(of@).take(i as int), made),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof! { assert(is_new(of@[i as int])); }
            if let Gives::Named(name, Some(value)) = &of[i].gives {
                proof_decl! { let ghost (k1, row1, sofar) = (*self, row, made); }
                let (term, ty) = self.stored(value, &mut row, false);
                proof! {
                    assert(values_in(of@)[i as int] == *value);
                    lemma_one_more_term(*old(self), row0, k1, row1, *self, row, values_in(of@), i as int, sofar, (term, ty));
                    made = sofar.push((term, ty));
                }
                set.push((name.clone(), term));
                columns.push((name.clone(), ty));
                proof! {
                    let (less, more) = (of@.take(i as int), of@.take(i + 1));
                    assert forall|j: int| 0 <= j < i implies more[j] == #[trigger] less[j] by {}
                }
            }
            i += 1;
        }
        proof! {
            assert(of@.take(i as int) =~= of@);
            assert(values_in(of@).take(i as int) =~= values_in(of@));
        }
        proof_decl! { let ghost row1 = row; }
        #[expect(
            clippy::manual_unwrap_or_default,
            reason = "Verus has no specification of `Option::unwrap_or_default`"
        )]
        let windows = match row.windows {
            Some(windows) => windows,
            None => Vec::new(),
        };
        let (table, gone) = Self::widened(table, windows);
        proof_decl! { let ghost (given, typed) = (set@, columns@); }
        let r = Self::put(table, set, columns, gone);
        proof! {
            lemma_extended(*old(self), was, row0, *self, row1, of@, given, typed, made, r);
            lemma_beside(*old(self), was, row0, *self, row1, of@, given, made, typed, r);
            assert forall|none: By| none@.len() == 0 implies walks_extend(
                *old(self), #[trigger] at(was, none, true), *self, at(r, none, true), of@,
            ) by {
                lemma_extended(
                    *old(self), at(was, none, true), row0, *self, row1, of@, given, typed, made,
                    at(r, none, true),
                );
            }
        }
        r
    }

    /// The rows with columns set, and without some that were there for a while.
    #[verus_spec(r =>
        ensures
            table.copies.keeps_none() && gone@.len() == 0 ==> is_wider(table, r, set@, columns@),
            r.order == table.order,
    )]
    pub(super) fn put(
        mut table: Table,
        set: Vec<(String, Term)>,
        columns: Columns,
        gone: Vec<String>,
    ) -> Table {
        proof_decl! { let ghost was = table; }
        // What each is a copy of, of the row before all of them.
        let made = table.copies.made(&set);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                table.plan == was.plan,
                table.open == was.open,
                table.order == was.order,
                table.split == was.split,
                was.copies.keeps_none() ==> table.copies.keeps_none(),
                known(table.columns@) == set_columns(known(was.columns@), known(columns@), i as nat),
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            table.set(&columns[i].0, columns[i].1);
            proof! { assert(known(columns@)[i as int] == (columns@[i as int].0@, columns@[i as int].1)); }
            i += 1;
        }
        if gone.is_empty() {
            table.copies.all_stay(made);
            let plan = table.plan.map(set);
            return Table { plan, ..table };
        }
        let Table {
            plan,
            columns,
            open,
            order,
            split,
            copies,
        } = table;
        let bare = Table {
            plan,
            columns,
            open,
            order: Vec::new(),
            split,
            copies,
        };
        let r = Self::put_without(bare, set, made, gone);
        Table { order, ..r }
    }
}
