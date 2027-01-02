//! `extend` whose items each name a new column: the walk that is proved (#5243). What the
//! proof is said of is in `kql::extended`.
//!
//! Verus: pending #5243
use vstd::prelude::*;

use crate::esql::value::stored;
use crate::form::Term;
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::{
    all_given, all_new, is_choice, is_given, is_new, is_wider, item_name, lemma_beside,
    lemma_extended, may_be_column as may_be, names_another, sets_so, typed_so, values_in,
    walks_beside, walks_extend,
};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{known, lemma_one_more_term, walks_terms};
use crate::kql::looked_up;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::shapes::set_columns;
use crate::kql::own::is_column_itself;
#[cfg(verus_keep_ghost)]
use crate::kql::rewritten::{
    lemma_rewritten, lemma_sets_more, lemma_sets_none, sets_rest, walks_rewrite,
};
use crate::kql::scalar::Row;
use crate::kql::tree::{Argument, Call, Expr, Gives, Item, Says, Stands};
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
            if !matches!(call.stands, Stands::Nothing) {
                return true;
            }
            if is_a_choice(call) {
                return false;
            }
            let if_exists = looked_up::gives_if_there(call.name.as_str());
            if if_exists && !asks_for_another(call, name) {
                return true;
            }
            #[expect(
                clippy::bool_to_int_with_if,
                reason = "Verus has no contract of `from` a bool"
            )]
            let first = if if_exists { 1 } else { 0 };
            some_may_be(&call.args, first, name)
        }
        Says::Literal(_)
        | Says::Dynamic(_)
        | Says::All(_)
        | Says::Any(_)
        | Says::Not(_)
        | Says::Compare(..)
        | Says::Among(..)
        | Says::Between(..)
        | Says::Chain(..)
        | Says::Minus(_)
        | Says::Member(..)
        | Says::Index(..) => false,
        _ => true,
    }
}

/// Whether a call is `iff(a, x, y)` or `case(a, x, …, y)`.
#[verus_spec(r =>
    requires
        call.stands is Nothing,
    ensures
        r == is_choice(*call),
)]
fn is_a_choice(call: &Call) -> bool {
    let name = call.name.as_str();
    let count = call.args.len();
    if name == "iff" || name == "iif" {
        proof! { reveal_strlit("iff"); reveal_strlit("iif"); reveal_strlit("case"); }
        return count == 3;
    }
    name == "case" && count >= 3 && count % 2 == 1
}

/// Whether the column that `column_ifexists` asks for has another name than this.
#[verus_spec(r =>
    ensures
        r == names_another(*call, name@),
)]
fn asks_for_another(call: &Call, name: &str) -> bool {
    if call.args.is_empty() {
        return false;
    }
    match looked_up::as_written(&call.args[0]) {
        Some(asked) => stored(asked).as_str() != name,
        None => false,
    }
}

/// Whether some argument from this one on may be the column, or is no value.
#[verus_spec(r =>
    ensures
        r == exists|i: int| from <= i < of@.len() && match #[trigger] of@[i] {
            Argument::Of(a) => may_be(a, name@),
            _ => true,
        },
    decreases of@,
)]
fn some_may_be(of: &[Argument], from: usize, name: &str) -> bool {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i,
            forall|j: int| from <= j < i && j < of@.len() ==> (#[trigger] of@[j] matches Argument::Of(a) && !may_be(a, name@)),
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

/// The column that an item names, where it gives it a value.
#[verus_spec(r =>
    ensures
        r is Some == is_given(*of),
        r matches Some(name) ==> name@ == item_name(*of),
)]
fn given_column(of: &Item) -> Option<&String> {
    match &of.gives {
        Gives::Named(name, Some(_)) => Some(name),
        _ => None,
    }
}

/// Whether each item names a column of its own and gives it a value, be it the column itself.
#[verus_spec(r =>
    ensures
        r == all_given(of@),
)]
pub(super) fn are_given(of: &[Item]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all_given(of@.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let Some(name) = given_column(&of[i]) else {
            proof! { assert(!is_given(of@[i as int])); }
            return false;
        };
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < of@.len(),
                name@ == item_name(of@[i as int]),
                all_given(of@.take(i as int)),
                forall|n: int| 0 <= n < j ==> item_name(#[trigger] of@[n]) != name@,
            decreases i - j,
        ))]
        while j < i {
            proof! { assert(of@.take(i as int)[j as int] == of@[j as int]); }
            let Some(other) = given_column(&of[j]) else {
                return false;
            };
            if other.as_str() == name.as_str() {
                return false;
            }
            j += 1;
        }
        proof! {
            let more = of@.take(i + 1);
            assert forall|n: int| 0 <= n < more.len() implies is_given(#[trigger] more[n]) by {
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
        }
        r
    }

    /// `extend` with items that may be the columns that they are given to: each of these stays as
    /// the row has it, so that a list of one in it stays a list.
    #[verus_spec(r =>
        requires
            all_given(of@),
        ensures
            walks_rewrite(*old(self), table, *final(self), r, of@),
        decreases of@,
    )]
    pub(super) fn rewritten(&mut self, table: Table, of: &[Item]) -> Table {
        proof_decl! { let ghost was = table; }
        let mut row = Row::of(&table);
        row.windows = Some(Vec::new());
        proof_decl! {
            let ghost row0 = row;
            let ghost mut made: Seq<(Term, crate::kql::types::Type)> = Seq::empty();
            let ghost mut kept: Seq<bool> = Seq::empty();
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut columns: Columns = Vec::new();
        let mut same: Vec<bool> = Vec::new();
        let mut i = 0;
        proof! {
            assert(walks_terms(*self, row0, *self, row, values_in(of@).take(0), made));
            lemma_sets_none(of@, made);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                all_given(of@),
                made.len() == i,
                kept.len() == i,
                sets_rest(set@, of@, made, kept),
                typed_so(columns@, of@.take(i as int), made),
                walks_terms(*old(self), row0, *self, row, values_in(of@).take(i as int), made),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof! { assert(is_given(of@[i as int])); }
            if let Gives::Named(name, Some(value)) = &of[i].gives {
                proof_decl! { let ghost (k1, row1, sofar, before, held) = (*self, row, made, set@, kept); }
                let (term, ty) = self.stored(value, &mut row, false);
                proof! {
                    assert(values_in(of@)[i as int] == *value);
                    lemma_one_more_term(*old(self), row0, k1, row1, *self, row, values_in(of@), i as int, sofar, (term, ty));
                    made = sofar.push((term, ty));
                }
                let stays = may_be_column(value, name) && is_column_itself(&term, name);
                proof_decl! { let ghost one = (term, ty); }
                if !stays {
                    set.push((name.clone(), term));
                }
                proof! {
                    assert(!stays ==> set@.drop_last() =~= before);
                    lemma_sets_more(before, of@, sofar, held, one, set@, stays);
                    kept = held.push(stays);
                }
                columns.push((name.clone(), ty));
                same.push(stays);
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
        let r = Self::put_rest(table, set, columns, &same, gone);
        proof! {
            lemma_rewritten(*old(self), was, row0, *self, row1, of@, given, typed, made, kept, r);
        }
        r
    }

    /// The rows with columns set, where those that are the `same` only get a type.
    #[verus_spec(r =>
        ensures
            table.copies.keeps_none() && gone@.len() == 0 ==> is_wider(table, r, set@, columns@),
    )]
    fn put_rest(
        mut table: Table,
        set: Vec<(String, Term)>,
        columns: Columns,
        same: &[bool],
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
            if i < same.len() && same[i] {
                table.typed(&columns[i].0, columns[i].1);
            } else {
                table.set(&columns[i].0, columns[i].1);
            }
            proof! { assert(known(columns@)[i as int] == (columns@[i as int].0@, columns@[i as int].1)); }
            i += 1;
        }
        if gone.is_empty() {
            table.copies.all_stay(made);
            let plan = table.plan.map(set);
            return Table { plan, ..table };
        }
        Self::put_without(table, set, made, gone)
    }

    /// The rows with columns set, and without some that were there for a while.
    #[verus_spec(r =>
        ensures
            table.copies.keeps_none() && gone@.len() == 0 ==> is_wider(table, r, set@, columns@),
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
        Self::put_without(table, set, made, gone)
    }
}
