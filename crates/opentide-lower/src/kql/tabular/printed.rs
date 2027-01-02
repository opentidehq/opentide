//! `print` of values that read no row (#5243): the walk that is proved. What the proof is said of
//! is in `kql::printed`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::beside::with_number;
use crate::form::Term;
use crate::kql::Kql;
use crate::kql::convert::one_row;
use crate::kql::copies::Copies;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{is_nothing, lemma_one_more_term, walks_terms};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::print_name;
#[cfg(verus_keep_ghost)]
use crate::kql::printed::{
    is_item_printed, lemma_printed_any, named_so, printable, printed_value, values_printed,
};
use crate::kql::scalar::Row;
#[cfg(verus_keep_ghost)]
use crate::kql::sourced::walks_source;
#[cfg(verus_keep_ghost)]
use crate::kql::tree::Source;
use crate::kql::tree::{Expr, Gives, Item, Says, Stands};
#[cfg(verus_keep_ghost)]
use crate::kql::types::Type;
use crate::kql::types::{Columns, Table};

/// The value of an item that names it or has none to name, but for a bare name, which could be a
/// column's.
#[verus_spec(r =>
    ensures
        r is Some == is_item_printed(*of),
        r matches Some(v) ==> *v == printed_value(*of),
)]
fn print_value(of: &Item) -> Option<&Expr> {
    let (Gives::Named(_, Some(value)) | Gives::Unnamed(value)) = &of.gives else {
        return None;
    };
    match &value.says {
        Says::Name(one) if matches!(one.stands, Stands::Nothing) => None,
        _ => Some(value),
    }
}

/// Whether some of these names is this one.
#[verus_spec(r =>
    ensures
        r == (exists|i: int| 0 <= i < of@.len() && (#[trigger] of@[i])@ == name@),
)]
fn is_taken(of: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k])@ != name@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// The names of the items, where each has a value that is printed here and no two have one
/// name: Kusto refuses two.
#[verus_spec(r =>
    ensures
        r is Some == printable(of@),
        r matches Some(names) ==> named_so(names@, of@),
)]
#[expect(clippy::question_mark, reason = "the proof says why before it returns")]
pub(super) fn print_names(of: &[Item]) -> Option<Vec<String>> {
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i == names@.len() <= of@.len(),
            forall|k: int| 0 <= k < i ==> is_item_printed(#[trigger] of@[k]),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ == print_name(of@, k),
            forall|a: int, b: int| 0 <= a < b < i ==> #[trigger] print_name(of@, a) != #[trigger] print_name(of@, b),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if print_value(&of[i]).is_none() {
            proof! { assert(!is_item_printed(of@[i as int])); }
            return None;
        }
        let name = match &of[i].gives {
            Gives::Named(name, _) => name.clone(),
            _ => with_number("print_", i as u128),
        };
        if is_taken(&names, &name) {
            proof! {
                let k = choose|k: int| 0 <= k < names@.len() && (#[trigger] names@[k])@ == name@;
                assert(print_name(of@, k) == print_name(of@, i as int));
            }
            return None;
        }
        proof_decl! { let ghost was = names@; }
        names.push(name);
        proof! {
            assert forall|k: int| 0 <= k < i implies #[trigger] names@[k] == was[k] by {}
            assert forall|a: int, b: int| 0 <= a < b < i + 1 implies #[trigger] print_name(of@, a)
                != #[trigger] print_name(of@, b) by {
                if b == i {
                    assert(was[a]@ == print_name(of@, a));
                }
            }
        }
        i += 1;
    }
    Some(names)
}

#[verus_verify]
impl Kql<'_> {
    /// One row, of the items.
    #[verus_spec(r =>
        requires
            printable(of@),
            named_so(names@, of@),
        ensures
            forall|s: Source| crate::kql::printed::is_printed(s, of@) ==> #[trigger] walks_source(*old(self), *final(self), r, s),
        decreases of@, 1nat,
    )]
    pub(super) fn one_printed(&mut self, of: &[Item], names: Vec<String>) -> Table {
        let mut row = Row::nothing();
        proof_decl! {
            let ghost none = row;
            let ghost mut made: Seq<(Term, Type)> = Seq::empty();
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut columns: Columns = Vec::new();
        let mut i = 0;
        proof! { assert(walks_terms(*self, none, *self, row, values_printed(of@).take(0), made)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                printable(of@),
                named_so(names@, of@),
                set@.len() == i,
                columns@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] set@[k]).0@ == print_name(of@, k) && set@[k].1 == made[k].0,
                forall|k: int| 0 <= k < i ==> (#[trigger] columns@[k]).0@ == print_name(of@, k) && columns@[k].1 == made[k].1,
                walks_terms(*old(self), none, *self, row, values_printed(of@).take(i as int), made),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof! { assert(is_item_printed(of@[i as int])); }
            if let Some(value) = print_value(&of[i]) {
                proof_decl! { let ghost (k1, row1, sofar) = (*self, row, made); }
                let (term, ty) = self.term(value, &mut row);
                proof! {
                    assert(values_printed(of@)[i as int] == *value);
                    lemma_one_more_term(*old(self), none, k1, row1, *self, row, values_printed(of@), i as int, sofar, (term, ty));
                    made = sofar.push((term, ty));
                }
                set.push((names[i].clone(), term));
                columns.push((names[i].clone(), ty));
            }
            i += 1;
        }
        proof_decl! { let ghost all = set@; }
        proof! { assert(values_printed(of@).take(i as int) =~= values_printed(of@)); }
        let below = one_row();
        proof_decl! { let ghost under = below; }
        let keep: Vec<String> = Vec::new();
        proof_decl! { let ghost kept = keep@; }
        let mut copies = Copies::none();
        copies.all_stay(copies.made(&set));
        let r = Table {
            copies,
            ..Table::new(below.project(set, keep), columns, false)
        };
        proof! { lemma_printed_any(*old(self), *self, none, row, r, under, kept, of@, all, made); }
        r
    }
}
