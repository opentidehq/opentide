//! `array:length()` (functions-array-length): how many elements an array has before its
//! first gap, 0 for a field that is no array.
//!
//! What is proved: it is worth what `array_length_given` says of the call, and the vendor's
//! answer where that says nothing.

use opentide_cql::reading::Call;
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::how_many;
use crate::called::size;
use crate::form::Term;
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::worth;

#[cfg(verus_keep_ghost)]
use super::super::elements::{gap, holds_elements, lemma_gap};
use super::super::expr::Ty;
#[cfg(verus_keep_ghost)]
use super::super::expr::{counting, has_value, vendors_worth};
#[cfg(verus_keep_ghost)]
use super::super::lemma_list_columns_of;
#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::written_of;
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{array_length_given, last_index, names_no_array, run_from};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, args_of, list_column};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
use super::super::steps::given;
#[cfg(verus_keep_ghost)]
use super::super::texts::strings;
use super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::gap::{gap_of_list, lemma_from_the_first};

verus! {

/// A list that holds the elements of an array is as long as their run is, up to its gap.
proof fn lemma_counted_to_gap(q: Asked, array: Seq<char>, v: Value)
    requires
        holds_elements(q, array, v),
        strings(listed(v)),
    ensures
        run_from(q, array, 0, last_index(q, array)).len() == gap(listed(v), 0),
{
    lemma_gap(listed(v), 0);
    assert forall|i: int| 0 <= i < listed(v).len() implies #[trigger] listed(v)[i] != Value::List(
        Seq::empty(),
    ) by {
        assert(one_string(listed(v)[i]));
    }
    lemma_from_the_first(q, array, v);
}

} // verus!

/// Whether a call names a field that is no array, whose length is 0.
#[verus_spec(r =>
    ensures
        r == (written_of(args_of(*call), "array"@) matches Some(s) && names_no_array(s)),
)]
fn is_no_array(call: &Call) -> bool {
    let Some(arg) = given(call, "array") else {
        return false;
    };
    let Some(name) = arg.literal() else {
        return false;
    };
    let letters = characters(&name);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= letters.len(),
            letters@ == name@,
            forall|j: int| 0 <= j < i ==> name@[j] != '[' && name@[j] != ']',
            written_of(args_of(*call), "array"@) == Some(name@),
        decreases letters.len() - i,
    ))]
    while i < letters.len() {
        if letters[i] == '[' || letters[i] == ']' {
            proof! { assert(name@.contains(name@[i as int])); }
            return false;
        }
        i += 1;
    }
    !letters.is_empty()
}

#[verus_verify]
impl Lowerer<'_> {
    /// How many elements the array of a call has; its box where the call names none.
    #[verus_spec(r =>
        requires
            has_value(old(self).place(*cols), boxed, Ty::Any, vendors_worth(*call, old(self).depth as nat)),
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger old(self).place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                old(self).place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r.0, s,
                    match array_length_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
            r.1 is Num ==> forall|q: Asked| (#[trigger] array_length_given(q, args_of(*call))) matches Some(v) && counting(v),
            r.1 is Num || r.1 is Any,
    )]
    pub(in crate::cql) fn array_count(
        &mut self,
        call: &Call,
        cols: &Columns,
        boxed: Term,
    ) -> (Term, Ty) {
        let Some(name) = self.array(call, "array") else {
            if is_no_array(call) {
                return (self.whole(0, call.at), Ty::Num);
            }
            return (boxed, Ty::Any);
        };
        proof! { lemma_list_columns_of(cols.lists.of(), name@); }
        let list = self.all_elements(&name, cols, call.at);
        proof_decl! { let ghost mut counted_over = list; }
        let count = if cols.lists.contains(&name) {
            self.gap_in(&list, call.at)
        } else {
            let copy = list.again();
            proof! { counted_over = copy; }
            let count = size(copy);
            term(&self.s, count, call.at)
        };
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger old(self).place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                old(self).place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) implies worth(w, count, s,
                    match array_length_given(q, args_of(*call)) { Some(v) => v, None => v0 }) by {
                assert(self.place(*cols).sees(q, w, s));
                let v = choose|v: Value| #[trigger] worth(w, list, s, v) && holds_elements(q, name@, v)
                    && (q.cols.lists.contains(list_column(name@)) || gap(listed(v), 0) == listed(v).len());
                lemma_counted_to_gap(q, name@, v);
                assert(worth(w, counted_over, s, v));
            }
        }
        (count, Ty::Num)
    }
}
