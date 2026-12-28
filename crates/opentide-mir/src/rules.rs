//! The rules for one part of a module by itself, as `opentide_semantics`
//! has them in `part_well`: what the schema requires of it, and what `check`
//! adds.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::fraction;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{scaled, texts, two_to};
use opentide_semantics::words::{ListKey, PickKind};

use crate::constant::compare;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::part::part_of;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::*;

verus! {

/// [`formed::never_each`] of the option alone.
pub open spec fn always_not_each(c: means::Choice<ListKey>) -> bool {
    formed::never_each(means::Keyed { terms: Seq::empty(), missing: None, list: c })
}

/// [`formed::aggregates_well`] without their names.
pub open spec fn each_well(of: Seq<means::Aggregate>, in_window: bool) -> bool {
    forall|i: int| 0 <= i < of.len() ==> formed::aggregate_well(#[trigger] of[i], in_window)
}

/// An option that always meets something meets it by each candidate.
proof fn lemma_always<T>(c: means::Choice<T>, f: spec_fn(T) -> bool, i: int)
    requires
        c matches means::Choice::Open(open) && open.candidates matches Some(all) && 0 <= i
            < all.len(),
        !f(c->Open_0.candidates->0[i]),
    ensures
        !formed::always(c, f),
{
}

} // verus!

/// Whether no name stands twice.
#[verus_spec(r =>
    ensures
        r == formed::each_once(names_of(*of)),
)]
pub(crate) fn names_once(of: &Vec<String>) -> bool {
    proof! { reveal(formed::each_once); }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            names_of(*of).len() == of@.len(),
            forall|a: int, b: int| 0 <= a < b < j ==> #[trigger] names_of(*of)[a] != #[trigger] names_of(*of)[b],
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j < of@.len(),
                names_of(*of).len() == of@.len(),
                forall|a: int| 0 <= a < i ==> #[trigger] names_of(*of)[a] != names_of(*of)[j as int],
            decreases j - i,
        ))]
        while i < j {
            if of[i].as_str() == of[j].as_str() {
                proof! {
                    reveal(formed::each_once);
                    assert(names_of(*of)[i as int] == names_of(*of)[j as int]);
                }
                return false;
            }
            i += 1;
        }
        j += 1;
    }
    proof! { reveal(formed::each_once); }
    true
}

/// The same for the names of columns.
#[verus_spec(r =>
    ensures
        r == formed::each_once(formed::set_names(columns_of(*of))),
)]
pub(crate) fn columns_once(of: &Vec<(String, Term)>) -> bool {
    proof! { reveal(formed::each_once); }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            formed::set_names(columns_of(*of)).len() == of@.len(),
            forall|a: int, b: int| 0 <= a < b < j ==> #[trigger] formed::set_names(columns_of(*of))[a] != #[trigger] formed::set_names(columns_of(*of))[b],
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j < of@.len(),
                formed::set_names(columns_of(*of)).len() == of@.len(),
                forall|a: int| 0 <= a < i ==> #[trigger] formed::set_names(columns_of(*of))[a] != formed::set_names(columns_of(*of))[j as int],
            decreases j - i,
        ))]
        while i < j {
            if of[i].0.as_str() == of[j].0.as_str() {
                proof! {
                    reveal(formed::each_once);
                    assert(formed::set_names(columns_of(*of))[i as int] == formed::set_names(columns_of(*of))[j as int]);
                }
                return false;
            }
            i += 1;
        }
        j += 1;
    }
    proof! { reveal(formed::each_once); }
    true
}

/// The same for the names of steps.
#[verus_spec(r =>
    ensures
        r == formed::each_once(formed::sequence_names(steps_of(*of))),
)]
pub(crate) fn steps_once(of: &Vec<Step>) -> bool {
    proof! { reveal(formed::each_once); }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            formed::sequence_names(steps_of(*of)).len() == of@.len(),
            forall|a: int, b: int| 0 <= a < b < j ==> #[trigger] formed::sequence_names(steps_of(*of))[a] != #[trigger] formed::sequence_names(steps_of(*of))[b],
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j < of@.len(),
                formed::sequence_names(steps_of(*of)).len() == of@.len(),
                forall|a: int| 0 <= a < i ==> #[trigger] formed::sequence_names(steps_of(*of))[a] != formed::sequence_names(steps_of(*of))[j as int],
            decreases j - i,
        ))]
        while i < j {
            if of[i].name.as_str() == of[j].name.as_str() {
                proof! {
                    reveal(formed::each_once);
                    assert(formed::sequence_names(steps_of(*of))[i as int] == formed::sequence_names(steps_of(*of))[j as int]);
                }
                return false;
            }
            i += 1;
        }
        j += 1;
    }
    proof! { reveal(formed::each_once); }
    true
}

/// The same for the names of aggregates.
#[verus_spec(r =>
    ensures
        r == formed::each_once(formed::aggregate_names(aggregates_of(*of))),
)]
fn aggregates_once(of: &Vec<Aggregate>) -> bool {
    proof! { reveal(formed::each_once); }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            formed::aggregate_names(aggregates_of(*of)).len() == of@.len(),
            forall|a: int, b: int| 0 <= a < b < j ==> #[trigger] formed::aggregate_names(aggregates_of(*of))[a] != #[trigger] formed::aggregate_names(aggregates_of(*of))[b],
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j < of@.len(),
                formed::aggregate_names(aggregates_of(*of)).len() == of@.len(),
                forall|a: int| 0 <= a < i ==> #[trigger] formed::aggregate_names(aggregates_of(*of))[a] != formed::aggregate_names(aggregates_of(*of))[j as int],
            decreases j - i,
        ))]
        while i < j {
            if of[i].name.as_str() == of[j].name.as_str() {
                proof! {
                    reveal(formed::each_once);
                    assert(formed::aggregate_names(aggregates_of(*of))[i as int] == formed::aggregate_names(aggregates_of(*of))[j as int]);
                }
                return false;
            }
            i += 1;
        }
        j += 1;
    }
    proof! { reveal(formed::each_once); }
    true
}

/// Whether a length is above 0, whatever it is.
#[verus_spec(r =>
    ensures
        r == formed::positive(span_of(*of)),
)]
pub(crate) fn positive(of: &Choice<i64>) -> bool {
    proof! { reveal(formed::positive); }
    match of {
        Choice::Set(it) => *it > 0,
        Choice::Open(open) => {
            let Some(all) = &open.candidates else {
                return true;
            };
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    *of == Choice::Open(*open),
                    open.candidates == Some(*all),
                    forall|k: int| 0 <= k < i ==> ((#[trigger] all@[k]) > 0),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                let it = &all[i];
                if *it <= 0 {
                    proof! {
                        reveal(formed::positive);
                        let c = span_of(*of); assert(open_span_of(*open).candidates == Some(amounts_of(*all))); assert(c->Open_0.candidates == Some(amounts_of(*all))); let f = |n: int| n > 0; assert(formed::positive(c) == formed::always(c, f));
                        let bad = amounts_of(*all)[i as int];
                        lemma_always(c, f, i as int);
                        assert(!(bad > 0));
                    }
                    return false;
                }
                i += 1;
            }
            proof! { reveal(formed::positive); let c = span_of(*of); assert(open_span_of(*open).candidates == Some(amounts_of(*all))); assert(c->Open_0.candidates == Some(amounts_of(*all))); let f = |n: int| n > 0; assert(formed::positive(c) == formed::always(c, f));  }
            true
        }
    }
}

/// Whether a number is 1 or more, whatever it is.
#[verus_spec(r =>
    ensures
        r == formed::at_least_one(limit_of(*of)),
)]
pub(crate) fn at_least_one(of: &Choice<u64>) -> bool {
    proof! { reveal(formed::at_least_one); }
    match of {
        Choice::Set(it) => *it > 0,
        Choice::Open(open) => {
            let Some(all) = &open.candidates else {
                return true;
            };
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    *of == Choice::Open(*open),
                    open.candidates == Some(*all),
                    forall|k: int| 0 <= k < i ==> ((#[trigger] all@[k]) > 0),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                let it = &all[i];
                if *it == 0 {
                    proof! {
                        reveal(formed::at_least_one);
                        let c = limit_of(*of); assert(open_limit_of(*open).candidates == Some(counts_of(*all))); assert(c->Open_0.candidates == Some(counts_of(*all))); let f = |n: nat| n > 0; assert(formed::at_least_one(c) == formed::always(c, f));
                        let bad = counts_of(*all)[i as int];
                        lemma_always(c, f, i as int);
                        assert(!(bad > 0));
                    }
                    return false;
                }
                i += 1;
            }
            proof! { reveal(formed::at_least_one); let c = limit_of(*of); assert(open_limit_of(*open).candidates == Some(counts_of(*all))); assert(c->Open_0.candidates == Some(counts_of(*all))); let f = |n: nat| n > 0; assert(formed::at_least_one(c) == formed::always(c, f));  }
            true
        }
    }
}

/// Whether a step leads to a next point, whatever it is.
#[verus_spec(r =>
    ensures
        r == formed::always_leads_on(amount_of(*of)),
)]
pub(crate) fn always_leads_on(of: &Choice<Value>) -> bool {
    proof! { reveal(formed::always_leads_on); }
    match of {
        Choice::Set(it) => leads_on(it),
        Choice::Open(open) => {
            let Some(all) = &open.candidates else {
                return true;
            };
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    *of == Choice::Open(*open),
                    open.candidates == Some(*all),
                    forall|k: int| 0 <= k < i ==> formed::leads_on(value_of((#[trigger] all@[k]))),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                let it = &all[i];
                if !leads_on(it) {
                    proof! {
                        reveal(formed::always_leads_on);
                        let c = amount_of(*of); assert(open_amount_of(*open).candidates == Some(constants_of(*all))); assert(c->Open_0.candidates == Some(constants_of(*all))); let f = |v: Means| formed::leads_on(v); assert(formed::always_leads_on(c) == formed::always(c, f));
                        let bad = constants_of(*all)[i as int];
                        lemma_always(c, f, i as int);
                        assert(!formed::leads_on(bad));
                    }
                    return false;
                }
                i += 1;
            }
            proof! { reveal(formed::always_leads_on); let c = amount_of(*of); assert(open_amount_of(*open).candidates == Some(constants_of(*all))); assert(c->Open_0.candidates == Some(constants_of(*all))); let f = |v: Means| formed::leads_on(v); assert(formed::always_leads_on(c) == formed::always(c, f));  }
            true
        }
    }
}

/// Whether an order has a first term, whatever it is.
#[verus_spec(r =>
    ensures
        r == formed::is_ordered(ordering_of(*of)),
)]
pub(crate) fn is_ordered(of: &Choice<Vec<OrderKey>>) -> bool {
    proof! { reveal(formed::is_ordered); }
    match of {
        Choice::Set(it) => !it.is_empty(),
        Choice::Open(open) => {
            let Some(all) = &open.candidates else {
                return true;
            };
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    *of == Choice::Open(*open),
                    open.candidates == Some(*all),
                    forall|k: int| 0 <= k < i ==> ((#[trigger] all@[k])@.len() > 0),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                let it = &all[i];
                if it.is_empty() {
                    proof! {
                        reveal(formed::is_ordered);
                        let c = ordering_of(*of); assert(open_ordering_of(*open).candidates == Some(orders_of(*all))); assert(c->Open_0.candidates == Some(orders_of(*all))); let f = |of: Seq<means::OrderKey>| of.len() > 0; assert(formed::is_ordered(c) == formed::always(c, f));
                        let bad = orders_of(*all)[i as int];
                        lemma_always(c, f, i as int);
                        assert(!(bad.len() > 0));
                    }
                    return false;
                }
                i += 1;
            }
            proof! { reveal(formed::is_ordered); let c = ordering_of(*of); assert(open_ordering_of(*open).candidates == Some(orders_of(*all))); assert(c->Open_0.candidates == Some(orders_of(*all))); let f = |of: Seq<means::OrderKey>| of.len() > 0; assert(formed::is_ordered(c) == formed::always(c, f));  }
            true
        }
    }
}

/// Whether an option is `true`, or `false`, whatever it is.
#[verus_spec(r =>
    ensures
        r == formed::always_is(chosen(*of), b),
)]
pub(crate) fn always_is(b: bool, of: &Choice<bool>) -> bool {
    proof! { reveal(formed::always_is); }
    match of {
        Choice::Set(it) => *it == b,
        Choice::Open(open) => {
            let Some(all) = &open.candidates else {
                return true;
            };
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    *of == Choice::Open(*open),
                    open.candidates == Some(*all),
                    forall|k: int| 0 <= k < i ==> ((#[trigger] all@[k]) == b),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                let it = &all[i];
                if *it != b {
                    proof! {
                        reveal(formed::always_is);
                        let c = chosen(*of); assert(c->Open_0.candidates == Some(all@)); let f = |v: bool| v == b; assert(formed::always_is(c, b) == formed::always(c, f));
                        let bad = all@[i as int];
                        lemma_always(c, f, i as int);
                        assert(!(bad == b));
                    }
                    return false;
                }
                i += 1;
            }
            proof! { reveal(formed::always_is); let c = chosen(*of); assert(c->Open_0.candidates == Some(all@)); let f = |v: bool| v == b; assert(formed::always_is(c, b) == formed::always(c, f));  }
            true
        }
    }
}

/// Whether `pick` is never `pending`.
#[verus_spec(r =>
    ensures
        r == formed::never_pending(chosen(*of)),
)]
pub(crate) fn never_pending(of: &Choice<PickKind>) -> bool {
    proof! { reveal(formed::never_pending); }
    match of {
        Choice::Set(it) => !matches!(it, PickKind::Pending),
        Choice::Open(open) => {
            let Some(all) = &open.candidates else {
                return true;
            };
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    *of == Choice::Open(*open),
                    open.candidates == Some(*all),
                    forall|k: int| 0 <= k < i ==> !((#[trigger] all@[k]) is Pending),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                let it = &all[i];
                if matches!(it, PickKind::Pending) {
                    proof! {
                        reveal(formed::never_pending);
                        let c = chosen(*of); assert(c->Open_0.candidates == Some(all@)); let f = |k: PickKind| !(k is Pending); assert(formed::never_pending(c) == formed::always(c, f));
                        let bad = all@[i as int];
                        lemma_always(c, f, i as int);
                        assert(!!(bad is Pending));
                    }
                    return false;
                }
                i += 1;
            }
            proof! { reveal(formed::never_pending); let c = chosen(*of); assert(c->Open_0.candidates == Some(all@)); let f = |k: PickKind| !(k is Pending); assert(formed::never_pending(c) == formed::always(c, f));  }
            true
        }
    }
}

/// Whether a key of several values is never each of them.
#[verus_spec(r =>
    ensures
        r == always_not_each(chosen(*of)),
)]
fn never_each_of(of: &Choice<ListKey>) -> bool {
    proof! { reveal(formed::never_each); }
    match of {
        Choice::Set(it) => !matches!(it, ListKey::Each | ListKey::Every),
        Choice::Open(open) => {
            let Some(all) = &open.candidates else {
                return true;
            };
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    *of == Choice::Open(*open),
                    open.candidates == Some(*all),
                    forall|k: int| 0 <= k < i ==> !((#[trigger] all@[k]) is Each || all@[k] is Every),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                let it = &all[i];
                if matches!(it, ListKey::Each | ListKey::Every) {
                    proof! {
                        reveal(formed::never_each);
                        let c = chosen(*of); assert(c->Open_0.candidates == Some(all@)); let f = |l: ListKey| !(l is Each || l is Every); assert(always_not_each(c) == formed::always(c, f));
                        let bad = all@[i as int];
                        lemma_always(c, f, i as int);
                        assert(bad is Each || bad is Every);
                    }
                    return false;
                }
                i += 1;
            }
            proof! { reveal(formed::never_each); let c = chosen(*of); assert(c->Open_0.candidates == Some(all@)); let f = |l: ListKey| !(l is Each || l is Every); assert(always_not_each(c) == formed::always(c, f));  }
            true
        }
    }
}

/// Whether a `list_key` is never `every`.
#[verus_spec(r =>
    ensures
        r == formed::never_every(chosen(*of)),
)]
pub(crate) fn never_every(of: &Choice<ListKey>) -> bool {
    proof! { reveal(formed::never_every); }
    match of {
        Choice::Set(it) => !matches!(it, ListKey::Every),
        Choice::Open(open) => {
            let Some(all) = &open.candidates else {
                return true;
            };
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    *of == Choice::Open(*open),
                    open.candidates == Some(*all),
                    forall|k: int| 0 <= k < i ==> !((#[trigger] all@[k]) is Every),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                let it = &all[i];
                if matches!(it, ListKey::Every) {
                    proof! {
                        reveal(formed::never_every);
                        let c = chosen(*of); assert(c->Open_0.candidates == Some(all@)); let f = |l: ListKey| !(l is Every); assert(formed::never_every(c) == formed::always(c, f));
                        let bad = all@[i as int];
                        lemma_always(c, f, i as int);
                        assert(!!(bad is Every));
                    }
                    return false;
                }
                i += 1;
            }
            proof! { reveal(formed::never_every); let c = chosen(*of); assert(c->Open_0.candidates == Some(all@)); let f = |l: ListKey| !(l is Every); assert(formed::never_every(c) == formed::always(c, f));  }
            true
        }
    }
}

/// Whether a word is cut by a tokenizer that is known.
#[verus_spec(r =>
    ensures
        r == formed::always_known(named(renames_of(*own)), option_of(*of)),
)]
pub(crate) fn always_known(own: &Vec<(String, String)>, of: &Choice<String>) -> bool {
    proof! { reveal(formed::always_known); }
    match of {
        Choice::Set(it) => known_tokenizer(own, it),
        Choice::Open(open) => {
            let Some(all) = &open.candidates else {
                return true;
            };
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    *of == Choice::Open(*open),
                    open.candidates == Some(*all),
                    forall|k: int| 0 <= k < i ==> formed::known_tokenizer(named(renames_of(*own)), (#[trigger] all@[k])@),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                let it = &all[i];
                if !known_tokenizer(own, it) {
                    proof! {
                        reveal(formed::always_known);
                        let c = option_of(*of); assert(open_option_of(*open).candidates == Some(names_of(*all))); assert(c->Open_0.candidates == Some(names_of(*all))); let f = |name: Seq<char>| formed::known_tokenizer(named(renames_of(*own)), name); assert(formed::always_known(named(renames_of(*own)), c) == formed::always(c, f));
                        let bad = names_of(*all)[i as int];
                        lemma_always(c, f, i as int);
                        assert(!formed::known_tokenizer(named(renames_of(*own)), bad));
                    }
                    return false;
                }
                i += 1;
            }
            proof! { reveal(formed::always_known); let c = option_of(*of); assert(open_option_of(*open).candidates == Some(names_of(*all))); assert(c->Open_0.candidates == Some(names_of(*all))); let f = |name: Seq<char>| formed::known_tokenizer(named(renames_of(*own)), name); assert(formed::always_known(named(renames_of(*own)), c) == formed::always(c, f));  }
            true
        }
    }
}

/// Whether each row has so many terms.
#[verus_spec(r =>
    ensures
        r == formed::rows_well(rows_of(*of), many as nat),
)]
pub(crate) fn rows_well(of: &Vec<Vec<Term>>, many: usize) -> bool {
    proof! { reveal(formed::rows_well); }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] rows_of(*of)[k]).len() == many,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].len() != many {
            proof! { reveal(formed::rows_well); }
            proof! { assert(!((rows_of(*of)[i as int]).len() == many)); }
            return false;
        }
        i += 1;
    }
    proof! { reveal(formed::rows_well); }
    true
}

/// Whether no step of a scan sets a name twice.
#[verus_spec(r =>
    ensures
        r == formed::updates_well(updates_of(*of)),
)]
pub(crate) fn updates_well(of: &Vec<(Predicate, Vec<(String, Term)>)>) -> bool {
    proof! { reveal(formed::updates_well); }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> formed::each_once(formed::set_names((#[trigger] updates_of(*of)[k]).1)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !columns_once(&of[i].1) {
            proof! { reveal(formed::updates_well); }
            proof! { assert(!(formed::each_once(formed::set_names((updates_of(*of)[i as int]).1)))); }
            return false;
        }
        i += 1;
    }
    proof! { reveal(formed::updates_well); }
    true
}

/// Whether all aggregates have what they need.
#[verus_spec(r =>
    ensures
        r == each_well(aggregates_of(*of), in_window),
)]
fn each_aggregate_well(of: &Vec<Aggregate>, in_window: bool) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> formed::aggregate_well(#[trigger] aggregates_of(*of)[k], in_window),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !aggregate_well(&of[i], in_window) {
            proof! { assert(!(formed::aggregate_well(aggregates_of(*of)[i as int], in_window))); }
            return false;
        }
        i += 1;
    }
    true
}

verus! {

/// Powers of 2 multiply.
pub(crate) proof fn lemma_two_to(a: nat, b: nat)
    ensures
        two_to(a + b) == two_to(a) * two_to(b),
        two_to(a) >= 1,
    decreases a,
{
    assert(two_to(0) == 1);
    assert(1 * two_to(b) == two_to(b));
    if a > 0 {
        lemma_two_to((a - 1) as nat, b);
        assert(two_to(a) == 2 * two_to((a - 1) as nat));
        assert(two_to(a + b) == 2 * two_to((a + b - 1) as nat));
        assert(2 * (two_to((a - 1) as nat) * two_to(b)) == (2 * two_to((a - 1) as nat)) * two_to(b))
            by (nonlinear_arith);
    }
}

/// A greater one is no less.
pub(crate) proof fn lemma_grows(a: nat, b: nat)
    requires
        a <= b,
    ensures
        1 <= two_to(a) <= two_to(b),
{
    lemma_two_to(a, (b - a) as nat);
    lemma_two_to((b - a) as nat, 0);
    assert(two_to(a) * two_to((b - a) as nat) >= two_to(a)) by (nonlinear_arith)
        requires
            two_to((b - a) as nat) >= 1,
            two_to(a) >= 1,
    ;
}

/// The powers a double is cut by.
pub(crate) proof fn lemma_cuts()
    ensures
        two_to(52) == 0x10_0000_0000_0000,
        two_to(63) == 0x8000_0000_0000_0000,
        two_to(46) == 0x4000_0000_0000,
        two_to(32) == 0x1_0000_0000,
        two_to(128) == 0x1_0000_0000_0000_0000 * 0x1_0000_0000_0000_0000,
{
    reveal_with_fuel(two_to, 21);
    assert(two_to(16) == 0x1_0000);
    lemma_two_to(16, 16);
    lemma_two_to(32, 14);
    lemma_two_to(32, 20);
    lemma_two_to(32, 31);
    lemma_two_to(32, 32);
    lemma_two_to(64, 64);
    assert(two_to(64) == 0x1_0000_0000_0000_0000);
    assert(two_to(14) == 0x4000);
    assert(two_to(20) == 0x10_0000);
    lemma_two_to(16, 15);
    assert(two_to(15) == 0x8000);
    assert(two_to(31) == 0x8000_0000);
}

/// Which doubles are above 0, and which are from 0 to 100.
proof fn lemma_doubles(bits: u64)
    ensures
        scaled(bits) > 0 <==> 0 < bits < 0x8000_0000_0000_0000,
        scaled(bits) >= 0 <==> bits <= 0x8000_0000_0000_0000,
        0 <= scaled(bits) <= 100 * two_to(1074) <==> bits <= 0x4059_0000_0000_0000 || bits
            == 0x8000_0000_0000_0000,
{
    lemma_cuts();
    let b = bits as nat;
    let power = b / two_to(52) % 2048;
    let digits = b % two_to(52);
    let low = b % 0x8000_0000_0000_0000;
    assert(low == power * 0x10_0000_0000_0000 + digits && low <= b) by {
        assert(b == (b / 0x10_0000_0000_0000) * 0x10_0000_0000_0000 + digits);
    }
    lemma_two_to(46, 1028);
    let unit = two_to(1028);
    assert(100 * two_to(1074) == 0x19_0000_0000_0000 * unit) by (nonlinear_arith)
        requires
            two_to(1074) == 0x4000_0000_0000 * unit,
    ;
    lemma_grows(0, 1028);
    if power > 0 {
        let size = (0x10_0000_0000_0000 + digits) * two_to((power - 1) as nat);
        lemma_grows(0, (power - 1) as nat);
        assert(size > 0) by (nonlinear_arith)
            requires
                size == (0x10_0000_0000_0000 + digits) * two_to((power - 1) as nat),
                two_to((power - 1) as nat) >= 1,
        ;
        if power < 1029 {
            lemma_grows(power, 1028);
            assert(two_to(power) == 2 * two_to((power - 1) as nat));
            assert(size <= 0x19_0000_0000_0000 * unit) by (nonlinear_arith)
                requires
                    size == (0x10_0000_0000_0000 + digits) * two_to((power - 1) as nat),
                    digits < 0x10_0000_0000_0000,
                    2 * two_to((power - 1) as nat) <= unit,
            ;
        } else if power > 1029 {
            lemma_grows(1029, (power - 1) as nat);
            assert(two_to(1029) == 2 * unit);
            assert(size > 0x19_0000_0000_0000 * unit) by (nonlinear_arith)
                requires
                    size == (0x10_0000_0000_0000 + digits) * two_to((power - 1) as nat),
                    2 * unit <= two_to((power - 1) as nat),
                    unit >= 1,
            ;
        } else {
            assert(size == (0x10_0000_0000_0000 + digits) * unit);
            assert(size <= 0x19_0000_0000_0000 * unit <==> digits <= 0x9_0000_0000_0000)
                by (nonlinear_arith)
                requires
                    size == (0x10_0000_0000_0000 + digits) * unit,
                    unit >= 1,
            ;
        }
    } else {
        assert(digits <= 0x19_0000_0000_0000 * unit) by (nonlinear_arith)
            requires
                digits < 0x10_0000_0000_0000,
                unit >= 1,
        ;
    }
}

} // verus!

/// Whether a step leads to a next point.
#[verus_spec(r =>
    ensures
        r == formed::leads_on(value_of(*of)),
)]
pub(crate) fn leads_on(of: &Value) -> bool {
    match of {
        Value::Int(n) | Value::Duration(n) => *n > 0,
        Value::Real(bits) => {
            proof! { lemma_doubles(*bits); }
            0 < *bits && *bits < 0x8000_0000_0000_0000
        }
        _ => false,
    }
}

/// Whether a number is 0 at least.
#[verus_spec(r =>
    requires
        *of is Int || *of is Real,
    ensures
        r == (fraction(value_of(*of)).0 >= 0),
)]
pub(crate) fn from_nothing(of: &Value) -> bool {
    match of {
        Value::Int(n) => *n >= 0,
        Value::Real(bits) => {
            proof! { lemma_doubles(*bits); }
            *bits <= 0x8000_0000_0000_0000
        }
        _ => false,
    }
}

/// Whether a percentile is one: from 0 to 100.
#[verus_spec(r =>
    ensures
        r == formed::is_percent(value_of(*of)),
)]
pub(crate) fn is_percent(of: &Value) -> bool {
    proof! { reveal(formed::is_percent); }
    match of {
        Value::Int(n) => 0 <= *n && *n <= 100,
        Value::Real(bits) => {
            proof! { lemma_doubles(*bits); }
            *bits <= 0x4059_0000_0000_0000 || *bits == 0x8000_0000_0000_0000
        }
        _ => false,
    }
}

/// Whether a tokenizer is one the module has, or the specification names.
#[verus_spec(r =>
    ensures
        r == formed::known_tokenizer(named(renames_of(*own)), name@),
)]
fn known_tokenizer(own: &Vec<(String, String)>, name: &str) -> bool {
    proof! { reveal(formed::known_tokenizer); }
    if name == "letters_digits"
        || name == "ascii"
        || name == "letters_digits_underscore"
        || name == "not_space"
        || name == "uax29"
    {
        return true;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= own@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] own@[k]).0@ != name@,
        decreases own@.len() - i,
    ))]
    while i < own.len() {
        if own[i].0.as_str() == name {
            proof! {
                reveal(formed::known_tokenizer);
                lemma_has(renames_of(*own), name@, i as int);
            }
            return true;
        }
        i += 1;
    }
    proof! { lemma_has_not(renames_of(*own), name@); }
    false
}

verus! {

/// A name that stands in a list is one of its names.
pub(crate) proof fn lemma_has<T>(of: Seq<(Seq<char>, T)>, name: Seq<char>, i: int)
    requires
        0 <= i < of.len(),
        of[i].0 == name,
    ensures
        named(of).contains_key(name),
{
    let names = Seq::new(of.len(), |i: int| of[i].0);
    assert(names[i] == name);
    assert(names.to_set().contains(name));
}

/// One that doesn't is not.
pub(crate) proof fn lemma_has_not<T>(of: Seq<(Seq<char>, T)>, name: Seq<char>)
    requires
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != name,
    ensures
        !named(of).contains_key(name),
{
    let names = Seq::new(of.len(), |i: int| of[i].0);
    if names.to_set().contains(name) {
        let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
        assert(of[i].0 == name);
    }
}

} // verus!

/// Whether an aggregate has what it needs.
#[verus_spec(r =>
    ensures
        r == formed::aggregate_well(aggregate_of(*of), in_window),
)]
fn aggregate_well(of: &Aggregate, in_window: bool) -> bool {
    match &of.agg {
        Agg::Count => true,
        Agg::RowNumber | Agg::Rank => in_window && of.condition.is_none(),
        Agg::Lag(n) | Agg::Lead(n) => {
            in_window && *n > 0 && of.of.is_some() && of.condition.is_none()
        }
        Agg::First | Agg::Last => of.of.is_some() && of.order.is_some(),
        Agg::Percentile(p, _) => of.of.is_some() && is_percent(p),
        _ => of.of.is_some(),
    }
}

/// Whether all of some aggregates have.
#[verus_spec(r =>
    ensures
        r == formed::aggregates_well(aggregates_of(*of), in_window),
)]
pub(crate) fn aggregates_well(of: &Vec<Aggregate>, in_window: bool) -> bool {
    proof! { reveal(formed::aggregates_well); }
    each_aggregate_well(of, in_window) && aggregates_once(of)
}

/// "`missing_key` is required where there is a key."
#[verus_spec(r =>
    ensures
        (r && formed::is_listed(chosen(of.list))) == formed::keyed_well(keyed_of(*of)),
)]
pub(crate) fn keyed_well(of: &Keyed) -> bool {
    of.terms.is_empty() || of.missing.is_some()
}

/// Whether the candidates of an open `list_key` are listed.
#[verus_spec(r =>
    ensures
        r == formed::is_listed(chosen(*of)),
)]
pub(crate) fn is_listed(of: &Choice<ListKey>) -> bool {
    match of {
        Choice::Set(_) => true,
        Choice::Open(open) => open.candidates.is_some(),
    }
}

/// "`each`, on `group`, `join` and `sequence` only."
#[verus_spec(r =>
    ensures
        r == formed::never_each(keyed_of(*of)),
)]
pub(crate) fn never_each(of: &Keyed) -> bool {
    proof! { reveal(formed::never_each); }
    never_each_of(&of.list)
}

/// Whether a constant's numbers fit their types.
#[verus_spec(r =>
    ensures
        r == formed::in_range(value_of(*of)),
    decreases *of,
)]
pub(crate) fn in_range(of: &Value) -> bool {
    match of {
        Value::Ip(six, n) => {
            proof! { lemma_cuts(); }
            *six || *n < 0x1_0000_0000
        }
        Value::List(all) => all_in_range(all),
        Value::Map(all) => map_in_range(all),
        _ => true,
    }
}

/// Whether those of a list do.
#[verus_spec(r =>
    ensures
        r == formed::in_range(Means::List(values_of(*of))),
    decreases *of,
)]
fn all_in_range(of: &Vec<Value>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> formed::in_range(#[trigger] values_of(*of)[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !in_range(&of[i]) {
            proof! {
                let items = values_of(*of);

                assert(items[i as int] == value_of(of@[i as int]));
                lemma_not_in_range(items, i as int);
            }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether those of a map do, and its names are in order.
#[verus_spec(r =>
    ensures
        r == formed::in_range(Means::Map(record_of(*of))),
    decreases *of,
)]
fn map_in_range(of: &Vec<(String, Value)>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> formed::in_range((#[trigger] record_of(*of)[k]).1),
            forall|j: int, k: int| 0 <= j < k < i
                ==> texts((#[trigger] record_of(*of)[j]).0, (#[trigger] record_of(*of)[k]).0) is Before,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !in_range(&of[i].1) {
            proof! { assert(!formed::in_range(record_of(*of)[i as int].1)); }
            return false;
        }
        if i > 0 && !matches!(compare(&of[i - 1].0, &of[i].0), Ordering::Less) {
            proof! {
                let all = record_of(*of);
                assert(!(texts(all[i - 1].0, all[i as int].0) is Before));
            }
            return false;
        }
        proof! {
            let all = record_of(*of);
            assert forall|j: int| 0 <= j < i implies texts((#[trigger] all[j]).0, all[i as int].0) is Before by {
                if j < i - 1 {
                    lemma_before(all[j].0, all[i - 1].0, all[i as int].0);
                }
            }
        }
        i += 1;
    }
    true
}

verus! {

/// A list with one that doesn't fit doesn't.
proof fn lemma_not_in_range(of: Seq<Means>, i: int)
    requires
        0 <= i < of.len(),
        !formed::in_range(of[i]),
    ensures
        !formed::in_range(Means::List(of)),
{
    reveal_with_fuel(formed::in_range, 2);
    let whole = Means::List(of);
    assert(whole->List_0[i] == of[i]);
}

/// What comes before one that comes before another comes before that.
proof fn lemma_before(a: Seq<char>, b: Seq<char>, c: Seq<char>)
    requires
        texts(a, b) is Before,
        texts(b, c) is Before,
    ensures
        texts(a, c) is Before,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        if a[0] == b[0] && b[0] == c[0] {
            lemma_before(a.skip(1), b.skip(1), c.skip(1));
        }
    }
}

} // verus!

/// The same for the names of plans.
#[verus_spec(r =>
    ensures
        r == formed::each_once(first_names(named_plans_of(*of))),
)]
pub(crate) fn plans_once(of: &Vec<(String, Plan)>) -> bool {
    proof! { reveal(formed::each_once); }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            first_names(named_plans_of(*of)).len() == of@.len(),
            forall|a: int, b: int| 0 <= a < b < j ==> #[trigger] first_names(named_plans_of(*of))[a] != #[trigger] first_names(named_plans_of(*of))[b],
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j < of@.len(),
                first_names(named_plans_of(*of)).len() == of@.len(),
                forall|a: int| 0 <= a < i ==> #[trigger] first_names(named_plans_of(*of))[a] != first_names(named_plans_of(*of))[j as int],
            decreases j - i,
        ))]
        while i < j {
            if of[i].0.as_str() == of[j].0.as_str() {
                proof! {
                    reveal(formed::each_once);
                    assert(first_names(named_plans_of(*of))[i as int] == first_names(named_plans_of(*of))[j as int]);
                }
                return false;
            }
            i += 1;
        }
        j += 1;
    }
    proof! { reveal(formed::each_once); }
    true
}

/// The same for the names of tokenizers.
#[verus_spec(r =>
    ensures
        r == formed::each_once(first_names(renames_of(*of))),
)]
pub(crate) fn tokenizers_once(of: &Vec<(String, String)>) -> bool {
    proof! { reveal(formed::each_once); }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            first_names(renames_of(*of)).len() == of@.len(),
            forall|a: int, b: int| 0 <= a < b < j ==> #[trigger] first_names(renames_of(*of))[a] != #[trigger] first_names(renames_of(*of))[b],
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j < of@.len(),
                first_names(renames_of(*of)).len() == of@.len(),
                forall|a: int| 0 <= a < i ==> #[trigger] first_names(renames_of(*of))[a] != first_names(renames_of(*of))[j as int],
            decreases j - i,
        ))]
        while i < j {
            if of[i].0.as_str() == of[j].0.as_str() {
                proof! {
                    reveal(formed::each_once);
                    assert(first_names(renames_of(*of))[i as int] == first_names(renames_of(*of))[j as int]);
                }
                return false;
            }
            i += 1;
        }
        j += 1;
    }
    proof! { reveal(formed::each_once); }
    true
}

/// Whether a new name stands with the first of its column's.
#[verus_spec(r =>
    requires
        i < of@.len(),
    ensures
        r == (first_at(renames_of(*of), renames_of(*of)[i as int].0) == i),
)]
fn is_first(of: &Vec<(String, String)>, i: usize) -> bool {
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= i < of@.len(),
            renames_of(*of).len() == of@.len(),
            forall|a: int| 0 <= a < k ==> (#[trigger] renames_of(*of)[a]).0 != renames_of(*of)[i as int].0,
        decreases i - k,
    ))]
    while k < i {
        if of[k].0.as_str() == of[i].0.as_str() {
            proof! {
                lemma_first_at(renames_of(*of), renames_of(*of)[i as int].0);
                assert(renames_of(*of)[k as int].0 == renames_of(*of)[i as int].0);
            }
            return false;
        }
        k += 1;
    }
    proof! { lemma_first_at(renames_of(*of), renames_of(*of)[i as int].0); }
    true
}

/// Whether no two columns get one name.
#[verus_spec(r =>
    ensures
        r == formed::apart(named(renames_of(*of))),
)]
pub(crate) fn renames_apart(of: &Vec<(String, String)>) -> bool {
    proof_decl! { let ghost all = renames_of(*of); }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            all == renames_of(*of),
            all.len() == of@.len(),
            forall|a: int, b: int| 0 <= a < b < j && first_at(all, all[a].0) == a && first_at(all, all[b].0) == b
                && (#[trigger] all[a]).1 == (#[trigger] all[b]).1 ==> all[a].0 == all[b].0,
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j < of@.len(),
                all == renames_of(*of),
                all.len() == of@.len(),
                forall|a: int| 0 <= a < i && first_at(all, all[a].0) == a && first_at(all, all[j as int].0) == j
                    && (#[trigger] all[a]).1 == all[j as int].1 ==> all[a].0 == all[j as int].0,
            decreases j - i,
        ))]
        while i < j {
            if of[i].1.as_str() == of[j].1.as_str()
                && of[i].0.as_str() != of[j].0.as_str()
                && is_first(of, i)
                && is_first(of, j)
            {
                proof! {
                    lemma_has(all, all[i as int].0, i as int);
                    lemma_has(all, all[j as int].0, j as int);
                    let names = named(all);
                    assert(names[all[i as int].0] == all[i as int].1);
                    assert(names[all[j as int].0] == all[j as int].1);
                }
                return false;
            }
            i += 1;
        }
        j += 1;
    }
    proof! {
        let names = named(all);
        assert forall|a: Seq<char>, b: Seq<char>| names.contains_key(a) && names.contains_key(b)
            && #[trigger] names[a] == #[trigger] names[b] implies a == b by {
            lemma_first_at(all, a);
            lemma_first_at(all, b);
            if first_at(all, a) < 0 {
                lemma_has_not(all, a);
            }
            if first_at(all, b) < 0 {
                lemma_has_not(all, b);
            }
        }
    }
    true
}

verus! {

/// The names of what is named.
pub open spec fn first_names<T>(of: Seq<(Seq<char>, T)>) -> Seq<Seq<char>> {
    of.map_values(|x: (Seq<char>, T)| x.0)
}

/// Where each name stands once, a name leads to what it stands with.
pub(crate) proof fn lemma_named<T>(of: Seq<(Seq<char>, T)>)
    requires
        formed::each_once(first_names(of)),
    ensures
        forall|i: int|
            0 <= i < of.len() ==> named(of).contains_key((#[trigger] of[i]).0) && named(of)[of[i].0]
                == of[i].1,
        forall|name: Seq<char>| #[trigger]
            named(of).contains_key(name) ==> exists|i: int|
                0 <= i < of.len() && (#[trigger] of[i]).0 == name,
        named(of).dom().len() == of.len(),
{
    reveal(formed::each_once);
    let names = first_names(of);
    assert(names =~= Seq::new(of.len(), |i: int| of[i].0));
    assert forall|i: int| 0 <= i < of.len() implies named(of).contains_key((#[trigger] of[i]).0)
        && named(of)[of[i].0] == of[i].1 by {
        lemma_has(of, of[i].0, i);
        lemma_first_at(of, of[i].0);
        let j = first_at(of, of[i].0);
        assert(names[i] == names[j]);
    }
    assert forall|name: Seq<char>| #[trigger] named(of).contains_key(name) implies exists|i: int|
        0 <= i < of.len() && (#[trigger] of[i]).0 == name by {
        if !exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0 == name {
            lemma_has_not(of, name);
        }
    }
    assert(names.no_duplicates());
    names.unique_seq_to_set();
    assert(named(of).dom() =~= names.to_set());
}

} // verus!
