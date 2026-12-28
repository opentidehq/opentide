//! Functions of lists (specs/mir.md, "Functions").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::has_key;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Value as Means, key, keys};

#[cfg(verus_keep_ghost)]
use crate::double::ordering;
#[cfg(verus_keep_ghost)]
use crate::grouping::ints_of;
#[cfg(verus_keep_ghost)]
use crate::key_order::{lemma_chain, lemma_turn};
use crate::keyed::again;
use crate::sorted_keys::place_of;
#[cfg(verus_keep_ghost)]
use crate::sorted_keys::{Keys, lemma_alone, lemma_more_sorted, sorts};
#[cfg(verus_keep_ghost)]
use crate::sorting::below;
use crate::sorting::{Stands, numbers_in_order};
use crate::stand::{same_key, stand};
#[cfg(verus_keep_ghost)]
use crate::standing::lemma_sorted;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};

/// Those that are not `missing`.
#[verus_spec(r =>
    ensures
        values_of(r) == formal::present(values_of(*of)),
)]
pub fn present(of: &Vec<Value>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    proof! {
        reveal(Seq::filter);
        assert(values_of(out) =~= formal::present(all.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            values_of(out) == formal::present(all.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost was = values_of(out); }
        proof! {
            reveal(Seq::filter);
            let next = all.take(i + 1);
            assert(next.drop_last() =~= all.take(i as int));
            assert(next.last() == value_of(of@[i as int]));
        }
        if !matches!(of[i], Value::Missing) {
            out.push(again(&of[i]));
            proof! { assert(values_of(out) =~= was.push(all[i as int])); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// How many values are there, without a copy of them.
#[verus_spec(r =>
    ensures
        r == formal::present(values_of(*of)).len(),
)]
pub(crate) fn how_many_present(of: &Vec<Value>) -> usize {
    let mut many: usize = 0;
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    proof! {
        reveal(Seq::filter);
        assert(formal::present(all.take(0)).len() == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            many <= i,
            all == values_of(*of),
            all.len() == of@.len(),
            many == formal::present(all.take(i as int)).len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            reveal(Seq::filter);
            let next = all.take(i + 1);
            assert(next.drop_last() =~= all.take(i as int));
            assert(next.last() == value_of(of@[i as int]));
        }
        if !matches!(of[i], Value::Missing) {
            many += 1;
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    many
}

/// Where a value first stands among some, as a key.
#[verus_spec(r =>
    ensures
        match r {
            Some(at) => at < of@.len() && formal::position_of(values_of(*of), value_of(*one), 0) == int_value(at as int),
            None => formal::position_of(values_of(*of), value_of(*one), 0) is Missing,
        },
        r is Some == has_key(values_of(*of), value_of(*one)),
)]
pub(crate) fn first_like(of: &Vec<Value>, one: &Value) -> Option<usize> {
    let mut i: usize = 0;
    proof_decl! { let ghost (all, wanted) = (values_of(*of), value_of(*one)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            wanted == value_of(*one),
            all.len() == of@.len(),
            formal::position_of(all, wanted, 0) == formal::position_of(all, wanted, i as nat),
            forall|k: int| 0 <= k < i ==> key(#[trigger] all[k]) != key(wanted),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(all[i as int] == value_of(of@[i as int])); }
        if same_key(&of[i], one) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The values "without repeats", the first of each kept.
#[verus_spec(r =>
    ensures
        values_of(r) == formal::different(values_of(*of)),
)]
pub fn list_distinct(of: &Vec<Value>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::new();
    let mut sorted: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    proof! { assert(values_of(out) =~= formal::different(all.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            values_of(out) == formal::different(all.take(i as int)),
            sorts(sorted@, out.keys()),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost was = values_of(out); }
        proof! {
            let next = all.take(i + 1);
            assert(next.drop_last() =~= all.take(i as int));
            assert(next.last() == value_of(of@[i as int]));
        }
        let count = out.len();
        let (place, found) = place_of(&sorted, &out, &of[i]);
        proof! {
            let one = all[i as int];
            assert(has_key(was, one) == found) by {
                if found {
                    let g = sorted@[place as int] as int;
                    assert(was[g] == value_of(out@[g]));
                }
                assert forall|g: int| 0 <= g < was.len() && !found implies key(#[trigger] was[g])
                    != key(one) by {
                    assert(was[g] == value_of(out@[g]));
                    lemma_alone(sorted@, out.keys(), key(one), place as int, found, g);
                }
            }
        }
        if !found {
            proof_decl! { let ghost before = out.keys(); }
            proof! { lemma_more_sorted(sorted@, before, key(all[i as int]), place as int); }
            sorted.insert(place, count);
            out.push(again(&of[i]));
            proof! {
                assert(values_of(out) =~= was.push(all[i as int]));
                assert(out.keys() =~= before.push(key(all[i as int])));
            }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

verus! {

/// How a list is put in order.
pub open(crate) spec fn by_key() -> spec_fn(Means, Means) -> Order {
    |a: Means, b: Means| keys(key(a), key(b))
}

} // verus!

verus! {

/// Values in the order of their keys.
struct ByKey<'a> {
    /// The values.
    all: &'a Vec<Value>,
}

impl Stands for ByKey<'_> {
    closed spec fn by(&self) -> spec_fn(int, int) -> Order {
        |i: int, j: int| by_key()(value_of(self.all@[i]), value_of(self.all@[j]))
    }

    closed spec fn many(&self) -> nat {
        self.all@.len()
    }

    closed spec fn whole(&self) -> bool {
        true
    }

    proof fn lemma_order(&self, i: int, j: int, k: int) {
        let key_at = |i: int| key(value_of(self.all@[i]));
        lemma_chain(key_at(i), key_at(j), key_at(k));
        lemma_turn(key_at(i), key_at(j));
    }

    fn stands(&self, i: usize, j: usize) -> (r: Ordering) {
        stand(&self.all[i], &self.all[j])
    }
}

} // verus!

/// The values in order, those tied as they stood.
#[verus_spec(r =>
    ensures
        values_of(r) == formal::sorted(values_of(*of), by_key()),
)]
pub fn list_sort(of: &Vec<Value>) -> Vec<Value> {
    let by = ByKey { all: of };
    let found = numbers_in_order(&by, of.len());
    let mut out: Vec<Value> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = values_of(*of);
        let ghost there = ints_of(found@).map_values(|i: int| all[i]);
    }
    proof! {
        assert(all.take(all.len() as int) =~= all);
        assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() implies by_key()(all[i], all[j])
            == #[trigger] by.by()(i, j) by {
            assert(all[i] == value_of(of@[i]) && all[j] == value_of(of@[j]));
        }
        lemma_sorted(all, by_key(), by.by(), all.len());
        assert(values_of(out) =~= there.take(0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            below(ints_of(found@), of@.len() as int),
            there == ints_of(found@).map_values(|i: int| all[i]),
            values_of(out) == there.take(i as int),
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        proof_decl! { let ghost was = values_of(out); }
        proof! { assert(ints_of(found@)[i as int] == found@[i as int]); }
        out.push(again(&of[found[i]]));
        proof! {
            assert(there[i as int] == value_of(of@[found@[i as int] as int]));
            assert(values_of(out) =~= was.push(there[i as int]));
            assert(there.take(i as int + 1) =~= there.take(i as int).push(there[i as int]));
        }
        i += 1;
    }
    proof! { assert(there.take(i as int) =~= there); }
    out
}

/// The least of some values, or the greatest; the first of those tied.
#[verus_spec(r =>
    ensures
        value_of(r) == formal::extreme(values_of(*of), greatest),
)]
pub fn extreme(of: &Vec<Value>, greatest: bool) -> Value {
    if of.is_empty() {
        return Value::Missing;
    }
    let mut best: usize = 0;
    let mut i: usize = 1;
    proof_decl! { let ghost all = values_of(*of); }
    proof! {
        assert(all.take(1).len() == 1);
        assert(all.take(1)[0] == value_of(of@[0]));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= of@.len(),
            best < i,
            all == values_of(*of),
            all.len() == of@.len(),
            value_of(of@[best as int]) == formal::extreme(all.take(i as int), greatest),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            let next = all.take(i + 1);
            assert(next.drop_last() =~= all.take(i as int));
            assert(next.last() == value_of(of@[i as int]));
        }
        let better = match stand(&of[i], &of[best]) {
            Ordering::Greater => greatest,
            Ordering::Less => !greatest,
            Ordering::Equal => false,
        };
        if better {
            best = i;
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    again(&of[best])
}

/// So many elements from a place, which counts from the end when it is below
/// 0; all that follow when it says none.
#[verus_spec(r =>
    ensures
        values_of(r) == formal::slice(
            values_of(*of),
            start as int,
            match count {
                Some(n) => Some(n as int),
                None => None,
            },
        ),
)]
pub fn slice(of: &Vec<Value>, start: i64, count: Option<i64>) -> Vec<Value> {
    let size = of.len();
    let all = size as i128;
    let from = i128::from(start) + if start < 0 { all } else { 0 };
    let from = if from < 0 {
        0
    } else if from > all {
        all
    } else {
        from
    };
    let to = match count {
        Some(n) => {
            let n = i128::from(n);
            if from + n < all {
                if n < 0 { from } else { from + n }
            } else {
                all
            }
        }
        None => all,
    };
    #[expect(clippy::cast_sign_loss, reason = "both lie in the list")]
    let (from, to) = (from as usize, to as usize);
    let mut out: Vec<Value> = Vec::with_capacity(to - from);
    let mut i = from;
    proof_decl! { let ghost every = values_of(*of); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            every == values_of(*of),
            every.len() == of@.len(),
            values_of(out) =~= every.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        proof_decl! { let ghost was = values_of(out); }
        out.push(again(&of[i]));
        proof! { assert(values_of(out) =~= was.push(every[i as int])); }
        i += 1;
    }
    out
}
