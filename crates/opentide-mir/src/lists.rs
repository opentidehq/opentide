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
use crate::keyed::again;
use crate::stand::{same_key, stand};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};

/// Those that are not `missing`.
#[verus_spec(r =>
    ensures
        values_of(r) == formal::present(values_of(*of)),
)]
pub fn present(of: &Vec<Value>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::new();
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

/// Whether some values hold one, as a key.
#[verus_spec(r =>
    ensures
        r == has_key(values_of(*of), value_of(*one)),
)]
fn holds(of: &Vec<Value>, one: &Value) -> bool {
    first_like(of, one).is_some()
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
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    proof! { assert(values_of(out) =~= formal::different(all.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            values_of(out) == formal::different(all.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost was = values_of(out); }
        proof! {
            let next = all.take(i + 1);
            assert(next.drop_last() =~= all.take(i as int));
            assert(next.last() == value_of(of@[i as int]));
        }
        if !holds(&out, &of[i]) {
            out.push(again(&of[i]));
            proof! { assert(values_of(out) =~= was.push(all[i as int])); }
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

/// Puts one more value in its place among some already in order.
#[verus_spec(
    ensures
        values_of(*final(of)) == formal::placed(values_of(*old(of)), value_of(one), by_key()),
)]
fn place(of: &mut Vec<Value>, one: Value) {
    let mut at = of.len();
    proof_decl! { let ghost (all, x) = (values_of(*of), value_of(one)); }
    proof! {
        assert(all.take(at as int) =~= all);
        assert(formal::placed(all, x, by_key()) + all.skip(at as int)
            =~= formal::placed(all, x, by_key()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            x == value_of(one),
            formal::placed(all.take(at as int), x, by_key()) + all.skip(at as int)
                == formal::placed(all, x, by_key()),
        ensures
            at == 0 || !(by_key()(all[at - 1], x) is After),
        decreases at,
    ))]
    while at > 0 {
        proof! { assert(all[at - 1] == value_of(of@[at - 1])); }
        if !matches!(stand(&of[at - 1], &one), Ordering::Greater) {
            break;
        }
        proof! {
            let some = all.take(at as int);
            assert(some.drop_last() =~= all.take(at - 1));
            let less = formal::placed(all.take(at - 1), x, by_key());
            assert(less.push(all[at - 1]) + all.skip(at as int) =~= less + all.skip(at - 1));
        }
        at -= 1;
    }
    proof_decl! { let ghost was = of@; }
    of.insert(at, one);
    proof! {
        assert(of@ == was.insert(at as int, one));
        assert(values_of(*of) =~= all.take(at as int).push(x) + all.skip(at as int));
    }
}

/// The values in order, those tied as they stood.
#[verus_spec(r =>
    ensures
        values_of(r) == formal::sorted(values_of(*of), by_key()),
)]
pub fn list_sort(of: &Vec<Value>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    proof! { assert(values_of(out) =~= formal::sorted(all.take(0), by_key())); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            values_of(out) == formal::sorted(all.take(i as int), by_key()),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            let next = all.take(i + 1);
            assert(next.drop_last() =~= all.take(i as int));
            assert(next.last() == value_of(of@[i as int]));
        }
        place(&mut out, again(&of[i]));
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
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
