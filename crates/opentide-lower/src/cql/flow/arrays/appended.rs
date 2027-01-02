//! `array:append()` on an array held as fields: fields set as the lowering sets them are
//! the event that `rows::array_append` states, for every event whose array has a gap in
//! the elements that are read. The nodes of the lowering are not shown to set them yet.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::stages::Asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{array_append, reads, written};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, nth, there};
#[cfg(verus_keep_ghost)]
use super::super::sort_names::lemma_digits_apart;

verus! {

/// Two places of an array have two names.
pub proof fn lemma_places_apart(array: Text, a: nat, b: nat)
    requires
        nth(array, a) == nth(array, b),
    ensures
        a == b,
{
    let (x, y) = (nth(array, a), nth(array, b));
    let head = array.len() as int + 1;
    assert(x.subrange(head, x.len() - 1) =~= super::super::super::stages::digits(a));
    assert(y.subrange(head, y.len() - 1) =~= super::super::super::stages::digits(b));
    lemma_digits_apart(a, b);
}

/// What the expressions give of an event, those without a value left out.
pub open spec fn new_of(x: Event, values: Seq<spec_fn(Event) -> Value>) -> Seq<Value> {
    values.map_values(|v: spec_fn(Event) -> Value| v(x)).filter(|v: Value| there(v))
}

/// What the lowering leaves at place `k`: element `k - n` of the new values where that
/// is one of them, `n` being the first missing index, else what stood there.
pub open spec fn at_place(x: Event, array: Text, n: nat, new: Seq<Value>, k: nat) -> Value {
    if n <= k < n + new.len() {
        new[k - n]
    } else {
        x(nth(array, k))
    }
}

/// Whether a name is that of one of the first places of an array.
pub open spec fn one_of(array: Text, reach: nat, name: Text) -> bool {
    exists|k: nat| k < reach && name == #[trigger] nth(array, k)
}

/// An event whose places up to `reach` are set so, and whose other fields stay, is the
/// one that the page states, where the new values end within `reach`.
pub proof fn lemma_appended(
    q: Asked,
    x: Event,
    y: Event,
    array: Text,
    values: Seq<spec_fn(Event) -> Value>,
    n: nat,
    reach: nat,
)
    requires
        forall|i: nat| i < n ==> there(x(#[trigger] nth(array, i))),
        !there(x(nth(array, n))),
        n + new_of(x, values).len() <= reach,
        forall|k: nat|
            k < reach ==> y(#[trigger] nth(array, k)) == at_place(
                x,
                array,
                n,
                new_of(x, values),
                k,
            ),
        forall|name: Text| !one_of(array, reach, name) ==> #[trigger] y(name) == x(name),
    ensures
        array_append(q, x, array, values, y),
{
    let new = new_of(x, values);
    let old = Seq::new(n, |i: int| x(nth(array, i as nat)));
    assert(reads(x, array, old));
    let made = written(x, array, n, new, true);
    assert forall|name: Text| #[trigger] y(name) == made(name) by {
        if exists|i: nat| i < new.len() && name == #[trigger] nth(array, n + i) {
            let i = choose|i: nat| i < new.len() && name == #[trigger] nth(array, n + i);
            assert(name == nth(array, n + i));
            assert(y(nth(array, n + i)) == new[i as int]);
        } else if one_of(array, reach, name) {
            let k = choose|k: nat| k < reach && name == #[trigger] nth(array, k);
            if n <= k < n + new.len() {
                assert(name == nth(array, n + (k - n) as nat));
            }
            assert(y(nth(array, k)) == x(nth(array, k)));
        }
    }
    assert(y =~= made);
    assert(array_append(q, x, array, values, y));
}

} // verus!
