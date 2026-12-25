//! Rows and values in an order (specs/mir.md, "Keys, order and frames"), by
//! the values of the order's terms.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{placed, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, as_keys, places};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, keys, then, turned as formal_turned};
use opentide_semantics::words::{Dir, Place};

#[cfg(verus_keep_ghost)]
use crate::double::ordering;
#[cfg(verus_keep_ghost)]
use crate::grouping::ints_of;
#[cfg(verus_keep_ghost)]
use crate::keyed::lists_of;
#[cfg(verus_keep_ghost)]
use crate::stand::key_of;
use crate::stand::stand;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};

/// How a part of an order runs, and where a missing value stands in it.
pub(crate) type Way = (Dir, Place);

verus! {

/// How two keys stand in a part of an order.
pub open(crate) spec fn stands_here(way: Way, a: Key, b: Key) -> Order {
    match (a is Missing, b is Missing) {
        (true, true) => Order::Tied,
        (true, false) => if way.1 is First {
            Order::Before
        } else {
            Order::After
        },
        (false, true) => if way.1 is First {
            Order::After
        } else {
            Order::Before
        },
        (false, false) => if way.0 is Desc {
            formal_turned(keys(a, b))
        } else {
            keys(a, b)
        },
    }
}

/// How two places stand, by the first `n` parts.
pub open(crate) spec fn stands(ways: Seq<Way>, a: Seq<Key>, b: Seq<Key>, n: nat) -> Order
    decreases n,
{
    if n == 0 || n > ways.len() {
        Order::Tied
    } else {
        then(stands(ways, a, b, (n - 1) as nat), stands_here(ways[n - 1], a[n - 1], b[n - 1]))
    }
}

/// Whether an order runs these ways.
pub open(crate) spec fn runs(order: Seq<By>, ways: Seq<Way>) -> bool {
    order.len() == ways.len() && forall|i: int|
        0 <= i < ways.len() ==> (#[trigger] order[i]).dir == ways[i].0 && order[i].missing
            == ways[i].1
}

/// Then two places stand so.
pub(crate) proof fn lemma_stands(order: Seq<By>, ways: Seq<Way>, a: Seq<Key>, b: Seq<Key>, n: nat)
    requires
        runs(order, ways),
    ensures
        places(order, a, b, n) == stands(ways, a, b, n),
    decreases n,
{
    if 0 < n <= ways.len() {
        lemma_stands(order, ways, a, b, (n - 1) as nat);
        assert(order[n - 1].dir == ways[n - 1].0);
    }
}

/// How the places with two numbers stand.
pub open(crate) spec fn by_place(ways: Seq<Way>, all: Seq<Seq<Key>>) -> spec_fn(int, int) -> Order {
    |i: int, j: int| stands(ways, all[i], all[j], ways.len())
}

/// The places, to the definition.
pub open(crate) spec fn places_of(of: Seq<Vec<Value>>) -> Seq<Seq<Key>> {
    of.map_values(|v: Vec<Value>| as_keys(values_of(v)))
}

/// The first `n` numbers.
pub open(crate) spec fn first(n: nat) -> Seq<int> {
    Seq::new(n, |i: int| i)
}

/// Whether every number is below `n`.
pub open(crate) spec fn below(of: Seq<int>, n: int) -> bool {
    forall|k: int| 0 <= k < of.len() ==> 0 <= #[trigger] of[k] < n
}

/// What stands at numbers goes where these go.
proof fn lemma_placed<T>(
    items: Seq<T>,
    by: spec_fn(T, T) -> Order,
    of: spec_fn(int, int) -> Order,
    some: Seq<int>,
    x: int,
)
    requires
        below(some, items.len() as int),
        0 <= x < items.len(),
        forall|i: int, j: int|
            0 <= i < items.len() && 0 <= j < items.len() ==> by(items[i], items[j])
                == #[trigger] of(i, j),
    ensures
        placed(some.map_values(|i: int| items[i]), items[x], by) == placed(some, x, of).map_values(
            |i: int| items[i],
        ),
        below(placed(some, x, of), items.len() as int),
    decreases some.len(),
{
    let there = |i: int| items[i];
    let all = some.map_values(there);
    if some.len() > 0 && of(some.last(), x) is After {
        lemma_placed(items, by, of, some.drop_last(), x);
        assert(all.drop_last() =~= some.drop_last().map_values(there));
        assert(placed(some.drop_last(), x, of).push(some.last()).map_values(there) =~= placed(
            some.drop_last(),
            x,
            of,
        ).map_values(there).push(all.last()));
    } else {
        if some.len() > 0 {
            assert(all.last() == items[some.last()]);
        }
        assert(some.push(x).map_values(there) =~= all.push(items[x]));
    }
}

/// Some items in order are the items at their numbers in order.
pub(crate) proof fn lemma_sorted<T>(
    items: Seq<T>,
    by: spec_fn(T, T) -> Order,
    of: spec_fn(int, int) -> Order,
    n: nat,
)
    requires
        n <= items.len(),
        forall|i: int, j: int|
            0 <= i < items.len() && 0 <= j < items.len() ==> by(items[i], items[j])
                == #[trigger] of(i, j),
    ensures
        sorted(items.take(n as int), by) == sorted(first(n), of).map_values(|i: int| items[i]),
        below(sorted(first(n), of), items.len() as int),
    decreases n,
{
    if n == 0 {
        assert(sorted(first(0), of).map_values(|i: int| items[i]) =~= items.take(0));
    } else {
        let m = (n - 1) as nat;
        lemma_sorted(items, by, of, m);
        assert(first(n).drop_last() =~= first(m));
        assert(items.take(n as int).drop_last() =~= items.take(m as int));
        lemma_placed(items, by, of, sorted(first(m), of), m as int);
    }
}

} // verus!

/// Whether a value is missing as a key: a list of one value is that value.
#[verus_spec(r =>
    ensures
        r == (key_of(*of) is Missing),
    decreases *of,
)]
fn is_missing(of: &Value) -> bool {
    match of {
        Value::Missing => true,
        Value::List(all) if all.len() == 1 => {
            proof! { assert(values_of(*all)[0] == value_of(all@[0])); }
            is_missing(&all[0])
        }
        _ => false,
    }
}

/// How two keys stand in a part of an order.
#[verus_spec(r =>
    ensures
        r == ordering(stands_here(way, key_of(*a), key_of(*b))),
)]
fn stand_here(way: Way, a: &Value, b: &Value) -> Ordering {
    let first = matches!(way.1, Place::First);
    match (is_missing(a), is_missing(b)) {
        (true, true) => Ordering::Equal,
        (true, false) => {
            if first {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        }
        (false, true) => {
            if first {
                Ordering::Greater
            } else {
                Ordering::Less
            }
        }
        (false, false) => {
            let found = stand(a, b);
            match way.0 {
                Dir::Desc => match found {
                    Ordering::Less => Ordering::Greater,
                    Ordering::Equal => Ordering::Equal,
                    Ordering::Greater => Ordering::Less,
                },
                Dir::Asc => found,
            }
        }
    }
}

/// How two places stand.
#[verus_spec(r =>
    requires
        a@.len() == ways@.len(),
        b@.len() == ways@.len(),
    ensures
        r == ordering(stands(ways@, as_keys(values_of(*a)), as_keys(values_of(*b)), ways@.len())),
)]
pub(crate) fn stand_places(ways: &Vec<Way>, a: &Vec<Value>, b: &Vec<Value>) -> Ordering {
    let mut i: usize = 0;
    proof_decl! { let ghost (x, y) = (as_keys(values_of(*a)), as_keys(values_of(*b))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ways@.len(),
            a@.len() == ways@.len(),
            b@.len() == ways@.len(),
            x == as_keys(values_of(*a)),
            y == as_keys(values_of(*b)),
            stands(ways@, x, y, i as nat) is Tied,
        decreases ways@.len() - i,
    ))]
    while i < ways.len() {
        let here = stand_here(ways[i], &a[i], &b[i]);
        proof! {
            assert(x[i as int] == key_of(a@[i as int]) && y[i as int] == key_of(b@[i as int]));
        }
        if !matches!(here, Ordering::Equal) {
            proof! { lemma_settled(ways@, x, y, i as nat + 1, ways@.len()); }
            return here;
        }
        i += 1;
    }
    Ordering::Equal
}

verus! {

/// Later parts change nothing where earlier ones say which comes first.
proof fn lemma_settled(ways: Seq<Way>, a: Seq<Key>, b: Seq<Key>, k: nat, n: nat)
    requires
        k <= n <= ways.len(),
        !(stands(ways, a, b, k) is Tied),
    ensures
        stands(ways, a, b, n) == stands(ways, a, b, k),
    decreases n,
{
    if k < n {
        lemma_settled(ways, a, b, k, (n - 1) as nat);
    }
}

} // verus!

/// Puts one more number in its place among some already in order.
#[verus_spec(
    requires
        below(ints_of(old(of)@), all@.len() as int),
        x < all@.len(),
        forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i])@.len() == ways@.len(),
    ensures
        ints_of(final(of)@) == placed(ints_of(old(of)@), x as int, by_place(ways@, places_of(all@))),
        below(ints_of(final(of)@), all@.len() as int),
)]
fn place(ways: &Vec<Way>, all: &Vec<Vec<Value>>, of: &mut Vec<usize>, x: usize) {
    let mut at = of.len();
    proof_decl! {
        let ghost was = ints_of(of@);
        let ghost by = by_place(ways@, places_of(all@));
        let ghost put = x as int;
    }
    proof! {
        assert(was.take(at as int) =~= was);
        assert(placed(was, put, by) + was.skip(at as int) =~= placed(was, put, by));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= of@.len(),
            was == ints_of(of@),
            of@ == old(of)@,
            by == by_place(ways@, places_of(all@)),
            put == x,
            x < all@.len(),
            below(was, all@.len() as int),
            forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i])@.len() == ways@.len(),
            placed(was.take(at as int), put, by) + was.skip(at as int) == placed(was, put, by),
        ensures
            at == 0 || !(by(was[at - 1], put) is After),
        decreases at,
    ))]
    while at > 0 {
        proof! { assert(was[at - 1] == of@[at - 1]); }
        if !matches!(
            stand_places(ways, &all[of[at - 1]], &all[x]),
            Ordering::Greater
        ) {
            break;
        }
        proof! {
            let some = was.take(at as int);
            assert(some.drop_last() =~= was.take(at - 1));
            let less = placed(was.take(at - 1), put, by);
            assert(less.push(was[at - 1]) + was.skip(at as int) =~= less + was.skip(at - 1));
        }
        at -= 1;
    }
    of.insert(at, x);
    proof! {
        assert(ints_of(of@) =~= was.take(at as int).push(put) + was.skip(at as int));
        assert forall|k: int| 0 <= k < of@.len() implies 0 <= #[trigger] ints_of(of@)[k] < all@.len() by {
            if k < at {
                assert(ints_of(of@)[k] == was[k]);
            } else if k > at {
                assert(ints_of(of@)[k] == was[k - 1]);
            }
        }
    }
}

/// The numbers of some places in order, those tied as they stood.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i])@.len() == ways@.len(),
    ensures
        ints_of(r@) == sorted(first(all@.len()), by_place(ways@, places_of(all@))),
        below(ints_of(r@), all@.len() as int),
)]
pub(crate) fn in_order(ways: &Vec<Way>, all: &Vec<Vec<Value>>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::with_capacity(all.len());
    let mut i: usize = 0;
    proof_decl! { let ghost by = by_place(ways@, places_of(all@)); }
    proof! { assert(ints_of(out@) =~= sorted(first(0), by)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            by == by_place(ways@, places_of(all@)),
            forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i])@.len() == ways@.len(),
            ints_of(out@) == sorted(first(i as nat), by),
            below(ints_of(out@), all@.len() as int),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! {
            assert(first((i + 1) as nat).drop_last() =~= first(i as nat));
            assert(first((i + 1) as nat).last() == i);
        }
        place(ways, all, &mut out, i);
        i += 1;
    }
    out
}
