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
use crate::key_order::{chained, lemma_chain, lemma_turn};
use crate::sorting::{Stands, numbers_in_order};
#[cfg(verus_keep_ghost)]
use crate::sorting::{below, first};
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

/// Places in their order.
pub(crate) struct Placed<'a> {
    /// How each part runs.
    ways: &'a Vec<Way>,
    /// Their values.
    all: &'a Vec<Vec<Value>>,
}

impl Stands for Placed<'_> {
    closed spec fn by(&self) -> spec_fn(int, int) -> Order {
        by_place(self.ways@, places_of(self.all@))
    }

    closed spec fn many(&self) -> nat {
        self.all@.len()
    }

    closed spec fn whole(&self) -> bool {
        forall|i: int|
            0 <= i < self.all@.len() ==> (#[trigger] self.all@[i])@.len() == self.ways@.len()
    }

    proof fn lemma_order(&self, i: int, j: int, k: int) {
        let (ways, all) = (self.ways@, places_of(self.all@));
        lemma_places_order(ways, all[i], all[j], all[k], ways.len());
    }

    fn stands(&self, i: usize, j: usize) -> (r: Ordering) {
        stand_places(self.ways, &self.all[i], &self.all[j])
    }
}

/// How places stand is an order.
pub(crate) proof fn lemma_places_order(
    ways: Seq<Way>,
    a: Seq<Key>,
    b: Seq<Key>,
    c: Seq<Key>,
    n: nat,
)
    ensures
        chained(stands(ways, a, b, n), stands(ways, b, c, n), stands(ways, a, c, n)),
        stands(ways, b, a, n) == formal_turned(stands(ways, a, b, n)),
    decreases n,
{
    hide(keys);
    if 0 < n <= ways.len() {
        let m = (n - 1) as nat;
        lemma_places_order(ways, a, b, c, m);
        let (x, y, z) = (a[m as int], b[m as int], c[m as int]);
        lemma_chain(x, y, z);
        lemma_turn(x, y);
        lemma_turn(y, z);
        lemma_turn(x, z);
        lemma_chain(z, y, x);
    }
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

/// The numbers of some places in order, those tied as they stood.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i])@.len() == ways@.len(),
    ensures
        ints_of(r@) == sorted(first(all@.len()), by_place(ways@, places_of(all@))),
        below(ints_of(r@), all@.len() as int),
)]
pub(crate) fn in_order(ways: &Vec<Way>, all: &Vec<Vec<Value>>) -> Vec<usize> {
    numbers_in_order(&Placed { ways, all }, all.len())
}
