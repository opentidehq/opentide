//! Some different keys and their numbers in order, to find one without a look at
//! each (specs/mir.md, "Keys, order and frames").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, keys};

#[cfg(verus_keep_ghost)]
use crate::double::ordering;
use crate::key_order::stand_keys;
#[cfg(verus_keep_ghost)]
use crate::key_order::{lemma_chain, lemma_turn, whole};
#[cfg(verus_keep_ghost)]
use crate::stand::key_of;
use crate::stand::stand;
use crate::value::Value;

verus! {

/// Things that each have a key.
pub(crate) trait Keys {
    /// What has a key like theirs.
    type One;

    /// Their keys.
    spec fn keys(&self) -> Seq<Key>;

    /// Its key.
    spec fn key(one: &Self::One) -> Key;

    /// How the key of one of them stands to another.
    fn stands(&self, i: usize, one: &Self::One) -> (r: Ordering)
        requires
            i < self.keys().len(),
        ensures
            r == ordering(keys(self.keys()[i as int], Self::key(one))),
    ;
}

impl Keys for Vec<Value> {
    type One = Value;

    open(crate) spec fn keys(&self) -> Seq<Key> {
        self@.map_values(|v: Value| key_of(v))
    }

    open(crate) spec fn key(one: &Value) -> Key {
        key_of(*one)
    }

    fn stands(&self, i: usize, one: &Value) -> (r: Ordering) {
        stand(&self[i], one)
    }
}

impl Keys for Vec<Vec<Value>> {
    type One = Vec<Value>;

    open(crate) spec fn keys(&self) -> Seq<Key> {
        self@.map_values(|v: Vec<Value>| whole(v))
    }

    open(crate) spec fn key(one: &Vec<Value>) -> Key {
        whole(*one)
    }

    fn stands(&self, i: usize, one: &Vec<Value>) -> (r: Ordering) {
        stand_keys(&self[i], one)
    }
}

/// Whether some numbers name every key once, the least first.
pub open(crate) spec fn sorts(sorted: Seq<usize>, all: Seq<Key>) -> bool {
    &&& forall|k: int| 0 <= k < sorted.len() ==> #[trigger] sorted[k] < all.len()
    &&& forall|g: usize| g < all.len() ==> #[trigger] sorted.contains(g)
    &&& forall|k: int, l: int|
        0 <= k < l < sorted.len() ==> keys(
            all[#[trigger] sorted[k] as int],
            all[#[trigger] sorted[l] as int],
        ) is Before
}

/// Where a key is or would be: every key before that place is before it, and
/// every key from there on is it (`found`, that place alone) or after it.
pub open(crate) spec fn placed(
    sorted: Seq<usize>,
    all: Seq<Key>,
    one: Key,
    place: int,
    found: bool,
) -> bool {
    &&& 0 <= place <= sorted.len()
    &&& forall|k: int| 0 <= k < place ==> keys(all[#[trigger] sorted[k] as int], one) is Before
    &&& forall|k: int|
        place <= k < sorted.len() && !(found && k == place) ==> keys(
            all[#[trigger] sorted[k] as int],
            one,
        ) is After
    &&& found ==> place < sorted.len() && all[sorted[place] as int] == one
}

/// No other has the key.
pub(crate) proof fn lemma_alone(
    sorted: Seq<usize>,
    all: Seq<Key>,
    one: Key,
    place: int,
    found: bool,
    g: int,
)
    requires
        sorts(sorted, all),
        placed(sorted, all, one, place, found),
        0 <= g < all.len() <= usize::MAX,
        found ==> g != sorted[place],
    ensures
        all[g] != one,
{
    assert(sorted.contains(g as usize));
    let k = choose|k: int| 0 <= k < sorted.len() && sorted[k] == g as usize;
    assert(sorted[k] == g as usize);
    lemma_keys(all[g], one);
}

/// Keys stay sorted when a new one goes to its place.
pub(crate) proof fn lemma_more_sorted(sorted: Seq<usize>, all: Seq<Key>, one: Key, place: int)
    requires
        sorts(sorted, all),
        placed(sorted, all, one, place, false),
        all.len() <= usize::MAX,
    ensures
        sorts(sorted.insert(place, all.len() as usize), all.push(one)),
{
    hide(keys);
    let now = sorted.insert(place, all.len() as usize);
    let more = all.push(one);
    let old = |k: int|
        if k < place {
            k
        } else {
            k - 1
        };
    assert forall|k: int| 0 <= k < now.len() && k != place implies more[#[trigger] now[k] as int]
        == all[sorted[old(k)] as int] by {}
    lemma_all_named(sorted, all.len(), place);
    assert forall|k: int, l: int| 0 <= k < l < now.len() implies keys(
        more[#[trigger] now[k] as int],
        more[#[trigger] now[l] as int],
    ) is Before by {
        if k == place {
            lemma_turn(all[sorted[old(l)] as int], one);
        }
    }
}

/// One number more, wherever it goes, and all are named again.
proof fn lemma_all_named(sorted: Seq<usize>, n: nat, place: int)
    requires
        n <= usize::MAX,
        0 <= place <= sorted.len(),
        forall|k: int| 0 <= k < sorted.len() ==> #[trigger] sorted[k] < n,
        forall|g: usize| g < n ==> #[trigger] sorted.contains(g),
    ensures
        forall|k: int|
            0 <= k <= sorted.len() ==> #[trigger] sorted.insert(place, n as usize)[k] < n + 1,
        forall|g: usize| g < n + 1 ==> #[trigger] sorted.insert(place, n as usize).contains(g),
{
    let now = sorted.insert(place, n as usize);
    assert forall|g: usize| g < n + 1 implies #[trigger] now.contains(g) by {
        if g == n {
            assert(now[place] == g);
        } else {
            assert(sorted.contains(g));
            let k = choose|k: int| 0 <= k < sorted.len() && sorted[k] == g;
            assert(now[if k < place {
                k
            } else {
                k + 1
            }] == g);
        }
    }
}

/// What one of the sorted keys says of those before it and after it.
proof fn lemma_half(sorted: Seq<usize>, all: Seq<Key>, one: Key, middle: int)
    requires
        sorts(sorted, all),
        0 <= middle < sorted.len(),
    ensures
        keys(all[sorted[middle] as int], one) is Tied ==> all[sorted[middle] as int] == one,
        !(keys(all[sorted[middle] as int], one) is After) ==> forall|k: int|
            0 <= k < middle ==> keys(all[#[trigger] sorted[k] as int], one) is Before,
        !(keys(all[sorted[middle] as int], one) is Before) ==> forall|k: int|
            middle < k < sorted.len() ==> keys(all[#[trigger] sorted[k] as int], one) is After,
{
    hide(keys);
    let here = all[sorted[middle] as int];
    lemma_keys(here, one);
    assert forall|k: int| 0 <= k < middle && !(keys(here, one) is After) implies keys(
        all[#[trigger] sorted[k] as int],
        one,
    ) is Before by {
        lemma_chain(all[sorted[k] as int], here, one);
    }
    assert forall|k: int| middle < k < sorted.len() && !(keys(here, one) is Before) implies keys(
        all[#[trigger] sorted[k] as int],
        one,
    ) is After by {
        let there = all[sorted[k] as int];
        lemma_turn(here, there);
        lemma_chain(there, here, one);
    }
}

/// Where a key is among some that are sorted, or would be, and whether it is
/// there.
pub(crate) fn place_of<K: Keys>(sorted: &Vec<usize>, all: &K, one: &K::One) -> (r: (usize, bool))
    requires
        sorts(sorted@, all.keys()),
    ensures
        placed(sorted@, all.keys(), K::key(one), r.0 as int, r.1),
{
    hide(keys);
    let mut low: usize = 0;
    let mut high: usize = sorted.len();
    while low < high
        invariant
            sorts(sorted@, all.keys()),
            low <= high <= sorted@.len(),
            forall|k: int|
                0 <= k < low ==> keys(
                    all.keys()[#[trigger] sorted@[k] as int],
                    K::key(one),
                ) is Before,
            forall|k: int|
                high <= k < sorted@.len() ==> keys(
                    all.keys()[#[trigger] sorted@[k] as int],
                    K::key(one),
                ) is After,
        decreases high - low,
    {
        let middle = low + (high - low) / 2;
        let stands = all.stands(sorted[middle], one);
        proof {
            lemma_half(sorted@, all.keys(), K::key(one), middle as int);
        }
        match stands {
            Ordering::Less => low = middle + 1,
            Ordering::Equal => return (middle, true),
            Ordering::Greater => high = middle,
        }
    }
    (low, false)
}

} // verus!
