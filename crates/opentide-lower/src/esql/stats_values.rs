//! What an aggregate reads and gives, whatever order the engine hands it the values in:
//! the counts, the least and the greatest of some values are those of [`stages`](super::stages).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Table, is_order};
use opentide_semantics::function::{extreme, present};
use opentide_semantics::value::{
    Order, Record, Value, key, keys, lemma_one_is_settled, listed, one, turned,
};
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;
use vstd::seq_lib::group_to_multiset_ensures;

use super::stages::{as_sorted, compared_values, is_extreme, read_values, reordered};
use crate::told::groups::each::{elements_of, read_of};
use crate::told::rows::{lemma_key_chain, lemma_key_turn};

verus! {

/// Whether a value is no list with a null or a list in it, as no field of Elasticsearch
/// gives one: it drops the nulls of an array and flattens what is nested.
pub(super) open spec fn flat(v: Value) -> bool {
    v matches Value::List(items) ==> forall|i: int|
        0 <= i < items.len() ==> !((#[trigger] items[i]) is Missing) && !(items[i] is List)
}

// The order of the values ----------------------------------------------------------
/// The order of the places without one of them: those after it count one less.
spec fn without_place(p: Seq<int>, j: int) -> Seq<int> {
    Seq::new(
        (p.len() - 1) as nat,
        |i: int|
            if p[i] < j {
                p[i]
            } else {
                p[i] - 1
            },
    )
}

/// The items that an order takes are the same, each as often.
pub(super) proof fn lemma_taken<A>(a: Seq<A>, p: Seq<int>)
    requires
        is_order(p, a.len()),
    ensures
        p.map_values(|i: int| a[i]).to_multiset() == a.to_multiset(),
    decreases a.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    let n = a.len();
    let b = p.map_values(|i: int| a[i]);
    if n == 0 {
        assert(b =~= a);
    } else {
        let j = p[n - 1];
        let rest = a.remove(j);
        let q = without_place(p, j);
        assert(is_order(q, (n - 1) as nat)) by {
            assert forall|i: int| 0 <= i < n - 1 implies 0 <= #[trigger] q[i] < n - 1 by {
                assert(p[i] != j);
            }
            assert forall|i: int, k: int| 0 <= i < k < n - 1 implies #[trigger] q[i]
                != #[trigger] q[k] by {
                assert(p[i] != p[k]);
            }
        }
        assert forall|i: int| 0 <= i < n - 1 implies #[trigger] b.drop_last()[i] == rest[q[i]] by {
            assert(p[i] != j);
            assert(b[i] == a[p[i]]);
        }
        assert(b.drop_last() =~= q.map_values(|i: int| rest[i]));
        lemma_taken(rest, q);
        assert(b =~= b.drop_last().push(a[j]));
        assert(b.to_multiset() =~= b.drop_last().to_multiset().insert(a[j]));
        assert(rest.to_multiset() =~= a.to_multiset().remove(a[j]));
        assert(a.contains(a[j]));
        assert(b.to_multiset() =~= a.to_multiset());
    }
}

/// Those that are there, each as often as it was.
proof fn lemma_present_counts(s: Seq<Value>)
    ensures
        present(s).to_multiset() == s.to_multiset().filter(|v: Value| !(v is Missing)),
    decreases s.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    reveal(Seq::filter);
    let there = |v: Value| !(v is Missing);
    if s.len() == 0 {
        assert(present(s) =~= s);
        assert(present(s).to_multiset() =~= s.to_multiset().filter(there));
    } else {
        let less = s.drop_last();
        lemma_present_counts(less);
        assert(s =~= less.push(s.last()));
        assert(s.to_multiset() =~= less.to_multiset().insert(s.last()));
        if there(s.last()) {
            assert(present(s) =~= present(less).push(s.last()));
            assert(present(s).to_multiset() =~= present(less).to_multiset().insert(s.last()));
        } else {
            assert(present(s) =~= present(less));
        }
        assert(present(s).to_multiset() =~= s.to_multiset().filter(there));
    }
}

/// The values that are there of some in an order are those that are there, each as often.
pub(super) proof fn lemma_present_taken(all: Seq<Value>, order: Seq<int>)
    requires
        is_order(order, all.len()),
    ensures
        present(order.map_values(|i: int| all[i])).to_multiset() == present(all).to_multiset(),
        present(order.map_values(|i: int| all[i])).len() == present(all).len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    lemma_taken(all, order);
    let taken = order.map_values(|i: int| all[i]);
    lemma_present_counts(taken);
    lemma_present_counts(all);
    assert(present(taken).to_multiset().len() == present(taken).len());
    assert(present(all).to_multiset().len() == present(all).len());
}

// What is read ---------------------------------------------------------------------
/// The elements that are there of two runs of values.
proof fn lemma_present_add(a: Seq<Value>, b: Seq<Value>)
    ensures
        present(a + b) == present(a) + present(b),
    decreases b.len(),
{
    reveal(Seq::filter);
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(present(a) + present(b) =~= present(a));
    } else {
        lemma_present_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(present(a + b) =~= present(a) + present(b));
    }
}

/// Values that are all there stay.
proof fn lemma_all_present(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> !((#[trigger] of[i]) is Missing),
    ensures
        present(of) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        assert(of.last() == of[of.len() - 1]);
        assert forall|i: int| 0 <= i < of.drop_last().len() implies !((
        #[trigger] of.drop_last()[i]) is Missing) by {
            assert(of[i] == of.drop_last()[i]);
        }
        lemma_all_present(of.drop_last());
        assert(present(of) =~= of);
    } else {
        assert(present(of) =~= of);
    }
}

/// What an aggregate that reads each element has of one value is what the engine reads.
proof fn lemma_present_of_one(v: Value)
    requires
        flat(v),
    ensures
        present(elements_of(true, v)) == if one(v) is Missing {
            Seq::empty()
        } else {
            listed(one(v))
        },
{
    let read = elements_of(true, v);
    match v {
        Value::List(items) => {
            assert forall|i: int| 0 <= i < read.len() implies #[trigger] read[i] == items[i] && !(
            read[i] is Missing) by {
                assert(!(items[i] is List) && !(items[i] is Missing));
            }
            assert(read =~= items);
            lemma_all_present(read);
            if items.len() == 1 {
                assert(!(items[0] is List));
                assert(one(v) == items[0]);
                assert(listed(one(v)) =~= items);
            } else {
                assert(one(v) == v);
            }
        },
        _ => {
            assert(read =~= seq![v]);
            reveal_with_fuel(Seq::filter, 2);
            assert(seq![v].drop_last() =~= Seq::<Value>::empty());
            if v is Missing {
                assert(present(read) =~= Seq::<Value>::empty());
            } else {
                lemma_all_present(read);
            }
        },
    }
}

/// What an aggregate reads of some rows, but for the nulls, is what the engine reads of
/// their values.
pub(super) proof fn lemma_read_rows(
    rows: Table,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
    values: Seq<Value>,
)
    requires
        values.len() == members.len(),
        forall|k: int|
            0 <= k < members.len() ==> one(#[trigger] values[k]) == one(
                value(rows[members[k]].row),
            ),
        forall|k: int| 0 <= k < members.len() ==> flat(value(rows[#[trigger] members[k]].row)),
    ensures
        present(read_of(true, rows, members, value)) == read_values(values),
    decreases members.len(),
{
    if members.len() == 0 {
        reveal(Seq::filter);
        assert(present(Seq::<Value>::empty()) =~= Seq::<Value>::empty());
        assert(values =~= Seq::<Value>::empty());
    } else {
        let less = members.drop_last();
        let last = members.len() - 1;
        let before = values.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies one(#[trigger] before[k]) == one(
            value(rows[less[k]].row),
        ) by {
            assert(before[k] == values[k] && less[k] == members[k]);
        }
        assert forall|k: int| 0 <= k < less.len() implies flat(
            value(rows[#[trigger] less[k]].row),
        ) by {
            assert(less[k] == members[k]);
        }
        lemma_read_rows(rows, less, value, before);
        let v = value(rows[members.last()].row);
        assert(members.last() == members[last] && values.last() == values[last]);
        assert(flat(value(rows[members[last]].row)));
        lemma_present_of_one(v);
        lemma_present_add(read_of(true, rows, less, value), elements_of(true, v));
        assert(one(values.last()) == one(v));
    }
}

// The least and the greatest ---------------------------------------------------------
/// The least of some values is one of them, and none is before it.
proof fn lemma_extreme(of: Seq<Value>, greatest: bool)
    requires
        of.len() > 0,
    ensures
        of.contains(extreme(of, greatest)),
        forall|j: int|
            0 <= j < of.len() ==> keys(key(#[trigger] of[j]), key(extreme(of, greatest)))
                != if greatest {
                Order::After
            } else {
                Order::Before
            },
    decreases of.len(),
{
    let best = extreme(of, greatest);
    let past = if greatest {
        Order::After
    } else {
        Order::Before
    };
    if of.len() == 1 {
        assert(of[0] == best);
        lemma_key_turn(key(best), key(best));
    } else {
        let less = of.drop_last();
        let last = of.last();
        assert(last == of[of.len() - 1]);
        lemma_extreme(less, greatest);
        let before = extreme(less, greatest);
        assert forall|x: Value| less.contains(x) implies of.contains(x) by {
            let i = choose|i: int| 0 <= i < less.len() && less[i] == x;
            assert(of[i] == x);
        }
        assert(of.contains(last));
        assert forall|j: int| 0 <= j < of.len() implies keys(key(#[trigger] of[j]), key(best))
            != past by {
            lemma_key_turn(key(best), key(best));
            if j < less.len() {
                assert(less[j] == of[j]);
                assert(keys(key(less[j]), key(before)) != past);
                lemma_key_chain(key(of[j]), key(last), key(before));
                lemma_key_turn(key(of[j]), key(last));
            }
        }
    }
}

/// The least of some values in another order is a least of them: two that are tied may
/// change places.
pub(super) proof fn lemma_extreme_taken(of: Seq<Value>, taken: Seq<Value>, greatest: bool)
    requires
        taken.to_multiset() == of.to_multiset(),
        forall|j: int| 0 <= j < of.len() ==> as_sorted(#[trigger] of[j]) == of[j],
    ensures
        is_extreme(of, greatest, extreme(taken, greatest)),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    assert(taken.len() == of.len()) by {
        assert(taken.to_multiset().len() == taken.len());
        assert(of.to_multiset().len() == of.len());
    }
    if of.len() > 0 {
        lemma_extreme(taken, greatest);
        let v = extreme(taken, greatest);
        assert(taken.to_multiset().count(v) > 0);
        assert(of.contains(v));
        let i = choose|i: int| 0 <= i < of.len() && of[i] == v;
        assert(as_sorted(of[i]) == of[i]);
        assert forall|j: int| 0 <= j < of.len() implies !(compared_values(#[trigger] of[j], v)
            == if greatest {
            Order::After
        } else {
            Order::Before
        }) by {
            assert(of.contains(of[j]));
            assert(of.to_multiset().count(of[j]) > 0);
            assert(taken.contains(of[j]));
            let k = choose|k: int| 0 <= k < taken.len() && taken[k] == of[j];
            assert(as_sorted(of[j]) == of[j]);
            assert(keys(key(taken[k]), key(v)) != if greatest {
                Order::After
            } else {
                Order::Before
            });
        }
        assert(v == of[i]);
    }
}

} // verus!
