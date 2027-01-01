//! Rows in another order (#5243): when two sequences have the same elements, each as often, and
//! what a stage that goes row by row makes of rows in another order.
//!
//! "Rows have no order" is said in two ways. One names the order: the numbers of the rows in
//! turn ([`turned`]). The other asks only for the same elements, each as often: the multisets
//! are equal. [`lemma_turned_same`] and [`lemma_same_turned`] lead from one to the other, so a
//! proof takes the one that is at hand.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Fate, Stop, each_row, is_order};
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::seq_lib::{to_multiset_build, to_multiset_remove};

use super::groups::lemma_order_has;

verus! {

/// The elements in an order: the one with each number, in turn.
pub open spec fn turned<T>(of: Seq<T>, order: Seq<int>) -> Seq<T> {
    order.map_values(|i: int| of[i])
}

/// Whether two sequences have the same elements, each as often.
pub open spec fn as_often<T>(a: Seq<T>, b: Seq<T>) -> bool {
    a.to_multiset() == b.to_multiset()
}

// ------------------------------------------------------------------ orders
/// The numbers in turn are an order, and leave all as it is.
pub proof fn lemma_as_it_is<T>(of: Seq<T>)
    ensures
        is_order(Seq::new(of.len(), |i: int| i), of.len()),
        turned(of, Seq::new(of.len(), |i: int| i)) == of,
{
    assert(turned(of, Seq::new(of.len(), |i: int| i)) =~= of);
}

/// One order after another is an order.
pub proof fn lemma_turned_twice<T>(of: Seq<T>, first: Seq<int>, then: Seq<int>)
    requires
        is_order(first, of.len()),
        is_order(then, of.len()),
    ensures
        is_order(turned(first, then), of.len()),
        turned(of, turned(first, then)) == turned(turned(of, first), then),
{
    let both = turned(first, then);
    assert forall|i: int| 0 <= i < both.len() implies 0 <= #[trigger] both[i] < of.len() by {
        assert(0 <= then[i] < of.len());
        assert(0 <= first[then[i]] < of.len());
    }
    assert forall|i: int, j: int| 0 <= i < j < both.len() implies #[trigger] both[i]
        != #[trigger] both[j] by {
        assert(0 <= then[i] < of.len() && 0 <= then[j] < of.len());
        assert(then[i] != then[j]);
        assert(first[then[i]] != first[then[j]]);
    }
    assert(turned(of, both) =~= turned(turned(of, first), then)) by {
        assert forall|i: int| 0 <= i < both.len() implies of[both[i]] == #[trigger] turned(
            turned(of, first),
            then,
        )[i] by {
            assert(0 <= then[i] < of.len());
        }
    }
}

// ------------------------------------------------------------------ the same elements
/// Without one element that both have, they still have the same.
proof fn lemma_without_one<T>(a: Seq<T>, i: int, b: Seq<T>, j: int)
    requires
        0 <= i < a.len(),
        0 <= j < b.len(),
        a[i] == b[j],
    ensures
        as_often(a.remove(i), b.remove(j)) <==> as_often(a, b),
{
    to_multiset_remove(a, i);
    to_multiset_remove(b, j);
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    assert(a.contains(a[i]) && b.contains(b[j]));
    let (x, y) = (a.to_multiset(), b.to_multiset());
    assert(x.remove(a[i]).insert(a[i]) =~= x);
    assert(y.remove(b[j]).insert(b[j]) =~= y);
}

/// What stands in one stands in the other.
pub proof fn lemma_same_has<T>(a: Seq<T>, b: Seq<T>, x: T)
    requires
        as_often(a, b),
        a.contains(x),
    ensures
        b.contains(x),
{
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    assert(b.to_multiset().count(x) > 0);
}

/// They are as many.
pub proof fn lemma_same_len<T>(a: Seq<T>, b: Seq<T>)
    requires
        as_often(a, b),
    ensures
        a.len() == b.len(),
{
    a.to_multiset_ensures();
    b.to_multiset_ensures();
}

/// The number of an element when the one with number `k` is taken out.
spec fn past(k: int, i: int) -> int {
    if i < k {
        i
    } else {
        i - 1
    }
}

/// The number of an element before that.
spec fn back(k: int, i: int) -> int {
    if i < k {
        i
    } else {
        i + 1
    }
}

/// Elements in another order are the same elements.
pub proof fn lemma_turned_same<T>(of: Seq<T>, order: Seq<int>)
    requires
        is_order(order, of.len()),
    ensures
        as_often(of, turned(of, order)),
    decreases of.len(),
{
    let to = turned(of, order);
    if of.len() == 0 {
        assert(to =~= of);
    } else {
        let last = order.len() - 1;
        let k = order[last];
        let rest = Seq::new(last as nat, |i: int| past(k, order[i]));
        let fewer = of.remove(k);
        assert(is_order(rest, fewer.len())) by {
            assert forall|i: int| 0 <= i < rest.len() implies 0 <= #[trigger] rest[i]
                < fewer.len() by {
                assert(0 <= order[i] < of.len() && order[i] != order[last]);
            }
            assert forall|i: int, j: int| 0 <= i < j < rest.len() implies #[trigger] rest[i]
                != #[trigger] rest[j] by {
                assert(order[i] != order[j] && order[i] != order[last] && order[j] != order[last]);
            }
        }
        lemma_turned_same(fewer, rest);
        assert(turned(fewer, rest) =~= to.remove(last)) by {
            assert forall|i: int| 0 <= i < rest.len() implies fewer[rest[i]]
                == #[trigger] to[i] by {
                assert(0 <= order[i] < of.len() && order[i] != order[last]);
            }
        }
        lemma_without_one(of, k, to, last);
    }
}

/// Where two have the same elements, one is the other in some order.
pub proof fn lemma_same_turned<T>(of: Seq<T>, to: Seq<T>) -> (order: Seq<int>)
    requires
        as_often(of, to),
    ensures
        is_order(order, of.len()),
        turned(of, order) == to,
    decreases to.len(),
{
    lemma_same_len(of, to);
    if to.len() == 0 {
        assert(turned(of, Seq::empty()) =~= to);
        Seq::empty()
    } else {
        let last = to.len() - 1;
        assert(to.contains(to[last]));
        lemma_same_has(to, of, to[last]);
        let k = choose|k: int| 0 <= k < of.len() && of[k] == to[last];
        lemma_without_one(of, k, to, last);
        let fewer = of.remove(k);
        let rest = lemma_same_turned(fewer, to.remove(last));
        let order = Seq::new(
            to.len(),
            |i: int|
                if i < last {
                    back(k, rest[i])
                } else {
                    k
                },
        );
        assert(is_order(order, of.len())) by {
            assert forall|i: int| 0 <= i < order.len() implies 0 <= #[trigger] order[i]
                < of.len() by {
                if i < last {
                    assert(0 <= rest[i] < fewer.len());
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < order.len() implies #[trigger] order[i]
                != #[trigger] order[j] by {
                assert(0 <= rest[i] < fewer.len());
                if j < last {
                    assert(rest[i] != rest[j]);
                }
            }
        }
        assert(turned(of, order) =~= to) by {
            assert forall|i: int| 0 <= i < to.len() implies of[order[i]] == #[trigger] to[i] by {
                if i < last {
                    assert(0 <= rest[i] < fewer.len());
                    assert(turned(fewer, rest)[i] == to.remove(last)[i]);
                }
            }
        }
        order
    }
}

/// An order that puts them back.
pub proof fn lemma_turned_back<T>(of: Seq<T>, order: Seq<int>) -> (undo: Seq<int>)
    requires
        is_order(order, of.len()),
    ensures
        is_order(undo, of.len()),
        turned(turned(of, order), undo) == of,
{
    lemma_turned_same(of, order);
    lemma_same_turned(turned(of, order), of)
}

// ------------------------------------------------------------------ row by row
/// What each row gives, in turn, of a stage that goes row by row.
pub open spec fn run_on<T>(of: Seq<Seq<T>>) -> Seq<T>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        run_on(of.drop_last()) + of.last()
    }
}

/// How often each element is in it.
spec fn often_in<T>(of: Seq<Seq<T>>) -> Multiset<T> {
    run_on(of).to_multiset()
}

/// Two in turn have the elements of both.
proof fn lemma_both<T>(a: Seq<T>, b: Seq<T>)
    ensures
        (a + b).to_multiset() == a.to_multiset().add(b.to_multiset()),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        b.to_multiset_ensures();
        assert(a.to_multiset().add(b.to_multiset()) =~= a.to_multiset());
    } else {
        let rest = b.drop_last();
        lemma_both(a, rest);
        assert(a + b =~= (a + rest).push(b.last()));
        assert(b =~= rest.push(b.last()));
        to_multiset_build(a + rest, b.last());
        to_multiset_build(rest, b.last());
        assert(a.to_multiset().add(rest.to_multiset()).insert(b.last()) =~= a.to_multiset().add(
            rest.to_multiset().insert(b.last()),
        ));
    }
}

/// Without what one row gives, the rest is there.
proof fn lemma_run_without<T>(of: Seq<Seq<T>>, k: int)
    requires
        0 <= k < of.len(),
    ensures
        often_in(of) == often_in(of.remove(k)).add(of[k].to_multiset()),
    decreases of.len(),
{
    let last = of.last();
    let front = of.drop_last();
    lemma_both(run_on(front), last);
    if k == of.len() - 1 {
        assert(of.remove(k) =~= front);
    } else {
        lemma_run_without(front, k);
        let fewer = of.remove(k);
        assert(fewer.drop_last() =~= front.remove(k));
        assert(fewer.last() == last);
        lemma_both(run_on(front.remove(k)), last);
        assert(often_in(front.remove(k)).add(of[k].to_multiset()).add(last.to_multiset())
            =~= often_in(front.remove(k)).add(last.to_multiset()).add(of[k].to_multiset()));
    }
}

/// Rows in another order give the same rows in another order.
pub proof fn lemma_run_turned<T>(of: Seq<Seq<T>>, to: Seq<Seq<T>>)
    requires
        as_often(of, to),
    ensures
        as_often(run_on(of), run_on(to)),
    decreases to.len(),
{
    lemma_same_len(of, to);
    if to.len() == 0 {
        assert(of =~= to);
    } else {
        let last = to.len() - 1;
        assert(to.contains(to[last]));
        lemma_same_has(to, of, to[last]);
        let k = choose|k: int| 0 <= k < of.len() && of[k] == to[last];
        lemma_without_one(of, k, to, last);
        lemma_run_turned(of.remove(k), to.remove(last));
        lemma_run_without(of, k);
        lemma_run_without(to, last);
    }
}

/// Where each row gives one row at most, any order of what they give is what they give in some
/// order.
pub proof fn lemma_run_back<T>(of: Seq<Seq<T>>, want: Seq<T>) -> (order: Seq<int>)
    requires
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).len() <= 1,
        as_often(run_on(of), want),
    ensures
        is_order(order, of.len()),
        run_on(turned(of, order)) == want,
{
    let to = lemma_run_list(of, want);
    lemma_same_turned(of, to)
}

/// The same, of the list of what each gives.
proof fn lemma_run_list<T>(of: Seq<Seq<T>>, want: Seq<T>) -> (to: Seq<Seq<T>>)
    requires
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).len() <= 1,
        as_often(run_on(of), want),
    ensures
        as_often(of, to),
        run_on(to) == want,
    decreases of.len(),
{
    let all = run_on(of);
    lemma_same_len(all, want);
    if want.len() == 0 {
        assert(all =~= want);
        of
    } else {
        let x = want.last();
        assert(want.contains(x)) by {
            assert(want[want.len() - 1] == x);
        }
        lemma_same_has(want, all, x);
        let k = lemma_run_has(of, x);
        assert(of[k] =~= seq![x]);
        let fewer = of.remove(k);
        let rest = want.drop_last();
        lemma_run_without(of, k);
        assert(as_often(run_on(fewer), rest)) by {
            assert(want =~= rest.push(x));
            to_multiset_build(rest, x);
            assert(seq![x].to_multiset() =~= Multiset::empty().insert(x)) by {
                assert(seq![x] =~= Seq::<T>::empty().push(x));
                to_multiset_build(Seq::<T>::empty(), x);
                Seq::<T>::empty().to_multiset_ensures();
                assert(Seq::<T>::empty().to_multiset() =~= Multiset::empty());
            }
            let (a, b) = (often_in(fewer), rest.to_multiset());
            assert(a.add(Multiset::empty().insert(x)) =~= a.insert(x));
            assert(a.insert(x).remove(x) =~= a);
            assert(b.insert(x).remove(x) =~= b);
        }
        assert forall|i: int| 0 <= i < fewer.len() implies (#[trigger] fewer[i]).len() <= 1 by {
            assert(fewer[i] == of[back(k, i)]);
        }
        let before = lemma_run_list(fewer, rest);
        let to = before.push(seq![x]);
        assert(to.drop_last() =~= before);
        assert(run_on(to) =~= want);
        assert(to.remove(to.len() - 1) =~= before);
        lemma_without_one(of, k, to, to.len() - 1);
        to
    }
}

/// What stands in the rows is given by one of them.
proof fn lemma_run_has<T>(of: Seq<Seq<T>>, x: T) -> (k: int)
    requires
        run_on(of).contains(x),
    ensures
        0 <= k < of.len(),
        of[k].contains(x),
    decreases of.len(),
{
    let all = run_on(of);
    let at = choose|at: int| 0 <= at < all.len() && all[at] == x;
    let front = run_on(of.drop_last());
    if at < front.len() {
        assert(front[at] == x);
        lemma_run_has(of.drop_last(), x)
    } else {
        assert(of.last()[at - front.len()] == x);
        of.len() - 1
    }
}

/// What a row gives, where nothing stops the run: a row that goes gives none.
pub open spec fn given<T>(g: Fate<Seq<T>>) -> Seq<T> {
    match g {
        Ok(rows) => rows,
        Err(_) => Seq::empty(),
    }
}

/// A stage that goes row by row, and that no row stops, gives what each row gives in turn.
pub proof fn lemma_each_run<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>)
    requires
        forall|i: int| 0 <= i < n ==> ((#[trigger] f(i)) matches Err(stop) ==> stop is Row),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(run_on(Seq::new(n, |i: int| given(f(i))))),
    decreases n,
{
    let all = Seq::new(n, |i: int| given(f(i)));
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_each_run(k, f);
        assert(all.drop_last() =~= Seq::new(k, |i: int| given(f(i))));
        assert(all.last() == given(f(n - 1)));
        if f(n - 1) is Err {
            assert(run_on(all) =~= run_on(all.drop_last()));
        }
    }
}

} // verus!
