//! Orders of the numbers below a bound: how one is seen from another, how the first of
//! one are moved among themselves, and how two that stand in line are merged.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
use vstd::prelude::*;

verus! {

/// An order has each number once, so it has each number.
pub proof fn lemma_order_has(order: Seq<int>, n: nat, x: int)
    requires
        is_order(order, n),
        0 <= x < n,
    ensures
        exists|i: int| 0 <= i < n && #[trigger] order[i] == x,
{
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(order.no_duplicates());
    order.unique_seq_to_set();
    assert(order.to_set().subset_of(all)) by {
        assert forall|v: int| order.to_set().contains(v) implies #[trigger] all.contains(v) by {
            let i = choose|i: int| 0 <= i < order.len() && order[i] == v;
            assert(0 <= order[i] < n);
        }
    }
    vstd::set_lib::lemma_subset_equality(order.to_set(), all);
    assert(order.to_set().contains(x));
}

/// Where each number stands in an order.
pub open spec fn place_in(order: Seq<int>, x: int) -> int {
    choose|i: int| 0 <= i < order.len() && #[trigger] order[i] == x
}

/// A number below the bound has a place in an order, and the order has that number there.
pub proof fn lemma_place_in(order: Seq<int>, n: nat, x: int)
    requires
        is_order(order, n),
        0 <= x < n,
    ensures
        0 <= place_in(order, x) < n,
        order[place_in(order, x)] == x,
{
    lemma_order_has(order, n, x);
}

/// One order seen from another: the places in `of` of what `order` puts in turn.
pub open spec fn seen_from(of: Seq<int>, order: Seq<int>) -> Seq<int> {
    order.map_values(|x: int| place_in(of, x))
}

/// One order seen from another is an order, and `of` at its places gives what `order` puts.
pub proof fn lemma_seen_from(of: Seq<int>, order: Seq<int>, n: nat)
    requires
        is_order(of, n),
        is_order(order, n),
    ensures
        is_order(seen_from(of, order), n),
        forall|i: int| 0 <= i < n ==> of[#[trigger] seen_from(of, order)[i]] == order[i],
{
    let seen = seen_from(of, order);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] seen[i] < n && of[seen[i]]
        == order[i] by {
        lemma_place_in(of, n, order[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] seen[i]
        != #[trigger] seen[j] by {
        assert(of[seen[i]] == order[i] && of[seen[j]] == order[j]);
        assert(order[i] != order[j]);
    }
}

/// The first of an order, moved among themselves, and the rest as it is.
pub open spec fn moved(found: Seq<int>, first: Seq<int>) -> Seq<int> {
    Seq::new(
        found.len(),
        |i: int|
            if i < first.len() {
                found[first[i]]
            } else {
                found[i]
            },
    )
}

/// An order whose first `m` are moved among themselves is still an order.
pub proof fn lemma_moved(found: Seq<int>, first: Seq<int>, n: nat, m: nat)
    requires
        is_order(found, n),
        is_order(first, m),
        m <= n,
    ensures
        is_order(moved(found, first), n),
{
    let all = moved(found, first);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] all[i] < n by {
        if i < m {
            assert(0 <= first[i] < m);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] all[i] != #[trigger] all[j] by {
        let a = if i < m {
            first[i]
        } else {
            i
        };
        let b = if j < m {
            first[j]
        } else {
            j
        };
        if i < m {
            assert(0 <= first[i] < m);
        }
        if j < m {
            assert(0 <= first[j] < m);
            assert(first[i] != first[j]);
        }
        assert(a != b);
        assert(found[a] != found[b]) by {
            if a < b {
                assert(found[a] != found[b]);
            } else {
                assert(found[b] != found[a]);
            }
        }
    }
}

/// Whether each stands before those behind it.
pub open spec fn in_line(all: Seq<int>, le: spec_fn(int, int) -> bool) -> bool {
    forall|i: int, j: int| 0 <= i < j < all.len() ==> le(#[trigger] all[i], #[trigger] all[j])
}

/// Whether of two one stands before the other, and so on from one to the next.
pub open spec fn a_line(le: spec_fn(int, int) -> bool) -> bool {
    &&& forall|x: int, y: int| #[trigger] le(x, y) || le(y, x)
    &&& forall|x: int, y: int, z: int| #[trigger] le(x, y) && #[trigger] le(y, z) ==> le(x, z)
}

/// Two in one line, taken from their ends.
pub open spec fn merged(a: Seq<int>, b: Seq<int>, le: spec_fn(int, int) -> bool) -> Seq<int>
    decreases a.len() + b.len(),
{
    if a.len() == 0 {
        b
    } else if b.len() == 0 {
        a
    } else if le(a.last(), b.last()) {
        merged(a, b.drop_last(), le).push(b.last())
    } else {
        merged(a.drop_last(), b, le).push(a.last())
    }
}

/// Merging two lines, of which `of_a` passes only the first, gives a line with each number of
/// both once, and `of_a` keeps the first line as it was.
pub proof fn lemma_merged(
    a: Seq<int>,
    b: Seq<int>,
    le: spec_fn(int, int) -> bool,
    of_a: spec_fn(int) -> bool,
)
    requires
        a_line(le),
        in_line(a, le),
        in_line(b, le),
        a.no_duplicates(),
        b.no_duplicates(),
        forall|i: int| 0 <= i < a.len() ==> of_a(#[trigger] a[i]),
        forall|i: int| 0 <= i < b.len() ==> !of_a(#[trigger] b[i]),
    ensures
        in_line(merged(a, b, le), le),
        merged(a, b, le).no_duplicates(),
        merged(a, b, le).filter(of_a) == a,
        forall|x: int| #[trigger] merged(a, b, le).contains(x) <==> a.contains(x) || b.contains(x),
    decreases a.len() + b.len(),
{
    reveal(Seq::filter);
    let all = merged(a, b, le);
    if a.len() == 0 {
        lemma_none(b, of_a);
        assert(a =~= Seq::empty());
    } else if b.len() == 0 {
        lemma_all(a, of_a);
    } else {
        let by_b = le(a.last(), b.last());
        let (few_a, few_b, last) = if by_b {
            (a, b.drop_last(), b.last())
        } else {
            (a.drop_last(), b, a.last())
        };
        let few = merged(few_a, few_b, le);
        lemma_merged(few_a, few_b, le, of_a);
        assert(all == few.push(last));
        assert(all.drop_last() =~= few);
        assert(all.filter(of_a) =~= a);
        assert forall|x: int| #[trigger] few.contains(x) implies le(x, last) && x != last by {
            if few_a.contains(x) {
                let i = choose|i: int| 0 <= i < few_a.len() && few_a[i] == x;
                assert(a[i] == x);
                assert(le(x, a.last())) by {
                    assert(le(a.last(), a.last()));
                }
                assert(of_a(x));
            } else {
                let i = choose|i: int| 0 <= i < few_b.len() && few_b[i] == x;
                assert(b[i] == x);
                assert(le(x, b.last())) by {
                    assert(le(b.last(), b.last()));
                }
                assert(le(b.last(), a.last()) || by_b);
                assert(!of_a(x));
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < all.len() implies le(
            #[trigger] all[i],
            #[trigger] all[j],
        ) && all[i] != all[j] by {
            assert(all[i] == few[i]);
            assert(few.contains(few[i]));
            if j < few.len() {
                assert(all[j] == few[j]);
            }
        }
        assert forall|x: int| #[trigger] all.contains(x) <==> a.contains(x) || b.contains(x) by {
            assert(all.contains(x) <==> few.contains(x) || x == last) by {
                if all.contains(x) {
                    let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
                    if i < few.len() {
                        assert(few[i] == x);
                    }
                }
                if few.contains(x) {
                    let i = choose|i: int| 0 <= i < few.len() && few[i] == x;
                    assert(all[i] == x);
                }
                assert(all[few.len() as int] == last);
            }
            lemma_last(a, x);
            lemma_last(b, x);
        }
    }
}

/// What a sequence has is its last or in what is before.
proof fn lemma_last(a: Seq<int>, x: int)
    requires
        a.len() > 0,
    ensures
        a.contains(x) <==> a.drop_last().contains(x) || a.last() == x,
{
    if a.contains(x) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        if i < a.len() - 1 {
            assert(a.drop_last()[i] == x);
        }
    }
    if a.drop_last().contains(x) {
        let i = choose|i: int| 0 <= i < a.drop_last().len() && a.drop_last()[i] == x;
        assert(a[i] == x);
    }
    assert(a[a.len() - 1] == a.last());
}

/// A filter that all pass keeps all.
pub proof fn lemma_all<A>(all: Seq<A>, holds: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < all.len() ==> holds(#[trigger] all[i]),
    ensures
        all.filter(holds) == all,
    decreases all.len(),
{
    reveal(Seq::filter);
    if all.len() > 0 {
        assert forall|i: int| 0 <= i < all.len() - 1 implies holds(
            #[trigger] all.drop_last()[i],
        ) by {
            assert(all.drop_last()[i] == all[i]);
        }
        lemma_all(all.drop_last(), holds);
        assert(holds(all[all.len() - 1]));
        assert(all.filter(holds) =~= all);
    } else {
        assert(all.filter(holds) =~= all);
    }
}

/// A filter that none passes keeps nothing.
pub proof fn lemma_none<A>(all: Seq<A>, holds: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < all.len() ==> !holds(#[trigger] all[i]),
    ensures
        all.filter(holds) == Seq::<A>::empty(),
    decreases all.len(),
{
    reveal(Seq::filter);
    if all.len() > 0 {
        assert forall|i: int| 0 <= i < all.len() - 1 implies !holds(
            #[trigger] all.drop_last()[i],
        ) by {
            assert(all.drop_last()[i] == all[i]);
        }
        lemma_none(all.drop_last(), holds);
        assert(!holds(all[all.len() - 1]));
    } else {
        assert(all.filter(holds) =~= Seq::empty());
    }
}

/// What a filter keeps of a line is in line, each once.
pub proof fn lemma_filter_in_line(
    all: Seq<int>,
    le: spec_fn(int, int) -> bool,
    holds: spec_fn(int) -> bool,
)
    requires
        in_line(all, le),
        all.no_duplicates(),
    ensures
        in_line(all.filter(holds), le),
        all.filter(holds).no_duplicates(),
        forall|x: int| #[trigger] all.filter(holds).contains(x) <==> all.contains(x) && holds(x),
    decreases all.len(),
{
    reveal(Seq::filter);
    let some = all.filter(holds);
    if all.len() > 0 {
        let few = all.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < few.len() implies le(
            #[trigger] few[i],
            #[trigger] few[j],
        ) && few[i] != few[j] by {
            assert(few[i] == all[i] && few[j] == all[j]);
        }
        lemma_filter_in_line(few, le, holds);
        let kept = few.filter(holds);
        let last = all.last();
        assert forall|x: int| #[trigger] kept.contains(x) implies le(x, last) && x != last by {
            assert(few.contains(x));
            let i = choose|i: int| 0 <= i < few.len() && few[i] == x;
            assert(all[i] == x && all[all.len() - 1] == last);
        }
        assert(some == if holds(last) {
            kept.push(last)
        } else {
            kept
        });
        assert forall|i: int, j: int| 0 <= i < j < some.len() implies le(
            #[trigger] some[i],
            #[trigger] some[j],
        ) && some[i] != some[j] by {
            assert(some[i] == kept[i]);
            assert(kept.contains(kept[i]));
            if j < kept.len() {
                assert(some[j] == kept[j]);
            }
        }
        assert forall|x: int| #[trigger] some.contains(x) <==> all.contains(x) && holds(x) by {
            lemma_last(all, x);
            if holds(last) {
                assert(some.drop_last() =~= kept);
                lemma_last(some, x);
            }
        }
    }
}

/// A filter of what a function makes of some is what it makes of those that pass.
pub proof fn lemma_filter_made<A, B>(
    all: Seq<A>,
    to: spec_fn(A) -> B,
    holds: spec_fn(B) -> bool,
    before: spec_fn(A) -> bool,
)
    requires
        forall|i: int| 0 <= i < all.len() ==> before(#[trigger] all[i]) == holds(to(all[i])),
    ensures
        all.map_values(to).filter(holds) == all.filter(before).map_values(to),
    decreases all.len(),
{
    reveal(Seq::filter);
    let made = all.map_values(to);
    if all.len() > 0 {
        let few = all.drop_last();
        assert forall|i: int| 0 <= i < few.len() implies before(#[trigger] few[i]) == holds(
            to(few[i]),
        ) by {
            assert(few[i] == all[i]);
        }
        lemma_filter_made(few, to, holds, before);
        assert(made.drop_last() =~= few.map_values(to));
        assert(made.last() == to(all.last()));
        assert(before(all[all.len() - 1]) == holds(to(all.last())));
        assert(made.filter(holds) =~= all.filter(before).map_values(to));
    } else {
        assert(made.filter(holds) =~= all.filter(before).map_values(to));
    }
}

/// Numbers that are each there once, and are those below a bound, are an order.
pub proof fn lemma_is_order(all: Seq<int>, n: nat)
    requires
        all.no_duplicates(),
        forall|x: int| #[trigger] all.contains(x) <==> 0 <= x < n,
    ensures
        is_order(all, n),
{
    let numbers = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    all.unique_seq_to_set();
    assert(all.to_set() =~= numbers) by {
        assert forall|x: int| all.to_set().contains(x) <==> #[trigger] numbers.contains(x) by {
            assert(all.contains(x) <==> 0 <= x < n);
        }
    }
    assert forall|i: int| 0 <= i < all.len() implies 0 <= #[trigger] all[i] < n by {
        assert(all.contains(all[i]));
    }
}

} // verus!
