//! The order of the rows of a left join: the rows that it gives of a table, its pairs first and
//! the rows without one behind them, are those that each row gives on its own, one row after
//! the other, whatever order the rows came in ([`lemma_tagged`]).
//!
//! Only places are spoken of here: a row of the join is a [`Tag`], the place of its left row and
//! that of its right one.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::is_order;
use vstd::prelude::*;

use super::chained_proof::lemma_order_all;

verus! {

/// The place of the left row, and of the right one where there is one.
pub(super) type Tag = (int, Option<int>);

/// The first places.
pub(super) open spec fn up_to(n: nat) -> Seq<int> {
    Seq::new(n, |j: int| j)
}

/// The right rows that a left row meets, of so many.
pub(super) open spec fn right_of(m: nat, meets: spec_fn(int, int) -> bool, i: int) -> Seq<int> {
    up_to(m).filter(|j: int| meets(i, j))
}

/// A left row with each of them.
pub(super) open spec fn pair_tags(m: nat, meets: spec_fn(int, int) -> bool, i: int) -> Seq<Tag> {
    right_of(m, meets, i).map_values(|j: int| (i, Some(j)))
}

/// What a left row gives: its pairs, or itself where it has none.
pub(super) open spec fn row_tags(m: nat, meets: spec_fn(int, int) -> bool, i: int) -> Seq<Tag> {
    if right_of(m, meets, i).len() == 0 {
        seq![(i, None::<int>)]
    } else {
        pair_tags(m, meets, i)
    }
}

/// The left rows without a pair.
pub(super) open spec fn lone_tags(n: nat, m: nat, meets: spec_fn(int, int) -> bool) -> Seq<Tag> {
    up_to(n).filter(|i: int| right_of(m, meets, i).len() == 0).map_values(|i: int| (i, None::<int>))
}

/// What each of some rows gives, one after the other.
pub(super) open spec fn flat_tags(order: Seq<int>, of: spec_fn(int) -> Seq<Tag>) -> Seq<Tag> {
    order.map_values(of).flatten()
}

/// What the join gives of so many rows: all pairs, and then the rows without one.
pub(super) open spec fn join_tags(n: nat, m: nat, meets: spec_fn(int, int) -> bool) -> Seq<Tag> {
    flat_tags(up_to(n), |i: int| pair_tags(m, meets, i)) + lone_tags(n, m, meets)
}

/// Whether a tag is one of two rows that meet, or of a row that meets none.
pub(super) open spec fn is_tag(n: nat, m: nat, meets: spec_fn(int, int) -> bool, t: Tag) -> bool {
    &&& 0 <= t.0 < n
    &&& match t.1 {
        Some(j) => 0 <= j < m && meets(t.0, j),
        None => right_of(m, meets, t.0).len() == 0,
    }
}

/// The places that hold, each once.
proof fn lemma_range(n: nat, holds: spec_fn(int) -> bool)
    ensures
        up_to(n).filter(holds).no_duplicates(),
        forall|x: int| #[trigger] up_to(n).filter(holds).contains(x) <==> 0 <= x < n && holds(x),
    decreases n,
{
    reveal(Seq::filter);
    let all = up_to(n).filter(holds);
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_range(less, holds);
        let rest = up_to(less).filter(holds);
        assert(up_to(n).drop_last() =~= up_to(less));
        assert(up_to(n).last() == n - 1);
        if holds(n - 1) {
            assert(all == rest.push(n - 1));
            assert(!rest.contains(n - 1));
            assert forall|x: int| #[trigger] all.contains(x) <==> 0 <= x < n && holds(x) by {
                if all.contains(x) {
                    let k = all.index_of(x);
                    assert(all[k] == x);
                    if k < rest.len() {
                        assert(rest[k] == x);
                        assert(rest.contains(x));
                    }
                }
                if 0 <= x < n && holds(x) {
                    if x == n - 1 {
                        assert(all[rest.len() as int] == x);
                    } else {
                        assert(rest.contains(x));
                        let k = rest.index_of(x);
                        assert(all[k] == x);
                    }
                }
            }
            assert forall|a: int, b: int| 0 <= a < b < all.len() implies all[a] != all[b] by {
                assert(all[a] == rest[a]);
                assert(rest.contains(rest[a]));
                if b < rest.len() {
                    assert(all[b] == rest[b]);
                }
            }
        } else {
            assert(all == rest);
        }
    } else {
        assert(up_to(n) =~= Seq::empty());
        assert(all =~= Seq::empty());
    }
}

/// What holds of the elements of a sequence, asked by their places.
pub(super) proof fn lemma_filter_places<T>(
    of: Seq<T>,
    holds: spec_fn(T) -> bool,
    there: spec_fn(int) -> bool,
)
    requires
        forall|j: int| 0 <= j < of.len() ==> #[trigger] there(j) == holds(of[j]),
    ensures
        of.filter(holds) == up_to(of.len()).filter(there).map_values(|j: int| of[j]),
        of.filter(holds).len() == up_to(of.len()).filter(there).len(),
        forall|k: int|
            0 <= k < up_to(of.len()).filter(there).len() ==> 0 <= #[trigger] up_to(of.len()).filter(
                there,
            )[k] < of.len() && of.filter(holds)[k] == of[up_to(of.len()).filter(there)[k]],
    decreases of.len(),
{
    reveal(Seq::filter);
    let places = up_to(of.len()).filter(there);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|j: int| 0 <= j < rest.len() implies #[trigger] there(j) == holds(rest[j]) by {
            assert(rest[j] == of[j]);
        }
        lemma_filter_places(rest, holds, there);
        assert(up_to(of.len()).drop_last() =~= up_to(rest.len()));
        let n = of.len() - 1;
        assert(there(n) == holds(of[n]));
        let less = up_to(rest.len()).filter(there);
        assert(places == if there(n) {
            less.push(n)
        } else {
            less
        });
        assert forall|k: int| 0 <= k < places.len() implies 0 <= #[trigger] places[k] < of.len()
            && of.filter(holds)[k] == of[places[k]] by {
            if k < less.len() {
                assert(places[k] == less[k]);
                assert(rest.filter(holds)[k] == rest[less[k]]);
            }
        }
    } else {
        assert(up_to(of.len()) =~= Seq::empty());
    }
    assert(of.filter(holds) =~= places.map_values(|j: int| of[j]));
}

/// What some rows give has each thing that one of them gives, once.
proof fn lemma_flat_has(order: Seq<int>, of: spec_fn(int) -> Seq<Tag>)
    requires
        order.no_duplicates(),
        forall|k: int| 0 <= k < order.len() ==> (#[trigger] of(order[k])).no_duplicates(),
        forall|i: int, t: Tag| #[trigger] of(i).contains(t) ==> t.0 == i,
    ensures
        flat_tags(order, of).no_duplicates(),
        forall|t: Tag| #[trigger]
            flat_tags(order, of).contains(t) <==> order.contains(t.0) && of(t.0).contains(t),
    decreases order.len(),
{
    let all = flat_tags(order, of);
    if order.len() == 0 {
        assert(all =~= Seq::empty());
    } else {
        let (x, rest) = (order[0], order.drop_first());
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] of(
            rest[k],
        )).no_duplicates() by {
            assert(rest[k] == order[k + 1]);
        }
        assert(rest.no_duplicates());
        lemma_flat_has(rest, of);
        assert(order.map_values(of).drop_first() =~= rest.map_values(of));
        assert(order.map_values(of).first() == of(x));
        let (mine, more) = (of(x), flat_tags(rest, of));
        assert(all == mine + more);
        assert(of(order[0]).no_duplicates());
        assert(!rest.contains(x)) by {
            if rest.contains(x) {
                let k = rest.index_of(x);
                assert(order[k + 1] == order[0]);
            }
        }
        assert forall|t: Tag| #[trigger]
            all.contains(t) <==> order.contains(t.0) && of(t.0).contains(t) by {
            if all.contains(t) {
                let k = all.index_of(t);
                assert(all[k] == t);
                if k < mine.len() {
                    assert(mine[k] == t);
                    assert(of(x).contains(t));
                    assert(order[0] == t.0);
                } else {
                    assert(more[k - mine.len()] == t);
                    assert(more.contains(t));
                    let j = rest.index_of(t.0);
                    assert(order[j + 1] == t.0);
                }
            }
            if order.contains(t.0) && of(t.0).contains(t) {
                let j = order.index_of(t.0);
                if j == 0 {
                    let k = mine.index_of(t);
                    assert(all[k] == t);
                } else {
                    assert(rest[j - 1] == t.0);
                    assert(rest.contains(t.0));
                    assert(more.contains(t));
                    let k = more.index_of(t);
                    assert(all[mine.len() + k] == t);
                }
            }
        }
        assert forall|a: int, b: int| 0 <= a < b < all.len() implies all[a] != all[b] by {
            if b < mine.len() {
                assert(all[a] == mine[a] && all[b] == mine[b]);
            } else if a >= mine.len() {
                assert(all[a] == more[a - mine.len()] && all[b] == more[b - mine.len()]);
            } else {
                assert(all[a] == mine[a] && all[b] == more[b - mine.len()]);
                assert(of(x).contains(mine[a]));
                assert(more.contains(more[b - mine.len()]));
            }
        }
    }
}

/// Two lists of the same things, each once, are one list in two orders.
proof fn lemma_same_things(a: Seq<Tag>, b: Seq<Tag>) -> (places: Seq<int>)
    requires
        a.no_duplicates(),
        b.no_duplicates(),
        forall|t: Tag| #[trigger] a.contains(t) <==> #[trigger] b.contains(t),
    ensures
        a.len() == b.len(),
        places.len() == b.len(),
        places.no_duplicates(),
        forall|k: int|
            0 <= k < b.len() ==> 0 <= #[trigger] places[k] < a.len() && a[places[k]] == b[k],
{
    a.unique_seq_to_set();
    b.unique_seq_to_set();
    assert(a.to_set() =~= b.to_set()) by {
        assert forall|t: Tag| a.to_set().contains(t) <==> b.to_set().contains(t) by {
            assert(a.contains(t) <==> b.contains(t));
        }
    }
    let places = Seq::new(b.len(), |k: int| a.index_of(b[k]));
    assert forall|k: int| 0 <= k < b.len() implies 0 <= #[trigger] places[k] < a.len()
        && a[places[k]] == b[k] by {
        assert(b.contains(b[k]));
        assert(a.contains(b[k]));
    }
    assert forall|x: int, y: int| 0 <= x < y < places.len() implies places[x] != places[y] by {
        assert(a[places[x]] == b[x] && a[places[y]] == b[y]);
    }
    places
}

/// The pairs of a row, each once.
proof fn lemma_pair_tags(m: nat, meets: spec_fn(int, int) -> bool, i: int)
    ensures
        pair_tags(m, meets, i).no_duplicates(),
        forall|t: Tag| #[trigger]
            pair_tags(m, meets, i).contains(t) <==> t.0 == i && (t.1 matches Some(j) && 0 <= j < m
                && meets(i, j)),
        (right_of(m, meets, i).len() == 0) == (pair_tags(m, meets, i).len() == 0),
{
    let right = right_of(m, meets, i);
    let tags = pair_tags(m, meets, i);
    lemma_range(m, |j: int| meets(i, j));
    assert forall|t: Tag| #[trigger]
        tags.contains(t) <==> t.0 == i && (t.1 matches Some(j) && 0 <= j < m && meets(i, j)) by {
        if tags.contains(t) {
            let k = tags.index_of(t);
            assert(tags[k] == (i, Some(right[k])));
            assert(right.contains(right[k]));
        }
        if let Some(j) = t.1 {
            if t.0 == i && 0 <= j < m && meets(i, j) {
                assert(right.contains(j));
                let k = right.index_of(j);
                assert(tags[k] == t);
            }
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < tags.len() implies tags[a] != tags[b] by {
        assert(right[a] != right[b]);
    }
}

/// What a row gives, each once.
proof fn lemma_row_tags(m: nat, meets: spec_fn(int, int) -> bool, i: int)
    ensures
        row_tags(m, meets, i).no_duplicates(),
        forall|t: Tag| #[trigger]
            row_tags(m, meets, i).contains(t) <==> t.0 == i && match t.1 {
                Some(j) => 0 <= j < m && meets(i, j),
                None => right_of(m, meets, i).len() == 0,
            },
{
    lemma_pair_tags(m, meets, i);
    let tags = row_tags(m, meets, i);
    if right_of(m, meets, i).len() == 0 {
        assert forall|t: Tag| #[trigger]
            tags.contains(t) <==> t.0 == i && match t.1 {
                Some(j) => 0 <= j < m && meets(i, j),
                None => true,
            } by {
            assert(tags[0] == (i, None::<int>));
            if let Some(j) = t.1 {
                if t.0 == i && 0 <= j < m && meets(i, j) {
                    assert(pair_tags(m, meets, i).contains(t));
                }
            }
        }
    }
}

/// The rows of the join are those that each row gives, in whatever order the rows are taken:
/// each at its place among them, and no two at one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_tagged(
    n: nat,
    order: Seq<int>,
    m: nat,
    meets: spec_fn(int, int) -> bool,
) -> (places: Seq<int>)
    requires
        is_order(order, n),
    ensures
        ({
            let given = flat_tags(order, |i: int| row_tags(m, meets, i));
            let made = join_tags(n, m, meets);
            &&& given.len() == made.len()
            &&& places.len() == made.len()
            &&& places.no_duplicates()
            &&& forall|k: int|
                0 <= k < made.len() ==> 0 <= #[trigger] places[k] < given.len() && given[places[k]]
                    == made[k]
            &&& forall|k: int| 0 <= k < made.len() ==> is_tag(n, m, meets, #[trigger] made[k])
        }),
{
    hide(pair_tags);
    hide(row_tags);
    hide(right_of);
    hide(flat_tags);
    let (by_row, by_pair) = (|i: int| row_tags(m, meets, i), |i: int| pair_tags(m, meets, i));
    let given = flat_tags(order, by_row);
    let (pairs, lone) = (flat_tags(up_to(n), by_pair), lone_tags(n, m, meets));
    let made = join_tags(n, m, meets);
    let without = |i: int| right_of(m, meets, i).len() == 0;
    let left = up_to(n).filter(without);
    lemma_order_all(order, n);
    assert forall|i: int| #[trigger] order.contains(i) <==> 0 <= i < n by {
        if order.contains(i) {
            assert(order[order.index_of(i)] == i);
        }
    }
    assert forall|i: int| #[trigger] up_to(n).contains(i) <==> 0 <= i < n by {
        if 0 <= i < n {
            assert(up_to(n)[i] == i);
        }
    }
    assert(up_to(n).no_duplicates());
    assert forall|i: int| (#[trigger] by_row(i)).no_duplicates() by {
        lemma_row_tags(m, meets, i);
    }
    assert forall|i: int| (#[trigger] by_pair(i)).no_duplicates() by {
        lemma_pair_tags(m, meets, i);
    }
    assert forall|i: int, t: Tag| #[trigger] by_row(i).contains(t) implies t.0 == i by {
        lemma_row_tags(m, meets, i);
    }
    assert forall|i: int, t: Tag| #[trigger] by_pair(i).contains(t) implies t.0 == i by {
        lemma_pair_tags(m, meets, i);
    }
    lemma_flat_has(order, by_row);
    lemma_flat_has(up_to(n), by_pair);
    lemma_range(n, without);
    assert(lone == left.map_values(|i: int| (i, None::<int>)));
    assert forall|t: Tag| #[trigger] made.contains(t) <==> is_tag(n, m, meets, t) by {
        lemma_pair_tags(m, meets, t.0);
        if made.contains(t) {
            let k = made.index_of(t);
            assert(made[k] == t);
            if k < pairs.len() {
                assert(pairs[k] == t);
                assert(pairs.contains(t));
                assert(by_pair(t.0).contains(t));
            } else {
                let i = left[k - pairs.len()];
                assert(lone[k - pairs.len()] == (i, None::<int>));
                assert(left.contains(i));
                assert(without(i));
            }
        }
        if is_tag(n, m, meets, t) {
            match t.1 {
                Some(j) => {
                    assert(by_pair(t.0).contains(t));
                    assert(up_to(n).contains(t.0));
                    assert(pairs.contains(t));
                    let k = pairs.index_of(t);
                    assert(made[k] == t);
                },
                None => {
                    assert(without(t.0));
                    assert(left.contains(t.0));
                    let k = left.index_of(t.0);
                    assert(lone[k] == t);
                    assert(made[pairs.len() + k] == t);
                },
            }
        }
    }
    assert(made.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < b < made.len() implies made[a] != made[b] by {
            if b < pairs.len() {
                assert(made[a] == pairs[a] && made[b] == pairs[b]);
            } else if a >= pairs.len() {
                assert(made[a] == lone[a - pairs.len()] && made[b] == lone[b - pairs.len()]);
                assert(left[a - pairs.len()] != left[b - pairs.len()]);
            } else {
                assert(made[a] == pairs[a] && made[b] == lone[b - pairs.len()]);
                assert(pairs.contains(pairs[a]));
                lemma_pair_tags(m, meets, pairs[a].0);
                assert(by_pair(pairs[a].0).contains(pairs[a]));
                assert(pairs[a].1 is Some);
            }
        }
    }
    assert forall|t: Tag| #[trigger] given.contains(t) <==> #[trigger] made.contains(t) by {
        lemma_row_tags(m, meets, t.0);
        assert(given.contains(t) <==> order.contains(t.0) && by_row(t.0).contains(t));
        assert(made.contains(t) <==> is_tag(n, m, meets, t));
    }
    let places = lemma_same_things(given, made);
    assert forall|k: int| 0 <= k < made.len() implies is_tag(n, m, meets, #[trigger] made[k]) by {
        assert(made.contains(made[k]));
    }
    places
}

/// Rows made of tags one after the other are the rows made of all.
pub(super) proof fn lemma_flat_made<T>(
    order: Seq<int>,
    of: spec_fn(int) -> Seq<Tag>,
    make: spec_fn(Tag) -> T,
)
    ensures
        order.map_values(|i: int| of(i).map_values(make)).flatten() == flat_tags(
            order,
            of,
        ).map_values(make),
    decreases order.len(),
{
    let each = |i: int| of(i).map_values(make);
    let all = order.map_values(each);
    if order.len() == 0 {
        assert(all.flatten() =~= flat_tags(order, of).map_values(make));
    } else {
        let rest = order.drop_first();
        lemma_flat_made(rest, of, make);
        assert(all.drop_first() =~= rest.map_values(each));
        assert(order.map_values(of).drop_first() =~= rest.map_values(of));
        assert(order.map_values(of).first() == of(order[0]));
        assert(all.first() == of(order[0]).map_values(make));
        assert(all.flatten() =~= flat_tags(order, of).map_values(make));
    }
}

} // verus!
