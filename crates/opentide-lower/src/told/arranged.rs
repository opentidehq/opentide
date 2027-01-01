//! Rows in the order that a later node reads them in, where the plan gives them in none.
//!
//! A plan's rows come as the engine has them, and what orders them is written in the node that
//! goes by it: a `keep` takes the first rows in some order that its keys allow. A language whose
//! tables run in an order says so of its rows arranged ([`arranged`]) by any such order.
//!
//! What is proved: there is one ([`lemma_some_order`]), and one of the rows that a filter keeps is
//! one of all the rows with the others left out ([`lemma_order_of_kept`]). So a filter before the
//! node that orders the rows is a filter after it.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::algebra::seqs;
use opentide_semantics::env::{Fate, Scope, Table, Tuple, is_order};
use opentide_semantics::function::placed;
use opentide_semantics::keys::{By, as_keys};
use opentide_semantics::value::{Key, Order, Record, Value, turned};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::kept;
use super::rows::{
    is_sorted, lemma_placed_slot, lemma_places_order, lemma_places_stand, slot, stands,
};

verus! {

/// The rows of a table in an order.
pub open spec fn arranged(rows: Table, order: Seq<int>) -> Seq<Record> {
    order.map_values(|i: int| rows[i].row)
}

/// How the rows of two numbers stand.
spec fn by_row(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
) -> spec_fn(int, int) -> Order {
    |i: int, j: int|
        stands(by, as_keys(values(rows[i].row)), as_keys(values(rows[j].row)), by.len())
}

/// How keys stand is an order: it turns round, and what is not after what is not after a key is
/// not after it.
pub proof fn lemma_stands_order(by: Seq<(Dir, Place)>, a: Seq<Key>, b: Seq<Key>, c: Seq<Key>)
    ensures
        stands(by, b, a, by.len()) == turned(stands(by, a, b, by.len())),
        !(stands(by, a, b, by.len()) is After) && !(stands(by, b, c, by.len()) is After) ==> !(
        stands(by, a, c, by.len()) is After),
{
    let nothing = |at: Scope| -> Fate<Value> { Ok(Value::Missing) };
    let order = Seq::new(by.len(), |k: int| By { term: nothing, dir: by[k].0, missing: by[k].1 });
    lemma_places_order(order, a, b, c, by.len());
    lemma_places_stand(order, by, a, b, by.len());
    lemma_places_stand(order, by, b, a, by.len());
    lemma_places_stand(order, by, b, c, by.len());
    lemma_places_stand(order, by, a, c, by.len());
}

/// The numbers below `n` that a test keeps: those, each once.
pub proof fn lemma_numbers_kept(n: nat, f: spec_fn(int) -> bool)
    ensures
        ({
            let all = Seq::new(n, |i: int| i).filter(f);
            &&& forall|k: int| #[trigger] all.contains(k) <==> 0 <= k < n && f(k)
            &&& all.no_duplicates()
        }),
    decreases n,
{
    reveal(Seq::filter);
    let numbers = Seq::new(n, |i: int| i);
    if n == 0 {
        assert(numbers.filter(f).len() == 0);
    } else {
        let m = (n - 1) as nat;
        lemma_numbers_kept(m, f);
        let before = Seq::new(m, |i: int| i);
        assert(numbers.drop_last() =~= before);
        let had = before.filter(f);
        let all = numbers.filter(f);
        assert(all == if f(m as int) {
            had.push(m as int)
        } else {
            had
        });
        assert forall|k: int| #[trigger] all.contains(k) <==> 0 <= k < n && f(k) by {
            if f(m as int) {
                assert(all[all.len() - 1] == m);
                if had.contains(k) {
                    let i = choose|i: int| 0 <= i < had.len() && had[i] == k;
                    assert(all[i] == k);
                }
                if all.contains(k) && k != m {
                    let i = choose|i: int| 0 <= i < all.len() && all[i] == k;
                    assert(had[i] == k);
                }
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < all.len() implies all[i] != all[j] by {
            assert(all[i] == had[i]);
            assert(had.contains(had[i]));
            if j < had.len() {
                assert(all[j] == had[j]);
            }
        }
    }
}

/// Whether some numbers are those of the rows that a test keeps and of those before the `n`th,
/// each once, and stand in no wrong order.
spec fn so_far(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    keep: spec_fn(Record) -> bool,
    n: nat,
    of: Seq<int>,
) -> bool {
    &&& of.no_duplicates()
    &&& forall|k: int| #[trigger]
        of.contains(k) <==> 0 <= k < rows.len() && (keep(rows[k].row) || k < n)
    &&& is_sorted(rows, of, by, values)
}

/// One more row, put where it stands. Of those that are kept nothing changes.
proof fn lemma_one_put(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    keep: spec_fn(Record) -> bool,
    n: nat,
    of: Seq<int>,
) -> (out: Seq<int>)
    requires
        n < rows.len(),
        !keep(rows[n as int].row),
        so_far(rows, by, values, keep, n, of),
    ensures
        so_far(rows, by, values, keep, n + 1, out),
        arranged(rows, out).filter(keep) == arranged(rows, of).filter(keep),
{
    hide(stands);
    let cmp = by_row(rows, by, values);
    let x = n as int;
    lemma_placed_slot(of, x, cmp);
    let k = slot(of, x, cmp);
    let out = of.insert(k, x);
    assert(!of.contains(x));
    assert forall|i: int, j: int, l: int|
        !(#[trigger] cmp(i, j) is After) && !(#[trigger] cmp(j, l) is After) implies !(cmp(
        i,
        l,
    ) is After) by {
        lemma_stands_order(
            by,
            as_keys(values(rows[i].row)),
            as_keys(values(rows[j].row)),
            as_keys(values(rows[l].row)),
        );
    }
    assert forall|i: int, j: int| #[trigger] cmp(j, i) == turned(cmp(i, j)) by {
        lemma_stands_order(
            by,
            as_keys(values(rows[i].row)),
            as_keys(values(rows[j].row)),
            as_keys(values(rows[i].row)),
        );
    }
    let there = |i: int|
        if i < k {
            i
        } else {
            i - 1
        };
    assert forall|i: int| 0 <= i < out.len() && i != k implies #[trigger] out[i] == of[there(
        i,
    )] by {}
    assert forall|i: int, j: int| #![trigger out[i], out[j]] 0 <= i < j < out.len() implies !(cmp(
        out[i],
        out[j],
    ) is After) && out[i] != out[j] by {
        if i == k {
            assert(out[j] == of[j - 1]);
            assert(cmp(of[j - 1], x) is After);
            assert(cmp(x, of[j - 1]) == turned(cmp(of[j - 1], x)));
            assert(of.contains(of[j - 1]));
        } else if j == k {
            assert(out[i] == of[i]);
            assert(of.contains(of[i]));
            assert(!(cmp(of[k - 1], x) is After));
            if i < k - 1 {
                assert(!(cmp(of[i], of[k - 1]) is After));
            }
        } else {
            assert(of[there(i)] != of[there(j)]);
            assert(!(cmp(of[there(i)], of[there(j)]) is After));
        }
    }
    assert forall|q: int| #[trigger]
        out.contains(q) <==> 0 <= q < rows.len() && (keep(rows[q].row) || q < n + 1) by {
        if out.contains(q) && q != x {
            let i = choose|i: int| 0 <= i < out.len() && out[i] == q;
            assert(of[there(i)] == q);
            assert(of.contains(q));
        }
        if of.contains(q) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == q;
            assert(out[if i < k {
                i
            } else {
                i + 1
            }] == q);
        }
        assert(out[k] == x);
    }
    lemma_put_among(arranged(rows, of), k, rows[x].row, keep);
    assert(arranged(rows, out) =~= arranged(rows, of).insert(k, rows[x].row));
    out
}

/// A row that a test leaves out changes nothing of those it keeps, wherever it is.
proof fn lemma_put_among(all: Seq<Record>, at: int, one: Record, keep: spec_fn(Record) -> bool)
    requires
        0 <= at <= all.len(),
        !keep(one),
    ensures
        all.insert(at, one).filter(keep) == all.filter(keep),
    decreases all.len(),
{
    reveal(Seq::filter);
    let more = all.insert(at, one);
    if at == all.len() {
        assert(more.drop_last() =~= all);
    } else {
        lemma_put_among(all.drop_last(), at, one, keep);
        assert(more.drop_last() =~= all.drop_last().insert(at, one));
        assert(more.last() == all.last());
    }
}

/// The rows left, each put where it stands.
proof fn lemma_rest_put(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    keep: spec_fn(Record) -> bool,
    n: nat,
    of: Seq<int>,
) -> (out: Seq<int>)
    requires
        n <= rows.len(),
        so_far(rows, by, values, keep, 0, of),
    ensures
        so_far(rows, by, values, keep, n, out),
        arranged(rows, out).filter(keep) == arranged(rows, of).filter(keep),
    decreases n,
{
    hide(stands);
    if n == 0 {
        of
    } else {
        let m = (n - 1) as nat;
        let before = lemma_rest_put(rows, by, values, keep, m, of);
        if keep(rows[m as int].row) {
            assert forall|k: int| #[trigger]
                before.contains(k) <==> 0 <= k < rows.len() && (keep(rows[k].row) || k < n) by {}
            before
        } else {
            lemma_one_put(rows, by, values, keep, m, before)
        }
    }
}

/// An order of the rows that a filter keeps is one of all the rows, with those left out that it
/// does not keep.
pub proof fn lemma_order_of_kept(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    keep: spec_fn(Record) -> bool,
    left: Seq<int>,
) -> (order: Seq<int>)
    requires
        is_order(left, kept(rows, keep).len()),
        is_sorted(kept(rows, keep), left, by, values),
    ensures
        is_order(order, rows.len()),
        is_sorted(rows, order, by, values),
        arranged(rows, order).filter(keep) == arranged(kept(rows, keep), left),
{
    hide(stands);
    let n = rows.len();
    let numbers = Seq::new(n, |i: int| i);
    let read = |i: int| rows[i];
    let f = |one: Tuple| keep(one.row);
    assert(numbers.map_values(read) =~= rows);
    seqs::lemma_filter_map(numbers, read, f);
    let g = |i: int| f(read(i));
    let chosen = numbers.filter(g);
    lemma_numbers_kept(n, g);
    let some = kept(rows, keep);
    assert(some == chosen.map_values(read));
    let of = left.map_values(|i: int| chosen[i]);
    assert forall|i: int| 0 <= i < of.len() implies some[left[i]] == rows[#[trigger] of[i]]
        && chosen.contains(of[i]) by {}
    assert forall|i: int, j: int| 0 <= i < j < of.len() implies of[i] != of[j] by {
        assert(left[i] != left[j]);
    }
    assert forall|k: int| #[trigger]
        of.contains(k) <==> 0 <= k < rows.len() && (keep(rows[k].row) || k < 0) by {
        if of.contains(k) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == k;
            assert(chosen.contains(of[i]));
        }
        if chosen.contains(k) {
            let i = choose|i: int| 0 <= i < chosen.len() && chosen[i] == k;
            lemma_order_has(left, some.len(), i);
            let j = choose|j: int| 0 <= j < left.len() && left[j] == i;
            assert(of[j] == k);
        }
    }
    assert forall|i: int, j: int| #![trigger of[i], of[j]] 0 <= i < j < of.len() implies !(by_row(
        rows,
        by,
        values,
    )(of[i], of[j]) is After) by {
        assert(!(by_row(some, by, values)(left[i], left[j]) is After));
    }
    let order = lemma_rest_put(rows, by, values, keep, n, of);
    assert(arranged(rows, of) =~= arranged(some, left));
    assert forall|r: Record| #[trigger] arranged(rows, of).contains(r) implies keep(r) by {
        let i = choose|i: int| 0 <= i < of.len() && arranged(rows, of)[i] == r;
        assert(chosen.contains(of[i]));
    }
    lemma_all_kept(arranged(rows, of), keep);
    assert(order.no_duplicates());
    assert forall|k: int| 0 <= k < n implies order.contains(k) by {}
    assert forall|i: int| 0 <= i < order.len() implies 0 <= #[trigger] order[i] < n by {
        assert(order.contains(order[i]));
    }
    lemma_all_numbers(order, n);
    order
}

/// The rows that a filter keeps, in the order of all: what is left of any order is one.
pub proof fn lemma_kept_in_order(
    rows: Table,
    keep: spec_fn(Record) -> bool,
    order: Seq<int>,
) -> (left: Seq<int>)
    requires
        is_order(order, rows.len()),
    ensures
        is_order(left, kept(rows, keep).len()),
        arranged(kept(rows, keep), left) == arranged(rows, order).filter(keep),
{
    let n = rows.len();
    let numbers = Seq::new(n, |i: int| i);
    let read = |i: int| rows[i];
    let f = |one: Tuple| keep(one.row);
    assert(numbers.map_values(read) =~= rows);
    seqs::lemma_filter_map(numbers, read, f);
    let g = |i: int| f(read(i));
    let chosen = numbers.filter(g);
    lemma_numbers_kept(n, g);
    let some = kept(rows, keep);
    assert(some == chosen.map_values(read));
    let row = |i: int| rows[i].row;
    seqs::lemma_filter_map(order, row, keep);
    let h = |i: int| keep(row(i));
    lemma_order_kept(order, n, h);
    let of = order.filter(h);
    assert(arranged(rows, order).filter(keep) == of.map_values(row));
    let left = of.map_values(|i: int| chosen.index_of(i));
    assert forall|i: int| 0 <= i < of.len() implies chosen.contains(#[trigger] of[i]) && 0
        <= left[i] < chosen.len() && chosen[left[i]] == of[i] by {
        assert(of.contains(of[i]));
    }
    of.unique_seq_to_set();
    chosen.unique_seq_to_set();
    assert(of.to_set() =~= chosen.to_set()) by {
        assert forall|k: int| of.to_set().contains(k) <==> chosen.to_set().contains(k) by {
            assert(of.contains(k) <==> chosen.contains(k));
        }
    }
    assert(of.len() == some.len());
    assert forall|i: int, j: int| 0 <= i < j < left.len() implies #[trigger] left[i]
        != #[trigger] left[j] by {
        assert(of[i] != of[j]);
        assert(chosen[left[i]] == of[i] && chosen[left[j]] == of[j]);
    }
    assert forall|i: int| 0 <= i < some.len() implies 0 <= #[trigger] left[i] < some.len() by {
        assert(chosen.contains(of[i]));
    }
    assert(arranged(some, left) =~= of.map_values(row));
    left
}

/// The numbers of an order that a test keeps.
proof fn lemma_order_kept(order: Seq<int>, n: nat, f: spec_fn(int) -> bool)
    requires
        is_order(order, n),
    ensures
        order.filter(f).no_duplicates(),
        forall|k: int| #[trigger] order.filter(f).contains(k) <==> 0 <= k < n && f(k),
{
    let of = order.filter(f);
    lemma_filter_once(order, f);
    assert forall|k: int| #[trigger] of.contains(k) <==> 0 <= k < n && f(k) by {
        if 0 <= k < n {
            lemma_order_has(order, n, k);
        }
        if order.contains(k) {
            let i = choose|i: int| 0 <= i < order.len() && order[i] == k;
            assert(0 <= order[i] < n);
        }
    }
}

/// What a filter leaves of numbers that are each there once.
pub proof fn lemma_filter_once(all: Seq<int>, f: spec_fn(int) -> bool)
    requires
        all.no_duplicates(),
    ensures
        all.filter(f).no_duplicates(),
        forall|k: int| #[trigger] all.filter(f).contains(k) <==> all.contains(k) && f(k),
    decreases all.len(),
{
    reveal(Seq::filter);
    if all.len() > 0 {
        let rest = all.drop_last();
        let last = all.last();
        lemma_filter_once(rest, f);
        let had = rest.filter(f);
        let some = all.filter(f);
        assert(some == if f(last) {
            had.push(last)
        } else {
            had
        });
        assert forall|k: int| all.contains(k) <==> rest.contains(k) || k == last by {
            if rest.contains(k) {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == k;
                assert(all[i] == k);
            }
            if all.contains(k) && k != last {
                let i = choose|i: int| 0 <= i < all.len() && all[i] == k;
                assert(rest[i] == k);
            }
            assert(all[all.len() - 1] == last);
        }
        assert(!rest.contains(last)) by {
            if rest.contains(last) {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == last;
                assert(all[i] == all[all.len() - 1]);
            }
        }
        assert forall|k: int| #[trigger] some.contains(k) <==> all.contains(k) && f(k) by {
            if f(last) {
                assert(some[some.len() - 1] == last);
                if had.contains(k) {
                    let i = choose|i: int| 0 <= i < had.len() && had[i] == k;
                    assert(some[i] == k);
                }
                if some.contains(k) && k != last {
                    let i = choose|i: int| 0 <= i < some.len() && some[i] == k;
                    assert(had[i] == k);
                }
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < some.len() implies some[i] != some[j] by {
            assert(some[i] == had[i]);
            assert(had.contains(had[i]));
            if j < had.len() {
                assert(some[j] == had[j]);
            }
        }
    }
}

/// A test that holds of every row keeps them all.
proof fn lemma_all_kept(rows: Seq<Record>, keep: spec_fn(Record) -> bool)
    requires
        forall|r: Record| #[trigger] rows.contains(r) ==> keep(r),
    ensures
        rows.filter(keep) == rows,
{
    assert forall|i: int| 0 <= i < rows.len() implies keep(#[trigger] rows[i]) by {
        assert(rows.contains(rows[i]));
    }
    seqs::lemma_filter_all(rows, keep);
}

/// Every number is in an order.
pub proof fn lemma_order_has(order: Seq<int>, n: nat, k: int)
    requires
        is_order(order, n),
        0 <= k < n,
    ensures
        order.contains(k),
    decreases n,
{
    let last = order.last();
    let rest = order.drop_last();
    if last != k {
        // The number that is not there any more takes the place of the greatest.
        let less = rest.map_values(
            |i: int|
                if i == n - 1 {
                    last
                } else {
                    i
                },
        );
        assert forall|i: int| 0 <= i < n - 1 implies 0 <= #[trigger] less[i] < n - 1 by {
            assert(rest[i] == order[i]);
            assert(order[i] != order[n - 1]);
        }
        assert forall|i: int, j: int| 0 <= i < j < n - 1 implies #[trigger] less[i]
            != #[trigger] less[j] by {
            assert(order[i] != order[j]);
            assert(order[i] != order[n - 1] && order[j] != order[n - 1]);
        }
        let there = if k == n - 1 {
            last
        } else {
            k
        };
        lemma_order_has(less, (n - 1) as nat, there);
        let i = choose|i: int| 0 <= i < less.len() && less[i] == there;
        assert(order[i] == rest[i]);
        assert(order[i] != order[n - 1]);
        assert(order[i] == k);
    } else {
        assert(order[n - 1] == k);
    }
}

/// All the numbers below `n`, each once, are an order.
proof fn lemma_all_numbers(of: Seq<int>, n: nat)
    requires
        of.no_duplicates(),
        forall|i: int| 0 <= i < of.len() ==> 0 <= #[trigger] of[i] < n,
        forall|k: int| 0 <= k < n ==> of.contains(k),
    ensures
        is_order(of, n),
{
    let numbers = Seq::new(n, |i: int| i);
    of.unique_seq_to_set();
    numbers.unique_seq_to_set();
    assert(of.to_set() =~= numbers.to_set()) by {
        assert forall|k: int| of.to_set().contains(k) <==> numbers.to_set().contains(k) by {
            if 0 <= k < n {
                assert(numbers[k] == k);
            }
        }
    }
}

/// There is an order of the rows that the directions allow.
pub proof fn lemma_some_order(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
) -> (order: Seq<int>)
    ensures
        is_order(order, rows.len()),
        is_sorted(rows, order, by, values),
{
    let none = |r: Record| false;
    seqs::lemma_filter_none(rows, |one: Tuple| none(one.row));
    assert(kept(rows, none).len() == 0);
    lemma_order_of_kept(rows, by, values, none, Seq::empty())
}

} // verus!
