//! What holds of each item of a list, through all that is done to lists: kept
//! in part, joined, sorted, picked in some order.

use vstd::prelude::*;

use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::function::{placed, sorted};
use crate::keys::*;
#[cfg(verus_keep_ghost)]
use crate::nodes::{self, *};
use crate::value::*;
use crate::words::*;

verus! {

/// Whether something holds of each item.
#[verifier::opaque]
pub open spec fn all<T>(of: Seq<T>, p: spec_fn(T) -> bool) -> bool {
    forall|i: int| 0 <= i < of.len() ==> p(#[trigger] of[i])
}

/// The same, where there is a list.
pub open spec fn all_of<T>(of: Fate<Seq<T>>, p: spec_fn(T) -> bool) -> bool {
    of matches Ok(of) ==> all(of, p)
}

/// Of one item.
pub proof fn lemma_one<T>(of: Seq<T>, p: spec_fn(T) -> bool, i: int)
    requires
        all(of, p),
        0 <= i < of.len(),
    ensures
        p(of[i]),
{
    reveal(all);
}

/// Of none, and of one.
pub broadcast proof fn all_none<T>(p: spec_fn(T) -> bool)
    ensures
        #[trigger] all(Seq::<T>::empty(), p),
{
    reveal(all);
}

/// Of one alone.
pub broadcast proof fn all_single<T>(x: T, p: spec_fn(T) -> bool)
    requires
        p(x),
    ensures
        #[trigger] all(seq![x], p),
{
    reveal(all);
}

/// Of two lists.
pub broadcast proof fn all_both<T>(a: Seq<T>, b: Seq<T>, p: spec_fn(T) -> bool)
    requires
        all(a, p),
        all(b, p),
    ensures
        #[trigger] all(a + b, p),
{
    reveal(all);
    assert forall|i: int| 0 <= i < (a + b).len() implies p(#[trigger] (a + b)[i]) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

/// Of a list and one more.
pub broadcast proof fn all_push<T>(of: Seq<T>, x: T, p: spec_fn(T) -> bool)
    requires
        all(of, p),
        p(x),
    ensures
        #[trigger] all(of.push(x), p),
{
    reveal(all);
    assert forall|i: int| 0 <= i < of.push(x).len() implies p(#[trigger] of.push(x)[i]) by {
        if i < of.len() {
            assert(of.push(x)[i] == of[i]);
        }
    }
}

/// Of the first of them.
pub broadcast proof fn all_take<T>(of: Seq<T>, n: int, p: spec_fn(T) -> bool)
    requires
        all(of, p),
        0 <= n <= of.len(),
    ensures
        #[trigger] all(of.take(n), p),
{
    reveal(all);
}

/// Of those that something keeps.
pub broadcast proof fn all_kept<T>(of: Seq<T>, keep: spec_fn(T) -> bool, p: spec_fn(T) -> bool)
    requires
        all(of, p),
    ensures
        #[trigger] all(of.filter(keep), p),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        all_take(of, of.len() - 1, p);
        assert(of.take(of.len() - 1) =~= of.drop_last());
        lemma_one(of, p, of.len() - 1);
        all_kept(of.drop_last(), keep, p);
        all_push(of.drop_last().filter(keep), of.last(), p);
    } else {
        all_none(p);
    }
}

/// Of lists, one after the other.
pub proof fn all_flat<T>(of: Seq<Seq<T>>, p: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> all(#[trigger] of[i], p),
    ensures
        all(of.flatten(), p),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies all(#[trigger] rest[i], p) by {
            assert(rest[i] == of[i + 1]);
        }
        all_flat(rest, p);
        assert(of.first() == of[0]);
        all_both(of.first(), rest.flatten(), p);
    } else {
        all_none(p);
    }
}

/// Of the rows that are there for each number.
pub proof fn all_each_row<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>, p: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < n ==> all_of(#[trigger] f(i), p),
    ensures
        all_of(each_row(n, f), p),
    decreases n,
{
    if n > 0 {
        all_each_row((n - 1) as nat, f, p);
        assert(all_of(f(n - 1), p));
        if let (Ok(done), Ok(more)) = (each_row((n - 1) as nat, f), f(n - 1)) {
            all_both(done, more, p);
        }
    } else {
        all_none(p);
    }
}

/// Of a list with one put in its place.
proof fn all_placed<T>(of: Seq<T>, x: T, by: spec_fn(T, T) -> Order, p: spec_fn(T) -> bool)
    requires
        all(of, p),
        p(x),
    ensures
        all(placed(of, x, by), p),
    decreases of.len(),
{
    if of.len() > 0 && by(of.last(), x) is After {
        assert(of.take(of.len() - 1) =~= of.drop_last());
        all_take(of, of.len() - 1, p);
        lemma_one(of, p, of.len() - 1);
        all_placed(of.drop_last(), x, by, p);
        all_push(placed(of.drop_last(), x, by), of.last(), p);
    } else {
        all_push(of, x, p);
    }
}

/// Of a sorted list.
pub broadcast proof fn all_sorted<T>(of: Seq<T>, by: spec_fn(T, T) -> Order, p: spec_fn(T) -> bool)
    requires
        all(of, p),
    ensures
        #[trigger] all(sorted(of, by), p),
    decreases of.len(),
{
    if of.len() > 0 {
        assert(of.take(of.len() - 1) =~= of.drop_last());
        all_take(of, of.len() - 1, p);
        lemma_one(of, p, of.len() - 1);
        all_sorted(of.drop_last(), by, p);
        all_placed(sorted(of.drop_last(), by), of.last(), by, p);
    }
}

/// Of a list in the order the engine picks.
pub broadcast proof fn all_shuffled<T>(e: Env, site: Site, of: Seq<T>, p: spec_fn(T) -> bool)
    requires
        all(of, p),
    ensures
        #[trigger] all(shuffled(e, site, of), p),
{
    reveal(all);
}

/// A list of numbers below another.
pub open spec fn below(n: nat) -> spec_fn(int) -> bool {
    |i: int| 0 <= i < n
}

/// The same of placed rows.
pub open spec fn stand_below(n: nat) -> spec_fn(Placed) -> bool {
    |p: Placed| 0 <= p.row < n
}

/// The same of the rows of a group.
pub open spec fn hold_below(n: nat) -> spec_fn(Group) -> bool {
    |g: Group| all(g.rows, below(n))
}

/// All rows of a table are in it.
pub broadcast proof fn all_there(table: Table)
    ensures
        #[trigger] all(all_rows(table), below(table.len())),
{
    reveal(all);
}

proof fn lemma_joined_by(groups: Seq<Group>, values: Seq<Value>, row: int, n: nat)
    requires
        all(groups, hold_below(n)),
        0 <= row < n,
    ensures
        all(joined_by(groups, values, row), hold_below(n)),
    decreases groups.len(),
{
    assert(all(seq![row], below(n))) by {
        reveal(all);
    }
    let new = Group { values, rows: seq![row] };
    assert(hold_below(n)(new));
    if groups.len() > 0 {
        let last = groups.last();
        let before = groups.drop_last();
        lemma_one(groups, hold_below(n), groups.len() - 1);
        assert(groups.take(groups.len() - 1) =~= before);
        all_take(groups, groups.len() - 1, hold_below(n));
        lemma_joined_by(before, values, row, n);
        all_push(last.rows, row, below(n));
        let more = Group { rows: last.rows.push(row), ..last };
        assert(hold_below(n)(more));
        all_push(before, more, hold_below(n));
        all_push(joined_by(before, values, row), last, hold_below(n));
    } else {
        assert(seq![new] =~= groups.push(new));
        all_push(groups, new, hold_below(n));
    }
}

proof fn lemma_with_row(g: Groups, keys: Seq<RowKey>, row: int, n: nat)
    requires
        all(g.groups, hold_below(n)),
        all(g.alone, below(n)),
        0 <= row < n,
    ensures
        all(with_row(g, keys, row).groups, hold_below(n)),
        all(with_row(g, keys, row).alone, below(n)),
    decreases keys.len(),
{
    broadcast use all_push;

    if keys.len() > 0 {
        lemma_with_row(g, keys.drop_last(), row, n);
        if let Some(values) = keys.last() {
            lemma_joined_by(with_row(g, keys.drop_last(), row).groups, values, row, n);
        }
    }
}

/// The groups of a table hold rows of it.
pub proof fn lemma_grouped(by: KeyedBy, table: Table, at: Scope, n: nat)
    requires
        n <= table.len(),
    ensures
        grouped_by(by, table, at, n) matches Ok(g) ==> all(g.groups, hold_below(table.len()))
            && all(g.alone, below(table.len())),
    decreases n,
{
    broadcast use all_none;

    if n > 0 {
        let i = (n - 1) as nat;
        lemma_grouped(by, table, at, i);
        if let (Ok(before), Ok(keys)) = (
            grouped_by(by, table, at, i),
            row_keys(by, at.on(i, table[i as int].row)),
        ) {
            lemma_with_row(before, keys, i as int, table.len());
        }
    }
}

/// Some rows as an order has them are some of them, and of the order.
pub proof fn all_as_ordered(order: Seq<int>, rows: Seq<int>, p: spec_fn(int) -> bool)
    requires
        all(rows, p) || all(order, p),
    ensures
        all(as_ordered(order, rows), p),
    decreases order.len(),
{
    broadcast use all_none;

    if order.len() > 0 {
        let row = order.last();
        if !all(rows, p) {
            all_take(order, order.len() - 1, p);
            assert(order.take(order.len() - 1) =~= order.drop_last());
        }
        all_as_ordered(order.drop_last(), rows, p);
        let again = Seq::new(times_in(rows, row), |k: int| row);
        assert(all(again, p)) by {
            if again.len() > 0 {
                if all(rows, p) {
                    lemma_among(rows, row);
                    let i = choose|i: int| 0 <= i < rows.len() && rows[i] == row;
                    lemma_one(rows, p, i);
                } else {
                    lemma_one(order, p, order.len() - 1);
                }
            }
            reveal(all);
        }
        reveal(all);
    }
}

/// A row that stands among some at all is one of them.
proof fn lemma_among(rows: Seq<int>, row: int)
    requires
        times_in(rows, row) > 0,
    ensures
        exists|i: int| 0 <= i < rows.len() && rows[i] == row,
    decreases rows.len(),
{
    if rows.last() == row {
        assert(rows[rows.len() - 1] == row);
    } else {
        lemma_among(rows.drop_last(), row);
        let i = choose|i: int| 0 <= i < rows.len() - 1 && rows.drop_last()[i] == row;
        assert(rows[i] == row);
    }
}

/// Rows in an order are those that were given.
pub proof fn lemma_ordered(e: Env, order: Seq<By>, table: Table, rows: Seq<int>, at: Scope, n: nat)
    requires
        all(rows, below(n)),
    ensures
        all_of(ordered(e, order, table, rows, at), stand_below(n)),
{
    broadcast use {all_sorted, all_shuffled};

    let picked = in_picked_order(e, table, rows, at);
    all_as_ordered(crate::env::picked(e, at.site, table.len()), rows, below(n));
    let f = |k: int|
        match place_of(order, at.on(picked[k] as nat, table[picked[k]].row)) {
            Ok(place) => Ok(seq![Placed { row: picked[k], place }]),
            Err(stop) => Err(stop),
        };
    assert forall|k: int| 0 <= k < picked.len() implies all_of(#[trigger] f(k), stand_below(n)) by {
        lemma_one(picked, below(n), k);
        reveal(all);
    }
    all_each_row(picked.len(), f, stand_below(n));
}

} // verus!
