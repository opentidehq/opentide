//! The nodes of `top()` over tables of rows: what `keep` and the filter give of the rows of
//! the groups.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, key, keys, two_to, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::stages::Events;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{weigh_count, weight_of};
#[cfg(verus_keep_ghost)]
use super::top::{greatest, lemma_top_greatest};
#[cfg(verus_keep_ghost)]
use super::top_present::lemma_kept_at;
#[cfg(verus_keep_ghost)]
use crate::told::first_in;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{is_sorted, stands};

verus! {

/// What the `keep` of `top()` reads of a row: its exact count.
pub open spec fn count_read(count: Text) -> spec_fn(Record) -> Seq<Value> {
    |r: Record| seq![value_at(r, count)]
}

/// The order of the `keep` of `top()`.
pub open spec fn most_first() -> Seq<(Dir, Place)> {
    seq![(Dir::Desc, Place::Last)]
}

/// Each row of a group has the number of its events under `count`.
pub open spec fn counts_under(groups: Seq<Seq<int>>, rows: Table, count: Text) -> bool {
    &&& rows.len() == groups.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> value_at((#[trigger] rows[i]).row, count) == Value::Int(
            groups[i].len() as int,
        )
}

/// An order by the counts, the greatest first, puts no smaller count before a greater one.
proof fn lemma_descending(
    rows: Table,
    count: Text,
    counts: Seq<int>,
    turn: Seq<int>,
    i: int,
    j: int,
)
    requires
        is_order(turn, rows.len()),
        is_sorted(rows, turn, most_first(), count_read(count)),
        counts.len() == rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> value_at((#[trigger] rows[k]).row, count) == Value::Int(
                counts[k],
            ),
        0 <= i < j < rows.len(),
    ensures
        counts[turn[i]] >= counts[turn[j]],
{
    assert(0 <= turn[i] < rows.len() && 0 <= turn[j] < rows.len());
    let (a, b) = (counts[turn[i]], counts[turn[j]]);
    let read = count_read(count);
    let x = as_keys(read(rows[turn[i]].row));
    let y = as_keys(read(rows[turn[j]].row));
    let t = two_to(1074) as int;
    lemma_two_to_positive(1074);
    assert(x[0] == key(Value::Int(a)) && y[0] == key(Value::Int(b)));
    assert(x[0] == Key::Number(a * t) && y[0] == Key::Number(b * t));
    assert(turn[i] == turn[i] && turn[j] == turn[j]);
    assert(!(stands(most_first(), x, y, 1) is After));
    assert(stands(most_first(), x, y, 0) is Tied);
    reveal_with_fuel(stands, 2);
    reveal_with_fuel(keys, 2);
    if a < b {
        assert(a * t < b * t) by (nonlinear_arith)
            requires
                a < b,
                t > 0,
        ;
        assert(keys(x[0], y[0]) is Before);
        assert(stands(most_first(), x, y, 1) is After);
    }
}

proof fn lemma_two_to_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

/// `keep` of the first rows by their counts, and a filter that passes every row where the
/// groups are no more than `exact`: the rows are those of some of the greatest groups, of
/// every one of them where the groups are that few.
pub proof fn lemma_kept_shown(
    present: Events,
    groups: Seq<Seq<int>>,
    rows: Table,
    count: Text,
    limit: nat,
    found: Seq<int>,
    holds: spec_fn(Record) -> bool,
    exact: nat,
) -> (r: (Seq<int>, Seq<int>))
    requires
        counts_under(groups, rows, count),
        is_order(found, rows.len()),
        is_sorted(rows, found, most_first(), count_read(count)),
        groups.len() <= exact ==> forall|i: int|
            0 <= i < rows.len() ==> holds(#[trigger] rows[i].row),
    ensures
        ({
            let (kept, shown) = r;
            let out = first_in(rows, found, limit).filter(|one: Tuple| holds(one.row));
            &&& greatest(present, groups, weigh_count(), limit, kept)
            &&& shown.no_duplicates()
            &&& forall|i: int| 0 <= i < shown.len() ==> kept.contains(#[trigger] shown[i])
            &&& groups.len() <= exact ==> shown.len() == kept.len()
            &&& out.len() == shown.len()
            &&& forall|i: int|
                0 <= i < shown.len() ==> 0 <= #[trigger] shown[i] < rows.len() && out[i]
                    == rows[shown[i]]
        }),
{
    let counts = Seq::new(groups.len(), |g: int| groups[g].len() as int);
    assert forall|i: int, j: int| 0 <= i < j < groups.len() implies counts[#[trigger] found[i]]
        >= counts[#[trigger] found[j]] by {
        lemma_descending(rows, count, counts, found, i, j);
    }
    lemma_top_greatest(present, groups, limit, counts, found);
    let n = if groups.len() < limit {
        groups.len() as int
    } else {
        limit as int
    };
    let kept = found.take(n);
    let taken = first_in(rows, found, limit);
    assert(taken.len() == n);
    let stays = |one: Tuple| holds(one.row);
    let same = |one: Tuple| one;
    let at = lemma_kept_at(taken, stays, same, stays);
    let shown = at.map_values(|k: int| found[k]);
    let out = taken.filter(stays);
    assert forall|i: int| 0 <= i < shown.len() implies 0 <= #[trigger] shown[i] < rows.len()
        && out[i] == rows[shown[i]] && kept.contains(shown[i]) by {
        assert(0 <= at[i] < n);
        assert(shown[i] == found[at[i]]);
        assert(out[i] == taken[at[i]]);
        assert(taken[at[i]] == rows[found[at[i]]]);
        assert(kept[at[i]] == shown[i]);
    }
    assert(shown.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < shown.len() && 0 <= j < shown.len() && i != j implies shown[i] != shown[j] by {
            if i < j {
                assert(at[i] < at[j]);
            } else {
                assert(at[j] < at[i]);
            }
            assert(0 <= at[i] < n && 0 <= at[j] < n);
            assert(shown[i] == found[at[i]] && shown[j] == found[at[j]]);
        }
    }
    if groups.len() <= exact {
        assert forall|k: int| 0 <= k < taken.len() implies stays(#[trigger] taken[k]) by {
            assert(taken[k] == rows[found[k]]);
            assert(holds(rows[found[k]].row));
        }
        lemma_all_stay(taken, stays);
    }
    (kept, shown)
}

/// A filter that every row passes keeps every row.
proof fn lemma_all_stay(rows: Table, stays: spec_fn(Tuple) -> bool)
    requires
        forall|i: int| 0 <= i < rows.len() ==> stays(#[trigger] rows[i]),
    ensures
        rows.filter(stays) == rows,
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let rest = rows.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies stays(#[trigger] rest[i]) by {
            assert(rest[i] == rows[i]);
        }
        lemma_all_stay(rest, stays);
        assert(stays(rows[rows.len() - 1]));
        assert(rows.filter(stays) =~= rows);
    }
}

} // verus!
