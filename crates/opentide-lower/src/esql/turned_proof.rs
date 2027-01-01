//! What a `SORT` needs of the columns it puts its keys in (`$sort.1`, …), against what
//! [`stages::sort_command`](super::stages::sort_command) says.
//!
//! [`lemma_sorts`]: where two rows compare by these columns as the query's keys say
//! ([`turns_as`]), every order that the columns allow is one that the `SORT` allows, ties
//! in any order. [`lemma_turns_alike`]: a column that holds what
//! [`sort_value`](super::stages::sort_value) says, or a value that a comparison does not
//! tell from it, compares so, with the nulls first or last as the key says.
//!
//! [`lemma_gives_sorted`]: a plan that writes such columns in each row gives what the
//! `SORT` gives, whatever order its input had.
//!
//! `Lower::sort` is proved to write such columns (`esql/sorting_proof.rs`,
//! `esql/sorts_proof.rs`). Where only the engine knows the order of a key's type (a
//! version, a column whose type only the mapping says) it asks the box that `sort_value`
//! asks, of the whole value and the direction. Of an address that may be a list it asks it
//! too, where `sort_value` says the value itself: `sorting_proof::orders_addresses` is what
//! the engine's answers have to keep there.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::Key as SortKey;
use opentide_semantics::env::{Scope, Table};
use opentide_semantics::json::Json;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Key, Order, Record, Value, key};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::chained_proof::{lemma_order_all, lemma_some_order};
use super::columns_proof::{is_remade, remade_tuple, remakes, tidy, tidy_row};
use super::fits::singles_hold;
use super::meaning::Columns;
use super::sorted_proof::{Turns, allowed, in_turn, turn_values, turned, unsorted, ways};
use super::staged::{How, gives, gives_so, is_read, then};
use super::stages::{
    Flow, Told, as_sorted, asked, in_order, of_events, order_of, picks, rearranged, rows_order,
    sort_command, sort_value,
};
use crate::made::says_plan;
use crate::told::rows::stands;

verus! {

/// The way of a key: its direction, and where a null stands.
pub(super) open spec fn way_of(k: SortKey) -> (Dir, Place) {
    (
        if k.is_descending {
            Dir::Desc
        } else {
            Dir::Asc
        },
        if match k.nulls_first {
            Some(first) => first,
            None => k.is_descending,
        } {
            Place::First
        } else {
            Place::Last
        },
    )
}

/// Whether two rows of a module compare by its columns `by` as the keys of the query
/// compare the same two rows without these columns.
pub(super) open spec fn turns_as(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    by: Turns,
    a: Record,
    b: Record,
) -> bool {
    stands(ways(by), as_keys(turn_values(by)(a)), as_keys(turn_values(by)(b)), by.len())
        == rows_order(t, cols, of, unsorted(a), unsorted(b))
}

/// The rows with the columns of the keys, in an order that these allow, are the rows
/// without them in an order that the `SORT` allows.
pub(super) proof fn lemma_sorts(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    by: Turns,
    before: Table,
    rows: Table,
    found: Seq<int>,
)
    requires
        allowed(by, rows, found),
        rows.len() == before.len(),
        forall|i: int|
            0 <= i < rows.len() ==> of_events(#[trigger] rows[i], unsorted(rows[i].row))
                == before[i],
        forall|i: int, j: int|
            0 <= i < rows.len() && 0 <= j < rows.len() ==> turns_as(
                t,
                cols,
                of,
                by,
                (#[trigger] rows[i]).row,
                (#[trigger] rows[j]).row,
            ),
    ensures
        in_order(
            before,
            in_turn(rows, found),
            |a: Record, b: Record| rows_order(t, cols, of, a, b),
        ),
{
    let after = in_turn(rows, found);
    assert(picks(before, after, found));
    assert(rearranged(before, after));
    let order = |a: Record, b: Record| rows_order(t, cols, of, a, b);
    assert forall|i: int, j: int| 0 <= i < j < after.len() implies !(order(
        (#[trigger] after[i]).row,
        (#[trigger] after[j]).row,
    ) is After) by {
        let (x, y) = (found[i], found[j]);
        assert(0 <= x < rows.len() && 0 <= y < rows.len());
        assert(turns_as(t, cols, of, by, rows[x].row, rows[y].row));
        assert(ways(by).len() == by.len());
    }
}

/// Whether the column of one key tells a row's place as the query's value of it does: it
/// is null where that is, and else a comparison does not tell the two apart.
pub(super) open spec fn told_alike(found: Value, meant: Value) -> bool {
    &&& found is Missing <==> meant is Missing
    &&& key(found) == key(as_sorted(meant))
}

/// Whether each column of a row is told alike.
pub(super) open spec fn row_alike(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    by: Turns,
    row: Record,
) -> bool {
    forall|k: int|
        0 <= k < of.len() ==> told_alike(
            turn_values(by)(row)[k],
            sort_value(t, cols, unsorted(row), (#[trigger] of[k]).by, of[k].is_descending),
        )
}

/// Only a null has the key of one, and a list of one that is null.
proof fn lemma_missing_key(v: Value)
    requires
        !(v is List),
    ensures
        key(v) is Missing <==> v is Missing,
{
}

/// Columns that hold what the keys of the query say compare as they do.
pub(super) proof fn lemma_turns_alike(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    by: Turns,
    a: Record,
    b: Record,
)
    requires
        by.len() == of.len(),
        forall|k: int| 0 <= k < of.len() ==> ways(by)[k] == way_of(#[trigger] of[k]),
        row_alike(t, cols, of, by, a),
        row_alike(t, cols, of, by, b),
        forall|k: int|
            #![trigger by[k]]
            0 <= k < by.len() ==> !(turn_values(by)(a)[k] is List) && !(turn_values(by)(
                b,
            )[k] is List),
    ensures
        turns_as(t, cols, of, by, a, b),
{
    lemma_turns_first(t, cols, of, by, a, b, of.len());
    assert(of.take(of.len() as int) =~= of);
}

/// The same of the first keys.
proof fn lemma_turns_first(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    by: Turns,
    a: Record,
    b: Record,
    n: nat,
)
    requires
        n <= of.len(),
        by.len() == of.len(),
        forall|k: int| 0 <= k < of.len() ==> ways(by)[k] == way_of(#[trigger] of[k]),
        row_alike(t, cols, of, by, a),
        row_alike(t, cols, of, by, b),
        forall|k: int|
            #![trigger by[k]]
            0 <= k < by.len() ==> !(turn_values(by)(a)[k] is List) && !(turn_values(by)(
                b,
            )[k] is List),
    ensures
        stands(ways(by), as_keys(turn_values(by)(a)), as_keys(turn_values(by)(b)), n) == rows_order(
            t,
            cols,
            of.take(n as int),
            unsorted(a),
            unsorted(b),
        ),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        let first = of.take(n as int);
        lemma_turns_first(t, cols, of, by, a, b, k as nat);
        assert(first.drop_last() =~= of.take(k));
        assert(first.last() == of[k]);
        assert(ways(by)[k] == way_of(of[k]));
        let (x, y) = (turn_values(by)(a)[k], turn_values(by)(b)[k]);
        assert(by[k] == by[k]);
        lemma_missing_key(x);
        lemma_missing_key(y);
        assert(as_keys(turn_values(by)(a))[k] == key(x));
        assert(as_keys(turn_values(by)(b))[k] == key(y));
    }
}

/// A `SORT`.
pub(super) open spec fn sort_step(t: Told, of: Seq<SortKey>) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow| sort_command(t, of, before, after)
}

/// What one row says of a plan that writes the keys of a `SORT`: nothing else changes, and
/// what is said to hold no list holds none.
pub(super) open spec fn row_keyed(
    t: Told,
    cols: Columns,
    good: spec_fn(Record) -> bool,
    made: spec_fn(Record) -> Record,
    row: Record,
) -> bool {
    good(row) ==> {
        &&& tidy_row(cols, made(row))
        &&& unsorted(made(row)) == unsorted(row)
        &&& singles_hold(asked(t, cols, row)) ==> singles_hold(asked(t, cols, made(row)))
    }
}

/// Whether each row that a plan, written as `j`, gives wherever it is read is good.
#[verifier::opaque]
pub(super) open spec fn rows_good(j: Json, h: How, good: spec_fn(Record) -> bool) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good((#[trigger] rows[i]).row))
}

/// Whether two rows compare by the keys that a plan writes as the `SORT` compares them.
pub(super) open spec fn pair_keyed(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    by: Turns,
    good: spec_fn(Record) -> bool,
    made: spec_fn(Record) -> Record,
    a: Record,
    b: Record,
) -> bool {
    good(a) && good(b) ==> turns_as(t, cols, of, by, made(a), made(b))
}

/// The same rows in an order that `old` allows and in one that `by` allows are a `SORT` of
/// the first.
proof fn lemma_sorts_again(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    by: Turns,
    rows: Table,
    out: Table,
    old: Seq<int>,
    found: Seq<int>,
)
    requires
        opentide_semantics::env::is_order(old, rows.len()),
        allowed(by, out, found),
        rows.len() == out.len(),
        forall|i: int|
            0 <= i < rows.len() ==> of_events(#[trigger] out[i], unsorted(out[i].row)) == of_events(
                rows[i],
                unsorted(rows[i].row),
            ),
        forall|i: int, j: int|
            0 <= i < out.len() && 0 <= j < out.len() ==> turns_as(
                t,
                cols,
                of,
                by,
                (#[trigger] out[i]).row,
                (#[trigger] out[j]).row,
            ),
    ensures
        in_order(
            in_turn(rows, old),
            in_turn(out, found),
            |a: Record, b: Record| rows_order(t, cols, of, a, b),
        ),
{
    hide(rows_order);
    hide(stands);
    let plain = rows.map_values(|r: opentide_semantics::env::Tuple| of_events(r, unsorted(r.row)));
    lemma_sorts(t, cols, of, by, plain, out, found);
    lemma_order_all(old, rows.len());
    let (before, after) = (in_turn(rows, old), in_turn(out, found));
    let places = Seq::new(found.len(), |i: int| old.index_of(found[i]));
    assert forall|i: int| 0 <= i < places.len() implies {
        &&& 0 <= #[trigger] places[i] < before.len()
        &&& old[places[i]] == found[i]
        &&& after[i] == before[places[i]]
    } by {
        assert(0 <= found[i] < rows.len());
        assert(old.contains(found[i]));
        assert(out[found[i]].row == out[found[i]].row);
    }
    assert forall|i: int, j: int| 0 <= i < j < places.len() implies places[i] != places[j] by {
        assert(old[places[i]] == found[i] && old[places[j]] == found[j]);
        assert(found[i] != found[j]);
    }
    assert(places.no_duplicates());
    assert(picks(before, after, places));
}

/// What such a plan gives is tidy.
proof fn lemma_tidy_sorted(
    input: Json,
    node: Json,
    good: spec_fn(Record) -> bool,
    made: spec_fn(Record) -> Record,
    h: How,
    cols: Columns,
)
    requires
        tidy(input, h, cols),
        rows_good(input, h, good),
        remakes(input, node, h, made),
        forall|row: Record| #[trigger] row_keyed(h.t, cols, good, made, row),
    ensures
        tidy(node, h, cols),
{
    reveal(tidy);
    reveal(remakes);
    reveal(rows_good);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(node, p) && is_read(h, w) implies (table(w, p, at) matches Ok(out) ==> forall|
        i: int,
    |
        0 <= i < out.len() ==> tidy_row(cols, (#[trigger] out[i]).row)) by {
        assert(is_remade(p, w, at, input, made));
        let (q, there) = choose|q: means::Plan, there: Scope|
            says_plan(input, q) && table(w, p, at) == match #[trigger] table(w, q, there) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(rows.map_values(remade_tuple(made))),
            };
        if let Ok(rows) = table(w, q, there) {
            let out = rows.map_values(remade_tuple(made));
            assert forall|i: int| 0 <= i < out.len() implies tidy_row(
                cols,
                (#[trigger] out[i]).row,
            ) by {
                assert(good(rows[i].row));
                assert(row_keyed(h.t, cols, good, made, rows[i].row));
            }
        }
    }
}

/// A plan that writes, in each row of its input, columns that compare as the keys of a
/// `SORT` say gives what the `SORT` gives. The order of the input before it is lost.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_sorted(
    input: Json,
    node: Json,
    good: spec_fn(Record) -> bool,
    made: spec_fn(Record) -> Record,
    h: How,
    cols: Columns,
    series: bool,
    old: Turns,
    by: Turns,
    of: Seq<SortKey>,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(input, h, cols, series, turned(old, may)),
        tidy(input, h, cols),
        rows_good(input, h, good),
        remakes(input, node, h, made),
        forall|row: Record| #[trigger] row_keyed(h.t, cols, good, made, row),
        forall|a: Record, b: Record| #[trigger] pair_keyed(h.t, cols, of, by, good, made, a, b),
    ensures
        gives(node, h, cols, series, turned(by, then(may, sort_step(h.t, of)))),
        tidy(node, h, cols),
{
    hide(rows_order);
    hide(stands);
    lemma_tidy_sorted(input, node, good, made, h, cols);
    reveal(gives);
    reveal(tidy);
    reveal(remakes);
    reveal(rows_good);
    let next = then(may, sort_step(h.t, of));
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        turned(by, next),
    ) by {
        assert(is_remade(p, w, at, input, made));
        let (q, there) = choose|q: means::Plan, there: Scope|
            says_plan(input, q) && table(w, p, at) == match #[trigger] table(w, q, there) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(rows.map_values(remade_tuple(made))),
            };
        assert(gives_so(q, h, w, there, cols, series, turned(old, may)));
        let rows = table(w, q, there)->Ok_0;
        let out = rows.map_values(remade_tuple(made));
        assert forall|i: int| 0 <= i < rows.len() implies {
            &&& (#[trigger] out[i]).row == made(rows[i].row)
            &&& out[i].behind == rows[i].behind
            &&& good(rows[i].row)
            &&& unsorted(out[i].row) == unsorted(rows[i].row)
        } by {
            assert(good(rows[i].row));
            assert(row_keyed(h.t, cols, good, made, rows[i].row));
        }
        assert forall|k: int| 0 <= k < out.len() implies singles_hold(
            asked(h.t, cols, (#[trigger] out[k]).row),
        ) by {
            assert(singles_hold(asked(h.t, cols, rows[k].row)));
            assert(row_keyed(h.t, cols, good, made, rows[k].row));
        }
        assert forall|i: int, j: int| 0 <= i < out.len() && 0 <= j < out.len() implies turns_as(
            h.t,
            cols,
            of,
            by,
            (#[trigger] out[i]).row,
            (#[trigger] out[j]).row,
        ) by {
            assert(pair_keyed(h.t, cols, of, by, good, made, rows[i].row, rows[j].row));
        }
        assert forall|found: Seq<int>| #[trigger] allowed(by, out, found) implies next(
            Flow { rows: in_turn(out, found), ..Flow { cols, rows: out, series } },
        ) by {
            let first = lemma_some_order(old, rows);
            assert(turned(old, may)(Flow { cols, rows, series }));
            let before = Flow { cols, rows: in_turn(rows, first), series };
            assert(before == Flow { rows: in_turn(rows, first), ..Flow { cols, rows, series } });
            assert(may(before));
            lemma_sorts_again(h.t, cols, of, by, rows, out, first, found);
            let last = Flow { cols, rows: in_turn(out, found), series };
            assert(sort_step(h.t, of)(before, last));
        }
        assert(turned(by, next)(Flow { cols, rows: out, series }));
    }
}

} // verus!
