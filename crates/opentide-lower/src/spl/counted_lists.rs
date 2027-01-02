//! `list`: the values of a field in the order that the table runs in, the first 100 of them.
//!
//! What is proved: where the order of the table is known, the field has one value in each row, and
//! the values come in one order whichever order of the rows the keys allow ([`lists_settled`]), the
//! module's `list` is Splunk's ([`lemma_list_told`]). The values come in one order where no two
//! rows that have different values of the field tie ([`lemma_ties_alike`]).
//!
//! Left out is a table where two such rows tie: the node orders the values of each `list` by
//! itself, so the values of two lists, or of a list and a `last`, may come of two orders of the
//! rows, and Splunk has one. So is a field of several values, which the node puts in no order
//! among themselves.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Env, Scope, Site, Table as Tuples, is_order};
use opentide_semantics::function::present;
use opentide_semantics::json as formal;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, agg as meant_agg, ordering};
use opentide_semantics::module as means;
use opentide_semantics::value::{Key, Order as Stand, Record, Text, Value, listed, one, turned};
use opentide_semantics::words::{Dir as Way, Place as Lack};
use vstd::prelude::*;

use super::counted_flow::lemma_one_text_read;
use super::counted_rows::{flat, lemma_arranged_bag, lemma_flat_add, lemma_flat_one, rows_in_turn};
use super::counted_said::rows_at;
use super::counted_turns::{lemma_order_so, place_by, runs_so};
use super::expression::as_tested;
use super::flows::{asks_of, flow_in, flowing, may_run, ways as ways_run};
use super::held::Whole;
use super::meaning::stages::statistics::{
    Asked, Of, held_in, is_list, known_read, like, members, read_of, times_in, values_of,
};
use super::meaning::stages::{Flow, Searched};
use super::meaning::{Layout, is_of};
use super::pins::is_held;
use super::table::{Kind, Running, runs_by};
use crate::made::nodes::says_order;
use crate::told::arranged::{arranged, lemma_order_has};
use crate::told::gives;
use crate::told::lists::{is_listing, lemma_list, list_of, values_at};
use crate::told::pending::order::lemma_map_multiset;
use crate::told::plans::Ground;
use crate::told::repeated::all_in;
use crate::told::rows::{is_sorted, lemma_places_stand, lemma_stands_order, stands, within};

verus! {

/// Whether an aggregate is a `list` of a field that has one value in a row.
pub(in crate::spl) open spec fn is_listed(cols: Layout, a: Asked) -> bool {
    a.function is List && a.of is Field && !known_read(cols, a.of).list
}

/// Whether the values of each listed field come in one order in all the tables that are allowed of
/// the same rows: so it is where no two rows that have different values of it tie in the order of
/// the table.
pub(in crate::spl) open spec fn lists_settled(
    whole: Whole,
    cols: Layout,
    asks: Seq<Asked>,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    forall|g: Ground, a: Flow, b: Flow, j: int|
        #![trigger may(g, a), may(g, b), asks[j]]
        may(g, a) && may(g, b) && a.cols == cols && b.cols == cols && a.rows.to_multiset()
            == b.rows.to_multiset() && 0 <= j < asks.len() && asks[j].function is List ==> held_in(
            asks_of(g, whole),
            cols,
            a.rows,
            asks[j].of,
        ) == held_in(asks_of(g, whole), cols, b.rows, asks[j].of)
}

/// Whether an aggregate of the module is a `list` of the first 100 values.
pub(in crate::spl) open spec fn as_listing(a: means::Aggregate) -> bool {
    is_listing(a) && a.max == Some(means::Choice::Set(100nat))
}

/// Whether a value is as a column of a `list` holds it.
pub(in crate::spl) open spec fn list_well(v: Value) -> bool {
    v is Missing || (v matches Value::List(items) && 0 < items.len() <= 100 && forall|i: int|
        0 <= i < items.len() ==> is_single(#[trigger] items[i]))
}

/// Whether a value is a text or a number.
pub(in crate::spl) open spec fn is_single(x: Value) -> bool {
    &&& !(x is Missing) && !(x is List) && !(x is Map)
    &&& !(x is Time) && !(x is Bool) && !(x is Duration)
}

/// What a row gives to a list.
spec fn gives_to(s: Searched, cols: Layout, of: Of) -> spec_fn(Record) -> Seq<Value> {
    |row: Record|
        {
            let v = as_tested(known_read(cols, of).kind, read_of(s, cols, row, of));
            if v is Missing {
                Seq::empty()
            } else {
                seq![v]
            }
        }
}

/// Whether a value is the list of the rows of each key in an order of the table, where some rows
/// of the table are those of the key.
#[verifier::opaque]
pub(in crate::spl) open spec fn list_told(
    s: Searched,
    cols: Layout,
    of: Of,
    table: Tuples,
    mine: Seq<int>,
    found: Seq<int>,
    v: Value,
) -> bool {
    forall|cells: spec_fn(Record) -> Seq<Value>, k: Seq<Text>|
        (#[trigger] members(arranged(table, found), cells, k, false)).to_multiset() == rows_at(
            table,
            mine,
        ).to_multiset() ==> is_list(
            held_in(s, cols, members(arranged(table, found), cells, k, false), of),
            one(v),
        )
}

// ---- Rows that tie
/// How two rows stand.
spec fn stand(ways: Seq<(Way, Lack)>, values: spec_fn(Record) -> Seq<Value>) -> spec_fn(
    Record,
    Record,
) -> Stand {
    |x: Record, y: Record| stands(ways, as_keys(values(x)), as_keys(values(y)), ways.len())
}

/// Whether two rows give the same values, or one of them none.
spec fn same_or_none(a: Seq<Value>, b: Seq<Value>) -> bool {
    a == b || a.len() == 0 || b.len() == 0
}

/// Whether the rows of a table that tie have the same value, or none.
#[verifier::opaque]
pub(in crate::spl) open spec fn ties_alike(
    s: Searched,
    cols: Layout,
    of: Of,
    table: Tuples,
    ways: Seq<(Way, Lack)>,
    values: spec_fn(Record) -> Seq<Value>,
) -> bool {
    forall|i: int, j: int|
        0 <= i < table.len() && 0 <= j < table.len() && stands(
            ways,
            as_keys(values((#[trigger] table[i]).row)),
            as_keys(values((#[trigger] table[j]).row)),
            ways.len(),
        ) is Tied ==> {
            let (a, b) = (
                values_of(read_of(s, cols, table[i].row, of)),
                values_of(read_of(s, cols, table[j].row, of)),
            );
            a == b || a.len() == 0 || b.len() == 0
        }
}

/// Whether an order of a table is one that its keys allow, and rows that tie have the same value of
/// each listed field.
pub(in crate::spl) open spec fn lists_so(
    s: Searched,
    cols: Layout,
    asks: Seq<Asked>,
    table: Tuples,
    ways: Seq<(Way, Lack)>,
    values: spec_fn(Record) -> Seq<Value>,
    found: Seq<int>,
) -> bool {
    &&& is_order(found, table.len())
    &&& is_sorted(table, found, ways, values)
    &&& forall|j: int|
        0 <= j < asks.len() && (#[trigger] asks[j]).function is List ==> ties_alike(
            s,
            cols,
            asks[j].of,
            table,
            ways,
            values,
        )
}

/// The values of the first rows are the first values.
proof fn lemma_held_front(s: Searched, cols: Layout, rows: Seq<Record>, of: Of, n: int)
    requires
        0 <= n <= rows.len(),
    ensures
        held_in(s, cols, rows.take(n), of).len() <= held_in(s, cols, rows, of).len(),
        held_in(s, cols, rows, of).take(held_in(s, cols, rows.take(n), of).len() as int) == held_in(
            s,
            cols,
            rows.take(n),
            of,
        ),
    decreases rows.len(),
{
    let all = held_in(s, cols, rows, of);
    let less = held_in(s, cols, rows.take(n), of);
    if n == rows.len() {
        assert(rows.take(n) =~= rows);
        assert(all.take(all.len() as int) =~= all);
    } else {
        let front = rows.drop_last();
        lemma_held_front(s, cols, front, of, n);
        assert(front.take(n) =~= rows.take(n));
        let mid = held_in(s, cols, front, of);
        assert(all == mid + values_of(read_of(s, cols, rows.last(), of)));
        assert(all.take(less.len() as int) =~= mid.take(less.len() as int));
    }
}

/// Two orders of the rows that part at one place have the same value there, where all the values
/// are the same.
proof fn lemma_parted(s: Searched, cols: Layout, of: Of, a: Seq<Record>, b: Seq<Record>, p: int)
    requires
        0 <= p < a.len() && p < b.len(),
        a.take(p) == b.take(p),
        held_in(s, cols, a, of) == held_in(s, cols, b, of),
        values_of(read_of(s, cols, a[p], of)).len() <= 1,
        values_of(read_of(s, cols, b[p], of)).len() <= 1,
    ensures
        same_or_none(values_of(read_of(s, cols, a[p], of)), values_of(read_of(s, cols, b[p], of))),
{
    let front = held_in(s, cols, a.take(p), of);
    let (x, y) = (values_of(read_of(s, cols, a[p], of)), values_of(read_of(s, cols, b[p], of)));
    lemma_held_front(s, cols, a, of, p + 1);
    lemma_held_front(s, cols, b, of, p + 1);
    assert(a.take(p + 1).drop_last() =~= a.take(p));
    assert(b.take(p + 1).drop_last() =~= b.take(p));
    assert(held_in(s, cols, a.take(p + 1), of) == front + x);
    assert(held_in(s, cols, b.take(p + 1), of) == front + y);
    if x.len() == 1 && y.len() == 1 {
        let all = held_in(s, cols, a, of);
        let n = front.len() as int;
        assert(all.take(n + 1)[n] == (front + x)[n]);
        assert(all.take(n + 1)[n] == (front + y)[n]);
        assert(x =~= y);
    }
}

/// An order with two of its rows in each other's place.
pub(in crate::spl) open spec fn swapped(found: Seq<int>, p: int, q: int) -> Seq<int> {
    found.update(p, found[q]).update(q, found[p])
}

/// Where the two tie it is an order that the keys allow as well.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_swapped(
    table: Tuples,
    found: Seq<int>,
    ways: Seq<(Way, Lack)>,
    values: spec_fn(Record) -> Seq<Value>,
    p: int,
    q: int,
)
    requires
        is_order(found, table.len()),
        is_sorted(table, found, ways, values),
        0 <= p < q < table.len(),
        stands(
            ways,
            as_keys(values(table[found[p]].row)),
            as_keys(values(table[found[q]].row)),
            ways.len(),
        ) is Tied,
    ensures
        is_order(swapped(found, p, q), table.len()),
        is_sorted(table, swapped(found, p, q), ways, values),
{
    hide(stands);
    let other = swapped(found, p, q);
    let n = table.len();
    let key = |i: int| as_keys(values(table[i].row));
    let after = |i: int, j: int| stands(ways, key(i), key(j), ways.len()) is After;
    let (x, y) = (found[p], found[q]);
    lemma_stands_order(ways, key(x), key(y), key(x));
    assert(!after(x, y) && !after(y, x));
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] other[i]
        != #[trigger] other[j] by {
        let a = if i == p {
            q
        } else if i == q {
            p
        } else {
            i
        };
        let b = if j == p {
            q
        } else if j == q {
            p
        } else {
            j
        };
        assert(other[i] == found[a] && other[j] == found[b] && a != b);
        if a < b {
            assert(found[a] != found[b]);
        } else {
            assert(found[b] != found[a]);
        }
    }
    assert forall|i: int, j: int| #![trigger other[i], other[j]] 0 <= i < j < other.len() implies !(
    stands(
        ways,
        as_keys(values(table[other[i]].row)),
        as_keys(values(table[other[j]].row)),
        ways.len(),
    ) is After) by {
        let (a, b) = (other[i], other[j]);
        assert forall|i: int, j: int| 0 <= i < j < n implies !after(
            #[trigger] found[i],
            #[trigger] found[j],
        ) by {}
        if i == p && j != q {
            assert(!after(x, b)) by {
                assert(b == found[j]);
            }
            lemma_stands_order(ways, key(y), key(x), key(b));
        } else if j == q && i != p {
            assert(!after(a, y)) by {
                assert(a == found[i]);
            }
            lemma_stands_order(ways, key(a), key(y), key(x));
        } else if j == p {
            assert(a == found[i] && b == found[q]);
        } else if i == q {
            assert(a == found[p] && b == found[j]);
        } else if i != p {
            assert(a == found[i] && b == found[j]);
        }
        assert(!after(a, b));
    }
}

/// Two rows that tie have the same value, or one has none.
#[verifier::spinoff_prover]
proof fn lemma_tied_pair(
    g: Ground,
    of: Whole,
    cols: Layout,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    asks: Seq<Asked>,
    table: Tuples,
    found: Seq<int>,
    n: int,
    p: int,
    q: int,
)
    requires
        order is By,
        flowing(g, of, cols, order, values, may, table),
        may_run(g, order, values, table, found),
        lists_settled(of, cols, asks, may),
        0 <= n < asks.len() && asks[n].function is List,
        0 <= p < q < table.len(),
        forall|i: int|
            0 <= i < table.len() ==> values_of(
                read_of(asks_of(g, of), cols, (#[trigger] table[i]).row, asks[n].of),
            ).len() <= 1,
        order matches Running::By(keys) && stands(
            ways_run(keys@),
            as_keys(values(g, table[found[p]].row)),
            as_keys(values(g, table[found[q]].row)),
            ways_run(keys@).len(),
        ) is Tied,
    ensures
        same_or_none(
            values_of(read_of(asks_of(g, of), cols, table[found[p]].row, asks[n].of)),
            values_of(read_of(asks_of(g, of), cols, table[found[q]].row, asks[n].of)),
        ),
{
    hide(stands);
    hide(values_of);
    hide(read_of);
    hide(held_in);
    hide(super::flows::is_row);
    let s = asks_of(g, of);
    let keys = super::table::keys_of(order);
    let mine = |row: Record| values(g, row);
    let other = swapped(found, p, q);
    lemma_swapped(table, found, ways_run(keys), mine, p, q);
    assert(may_run(g, order, values, table, other));
    let (a, b) = (flow_in(cols, table, found), flow_in(cols, table, other));
    assert(may(g, a) && may(g, b));
    lemma_arranged_bag(table, found);
    lemma_arranged_bag(table, other);
    assert(asks[n] == asks[n]);
    assert(held_in(s, cols, a.rows, asks[n].of) == held_in(s, cols, b.rows, asks[n].of));
    assert(a.rows.take(p) =~= b.rows.take(p));
    assert(a.rows[p] == table[found[p]].row && b.rows[p] == table[found[q]].row);
    lemma_parted(s, cols, asks[n].of, a.rows, b.rows, p);
}

/// Where the values come in one order in every table that is allowed, the rows that tie have the
/// same value.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_ties_alike(
    g: Ground,
    of: Whole,
    cols: Layout,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    asks: Seq<Asked>,
    table: Tuples,
    found: Seq<int>,
    n: int,
)
    requires
        order is By,
        flowing(g, of, cols, order, values, may, table),
        may_run(g, order, values, table, found),
        lists_settled(of, cols, asks, may),
        0 <= n < asks.len() && asks[n].function is List,
        forall|i: int|
            0 <= i < table.len() ==> values_of(
                read_of(asks_of(g, of), cols, (#[trigger] table[i]).row, asks[n].of),
            ).len() <= 1,
    ensures
        order matches Running::By(keys) && ties_alike(
            asks_of(g, of),
            cols,
            asks[n].of,
            table,
            ways_run(keys@),
            |row: Record| values(g, row),
        ),
{
    hide(stands);
    hide(values_of);
    hide(read_of);
    hide(flowing);
    hide(lists_settled);
    reveal(ties_alike);
    let s = asks_of(g, of);
    let ways = ways_run(super::table::keys_of(order));
    let size = table.len();
    assert forall|i: int, j: int|
        0 <= i < size && 0 <= j < size && stands(
            ways,
            as_keys(values(g, (#[trigger] table[i]).row)),
            as_keys(values(g, (#[trigger] table[j]).row)),
            ways.len(),
        ) is Tied implies same_or_none(
        values_of(read_of(s, cols, table[i].row, asks[n].of)),
        values_of(read_of(s, cols, table[j].row, asks[n].of)),
    ) by {
        lemma_order_has(found, size, i);
        lemma_order_has(found, size, j);
        let (p, q) = (found.index_of(i), found.index_of(j));
        assert(found[p] == i && found[q] == j);
        let (x, y) = (as_keys(values(g, table[i].row)), as_keys(values(g, table[j].row)));
        lemma_stands_order(ways, x, y, x);
        if p < q {
            lemma_tied_pair(g, of, cols, order, values, may, asks, table, found, n, p, q);
        } else if q < p {
            lemma_tied_pair(g, of, cols, order, values, may, asks, table, found, n, q, p);
        }
    }
}

// ---- Two orders of the same rows
/// Whether none comes after a later one.
spec fn goes_on(rows: Seq<Record>, by: spec_fn(Record, Record) -> Stand) -> bool {
    forall|i: int, j: int|
        0 <= i < j < rows.len() ==> !(by(#[trigger] rows[i], #[trigger] rows[j]) is After)
}

/// Where each gives one value or none, and it is always the same, that may as well come first.
proof fn lemma_all_same(rows: Seq<Record>, q: spec_fn(Record) -> Seq<Value>, x: Value)
    requires
        forall|i: int|
            0 <= i < rows.len() ==> q(#[trigger] rows[i]) == seq![x] || q(rows[i]).len() == 0,
    ensures
        seq![x] + flat(rows, q) == flat(rows, q) + seq![x],
    decreases rows.len(),
{
    if rows.len() == 0 {
        assert(seq![x] + flat(rows, q) =~= flat(rows, q) + seq![x]);
    } else {
        let front = rows.drop_last();
        lemma_all_same(front, q, x);
        let last = q(rows[rows.len() - 1]);
        assert(flat(rows, q) == flat(front, q) + last);
        if last.len() == 0 {
            assert(flat(rows, q) =~= flat(front, q));
        } else {
            assert(seq![x] + (flat(front, q) + seq![x]) =~= (seq![x] + flat(front, q)) + seq![x]);
        }
    }
}

/// Two sorted orders of the same rows give the same values, where rows that tie do.
#[verifier::spinoff_prover]
proof fn lemma_same_flat(
    a: Seq<Record>,
    b: Seq<Record>,
    by: spec_fn(Record, Record) -> Stand,
    q: spec_fn(Record) -> Seq<Value>,
)
    requires
        a.to_multiset() == b.to_multiset(),
        goes_on(a, by),
        goes_on(b, by),
        forall|x: Record, y: Record| #[trigger] by(y, x) == turned(by(x, y)),
        forall|i: int, j: int|
            0 <= i < a.len() && 0 <= j < a.len() && by(#[trigger] a[i], #[trigger] a[j]) is Tied
                ==> same_or_none(q(a[i]), q(a[j])),
        forall|i: int| 0 <= i < a.len() ==> q(#[trigger] a[i]).len() <= 1,
    ensures
        flat(a, q) == flat(b, q),
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert(a.len() == a.to_multiset().len() && b.len() == b.to_multiset().len());
    if a.len() > 0 {
        let (front, x) = (a.drop_last(), a.last());
        let n = a.len() - 1;
        assert(a[n] == x);
        vstd::seq_lib::to_multiset_contains(a, x);
        vstd::seq_lib::to_multiset_contains(b, x);
        assert(a.contains(x));
        let p = choose|p: int| 0 <= p < b.len() && b[p] == x;
        let less = b.remove(p);
        let (head, tail) = (b.take(p), b.skip(p + 1));
        assert(front =~= a.remove(n));
        assert(front.to_multiset() =~= a.to_multiset().remove(x));
        assert(less.to_multiset() =~= b.to_multiset().remove(x));
        assert(less =~= head + tail);
        assert(b =~= head + seq![x] + tail);
        assert forall|i: int, j: int| 0 <= i < j < less.len() implies !(by(
            #[trigger] less[i],
            #[trigger] less[j],
        ) is After) by {
            let (k, m) = (
                if i < p {
                    i
                } else {
                    i + 1
                },
                if j < p {
                    j
                } else {
                    j + 1
                },
            );
            assert(less[i] == b[k] && less[j] == b[m] && k < m);
        }
        assert forall|i: int, j: int| 0 <= i < j < front.len() implies !(by(
            #[trigger] front[i],
            #[trigger] front[j],
        ) is After) by {
            assert(front[i] == a[i] && front[j] == a[j]);
        }
        assert forall|i: int, j: int|
            0 <= i < front.len() && 0 <= j < front.len() && by(
                #[trigger] front[i],
                #[trigger] front[j],
            ) is Tied implies same_or_none(q(front[i]), q(front[j])) by {
            assert(front[i] == a[i] && front[j] == a[j]);
        }
        assert forall|i: int| 0 <= i < front.len() implies q(#[trigger] front[i]).len() <= 1 by {
            assert(front[i] == a[i]);
        }
        lemma_same_flat(front, less, by, q);
        lemma_flat_add(head, tail, q);
        lemma_flat_add(head + seq![x], tail, q);
        lemma_flat_add(head, seq![x], q);
        lemma_flat_one(x, q);
        assert(flat(a, q) == flat(front, q) + q(x));
        if q(x).len() == 0 {
            assert(flat(head, q) + q(x) =~= flat(head, q));
            assert(flat(front, q) + q(x) =~= flat(front, q));
        } else {
            let v = q(x)[0];
            assert(q(x) =~= seq![v]);
            assert forall|i: int| 0 <= i < tail.len() implies q(#[trigger] tail[i]) == seq![v] || q(
                tail[i],
            ).len() == 0 by {
                let y = b[p + 1 + i];
                assert(tail[i] == y);
                assert(!(by(b[p], b[p + 1 + i]) is After));
                vstd::seq_lib::to_multiset_contains(b, y);
                vstd::seq_lib::to_multiset_contains(a, y);
                assert(b.contains(y));
                let k = choose|k: int| 0 <= k < a.len() && a[k] == y;
                if k < n {
                    assert(!(by(a[k], a[n]) is After));
                    assert(by(x, y) is Tied) by {
                        assert(by(y, x) == turned(by(x, y)));
                    }
                    assert(by(a[n], a[k]) is Tied);
                }
            }
            lemma_all_same(tail, q, v);
            assert((flat(head, q) + seq![v]) + flat(tail, q) =~= flat(head, q) + (seq![v] + flat(
                tail,
                q,
            )));
            assert((flat(head, q) + flat(tail, q)) + seq![v] =~= flat(head, q) + (flat(tail, q)
                + seq![v]));
        }
    }
}

/// The rows of a key are in the order of the rows.
proof fn lemma_members_go_on(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
    by: spec_fn(Record, Record) -> Stand,
)
    requires
        goes_on(rows, by),
        forall|x: Record, y: Record| #[trigger] by(y, x) == turned(by(x, y)),
    ensures
        goes_on(members(rows, cells, k, false), by),
        forall|i: int|
            0 <= i < members(rows, cells, k, false).len() ==> rows.contains(
                #[trigger] members(rows, cells, k, false)[i],
            ),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let (front, last) = (rows.drop_last(), rows.last());
        let n = rows.len() - 1;
        assert(goes_on(front, by)) by {
            assert forall|i: int, j: int| 0 <= i < j < front.len() implies !(by(
                #[trigger] front[i],
                #[trigger] front[j],
            ) is After) by {
                assert(front[i] == rows[i] && front[j] == rows[j]);
            }
        }
        lemma_members_go_on(front, cells, k, by);
        let before = members(front, cells, k, false);
        let all = members(rows, cells, k, false);
        assert forall|i: int| 0 <= i < all.len() implies rows.contains(#[trigger] all[i]) by {
            if i < before.len() {
                assert(front.contains(before[i]));
                let p = choose|p: int| 0 <= p < front.len() && front[p] == before[i];
                assert(rows[p] == all[i]);
            } else {
                assert(all[i] == rows[n]);
            }
        }
        assert(by(last, last) == turned(by(last, last)));
        assert forall|i: int, j: int| 0 <= i < j < all.len() implies !(by(
            #[trigger] all[i],
            #[trigger] all[j],
        ) is After) by {
            if j < before.len() {
                assert(all[i] == before[i] && all[j] == before[j]);
            } else if i < before.len() {
                assert(all[j] == rows[n]);
                assert(front.contains(before[i]));
                let p = choose|p: int| 0 <= p < front.len() && front[p] == before[i];
                assert(rows[p] == all[i]);
            } else {
                assert(all[i] == last && all[j] == last);
            }
        }
    }
}

// ---- The values
/// What is there of the values of some rows is what the rows give to the list.
proof fn lemma_given(
    rows: Seq<Record>,
    value: spec_fn(Record) -> Value,
    q: spec_fn(Record) -> Seq<Value>,
)
    requires
        forall|row: Record| #[trigger]
            q(row) == if value(row) is Missing {
                Seq::empty()
            } else {
                seq![value(row)]
            },
    ensures
        present(rows.map_values(value)) == flat(rows, q),
    decreases rows.len(),
{
    reveal(Seq::filter);
    let all = rows.map_values(value);
    if rows.len() > 0 {
        let front = rows.drop_last();
        lemma_given(front, value, q);
        assert(all.drop_last() =~= front.map_values(value));
        assert(all.last() == value(rows.last()));
        let there = |v: Value| !(v is Missing);
        assert(present(all) =~= flat(rows, q));
    } else {
        assert(present(all) =~= Seq::empty());
    }
}

/// A value of one that a column holds, and what the node reads of it.
proof fn lemma_one_listed(s: Searched, cols: Layout, of: Of, row: Record)
    requires
        !known_read(cols, of).list,
        is_held(known_read(cols, of), read_of(s, cols, row, of)),
    ensures
        ({
            let v = read_of(s, cols, row, of);
            let x = as_tested(known_read(cols, of).kind, v);
            &&& x is Missing <==> v is Missing
            &&& values_of(v) == if v is Missing {
                Seq::empty()
            } else {
                seq![v]
            }
            &&& !(x is List) && one(x) == x
            &&& !(v is Missing) ==> is_single(x) && like(x, v)
        }),
{
    hide(super::meaning::terms::text_of);
    let v = read_of(s, cols, row, of);
    let kind = known_read(cols, of).kind;
    if !(v is Missing) {
        assert(!(v is List));
        assert(listed(v)[0] == v);
        assert(is_of(kind, v));
        lemma_one_text_read(kind, v);
        let x = as_tested(kind, v);
        if kind is Time {
            lemma_one_text_read(Kind::Text, x);
            assert(as_tested(Kind::Text, x) == x);
        }
    }
}

/// What the rows give to the list is what they have, as Splunk has it.
#[verifier::spinoff_prover]
proof fn lemma_held_like(s: Searched, cols: Layout, of: Of, rows: Seq<Record>)
    requires
        !known_read(cols, of).list,
        forall|i: int|
            0 <= i < rows.len() ==> is_held(
                known_read(cols, of),
                read_of(s, cols, #[trigger] rows[i], of),
            ),
    ensures
        ({
            let (a, b) = (flat(rows, gives_to(s, cols, of)), held_in(s, cols, rows, of));
            a.len() == b.len() && forall|i: int|
                0 <= i < a.len() ==> is_single(#[trigger] a[i]) && like(a[i], b[i])
        }),
    decreases rows.len(),
{
    hide(like);
    hide(is_held);
    hide(read_of);
    hide(as_tested);
    hide(values_of);
    hide(is_single);
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies is_held(
            known_read(cols, of),
            read_of(s, cols, #[trigger] front[i], of),
        ) by {
            assert(front[i] == rows[i]);
        }
        lemma_held_like(s, cols, of, front);
        assert(rows[rows.len() - 1] == rows.last());
        lemma_one_listed(s, cols, of, rows.last());
    }
}

/// The first 100 of them are the list.
proof fn lemma_first_listed(e: Env, a: Seq<Value>, b: Seq<Value>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> is_single(#[trigger] a[i]) && like(a[i], b[i]),
    ensures
        ({
            let v = list_of(e, Some(means::Choice::Set(100nat)), a);
            is_list(b, one(v)) && list_well(v)
        }),
{
    hide(like);
    let v = list_of(e, Some(means::Choice::Set(100nat)), a);
    if let Value::List(items) = v {
        if items.len() == 1 {
            reveal_with_fuel(one, 2);
            assert(items[0] == a[0]);
            assert(one(v) == items[0]);
            assert(one(one(v)) == items[0]);
        } else {
            assert(one(v) == v);
        }
        assert forall|i: int| 0 <= i < items.len() implies is_single(#[trigger] items[i]) && like(
            items[i],
            b[i],
        ) by {
            assert(items[i] == a[i]);
        }
    }
}

// ---- The list
/// What a `list` gives of some rows of the table is Splunk's in an order of the table.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_list_told(
    w: World,
    s: Searched,
    cols: Layout,
    ask: Asked,
    a: means::Aggregate,
    order: Running,
    values: spec_fn(Record) -> Seq<Value>,
    table: Tuples,
    mine: Seq<int>,
    turn: Site,
    here: Scope,
    found: Seq<int>,
    good: spec_fn(Record) -> bool,
)
    requires
        is_listed(cols, ask),
        as_listing(a),
        runs_so(order, a),
        ({
            let value = |row: Record|
                as_tested(known_read(cols, ask.of).kind, read_of(s, cols, row, ask.of));
            a.of matches Some(x) && forall|there: Scope|
                #![trigger within(there, here)]
                within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row))
        }),
        order matches Running::By(keys) && {
            &&& forall|row: Record| (#[trigger] values(row)).len() == keys@.len()
            &&& forall|at: Scope, k: int|
                good(at.row) && 0 <= k < keys@.len() ==> #[trigger] crate::told::worth(
                    w,
                    keys@[k].0,
                    at,
                    values(at.row)[k],
                )
            &&& forall|row: Record, k: int|
                good(row) && 0 <= k < keys@.len() ==> one(#[trigger] values(row)[k]) == values(
                    row,
                )[k]
            &&& is_sorted(table, found, ways_run(keys@), values)
            &&& ties_alike(s, cols, ask.of, table, ways_run(keys@), values)
        },
        is_order(found, table.len()),
        forall|row: Record| #[trigger]
            good(row) ==> is_held(known_read(cols, ask.of), read_of(s, cols, row, ask.of)),
        all_in(table, mine, good),
    ensures
        opentide_semantics::aggregate::aggregate(
            w.env,
            meant_agg(w, a),
            table,
            mine,
            turn,
            here,
        ) matches Ok(v) && list_told(s, cols, ask.of, table, mine, found, v) && list_well(v),
{
    hide(is_held);
    hide(read_of);
    hide(as_tested);
    hide(stands);
    hide(values_of);
    hide(list_of);
    hide(list_well);
    hide(held_in);
    hide(is_list);
    hide(opentide_semantics::keys::places);
    hide(opentide_semantics::aggregate::aggregate);
    let of = ask.of;
    let value = |row: Record| as_tested(known_read(cols, of).kind, read_of(s, cols, row, of));
    let keys = super::table::keys_of(order);
    let ways = ways_run(keys);
    let o = a.order->0;
    let j = choose|j: formal::Json| #[trigger] says_order(j, o) && runs_by(j, keys);
    lemma_order_so(w, o, j, keys, values, good);
    assert forall|row: Record| #[trigger] good(row) implies one(value(row)) == value(row) && !(
    value(row) is List) by {
        lemma_one_listed(s, cols, of, row);
    }
    let rows = lemma_list(w, a, table, mine, turn, here, place_by(values), value, good);
    let v = list_of(w.env, a.max, present(values_at(table, rows, value)));
    let by = stand(ways, values);
    let q = gives_to(s, cols, of);
    let row_at = |i: int| table[i].row;
    let first = rows_at(table, rows);
    lemma_map_multiset(rows, mine, row_at);
    assert(first =~= rows.map_values(row_at));
    assert(rows_at(table, mine) =~= mine.map_values(row_at));
    assert(values_at(table, rows, value) =~= first.map_values(value));
    lemma_given(first, value, q);
    assert forall|i: int| 0 <= i < rows.len() implies 0 <= #[trigger] rows[i] < table.len() by {
        vstd::seq_lib::to_multiset_contains(rows, rows[i]);
        vstd::seq_lib::to_multiset_contains(mine, rows[i]);
        assert(rows.contains(rows[i]));
        let m = choose|m: int| 0 <= m < mine.len() && mine[m] == rows[i];
        assert(0 <= mine[m] < table.len());
    }
    assert forall|x: Record, y: Record| #[trigger] by(y, x) == turned(by(x, y)) by {
        lemma_stands_order(ways, as_keys(values(x)), as_keys(values(y)), as_keys(values(x)));
    }
    assert(goes_on(first, by)) by {
        assert forall|i: int, j: int| 0 <= i < j < first.len() implies !(by(
            #[trigger] first[i],
            #[trigger] first[j],
        ) is After) by {
            assert(first[i] == table[rows[i]].row && first[j] == table[rows[j]].row);
            lemma_places_stand(
                ordering(w, o),
                ways,
                as_keys(values(first[i])),
                as_keys(values(first[j])),
                ways.len(),
            );
        }
    }
    assert forall|i: int| 0 <= i < first.len() implies good(#[trigger] first[i]) && q(
        first[i],
    ).len() <= 1 by {
        assert(0 <= rows[i] < table.len());
        assert(good(table[rows[i]].row));
    }
    assert forall|i: int, j: int|
        0 <= i < first.len() && 0 <= j < first.len() && by(
            #[trigger] first[i],
            #[trigger] first[j],
        ) is Tied implies same_or_none(q(first[i]), q(first[j])) by {
        reveal(ties_alike);
        assert(good(first[i]) && good(first[j]));
        assert(first[i] == table[rows[i]].row && first[j] == table[rows[j]].row);
        lemma_one_listed(s, cols, of, first[i]);
        lemma_one_listed(s, cols, of, first[j]);
        let (x, y) = (read_of(s, cols, first[i], of), read_of(s, cols, first[j], of));
        if !(x is Missing) && !(y is Missing) {
            assert(values_of(x)[0] == x && values_of(y)[0] == y);
        }
    }
    let line = arranged(table, found);
    assert(goes_on(line, by)) by {
        assert forall|i: int, j: int| 0 <= i < j < line.len() implies !(by(
            #[trigger] line[i],
            #[trigger] line[j],
        ) is After) by {
            assert(line[i] == table[found[i]].row && line[j] == table[found[j]].row);
        }
    }
    let all = flat(first, q);
    assert(list_told(s, cols, of, table, mine, found, v)) by {
        reveal(list_told);
        assert forall|cells: spec_fn(Record) -> Seq<Value>, k: Seq<Text>|
            (#[trigger] members(line, cells, k, false)).to_multiset() == rows_at(
                table,
                mine,
            ).to_multiset() implies is_list(
            held_in(s, cols, members(line, cells, k, false), of),
            one(v),
        ) by {
            let other = members(line, cells, k, false);
            lemma_members_go_on(line, cells, k, by);
            lemma_same_flat(first, other, by, q);
            assert forall|i: int| 0 <= i < other.len() implies is_held(
                known_read(cols, of),
                read_of(s, cols, #[trigger] other[i], of),
            ) by {
                vstd::seq_lib::to_multiset_contains(other, other[i]);
                vstd::seq_lib::to_multiset_contains(first, other[i]);
                assert(other.contains(other[i]));
                let m = choose|m: int| 0 <= m < first.len() && first[m] == other[i];
                assert(good(first[m]));
            }
            lemma_held_like(s, cols, of, other);
            lemma_first_listed(w.env, all, held_in(s, cols, other, of));
        }
    }
    assert(list_well(v)) by {
        assert forall|i: int| 0 <= i < first.len() implies is_held(
            known_read(cols, of),
            read_of(s, cols, #[trigger] first[i], of),
        ) by {
            assert(good(first[i]));
        }
        lemma_held_like(s, cols, of, first);
        lemma_first_listed(w.env, all, held_in(s, cols, first, of));
    }
}

} // verus!
