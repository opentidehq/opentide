//! The rows that an aggregate beside a row reads: all of the table for `eventstats`, and those up
//! to the row for `streamstats`.
//!
//! What is proved: the rows that the node's frame takes of the part of a row are those that Splunk
//! takes for it ([`lemma_frame_rows`]). Of the rows up to one that is so where no two rows tie in
//! the order of the table ([`untied`]): each node puts those that tie in an order of its own, so
//! the rows before one in a node need not be those before it in the table.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table as Tuples, is_order};
use opentide_semantics::keys::as_keys;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::beside_alike::rows_alike;
use super::beside_flow::{lemma_key_filter, lemma_key_of, lemma_part_rows};
use super::columns::texts_of;
use super::counted_flow::keys_read;
use super::counted_lists::{lemma_swapped, swapped};
use super::counted_said::rows_at;
use super::flows::{asks_of, flow_in, flowing, is_row, lemma_a_flow, may_run, ways};
use super::held::Whole;
use super::meaning::Layout;
use super::meaning::stages::rows::row_key;
use super::meaning::stages::rows::{option, option_flag, option_says, options_in};
use super::meaning::stages::statistics::{last_rows, of_key, window_size};
use super::meaning::stages::{Flow, Searched};
use super::pins::{flow_alike, loosely, row_alike};
use super::plain::Stage;
use super::table::{Running, keys_of, runs_by};
use crate::made::nodes::says_order;
use crate::told::arranged::{arranged, lemma_order_has, lemma_stands_order};
use crate::told::besides::{framed_at, has_all, key_at};
use crate::told::plans::Ground;
use crate::told::rows::{is_sorted, stands};
use crate::told::windowed::lemma_filter_once;

verus! {

// ---- Which rows
/// Which rows of a table an aggregate beside a row reads.
pub ghost enum Seen {
    /// Every one.
    All,
    /// Those before the row and, where it says so, the row; the last so many of them, or with 0
    /// all.
    UpTo(bool, nat),
}

/// The rows up to the one at a place, and with `current` that one.
pub open spec fn up_to_row(rows: Seq<Record>, i: int, current: bool) -> Seq<Record> {
    rows.take(
        if current {
            i + 1
        } else {
            i
        },
    )
}

/// These rows, for the row at a place. A window is of the rows with its key: the node has one for
/// each key, which is `global=f`, and without a key it is `global=t` too.
pub open spec fn seen_at(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    seen: Seen,
    rows: Seq<Record>,
    i: int,
) -> Seq<Record> {
    match seen {
        Seen::All => rows,
        Seen::UpTo(current, n) => if n > 0 {
            last_rows(of_key(s, cols, by, up_to_row(rows, i, current), rows[i]), n)
        } else {
            up_to_row(rows, i, current)
        },
    }
}

/// Whether a stage is an `eventstats` without an option, or a `streamstats` with those that Splunk
/// takes, but for `allnum=t`.
pub(in crate::spl) open spec fn is_beside_stage(of: Stage) -> bool {
    ||| of.name@ == "eventstats"@ && of.options@.len() == 0
    ||| {
        &&& of.name@ == "streamstats"@
        &&& options_in(of, stream_options())
        &&& option_flag(of, "allnum"@) && !option_says(of, "allnum"@)
        &&& option_flag(of, "current"@) && option_flag(of, "global"@)
        &&& window_size(of) is Some
    }
}

/// The options of a `streamstats`.
pub open spec fn stream_options() -> Seq<Text> {
    seq!["allnum"@, "current"@, "global"@, "window"@]
}

/// What the aggregates of such a stage read.
pub(in crate::spl) open spec fn seen_of(of: Stage) -> Seen {
    if of.name@ == "eventstats"@ {
        Seen::All
    } else {
        Seen::UpTo(
            option(of, "current"@) is None || option_says(of, "current"@),
            window_size(of)->0,
        )
    }
}

/// Whether a `streamstats` says `global=f`: its window is then of the rows with the key of each.
pub(in crate::spl) open spec fn of_each_key(of: Stage) -> bool {
    !(option(of, "global"@) is None || option_says(of, "global"@))
}

/// Whether only the last rows are read.
pub open spec fn is_short(seen: Seen) -> bool {
    seen matches Seen::UpTo(_, n) && n > 0
}

/// The frame of the node.
pub open spec fn frame_of(seen: Seen) -> means::Frame {
    match seen {
        Seen::All => means::Frame::All,
        Seen::UpTo(current, n) => {
            let last: int = if current {
                0
            } else {
                -1
            };
            means::Frame::Rows(
                if n == 0 {
                    None
                } else {
                    Some(last - n + 1)
                },
                Some(last),
            )
        },
    }
}

/// Whether the node puts the rows of a part in the order that is asked.
pub(in crate::spl) open spec fn order_so(
    seen: Seen,
    order: Running,
    of: means::Choice<Seq<means::OrderKey>>,
) -> bool {
    match seen {
        Seen::All => of matches means::Choice::Set(all) && all.len() == 0,
        Seen::UpTo(..) => order matches Running::By(keys) ==> exists|
            j: opentide_semantics::json::Json,
        | #[trigger]
            says_order(j, of) && runs_by(j, keys@),
    }
}

/// The directions of that order.
pub(in crate::spl) open spec fn ways_in(seen: Seen, order: Running) -> Seq<(Dir, Place)> {
    match seen {
        Seen::All => Seq::empty(),
        Seen::UpTo(..) => ways(keys_of(order)),
    }
}

/// The values of its keys.
pub(in crate::spl) open spec fn values_in(
    seen: Seen,
    g: Ground,
    values: spec_fn(Ground, Record) -> Seq<Value>,
) -> spec_fn(Record) -> Seq<Value> {
    match seen {
        Seen::All => |row: Record| Seq::empty(),
        Seen::UpTo(..) => |row: Record| values(g, row),
    }
}

// ---- Rows that do not tie
/// The rows of a table, each at the place that another order gives it.
pub open spec fn in_places(rows: Seq<Record>, order: Seq<int>) -> Seq<Record> {
    order.map_values(|i: int| rows[i])
}

/// Whether no other order of the rows of an allowed table is allowed: so it is where no two rows
/// tie in the order of the table.
pub(in crate::spl) open spec fn untied(cols: Layout, may: spec_fn(Ground, Flow) -> bool) -> bool {
    forall|g: Ground, a: Flow, b: Flow, o: Seq<int>|
        #![trigger may(g, a), may(g, b), is_order(o, a.rows.len())]
        may(g, a) && may(g, b) && a.cols == cols && b.cols == cols && is_order(o, a.rows.len())
            && rows_alike(b.rows, in_places(a.rows, o)) ==> forall|i: int|
            0 <= i < o.len() ==> #[trigger] o[i] == i
}

/// So it is of the tables like these.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_untied_loosely(cols: Layout, may: spec_fn(Ground, Flow) -> bool)
    requires
        untied(cols, may),
    ensures
        untied(cols, loosely(may)),
{
    let some = loosely(may);
    assert forall|g: Ground, a: Flow, b: Flow, o: Seq<int>|
        #![trigger some(g, a), some(g, b), is_order(o, a.rows.len())]
        some(g, a) && some(g, b) && a.cols == cols && b.cols == cols && is_order(o, a.rows.len())
            && rows_alike(b.rows, in_places(a.rows, o)) implies forall|i: int|
        0 <= i < o.len() ==> #[trigger] o[i] == i by {
        let x = choose|was: Flow| #[trigger] may(g, was) && flow_alike(a, was);
        let y = choose|was: Flow| #[trigger] may(g, was) && flow_alike(b, was);
        assert(rows_alike(y.rows, in_places(x.rows, o))) by {
            assert forall|i: int| 0 <= i < y.rows.len() implies row_alike(
                #[trigger] y.rows[i],
                in_places(x.rows, o)[i],
            ) by {
                assert(row_alike(b.rows[i], in_places(a.rows, o)[i]));
                assert(row_alike(b.rows[i], y.rows[i]));
                assert(0 <= o[i] < a.rows.len());
                assert(row_alike(a.rows[o[i]], x.rows[o[i]]));
            }
        }
        assert(is_order(o, x.rows.len()));
    }
}

/// Whether no two rows of a table tie.
pub open spec fn parted(
    rows: Tuples,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
) -> bool {
    forall|i: int, j: int|
        0 <= i < rows.len() && 0 <= j < rows.len() && i != j ==> !(stands(
            ways,
            as_keys(values((#[trigger] rows[i]).row)),
            as_keys(values((#[trigger] rows[j]).row)),
            ways.len(),
        ) is Tied)
}

/// No two rows tie where each allowed table has one order.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_parted(
    g: Ground,
    of: Whole,
    cols: Layout,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    rows: Tuples,
)
    requires
        order is By,
        flowing(g, of, cols, order, values, may, rows),
        untied(cols, may),
    ensures
        parted(rows, ways(keys_of(order)), |row: Record| values(g, row)),
{
    hide(stands);
    hide(is_row);
    hide(ways);
    hide(row_alike);
    let n = rows.len();
    let by = ways(keys_of(order));
    let mine = |row: Record| values(g, row);
    let found = lemma_a_flow(g, of, cols, order, values, may, rows);
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n && i != j implies !(stands(
        by,
        as_keys(mine((#[trigger] rows[i]).row)),
        as_keys(mine((#[trigger] rows[j]).row)),
        by.len(),
    ) is Tied) by {
        let (x, y) = (as_keys(mine(rows[i].row)), as_keys(mine(rows[j].row)));
        if stands(by, x, y, by.len()) is Tied {
            lemma_stands_order(by, x, y, x);
            lemma_order_has(found, n, i);
            lemma_order_has(found, n, j);
            let a = choose|a: int| 0 <= a < found.len() && found[a] == i;
            let b = choose|b: int| 0 <= b < found.len() && found[b] == j;
            let (p, q) = if a < b {
                (a, b)
            } else {
                (b, a)
            };
            lemma_swapped(rows, found, by, mine, p, q);
            let other = swapped(found, p, q);
            assert(may_run(g, order, values, rows, other));
            let (f, h) = (flow_in(cols, rows, found), flow_in(cols, rows, other));
            assert(may(g, f) && may(g, h));
            let all = Seq::new(n, |k: int| k);
            let o = swapped(all, p, q);
            assert(is_order(o, f.rows.len()));
            assert(rows_alike(h.rows, in_places(f.rows, o))) by {
                assert forall|k: int| 0 <= k < n implies row_alike(
                    #[trigger] h.rows[k],
                    in_places(f.rows, o)[k],
                ) by {
                    assert(h.rows[k] == rows[other[k]].row);
                    assert(in_places(f.rows, o)[k] == rows[found[o[k]]].row);
                    assert(other[k] == found[o[k]]);
                    assert(0 <= other[k] < n);
                    assert(is_row(g, of, cols, rows[other[k]].row));
                    lemma_itself(g, of, cols, rows[other[k]].row);
                }
            }
            assert(o[p] == q);
        }
    }
}

/// A row is like itself.
proof fn lemma_itself(g: Ground, of: Whole, cols: Layout, row: Record)
    requires
        is_row(g, of, cols, row),
    ensures
        row_alike(row, row),
{
}

// ---- The rows of a frame
/// Two rows do not stand both ways.
proof fn lemma_one_way(
    rows: Tuples,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    x: int,
    y: int,
)
    requires
        parted(rows, ways, values),
        0 <= x < rows.len() && 0 <= y < rows.len(),
        !(stands(
            ways,
            as_keys(values(rows[x].row)),
            as_keys(values(rows[y].row)),
            ways.len(),
        ) is After),
        !(stands(
            ways,
            as_keys(values(rows[y].row)),
            as_keys(values(rows[x].row)),
            ways.len(),
        ) is After),
    ensures
        x == y,
{
    hide(stands);
    let (a, b) = (as_keys(values(rows[x].row)), as_keys(values(rows[y].row)));
    lemma_stands_order(ways, a, b, a);
    if x != y {
        assert(!(stands(ways, a, b, ways.len()) is Tied));
    }
}

/// Rows that do not tie have one order.
proof fn lemma_one_order(
    rows: Tuples,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    a: Seq<int>,
    b: Seq<int>,
)
    requires
        parted(rows, ways, values),
        is_sorted(rows, a, ways, values),
        is_sorted(rows, b, ways, values),
        a.no_duplicates(),
        b.no_duplicates(),
        forall|j: int| #[trigger] a.contains(j) <==> b.contains(j),
        forall|j: int| #[trigger] a.contains(j) ==> 0 <= j < rows.len(),
    ensures
        a == b,
    decreases a.len(),
{
    hide(stands);
    if a.len() == 0 {
        if b.len() > 0 {
            assert(b.contains(b[0]));
            assert(a.contains(b[0]));
        }
        assert(a =~= b);
    } else {
        let (x, n) = (a.last(), a.len() - 1);
        assert(a[n] == x);
        assert(a.contains(x));
        assert(b.contains(x));
        let p = choose|p: int| 0 <= p < b.len() && b[p] == x;
        let (y, m) = (b.last(), b.len() - 1);
        assert(b[m] == y);
        assert(b.contains(y));
        assert(a.contains(y));
        let q = choose|q: int| 0 <= q < a.len() && a[q] == y;
        if x != y {
            assert(p < m && q < n);
            assert(!(stands(
                ways,
                as_keys(values(rows[b[p]].row)),
                as_keys(values(rows[b[m]].row)),
                ways.len(),
            ) is After));
            assert(!(stands(
                ways,
                as_keys(values(rows[a[q]].row)),
                as_keys(values(rows[a[n]].row)),
                ways.len(),
            ) is After));
            lemma_one_way(rows, ways, values, x, y);
        }
        let (c, d) = (a.drop_last(), b.drop_last());
        lemma_but_last(a);
        lemma_but_last(b);
        assert(is_sorted(rows, c, ways, values)) by {
            assert forall|i: int, j: int| #![trigger c[i], c[j]] 0 <= i < j < c.len() implies !(
            stands(
                ways,
                as_keys(values(rows[c[i]].row)),
                as_keys(values(rows[c[j]].row)),
                ways.len(),
            ) is After) by {
                assert(c[i] == a[i] && c[j] == a[j]);
            }
        }
        assert(is_sorted(rows, d, ways, values)) by {
            assert forall|i: int, j: int| #![trigger d[i], d[j]] 0 <= i < j < d.len() implies !(
            stands(
                ways,
                as_keys(values(rows[d[i]].row)),
                as_keys(values(rows[d[j]].row)),
                ways.len(),
            ) is After) by {
                assert(d[i] == b[i] && d[j] == b[j]);
            }
        }
        lemma_one_order(rows, ways, values, c, d);
        assert(a =~= c.push(x));
        assert(b =~= d.push(x));
    }
}

/// Numbers that are each there once, without the last.
proof fn lemma_but_last(a: Seq<int>)
    requires
        a.len() > 0,
        a.no_duplicates(),
    ensures
        a.drop_last().no_duplicates(),
        forall|j: int| #[trigger] a.drop_last().contains(j) <==> a.contains(j) && j != a.last(),
{
    let c = a.drop_last();
    assert forall|j: int| #[trigger] c.contains(j) <==> a.contains(j) && j != a.last() by {
        if c.contains(j) {
            let i = choose|i: int| 0 <= i < c.len() && c[i] == j;
            assert(a[i] == j);
        }
        if a.contains(j) && j != a.last() {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == j;
            assert(c[i] == j);
        }
    }
}

/// The same of the last rows: the part is the rows with the key, in the one order of the table.
#[verifier::spinoff_prover]
proof fn lemma_short_rows(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    seen: Seen,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    rows: Tuples,
    found: Seq<int>,
    o: int,
    part: Seq<int>,
    i: int,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row),
        is_order(found, rows.len()),
        0 <= o < found.len(),
        0 <= i < part.len(),
        part[i] == found[o],
        part.no_duplicates(),
        forall|j: int| #[trigger]
            part.contains(j) <==> 0 <= j < rows.len() && has_all(
                keys_read(asks_of(g, of), cols, by),
                rows,
                j,
            ) && key_at(keys_read(asks_of(g, of), cols, by), rows, j) == key_at(
                keys_read(asks_of(g, of), cols, by),
                rows,
                found[o],
            ),
        is_sorted(rows, part, ways, values),
        is_sorted(rows, found, ways, values),
        parted(rows, ways, values),
        is_short(seen),
    ensures
        ({
            let mine = framed_at(g.env, frame_of(seen), rows, part, i);
            &&& rows_at(rows, mine).to_multiset() == of_key(
                asks_of(g, of),
                cols,
                by,
                seen_at(asks_of(g, of), cols, by, seen, arranged(rows, found), o),
                rows[found[o]].row,
            ).to_multiset()
            &&& forall|m: int| 0 <= m < mine.len() ==> 0 <= #[trigger] mine[m] < rows.len()
        }),
{
    hide(is_row);
    hide(stands);
    hide(has_all);
    hide(key_at);
    hide(row_key);
    let (s, keys) = (asks_of(g, of), keys_read(asks_of(g, of), cols, by));
    let r = found[o];
    let mine = framed_at(g.env, frame_of(seen), rows, part, i);
    assert(found.no_duplicates());
    let keep = |j: int| has_all(keys, rows, j) && key_at(keys, rows, j) == key_at(keys, rows, r);
    let all = found.filter(keep);
    lemma_filter_once(found, keep);
    lemma_sorted_filter(rows, ways, values, found, keep);
    assert forall|j: int| #[trigger] part.contains(j) <==> all.contains(j) by {
        if 0 <= j < rows.len() {
            lemma_order_has(found, rows.len(), j);
        }
        if found.contains(j) {
            let b = choose|b: int| 0 <= b < found.len() && found[b] == j;
            assert(0 <= found[b] < rows.len());
        }
    }
    assert forall|j: int| #[trigger] part.contains(j) implies 0 <= j < rows.len() by {}
    lemma_one_order(rows, ways, values, part, all);
    let (current, n) = match seen {
        Seen::UpTo(current, n) => (current, n),
        Seen::All => (false, 0),
    };
    assert(seen == Seen::UpTo(current, n) && n > 0);
    assert(keep(r));
    lemma_filter_taken(found, keep, o);
    let last = if current {
        i + 1
    } else {
        i
    };
    let taken = if current {
        o + 1
    } else {
        o
    };
    let first = if n >= last {
        0
    } else {
        last - n
    };
    assert(all[i] == found[o]);
    assert(all.take(i + 1) == found.take(o + 1).filter(keep));
    assert(found.take(taken).filter(keep) =~= part.take(last));
    assert(mine =~= part.subrange(first, last));
    assert forall|k: int| 0 <= k < mine.len() implies 0 <= #[trigger] mine[k] < rows.len() by {
        assert(part.contains(part[first + k]));
    }
    let table = arranged(rows, found);
    let far = up_to_row(table, o, current);
    assert(far =~= arranged(rows, found.take(taken)));
    assert(table[o] == rows[r].row);
    let some = found.take(taken);
    assert forall|j: int| 0 <= j < some.len() implies 0 <= #[trigger] some[j] < rows.len() by {
        assert(some[j] == found[j]);
    }
    assert(some.no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < some.len() && 0 <= b < some.len() && a != b implies some[a] != some[b] by {
            assert(some[a] == found[a] && some[b] == found[b]);
        }
    }
    assert forall|j: int| 0 <= j < some.len() implies keep(#[trigger] some[j]) == (row_key(
        s,
        cols,
        by,
        rows[some[j]].row,
    ) == row_key(s, cols, by, rows[r].row)) by {
        assert(0 <= some[j] < rows.len());
        lemma_key_of(g, of, cols, by, rows, some[j], r);
    }
    lemma_key_filter(g, of, cols, by, rows, some, r, keep);
    let mine_of = of_key(s, cols, by, far, table[o]);
    assert(mine_of == arranged(rows, part.take(last)));
    let read = seen_at(s, cols, by, seen, table, o);
    assert(read == last_rows(mine_of, n));
    assert(read =~= rows_at(rows, mine));
    let same = |row: Record| row_key(s, cols, by, row) == row_key(s, cols, by, table[o]);
    assert forall|k: int| 0 <= k < read.len() implies same(#[trigger] read[k]) by {
        let j = part[first + k];
        assert(part.contains(j));
        assert(read[k] == rows[j].row);
        lemma_key_of(g, of, cols, by, rows, j, r);
    }
    opentide_semantics::algebra::seqs::lemma_filter_all(read, same);
    assert(of_key(s, cols, by, read, table[o]) == read);
}

/// The members of some that pass, of the rows in an order, are in it too.
proof fn lemma_sorted_filter(
    rows: Tuples,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    order: Seq<int>,
    keep: spec_fn(int) -> bool,
)
    requires
        is_sorted(rows, order, ways, values),
    ensures
        is_sorted(rows, order.filter(keep), ways, values),
    decreases order.len(),
{
    hide(stands);
    reveal(Seq::filter);
    if order.len() > 0 {
        let before = order.drop_last();
        assert(is_sorted(rows, before, ways, values)) by {
            assert forall|i: int, j: int| 0 <= i < j < before.len() implies !(stands(
                ways,
                as_keys(values(rows[#[trigger] before[i]].row)),
                as_keys(values(rows[#[trigger] before[j]].row)),
                ways.len(),
            ) is After) by {
                assert(before[i] == order[i] && before[j] == order[j]);
            }
        }
        lemma_sorted_filter(rows, ways, values, before, keep);
        if keep(order.last()) {
            let (done, out) = (before.filter(keep), order.filter(keep));
            assert(out == done.push(order.last()));
            assert forall|i: int, j: int| 0 <= i < j < out.len() implies !(stands(
                ways,
                as_keys(values(rows[#[trigger] out[i]].row)),
                as_keys(values(rows[#[trigger] out[j]].row)),
                ways.len(),
            ) is After) by {
                if j == done.len() {
                    before.lemma_filter_contains_rev(keep, done[i]);
                    let a = choose|a: int| 0 <= a < before.len() && before[a] == done[i];
                    assert(order[a] == out[i] && order[order.len() - 1] == out[j]);
                } else {
                    assert(out[i] == done[i] && out[j] == done[j]);
                }
            }
        }
    }
}

/// The members that pass of those up to a place are the first of all that pass.
proof fn lemma_filter_taken(of: Seq<int>, keep: spec_fn(int) -> bool, o: int)
    requires
        of.no_duplicates(),
        0 <= o < of.len(),
        keep(of[o]),
    ensures
        forall|i: int|
            0 <= i < of.filter(keep).len() && of.filter(keep)[i] == of[o] ==> {
                &&& of.take(o + 1).filter(keep) == #[trigger] of.filter(keep).take(i + 1)
                &&& of.take(o).filter(keep) == of.filter(keep).take(i)
            },
{
    let (head, tail, all) = (of.take(o + 1), of.skip(o + 1), of.filter(keep));
    assert(of =~= head + tail);
    Seq::filter_distributes_over_add(head, tail, keep);
    let done = of.take(o).filter(keep);
    assert(head =~= of.take(o).push(of[o]));
    assert(head.filter(keep) == done.push(of[o])) by {
        reveal(Seq::filter);
        assert(head.drop_last() =~= of.take(o));
    }
    lemma_filter_once(of, keep);
    assert forall|i: int| 0 <= i < all.len() && all[i] == of[o] implies {
        &&& head.filter(keep) == #[trigger] all.take(i + 1)
        &&& done == all.take(i)
    } by {
        let c = done.len() as int;
        assert(all[c] == of[o]);
        assert(c == i);
        assert(all.take(i + 1) =~= head.filter(keep));
        assert(all.take(i) =~= done);
    }
}

/// The rows of a frame are, in some order, those that Splunk takes for the row at place `o` of the
/// table.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_frame_rows(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    seen: Seen,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    rows: Tuples,
    found: Seq<int>,
    o: int,
    part: Seq<int>,
    i: int,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row),
        is_order(found, rows.len()),
        0 <= o < found.len(),
        0 <= i < part.len(),
        part[i] == found[o],
        has_all(keys_read(asks_of(g, of), cols, by), rows, found[o]),
        part.no_duplicates(),
        forall|j: int| #[trigger]
            part.contains(j) <==> 0 <= j < rows.len() && has_all(
                keys_read(asks_of(g, of), cols, by),
                rows,
                j,
            ) && key_at(keys_read(asks_of(g, of), cols, by), rows, j) == key_at(
                keys_read(asks_of(g, of), cols, by),
                rows,
                found[o],
            ),
        seen is UpTo ==> is_sorted(rows, part, ways, values) && is_sorted(rows, found, ways, values)
            && parted(rows, ways, values),
    ensures
        ({
            let mine = framed_at(g.env, frame_of(seen), rows, part, i);
            &&& rows_at(rows, mine).to_multiset() == of_key(
                asks_of(g, of),
                cols,
                by,
                seen_at(asks_of(g, of), cols, by, seen, arranged(rows, found), o),
                rows[found[o]].row,
            ).to_multiset()
            &&& forall|m: int| 0 <= m < mine.len() ==> 0 <= #[trigger] mine[m] < rows.len()
        }),
{
    hide(is_row);
    hide(has_all);
    hide(key_at);
    hide(stands);
    let keys = keys_read(asks_of(g, of), cols, by);
    let r = found[o];
    let mine = framed_at(g.env, frame_of(seen), rows, part, i);
    assert(found.no_duplicates());
    let some = match seen {
        Seen::All => found,
        Seen::UpTo(current, n) => found.take(
            if current {
                o + 1
            } else {
                o
            },
        ),
    };
    if is_short(seen) {
        lemma_short_rows(g, of, cols, by, seen, ways, values, rows, found, o, part, i);
        return;
    }
    let m = match seen {
        Seen::All => part.len() as int,
        Seen::UpTo(current, n) => if current {
            i + 1
        } else {
            i
        },
    };
    assert(mine =~= part.subrange(0, m));
    assert(arranged(rows, some) =~= seen_at(
        asks_of(g, of),
        cols,
        by,
        seen,
        arranged(rows, found),
        o,
    ));
    assert forall|k: int| 0 <= k < mine.len() implies 0 <= #[trigger] mine[k] < rows.len() by {
        assert(mine[k] == part[k]);
        assert(part.contains(part[k]));
    }
    assert forall|j: int| #[trigger]
        mine.contains(j) <==> some.contains(j) && has_all(keys, rows, j) && key_at(keys, rows, j)
            == key_at(keys, rows, r) by {
        if mine.contains(j) {
            let a = choose|a: int| 0 <= a < mine.len() && mine[a] == j;
            assert(part[a] == j && part.contains(j));
            lemma_order_has(found, rows.len(), j);
            let b = choose|b: int| 0 <= b < found.len() && found[b] == j;
            if seen is UpTo {
                if a == i {
                    assert(b == o);
                } else if b > o {
                    assert(!(stands(
                        ways,
                        as_keys(values(rows[part[a]].row)),
                        as_keys(values(rows[part[i]].row)),
                        ways.len(),
                    ) is After));
                    assert(!(stands(
                        ways,
                        as_keys(values(rows[found[o]].row)),
                        as_keys(values(rows[found[b]].row)),
                        ways.len(),
                    ) is After));
                    lemma_one_way(rows, ways, values, j, r);
                } else {
                    assert(b != o);
                }
                assert(some[b] == j);
            }
        }
        if some.contains(j) && has_all(keys, rows, j) && key_at(keys, rows, j) == key_at(
            keys,
            rows,
            r,
        ) {
            let b = choose|b: int| 0 <= b < some.len() && some[b] == j;
            assert(found[b] == j);
            assert(part.contains(j));
            let a = choose|a: int| 0 <= a < part.len() && part[a] == j;
            if seen is UpTo {
                if b == o {
                    assert(a == i);
                } else if a > i {
                    assert(!(stands(
                        ways,
                        as_keys(values(rows[part[i]].row)),
                        as_keys(values(rows[part[a]].row)),
                        ways.len(),
                    ) is After));
                    assert(!(stands(
                        ways,
                        as_keys(values(rows[found[b]].row)),
                        as_keys(values(rows[found[o]].row)),
                        ways.len(),
                    ) is After));
                    lemma_one_way(rows, ways, values, j, r);
                } else {
                    assert(a != i);
                }
            }
            assert(mine[a] == j);
        }
    }
    lemma_part_rows(g, of, cols, by, rows, some, r, mine);
}

} // verus!
