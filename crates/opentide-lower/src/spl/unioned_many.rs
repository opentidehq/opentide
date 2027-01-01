//! The rows of any number of tables that can stand in one: those of each behind those of the one
//! before, or woven, as `unioned::mixed` has them.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table as Tuples, Tuple, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::Lowering;
use super::appended::can_mix;
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, lemma_a_flow, may_run, names,
    order_known, rows_in, ways,
};
use super::held::{Whole, laid_out};
use super::meaning::stages::joined::{
    made_in_some, mixed_cols, same_field, same_fields, some_knows, text_in_all, woven as is_woven,
};
use super::meaning::stages::rows::newest_first as is_newest_first;
use super::meaning::stages::statistics::honest;
use super::meaning::stages::{Flow, on_row};
use super::meaning::{Layout, can_hold, column_of, is_arrival, known_of, may_have, place_of, read};
use super::table::{Running, Table, any_text, keys_of};
use super::woven::{
    by_time, is_ranked, lemma_all_rows, lemma_newest, lemma_ranks, lemma_side_order,
    lemma_side_runs, lemma_time_known, lemma_two_kept, rank, time_values, times,
};
use crate::form::Value as _;
use crate::made::nodes::{is_node, lemma_union_says};
use crate::made::{each, says_plan};
use crate::told::arranged::arranged;
use crate::told::plans::{Ground, ground, has_plans, lemma_node, lemma_table_of, table_of};
use crate::told::rows::{is_sorted, stands};

verus! {

// ---- What is said of the tables
/// A layout as the meaning has it: in a closed table nothing reads whether the time of indexing
/// is still the event's own, and the meaning has it not.
pub(in crate::spl) open spec fn plain_layout(cols: Layout) -> Layout {
    Layout { arrival: cols.arrival && !cols.closed, ..cols }
}

/// Whether the rows of each table come behind those of the one before.
pub(in crate::spl) open spec fn in_turn(whence: Seq<(int, int)>) -> bool {
    forall|k: int, l: int|
        0 <= k < l < whence.len() ==> (#[trigger] whence[k]).0 <= (#[trigger] whence[l]).0
}

/// Whether a table has the rows of all these: in turn, or, where they stream, each table's in
/// their order, newest first while they have the event's own time.
pub(in crate::spl) open spec fn puts(streams: bool, subs: Seq<Flow>, after: Flow) -> bool {
    &&& mixed_cols(
        subs.map_values(|f: Flow| f.cols),
        Flow { cols: plain_layout(after.cols), rows: after.rows },
    )
    &&& streams && after.cols.clock is Own ==> is_newest_first(after.rows)
    &&& exists|whence: Seq<(int, int)>| #[trigger]
        is_woven(subs, after.cols, after.rows, whence) && (!streams ==> in_turn(whence))
}

/// The tables that are so of some that are allowed.
pub(in crate::spl) open spec fn stacked(
    streams: bool,
    mays: Seq<spec_fn(Ground, Flow) -> bool>,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, after: Flow|
        exists|subs: Seq<Flow>| #[trigger]
            puts(streams, subs, after) && subs.len() == mays.len() && forall|i: int|
                0 <= i < mays.len() ==> (#[trigger] mays[i])(g, subs[i])
}

/// Whether every two of the tables can stand in one.
pub(in crate::spl) open spec fn all_mix(parts: Seq<Layout>) -> bool {
    forall|i: int, j: int|
        0 <= i < parts.len() && 0 <= j < parts.len() ==> can_mix(
            #[trigger] parts[i],
            #[trigger] parts[j],
        )
}

/// Whether the columns of several can be said of their rows: where some may have another column,
/// every column is said to be texts, so none but the `_time` of the tables may be one of times.
/// And a table whose `_time` is a column has it, and it is no list.
pub(in crate::spl) open spec fn can_say(parts: Seq<Layout>) -> bool {
    &&& parts.len() > 0
    &&& forall|i: int|
        0 <= i < parts.len() ==> (#[trigger] parts[i]).elements == Map::<Text, Text>::empty()
    &&& (forall|i: int| 0 <= i < parts.len() ==> (#[trigger] parts[i]).closed) || forall|
        i: int,
        name: Text,
    |
        0 <= i < parts.len() && #[trigger] parts[i].known.contains_key(name)
            && parts[i].known[name].kind is Time ==> name == "_time"@ && parts[i].clock is Column
    &&& forall|i: int|
        0 <= i < parts.len() && (#[trigger] parts[i]).clock is Column
            ==> parts[i].known.contains_key("_time"@) && !parts[i].known["_time"@].list
}

/// Whether what is said of one column takes all that another does.
pub(in crate::spl) open spec fn takes(
    to: super::table::Column,
    from: super::table::Column,
) -> bool {
    forall|v: Value| #[trigger] can_hold(from, v) ==> can_hold(to, v)
}

/// Whether a row of one table is one of a table with these columns.
pub(in crate::spl) open spec fn widens(from: Layout, to: Layout) -> bool {
    &&& to.clock == from.clock
    &&& from.clock is Own ==> !to.known.contains_key("_time"@)
    &&& is_arrival(to, "_indextime"@) == is_arrival(from, "_indextime"@)
    &&& to.elements == Map::<Text, Text>::empty()
    &&& from.elements == Map::<Text, Text>::empty()
    &&& forall|name: Text| #[trigger] from.known.contains_key(name) ==> to.known.contains_key(name)
    &&& !from.closed ==> !to.closed
    &&& forall|name: Text, v: Value|
        to.known.contains_key(name) && (may_have(from, name) || v is Missing)
            && #[trigger] can_hold(known_of(from, name), v) ==> can_hold(
            #[trigger] to.known[name],
            v,
        )
}

/// Whether these are the columns of all.
pub(in crate::spl) open spec fn mixes(parts: Seq<Layout>, to: Layout) -> bool {
    &&& parts.len() > 0
    &&& forall|i: int| 0 <= i < parts.len() ==> widens(#[trigger] parts[i], to)
    &&& to.closed <==> forall|i: int| 0 <= i < parts.len() ==> (#[trigger] parts[i]).closed
    &&& (to.arrival && !to.closed) <==> forall|i: int|
        0 <= i < parts.len() ==> is_arrival(#[trigger] parts[i], "_indextime"@)
    &&& forall|name: Text| #[trigger] to.known.contains_key(name) <==> some_knows(parts, name)
    &&& forall|name: Text| #[trigger]
        to.known.contains_key(name) ==> (to.known[name].kind is Str ==> text_in_all(parts, name))
            && (to.known[name].evaluated ==> made_in_some(parts, name))
}

// ---- One row
/// A row of one table is a row of the wider one, with the same fields.
#[verifier::spinoff_prover]
proof fn lemma_wider_row(g: Ground, of: Whole, from: Layout, to: Layout, row: Record)
    requires
        widens(from, to),
        is_row(g, of, from, row),
    ensures
        is_row(g, of, to, row),
        same_fields(from, row, to, row),
{
    let s = asks_of(g, of);
    let (was, on) = (on_row(s, from, row), on_row(s, to, row));
    assert(forall|at: Text| read(on, at) == read(was, at));
    assert forall|name: Text| #[trigger] place_of(to, name) == place_of(from, name) by {}
    assert forall|name: Text| #[trigger] to.known.contains_key(name) implies can_hold(
        to.known[name],
        read(on, column_of(name)),
    ) by {
        let v = read(was, column_of(name));
        assert(may_have(from, name) || v is Missing);
        if from.known.contains_key(name) {
            assert(can_hold(from.known[name], v));
        } else {
            assert(can_hold(any_text(), v));
        }
        assert(!(name == "_time"@ && from.clock is Own));
        assert(!is_arrival(from, name));
        assert(can_hold(known_of(from, name), v));
    }
    assert forall|name: Text| !#[trigger] may_have(to, name) implies read(
        on,
        column_of(name),
    ) is Missing by {
        assert(!may_have(from, name));
    }
    assert forall|name: Text| !to.known.contains_key(name) implies can_hold(
        any_text(),
        #[trigger] read(on, column_of(name)),
    ) by {
        assert(!from.known.contains_key(name));
        assert(can_hold(any_text(), read(was, column_of(name))));
    }
    assert(laid_out(on));
    assert forall|name: Text|
        super::expression::as_splunk_holds(#[trigger] super::meaning::field(on, name)) by {
        assert(super::meaning::field(on, name) == super::meaning::field(was, name));
    }
    assert(same_field(from, row, to, row, "_time"@));
    assert(same_field(from, row, to, row, "_indextime"@));
}

/// What is said of the columns holds of all rows.
#[verifier::spinoff_prover]
proof fn lemma_mixed_all(g: Ground, of: Whole, parts: Seq<Layout>, after: Flow)
    requires
        mixes(parts, after.cols),
        all_mix(parts),
        rows_in(g, of, after),
    ensures
        mixed_cols(parts, Flow { cols: plain_layout(after.cols), rows: after.rows }),
{
    let cols = after.cols;
    let plain = plain_layout(cols);
    assert(widens(parts[0], cols));
    assert forall|i: int| 0 <= i < parts.len() implies (#[trigger] parts[i]).clock == cols.clock
        && is_arrival(parts[i], "_indextime"@) == is_arrival(cols, "_indextime"@) by {
        assert(widens(parts[i], cols));
    }
    assert forall|name: Text| #[trigger] plain.known.contains_key(name) implies honest(
        plain.known[name],
        text_in_all(parts, name),
        made_in_some(parts, name),
        after.rows,
        column_of(name),
    ) by {
        let c = cols.known[name];
        assert forall|i: int| 0 <= i < after.rows.len() implies can_hold(
            c,
            super::meaning::stages::rows::at(#[trigger] after.rows[i], column_of(name)),
        ) by {
            let row = after.rows[i];
            assert(is_row(g, of, cols, row));
            let on = on_row(asks_of(g, of), cols, row);
            assert(can_hold(on.cols.known[name], read(on, column_of(name))));
        }
    }
}

// ---- The blocks of a flattened sequence
/// Where the part of this number begins.
spec fn start<A>(of: Seq<Seq<A>>, i: int) -> int {
    of.take(i).flatten().len() as int
}

/// The place, among all, of a row of one part.
spec fn place<A>(of: Seq<Seq<A>>, i: int, j: int) -> int {
    start(of, i) + j
}

/// For each place of the parts in one, the part and the place in it.
#[verifier::spinoff_prover]
proof fn lemma_blocks<A>(of: Seq<Seq<A>>) -> (whence: Seq<(int, int)>)
    ensures
        whence.len() == of.flatten().len(),
        forall|g: int|
            0 <= g < whence.len() ==> {
                let (i, j) = #[trigger] whence[g];
                &&& 0 <= i < of.len() && 0 <= j < of[i].len()
                &&& of.flatten()[g] == of[i][j]
                &&& g == start(of, i) + j
            },
        forall|i: int, j: int|
            0 <= i < of.len() && 0 <= j < of[i].len() ==> 0 <= #[trigger] place(of, i, j)
                < whence.len() && whence[place(of, i, j)] == (i, j),
        in_turn(whence),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.flatten() =~= Seq::<A>::empty());
        Seq::empty()
    } else {
        let (rest, last) = (of.drop_last(), of.last());
        let n = rest.len() as int;
        let before = lemma_blocks(rest);
        assert(of =~= rest + seq![last]);
        vstd::seq_lib::lemma_flatten_concat(rest, seq![last]);
        seq![last].lemma_flatten_one_element();
        assert(of.flatten() =~= rest.flatten() + last);
        assert forall|i: int| 0 <= i <= n implies #[trigger] start(of, i) == start(rest, i) by {
            assert(of.take(i) =~= rest.take(i));
        }
        assert(rest.take(n) =~= rest);
        let whence = before + Seq::new(last.len(), |j: int| (n, j));
        assert forall|g: int| 0 <= g < whence.len() implies {
            let (i, j) = #[trigger] whence[g];
            &&& 0 <= i < of.len() && 0 <= j < of[i].len()
            &&& of.flatten()[g] == of[i][j]
            &&& g == start(of, i) + j
        } by {
            if g < before.len() {
                assert(whence[g] == before[g]);
                assert(of[before[g].0] == rest[before[g].0]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < of.len() && 0 <= j < of[i].len() implies 0
            <= #[trigger] place(of, i, j) < whence.len() && whence[place(of, i, j)] == (i, j) by {
            assert(start(of, i) == start(rest, i));
            if i < n {
                assert(of[i] == rest[i]);
                let g = place(rest, i, j);
                assert(0 <= g < before.len() && before[g] == (i, j));
                assert(whence[g] == before[g]);
            } else {
                assert(rest.take(n) =~= rest);
                assert(start(of, i) == before.len());
                assert(whence[before.len() + j] == (n, j));
            }
        }
        assert forall|k: int, l: int| 0 <= k < l < whence.len() implies (#[trigger] whence[k]).0
            <= (#[trigger] whence[l]).0 by {
            if l < before.len() {
                assert(whence[k] == before[k] && whence[l] == before[l]);
            } else if k < before.len() {
                assert(whence[k] == before[k]);
            }
        }
        whence
    }
}

proof fn lemma_same_len<A, B>(a: Seq<Seq<A>>, b: Seq<Seq<B>>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).len() == b[i].len(),
    ensures
        a.flatten().len() == b.flatten().len(),
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.len() - 1 implies (#[trigger] a.drop_first()[i]).len()
            == b.drop_first()[i].len() by {
            assert(a[i + 1].len() == b[i + 1].len());
        }
        lemma_same_len(a.drop_first(), b.drop_first());
        assert(a[0].len() == b[0].len());
    }
}

// ---- The rows in turn
/// The rows of each table, in an order of its own, one behind the other.
#[verifier::spinoff_prover]
proof fn lemma_in_turn(
    parts: Seq<Layout>,
    cols: Layout,
    ts: Seq<Tuples>,
    founds: Seq<Seq<int>>,
) -> (r: (Seq<int>, Seq<(int, int)>))
    requires
        parts.len() == ts.len() == founds.len(),
        forall|i: int| 0 <= i < ts.len() ==> is_order(#[trigger] founds[i], ts[i].len()),
        forall|i: int, j: int|
            0 <= i < ts.len() && 0 <= j < ts[i].len() ==> same_fields(
                parts[i],
                (#[trigger] ts[i][j]).row,
                cols,
                ts[i][j].row,
            ),
    ensures
        is_order(r.0, ts.flatten().len()),
        is_woven(
            Seq::new(ts.len(), |i: int| flow_in(parts[i], ts[i], founds[i])),
            cols,
            arranged(ts.flatten(), r.0),
            r.1,
        ),
        in_turn(r.1),
{
    hide(same_fields);
    let subs = Seq::new(ts.len(), |i: int| flow_in(parts[i], ts[i], founds[i]));
    let rows = Seq::new(ts.len(), |i: int| subs[i].rows);
    assert forall|i: int| 0 <= i < ts.len() implies (#[trigger] rows[i]).len() == ts[i].len() by {
        assert(is_order(founds[i], ts[i].len()));
    }
    let whence = lemma_blocks(rows);
    let flat = lemma_blocks(ts);
    lemma_same_len(rows, ts);
    assert forall|i: int| 0 <= i <= ts.len() implies #[trigger] start(rows, i) == start(ts, i) by {
        lemma_same_len(rows.take(i), ts.take(i));
    }
    let found = Seq::new(
        whence.len(),
        |g: int| start(ts, whence[g].0) + founds[whence[g].0][whence[g].1],
    );
    assert forall|g: int| 0 <= g < found.len() implies {
        &&& 0 <= #[trigger] found[g] < ts.flatten().len()
        &&& flat[found[g]] == (whence[g].0, founds[whence[g].0][whence[g].1])
    } by {
        let (i, j) = whence[g];
        assert(is_order(founds[i], ts[i].len()));
        let x = founds[i][j];
        assert(0 <= x < ts[i].len());
        assert(flat[place(ts, i, x)] == (i, x));
    }
    assert forall|g: int, h: int| 0 <= g < h < found.len() implies #[trigger] found[g]
        != #[trigger] found[h] by {
        let (i, j) = whence[g];
        let (k, l) = whence[h];
        if found[g] == found[h] {
            assert(flat[found[g]] == flat[found[h]]);
            assert(is_order(founds[i], ts[i].len()));
            assert(j == l) by {
                if j < l {
                    assert(founds[i][j] != founds[i][l]);
                } else if l < j {
                    assert(founds[i][l] != founds[i][j]);
                }
            }
        }
    }
    let all = arranged(ts.flatten(), found);
    assert(all =~= rows.flatten()) by {
        assert forall|g: int| 0 <= g < found.len() implies #[trigger] all[g]
            == rows.flatten()[g] by {
            let (i, j) = whence[g];
            let x = founds[i][j];
            assert(0 <= found[g] < ts.flatten().len());
            assert(flat[found[g]] == (i, x));
            assert(ts.flatten()[found[g]] == ts[i][x]);
        }
    }
    assert forall|k: int| 0 <= k < whence.len() implies {
        let (s, r) = #[trigger] whence[k];
        &&& 0 <= s < subs.len() && 0 <= r < subs[s].rows.len()
        &&& same_fields(subs[s].cols, subs[s].rows[r], cols, all[k])
    } by {
        let (i, j) = whence[k];
        assert(is_order(founds[i], ts[i].len()));
        assert(subs[i].rows == rows[i]);
        assert(all[k] == rows[i][j]);
        assert(rows[i][j] == ts[i][founds[i][j]].row);
    }
    assert forall|k: int, l: int|
        0 <= k < l < whence.len() && (#[trigger] whence[k]).0 == (
        #[trigger] whence[l]).0 implies whence[k].1 < whence[l].1 by {}
    assert(whence.no_duplicates());
    assert forall|s: int, r: int|
        0 <= s < subs.len() && 0 <= r < subs[s].rows.len() implies #[trigger] whence.contains(
        (s, r),
    ) by {
        assert(rows[s] == subs[s].rows);
        assert(whence[place(rows, s, r)] == (s, r));
    }
    (found, whence)
}

// ---- The rows in any order
/// Whether a place of all rows is one of a table's.
spec fn of_block(ts: Seq<Tuples>, i: int) -> spec_fn(int) -> bool {
    |g: int| start(ts, i) <= g < start(ts, i) + ts[i].len()
}

/// The order that one of all gives the rows of one table.
spec fn own_order(ts: Seq<Tuples>, found: Seq<int>, i: int) -> Seq<int> {
    found.filter(of_block(ts, i)).map_values(|g: int| g - start(ts, i))
}

/// The rows of all, in any order, are those of each table in the order they have there.
#[verifier::spinoff_prover]
proof fn lemma_any_order(parts: Seq<Layout>, cols: Layout, ts: Seq<Tuples>, found: Seq<int>) -> (r:
    Seq<(int, int)>)
    requires
        parts.len() == ts.len(),
        is_order(found, ts.flatten().len()),
        forall|i: int, j: int|
            0 <= i < ts.len() && 0 <= j < ts[i].len() ==> same_fields(
                parts[i],
                (#[trigger] ts[i][j]).row,
                cols,
                ts[i][j].row,
            ),
    ensures
        forall|i: int|
            0 <= i < ts.len() ==> is_order(#[trigger] own_order(ts, found, i), ts[i].len()),
        is_woven(
            Seq::new(ts.len(), |i: int| flow_in(parts[i], ts[i], own_order(ts, found, i))),
            cols,
            arranged(ts.flatten(), found),
            r,
        ),
{
    hide(same_fields);
    let flat = lemma_blocks(ts);
    let n = ts.flatten().len();
    let subs = Seq::new(ts.len(), |i: int| flow_in(parts[i], ts[i], own_order(ts, found, i)));
    assert forall|i: int| 0 <= i < ts.len() implies is_order(
        #[trigger] own_order(ts, found, i),
        ts[i].len(),
    ) by {
        let f = of_block(ts, i);
        if ts[i].len() > 0 {
            let last = ts[i].len() - 1;
            assert(flat[place(ts, i, last as int)] == (i, last as int));
            lemma_side_order(found, f, ts[i].len() as int, start(ts, i), n);
        } else {
            assert forall|g: int| 0 <= g < n implies #[trigger] f(g) == (0 <= g < 0) by {}
            lemma_side_order(found, f, 0, 0, n);
            assert(own_order(ts, found, i) =~= found.filter(f).map_values(|g: int| g - 0)) by {
                assert(found.filter(f).len() == 0) by {
                    lemma_ranks(found, f);
                    if found.filter(f).len() > 0 {
                        assert(is_ranked(found, f, found.filter(f)[0], 0));
                    }
                }
            }
        }
    }
    let whence = Seq::new(
        found.len(),
        |p: int| (flat[found[p]].0, rank(found, of_block(ts, flat[found[p]].0), p)),
    );
    let all = arranged(ts.flatten(), found);
    assert forall|p: int| 0 <= p < found.len() implies {
        let g = #[trigger] found[p];
        &&& 0 <= g < n
        &&& of_block(ts, flat[g].0)(g)
    } by {
        let g = found[p];
        assert(0 <= g < n);
        let (i, j) = flat[g];
    }
    assert forall|k: int| 0 <= k < whence.len() implies {
        let (s, r) = #[trigger] whence[k];
        &&& 0 <= s < subs.len() && 0 <= r < subs[s].rows.len()
        &&& same_fields(subs[s].cols, subs[s].rows[r], cols, all[k])
    } by {
        let g = found[k];
        assert(0 <= g < n);
        let (i, j) = flat[g];
        let f = of_block(ts, i);
        lemma_ranks(found, f);
        assert(f(found[k]));
        let r = rank(found, f, k);
        assert(own_order(ts, found, i)[r] == g - start(ts, i));
        assert(subs[i].rows[r] == ts[i][j].row);
        assert(all[k] == ts[i][j].row);
    }
    assert forall|k: int, l: int|
        0 <= k < l < whence.len() && (#[trigger] whence[k]).0 == (
        #[trigger] whence[l]).0 implies whence[k].1 < whence[l].1 by {
        let i = whence[k].0;
        lemma_ranks(found, of_block(ts, i));
        assert(0 <= found[k] < n && 0 <= found[l] < n);
        assert(of_block(ts, i)(found[k]) && of_block(ts, i)(found[l]));
    }
    assert(whence.no_duplicates()) by {
        assert forall|k: int, l: int| 0 <= k < l < whence.len() implies whence[k] != whence[l] by {
            if whence[k].0 == whence[l].0 {
                assert(whence[k].1 < whence[l].1);
            }
        }
    }
    assert forall|s: int, r: int|
        0 <= s < subs.len() && 0 <= r < subs[s].rows.len() implies #[trigger] whence.contains(
        (s, r),
    ) by {
        let f = of_block(ts, s);
        lemma_ranks(found, f);
        assert(is_order(own_order(ts, found, s), ts[s].len()));
        assert(r < found.filter(f).len());
        assert(is_ranked(found, f, found.filter(f)[r], r));
        let k = choose|k: int|
            0 <= k < found.len() && #[trigger] found[k] == found.filter(f)[r] && f(found[k])
                && rank(found, f, k) == r;
        let g = found[k];
        assert(flat[place(ts, s, g - start(ts, s))] == (s, g - start(ts, s)));
        assert(whence[k] == (s, r));
    }
    whence
}

/// An order by the time, of all rows, is one of each table's.
proof fn lemma_own_sorted(
    ts: Seq<Tuples>,
    found: Seq<int>,
    i: int,
    values: spec_fn(Record) -> Seq<Value>,
    by: Seq<(Dir, Place)>,
)
    requires
        0 <= i < ts.len(),
        is_order(found, ts.flatten().len()),
        is_sorted(ts.flatten(), found, by, values),
        is_order(own_order(ts, found, i), ts[i].len()),
    ensures
        is_sorted(ts[i], own_order(ts, found, i), by, values),
{
    let flat = lemma_blocks(ts);
    let f = of_block(ts, i);
    let own = own_order(ts, found, i);
    assert forall|r: int, q: int| #![trigger own[r], own[q]] 0 <= r < q < own.len() implies !(
    stands(
        by,
        opentide_semantics::keys::as_keys(values(ts[i][own[r]].row)),
        opentide_semantics::keys::as_keys(values(ts[i][own[q]].row)),
        by.len(),
    ) is After) by {
        let (k, l) = lemma_two_kept(found, f, r, q);
        assert(own[r] == found[k] - start(ts, i));
        assert(own[q] == found[l] - start(ts, i));
        assert(0 <= own[r] < ts[i].len() && 0 <= own[q] < ts[i].len());
        assert(flat[place(ts, i, own[r])] == (i, own[r]));
        assert(flat[place(ts, i, own[q])] == (i, own[q]));
        assert(ts.flatten()[found[k]] == ts[i][own[r]]);
        assert(ts.flatten()[found[l]] == ts[i][own[q]]);
    }
}

// ---- One run
/// The rows of all in one run.
#[verifier::spinoff_prover]
proof fn lemma_all_flowing(
    me: Lowering,
    w: World,
    tables: Seq<Table>,
    to: Table,
    streams: bool,
    mays: Seq<spec_fn(Ground, Flow) -> bool>,
    us: Seq<spec_fn(Ground, Record) -> Seq<Value>>,
    ts: Seq<Tuples>,
)
    requires
        has_plans(w, names(me)),
        tables.len() == mays.len() == us.len() == ts.len(),
        all_mix(tables.map_values(|t: Table| cols_of(t))),
        mixes(tables.map_values(|t: Table| cols_of(t)), cols_of(to)),
        to.order is By ==> streams && by_time(to.order) && forall|i: int|
            0 <= i < tables.len() ==> by_time((#[trigger] tables[i]).order),
        streams ==> to.order is By || !(cols_of(to).clock is Own),
        forall|i: int|
            0 <= i < tables.len() ==> order_known(names(me), (#[trigger] tables[i]).order, us[i]),
        forall|i: int|
            0 <= i < tables.len() ==> flowing(
                ground(w),
                me.whole(),
                cols_of(#[trigger] tables[i]),
                tables[i].order,
                us[i],
                mays[i],
                ts[i],
            ),
    ensures
        flowing(
            ground(w),
            me.whole(),
            cols_of(to),
            to.order,
            times(),
            stacked(streams, mays),
            ts.flatten(),
        ),
{
    hide(is_row);
    hide(same_fields);
    hide(mixed_cols);
    hide(is_woven);
    hide(mixes);
    hide(can_mix);
    let (g, of) = (ground(w), me.whole());
    let parts = tables.map_values(|t: Table| cols_of(t));
    let (cols, all, n) = (cols_of(to), ts.flatten(), tables.len());
    let flat = lemma_blocks(ts);
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < ts[i].len() implies is_row(
        g,
        of,
        cols,
        (#[trigger] ts[i][j]).row,
    ) && same_fields(parts[i], ts[i][j].row, cols, ts[i][j].row) by {
        assert(widens(parts[i], cols)) by {
            reveal(mixes);
        }
        assert(flowing(g, of, cols_of(tables[i]), tables[i].order, us[i], mays[i], ts[i]));
        lemma_wider_row(g, of, parts[i], cols, ts[i][j].row);
    }
    assert forall|k: int| 0 <= k < all.len() implies is_row(
        g,
        of,
        cols,
        (#[trigger] all[k]).row,
    ) by {
        let (i, j) = flat[k];
        assert(all[k] == ts[i][j]);
    }
    if to.order is By {
        let t = times();
        let by = seq![(Dir::Desc, Place::Last)];
        let when = |row: Record| time_values(g, row);
        assert(ways(keys_of(to.order)) =~= by);
        assert((|row: Record| t(g, row)) =~= when);
        assert forall|found: Seq<int>| #[trigger]
            may_run(g, to.order, t, all, found) implies stacked(streams, mays)(
            g,
            flow_in(cols, all, found),
        ) by {
            let whence = lemma_any_order(parts, cols, ts, found);
            let subs = Seq::new(n, |i: int| flow_in(parts[i], ts[i], own_order(ts, found, i)));
            let after = flow_in(cols, all, found);
            assert forall|i: int| 0 <= i < n implies (#[trigger] mays[i])(g, subs[i]) by {
                assert(by_time(tables[i].order));
                assert(ways(keys_of(tables[i].order)) =~= by);
                assert(flowing(g, of, cols_of(tables[i]), tables[i].order, us[i], mays[i], ts[i]));
                assert(order_known(names(me), tables[i].order, us[i]));
                assert(is_order(own_order(ts, found, i), ts[i].len()));
                lemma_own_sorted(ts, found, i, when, by);
                lemma_side_runs(
                    me,
                    w,
                    tables[i].order,
                    us[i],
                    parts[i],
                    ts[i],
                    own_order(ts, found, i),
                );
            }
            lemma_all_rows(g, of, cols, all, found);
            assert(subs.map_values(|f: Flow| f.cols) =~= parts);
            lemma_mixed_all(g, of, parts, after);
            if cols.clock is Own {
                lemma_newest(g, of, cols, all, found);
            }
            assert(puts(streams, subs, after));
        }
    } else {
        let founds = Seq::new(
            n,
            |i: int|
                choose|found: Seq<int>|
                    may_run(g, tables[i].order, us[i], ts[i], found) && mays[i](
                        g,
                        flow_in(parts[i], ts[i], found),
                    ),
        );
        assert forall|i: int| 0 <= i < n implies is_order(#[trigger] founds[i], ts[i].len())
            && mays[i](g, flow_in(parts[i], ts[i], founds[i])) by {
            assert(flowing(g, of, cols_of(tables[i]), tables[i].order, us[i], mays[i], ts[i]));
            let found = lemma_a_flow(g, of, parts[i], tables[i].order, us[i], mays[i], ts[i]);
        }
        let (found, whence) = lemma_in_turn(parts, cols, ts, founds);
        let subs = Seq::new(n, |i: int| flow_in(parts[i], ts[i], founds[i]));
        let after = flow_in(cols, all, found);
        lemma_all_rows(g, of, cols, all, found);
        assert(subs.map_values(|f: Flow| f.cols) =~= parts);
        lemma_mixed_all(g, of, parts, after);
        assert forall|i: int| 0 <= i < n implies (#[trigger] mays[i])(g, subs[i]) by {
            assert(is_order(founds[i], ts[i].len()));
        }
        assert(puts(streams, subs, after));
        assert(may_run(g, to.order, times(), all, found));
    }
}

/// A `union` of any number is read as one of as many.
proof fn lemma_union_many(j: formal::Json, of: Seq<formal::Json>, p: means::Plan)
    requires
        is_node(j, "union"@, seq![("inputs"@, formal::Json::List(of))]),
        says_plan(j, p),
    ensures
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == of.len()
            && forall|i: int| 0 <= i < of.len() ==> says_plan(#[trigger] of[i], inputs[i]),
{
    reveal_strlit("inputs");
    reveal_strlit("node");
    reveal_strlit("tag");
    let members = seq![("inputs"@, formal::Json::List(of))];
    assert("inputs"@.len() == 6 && "node"@.len() == 4 && "tag"@.len() == 3);
    lemma_node(j, "union"@, members);
    assert(members[0].0 == "inputs"@);
    assert(opentide_semantics::canonical::get(j, "tag"@) is None);
    lemma_union_says(j, p);
}

/// The table of all.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_stacked(
    me: Lowering,
    tables: Seq<Table>,
    to: Table,
    streams: bool,
    mays: Seq<spec_fn(Ground, Flow) -> bool>,
)
    requires
        tables.len() == mays.len(),
        forall|i: int| 0 <= i < tables.len() ==> flows(me, #[trigger] tables[i], mays[i]),
        all_mix(tables.map_values(|t: Table| cols_of(t))),
        mixes(tables.map_values(|t: Table| cols_of(t)), cols_of(to)),
        to.order is By ==> streams && by_time(to.order) && super::table::reads(
            keys_of(to.order)[0].0,
            "$time"@,
        ) && forall|i: int| 0 <= i < tables.len() ==> by_time((#[trigger] tables[i]).order),
        streams ==> to.order is By || !(cols_of(to).clock is Own),
        is_node(
            to.plan.formal(),
            "union"@,
            seq![("inputs"@, each(tables.map_values(|t: Table| t.plan)))],
        ),
    ensures
        flows(me, to, stacked(streams, mays)),
{
    hide(all_mix);
    hide(mixes);
    hide(flowing);
    reveal(flows);
    let (all, of, n) = (names(me), me.whole(), tables.len());
    assert(flows(me, tables[0], mays[0])) by {
        reveal(mixes);
    }
    let us = Seq::new(
        n,
        |i: int|
            choose|u: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
                order_known(all, tables[i].order, u) && table_of(
                    tables[i].plan.formal(),
                    all,
                    as_told(of, cols_of(tables[i]), tables[i].order, u, mays[i]),
                ),
    );
    assert forall|i: int| 0 <= i < n implies order_known(all, (#[trigger] tables[i]).order, us[i])
        && table_of(
        tables[i].plan.formal(),
        all,
        as_told(of, cols_of(tables[i]), tables[i].order, us[i], mays[i]),
    ) by {
        assert(flows(me, tables[i], mays[i]));
    }
    let more = as_told(of, cols_of(to), to.order, times(), stacked(streams, mays));
    let plans = tables.map_values(|t: Table| t.plan);
    let said = plans.map_values(|p: crate::form::Plan| p.formal());
    assert(table_of(to.plan.formal(), all, more)) by {
        reveal(table_of);
        assert(each(plans) == formal::Json::List(said)) by {
            assert(each(plans)->List_0 =~= said);
        }
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && more(ground(w), rows)) by {
            lemma_union_many(to.plan.formal(), said, p);
            crate::told::windows::lemma_union_tells(w, p, at);
            if let means::Plan::Union { inputs, .. } = p {
                let ts = crate::told::windows::input_tables(w, inputs, at);
                assert forall|i: int| 0 <= i < n implies {
                    &&& (#[trigger] crate::told::windows::input_table(w, inputs, at, i)) is Ok
                    &&& flowing(
                        ground(w),
                        of,
                        cols_of(tables[i]),
                        tables[i].order,
                        us[i],
                        mays[i],
                        ts[i],
                    )
                } by {
                    assert(said[i] == tables[i].plan.formal());
                    assert(says_plan(said[i], inputs[i]));
                    assert(order_known(all, tables[i].order, us[i]));
                    lemma_table_of(
                        w,
                        tables[i].plan.formal(),
                        inputs[i],
                        at.part(i as nat),
                        all,
                        as_told(of, cols_of(tables[i]), tables[i].order, us[i], mays[i]),
                    );
                }
                lemma_all_flowing(me, w, tables, to, streams, mays, us, ts);
            }
        }
    }
    if to.order is By {
        lemma_time_known(me, to.order);
    }
    assert(order_known(all, to.order, times()));
}

} // verus!
