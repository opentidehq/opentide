//! `top n by e` (#5243): the lowering of the stage gives the first `n` rows in the order of a
//! key, as KQL's meaning allows.
//!
//! The lowering sets the key as a column of its own ([`ORDER`]), keeps the first rows by it and
//! drops it again. So `top` is covered where no row has a column of that name, and where the key
//! comes to a value at each row, one that a module and KQL both can order ([`can_order`]). A
//! NaN is not one: Kusto has it next to the nulls, `asc` after them and `desc` before, and to
//! a module it is no null. The rows before the stage may come in any way. A query that reads the
//! order of its rows keeps the key's column, and is not covered.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{
    Fate, Scope, Site, Stop, Table as Tuples, Tuple, as_map, each_row, is_order,
};
use opentide_semantics::json as formal;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{
    Key, Record, Text, Value, column, in_order, key, lemma_one_is_the_same_key, one, over, with,
};
use opentide_semantics::words::{Dir, KeepTies, PastKeep, Place};
use vstd::prelude::*;

use super::Kql;
use super::cut::{
    is_cut, keeps_so_many, lemma_first_rows, lemma_written_count, orders_by, written_count,
};
use super::extended::lemma_one_fate;
use super::frame::{asked, covered, goes_on, had_room, lemma_given_here, means_term, walks_term};
use super::meaning::tables::rows::{exactly, in_order_of, reorders, then};
use super::meaning::tables::{
    after, comes_before, count_of, first_stop, in_keys_order, in_sorted_order, is_null, key_at,
    keyed, on_row, sorted, sorted_of, sorts_of, step, taken, ways_of,
};
use super::meaning::values::asks;
use super::meaning::{Asked, Tabled, found, kept_as, plain, read, value};
use super::scalar::Row;
use super::sorted::{by_ways, lemma_comes_stands, lemma_no_stop, order_is_read, sort_key};
use super::staged::{
    after_stage, all_fit, at_work, bare, bare_rows, carries, covers_stage, fits_row, gives,
    gives_so, lemma_fits, runs, sees, stands as holds_here, stood, walks_stage,
};
use super::tree::{Does, Expr, Says, Sort, Stage};
use super::types::{Table, Type};
use crate::cql::flow::maps::{lemma_drops, lemma_sets, says_map};
use crate::esql::value::doubled;
use crate::form::{Order, Term, Value as _};
use crate::made::nodes::{is_node, lemma_order_key, lemma_set, order_key, says_order_key};
use crate::made::{each, each_pair, says_plan, says_term};
use crate::told::applied::{
    lemma_column_there, lemma_filter_in_order, lemma_less_map, lemma_over_in_order, lemma_over_map,
    lemma_same_columns, lemma_staying_dropped, lemma_with_in_order, lemma_with_map, less,
};
use crate::told::firsts::lemma_firsts_node;
use crate::told::rows::{
    directions, is_sorted, lemma_keep_sorted_on, lemma_map_each, lemma_map_tells,
    lemma_stands_order, mapped, set_fates, set_on, stands, within,
};
use crate::told::{first_in, gives as term_gives, outcomes};

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
verus! {

// ------------------------------------------------------------------ what is covered
/// The column that holds the key.
pub(in crate::kql) open spec fn key_name() -> Text {
    "order::1"@
}

/// Whether a key can be ordered at a row, which has no column of the key's name: whatever it
/// may come to is a value, and to a module it is missing just where KQL has a null of it, or a
/// NaN, which to a module is not.
pub(in crate::kql) open spec fn can_order(q: Asked, t: Tabled, e: Expr, row: Record) -> bool {
    &&& covered(on_row(q, t, row), e)
    &&& !as_map(row).contains_key(key_name())
    &&& forall|f: Fate<Value>| #[trigger]
        value(on_row(q, t, row), e)(f) ==> (f matches Ok(v) && (key(v) is Missing <==> is_null(v)))
}

/// Whether the proof covers a `top` of this table.
pub(in crate::kql) open spec fn covers_top(
    q: Asked,
    t: Tabled,
    n: Option<Expr>,
    by: Option<Sort>,
) -> bool {
    &&& keeps_so_many(n)
    &&& by matches Some(by) && by.by matches Some(e) && {
        &&& exists|row: Record| #[trigger] fits_row(q, t, row) && covered(on_row(q, t, row), e)
        &&& forall|rows: Seq<Record>, i: int|
            (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> can_order(
                q,
                t,
                e,
                #[trigger] rows[i],
            )
    }
}

// ------------------------------------------------------------------ the tables
/// Whether these are the one column of the key.
pub(in crate::kql) open spec fn sets_key(set: Seq<(String, Term)>, of: Term) -> bool {
    set.len() == 1 && set[0].0@ == key_name() && set[0].1 == of
}

/// The order of the key alone.
pub(in crate::kql) open spec fn by_key(
    order: Seq<(String, Dir, Place)>,
    way: (bool, bool),
) -> bool {
    &&& order.len() == 1
    &&& order[0].0@ == key_name()
    &&& (order[0].1, order[0].2) == by_ways(seq![way])[0]
}

/// Whether a table has the key as a column, by which its rows are to be sorted.
pub(in crate::kql) open spec fn is_keyed(
    from: Table,
    to: Table,
    of: Term,
    way: (bool, bool),
) -> bool {
    &&& to == (Table { plan: to.plan, order: to.order, ..from })
    &&& by_key(to.order@, way)
    &&& exists|set: Seq<(String, Term)>| #[trigger]
        sets_key(set, of) && is_node(
            to.plan.formal(),
            "map"@,
            seq![("input"@, from.plan.formal()), ("set"@, each_pair(set))],
        )
}

/// Whether these are the names of the columns that hold an order.
pub(in crate::kql) open spec fn names_order(
    gone: Seq<String>,
    order: Seq<(String, Dir, Place)>,
) -> bool {
    &&& gone.len() == order.len()
    &&& forall|i: int| 0 <= i < gone.len() ==> (#[trigger] gone[i])@ == order[i].0@
}

/// Whether a table is another without the columns that hold its order.
pub(in crate::kql) open spec fn has_no_order(from: Table, to: Table) -> bool {
    &&& to == (Table { plan: to.plan, order: to.order, ..from })
    &&& to.order@.len() == 0
    &&& exists|gone: Seq<String>| #[trigger]
        names_order(gone, from.order@) && is_node(
            to.plan.formal(),
            "map"@,
            seq![
                ("input"@, from.plan.formal()),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, each(gone)),
            ],
        )
}

// ------------------------------------------------------------------ the order of the key
/// A row that does not stand after another by its key does not come after it.
proof fn lemma_not_after(a: Value, b: Value, way: (bool, bool))
    requires
        key(a) is Missing <==> is_null(a),
        key(b) is Missing <==> is_null(b),
        !(stands(by_ways(seq![way]), seq![key(a)], seq![key(b)], 1) is After),
    ensures
        !comes_before(seq![b], seq![a], seq![way], 0),
{
    let ways = seq![way];
    let by = by_ways(ways);
    let (x, y) = (seq![a], seq![b]);
    if comes_before(y, x, ways, 0) {
        lemma_comes_stands(y, x, ways, 0);
        assert(x.map_values(|v: Value| sort_key(v)) =~= seq![key(a)]);
        assert(y.map_values(|v: Value| sort_key(v)) =~= seq![key(b)]);
        lemma_stands_order(by, seq![key(b)], seq![key(a)], seq![key(a)]);
    }
}

/// Rows sorted by what their keys come to are what the sort allows.
proof fn lemma_in_keys_order(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    vs: Seq<Value>,
    order: Seq<int>,
)
    requires
        s.is matches Does::Top(_, Some(by)) && by.by is Some,
        (t.may)(Ok(rows)),
        vs.len() == rows.len(),
        is_order(order, rows.len()),
        forall|i: int|
            0 <= i < rows.len() ==> key_at(q, t, s, rows[i], 0, Ok(#[trigger] vs[i])) && (key(
                vs[i],
            ) is Missing <==> is_null(vs[i])),
        forall|i: int, j: int|
            #![trigger order[i], order[j]]
            0 <= i < j < order.len() ==> !(stands(
                by_ways(ways_of(sorts_of(s))),
                seq![key(vs[order[i]])],
                seq![key(vs[order[j]])],
                1,
            ) is After),
    ensures
        (in_keys_order(q, t, s).may)(Ok(in_order_of(rows, order))),
{
    let ways = ways_of(sorts_of(s));
    assert(ways =~= seq![ways[0]]);
    let all = vs.map_values(|v: Value| seq![v]);
    let fates = vs.map_values(|v: Value| seq![Ok::<Value, Stop>(v)]);
    let f = Ok::<Seq<Record>, Stop>(in_order_of(rows, order));
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] fates[i]).len() == sorts_of(
        s,
    ).len() && forall|j: int|
        0 <= j < sorts_of(s).len() ==> keyed(q, t, s, rows)(i, j, #[trigger] fates[i][j]) by {
        assert(key_at(q, t, s, rows[i], 0, Ok(vs[i])));
        assert(fates[i][0] == Ok::<Value, Stop>(vs[i]));
    }
    lemma_no_stop(fates, rows.len());
    let back = fates.map_values(|k: Seq<Fate<Value>>| k.map_values(|v: Fate<Value>| v->Ok_0));
    assert(back =~= all) by {
        assert forall|i: int| 0 <= i < all.len() implies back[i] == all[i] by {
            assert(back[i] =~= all[i]);
        }
    }
    assert(in_sorted_order(all, order, ways)) by {
        assert forall|i: int, j: int| 0 <= i < j < order.len() implies !comes_before(
            #[trigger] all[order[j]],
            #[trigger] all[order[i]],
            ways,
            0,
        ) by {
            let (a, b) = (order[i], order[j]);
            assert(0 <= a < rows.len() && 0 <= b < rows.len());
            lemma_not_after(vs[a], vs[b], ways[0]);
        }
    }
    let was = Ok::<Seq<Record>, Stop>(rows);
    assert(reorders(exactly(was), was, order, f));
    assert(sorted_of(sorts_of(s), keyed(q, t, s, rows), rows, fates, order, f));
    assert((t.may)(was));
}

// ------------------------------------------------------------------ the column of the key
/// A row with the column of its key, and the same row once the column is gone.
proof fn lemma_with_key(row: Record, v: Value)
    requires
        in_order(row),
        !as_map(row).contains_key(key_name()),
    ensures
        in_order(with(row, key_name(), v)),
        column(Value::Map(with(row, key_name(), v)), key_name()) == v,
        less(with(row, key_name(), v), |n: Text| n == key_name()) == row,
{
    let name = key_name();
    let gone = |n: Text| n == name;
    let more = with(row, name, v);
    lemma_with_in_order(row, name, v);
    lemma_with_map(row, name, v);
    lemma_column_there(more, name);
    lemma_less_map(more, gone);
    lemma_filter_in_order(more, |c: (Text, Value)| !gone(c.0));
    assert(as_map(less(more, gone)) =~= as_map(row)) by {
        assert forall|n: Text|
            as_map(less(more, gone)).contains_key(n) == #[trigger] as_map(row).contains_key(n) by {
            assert(as_map(more).contains_key(n) == (as_map(row).contains_key(n) || n == name));
        }
        assert forall|n: Text| #[trigger] as_map(less(more, gone)).contains_key(n) implies as_map(
            less(more, gone),
        )[n] == as_map(row)[n] by {
            assert(as_map(less(more, gone))[n] == as_map(more)[n]);
        }
    }
    lemma_same_columns(less(more, gone), row);
}

/// Rows with the column of their keys.
spec fn has_keys(rows: Tuples, vs: Seq<Value>, out: Tuples) -> bool {
    &&& vs.len() == rows.len()
    &&& out.len() == rows.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> #[trigger] out[i] == (Tuple {
            row: with(rows[i].row, key_name(), vs[i]),
            ..rows[i]
        })
}

/// Whether each is what the key may come to at its row.
spec fn keys_at(q: Asked, t: Tabled, e: Expr, rows: Tuples, vs: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> value(on_row(q, t, rows[i].row), e)(Ok(#[trigger] vs[i]))
}

/// Whether these are the rows with the column of what the key comes to.
spec fn is_with_keys(q: Asked, t: Tabled, e: Expr, rows: Tuples, out: Tuples) -> bool {
    exists|vs: Seq<Value>| #[trigger] has_keys(rows, vs, out) && keys_at(q, t, e, rows, vs)
}

/// Rows that each give one row.
proof fn lemma_one_of_each_row(n: nat, f: spec_fn(int) -> Fate<Tuples>, out: Tuples)
    requires
        n <= out.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == Ok::<Tuples, Stop>(seq![out[i]]),
    ensures
        each_row(n, f) == Ok::<Tuples, Stop>(out.take(n as int)),
    decreases n,
{
    if n > 0 {
        lemma_one_of_each_row((n - 1) as nat, f, out);
        assert(f(n - 1) == Ok::<Tuples, Stop>(seq![out[n - 1]]));
        assert(out.take(n - 1) + seq![out[n - 1]] =~= out.take(n as int));
    } else {
        assert(out.take(0) =~= Seq::empty());
    }
}

/// Whether what a term gives of a row is what the key may come to there.
spec fn gives_key(w: World, x: means_as::Term, q: Asked, t: Tabled, e: Expr) -> bool {
    forall|row: Record, here: Scope|
        #![trigger here.part(0), on_row(q, t, row)]
        fits_row(q, t, row) && covered(on_row(q, t, row), e) && here.row == row && bare(here)
            ==> value(on_row(q, t, row), e)(term(w, x, here.part(0)))
}

/// The first `map` sets the key of each row.
proof fn lemma_keys_set(q: Asked, t: Tabled, e: Expr, w: World, p: means_as::Plan, at: Scope)
    requires
        stood(t, at),
        p matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& gives_so(q, t, w, *input, at.part(0))
            &&& set.len() == 1 && set[0].0 == key_name()
            &&& gives_key(w, set[0].1, q, t, e)
            &&& keep is None
            &&& drop.names.len() == 0 && drop.like.len() == 0
            &&& table(w, *input, at.part(0)) matches Ok(rows) ==> forall|i: int|
                0 <= i < rows.len() ==> can_order(q, t, e, (#[trigger] rows[i]).row)
        },
    ensures
        p matches means_as::Plan::Map { input, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && is_with_keys(q, t, e, rows, out),
        },
{
    lemma_map_each(w, p, at);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let here = |i: int| at.part(9).on(i as nat, rows[i].row);
            let f = |i: int|
                mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
            let vs = Seq::new(rows.len(), |i: int| term(w, set[0].1, here(i).part(0))->Ok_0);
            let out = Seq::new(
                rows.len(),
                |i: int| Tuple { row: with(rows[i].row, key_name(), vs[i]), ..rows[i] },
            );
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Tuples, Stop>(
                seq![out[i]],
            ) && value(on_row(q, t, rows[i].row), e)(Ok(vs[i])) by {
                let row = rows[i].row;
                assert(bare_rows(rows)[i] == row);
                assert(fits_row(q, t, row));
                assert(can_order(q, t, e, row));
                let got = term(w, set[0].1, here(i).part(0));
                assert(value(on_row(q, t, row), e)(got));
                assert(got == Ok::<Value, Stop>(vs[i]));
                lemma_mapped(w, set, drop, rows[i], here(i), vs[i]);
            }
            assert forall|i: int| 0 <= i < rows.len() implies value(on_row(q, t, rows[i].row), e)(
                Ok(#[trigger] vs[i]),
            ) by {
                assert(f(i) == Ok::<Tuples, Stop>(seq![out[i]]));
            }
            lemma_one_of_each_row(rows.len(), f, out);
            assert(out.take(rows.len() as int) =~= out);
            assert(each_row(rows.len(), f) == Ok::<Tuples, Stop>(out));
            assert(table(w, p, at) == each_row(rows.len(), f));
            assert(has_keys(rows, vs, out));
            assert(keys_at(q, t, e, rows, vs));
            assert(is_with_keys(q, t, e, rows, out));
        }
    }
}

/// What such a `map` makes of one row.
proof fn lemma_mapped(
    w: World,
    set: Seq<(Text, means_as::Term)>,
    drop: means_as::Naming,
    of: Tuple,
    here: Scope,
    v: Value,
)
    requires
        set.len() == 1,
        set[0].0 == key_name(),
        drop.names.len() == 0,
        drop.like.len() == 0,
        term(w, set[0].1, here.part(0)) == Ok::<Value, Stop>(v),
    ensures
        mapped(w, set, None, drop, of, here) == Ok::<Tuples, Stop>(
            seq![Tuple { row: with(of.row, key_name(), v), ..of }],
        ),
{
    let fates = set_fates(w, set, here);
    assert(fates =~= seq![Ok::<Value, Stop>(v)]);
    let at = |i: int| fates[i];
    crate::told::lemma_each(1, at);
    assert(outcomes::in_order(fates) == opentide_semantics::env::each(fates.len(), at));
    let read = outcomes::in_order(fates)->Ok_0;
    assert(at(0) == Ok::<Value, Stop>(read[0]));
    let of_set = Seq::new(set.len(), |k: int| (set[k].0, read[k]));
    assert(of_set =~= seq![(key_name(), v)]);
    crate::told::applied::lemma_staying_less(of.row, drop, drop);
    assert(over(of.row, of_set) == with(of.row, key_name(), v)) by {
        reveal_with_fuel(over, 2);
        assert(of_set.drop_last() =~= Seq::empty());
    }
}

/// The last `map` takes the key away again.
proof fn lemma_key_gone(
    w: World,
    p: means_as::Plan,
    at: Scope,
    rows: Tuples,
    vs: Seq<Value>,
    out: Tuples,
    order: Seq<int>,
    n: nat,
)
    requires
        p matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& table(w, *input, at.part(0)) == Ok::<Tuples, Stop>(first_in(out, order, n))
            &&& set.len() == 0
            &&& keep is None
            &&& drop.names == seq![key_name()] && drop.like.len() == 0
        },
        has_keys(rows, vs, out),
        is_order(order, rows.len()),
        forall|i: int|
            0 <= i < rows.len() ==> in_order((#[trigger] rows[i]).row) && !as_map(
                rows[i].row,
            ).contains_key(key_name()),
    ensures
        table(w, p, at) == Ok::<Tuples, Stop>(first_in(rows, order, n)),
{
    let none = |row: Record| Seq::<Value>::empty();
    lemma_map_tells(w, p, at, none);
    if let means_as::Plan::Map { set, keep, drop, .. } = p {
        let some = first_in(out, order, n);
        let left = some.map_values(
            |t: Tuple| Tuple { row: set_on(t.row, set, keep, drop, none(t.row)), ..t },
        );
        assert forall|i: int| 0 <= i < some.len() implies #[trigger] left[i] == first_in(
            rows,
            order,
            n,
        )[i] by {
            let k = order[i];
            assert(0 <= k < rows.len());
            assert(some[i] == out[k]);
            let row = rows[k].row;
            lemma_with_key(row, vs[k]);
            lemma_only_goes(out[k].row, drop);
            assert(Seq::new(set.len(), |k: int| (set[k].0, none(out[k].row)[k])) =~= Seq::empty());
            assert(set_on(out[k].row, set, keep, drop, none(out[k].row)) == row) by {
                assert(Seq::new(set.len(), |j: int| (set[j].0, none(out[k].row)[j]))
                    =~= Seq::empty());
            }
        }
        assert(left =~= first_in(rows, order, n));
    }
}

/// A row without the column that is dropped.
proof fn lemma_only_goes(row: Record, drop: means_as::Naming)
    requires
        drop.names == seq![key_name()],
        drop.like.len() == 0,
    ensures
        opentide_semantics::nodes::staying(row, None, drop) == less(row, |n: Text| n == key_name()),
{
    let gone = |n: Text| n == key_name();
    let named = |n: Text| drop.names.contains(n);
    lemma_staying_dropped(row, drop);
    assert(named =~= gone) by {
        assert forall|n: Text| #[trigger] named(n) == gone(n) by {
            assert(drop.names[0] == key_name());
        }
    }
}

// ------------------------------------------------------------------ one place
/// Whether three plans are the key's column, the first rows by it, and the column gone.
spec fn is_topped(
    q: Asked,
    t: Tabled,
    e: Expr,
    n: nat,
    way: (bool, bool),
    w: World,
    p: means_as::Plan,
) -> bool {
    p matches means_as::Plan::Map { input: k, set: none, keep, drop } && {
        &&& none.len() == 0 && keep is None
        &&& drop.names == seq![key_name()] && drop.like.len() == 0
        &&& *k matches means_as::Plan::Keep { input: m, n: count, per, order, ties, past } && {
            &&& count == means_as::Choice::Set(n) && per.terms.len() == 0
            &&& ties == means_as::Choice::Set(KeepTies::Pick)
            &&& past == means_as::Choice::Set(PastKeep::Cut)
            &&& order matches means_as::Choice::Set(keys) && {
                &&& keys.len() == 1
                &&& keys[0].by == means_as::Term::Field(key_name(), None)
                &&& directions(w.env, keys) == by_ways(seq![way])
            }
            &&& *m matches means_as::Plan::Map { set, keep, drop, .. } && {
                &&& set.len() == 1 && set[0].0 == key_name()
                &&& gives_key(w, set[0].1, q, t, e)
                &&& keep is None
                &&& drop.names.len() == 0 && drop.like.len() == 0
            }
        }
    }
}

/// The plan that the three read.
spec fn first_input(p: means_as::Plan) -> means_as::Plan {
    *(*(*p->Map_input)->Keep_input)->Map_input
}

/// Such plans give what `top` allows, at one place.
proof fn lemma_top_here(
    q: Asked,
    t: Tabled,
    s: Stage,
    e: Expr,
    n: nat,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is matches Does::Top(c, Some(by)) && by.by == Some(e) && covers_top(q, t, c, Some(by)),
        is_topped(q, t, e, n, ways_of(sorts_of(s))[0], w, p),
        gives_so(q, t, w, first_input(p), at.part(0).part(0).part(0)),
        stood(taken(in_keys_order(q, t, s), n as int), at),
    ensures
        gives_so(q, taken(in_keys_order(q, t, s), n as int), w, p, at),
{
    let k = *p->Map_input;
    let m = *k->Keep_input;
    let i = *m->Map_input;
    let ways = ways_of(sorts_of(s));
    assert(ways =~= seq![ways[0]]);
    let sorted_t = in_keys_order(q, t, s);
    let u = taken(sorted_t, n as int);
    let (at_k, at_m) = (at.part(0), at.part(0).part(0));
    if let Ok(rows) = table(w, i, at_m.part(0)) {
        assert forall|j: int| 0 <= j < rows.len() implies can_order(
            q,
            t,
            e,
            (#[trigger] rows[j]).row,
        ) && fits_row(q, t, rows[j].row) by {
            assert(bare_rows(rows)[j] == rows[j].row);
        }
    }
    lemma_keys_set(q, t, e, w, m, at_m);
    let own = |row: Record| seq![one(column(Value::Map(row), key_name()))];
    assert forall|here: Scope, j: int|
        within(here, at_k) && 0 <= j < k->Keep_order->Set_0.len() implies #[trigger] term_gives(
        w,
        k->Keep_order->Set_0[j].by,
        here,
        own(here.row)[j],
    ) by {
        reveal(term);
        reveal(term_gives);
    }
    lemma_keep_sorted_on(w, k, at_k, own, |row: Record| true);
    match table(w, i, at_m.part(0)) {
        Err(stop) => {
            lemma_map_each(w, p, at);
            let g = Err::<Seq<Record>, Stop>(stop);
            assert((t.may)(g));
            assert((sorted_t.may)(g));
            assert((u.may)(g));
        },
        Ok(rows) => {
            let out = table(w, m, at_m)->Ok_0;
            let vs = choose|vs: Seq<Value>| #[trigger]
                has_keys(rows, vs, out) && keys_at(q, t, e, rows, vs);
            let keys = k->Keep_order->Set_0;
            let found = choose|found: Seq<int>| #[trigger]
                is_order(found, out.len()) && is_sorted(out, found, directions(w.env, keys), own)
                    && table(w, k, at_k)->Ok_0 == first_in(out, found, n);
            lemma_key_gone(w, p, at, rows, vs, out, found, n);
            lemma_top_rows(q, t, s, e, rows, vs, out, found, own);
            let of = bare_rows(rows);
            lemma_first_rows(rows, found, n);
            let g = Ok::<Seq<Record>, Stop>(in_order_of(of, found));
            assert((sorted_t.may)(g));
            let made = first_in(rows, found, n);
            assert((u.may)(Ok::<Seq<Record>, Stop>(bare_rows(made))));
            assert forall|j: int| 0 <= j < bare_rows(made).len() implies fits_row(
                q,
                u,
                #[trigger] bare_rows(made)[j],
            ) by {
                assert(0 <= found[j] < rows.len());
                assert(bare_rows(made)[j] == rows[found[j]].row);
                assert(fits_row(q, t, rows[found[j]].row));
            }
        },
    }
}

/// Rows in the order of the column are rows in the order of the key.
proof fn lemma_top_rows(
    q: Asked,
    t: Tabled,
    s: Stage,
    e: Expr,
    rows: Tuples,
    vs: Seq<Value>,
    out: Tuples,
    found: Seq<int>,
    own: spec_fn(Record) -> Seq<Value>,
)
    requires
        s.is matches Does::Top(_, Some(by)) && by.by == Some(e),
        (t.may)(Ok(bare_rows(rows))),
        has_keys(rows, vs, out),
        own == |row: Record| seq![one(column(Value::Map(row), key_name()))],
        is_order(found, rows.len()),
        is_sorted(out, found, by_ways(ways_of(sorts_of(s))), own),
        forall|i: int|
            0 <= i < rows.len() ==> can_order(q, t, e, (#[trigger] rows[i]).row) && in_order(
                rows[i].row,
            ),
        forall|i: int|
            0 <= i < rows.len() ==> value(on_row(q, t, rows[i].row), e)(Ok(#[trigger] vs[i])),
    ensures
        (in_keys_order(q, t, s).may)(Ok(in_order_of(bare_rows(rows), found))),
{
    let by = by_ways(ways_of(sorts_of(s)));
    assert(by.len() == 1);
    let of = bare_rows(rows);
    assert forall|i: int| 0 <= i < rows.len() implies as_keys(own(out[i].row)) == seq![
        key(#[trigger] vs[i]),
    ] && key_at(q, t, s, of[i], 0, Ok(vs[i])) && (key(vs[i]) is Missing <==> is_null(vs[i])) by {
        let row = rows[i].row;
        assert(can_order(q, t, e, row));
        assert(out[i].row == with(row, key_name(), vs[i]));
        lemma_with_key(row, vs[i]);
        lemma_one_is_the_same_key(vs[i]);
        assert(as_keys(own(out[i].row)) =~= seq![key(vs[i])]);
    }
    assert forall|i: int, j: int| #![trigger found[i], found[j]] 0 <= i < j < found.len() implies !(
    stands(by, seq![key(vs[found[i]])], seq![key(vs[found[j]])], 1) is After) by {
        let (a, b) = (found[i], found[j]);
        assert(0 <= a < rows.len() && 0 <= b < rows.len());
        assert(as_keys(own(out[a].row)) == seq![key(vs[a])]);
        assert(as_keys(own(out[b].row)) == seq![key(vs[b])]);
    }
    lemma_in_keys_order(q, t, s, of, vs, found);
}

// ------------------------------------------------------------------ the plan
/// The three plans are read so.
proof fn lemma_top_node(
    from: Table,
    keyed_by: Table,
    cut: Table,
    to: Table,
    of: Term,
    q: Asked,
    t: Tabled,
    e: Expr,
    n: u32,
    way: (bool, bool),
    w: World,
    p: means_as::Plan,
)
    requires
        is_keyed(from, keyed_by, of, way),
        is_cut(keyed_by, cut, n),
        has_no_order(cut, to),
        says_plan(to.plan.formal(), p),
        forall|x: means_as::Term| #[trigger] says_term(of.formal(), x) ==> gives_key(w, x, q, t, e),
    ensures
        is_topped(q, t, e, n as nat, way, w, p),
        says_plan(from.plan.formal(), first_input(p)),
{
    let gone = choose|gone: Seq<String>| #[trigger]
        names_order(gone, cut.order@) && is_node(
            to.plan.formal(),
            "map"@,
            seq![
                ("input"@, cut.plan.formal()),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, each(gone)),
            ],
        );
    lemma_drops(to.plan.formal(), cut.plan.formal(), gone, p);
    assert(gone.map_values(|n: String| n@) =~= seq![key_name()]);
    let order = choose|order: Order| #[trigger]
        orders_by(keyed_by.order@, order) && is_node(
            cut.plan.formal(),
            "keep"@,
            seq![
                ("input"@, keyed_by.plan.formal()),
                ("n"@, n.formal()),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        );
    let k = *p->Map_input;
    lemma_firsts_node(cut.plan.formal(), keyed_by.plan.formal(), n, order, k);
    let keys = k->Keep_order->Set_0;
    lemma_order_key(order.0@[0], keys[0]);
    let by = keyed_by.order@[0];
    lemma_set::<Dir>(by.1, keys[0].dir);
    lemma_set::<Place>(by.2, keys[0].missing);
    assert(directions(w.env, keys) =~= by_ways(seq![way]));
    let set = choose|set: Seq<(String, Term)>| #[trigger]
        sets_key(set, of) && is_node(
            keyed_by.plan.formal(),
            "map"@,
            seq![("input"@, from.plan.formal()), ("set"@, each_pair(set))],
        );
    let m = *k->Keep_input;
    lemma_sets(keyed_by.plan.formal(), from.plan.formal(), set, m);
    assert(says_term(of.formal(), m->Map_set[0].1));
}

/// What the walk of the key makes gives what the key may come to, at each row.
proof fn lemma_gives_key(
    k: Kql,
    row0: Row,
    done: Kql,
    row1: Row,
    e: Expr,
    made: (Term, Type),
    q: Asked,
    t: Tabled,
    w: World,
    x: means_as::Term,
)
    requires
        walks_term(k, row0, done, row1, e, made),
        super::staged::reads_table(k, row0, q, t),
        had_room(k, done),
        super::frame::plans_said(done.s.named(), w),
        sees(q, w),
        says_term(made.0.formal(), x),
    ensures
        gives_key(w, x, q, t, e),
{
    assert forall|row: Record, here: Scope|
        #![trigger here.part(0), on_row(q, t, row)]
        fits_row(q, t, row) && covered(on_row(q, t, row), e) && here.row == row && bare(
            here,
        ) implies value(on_row(q, t, row), e)(term(w, x, here.part(0))) by {
        let mine = on_row(q, t, row);
        lemma_fits(q, t, row);
        lemma_given_here(k.given@, t.given, q, row, k.s.named());
        assert(asked(k, row0, mine));
        assert(asks(mine, w, here));
        assert(super::frame::ready(mine, w, k, done));
        assert(means_term(made, mine, w, here, e));
        lemma_one_fate(made, x, e, mine, w, here, 0);
    }
}

/// The walk of the key goes on, whatever rows there are.
proof fn lemma_top_goes_on(
    k: Kql,
    row0: Row,
    done: Kql,
    row1: Row,
    e: Expr,
    made: (Term, Type),
    q: Asked,
    t: Tabled,
    w: World,
)
    requires
        walks_term(k, row0, done, row1, e, made),
        super::staged::reads_table(k, row0, q, t),
        sees(q, w),
        exists|row: Record| #[trigger] fits_row(q, t, row) && covered(on_row(q, t, row), e),
    ensures
        goes_with(unbound(q), k, done),
        row1 == row0,
{
    let row = choose|row: Record| #[trigger] fits_row(q, t, row) && covered(on_row(q, t, row), e);
    let one = on_row(q, t, row);
    lemma_fits(q, t, row);
    lemma_given_here(k.given@, t.given, q, row, k.s.named());
    assert(asked(k, row0, one));
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: Site { run: arbitrary(), way: Seq::empty() },
    };
    assert(asks(one, w, here));
}

/// What the stage means.
proof fn lemma_top_is(q: Asked, t: Tabled, s: Stage, n: Option<Expr>, by: Sort)
    requires
        s.is == Does::Top(n, Some(by)),
        by.by is Some,
        keeps_so_many(n),
    ensures
        step(q, t, s) == taken(in_keys_order(q, t, s), written_count(n->0)->0),
{
    let e = n->0;
    lemma_written_count(after(q, t), e);
    assert(count_of(after(q, t), n) == Some(written_count(e)->0));
    assert(sorted(q, t, s) == taken(in_keys_order(q, t, s), written_count(e)->0));
}

/// The plan of such a table gives what the stage allows.
proof fn lemma_top_plan(
    k: Kql,
    row0: Row,
    done: Kql,
    row1: Row,
    e: Expr,
    made: (Term, Type),
    from: Table,
    keyed_by: Table,
    cut: Table,
    to: Table,
    n: u32,
    q: Asked,
    t: Tabled,
    s: Stage,
)
    requires
        s.is matches Does::Top(c, Some(by)) && by.by == Some(e) && covers_top(q, t, c, Some(by)),
        walks_term(k, row0, done, row1, e, made),
        super::staged::reads_table(k, row0, q, t),
        had_room(k, done),
        is_keyed(from, keyed_by, made.0, ways_of(sorts_of(s))[0]),
        is_cut(keyed_by, cut, n),
        has_no_order(cut, to),
        gives(from.plan.formal(), k.s.named(), q, t),
        super::frame::extends(k.s.named(), done.s.named()),
    ensures
        gives(to.plan.formal(), done.s.named(), q, taken(in_keys_order(q, t, s), n as int)),
{
    super::staged::lemma_more_named(from.plan.formal(), k.s.named(), done.s.named(), q, t);
    reveal(gives);
    let named = done.s.named();
    let u = taken(in_keys_order(q, t, s), n as int);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(to.plan.formal(), p) && runs(q, w, named) && stood(
            u,
            at,
        ) implies #[trigger] gives_so(q, u, w, p, at) by {
        super::frame::lemma_fewer_plans(k.s.named(), done.s.named(), w);
        assert forall|x: means_as::Term| #[trigger] says_term(made.0.formal(), x) implies gives_key(
            w,
            x,
            q,
            t,
            e,
        ) by {
            lemma_gives_key(k, row0, done, row1, e, made, q, t, w, x);
        }
        lemma_top_node(from, keyed_by, cut, to, made.0, q, t, e, n, ways_of(sorts_of(s))[0], w, p);
        assert(gives_so(q, t, w, first_input(p), at.part(0).part(0).part(0)));
        lemma_top_here(q, t, s, e, n as nat, w, p, at);
    }
}

/// What the lowering of `top` makes is such a table.
pub(in crate::kql) proof fn lemma_topped(
    k: Kql,
    row0: Row,
    done: Kql,
    row1: Row,
    e: Expr,
    made: (Term, Type),
    from: Table,
    keyed_by: Table,
    after_it: Kql,
    cut: Table,
    to: Table,
    s: Stage,
)
    requires
        s.is matches Does::Top(n, Some(by)) && by.by == Some(e) && (keeps_so_many(n) ==> after_it
            == done && is_cut(keyed_by, cut, written_count(n->0)->0 as u32)),
        walks_term(k, row0, done, row1, e, made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        row1 == row0 ==> is_keyed(from, keyed_by, made.0, ways_of(sorts_of(s))[0]),
        cut.order@.len() > 0 ==> has_no_order(cut, to),
    ensures
        walks_stage(k, from, after_it, to, s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        after_it,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        if let Does::Top(n, Some(by)) = s.is {
            assert(covers_top(q, t, n, Some(by)));
            super::sourced::lemma_at_hand(k, q);
            assert(super::staged::reads_table(k, row0, q, t));
            lemma_top_goes_on(k, row0, done, row1, e, made, q, t, w);
            lemma_top_is(q, t, s, n, by);
            let many = written_count(n->0)->0;
            let u = taken(in_keys_order(q, t, s), many);
            assert(after_stage(q, t, s) == u);
            super::staged::lemma_at_work_on(k, after_it, from, q, t);
            assert(at_work(after_it, to, q, u));
            if had_room(k, after_it) && holds_here(k, from, q, t) {
                lemma_top_plan(
                    k,
                    row0,
                    done,
                    row1,
                    e,
                    made,
                    from,
                    keyed_by,
                    cut,
                    to,
                    many as u32,
                    q,
                    t,
                    s,
                );
            }
        }
    }
}

/// The first rows by a column of whole numbers are covered.
proof fn check_a_top_is_covered(q: Asked, t: Tabled, s: Stage, n: Expr, by: Sort, e: Expr)
    requires
        s.is == Does::Top(Some(n), Some(by)),
        by.by == Some(e),
        written_count(n) == Some(3int),
        !order_is_read(q.names),
        e.says matches Says::Name(name) && name.text@ == "n"@ && name.stands is Nothing,
        t.columns == seq![("n"@, Type::Long)],
        t.stored == Map::<Text, Text>::empty(),
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> column(Value::Map(rows[i]), "n"@) is Int
                && !as_map(rows[i]).contains_key(key_name()),
    ensures
        covers_stage(q, t, s),
{
    reveal_strlit("n");
    assert(t.columns[0] == ("n"@, Type::Long));
    assert(found(t.columns, "n"@) == Some(Type::Long));
    assert(doubled("n"@) == "n"@);
    let none: Record = Seq::empty();
    assert(fits_row(q, t, none)) by {
        assert forall|c: Text| #[trigger] found(t.columns, c) != Some(Type::Str) by {
            reveal_with_fuel(found, 2);
        }
    }
    assert(covered(on_row(q, t, none), e));
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() implies can_order(
        q,
        t,
        e,
        #[trigger] rows[i],
    ) by {
        let row = rows[i];
        let here = on_row(q, t, row);
        let v = column(Value::Map(row), "n"@);
        assert(v is Int);
        assert(kept_as(t.stored, "n"@) == "n"@);
        assert(value(here, e) == plain(here, e));
        assert(plain(here, e) == read(here, "n"@, Type::Long));
        assert(covered(here, e));
    }
}

} // verus!
