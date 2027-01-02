//! `top n by e`, and a `sort` with the `take` right after it (#5243): the lowering of the stage
//! gives the first `n` rows in the order of its keys, as KQL's meaning allows.
//!
//! The lowering sets each key as a column of its own ([`key_name`]), keeps the first rows by them
//! and drops them again. So `top` is covered where no row has a column of such a name, and where
//! the keys come to values at each row that a module and KQL both can order ([`can_order`]). A
//! NaN is not one: Kusto has it next to the nulls, `asc` after them and `desc` before, and to
//! a module it is no null. The rows before the stage may come in any way. A query that reads the
//! order of its rows keeps the keys' columns, and is not covered.
//!
//! The reader makes one stage of the two, which [`lemma_sort_then_take`] allows.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
pub(in crate::kql) mod numbered;

use opentide_semantics::env::{
    Fate, Scope, Site, Stop, Table as Tuples, Tuple, as_map, each_row, is_order,
};
use opentide_semantics::json as formal;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{
    Key, Record, Text, Value, column, in_order, key, lemma_one_is_the_same_key, one, over,
};
use opentide_semantics::words::{Dir, KeepTies, PastKeep, Place};
use vstd::prelude::*;

use super::Kql;
use super::cut::{
    is_cut, keeps_so_many, lemma_first_rows, lemma_written_count, orders_by, written_count,
};
use super::extended::lemma_one_fate;
use super::frame::{asked, covered, had_room, lemma_given_here, means_term, walks_terms};
use super::meaning::tables::rows::{exactly, in_order_of, number_text, reorders, then};
use super::meaning::tables::{
    after, comes_before, count_of, has_keys, in_keys_order, in_sorted_order, is_null, key_at,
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
    lemma_same_columns, lemma_staying_dropped, less,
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
/// The column that holds the key with this number.
pub(in crate::kql) open spec fn key_name(j: int) -> Text {
    "order::"@ + number_text((j + 1) as nat)
}

/// The columns of so many keys.
pub(in crate::kql) open spec fn key_names(m: nat) -> Seq<Text> {
    Seq::new(m, |j: int| key_name(j))
}

/// What the keys are.
pub(in crate::kql) open spec fn keys_of(by: Seq<Sort>) -> Seq<Expr> {
    by.map_values(|one: Sort| one.by->0)
}

/// Whether a key can be ordered at a row: whatever it may come to is a value, and to a module it
/// is missing just where KQL has a null of it, or a NaN, which to a module is not.
pub(in crate::kql) open spec fn can_key(q: Asked, t: Tabled, e: Expr, row: Record) -> bool {
    &&& covered(on_row(q, t, row), e)
    &&& forall|f: Fate<Value>| #[trigger]
        value(on_row(q, t, row), e)(f) ==> (f matches Ok(v) && (key(v) is Missing <==> is_null(v)))
}

/// Whether the keys can be ordered at a row, which has no column of a key's name.
pub(in crate::kql) open spec fn can_order(q: Asked, t: Tabled, es: Seq<Expr>, row: Record) -> bool {
    &&& forall|j: int| 0 <= j < es.len() ==> can_key(q, t, #[trigger] es[j], row)
    &&& has_none(row, es.len())
}

/// Whether a row has no column of a key's name.
pub(in crate::kql) open spec fn has_none(row: Record, m: nat) -> bool {
    forall|j: int| 0 <= j < m ==> !as_map(row).contains_key(#[trigger] key_name(j))
}

/// Whether the proof covers each of the keys at a row.
pub(in crate::kql) open spec fn covers_keys(here: Asked, es: Seq<Expr>) -> bool {
    forall|j: int| 0 <= j < es.len() ==> covered(here, #[trigger] es[j])
}

/// Whether the proof covers a `top` of this table.
pub(in crate::kql) open spec fn covers_top(
    q: Asked,
    t: Tabled,
    n: Option<Expr>,
    by: Seq<Sort>,
) -> bool {
    &&& keeps_so_many(n)
    &&& has_keys(by)
    &&& exists|row: Record| #[trigger]
        fits_row(q, t, row) && covers_keys(on_row(q, t, row), keys_of(by))
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> can_order(
            q,
            t,
            keys_of(by),
            #[trigger] rows[i],
        )
}

// ------------------------------------------------------------------ the tables
/// Whether these are the keys, each with the name of its column.
pub(in crate::kql) open spec fn are_named(named: Seq<(String, &Expr)>, by: Seq<Sort>) -> bool {
    &&& named.len() == by.len()
    &&& forall|j: int|
        0 <= j < named.len() ==> (#[trigger] named[j]).0@ == key_name(j) && by[j].by == Some(
            *named[j].1,
        )
}

/// Whether these are the columns of the keys.
pub(in crate::kql) open spec fn sets_keys(set: Seq<(String, Term)>, of: Seq<Term>) -> bool {
    &&& set.len() == of.len()
    &&& forall|j: int|
        0 <= j < set.len() ==> (#[trigger] set[j]).0@ == key_name(j) && set[j].1 == of[j]
}

/// The order of the keys alone.
pub(in crate::kql) open spec fn by_keys(
    order: Seq<(String, Dir, Place)>,
    ways: Seq<(bool, bool)>,
) -> bool {
    &&& order.len() == ways.len()
    &&& forall|j: int|
        0 <= j < order.len() ==> (#[trigger] order[j]).0@ == key_name(j) && (order[j].1, order[j].2)
            == by_ways(ways)[j]
}

/// Whether a table has the keys as columns, by which its rows are to be sorted.
pub(in crate::kql) open spec fn is_keyed(
    from: Table,
    to: Table,
    of: Seq<Term>,
    ways: Seq<(bool, bool)>,
) -> bool {
    &&& to == (Table { plan: to.plan, order: to.order, ..from })
    &&& by_keys(to.order@, ways)
    &&& exists|set: Seq<(String, Term)>| #[trigger]
        sets_keys(set, of) && is_node(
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

// ------------------------------------------------------------------ the order of the keys
/// Whether each of a row's keys is missing to a module just where it is a null.
spec fn are_ordered(vs: Seq<Value>) -> bool {
    forall|j: int| 0 <= j < vs.len() ==> (key(#[trigger] vs[j]) is Missing <==> is_null(vs[j]))
}

/// The keys as a module orders them.
spec fn module_keys(vs: Seq<Value>) -> Seq<Key> {
    vs.map_values(|v: Value| key(v))
}

/// A row that does not stand after another by its keys does not come after it.
proof fn lemma_not_after(a: Seq<Value>, b: Seq<Value>, ways: Seq<(bool, bool)>)
    requires
        a.len() == ways.len(),
        b.len() == ways.len(),
        are_ordered(a),
        are_ordered(b),
        !(stands(by_ways(ways), module_keys(a), module_keys(b), ways.len()) is After),
    ensures
        !comes_before(b, a, ways, 0),
{
    let by = by_ways(ways);
    if comes_before(b, a, ways, 0) {
        lemma_comes_stands(b, a, ways, 0);
        assert(a.map_values(|v: Value| sort_key(v)) =~= module_keys(a));
        assert(b.map_values(|v: Value| sort_key(v)) =~= module_keys(b));
        lemma_stands_order(by, module_keys(b), module_keys(a), module_keys(a));
    }
}

/// Whether these are what the keys may come to at a row, each in turn.
spec fn keys_come(q: Asked, t: Tabled, es: Seq<Expr>, row: Record, vs: Seq<Value>) -> bool {
    &&& vs.len() == es.len()
    &&& are_ordered(vs)
    &&& forall|j: int| 0 <= j < es.len() ==> value(on_row(q, t, row), es[j])(Ok(#[trigger] vs[j]))
}

/// Rows sorted by what their keys come to are what the sort allows.
proof fn lemma_in_keys_order(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    all: Seq<Seq<Value>>,
    order: Seq<int>,
)
    requires
        s.is is Top || s.is is Sort,
        has_keys(sorts_of(s)),
        (t.may)(Ok(rows)),
        all.len() == rows.len(),
        is_order(order, rows.len()),
        forall|i: int|
            0 <= i < rows.len() ==> keys_come(
                q,
                t,
                keys_of(sorts_of(s)),
                rows[i],
                #[trigger] all[i],
            ),
        forall|i: int, j: int|
            #![trigger order[i], order[j]]
            0 <= i < j < order.len() ==> !(stands(
                by_ways(ways_of(sorts_of(s))),
                module_keys(all[order[i]]),
                module_keys(all[order[j]]),
                sorts_of(s).len(),
            ) is After),
    ensures
        (in_keys_order(q, t, s).may)(Ok(in_order_of(rows, order))),
{
    let sorts = sorts_of(s);
    let ways = ways_of(sorts);
    let fates = all.map_values(|vs: Seq<Value>| vs.map_values(|v: Value| Ok::<Value, Stop>(v)));
    let f = Ok::<Seq<Record>, Stop>(in_order_of(rows, order));
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] fates[i]).len() == sorts.len()
        && forall|j: int|
        0 <= j < sorts.len() ==> keyed(q, t, s, rows)(i, j, #[trigger] fates[i][j]) by {
        assert(keys_come(q, t, keys_of(sorts), rows[i], all[i]));
        assert forall|j: int| 0 <= j < sorts.len() implies keyed(q, t, s, rows)(
            i,
            j,
            #[trigger] fates[i][j],
        ) by {
            assert(sorts[j].by is Some);
            assert(fates[i][j] == Ok::<Value, Stop>(all[i][j]));
            assert(key_at(q, t, s, rows[i], j, Ok(all[i][j])));
        }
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
            assert(keys_come(q, t, keys_of(sorts), rows[a], all[a]));
            assert(keys_come(q, t, keys_of(sorts), rows[b], all[b]));
            lemma_not_after(all[a], all[b], ways);
        }
    }
    let was = Ok::<Seq<Record>, Stop>(rows);
    assert(reorders(exactly(was), was, order, f));
    assert(sorted_of(sorts, keyed(q, t, s, rows), rows, fates, order, f));
    assert((t.may)(was));
}

// ------------------------------------------------------------------ the columns of the keys
/// Two keys have two names.
pub(in crate::kql) proof fn lemma_keys_apart(i: int, j: int)
    requires
        0 <= i,
        0 <= j,
        key_name(i) == key_name(j),
    ensures
        i == j,
{
    let n = "order::"@.len() as int;
    assert(key_name(i).skip(n) =~= number_text((i + 1) as nat));
    assert(key_name(j).skip(n) =~= number_text((j + 1) as nat));
    opentide_core::duration::lemma_decimal_text((i + 1) as nat);
    opentide_core::duration::lemma_decimal_text((j + 1) as nat);
}

/// The cells of a row's keys.
spec fn cells(vs: Seq<Value>) -> Record {
    Seq::new(vs.len(), |j: int| (key_name(j), vs[j]))
}

/// A name that is a key's.
spec fn is_key(m: nat) -> spec_fn(Text) -> bool {
    |n: Text| key_names(m).contains(n)
}

/// What the cells hold.
proof fn lemma_cells(vs: Seq<Value>)
    ensures
        forall|n: Text| #[trigger]
            as_map(cells(vs)).contains_key(n) ==> key_names(vs.len()).contains(n),
        forall|j: int|
            0 <= j < vs.len() ==> as_map(cells(vs)).contains_key(#[trigger] key_name(j)) && as_map(
                cells(vs),
            )[key_name(j)] == vs[j],
    decreases vs.len(),
{
    if vs.len() > 0 {
        let (less, last) = (vs.drop_last(), vs.len() - 1);
        lemma_cells(less);
        assert(cells(vs).drop_last() =~= cells(less));
        assert(cells(vs).last() == (key_name(last), vs[last]));
        assert forall|n: Text| #[trigger] as_map(cells(vs)).contains_key(n) implies key_names(
            vs.len(),
        ).contains(n) by {
            if n == key_name(last) {
                assert(key_names(vs.len())[last] == n);
            } else {
                assert(as_map(cells(less)).contains_key(n));
                let j = choose|j: int|
                    0 <= j < key_names(less.len()).len() && key_names(less.len())[j] == n;
                assert(key_names(vs.len())[j] == n);
            }
        }
        assert forall|j: int| 0 <= j < vs.len() implies as_map(cells(vs)).contains_key(
            #[trigger] key_name(j),
        ) && as_map(cells(vs))[key_name(j)] == vs[j] by {
            if j < last {
                if key_name(j) == key_name(last) {
                    lemma_keys_apart(j, last);
                }
                assert(less[j] == vs[j]);
            }
        }
    }
}

/// A row with the columns of its keys, and the same row once the columns are gone.
#[verifier::spinoff_prover]
proof fn lemma_with_keys(row: Record, vs: Seq<Value>)
    requires
        in_order(row),
        has_none(row, vs.len()),
    ensures
        in_order(over(row, cells(vs))),
        forall|j: int|
            0 <= j < vs.len() ==> column(Value::Map(over(row, cells(vs))), #[trigger] key_name(j))
                == vs[j],
        less(over(row, cells(vs)), is_key(vs.len())) == row,
{
    let gone = is_key(vs.len());
    let more = over(row, cells(vs));
    lemma_over_in_order(row, cells(vs));
    lemma_over_map(row, cells(vs));
    lemma_cells(vs);
    assert forall|j: int| 0 <= j < vs.len() implies column(Value::Map(more), #[trigger] key_name(j))
        == vs[j] by {
        assert(as_map(more).contains_key(key_name(j)));
        lemma_column_there(more, key_name(j));
    }
    lemma_less_map(more, gone);
    lemma_filter_in_order(more, |c: (Text, Value)| !gone(c.0));
    assert(as_map(less(more, gone)) =~= as_map(row)) by {
        assert forall|n: Text|
            as_map(less(more, gone)).contains_key(n) == #[trigger] as_map(row).contains_key(n) by {
            if as_map(row).contains_key(n) && gone(n) {
                let j = choose|j: int|
                    0 <= j < key_names(vs.len()).len() && key_names(vs.len())[j] == n;
                assert(key_name(j) == n);
            }
            assert(as_map(more).contains_key(n) == (as_map(row).contains_key(n) || as_map(
                cells(vs),
            ).contains_key(n)));
        }
        assert forall|n: Text| #[trigger] as_map(less(more, gone)).contains_key(n) implies as_map(
            less(more, gone),
        )[n] == as_map(row)[n] by {
            assert(as_map(less(more, gone))[n] == as_map(more)[n]);
            assert(!as_map(cells(vs)).contains_key(n));
        }
    }
    lemma_same_columns(less(more, gone), row);
}

/// Rows with the columns of their keys.
spec fn has_cells(rows: Tuples, all: Seq<Seq<Value>>, out: Tuples) -> bool {
    &&& all.len() == rows.len()
    &&& out.len() == rows.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> #[trigger] out[i] == (Tuple {
            row: over(rows[i].row, cells(all[i])),
            ..rows[i]
        })
}

/// Whether each is what the keys may come to at its row.
spec fn keys_at(q: Asked, t: Tabled, es: Seq<Expr>, rows: Tuples, all: Seq<Seq<Value>>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> keys_come(q, t, es, rows[i].row, #[trigger] all[i])
}

/// Whether these are the rows with the columns of what the keys come to.
spec fn is_with_keys(q: Asked, t: Tabled, es: Seq<Expr>, rows: Tuples, out: Tuples) -> bool {
    exists|all: Seq<Seq<Value>>| #[trigger]
        has_cells(rows, all, out) && keys_at(q, t, es, rows, all)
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

/// Whether what a term gives of a row, as the one with this number, is what the key may come to
/// there.
spec fn gives_key(w: World, x: means_as::Term, q: Asked, t: Tabled, es: Seq<Expr>, j: int) -> bool {
    forall|row: Record, here: Scope|
        #![trigger here.part(j as nat), on_row(q, t, row)]
        fits_row(q, t, row) && covers_keys(on_row(q, t, row), es) && here.row == row && bare(here)
            ==> value(on_row(q, t, row), es[j])(term(w, x, here.part(j as nat)))
}

/// Whether the columns that a `map` sets are the keys.
spec fn gives_keys(
    w: World,
    set: Seq<(Text, means_as::Term)>,
    q: Asked,
    t: Tabled,
    es: Seq<Expr>,
) -> bool {
    &&& set.len() == es.len()
    &&& forall|j: int|
        0 <= j < set.len() ==> (#[trigger] set[j]).0 == key_name(j) && gives_key(
            w,
            set[j].1,
            q,
            t,
            es,
            j,
        )
}

/// The first `map` sets the keys of each row.
#[verifier::spinoff_prover]
proof fn lemma_keys_set(q: Asked, t: Tabled, es: Seq<Expr>, w: World, p: means_as::Plan, at: Scope)
    requires
        stood(t, at),
        p matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& gives_so(q, t, w, *input, at.part(0))
            &&& gives_keys(w, set, q, t, es)
            &&& keep is None
            &&& drop.names.len() == 0 && drop.like.len() == 0
            &&& table(w, *input, at.part(0)) matches Ok(rows) ==> forall|i: int|
                0 <= i < rows.len() ==> can_order(q, t, es, (#[trigger] rows[i]).row)
        },
    ensures
        p matches means_as::Plan::Map { input, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && is_with_keys(q, t, es, rows, out),
        },
{
    lemma_map_each(w, p, at);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let here = |i: int| at.part(9).on(i as nat, rows[i].row);
            let f = |i: int|
                mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
            let all = Seq::new(
                rows.len(),
                |i: int| set_fates(w, set, here(i)).map_values(|v: Fate<Value>| v->Ok_0),
            );
            let out = Seq::new(
                rows.len(),
                |i: int| Tuple { row: over(rows[i].row, cells(all[i])), ..rows[i] },
            );
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Tuples, Stop>(
                seq![out[i]],
            ) && keys_come(q, t, es, rows[i].row, all[i]) by {
                let row = rows[i].row;
                assert(bare_rows(rows)[i] == row);
                assert(fits_row(q, t, row));
                assert(can_order(q, t, es, row));
                lemma_keys_here(q, t, es, w, set, row, here(i));
                lemma_mapped(w, set, drop, rows[i], here(i), all[i]);
            }
            assert forall|i: int| 0 <= i < rows.len() implies keys_come(
                q,
                t,
                es,
                rows[i].row,
                #[trigger] all[i],
            ) by {
                assert(f(i) == Ok::<Tuples, Stop>(seq![out[i]]));
            }
            lemma_one_of_each_row(rows.len(), f, out);
            assert(out.take(rows.len() as int) =~= out);
            assert(each_row(rows.len(), f) == Ok::<Tuples, Stop>(out));
            assert(table(w, p, at) == each_row(rows.len(), f));
            assert(has_cells(rows, all, out));
            assert(keys_at(q, t, es, rows, all));
            assert(is_with_keys(q, t, es, rows, out));
        }
    }
}

/// What the terms give of one row is what the keys may come to, and none of them stops.
proof fn lemma_keys_here(
    q: Asked,
    t: Tabled,
    es: Seq<Expr>,
    w: World,
    set: Seq<(Text, means_as::Term)>,
    row: Record,
    here: Scope,
)
    requires
        gives_keys(w, set, q, t, es),
        can_order(q, t, es, row),
        fits_row(q, t, row),
        here.row == row,
        bare(here),
    ensures
        keys_come(q, t, es, row, set_fates(w, set, here).map_values(|v: Fate<Value>| v->Ok_0)),
        forall|j: int| 0 <= j < set.len() ==> (#[trigger] set_fates(w, set, here)[j]) is Ok,
{
    let fates = set_fates(w, set, here);
    let vs = fates.map_values(|v: Fate<Value>| v->Ok_0);
    assert forall|j: int| 0 <= j < set.len() implies (#[trigger] fates[j]) is Ok && value(
        on_row(q, t, row),
        es[j],
    )(Ok(vs[j])) && (key(vs[j]) is Missing <==> is_null(vs[j])) by {
        assert(can_key(q, t, es[j], row));
        assert(covers_keys(on_row(q, t, row), es));
        assert(set[j].0 == key_name(j));
        let got = term(w, set[j].1, here.part(j as nat));
        assert(fates[j] == got);
        assert(value(on_row(q, t, row), es[j])(got));
    }
    assert forall|j: int| 0 <= j < vs.len() implies (key(#[trigger] vs[j]) is Missing <==> is_null(
        vs[j],
    )) by {
        assert(fates[j] is Ok);
    }
    assert forall|j: int| 0 <= j < es.len() implies value(on_row(q, t, row), es[j])(
        Ok(#[trigger] vs[j]),
    ) by {
        assert(fates[j] is Ok);
    }
}

/// What such a `map` makes of one row.
proof fn lemma_mapped(
    w: World,
    set: Seq<(Text, means_as::Term)>,
    drop: means_as::Naming,
    of: Tuple,
    here: Scope,
    vs: Seq<Value>,
)
    requires
        forall|j: int| 0 <= j < set.len() ==> (#[trigger] set[j]).0 == key_name(j),
        drop.names.len() == 0,
        drop.like.len() == 0,
        forall|j: int| 0 <= j < set.len() ==> (#[trigger] set_fates(w, set, here)[j]) is Ok,
        vs == set_fates(w, set, here).map_values(|v: Fate<Value>| v->Ok_0),
    ensures
        mapped(w, set, None, drop, of, here) == Ok::<Tuples, Stop>(
            seq![Tuple { row: over(of.row, cells(vs)), ..of }],
        ),
{
    let fates = set_fates(w, set, here);
    let at = |i: int| fates[i];
    crate::told::lemma_each(fates.len(), at);
    assert(outcomes::in_order(fates) == opentide_semantics::env::each(fates.len(), at));
    assert forall|i: int| 0 <= i < fates.len() implies (#[trigger] at(i)) is Ok by {
        assert(fates[i] is Ok);
    }
    let read = outcomes::in_order(fates)->Ok_0;
    assert(read =~= vs) by {
        assert forall|i: int| 0 <= i < vs.len() implies read[i] == vs[i] by {
            assert(at(i) == Ok::<Value, Stop>(read[i]));
        }
    }
    let of_set = Seq::new(set.len(), |k: int| (set[k].0, read[k]));
    assert(of_set =~= cells(vs));
    crate::told::applied::lemma_staying_less(of.row, drop, drop);
}

/// The last `map` takes the keys away again.
#[verifier::spinoff_prover]
proof fn lemma_keys_gone(
    w: World,
    p: means_as::Plan,
    at: Scope,
    rows: Tuples,
    all: Seq<Seq<Value>>,
    out: Tuples,
    order: Seq<int>,
    n: nat,
    m: nat,
)
    requires
        p matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& table(w, *input, at.part(0)) == Ok::<Tuples, Stop>(first_in(out, order, n))
            &&& set.len() == 0
            &&& keep is None
            &&& drop.names == key_names(m) && drop.like.len() == 0
        },
        has_cells(rows, all, out),
        is_order(order, rows.len()),
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).len() == m,
        forall|i: int|
            0 <= i < rows.len() ==> in_order((#[trigger] rows[i]).row) && has_none(rows[i].row, m),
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
            assert(all[k].len() == m);
            lemma_with_keys(row, all[k]);
            lemma_only_goes(out[k].row, drop, m);
            assert(set_on(out[k].row, set, keep, drop, none(out[k].row)) == row) by {
                assert(Seq::new(set.len(), |j: int| (set[j].0, none(out[k].row)[j]))
                    =~= Seq::empty());
            }
        }
        assert(left =~= first_in(rows, order, n));
    }
}

/// A row without the columns that are dropped.
proof fn lemma_only_goes(row: Record, drop: means_as::Naming, m: nat)
    requires
        drop.names == key_names(m),
        drop.like.len() == 0,
    ensures
        opentide_semantics::nodes::staying(row, None, drop) == less(row, is_key(m)),
{
    lemma_staying_dropped(row, drop);
    assert((|n: Text| drop.names.contains(n)) =~= is_key(m));
}

// ------------------------------------------------------------------ one place
/// Whether three plans are the keys' columns, the first rows by them, and the columns gone.
spec fn is_topped(
    q: Asked,
    t: Tabled,
    es: Seq<Expr>,
    n: nat,
    ways: Seq<(bool, bool)>,
    w: World,
    p: means_as::Plan,
) -> bool {
    p matches means_as::Plan::Map { input: k, set: none, keep, drop } && {
        &&& none.len() == 0 && keep is None
        &&& drop.names == key_names(es.len()) && drop.like.len() == 0
        &&& *k matches means_as::Plan::Keep { input: m, n: count, per, order, ties, past } && {
            &&& count == means_as::Choice::Set(n) && per.terms.len() == 0
            &&& ties == means_as::Choice::Set(KeepTies::Pick)
            &&& past == means_as::Choice::Set(PastKeep::Cut)
            &&& order matches means_as::Choice::Set(keys) && {
                &&& keys.len() == es.len()
                &&& forall|j: int|
                    0 <= j < keys.len() ==> (#[trigger] keys[j]).by == means_as::Term::Field(
                        key_name(j),
                        None,
                    )
                &&& directions(w.env, keys) == by_ways(ways)
            }
            &&& *m matches means_as::Plan::Map { set, keep, drop, .. } && {
                &&& gives_keys(w, set, q, t, es)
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

/// What the columns of so many keys give of a row.
spec fn own_keys(m: nat) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| Seq::new(m, |j: int| one(column(Value::Map(row), key_name(j))))
}

/// Such plans give what `top` allows, at one place.
#[verifier::spinoff_prover]
proof fn lemma_top_here(
    q: Asked,
    t: Tabled,
    s: Stage,
    n: nat,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is matches Does::Top(c, by) && covers_top(q, t, c, by@),
        is_topped(q, t, keys_of(sorts_of(s)), n, ways_of(sorts_of(s)), w, p),
        gives_so(q, t, w, first_input(p), at.part(0).part(0).part(0)),
        stood(taken(in_keys_order(q, t, s), n as int), at),
    ensures
        gives_so(q, taken(in_keys_order(q, t, s), n as int), w, p, at),
{
    let k = *p->Map_input;
    let m = *k->Keep_input;
    let i = *m->Map_input;
    let es = keys_of(sorts_of(s));
    let sorted_t = in_keys_order(q, t, s);
    let u = taken(sorted_t, n as int);
    let (at_k, at_m) = (at.part(0), at.part(0).part(0));
    if let Ok(rows) = table(w, i, at_m.part(0)) {
        assert forall|j: int| 0 <= j < rows.len() implies can_order(
            q,
            t,
            es,
            (#[trigger] rows[j]).row,
        ) && fits_row(q, t, rows[j].row) by {
            assert(bare_rows(rows)[j] == rows[j].row);
        }
    }
    lemma_keys_set(q, t, es, w, m, at_m);
    let own = own_keys(es.len());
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
            let all = choose|all: Seq<Seq<Value>>| #[trigger]
                has_cells(rows, all, out) && keys_at(q, t, es, rows, all);
            let keys = k->Keep_order->Set_0;
            let found = choose|found: Seq<int>| #[trigger]
                is_order(found, out.len()) && is_sorted(out, found, directions(w.env, keys), own)
                    && table(w, k, at_k)->Ok_0 == first_in(out, found, n);
            assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).len()
                == es.len() by {
                assert(keys_come(q, t, es, rows[i].row, all[i]));
            }
            lemma_keys_gone(w, p, at, rows, all, out, found, n, es.len());
            lemma_top_rows(q, t, s, rows, all, out, found);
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

/// Rows in the order of the columns are rows in the order of the keys.
#[verifier::spinoff_prover]
proof fn lemma_top_rows(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Tuples,
    all: Seq<Seq<Value>>,
    out: Tuples,
    found: Seq<int>,
)
    requires
        s.is is Top || s.is is Sort,
        has_keys(sorts_of(s)),
        (t.may)(Ok(bare_rows(rows))),
        has_cells(rows, all, out),
        is_order(found, rows.len()),
        is_sorted(out, found, by_ways(ways_of(sorts_of(s))), own_keys(sorts_of(s).len())),
        forall|i: int|
            0 <= i < rows.len() ==> can_order(q, t, keys_of(sorts_of(s)), (#[trigger] rows[i]).row)
                && in_order(rows[i].row),
        keys_at(q, t, keys_of(sorts_of(s)), rows, all),
    ensures
        (in_keys_order(q, t, s).may)(Ok(in_order_of(bare_rows(rows), found))),
{
    let es = keys_of(sorts_of(s));
    let by = by_ways(ways_of(sorts_of(s)));
    let own = own_keys(es.len());
    let of = bare_rows(rows);
    assert forall|i: int| 0 <= i < rows.len() implies as_keys(own(out[i].row)) == module_keys(
        #[trigger] all[i],
    ) && keys_come(q, t, es, of[i], all[i]) by {
        let row = rows[i].row;
        assert(can_order(q, t, es, row));
        assert(out[i].row == over(row, cells(all[i])));
        assert(keys_come(q, t, es, row, all[i]));
        lemma_with_keys(row, all[i]);
        assert forall|j: int| 0 <= j < es.len() implies as_keys(own(out[i].row))[j] == module_keys(
            all[i],
        )[j] by {
            assert(column(Value::Map(out[i].row), key_name(j)) == all[i][j]);
            lemma_one_is_the_same_key(all[i][j]);
        }
        assert(as_keys(own(out[i].row)) =~= module_keys(all[i]));
    }
    assert forall|i: int, j: int| #![trigger found[i], found[j]] 0 <= i < j < found.len() implies !(
    stands(
        by,
        module_keys(all[found[i]]),
        module_keys(all[found[j]]),
        sorts_of(s).len(),
    ) is After) by {
        let (a, b) = (found[i], found[j]);
        assert(0 <= a < rows.len() && 0 <= b < rows.len());
        assert(as_keys(own(out[a].row)) == module_keys(all[a]));
        assert(as_keys(own(out[b].row)) == module_keys(all[b]));
    }
    lemma_in_keys_order(q, t, s, of, all, found);
}

// ------------------------------------------------------------------ the plan
/// The terms of what is made.
pub(in crate::kql) open spec fn terms_of(made: Seq<(Term, Type)>) -> Seq<Term> {
    made.map_values(|one: (Term, Type)| one.0)
}

/// The three plans are read so.
#[verifier::spinoff_prover]
proof fn lemma_top_node(
    from: Table,
    keyed_by: Table,
    cut: Table,
    to: Table,
    of: Seq<Term>,
    q: Asked,
    t: Tabled,
    es: Seq<Expr>,
    n: u32,
    ways: Seq<(bool, bool)>,
    w: World,
    p: means_as::Plan,
)
    requires
        of.len() == es.len(),
        ways.len() == es.len(),
        is_keyed(from, keyed_by, of, ways),
        is_cut(keyed_by, cut, n),
        has_no_order(cut, to),
        says_plan(to.plan.formal(), p),
        forall|j: int, x: means_as::Term|
            0 <= j < of.len() && #[trigger] says_term(of[j].formal(), x) ==> gives_key(
                w,
                x,
                q,
                t,
                es,
                j,
            ),
    ensures
        is_topped(q, t, es, n as nat, ways, w, p),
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
    assert(gone.map_values(|n: String| n@) =~= key_names(es.len())) by {
        assert forall|j: int| 0 <= j < gone.len() implies gone[j]@ == key_name(j) by {
            assert(keyed_by.order@[j].0@ == key_name(j));
        }
    }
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
    assert forall|j: int| 0 <= j < keys.len() implies (#[trigger] keys[j]).by
        == means_as::Term::Field(key_name(j), None) && directions(w.env, keys)[j] == by_ways(
        ways,
    )[j] by {
        lemma_order_key(order.0@[j], keys[j]);
        let by = keyed_by.order@[j];
        lemma_set::<Dir>(by.1, keys[j].dir);
        lemma_set::<Place>(by.2, keys[j].missing);
    }
    assert(directions(w.env, keys) =~= by_ways(ways)) by {
        assert forall|j: int| 0 <= j < keys.len() implies directions(w.env, keys)[j] == by_ways(
            ways,
        )[j] by {
            assert(keys[j].by == means_as::Term::Field(key_name(j), None));
        }
    }
    let set = choose|set: Seq<(String, Term)>| #[trigger]
        sets_keys(set, of) && is_node(
            keyed_by.plan.formal(),
            "map"@,
            seq![("input"@, from.plan.formal()), ("set"@, each_pair(set))],
        );
    let m = *k->Keep_input;
    lemma_sets(keyed_by.plan.formal(), from.plan.formal(), set, m);
    assert forall|j: int| 0 <= j < m->Map_set.len() implies (#[trigger] m->Map_set[j]).0
        == key_name(j) && gives_key(w, m->Map_set[j].1, q, t, es, j) by {
        assert(set[j].0@ == key_name(j) && set[j].1 == of[j]);
        assert(says_term(of[j].formal(), m->Map_set[j].1));
    }
}

/// What the walk of the keys makes gives what each may come to, at each row.
#[verifier::spinoff_prover]
proof fn lemma_gives_key(
    k: Kql,
    row0: Row,
    done: Kql,
    row1: Row,
    es: Seq<Expr>,
    made: Seq<(Term, Type)>,
    q: Asked,
    t: Tabled,
    w: World,
    j: int,
    x: means_as::Term,
    row: Record,
    here: Scope,
)
    requires
        walks_terms(k, row0, done, row1, es, made),
        super::staged::reads_table(k, row0, q, t),
        had_room(k, done),
        super::frame::plans_said(done.s.named(), w),
        sees(q, w),
        0 <= j < es.len(),
        says_term(made[j].0.formal(), x),
        fits_row(q, t, row),
        covers_keys(on_row(q, t, row), es),
        here.row == row,
        bare(here),
    ensures
        value(on_row(q, t, row), es[j])(term(w, x, here.part(j as nat))),
{
    let mine = on_row(q, t, row);
    lemma_fits(q, t, row);
    lemma_given_here(k.given@, t.given, q, row, k.s.named());
    assert(asked(k, row0, mine));
    assert(asks(mine, w, here));
    assert(super::frame::ready(mine, w, k, done));
    assert(means_term(made[j], mine, w, here, es[j]));
    lemma_one_fate(made[j], x, es[j], mine, w, here, j as nat);
}

/// The walk of the keys goes on, whatever rows there are.
proof fn lemma_top_goes_on(
    k: Kql,
    row0: Row,
    done: Kql,
    row1: Row,
    es: Seq<Expr>,
    made: Seq<(Term, Type)>,
    q: Asked,
    t: Tabled,
    w: World,
)
    requires
        walks_terms(k, row0, done, row1, es, made),
        super::staged::reads_table(k, row0, q, t),
        sees(q, w),
        exists|row: Record| #[trigger] fits_row(q, t, row) && covers_keys(on_row(q, t, row), es),
    ensures
        goes_with(unbound(q), k, done),
        row1 == row0,
{
    let row = choose|row: Record| #[trigger]
        fits_row(q, t, row) && covers_keys(on_row(q, t, row), es);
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
proof fn lemma_top_is(q: Asked, t: Tabled, s: Stage, n: Option<Expr>)
    requires
        s.is matches Does::Top(c, by) && c == n && has_keys(by@),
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
#[verifier::spinoff_prover]
proof fn lemma_top_plan(
    k: Kql,
    row0: Row,
    done: Kql,
    row1: Row,
    made: Seq<(Term, Type)>,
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
        s.is matches Does::Top(c, by) && covers_top(q, t, c, by@),
        walks_terms(k, row0, done, row1, keys_of(sorts_of(s)), made),
        super::staged::reads_table(k, row0, q, t),
        had_room(k, done),
        is_keyed(from, keyed_by, terms_of(made), ways_of(sorts_of(s))),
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
    let es = keys_of(sorts_of(s));
    let of = terms_of(made);
    let u = taken(in_keys_order(q, t, s), n as int);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(to.plan.formal(), p) && runs(q, w, named) && stood(
            u,
            at,
        ) implies #[trigger] gives_so(q, u, w, p, at) by {
        super::frame::lemma_fewer_plans(k.s.named(), done.s.named(), w);
        assert forall|j: int, x: means_as::Term|
            0 <= j < of.len() && #[trigger] says_term(of[j].formal(), x) implies gives_key(
            w,
            x,
            q,
            t,
            es,
            j,
        ) by {
            assert forall|row: Record, here: Scope|
                #![trigger here.part(j as nat), on_row(q, t, row)]
                fits_row(q, t, row) && covers_keys(on_row(q, t, row), es) && here.row == row
                    && bare(here) implies value(on_row(q, t, row), es[j])(
                term(w, x, here.part(j as nat)),
            ) by {
                lemma_gives_key(k, row0, done, row1, es, made, q, t, w, j, x, row, here);
            }
        }
        lemma_top_node(from, keyed_by, cut, to, of, q, t, es, n, ways_of(sorts_of(s)), w, p);
        assert(gives_so(q, t, w, first_input(p), at.part(0).part(0).part(0)));
        lemma_top_here(q, t, s, n as nat, w, p, at);
    }
}

/// What the lowering of `top` makes is such a table.
pub(in crate::kql) proof fn lemma_topped(
    k: Kql,
    row0: Row,
    done: Kql,
    row1: Row,
    made: Seq<(Term, Type)>,
    from: Table,
    keyed_by: Table,
    after_it: Kql,
    cut: Table,
    to: Table,
    s: Stage,
)
    requires
        s.is matches Does::Top(n, by) && has_keys(by@) && (keeps_so_many(n) ==> after_it == done
            && is_cut(keyed_by, cut, written_count(n->0)->0 as u32)),
        walks_terms(k, row0, done, row1, keys_of(sorts_of(s)), made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        row1 == row0 ==> is_keyed(from, keyed_by, terms_of(made), ways_of(sorts_of(s))),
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
        if let Does::Top(n, by) = s.is {
            let es = keys_of(sorts_of(s));
            assert(covers_top(q, t, n, by@));
            super::sourced::lemma_at_hand(k, q);
            assert(super::staged::reads_table(k, row0, q, t));
            lemma_top_goes_on(k, row0, done, row1, es, made, q, t, w);
            lemma_top_is(q, t, s, n);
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

/// A `take` right after a `sort` is `top` by its keys, as Microsoft's page of `top` says: "`top 5
/// by name` is equivalent to the expression `sort by name | take 5`". So the reader may read the
/// two as one.
pub(in crate::kql) proof fn lemma_sort_then_take(
    q: Asked,
    t: Tabled,
    sort: Stage,
    take: Stage,
    top: Stage,
)
    requires
        sort.is matches Does::Sort(sorts) && has_keys(sorts@) && (top.is matches Does::Top(_, by)
            && by@ == sorts@),
        take.is matches Does::Take(word, count) && word@ != "sample"@ && count is Some
            && written_count(count->0) is Some && (top.is matches Does::Top(n, _) && n == count),
    ensures
        step(q, step(q, t, sort), take) == step(q, t, top),
{
    if let Does::Take(_, count) = take.is {
        let n = count->0;
        let first = in_keys_order(q, t, sort);
        let other = in_keys_order(q, t, top);
        lemma_written_count(after(q, t), n);
        lemma_written_count(after(q, first), n);
        let sorts = sorts_of(sort);
        assert(sorts == sorts_of(top));
        let may = |s: Stage|
            |rows: Seq<Record>|
                |f: Fate<Seq<Record>>|
                    exists|fates: Seq<Seq<Fate<Value>>>, order: Seq<int>| #[trigger]
                        sorted_of(sorts_of(s), keyed(q, t, s, rows), rows, fates, order, f);
        assert forall|rows: Seq<Record>| #[trigger] may(sort)(rows) == may(top)(rows) by {
            assert(keyed(q, t, sort, rows) =~= keyed(q, t, top, rows));
            assert(may(sort)(rows) =~= may(top)(rows));
        }
        assert(may(sort) =~= may(top));
        assert(first.may =~= then(t.may, may(sort)));
        assert(other.may =~= then(t.may, may(top)));
        assert(first == other);
    }
}

/// Whether an expression is a column's name.
spec fn is_name(e: Expr, name: Text) -> bool {
    e.says matches Says::Name(n) && n.text@ == name && n.stands is Nothing
}

/// The first rows by two columns of whole numbers are covered.
proof fn check_a_top_is_covered(
    q: Asked,
    t: Tabled,
    s: Stage,
    n: Expr,
    by: Seq<Sort>,
    e: Expr,
    f: Expr,
)
    requires
        s.is matches Does::Top(count, sorts) && count == Some(n) && sorts@ == by,
        by.len() == 2 && by[0].by == Some(e) && by[1].by == Some(f),
        written_count(n) == Some(3int),
        !order_is_read(q.names),
        is_name(e, "n"@) && is_name(f, "m"@),
        t.columns == seq![("n"@, Type::Long), ("m"@, Type::Long)],
        t.stored == Map::<Text, Text>::empty(),
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> column(Value::Map(rows[i]), "n"@) is Int
                && column(Value::Map(rows[i]), "m"@) is Int && has_none(rows[i], 2),
    ensures
        covers_stage(q, t, s),
{
    hide(covers_top);
    lemma_two_keys(q, t, n, by, e, f);
}

/// So are their keys.
#[verifier::spinoff_prover]
proof fn lemma_two_keys(q: Asked, t: Tabled, n: Expr, by: Seq<Sort>, e: Expr, f: Expr)
    requires
        by.len() == 2 && by[0].by == Some(e) && by[1].by == Some(f),
        written_count(n) == Some(3int),
        is_name(e, "n"@) && is_name(f, "m"@),
        t.columns == seq![("n"@, Type::Long), ("m"@, Type::Long)],
        t.stored == Map::<Text, Text>::empty(),
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> column(Value::Map(rows[i]), "n"@) is Int
                && column(Value::Map(rows[i]), "m"@) is Int && has_none(rows[i], 2),
    ensures
        covers_top(q, t, Some(n), by),
{
    hide(covered);
    hide(can_key);
    hide(found);
    hide(doubled);
    lemma_two_columns(t);
    let es = keys_of(by);
    assert(es =~= seq![e, f]);
    let none: Record = Seq::empty();
    assert(fits_row(q, t, none)) by {
        assert forall|c: Text| #[trigger] found(t.columns, c) != Some(Type::Str) by {}
    }
    assert(covers_keys(on_row(q, t, none), es)) by {
        lemma_a_name_covered(q, t, e, "n"@, none);
        lemma_a_name_covered(q, t, f, "m"@, none);
    }
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() implies can_order(
        q,
        t,
        es,
        #[trigger] rows[i],
    ) by {
        lemma_a_name_covered(q, t, e, "n"@, rows[i]);
        lemma_a_name_covered(q, t, f, "m"@, rows[i]);
        lemma_a_name_can(q, t, e, "n"@, rows[i]);
        lemma_a_name_can(q, t, f, "m"@, rows[i]);
    }
}

/// The two columns, read.
proof fn lemma_two_columns(t: Tabled)
    requires
        t.columns == seq![("n"@, Type::Long), ("m"@, Type::Long)],
    ensures
        found(t.columns, "n"@) == Some(Type::Long),
        found(t.columns, "m"@) == Some(Type::Long),
        doubled("n"@) == "n"@ && doubled("m"@) == "m"@,
        forall|c: Text| #[trigger] found(t.columns, c) != Some(Type::Str),
{
    reveal_strlit("n");
    reveal_strlit("m");
    assert("n"@[0] != "m"@[0]);
    reveal_with_fuel(found, 3);
}

/// The name of a column is covered.
proof fn lemma_a_name_covered(q: Asked, t: Tabled, e: Expr, name: Text, row: Record)
    requires
        is_name(e, name),
        found(t.columns, name) == Some(Type::Long),
        doubled(name) == name,
    ensures
        covered(on_row(q, t, row), e),
{
}

/// A column of whole numbers is a key.
proof fn lemma_a_name_can(q: Asked, t: Tabled, e: Expr, name: Text, row: Record)
    requires
        is_name(e, name),
        found(t.columns, name) == Some(Type::Long),
        t.stored == Map::<Text, Text>::empty(),
        doubled(name) == name,
        column(Value::Map(row), name) is Int,
        covered(on_row(q, t, row), e),
    ensures
        can_key(q, t, e, row),
{
    let here = on_row(q, t, row);
    assert(kept_as(t.stored, name) == name);
    assert(value(here, e) == plain(here, e));
    assert(plain(here, e) == read(here, name, Type::Long));
}

} // verus!
