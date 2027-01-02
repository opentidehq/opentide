//! `FIRST`, `LAST`, `EARLIEST` and `LATEST` of a `STATS`: the aggregate of the module that takes a row by an order
//! is the one that the query asks for.
//!
//! Verus: proved in #5242
//!
//! The module orders the rows by the least, or the greatest, of what the second argument, or
//! `@timestamp`, has
//! ([`own_key`](super::super::keyed_proof::own_key)), a row without one at the end that is not
//! taken; the meaning chooses among the rows that have one, and among all where none has
//! ([`is_first`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Call, Says, Stats};
use opentide_semantics::env::{Env, Table};
use opentide_semantics::function::extreme;
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Key, Order, Record, Value, column, key, keys, listed, one, value_at,
};
use vstd::prelude::*;

use super::super::columns_proof::flat as is_flat;
use super::super::evaluated_proof::plain;
use super::super::fits::{covered, fits_64, steady};
use super::super::keyed_proof::{lemma_own_key, own_key};
use super::super::meaning::{Columns, single, stored};
use super::super::stages::{
    Told, as_sorted, asked, choosable, compared_values, is_first, keyed_row, none_past, on,
    ordered_pairs,
};
use super::super::stats_values::{flat, whole_value};
use super::{call_in, counts_rows, differs, gathers, rows_cols, stats_row_ok};
use crate::told::groups::each::{is_end, is_past, is_ranked, is_told, pair_in, pairs_of};
use crate::told::there;

verus! {

/// Whether an aggregate takes the value of one row: one that is [`named`] or [`stamped`].
pub(in crate::esql) open spec fn ends(c: Call) -> bool {
    named(c) || stamped(c)
}

/// Whether an aggregate is the `FIRST` or the `LAST` of a column by a column.
pub(in crate::esql) open spec fn named(c: Call) -> bool {
    &&& c.name@ == "first"@ || c.name@ == "last"@
    &&& c.args@.len() == 2
    &&& c.args@[0].says matches Says::Name(Some(_))
    &&& c.args@[1].says matches Says::Name(Some(_))
}

/// Whether an aggregate is the `EARLIEST` or the `LATEST` of a column, by `@timestamp`.
pub(in crate::esql) open spec fn stamped(c: Call) -> bool {
    &&& c.name@ == "earliest"@ || c.name@ == "latest"@
    &&& c.args@.len() == 1
    &&& c.args@[0].says matches Says::Name(Some(_))
}

/// Whether it takes the last: `LAST` and `LATEST`.
pub(in crate::esql) open spec fn is_last(c: Call) -> bool {
    c.name@ == "last"@ || c.name@ == "latest"@
}

/// What a row is ordered by: the second argument, or `@timestamp`.
pub(in crate::esql) open spec fn by_read(t: Told, cols: Columns, c: Call, row: Record) -> Value {
    if named(c) {
        on(t, cols, row, c.args@[1])
    } else {
        value_at(row, stored(cols, "@timestamp"@))
    }
}

/// Whether an aggregate never gives a list: a `FIRST` and a `LAST` of a column that holds
/// none, a `TOP` of one value, and each of the others but `VALUES`.
pub(in crate::esql) open spec fn gives_one(cols: Columns, c: Call) -> bool {
    &&& !gathers(c)
    &&& super::tops::tops(c) ==> super::tops::top_count(c) == 1
    &&& ends(c) ==> single(cols, c.args@[0])
}

/// What a `FIRST` reads of a row: its value, and what the row is ordered by.
pub(in crate::esql) open spec fn pair_read(t: Told, cols: Columns, c: Call, row: Record) -> Value {
    Value::List(seq![on(t, cols, row, c.args@[0]), own_key(by_read(t, cols, c, row), is_last(c))])
}

/// What the proof asks of a row that a `FIRST` reads: of what it is ordered by, that the
/// lowering and the meaning agree on it, and that it holds no list with a null or a list in
/// it, and no address of four bytes, which the meaning orders as one of sixteen. Of both,
/// that they are the same on the row with its keys set.
pub(in crate::esql) open spec fn end_ok(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    c: Call,
    row: Record,
) -> bool {
    let (x, by) = (c.args@[0], c.args@[1]);
    let (v, b) = (on(t, cols, row, x), by_read(t, cols, c, row));
    let keyed = keyed_row(t, cols, rows, of.by@, row);
    &&& named(c) ==> covered(asked(t, cols, row), false, by) && steady(
        asked(t, cols, row),
        plain(),
        by,
    )
    // A row holds `@timestamp` itself, not below another name.
    &&& stamped(c) ==> one(column(Value::Map(row), stored(cols, "@timestamp"@))) == b
    &&& one(v) == v && is_flat(v) && whole_value(v) && (single(cols, x) ==> !(v is List))
    &&& on(t, rows_cols(t, cols, of), keyed, x) == v
    &&& one(b) == b && flat(b) && fits_64(listed(b).len() as int)
    &&& forall|e: Value| #[trigger] listed(b).contains(e) ==> as_sorted(e) == e
    &&& by_read(t, rows_cols(t, cols, of), c, keyed) == b
}

/// They are none of the other aggregates.
pub(in crate::esql) proof fn lemma_ends_apart(c: Call)
    ensures
        ends(c) ==> !counts_rows(c) && c.name@ != "count"@ && !super::ranks(c) && !super::adds(c)
            && !differs(c) && !gathers(c) && !super::tops::tops(c),
        super::tops::tops(c) ==> !counts_rows(c) && !super::ranks(c) && !super::adds(c) && !differs(
            c,
        ) && !gathers(c) && !super::flags(c) && !super::varies(c) && !super::splits(c),
{
    letters!["first" "last" "earliest" "latest" "count" "min" "max" "sum" "avg" "count_distinct"
        "values" "variance" "top" "std_dev" "present" "absent" "median" "percentile" "weighted_avg"];
    assert("top"@[0] == 't' && "std_dev"@[0] == 's' && "present"@[0] == 'p' && "absent"@[0] == 'a'
        && "median"@[0] == 'm' && "percentile"@[0] == 'p' && "weighted_avg"@[0] == 'w');
    assert("first"@[0] == 'f' && "last"@[0] == 'l' && "count"@[0] == 'c' && "min"@[0] == 'm'
        && "max"@[0] == 'm' && "sum"@[0] == 's' && "avg"@[0] == 'a' && "count_distinct"@[0] == 'c'
        && "values"@[0] == 'v' && "earliest"@[0] == 'e' && "latest"@[0] == 'l' && "latest"@[2]
        == 't' && "latest"@.len() == 6 && "values"@[2] == 'l' && "variance"@.len() == 8
        && "variance"@[0] == 'v' && "earliest"@.len() == 8);
}

/// The extreme of some values is one of them.
proof fn lemma_extreme_of(items: Seq<Value>, greatest: bool)
    requires
        items.len() > 0,
    ensures
        items.contains(extreme(items, greatest)),
    decreases items.len(),
{
    if items.len() == 1 {
        assert(items[0] == extreme(items, greatest));
    } else {
        let less = items.drop_last();
        lemma_extreme_of(less, greatest);
        let k = choose|k: int| 0 <= k < less.len() && less[k] == extreme(less, greatest);
        assert(items[k] == less[k]);
        assert(items[items.len() - 1] == items.last());
    }
}

/// What the module orders a row by has the place of what the meaning does.
proof fn lemma_end_key(b: Value, last: bool)
    requires
        one(b) == b,
        flat(b),
        forall|e: Value| #[trigger] listed(b).contains(e) ==> as_sorted(e) == e,
    ensures
        ({
            let e = extreme(listed(one(b)).map_values(|x: Value| as_sorted(x)), last);
            &&& key(own_key(b, last)) == key(e)
            &&& key(e) is Missing <==> e is Missing
            &&& as_sorted(e) == e
        }),
{
    let all = listed(b).map_values(|x: Value| as_sorted(x));
    assert(all =~= listed(b)) by {
        assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] == listed(b)[i] by {
            assert(listed(b).contains(listed(b)[i]));
        }
    }
    let e = extreme(all, last);
    if there(b) {
        lemma_own_key(b, last);
        lemma_extreme_of(listed(b), last);
        let k = choose|k: int| 0 <= k < listed(b).len() && listed(b)[k] == e;
        assert(!(listed(b)[k] is Missing) && !(listed(b)[k] is List)) by {
            if let Value::List(items) = b {
                assert(items[k] == listed(b)[k]);
            }
        }
    } else if b is Missing {
        assert(all.len() == 1 && all[0] is Missing);
    } else {
        assert(all.len() == 0);
    }
}

/// What a filter leaves is of what it reads, and the filter keeps it.
proof fn lemma_filter_has(of: Seq<(Value, Value)>, keep: spec_fn((Value, Value)) -> bool)
    ensures
        forall|i: int|
            0 <= i < of.filter(keep).len() ==> of.contains(#[trigger] of.filter(keep)[i]) && keep(
                of.filter(keep)[i],
            ),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let less = of.drop_last();
        lemma_filter_has(less, keep);
        assert forall|i: int| 0 <= i < of.filter(keep).len() implies of.contains(
            #[trigger] of.filter(keep)[i],
        ) && keep(of.filter(keep)[i]) by {
            let p = of.filter(keep)[i];
            if i < less.filter(keep).len() {
                assert(less.contains(less.filter(keep)[i]));
                let n = choose|n: int| 0 <= n < less.len() && less[n] == p;
                assert(of[n] == p);
            } else {
                assert(of[of.len() - 1] == p);
            }
        }
    }
}

/// The value of the row that the module takes is one that the meaning allows, where both
/// order the rows alike.
#[verifier::spinoff_prover]
proof fn lemma_end_first(
    mine: Seq<(Value, Value)>,
    theirs: Seq<(Value, Value)>,
    last: bool,
    v: Value,
)
    requires
        is_end(mine, last, v),
        mine.len() == theirs.len(),
        forall|k: int|
            #![trigger mine[k]]
            #![trigger theirs[k]]
            0 <= k < mine.len() ==> {
                &&& mine[k].0 == theirs[k].0 && one(mine[k].0) == mine[k].0
                &&& key(mine[k].1) == key(theirs[k].1)
                &&& key(theirs[k].1) is Missing <==> theirs[k].1 is Missing
                &&& as_sorted(theirs[k].1) == theirs[k].1
            },
    ensures
        is_first(theirs, last, v),
{
    if theirs.len() > 0 {
        let k = choose|k: int|
            0 <= k < mine.len() && v == one((#[trigger] mine[k]).0) && forall|j: int|
                0 <= j < mine.len() ==> !is_past((#[trigger] mine[j]).1, mine[k].1, last);
        let keyed = |p: (Value, Value)| !(p.1 is Missing);
        let ordered = theirs.filter(keyed);
        assert(choosable(theirs) == if ordered.len() == 0 {
            theirs
        } else {
            ordered
        });
        let among = choosable(theirs);
        lemma_filter_has(theirs, keyed);
        assert(among.contains(theirs[k])) by {
            if ordered.len() > 0 {
                let p = ordered[0];
                assert(theirs.contains(ordered[0]) && keyed(ordered[0]));
                let j = choose|j: int| 0 <= j < theirs.len() && theirs[j] == p;
                assert(!is_past(mine[j].1, mine[k].1, last));
                assert(keyed(theirs[k]));
                theirs.lemma_filter_contains_rev(keyed, theirs[k]);
            }
        }
        let i = choose|i: int| 0 <= i < among.len() && among[i] == theirs[k];
        assert(none_past(among, i, last)) by {
            assert forall|j: int| 0 <= j < among.len() implies !(compared_values(
                (#[trigger] among[j]).1,
                among[i].1,
            ) == if last {
                Order::After
            } else {
                Order::Before
            }) by {
                assert(theirs.contains(among[j])) by {
                    if ordered.len() == 0 {
                        assert(theirs[j] == among[j]);
                    }
                }
                let m = choose|m: int| 0 <= m < theirs.len() && theirs[m] == among[j];
                assert(!is_past(mine[m].1, mine[k].1, last));
                assert(as_sorted(theirs[m].1) == theirs[m].1);
                assert(as_sorted(theirs[k].1) == theirs[k].1);
                assert(key(mine[m].1) == key(theirs[m].1) && key(mine[k].1) == key(theirs[k].1));
                if ordered.len() == 0 {
                    if keyed(theirs[k]) {
                        theirs.lemma_filter_contains_rev(keyed, theirs[k]);
                        assert(ordered.contains(theirs[k]));
                    }
                    assert(key(theirs[k].1) is Missing);
                    assert(keys(Key::Missing, Key::Missing) is Tied);
                    assert(!keyed(theirs[m])) by {
                        if keyed(theirs[m]) {
                            theirs.lemma_filter_contains_rev(keyed, theirs[m]);
                            assert(ordered.contains(theirs[m]));
                        }
                    }
                } else {
                    assert(among[j] == ordered[j] && keyed(ordered[j]));
                    assert(!(key(mine[m].1) is Missing));
                }
            }
        }
        assert(v == among[i].0);
    }
}

/// What a `FIRST` or a `LAST` of the module gives of the rows it reads is what the engine's
/// gives of their records.
#[verifier::spinoff_prover]
pub(in crate::esql) proof fn lemma_agg_ends(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    a: means::Aggregate,
    i: int,
    read: Seq<int>,
    by: spec_fn(Record) -> Value,
    v: Value,
)
    requires
        0 <= i < of.gives@.len(),
        ends(call_in(of.gives@[i].value)),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len(),
        is_ranked(a),
        a.agg is Last <==> is_last(call_in(of.gives@[i].value)),
        is_told(
            e,
            a,
            rows,
            read,
            Some(|row: Record| pair_read(t, cols, call_in(of.gives@[i].value), row)),
            v,
        ),
        forall|r: Record| #[trigger]
            by(r) == by_read(t, rows_cols(t, cols, of), call_in(of.gives@[i].value), r),
    ensures
        ({
            let c = call_in(of.gives@[i].value);
            &&& is_first(
                ordered_pairs(
                    t,
                    rows_cols(t, cols, of),
                    c.args@[0],
                    by,
                    is_last(c),
                    read.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row)),
                ),
                is_last(c),
                one(v),
            )
            &&& v is List ==> !single(cols, c.args@[0])
            &&& is_flat(v) && whole_value(v)
        }),
{
    hide(own_key);
    hide(on);
    hide(single);
    hide(covered);
    hide(steady);
    let c = call_in(of.gives@[i].value);
    let last = is_last(c);
    let kc = rows_cols(t, cols, of);
    let value = |row: Record| pair_read(t, cols, c, row);
    let records = read.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row));
    let mine = pairs_of(rows, read, value);
    let theirs = ordered_pairs(t, kc, c.args@[0], by, last, records);
    lemma_ends_apart(c);
    assert(is_end(mine, last, v));
    assert forall|k: int| 0 <= k < read.len() implies {
        let row = rows[#[trigger] read[k]].row;
        &&& end_ok(t, cols, of, rows, c, row)
        &&& mine[k] == (on(t, cols, row, c.args@[0]), own_key(by_read(t, cols, c, row), last))
        &&& theirs[k] == (
            on(t, cols, row, c.args@[0]),
            extreme(
                listed(one(by_read(t, cols, c, row))).map_values(|x: Value| as_sorted(x)),
                last,
            ),
        )
    } by {
        let row = rows[read[k]].row;
        assert(0 <= read[k] < rows.len());
        assert(stats_row_ok(t, cols, of, rows, rows[read[k]].row));
        assert(super::arg_ok(t, cols, of, rows, c, row));
        assert(mine[k] == pair_in(value(row)));
        assert(records[k] == keyed_row(t, cols, rows, of.by@, row));
    }
    assert forall|k: int| #![trigger mine[k]] #![trigger theirs[k]] 0 <= k < mine.len() implies {
        &&& mine[k].0 == theirs[k].0 && one(mine[k].0) == mine[k].0
        &&& key(mine[k].1) == key(theirs[k].1)
        &&& key(theirs[k].1) is Missing <==> theirs[k].1 is Missing
        &&& as_sorted(theirs[k].1) == theirs[k].1
    } by {
        let row = rows[read[k]].row;
        assert(end_ok(t, cols, of, rows, c, row));
        lemma_end_key(by_read(t, cols, c, row), last);
    }
    lemma_end_first(mine, theirs, last, v);
    if read.len() > 0 {
        let k = choose|k: int| 0 <= k < mine.len() && v == one((#[trigger] mine[k]).0);
        assert(end_ok(t, cols, of, rows, c, rows[read[k]].row));
        assert(one(v) == v);
    } else {
        assert(mine.len() == 0);
    }
}

} // verus!
