//! The rows of SPL's modules, column by column: what a column reads once another is written, and
//! when two rows are the same to a search.
//!
//! What is proved: of a row whose columns hold texts, numbers and lists of them alone
//! ([`is_plain_row`]), a column reads what stands under its own name and nothing else
//! ([`lemma_reads_itself`]), whatever points the name has; and two rows with the same under each
//! name that a search may read are one to it ([`lemma_same_row`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::demand::lemma_place;
use opentide_semantics::env::as_map;
use opentide_semantics::kept_columns::lemma_left;
use opentide_semantics::meaning::visible;
use opentide_semantics::value::{
    Record, Text, Value, below, column, columns, gathered, holds, in_order, listed, one, own,
    place, value_at, with,
};
use vstd::prelude::*;

use super::held::is_flat;
use super::meaning::stages::rows::{at, put, same_row, shown};
use super::meaning::{Layout, column_of, is_arrival};
use crate::esql::value::doubled;
use crate::told::applied::{
    lemma_filter_in_order, lemma_keys, lemma_same_columns, lemma_with_in_order, lemma_with_map,
};

verus! {

/// What stands under a name in a row.
pub open spec fn cell(row: Record, name: Text) -> Value {
    if as_map(row).contains_key(name) {
        as_map(row)[name]
    } else {
        Value::Missing
    }
}

/// Whether the names of a row go up, and nothing in it is a map or a list of lists.
pub open spec fn is_plain_row(row: Record) -> bool {
    &&& in_order(row)
    &&& forall|name: Text| #[trigger]
        as_map(row).contains_key(name) ==> is_flat(one(as_map(row)[name]))
}

/// What is no map and has none in it has nothing under a name.
proof fn lemma_nothing_below(v: Value, name: Text)
    requires
        is_flat(one(v)),
    ensures
        column(v, name) is Missing,
    decreases v,
{
    reveal_with_fuel(column, 2);
    reveal_with_fuel(columns, 2);
    match v {
        Value::List(items) => {
            let found = columns(items, name);
            assert forall|i: int| 0 <= i < items.len() implies #[trigger] found[i] is Missing by {
                if items.len() == 1 {
                    lemma_nothing_below(items[0], name);
                } else {
                    let x = listed(one(v))[i];
                    assert(x == items[i]);
                }
            }
            lemma_nothing_gathered(found);
        },
        Value::Map(_) => {
            assert(listed(one(v))[0] is Map);
        },
        _ => {},
    }
}

/// Several values that are none give none.
proof fn lemma_nothing_gathered(found: Seq<Value>)
    requires
        forall|i: int| 0 <= i < found.len() ==> #[trigger] found[i] is Missing,
    ensures
        gathered(found) is Missing,
{
    let lists = found.map_values(|v: Value| listed(v));
    lemma_flat_nothing(lists);
}

proof fn lemma_flat_nothing(lists: Seq<Seq<Value>>)
    requires
        forall|i: int| 0 <= i < lists.len() ==> #[trigger] lists[i] == seq![Value::Missing],
    ensures
        lists.flatten().filter(|v: Value| !(v is Missing)).len() == 0,
    decreases lists.len(),
{
    let there = |v: Value| !(v is Missing);
    broadcast use vstd::seq::group_seq_axioms;

    if lists.len() == 0 {
        assert(lists.flatten() =~= Seq::empty());
        reveal(Seq::filter);
    } else {
        lemma_flat_nothing(lists.drop_first());
        assert(lists.flatten() == lists.first() + lists.drop_first().flatten());
        Seq::filter_distributes_over_add(lists.first(), lists.drop_first().flatten(), there);
        reveal_with_fuel(Seq::filter, 2);
        assert(lists.first().drop_last() =~= Seq::empty());
        assert(lists.first().filter(there).len() == 0);
    }
}

proof fn lemma_nothing_under(row: Record, name: Text, most: nat)
    requires
        is_plain_row(row),
    ensures
        below(Value::Map(row), name, most) is Missing,
    decreases most,
{
    reveal_with_fuel(below, 2);
    reveal(column);
    if 1 < most <= name.len() {
        let end = most - 1;
        let head = name.take(end);
        lemma_place(row, head);
        lemma_keys(row, head);
        if name[end] == '.' && holds(row, head) {
            assert(as_map(row).contains_key(head));
            assert(row[place(row, head)].1 == value_at(row, head));
            lemma_nothing_below(value_at(row, head), name.skip(end + 1));
        } else {
            lemma_nothing_under(row, name, end as nat);
        }
    }
}

/// A column reads what stands under its own name.
pub proof fn lemma_reads_itself(row: Record, name: Text)
    requires
        is_plain_row(row),
    ensures
        column(Value::Map(row), name) == cell(row, name),
        at(row, name) == one(cell(row, name)),
        is_flat(at(row, name)),
{
    reveal(column);
    lemma_keys(row, name);
    lemma_nothing_under(row, name, name.len());
    assert(is_flat(Value::Missing));
}

/// One value is one of it alone.
pub proof fn lemma_one_twice(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_twice(items[0]);
        }
    }
}

/// A row with a column written.
pub proof fn lemma_written(row: Record, name: Text, v: Value)
    requires
        is_plain_row(row),
        is_flat(one(v)),
    ensures
        is_plain_row(with(row, name, v)),
        forall|n: Text| #[trigger]
            cell(with(row, name, v), n) == if n == name {
                v
            } else {
                cell(row, n)
            },
{
    lemma_with_in_order(row, name, v);
    lemma_with_map(row, name, v);
}

/// A row of which some columns stay.
pub proof fn lemma_left_row(row: Record, keep: spec_fn((Text, Value)) -> bool)
    requires
        is_plain_row(row),
        forall|n: Text, x: Value, y: Value| #[trigger] keep((n, x)) == #[trigger] keep((n, y)),
    ensures
        is_plain_row(row.filter(keep)),
        forall|n: Text| #[trigger]
            cell(row.filter(keep), n) == if keep((n, Value::Missing)) {
                cell(row, n)
            } else {
                Value::Missing
            },
{
    lemma_filter_in_order(row, keep);
    assert forall|n: Text|
        #![trigger cell(row.filter(keep), n)]
        #![trigger as_map(row.filter(keep)).contains_key(n)]
        cell(row.filter(keep), n) == (if keep((n, Value::Missing)) {
            cell(row, n)
        } else {
            Value::Missing
        }) && (as_map(row.filter(keep)).contains_key(n) ==> as_map(row).contains_key(n)) by {
        lemma_left(row, keep, n);
        lemma_keys(row, n);
        lemma_keys(row.filter(keep), n);
    }
    assert forall|n: Text| #[trigger] as_map(row.filter(keep)).contains_key(n) implies is_flat(
        one(as_map(row.filter(keep))[n]),
    ) by {
        assert(cell(row.filter(keep), n) == as_map(row.filter(keep))[n]);
        assert(as_map(row).contains_key(n));
    }
}

/// Filters that agree on each column leave the same row.
pub proof fn lemma_filters_agree(row: Record)
    ensures
        forall|f: spec_fn((Text, Value)) -> bool, g: spec_fn((Text, Value)) -> bool|
            (forall|c: (Text, Value)| #[trigger] f(c) == g(c)) ==> #[trigger] row.filter(f)
                == #[trigger] row.filter(g),
{
    assert forall|f: spec_fn((Text, Value)) -> bool, g: spec_fn((Text, Value)) -> bool|
        (forall|c: (Text, Value)| #[trigger] f(c) == g(c)) implies #[trigger] row.filter(f)
        == #[trigger] row.filter(g) by {
        lemma_two_filters(row, f, g);
    }
}

proof fn lemma_two_filters(
    row: Record,
    f: spec_fn((Text, Value)) -> bool,
    g: spec_fn((Text, Value)) -> bool,
)
    requires
        forall|c: (Text, Value)| #[trigger] f(c) == g(c),
    ensures
        row.filter(f) == row.filter(g),
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_two_filters(row.drop_last(), f, g);
    }
}

/// Tests that agree on each row keep the same rows.
pub proof fn lemma_same_filter<A>(rows: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    requires
        forall|row: A| #[trigger] f(row) == g(row),
    ensures
        rows.filter(f) == rows.filter(g),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_same_filter(rows.drop_last(), f, g);
    }
}

/// What the meaning writes in a row.
pub proof fn lemma_put(row: Record, name: Text, v: Value)
    requires
        is_plain_row(row),
        is_flat(one(v)),
    ensures
        is_plain_row(put(row, name, v)),
        forall|n: Text| #[trigger]
            cell(put(row, name, v), n) == if n == name {
                v
            } else {
                cell(row, n)
            },
{
    if v is Missing {
        let keep = |c: (Text, Value)| c.0 != name;
        lemma_filters_agree(row);
        assert(put(row, name, v) == row.filter(keep));
        lemma_left_row(row, keep);
    } else {
        lemma_written(row, name, v);
    }
}

/// The same of any value.
pub proof fn lemma_put_cells(row: Record, name: Text, v: Value)
    requires
        is_plain_row(row),
    ensures
        in_order(put(row, name, v)),
        forall|n: Text| #[trigger]
            cell(put(row, name, v), n) == if n == name {
                v
            } else {
                cell(row, n)
            },
{
    if v is Missing {
        assert(is_flat(one(v)));
        lemma_put(row, name, v);
    } else {
        lemma_with_in_order(row, name, v);
        lemma_with_map(row, name, v);
    }
}

/// Two rows that hold the same under each name that is not the module's own are given to a box
/// as one.
pub proof fn lemma_same_visible(a: Record, b: Record)
    requires
        is_plain_row(a),
        is_plain_row(b),
        forall|n: Text| !own(n) ==> #[trigger] cell(a, n) == cell(b, n),
    ensures
        visible(a) == visible(b),
{
    let seen = |c: (Text, Value)| !own(c.0) && !(c.1 is Missing);
    lemma_filter_in_order(a, seen);
    lemma_filter_in_order(b, seen);
    let (x, y) = (visible(a), visible(b));
    assert(x == a.filter(seen) && y == b.filter(seen));
    assert forall|n: Text| #[trigger]
        as_map(x).contains_key(n) == as_map(y).contains_key(n) && (as_map(x).contains_key(n)
            ==> as_map(x)[n] == as_map(y)[n]) by {
        lemma_seen(a, seen, n);
        lemma_seen(b, seen, n);
        if !own(n) {
            assert(cell(a, n) == cell(b, n));
        }
    }
    assert(as_map(x) =~= as_map(y));
    lemma_same_columns(x, y);
}

/// What a search sees under a name.
pub proof fn lemma_shown(row: Record)
    requires
        is_plain_row(row),
    ensures
        in_order(shown(row)),
        forall|n: Text|
            #![trigger as_map(shown(row)).contains_key(n)]
            #![trigger as_map(shown(row))[n]]
            {
                &&& as_map(shown(row)).contains_key(n) <==> !own(n) && !(cell(row, n) is Missing)
                &&& as_map(shown(row)).contains_key(n) ==> as_map(shown(row))[n] == one(
                    cell(row, n),
                )
            },
{
    let seen = |c: (Text, Value)| !own(c.0) && !(c.1 is Missing);
    let some = visible(row);
    assert(some == row.filter(seen));
    lemma_filter_in_order(row, seen);
    let f = |c: (Text, Value)| (c.0, one(c.1));
    assert forall|i: int, j: int| 0 <= i < j < some.len() implies opentide_semantics::value::texts(
        (#[trigger] shown(row)[i]).0,
        (#[trigger] shown(row)[j]).0,
    ) is Before by {
        assert(shown(row)[i].0 == some[i].0 && shown(row)[j].0 == some[j].0);
    }
    assert forall|n: Text|
        #![trigger as_map(shown(row)).contains_key(n)]
        #![trigger as_map(shown(row))[n]]
        {
            &&& as_map(shown(row)).contains_key(n) <==> !own(n) && !(cell(row, n) is Missing)
            &&& as_map(shown(row)).contains_key(n) ==> as_map(shown(row))[n] == one(cell(row, n))
        } by {
        lemma_seen(row, seen, n);
        lemma_ones(some, n);
    }
}

/// What stands under each name of a row of which some cells stay, by their values too.
pub proof fn lemma_kept_cell(row: Record, keep: spec_fn((Text, Value)) -> bool)
    requires
        is_plain_row(row),
    ensures
        is_plain_row(row.filter(keep)),
        forall|n: Text| #[trigger]
            cell(row.filter(keep), n) == if as_map(row).contains_key(n) && keep((n, cell(row, n))) {
                cell(row, n)
            } else {
                Value::Missing
            },
{
    lemma_filter_in_order(row, keep);
    assert forall|n: Text|
        #![trigger cell(row.filter(keep), n)]
        #![trigger as_map(row.filter(keep)).contains_key(n)]
        cell(row.filter(keep), n) == (if as_map(row).contains_key(n) && keep((n, cell(row, n))) {
            cell(row, n)
        } else {
            Value::Missing
        }) && (as_map(row.filter(keep)).contains_key(n) ==> as_map(row).contains_key(n) && as_map(
            row.filter(keep),
        )[n] == as_map(row)[n]) by {
        lemma_seen(row, keep, n);
    }
}

/// The columns of a row in order that are seen.
pub proof fn lemma_seen(row: Record, seen: spec_fn((Text, Value)) -> bool, n: Text)
    requires
        in_order(row),
    ensures
        as_map(row.filter(seen)).contains_key(n) <==> as_map(row).contains_key(n) && seen(
            (n, as_map(row)[n]),
        ),
        as_map(row.filter(seen)).contains_key(n) ==> as_map(row.filter(seen))[n] == as_map(row)[n],
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        let rest = row.drop_last();
        let last = row.last();
        assert(in_order(rest));
        lemma_seen(rest, seen, n);
        let had = rest.filter(seen);
        assert(row.filter(seen) == if seen(last) {
            had.push(last)
        } else {
            had
        });
        assert(had.push(last).drop_last() =~= had);
        if n == last.0 {
            lemma_last_once(row);
        }
    }
}

/// The last name of a row in order is there once.
proof fn lemma_last_once(row: Record)
    requires
        in_order(row),
        row.len() > 0,
    ensures
        !as_map(row.drop_last()).contains_key(row.last().0),
{
    let rest = row.drop_last();
    let n = row.last().0;
    lemma_keys(rest, n);
    lemma_place(rest, n);
    if holds(rest, n) {
        let i = place(rest, n);
        lemma_at_place(rest, n);
        assert(row[i].0 == n && row[row.len() - 1].0 == n);
        opentide_semantics::records::lemma_texts(n, n);
    }
}

proof fn lemma_at_place(row: Record, n: Text)
    requires
        holds(row, n),
    ensures
        0 <= place(row, n) < row.len(),
        row[place(row, n)].0 == n,
    decreases row.len(),
{
    if row.len() > 0 && row.last().0 != n {
        lemma_at_place(row.drop_last(), n);
    }
}

/// The same of each column alone.
proof fn lemma_ones(row: Record, n: Text)
    ensures
        ({
            let ones = row.map_values(|c: (Text, Value)| (c.0, one(c.1)));
            &&& as_map(ones).contains_key(n) == as_map(row).contains_key(n)
            &&& as_map(row).contains_key(n) ==> as_map(ones)[n] == one(as_map(row)[n])
        }),
    decreases row.len(),
{
    let f = |c: (Text, Value)| (c.0, one(c.1));
    if row.len() > 0 {
        lemma_ones(row.drop_last(), n);
        assert(row.map_values(f).drop_last() =~= row.drop_last().map_values(f));
    }
}

/// Two rows are the same to a search where each name that it may read holds the same in both.
pub proof fn lemma_same_row(cols: Layout, a: Record, b: Record)
    requires
        is_plain_row(a),
        is_plain_row(b),
        forall|n: Text|
            !own(n) ==> (#[trigger] cell(a, n) is Missing <==> cell(b, n) is Missing) && one(
                cell(a, n),
            ) == one(cell(b, n)),
        cols.clock is Own ==> one(cell(a, "$time"@)) == one(cell(b, "$time"@)),
        is_arrival(cols, "_indextime"@) ==> one(cell(a, "$arrived"@)) == one(cell(b, "$arrived"@)),
    ensures
        same_row(cols, a, b),
{
    lemma_shown(a);
    lemma_shown(b);
    assert forall|n: Text| #[trigger]
        as_map(shown(a)).contains_key(n) == as_map(shown(b)).contains_key(n) && (as_map(
            shown(a),
        ).contains_key(n) ==> as_map(shown(a))[n] == as_map(shown(b))[n]) by {
        if !own(n) {
            assert(cell(a, n) is Missing <==> cell(b, n) is Missing);
        }
    }
    assert(as_map(shown(a)) =~= as_map(shown(b)));
    lemma_same_columns(shown(a), shown(b));
    lemma_reads_itself(a, "$time"@);
    lemma_reads_itself(b, "$time"@);
    lemma_reads_itself(a, "$arrived"@);
    lemma_reads_itself(b, "$arrived"@);
}

/// Two rows that hold the same under each name but some are the same but for those columns.
pub(in crate::spl) proof fn lemma_same_but(cols: Layout, a: Record, b: Record, names: Seq<Text>)
    requires
        is_plain_row(a),
        is_plain_row(b),
        forall|n: Text|
            !own(n) && !names.contains(n) ==> (#[trigger] cell(a, n) is Missing <==> cell(
                b,
                n,
            ) is Missing) && one(cell(a, n)) == one(cell(b, n)),
        cols.clock is Own ==> one(cell(a, "$time"@)) == one(cell(b, "$time"@)),
        is_arrival(cols, "_indextime"@) ==> one(cell(a, "$arrived"@)) == one(cell(b, "$arrived"@)),
    ensures
        super::meaning::stages::rows::alike_but(cols, a, b, names),
{
    let keep = |c: (Text, Value)| !names.contains(c.0);
    lemma_shown(a);
    lemma_shown(b);
    let (x, y) = (shown(a).filter(keep), shown(b).filter(keep));
    lemma_filter_in_order(shown(a), keep);
    lemma_filter_in_order(shown(b), keep);
    assert forall|n: Text| #[trigger]
        as_map(x).contains_key(n) == as_map(y).contains_key(n) && (as_map(x).contains_key(n)
            ==> as_map(x)[n] == as_map(y)[n]) by {
        lemma_seen(shown(a), keep, n);
        lemma_seen(shown(b), keep, n);
        assert(as_map(shown(a)).contains_key(n) == as_map(shown(a)).contains_key(n));
        assert(as_map(shown(b)).contains_key(n) == as_map(shown(b)).contains_key(n));
        if !own(n) && !names.contains(n) {
            assert(cell(a, n) is Missing <==> cell(b, n) is Missing);
        }
    }
    assert(as_map(x) =~= as_map(y));
    lemma_same_columns(x, y);
    lemma_reads_itself(a, "$time"@);
    lemma_reads_itself(b, "$time"@);
    lemma_reads_itself(a, "$arrived"@);
    lemma_reads_itself(b, "$arrived"@);
}

/// A row is the same as itself.
pub proof fn lemma_same_self(cols: Layout, rows: Seq<Record>)
    ensures
        super::meaning::stages::rows::same_rows(cols, rows, rows),
{
}

/// The names of the event's own two times are names of columns, and no names of the module's own.
pub proof fn lemma_time_names()
    ensures
        column_of("_time"@) == "_time"@ && !own("_time"@),
        column_of("_indextime"@) == "_indextime"@ && !own("_indextime"@),
        "_time"@ != "_indextime"@,
        own("$time"@) && own("$arrived"@) && "$time"@ != "$arrived"@,
{
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    assert("_time"@.len() == 5 && "_indextime"@.len() == 10);
    assert("$time"@.len() == 5 && "$arrived"@.len() == 8);
}

/// The column of a field is none of the module's own, and each field has one of its own.
pub proof fn lemma_column_of(a: Text, b: Text)
    ensures
        !own(column_of(a)),
        column_of(a) == column_of(b) ==> a == b,
        column_of(a) != "$time"@ && column_of(a) != "$arrived"@,
{
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    let (x, y) = (column_of(a), column_of(b));
    if x == y {
        assert(a =~= if a.len() > 0 && a[0] == '$' {
            x.skip(1)
        } else {
            x
        });
        assert(b =~= if b.len() > 0 && b[0] == '$' {
            y.skip(1)
        } else {
            y
        });
    }
}

} // verus!
