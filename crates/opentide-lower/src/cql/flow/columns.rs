//! How a stage changes what the pipeline has made of the columns, and what each field
//! holds after it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::lemma_place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::{lemma_over, lemma_with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, below, column, columns as each_column, gathered, holds,
    lemma_one_is_settled, listed, one, over, own, place, value_at,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::held::{laid_out, numeral};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{
    Asked, Layout, column_of, field, index_of, is_number, item, last_open, list_column, list_of,
    millis, read,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, there};
#[cfg(verus_keep_ghost)]
use super::{alike, asked, event_of, flat, sound};

verus! {

// ---- Reading a column of a flat row
/// What is below a prefix of a name, where no prefix of it is a column that holds a
/// map, is nothing.
pub(in crate::cql) proof fn lemma_nothing_below(row: Record, name: Text, most: nat)
    requires
        forall|at: int|
            0 < at < name.len() && name[at] == '.' ==> flat(
                #[trigger] value_at(row, name.take(at)),
            ),
    ensures
        below(Value::Map(row), name, most) is Missing,
    decreases most,
{
    reveal(column);
    if 1 < most <= name.len() {
        let at = most - 1;
        let first = name.take(at);
        lemma_place(row, first);
        if name[at] == '.' && holds(row, first) {
            let v = value_at(row, first);
            let rest = name.skip(at + 1);
            assert(flat(v));
            assert(column(v, rest) is Missing) by {
                if let Value::List(items) = v {
                    let found = each_column(items, rest);
                    let none = found.map_values(|v: Value| listed(v)).flatten();
                    assert forall|i: int|
                        0 <= i < found.len() implies #[trigger] found[i] is Missing by {
                        assert(!(items[i] is Map) && !(items[i] is List));
                    }
                    lemma_no_items(found);
                }
            }
            assert(below(Value::Map(row), name, most) == column(row[place(row, first)].1, rest));
        } else {
            assert(below(Value::Map(row), name, most) == below(Value::Map(row), name, at as nat));
            lemma_nothing_below(row, name, at as nat);
        }
    }
}

/// Values of which each is missing gather to nothing.
proof fn lemma_no_items(found: Seq<Value>)
    requires
        forall|i: int| 0 <= i < found.len() ==> #[trigger] found[i] is Missing,
    ensures
        gathered(found) is Missing,
    decreases found.len(),
{
    let lists = found.map_values(|v: Value| listed(v));
    let kept = |v: Value| !(v is Missing);
    lemma_flat_missing(lists);
    super::orders::lemma_none(lists.flatten(), kept);
}

/// Lists that have nothing but missing values have nothing else together.
proof fn lemma_flat_missing(lists: Seq<Seq<Value>>)
    requires
        forall|i: int, k: int|
            0 <= i < lists.len() && 0 <= k < lists[i].len() ==> (#[trigger] lists[i][k]) is Missing,
    ensures
        forall|k: int|
            0 <= k < lists.flatten().len() ==> (#[trigger] lists.flatten()[k]) is Missing,
    decreases lists.len(),
{
    if lists.len() > 0 {
        let rest = lists.drop_first();
        assert forall|i: int, k: int| 0 <= i < rest.len() && 0 <= k < rest[i].len() implies (
        #[trigger] rest[i][k]) is Missing by {
            assert(rest[i][k] == lists[i + 1][k]);
        }
        lemma_flat_missing(rest);
        assert(lists.flatten() == lists.first() + rest.flatten());
        assert forall|k: int| 0 <= k < lists.flatten().len() implies (
        #[trigger] lists.flatten()[k]) is Missing by {
            if k < lists.first().len() {
                assert(lists[0][k] is Missing);
            } else {
                assert(lists.flatten()[k] == rest.flatten()[k - lists.first().len()]);
            }
        }
    }
}

/// A column of a sound row is what stands under its name, for a field of the query and
/// for a name without a dot.
pub proof fn lemma_reads(g: Ground, query: Text, cols: Layout, row: Record, c: Text)
    requires
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
        !own(c) || forall|i: int| 0 <= i < c.len() ==> c[i] != '.',
    ensures
        read(asked(g, query, cols, row), c) == one(value_at(row, c)),
{
    reveal(column);
    assert forall|at: int| 0 < at < c.len() && c[at] == '.' implies flat(
        #[trigger] value_at(row, c.take(at)),
    ) by {
        let first = c.take(at);
        assert(first[0] == c[0]);
        if c[0] == '$' {
            assert(c[1] == '$');
            assert(first[1] == c[1]);
        }
        assert(!own(first));
    }
    lemma_nothing_below(row, c, c.len());
}

/// Two fields have two columns.
pub proof fn lemma_columns_apart(a: Text, b: Text)
    ensures
        column_of(a) == column_of(b) ==> a == b,
        !own(column_of(a)),
{
    let (c, d) = (column_of(a), column_of(b));
    if c == d {
        let doubles = a.len() > 0 && a[0] == '$';
        let other = b.len() > 0 && b[0] == '$';
        if doubles && other {
            assert(a =~= c.skip(1));
            assert(b =~= d.skip(1));
        } else if doubles {
            assert(c[1] == '$' && c[0] == '$');
        } else if other {
            assert(d[1] == '$' && d[0] == '$');
        }
    }
    if a.len() > 0 && a[0] == '$' {
        assert(c[1] == '$');
    }
}

/// The column of an array is none that the module names itself.
pub proof fn lemma_list_columns(array: Text)
    ensures
        !own(list_column(array)),
{
    super::super::columns::lemma_list_columns(array, array);
}

// ---- Setting a column
/// The layout behind a stage that sets a field.
pub open spec fn set_in(cols: Layout, name: Text, number: bool) -> Layout {
    let c = column_of(name);
    Layout {
        made: cols.made.insert(c),
        numbers: if number {
            cols.numbers.insert(c)
        } else {
            cols.numbers.remove(c)
        },
        ..cols
    }
}

/// The layout behind a stage that makes an array one column.
pub open spec fn list_in(cols: Layout, array: Text) -> Layout {
    let c = list_column(array);
    Layout { numbers: cols.numbers.remove(c), lists: cols.lists.insert(c), ..cols }
}

/// Whether a name can be set as a field: it is no element of an array that is one
/// column, and not that array.
pub open spec fn can_set(cols: Layout, name: Text) -> bool {
    let at = last_open(name);
    &&& name.len() > 0
    &&& !cols.lists.contains(column_of(name))
    &&& !(0 <= at && name.last() == ']' && cols.lists.contains(list_column(name.take(at))))
}

/// Whether a value is one that a field holds: no map, and not a list of one.
pub open spec fn settled(v: Value) -> bool {
    flat(v) && one(v) == v
}

/// Whether a name has no dot in it.
pub open spec fn no_dot(name: Text) -> bool {
    forall|i: int| 0 <= i < name.len() ==> name[i] != '.'
}

/// What a field of a sound row holds is what a field may hold, and it is a number or
/// nothing where the layout says so.
pub proof fn lemma_field_settled(g: Ground, query: Text, cols: Layout, row: Record, name: Text)
    requires
        sound(g, query, cols, row),
        name.len() > 0,
    ensures
        ({
            let q = asked(g, query, cols, row);
            settled(field(q, name)) && one_string(field(q, name)) && (is_number(q, name)
                ==> numeral(field(q, name)) || field(q, name) is Missing)
        }),
{
    let q = asked(g, query, cols, row);
    assert(super::super::seen::sound(q));
    super::super::columns::lemma_field_one_string(q, name);
    lemma_own_columns();
    lemma_columns_apart(name, name);
    if list_of(q, name) is Some {
        let list = list_of(q, name)->0;
        if index_of(name) is Some {
            lemma_lists(g, query, cols, row, list);
            let held = column(Value::Map(q.row), list_column(list));
            let at = Value::Int(index_of(name)->0 as int);
            assert(one(at) == at);
            assert(flat(held));
            lemma_flat_one(get(held, at));
        }
    } else if name == "@timestamp"@ || name == "@ingesttimestamp"@ {
        lemma_whole(read(q, "$time"@));
        lemma_whole(read(q, "$arrived"@));
    }
    for_column(g, query, cols, row, column_of(name));
    if !cols.changed {
        lemma_reads(g, query, cols, row, "$id"@);
        lemma_flat_one(value_at(row, "$id"@));
    }
}

/// A list of one element is that element.
pub proof fn lemma_flat_one(v: Value)
    requires
        flat(v),
    ensures
        settled(one(v)),
{
    reveal_with_fuel(one, 3);
}

/// A column of the query's holds what a field may hold.
proof fn for_column(g: Ground, query: Text, cols: Layout, row: Record, c: Text)
    requires
        sound(g, query, cols, row),
        !own(c),
    ensures
        settled(read(asked(g, query, cols, row), c)),
{
    lemma_reads(g, query, cols, row, c);
    lemma_flat_one(value_at(row, c));
}

/// What a field holds is no list of one: [`one`] of it is itself.
pub proof fn lemma_field_one(q: Asked, name: Text)
    ensures
        one(field(q, name)) == field(q, name),
{
    if q.cols.elements.contains_key(name) {
        lemma_one_is_settled(q.held[q.cols.elements[name]]);
    } else if list_of(q, name) is Some {
        if index_of(name) is Some {
            lemma_one_is_settled(
                get(
                    column(Value::Map(q.row), list_column(list_of(q, name)->0)),
                    Value::Int(index_of(name)->0 as int),
                ),
            );
        }
    } else if q.cols.lists.contains(column_of(name)) {
    } else if q.cols.made.contains(column_of(name)) {
        lemma_one_is_settled(column(Value::Map(q.row), column_of(name)));
    } else if name == "@timestamp"@ {
        lemma_whole(read(q, "$time"@));
    } else if name == "@ingesttimestamp"@ && !q.cols.changed {
        lemma_whole(read(q, "$arrived"@));
    } else if name == "@id"@ && !q.cols.changed {
        lemma_one_is_settled(column(Value::Map(q.row), "$id"@));
    } else {
        lemma_one_is_settled(column(Value::Map(q.row), column_of(name)));
    }
}

/// A time in milliseconds is a whole number, or none.
proof fn lemma_whole(time: Value)
    ensures
        millis(time) is Int || millis(time) is Missing,
{
}

/// The columns of an event that the module names itself have no dot.
pub proof fn lemma_own_columns()
    ensures
        no_dot("$time"@),
        no_dot("$arrived"@),
        no_dot("$id"@),
        own("$time"@),
        own("$arrived"@),
        own("$id"@),
{
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
}

/// The column of a list is what stands under its name.
pub proof fn lemma_lists(g: Ground, query: Text, cols: Layout, row: Record, list: Text)
    requires
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
    ensures
        column(Value::Map(row), list_column(list)) == value_at(row, list_column(list)),
{
    reveal(column);
    lemma_list_columns(list);
    let c = list_column(list);
    assert forall|at: int| 0 < at < c.len() && c[at] == '.' implies flat(
        #[trigger] value_at(row, c.take(at)),
    ) by {
        let first = c.take(at);
        assert(first[0] == c[0]);
        if c[0] == '$' {
            assert(c[1] == '$');
            assert(first[1] == c[1]);
        }
        assert(!own(first));
    }
    lemma_nothing_below(row, c, c.len());
}

} // verus!
