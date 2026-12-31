//! What a column of a module holds, for the field of the query that it stands for.
//!
//! What is proved: two fields have two columns. In a row that is `sound`, a column is
//! read as what stands under its name, and a field holds one string.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::lemma_place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, below, column, columns as each_column, gathered, holds, listed, one, own,
    place, value_at,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, column_of, field, index_of, is_number, last_open, list_column, list_of, millis, read,
};
#[cfg(verus_keep_ghost)]
use super::seen::{flat, one_string, sound};

verus! {

/// What is below a prefix of a name, where no prefix of it is a column that holds a
/// map, is nothing.
proof fn lemma_nothing_below(row: Record, name: Text, most: nat)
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

/// A filter of which nothing is kept gives nothing.
proof fn lemma_none<A>(all: Seq<A>, holds: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < all.len() ==> !holds(#[trigger] all[i]),
    ensures
        all.filter(holds) == Seq::<A>::empty(),
    decreases all.len(),
{
    reveal(Seq::filter);
    if all.len() > 0 {
        assert forall|i: int| 0 <= i < all.len() - 1 implies !holds(
            #[trigger] all.drop_last()[i],
        ) by {
            assert(all.drop_last()[i] == all[i]);
        }
        lemma_none(all.drop_last(), holds);
        assert(!holds(all[all.len() - 1]));
    } else {
        assert(all.filter(holds) =~= Seq::empty());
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
    lemma_none(lists.flatten(), kept);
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

/// Two fields have two columns, and neither is one that the module names itself.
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

/// Two arrays have two columns, neither is one that the module names itself, and a field
/// with such a column has the name of an element without a number.
pub proof fn lemma_list_columns(a: Text, b: Text)
    ensures
        list_column(a) == list_column(b) ==> a == b,
        !own(list_column(a)),
        column_of(a) == list_column(b) ==> a == b + seq!['[', ']'],
{
    let (c, d) = (column_of(a), column_of(b));
    lemma_columns_apart(a, b);
    if list_column(a) == list_column(b) {
        assert(c =~= list_column(a).take(c.len() as int));
        assert(d =~= list_column(b).take(d.len() as int));
    }
    if c.len() > 0 {
        assert(list_column(a)[0] == c[0]);
        if c[0] == '$' {
            assert(list_column(a)[1] == c[1]);
        }
    }
    let e = b + seq!['[', ']'];
    if b.len() > 0 {
        assert(e[0] == b[0]);
    }
    assert(column_of(e) =~= list_column(b));
    lemma_columns_apart(a, e);
}

/// The name of an element without a number is in the array of what stands before it.
pub proof fn lemma_no_number(array: Text)
    ensures
        ({
            let name = array + seq!['[', ']'];
            &&& last_open(name) == array.len()
            &&& name.last() == ']'
            &&& name.take(last_open(name)) == array
        }),
{
    let name = array + seq!['[', ']'];
    reveal_with_fuel(last_open, 3);
    assert(name.drop_last().last() == '[');
    assert(name.take(array.len() as int) =~= array);
}

/// Whether a name has no dot in it.
pub open spec fn no_dot(name: Text) -> bool {
    forall|i: int| 0 <= i < name.len() ==> name[i] != '.'
}

/// A column of a row whose fields are flat is what stands under its name, for a field
/// of the query and for a name without a dot.
pub proof fn lemma_reads(q: Asked, c: Text)
    requires
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(q.row, c)),
        !own(c) || no_dot(c),
    ensures
        read(q, c) == one(value_at(q.row, c)),
{
    reveal(column);
    let row = q.row;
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

/// The column of a list is what stands under its name.
pub proof fn lemma_lists(q: Asked, list: Text)
    requires
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(q.row, c)),
    ensures
        column(Value::Map(q.row), list_column(list)) == value_at(q.row, list_column(list)),
{
    reveal(column);
    lemma_list_columns(list, list);
    let c = list_column(list);
    let row = q.row;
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

/// An element of the column of an array is one string.
proof fn lemma_item_one_string(v: Value, n: int)
    requires
        flat(v),
        0 <= n,
    ensures
        one_string(get(v, Value::Int(n))),
{
    reveal_with_fuel(one, 2);
}

/// A column of the query's that is no array's holds one string.
proof fn lemma_column_one_string(q: Asked, c: Text)
    requires
        sound(q),
        !own(c),
        !q.cols.lists.contains(c),
    ensures
        one_string(read(q, c)),
{
    lemma_reads(q, c);
    assert(one_string(value_at(q.row, c)));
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

/// A field of a sound row, where it is no element that is looked at, holds one string,
/// and a number or nothing where the layout says so.
pub proof fn lemma_field_one_string(q: Asked, name: Text)
    requires
        sound(q),
        !q.cols.elements.contains_key(name),
    ensures
        one_string(field(q, name)),
        is_number(q, name) ==> numeral(field(q, name)) || field(q, name) is Missing,
{
    lemma_own_columns();
    lemma_columns_apart(name, name);
    if list_of(q, name) is Some {
        let list = list_of(q, name)->0;
        if index_of(name) is Some {
            lemma_lists(q, list);
            lemma_list_columns(list, list);
            let held = column(Value::Map(q.row), list_column(list));
            assert(flat(held));
            lemma_item_one_string(held, index_of(name)->0 as int);
        }
    } else if name == "@timestamp"@ || name == "@ingesttimestamp"@ {
        lemma_whole(read(q, "$time"@));
        lemma_whole(read(q, "$arrived"@));
    }
    if !q.cols.lists.contains(column_of(name)) {
        lemma_column_one_string(q, column_of(name));
    }
    if !q.cols.changed {
        lemma_reads(q, "$id"@);
    }
}

} // verus!
