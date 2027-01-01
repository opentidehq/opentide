//! What each field holds behind a stage that sets, drops or keeps columns, from what
//! stands in the columns alone.
//!
//! [`seen`] says what a field holds as a function of the columns, and
//! [`lemma_seen`] that this is what `meaning::field` says of a sound row. Each stage
//! is then a case for each kind of name.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, own, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::held::{laid_out, numeral};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{
    Layout, column_of, index_of, last_open, list_column, millis, numbered, read,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::columns::*;
#[cfg(verus_keep_ghost)]
use super::maps::last_of;
#[cfg(verus_keep_ghost)]
use super::{a_time, alike, asked, event_of, flat, sound};

verus! {

// ---- What a field holds, from the columns
/// The array that a name is an element of, where the pipeline has it as one column.
pub open spec fn array_of(cols: Layout, name: Text) -> Option<Text> {
    let at = last_open(name);
    if 0 <= at && name.last() == ']' && cols.lists.contains(list_column(name.take(at))) {
        Some(name.take(at))
    } else {
        None
    }
}

/// What a field holds, as `meaning::field` has it.
pub open spec fn seen(cols: Layout, row: Record, name: Text) -> Value {
    let c = column_of(name);
    if array_of(cols, name) is Some && numbered(name) {
        match index_of(name) {
            Some(at) => one(
                get(value_at(row, list_column(array_of(cols, name)->0)), Value::Int(at as int)),
            ),
            None => Value::Missing,
        }
    } else if cols.lists.contains(c) {
        Value::Missing
    } else if cols.made.contains(c) {
        one(value_at(row, c))
    } else if name == "@timestamp"@ {
        if cols.no_time {
            Value::Missing
        } else {
            millis(one(value_at(row, "$time"@)))
        }
    } else if name == "@ingesttimestamp"@ && !cols.changed {
        millis(one(value_at(row, "$arrived"@)))
    } else if name == "@id"@ && !cols.changed {
        one(value_at(row, "$id"@))
    } else {
        one(value_at(row, c))
    }
}

/// What is sound of a row, from the columns: `sound`, but for how a column is read.
pub open spec fn seems(cols: Layout, row: Record) -> bool {
    &&& cols.elements == Map::<Text, Text>::empty()
    &&& forall|c: Text| #[trigger]
        cols.numbers.contains(c) ==> !own(c) && cols.made.contains(c) && !cols.lists.contains(c)
            && (numeral(one(value_at(row, c))) || one(value_at(row, c)) is Missing)
    &&& forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c))
    &&& super::one_strings(cols, row)
    &&& a_time(value_at(row, "$time"@))
    &&& a_time(value_at(row, "$arrived"@))
    &&& super::events_timed(cols, row)
}

/// A row is sound where its columns say so, and a field holds what they say.
pub proof fn lemma_seen(g: Ground, query: Text, cols: Layout, row: Record)
    ensures
        sound(g, query, cols, row) == seems(cols, row),
        sound(g, query, cols, row) ==> forall|name: Text|
            name.len() > 0 ==> #[trigger] event_of(g, query, cols, row)(name) == seen(
                cols,
                row,
                name,
            ),
{
    let q = asked(g, query, cols, row);
    if forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)) {
        assert forall|c: Text| #[trigger] cols.numbers.contains(c) && !own(c) implies read(q, c)
            == one(value_at(row, c)) by {
            lemma_reads(g, query, cols, row, c);
        }
        if sound(g, query, cols, row) {
            assert(seems(cols, row));
        }
        if seems(cols, row) {
            assert(laid_out(q));
        }
    }
    if sound(g, query, cols, row) {
        lemma_own_columns();
        assert forall|name: Text| name.len() > 0 implies #[trigger] event_of(g, query, cols, row)(
            name,
        ) == seen(cols, row, name) by {
            lemma_columns_apart(name, name);
            lemma_reads(g, query, cols, row, column_of(name));
            lemma_reads(g, query, cols, row, "$time"@);
            lemma_reads(g, query, cols, row, "$arrived"@);
            lemma_reads(g, query, cols, row, "$id"@);
            if array_of(cols, name) is Some {
                lemma_lists(g, query, cols, row, array_of(cols, name)->0);
            }
        }
    }
}

// ---- Columns that are set
/// The layout behind a stage that sets some fields, one after another.
pub open spec fn sets_in(cols: Layout, to: Seq<(Text, bool)>) -> Layout
    decreases to.len(),
{
    if to.len() == 0 {
        cols
    } else {
        set_in(sets_in(cols, to.drop_last()), to.last().0, to.last().1)
    }
}

/// The columns of some fields.
pub open spec fn columns_of(to: Seq<(Text, bool)>) -> Seq<Text> {
    to.map_values(|one: (Text, bool)| column_of(one.0))
}

/// Which columns that layout has.
pub proof fn lemma_sets_in(cols: Layout, to: Seq<(Text, bool)>)
    requires
        forall|i: int| 0 <= i < to.len() ==> can_set(cols, (#[trigger] to[i]).0),
    ensures
        ({
            let (after, set) = (sets_in(cols, to), columns_of(to));
            &&& after.lists == cols.lists
            &&& after == Layout { made: after.made, numbers: after.numbers, ..cols }
            &&& forall|c: Text| #[trigger]
                after.made.contains(c) == (last_of(set, c) >= 0 || cols.made.contains(c))
            &&& forall|c: Text| #[trigger]
                after.numbers.contains(c) == if last_of(set, c) >= 0 {
                    to[last_of(set, c)].1
                } else {
                    cols.numbers.contains(c)
                }
            &&& forall|c: Text| #[trigger] last_of(set, c) < to.len()
        }),
    decreases to.len(),
{
    if to.len() > 0 {
        let less = to.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies can_set(cols, (#[trigger] less[i]).0) by {
            assert(less[i] == to[i]);
        }
        lemma_sets_in(cols, less);
        assert(columns_of(to).drop_last() =~= columns_of(less));
        assert(can_set(cols, to[to.len() - 1].0));
        let (was, after, set) = (sets_in(cols, less), sets_in(cols, to), columns_of(to));
        assert(after.lists =~= cols.lists);
        assert(after == Layout { made: after.made, numbers: after.numbers, ..cols });
        assert forall|c: Text| #[trigger]
            after.numbers.contains(c) == if last_of(set, c) >= 0 {
                to[last_of(set, c)].1
            } else {
                cols.numbers.contains(c)
            } by {
            lemma_last(columns_of(less), c);
            let i = last_of(columns_of(less), c);
            if i >= 0 {
                assert(to[i] == less[i]);
            }
            assert(was.numbers.contains(c) == if i >= 0 {
                less[i].1
            } else {
                cols.numbers.contains(c)
            });
        }
    }
    assert forall|c: Text| #[trigger] last_of(columns_of(to), c) < to.len() by {
        lemma_last(columns_of(to), c);
    }
}

/// The name of the field that a stage sets last, among those with this one's column.
pub proof fn lemma_last_name(to: Seq<(Text, bool)>, name: Text)
    ensures
        ({
            let i = last_of(columns_of(to), column_of(name));
            &&& -1 <= i < to.len()
            &&& i >= 0 ==> to[i].0 == name
            &&& (exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name) == (i >= 0)
        }),
    decreases to.len(),
{
    if to.len() > 0 {
        let less = to.drop_last();
        lemma_last_name(less, name);
        assert(columns_of(to).drop_last() =~= columns_of(less));
        lemma_columns_apart(to.last().0, name);
        let i = last_of(columns_of(to), column_of(name));
        if i >= 0 {
            assert(to[i].0 == name);
        }
        if exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name {
            let k = choose|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name;
            if k < less.len() {
                assert(less[k].0 == name);
            }
        }
    }
}

/// An event with some fields set, the last where one is there twice.
pub open spec fn with_all(e: Event, to: Seq<(Text, bool)>, values: Seq<Value>) -> Event {
    |name: Text|
        {
            let i = last_of(columns_of(to), column_of(name));
            if i >= 0 {
                values[i]
            } else {
                e(name)
            }
        }
}

/// A row whose columns are those of another but for the fields that a stage sets, and
/// for columns of the module's own that no field reads.
pub open spec fn sets(row: Record, new: Record, to: Seq<(Text, bool)>, values: Seq<Value>) -> bool {
    forall|c: Text|
        !own(c) || of_the_event(c) ==> #[trigger] value_at(new, c) == {
            let i = last_of(columns_of(to), c);
            if i >= 0 {
                values[i]
            } else {
                value_at(row, c)
            }
        }
}

/// The columns of the module's own that a field may read.
pub open spec fn of_the_event(c: Text) -> bool {
    c == "$time"@ || c == "$arrived"@ || c == "$id"@
}

/// Such a row is sound, and its event has those fields set.
pub proof fn lemma_fields_set(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    to: Seq<(Text, bool)>,
    values: Seq<Value>,
)
    requires
        sound(g, query, cols, row),
        sets(row, new, to, values),
        to.len() == values.len(),
        forall|i: int|
            0 <= i < to.len() ==> can_set(cols, (#[trigger] to[i]).0) && settled(values[i])
                && one_string(values[i]) && (to[i].1 ==> numeral(values[i])
                || values[i] is Missing),
    ensures
        sound(g, query, sets_in(cols, to), new),
        alike(
            event_of(g, query, sets_in(cols, to), new),
            with_all(event_of(g, query, cols, row), to, values),
        ),
{
    let after = sets_in(cols, to);
    let set = columns_of(to);
    lemma_sets_in(cols, to);
    lemma_seen(g, query, cols, row);
    lemma_own_columns();
    assert forall|c: Text| #[trigger] last_of(set, c) >= 0 implies !own(c) && last_of(set, c)
        < to.len() && c == column_of(to[last_of(set, c)].0) by {
        lemma_last(set, c);
        lemma_columns_apart(to[last_of(set, c)].0, to[last_of(set, c)].0);
    }
    assert(seems(after, new)) by {
        assert forall|c: Text| #[trigger] after.numbers.contains(c) implies !own(c)
            && after.made.contains(c) && !after.lists.contains(c) && (numeral(one(value_at(new, c)))
            || one(value_at(new, c)) is Missing) by {
            let i = last_of(set, c);
            if i >= 0 {
                assert(can_set(cols, to[i].0));
            } else {
                assert(cols.numbers.contains(c));
            }
        }
        assert forall|c: Text| !own(c) implies flat(#[trigger] value_at(new, c)) by {
            let i = last_of(set, c);
            if i >= 0 {
                assert(settled(values[i]));
            }
        }
        assert forall|c: Text| !own(c) && !after.lists.contains(c) implies one_string(
            #[trigger] value_at(new, c),
        ) by {
            let i = last_of(set, c);
            if i >= 0 {
                assert(one_string(values[i]));
            } else {
                assert(!cols.lists.contains(c));
            }
        }
        assert(!after.changed ==> one_string(value_at(new, "$id"@))) by {
            reveal_strlit("$id");
        }
    }
    lemma_seen(g, query, after, new);
    let (was, is) = (event_of(g, query, cols, row), event_of(g, query, after, new));
    let meant = with_all(was, to, values);
    assert forall|name: Text| name.len() > 0 implies #[trigger] is(name) == #[trigger] meant(
        name,
    ) by {
        let c = column_of(name);
        let i = last_of(set, c);
        lemma_last_name(to, name);
        lemma_columns_apart(name, name);
        assert(is(name) == seen(after, new, name));
        assert(was(name) == seen(cols, row, name));
        assert(array_of(after, name) == array_of(cols, name));
        if i >= 0 {
            assert(can_set(cols, to[i].0));
            assert(settled(values[i]));
        } else if array_of(cols, name) is Some {
            let list = array_of(cols, name)->0;
            let d = list_column(list);
            lemma_list_columns(list);
            let k = last_of(set, d);
            if k >= 0 {
                assert(can_set(cols, to[k].0));
            }
        }
    }
}

/// The last place of a name in some names holds it.
pub proof fn lemma_last(names: Seq<Text>, c: Text)
    ensures
        -1 <= last_of(names, c) < names.len(),
        last_of(names, c) >= 0 ==> names[last_of(names, c)] == c,
        (last_of(names, c) >= 0) == names.contains(c),
    decreases names.len(),
{
    if names.len() > 0 {
        let less = names.drop_last();
        lemma_last(less, c);
        if less.contains(c) {
            let i = choose|i: int| 0 <= i < less.len() && less[i] == c;
            assert(names[i] == c);
        }
        if names.contains(c) {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == c;
            if i < less.len() {
                assert(less[i] == c);
            }
        }
    }
}

// ---- Columns that go
/// Whether a field is of the event itself: read from a column of the module's own.
pub open spec fn itself(cols: Layout, name: Text) -> bool {
    (name == "@id"@ || name == "@ingesttimestamp"@) && !cols.changed
}

/// The layout behind a stage that drops a field. What is of the event itself is from
/// then on a column that is not there.
pub open spec fn drop_in(cols: Layout, name: Text) -> Layout {
    let c = column_of(name);
    Layout {
        made: if itself(cols, name) {
            cols.made.insert(c)
        } else {
            cols.made.remove(c)
        },
        numbers: cols.numbers.remove(c),
        no_time: cols.no_time || name == "@timestamp"@,
        ..cols
    }
}

/// A row without the column of a field is sound, and its event lacks the field.
pub proof fn lemma_drop(g: Ground, query: Text, cols: Layout, row: Record, new: Record, name: Text)
    requires
        sound(g, query, cols, row),
        can_set(cols, name),
        forall|c: Text|
            !own(c) || of_the_event(c) ==> #[trigger] value_at(new, c) == if c == column_of(name) {
                Value::Missing
            } else {
                value_at(row, c)
            },
    ensures
        sound(g, query, drop_in(cols, name), new),
        alike(
            event_of(g, query, drop_in(cols, name), new),
            super::super::stages::set(event_of(g, query, cols, row), name, Value::Missing),
        ),
{
    let after = drop_in(cols, name);
    lemma_seen(g, query, cols, row);
    lemma_own_columns();
    lemma_columns_apart(name, name);
    assert(seems(after, new)) by {
        assert forall|c: Text| #[trigger] after.numbers.contains(c) implies !own(c)
            && after.made.contains(c) && !after.lists.contains(c) && (numeral(one(value_at(new, c)))
            || one(value_at(new, c)) is Missing) by {
            assert(cols.numbers.contains(c));
        }
    }
    lemma_seen(g, query, after, new);
    let (was, is) = (event_of(g, query, cols, row), event_of(g, query, after, new));
    let meant = super::super::stages::set(was, name, Value::Missing);
    assert forall|n: Text| n.len() > 0 implies #[trigger] is(n) == #[trigger] meant(n) by {
        lemma_columns_apart(n, name);
        lemma_columns_apart(n, n);
        assert(is(n) == seen(after, new, n));
        assert(was(n) == seen(cols, row, n));
        assert(array_of(after, n) == array_of(cols, n));
        if array_of(cols, n) is Some {
            let list = array_of(cols, n)->0;
            lemma_list_columns(list);
        }
        lemma_at_names();
        lemma_columns_apart("@timestamp"@, name);
    }
}

/// The names that a field of the event itself has begin with no `$`.
pub proof fn lemma_at_names()
    ensures
        column_of("@id"@) == "@id"@,
        column_of("@ingesttimestamp"@) == "@ingesttimestamp"@,
        column_of("@timestamp"@) == "@timestamp"@,
        "@id"@ != "@timestamp"@,
        "@id"@ != "@ingesttimestamp"@,
        "@timestamp"@ != "@ingesttimestamp"@,
{
    reveal_strlit("@id");
    reveal_strlit("@ingesttimestamp");
    reveal_strlit("@timestamp");
}

} // verus!
