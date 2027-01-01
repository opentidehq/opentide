//! A list of aggregate functions, `[f(), g()]`: what the column of each is worth for the
//! events of a group, the row that the columns make, and that it is what `stats()` of the
//! functions may give.
//!
//! [`Worth`] says once what a function writes. [`said_by`] is what the module's aggregate
//! may say of the rows it reads, and [`lemma_column_gives`] that a column of that value is
//! what the function gives for those events. Each function gives one row, or none for no
//! event, so the product of their rows is the one row of all the columns.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::{lemma_listed, lemma_over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, holds, key, one, over, place, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, column_of, field, last_open, list_of};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{
    self, averaged, bare, counted, gives_one, numbers_of, shows,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::{
    OneField, Reading, alone, as_function, columns_of as reading_columns, functions_of, gathered,
    one_field_gives, plain_in, stats_of,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Asked as Stated, Event, Events, there};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_columns_apart, lemma_own_columns, lemma_reads, settled};
#[cfg(verus_keep_ghost)]
use super::folds::{Said, folded, lemma_folds_flows, read_from, row_event, row_of};
#[cfg(verus_keep_ghost)]
use super::folds_count::count_said;
#[cfg(verus_keep_ghost)]
use super::folds_extreme::{a_number, extreme_kind, says_extreme};
#[cfg(verus_keep_ghost)]
use super::folds_mean::{mean_or_none, says_mean};
#[cfg(verus_keep_ghost)]
use super::layouts::{lemma_sets_in, sets_in};
#[cfg(verus_keep_ghost)]
use super::ways::by_keys;
#[cfg(verus_keep_ghost)]
use super::{May, Shape, asked, behind, fit, flat, flows, own, sound};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
#[cfg(verus_keep_ghost)]
use crate::told::second;

verus! {

/// What the column of an aggregate function of a list is worth.
pub ghost enum Worth {
    /// `count()`, of all events or of those with a field.
    Count(Option<Text>),
    /// `min()` or `max()` of a field: the greatest where the flag holds.
    Furthest(Text, bool),
    /// `avg()` of a field.
    Mean(Text),
    /// `selectLast()` of one field, whose column has the name of the field.
    Latest(Text),
}

/// Whether the column of a function is declared to hold a number. A value that is a field
/// of an event may be any value, so its column is not.
pub open spec fn numeric(w: Worth) -> bool {
    !(w is Latest)
}

/// What the module's aggregate may say for the latest value of a field: the value that the
/// latest event with the field has, or none where no event has it.
pub open spec fn says_latest(f: Text) -> Said {
    |e: Env, read: Events, v: Value|
        settled(v) && one_string(v) && if forall|i: int|
            0 <= i < read.len() ==> !there((#[trigger] read[i])(f)) {
            v is Missing
        } else {
            exists|i: int| #[trigger] aggregates::latest_has(read, f, i) && v == read[i](f)
        }
}

/// What the module's aggregate may say of the rows it reads.
pub open spec fn said_by(w: Worth) -> Said {
    match w {
        Worth::Count(of) => count_said(of),
        Worth::Furthest(f, greatest) => says_extreme(f, greatest),
        Worth::Mean(f) => says_mean(f),
        Worth::Latest(f) => says_latest(f),
    }
}

/// What the function gives for the events of a group.
pub open spec fn gives_by(w: Worth, q: Stated, before: Events, name: Text, after: Events) -> bool {
    match w {
        Worth::Count(of) => aggregates::count(q, before, of, false, name, after),
        Worth::Furthest(f, greatest) => one_field_gives(
            extreme_kind(greatest),
            q,
            before,
            f,
            name,
            after,
        ),
        Worth::Mean(f) => one_field_gives(OneField::Avg, q, before, f, name, after),
        Worth::Latest(f) => aggregates::select_last(q, before, seq![f], after),
    }
}

/// Whether a reading is that function, writing that column.
pub open spec fn reads_as_column(reading: Reading, name: Text, w: Worth) -> bool {
    &&& reading.columns == seq![(name, numeric(w))]
    &&& w matches Worth::Latest(f) ==> name == f
    &&& forall|q: Stated, before: Events, after: Events| #[trigger]
        (reading.gives)(q, before, after) == gives_by(w, q, before, name, after)
}

/// A reading of every function of a list is its function, under its name.
pub open spec fn all_read_as(of: Seq<Reading>, names: Seq<Text>, worths: Seq<Worth>) -> bool {
    &&& of.len() == names.len()
    &&& worths.len() == names.len()
    &&& forall|i: int|
        0 <= i < names.len() ==> reads_as_column(#[trigger] of[i], names[i], worths[i])
}

/// Whether these are the names of the columns of a list: none empty, none twice.
pub open spec fn own_names(names: Seq<Text>) -> bool {
    &&& names.no_duplicates()
    &&& forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i]).len() > 0
}

/// Whether a function of no event may give no row, and these are no events.
pub open spec fn none_rows(e: Env, read: Events) -> bool {
    read.len() == 0 && second(e, "cql:empty_aggregate"@)
}

/// What the row has of a column, where the module's aggregate said this.
pub open spec fn shown(e: Env, read: Events, v: Value) -> Value {
    if none_rows(e, read) {
        Value::Missing
    } else {
        v
    }
}

/// The values of the columns in the row.
pub open spec fn shown_all(e: Env, read: Events, values: Seq<Value>) -> Seq<Value> {
    Seq::new(values.len(), |i: int| shown(e, read, values[i]))
}

/// An event that has one field.
pub open spec fn only_field(name: Text, v: Value) -> Event {
    |n: Text|
        if n == name {
            v
        } else {
            Value::Missing
        }
}

/// The rows that a function of a list gives.
pub open spec fn part(e: Env, read: Events, name: Text, v: Value) -> Events {
    if none_rows(e, read) {
        Seq::empty()
    } else {
        seq![only_field(name, v)]
    }
}

/// The column of a value that an aggregate may say is what its function gives.
pub proof fn lemma_column_gives(w: Worth, name: Text, q: Stated, read: Events, v: Value)
    requires
        name.len() > 0,
        w matches Worth::Latest(f) ==> name == f,
        said_by(w)(q.env, read, v),
    ensures
        gives_by(w, q, read, name, part(q.env, read, name, v)),
        settled(v),
        one_string(v),
        numeric(w) ==> a_number(v),
{
    let out = part(q.env, read, name, v);
    reveal_with_fuel(one, 2);
    if out.len() > 0 {
        assert(out[0] == only_field(name, v));
    }
    match w {
        Worth::Count(of) => {
            assert(counted(q, read, of, false, v));
            if !none_rows(q.env, read) {
                assert(shows(out[0], name, v));
            }
            assert(gives_one(q, read, name, v, out));
            assert(aggregates::count(q, read, of, false, name, out));
        },
        Worth::Furthest(f, greatest) => {
            if plain_in(read, f) {
                let x = opentide_semantics::function::extreme(numbers_of(read, f), greatest);
                assert(key(v) == key(x));
                if !none_rows(q.env, read) {
                    if x is Missing {
                        assert(v is Missing) by {
                            assert(key(x) == Key::Missing);
                        }
                        assert(bare(out[0]));
                    } else {
                        assert(shows(out[0], name, x));
                    }
                }
                assert(gives_one(q, read, name, x, out));
                if greatest {
                    assert(aggregates::max(q, read, f, name, out));
                } else {
                    assert(aggregates::min(q, read, f, name, out));
                }
            }
        },
        Worth::Mean(f) => {
            if plain_in(read, f) {
                let xs = numbers_of(read, f);
                let x = mean_or_none(xs);
                assert(v == x);
                if !none_rows(q.env, read) {
                    if x is Missing {
                        assert(bare(out[0]));
                    } else {
                        assert(shows(out[0], name, x));
                    }
                }
                assert(gives_one(q, read, name, x, out));
                if xs.len() > 0 {
                    assert(averaged(xs, x));
                }
                assert(aggregates::avg(q, read, f, name, out));
            }
        },
        Worth::Latest(f) => {
            lemma_latest_gives(f, q, read, v);
        },
    }
}

/// The column of the latest value of a field is what `selectLast()` of it gives.
proof fn lemma_latest_gives(f: Text, q: Stated, read: Events, v: Value)
    requires
        f.len() > 0,
        says_latest(f)(q.env, read, v),
    ensures
        aggregates::select_last(q, read, seq![f], part(q.env, read, f, v)),
{
    let out = part(q.env, read, f, v);
    let fields = seq![f];
    assert(fields[0] == f);
    if out.len() > 0 {
        assert(out[0] == only_field(f, v));
    }
    let none = forall|i: int| 0 <= i < read.len() ==> !there((#[trigger] read[i])(f));
    assert(none == forall|j: int, k: int|
        0 <= j < fields.len() && 0 <= k < read.len() ==> !there(
            (#[trigger] read[k])(#[trigger] fields[j]),
        )) by {
        if none {
            assert forall|j: int, k: int|
                0 <= j < fields.len() && 0 <= k < read.len() implies !there(
                (#[trigger] read[k])(#[trigger] fields[j]),
            ) by {
                assert(fields[j] == f);
            }
        } else {
            let k = choose|k: int| 0 <= k < read.len() && there((#[trigger] read[k])(f));
            assert(there(read[k](fields[0])));
        }
    }
    if none {
        if !none_rows(q.env, read) {
            assert(bare(out[0]));
        }
        assert(gives_one(q, read, f, Value::Missing, out));
    } else {
        let k = choose|k: int| 0 <= k < read.len() && there((#[trigger] read[k])(f));
        assert(!none_rows(q.env, read));
        assert forall|n: Text| aggregates::last_value(read, fields, n, #[trigger] out[0](n)) by {
            assert(fields.contains(n) <==> n == f) by {
                if n == f {
                    assert(fields[0] == n);
                }
            }
            if n == f {
                let i = choose|i: int| #[trigger]
                    aggregates::latest_has(read, f, i) && v == read[i](f);
                assert(there(read[k](n)));
                assert(aggregates::latest_has(read, n, i) && out[0](n) == read[i](n));
            }
        }
    }
}

/// The columns of the names of a list.
pub open spec fn columns_named(names: Seq<Text>) -> Seq<Text> {
    names.map_values(|n: Text| column_of(n))
}

/// The columns of a list as a layout has them: each a number.
pub open spec fn numbered(names: Seq<Text>) -> Seq<(Text, bool)> {
    names.map_values(|n: Text| (n, true))
}

/// What stands in the row of a list, under the column of a name.
pub proof fn lemma_in_list_row(names: Seq<Text>, values: Seq<Value>)
    requires
        names.no_duplicates(),
        values.len() == names.len(),
    ensures
        forall|i: int|
            #![trigger names[i]]
            0 <= i < names.len() ==> value_at(
                row_of(columns_named(names), values),
                column_of(names[i]),
            ) == values[i],
        forall|c: Text| #[trigger]
            value_at(row_of(columns_named(names), values), c) is Missing || exists|i: int|
                0 <= i < names.len() && c == column_of(#[trigger] names[i]),
{
    let columns = columns_named(names);
    let pairs = Seq::new(columns.len(), |k: int| (columns[k], values[k]));
    let row = row_of(columns, values);
    assert forall|i: int| #![trigger names[i]] 0 <= i < names.len() implies value_at(
        row,
        column_of(names[i]),
    ) == values[i] by {
        let c = column_of(names[i]);
        lemma_over(Seq::empty(), pairs, c);
        lemma_listed(pairs, c);
        assert(pairs[i].0 == c);
        assert(holds(pairs, c));
        lemma_place(pairs, c);
        let k = place(pairs, c);
        lemma_columns_apart(names[k], names[i]);
        assert(pairs[k].0 == column_of(names[k]));
        assert(names[k] == names[i]);
        assert(k == i);
    }
    assert forall|c: Text| #[trigger]
        value_at(row, c) is Missing || exists|i: int|
            0 <= i < names.len() && c == column_of(#[trigger] names[i]) by {
        lemma_over(Seq::empty(), pairs, c);
        if !(value_at(row, c) is Missing) {
            assert(value_at(Seq::<(Text, Value)>::empty(), c) is Missing) by {
                reveal_with_fuel(place, 1);
            }
            assert(holds(pairs, c));
            lemma_place(pairs, c);
            let k = place(pairs, c);
            assert(pairs[k].0 == column_of(names[k]));
        }
    }
}

/// Where a record has a name, the place of it has that name.
proof fn lemma_place(r: Record, name: Text)
    requires
        holds(r, name),
    ensures
        0 <= place(r, name) < r.len(),
        r[place(r, name)].0 == name,
    decreases r.len(),
{
    reveal_with_fuel(place, 2);
    if r.len() > 0 && r.last().0 != name {
        assert(place(r, name) == place(r.drop_last(), name));
        lemma_place(r.drop_last(), name);
    }
}

/// The columns of a list as a layout has them: each a number where its function's is.
pub open spec fn typed(names: Seq<Text>, worths: Seq<Worth>) -> Seq<(Text, bool)> {
    Seq::new(names.len(), |i: int| (names[i], numeric(worths[i])))
}

/// Whether these columns have these names, in this order.
pub open spec fn headed(to: Seq<(Text, bool)>, names: Seq<Text>) -> bool {
    &&& to.len() == names.len()
    &&& forall|i: int| 0 <= i < names.len() ==> (#[trigger] to[i]).0 == names[i]
}

/// Columns whose functions all give numbers are all declared to hold them.
pub proof fn lemma_typed_numbered(names: Seq<Text>, worths: Seq<Worth>)
    requires
        worths.len() == names.len(),
        forall|i: int| 0 <= i < worths.len() ==> numeric(#[trigger] worths[i]),
    ensures
        typed(names, worths) == numbered(names),
        headed(numbered(names), names),
{
    assert(typed(names, worths) =~= numbered(names));
}

/// The layout after a list: its columns, numbers where they are declared so, and nothing
/// else.
pub proof fn lemma_list_layout(names: Seq<Text>, to: Seq<(Text, bool)>)
    requires
        own_names(names),
        headed(to, names),
    ensures
        ({
            let after = sets_in(gathered(), to);
            &&& after == Layout { made: after.made, numbers: after.numbers, ..gathered() }
            &&& after.lists == Set::<Text>::empty()
            &&& forall|c: Text| #[trigger]
                after.numbers.contains(c) ==> after.made.contains(c) && exists|i: int|
                    0 <= i < names.len() && (#[trigger] to[i]).1 && c == column_of(names[i])
            &&& forall|i: int|
                0 <= i < names.len() ==> after.made.contains(column_of(#[trigger] names[i]))
        }),
{
    let cols = gathered();
    assert forall|i: int| 0 <= i < to.len() implies super::columns::can_set(
        cols,
        (#[trigger] to[i]).0,
    ) by {}
    lemma_sets_in(cols, to);
    let after = sets_in(cols, to);
    let set = super::layouts::columns_of(to);
    assert forall|c: Text| #[trigger] after.numbers.contains(c) implies after.made.contains(c)
        && exists|i: int|
        0 <= i < names.len() && (#[trigger] to[i]).1 && c == column_of(names[i]) by {
        let k = super::maps::last_of(set, c);
        assert(k >= 0);
        super::layouts::lemma_last(set, c);
        assert(set[k] == column_of(to[k].0));
        assert(to[k].0 == names[k]);
    }
    assert forall|i: int| 0 <= i < names.len() implies after.made.contains(
        column_of(#[trigger] names[i]),
    ) by {
        assert(set[i] == column_of(to[i].0));
        assert(to[i].0 == names[i]);
        super::layouts::lemma_last(set, column_of(names[i]));
        assert(super::maps::last_of(set, column_of(names[i])) >= 0);
    }
}

/// Whether a row has these values under the columns of these names, and nothing else.
pub open spec fn stands(names: Seq<Text>, values: Seq<Value>, row: Record) -> bool {
    &&& forall|i: int|
        0 <= i < names.len() ==> value_at(row, column_of(#[trigger] names[i])) == values[i]
    &&& forall|c: Text| #[trigger]
        value_at(row, c) is Missing || exists|i: int|
            0 <= i < names.len() && c == column_of(#[trigger] names[i])
}

/// The row of a list is a sound one.
proof fn lemma_list_sound(
    g: Ground,
    t: Shape,
    names: Seq<Text>,
    to: Seq<(Text, bool)>,
    values: Seq<Value>,
    row: Record,
)
    requires
        stands(names, values, row),
        own_names(names),
        values.len() == names.len(),
        headed(to, names),
        t.cols == sets_in(gathered(), to),
        forall|i: int|
            0 <= i < values.len() ==> settled(#[trigger] values[i]) && one_string(values[i]) && (
            to[i].1 ==> a_number(values[i])),
    ensures
        sound(g, t.query, t.cols, row),
{
    lemma_own_columns();
    lemma_list_layout(names, to);
    let q = asked(g, t.query, t.cols, row);
    assert forall|c: Text| #[trigger]
        value_at(row, c) is Missing || !own(c) && settled(value_at(row, c)) && one_string(
            value_at(row, c),
        ) by {
        if !(value_at(row, c) is Missing) {
            let i = choose|i: int| 0 <= i < names.len() && c == column_of(#[trigger] names[i]);
            lemma_columns_apart(names[i], names[i]);
            assert(value_at(row, column_of(names[i])) == values[i]);
        }
    }
    assert(own("$time"@) && own("$arrived"@));
    assert(value_at(row, "$time"@) is Missing && value_at(row, "$arrived"@) is Missing);
    assert forall|n: Text| !own(n) implies flat(#[trigger] value_at(row, n)) by {
        assert(value_at(row, n) is Missing || settled(value_at(row, n)));
    }
    assert forall|n: Text| !own(n) && !t.cols.lists.contains(n) implies one_string(
        #[trigger] value_at(row, n),
    ) by {
        if value_at(row, n) is Missing {
            reveal_with_fuel(one, 2);
        }
    }
    assert(q.cols.lists =~= Set::empty());
    assert(crate::cql::held::laid_out(q)) by {
        assert forall|c: Text| #[trigger] q.cols.numbers.contains(c) implies (
        crate::cql::held::numeral(crate::cql::meaning::read(q, c)) || crate::cql::meaning::read(
            q,
            c,
        ) is Missing) && q.cols.made.contains(c) && !q.cols.lists.contains(c) by {
            assert(t.cols.numbers.contains(c));
            let i = choose|i: int|
                0 <= i < names.len() && (#[trigger] to[i]).1 && c == column_of(names[i]);
            lemma_columns_apart(names[i], names[i]);
            lemma_reads(g, t.query, t.cols, row, c);
            assert(value_at(row, column_of(names[i])) == values[i]);
            assert(a_number(values[i]));
            reveal_with_fuel(one, 2);
        }
    }
}

/// What a field of the row of a list holds: what stands in the column of its name.
proof fn lemma_list_field(
    g: Ground,
    t: Shape,
    names: Seq<Text>,
    to: Seq<(Text, bool)>,
    values: Seq<Value>,
    row: Record,
    n: Text,
)
    requires
        stands(names, values, row),
        own_names(names),
        values.len() == names.len(),
        headed(to, names),
        t.cols == sets_in(gathered(), to),
        forall|i: int| 0 <= i < values.len() ==> settled(#[trigger] values[i]),
        n.len() > 0,
    ensures
        row_event(g, t, row)(n) == one(value_at(row, column_of(n))),
{
    lemma_own_columns();
    lemma_list_layout(names, to);
    lemma_columns_apart(n, n);
    let q = asked(g, t.query, t.cols, row);
    assert forall|c: Text| !own(c) implies flat(#[trigger] value_at(row, c)) by {
        if !(value_at(row, c) is Missing) {
            let i = choose|i: int| 0 <= i < names.len() && c == column_of(#[trigger] names[i]);
            assert(value_at(row, column_of(names[i])) == values[i]);
            assert(settled(values[i]));
        }
    }
    lemma_reads(g, t.query, t.cols, row, column_of(n));
    assert(q.cols.lists =~= Set::empty());
    assert(list_of(q, n) is None);
    if !q.cols.made.contains(column_of(n)) {
        assert(value_at(row, column_of(n)) is Missing) by {
            if !(value_at(row, column_of(n)) is Missing) {
                let i = choose|i: int|
                    0 <= i < names.len() && column_of(n) == column_of(#[trigger] names[i]);
                assert(t.cols.made.contains(column_of(names[i])));
            }
        }
        reveal_with_fuel(one, 2);
    }
}

/// The row of a list is a sound one, and its event has the values under the names and
/// nothing else.
pub proof fn lemma_list_row(
    g: Ground,
    t: Shape,
    names: Seq<Text>,
    to: Seq<(Text, bool)>,
    values: Seq<Value>,
    row: Record,
)
    requires
        stands(names, values, row),
        own_names(names),
        values.len() == names.len(),
        headed(to, names),
        t.cols == sets_in(gathered(), to),
        forall|i: int|
            0 <= i < values.len() ==> settled(#[trigger] values[i]) && one_string(values[i]) && (
            to[i].1 ==> a_number(values[i])),
    ensures
        ({
            let event = row_event(g, t, row);
            &&& sound(g, t.query, t.cols, row)
            &&& forall|i: int| 0 <= i < names.len() ==> event(#[trigger] names[i]) == values[i]
            &&& forall|n: Text| !names.contains(n) ==> (#[trigger] event(n)) is Missing
        }),
{
    let event = row_event(g, t, row);
    lemma_list_sound(g, t, names, to, values, row);
    assert forall|i: int| 0 <= i < names.len() implies event(#[trigger] names[i]) == values[i] by {
        assert(names[i].len() > 0);
        lemma_list_field(g, t, names, to, values, row, names[i]);
        assert(value_at(row, column_of(names[i])) == values[i]);
        assert(settled(values[i]));
    }
    assert forall|n: Text| !names.contains(n) implies (#[trigger] event(n)) is Missing by {
        if n.len() > 0 {
            lemma_list_field(g, t, names, to, values, row, n);
            if !(value_at(row, column_of(n)) is Missing) {
                let i = choose|i: int|
                    0 <= i < names.len() && column_of(n) == column_of(#[trigger] names[i]);
                lemma_columns_apart(n, names[i]);
                assert(names.contains(names[i]));
            }
            reveal_with_fuel(one, 2);
        }
    }
}

/// The row that has what each function gave is one that `stats()` of them gives.
pub proof fn lemma_list_gives(
    of: Seq<Reading>,
    names: Seq<Text>,
    worths: Seq<Worth>,
    q: Stated,
    read: Events,
    values: Seq<Value>,
    row: Event,
)
    requires
        own_names(names),
        all_read_as(of, names, worths),
        values.len() == names.len(),
        forall|i: int|
            0 <= i < names.len() ==> said_by(#[trigger] worths[i])(q.env, read, values[i]),
        forall|i: int|
            0 <= i < names.len() ==> row(#[trigger] names[i]) == shown(q.env, read, values[i]),
        forall|n: Text| !names.contains(n) ==> (#[trigger] row(n)) is Missing,
    ensures
        (stats_of(of).gives)(q, read, seq![row]),
{
    let n = names.len();
    let results = Seq::new(n, |i: int| part(q.env, read, names[i], values[i]));
    let functions = functions_of(q, of);
    assert(aggregates::answered(read, functions, results)) by {
        assert forall|i: int| 0 <= i < functions.len() implies aggregates::gives(
            functions[i],
            read,
            #[trigger] results[i],
        ) by {
            assert(reads_as_column(of[i], names[i], worths[i]));
            assert(said_by(worths[i])(q.env, read, values[i]));
            lemma_column_gives(worths[i], names[i], q, read, values[i]);
            assert(functions[i] == as_function(q, of[i]));
            assert((of[i].gives)(q, read, results[i]));
        }
    }
    let first = Seq::new(n, |i: int| 0int);
    let choices = seq![first];
    let after = seq![row];
    assert(aggregates::choice(results, first)) by {
        assert forall|i: int| 0 <= i < first.len() implies 0 <= #[trigger] first[i]
            < aggregates::filled(results[i]).len() by {}
    }
    let chosen = aggregates::chosen(results, first);
    assert(aggregates::combined(chosen, row)) by {
        assert forall|m: Text| #[trigger] there(row(m)) implies exists|i: int|
            0 <= i < chosen.len() && row(m) == (#[trigger] chosen[i])(m) by {
            assert(names.contains(m));
            let i = choose|i: int| 0 <= i < names.len() && names[i] == m;
            assert(row(names[i]) == shown(q.env, read, values[i]));
            assert(!none_rows(q.env, read));
            assert(chosen[i] == only_field(names[i], values[i]));
            assert(row(m) == chosen[i](m));
        }
        assert forall|i: int, m: Text|
            0 <= i < chosen.len() && there(
                #[trigger] chosen[i](m),
            ) implies crate::cql::stages::same(row(m), chosen[i](m)) by {
            if none_rows(q.env, read) {
                assert(chosen[i] == aggregates::nothing());
            } else {
                assert(chosen[i] == only_field(names[i], values[i]));
                assert(m == names[i]);
                assert(row(names[i]) == shown(q.env, read, values[i]));
            }
        }
    }
    assert(aggregates::product(results, choices, after)) by {
        assert forall|r: int| 0 <= r < after.len() implies aggregates::choice(
            results,
            #[trigger] choices[r],
        ) && aggregates::combined(aggregates::chosen(results, choices[r]), after[r]) by {
            assert(choices[r] == first);
        }
        assert forall|p: Seq<int>| #[trigger]
            aggregates::choice(results, p) implies choices.contains(p) by {
            assert(p =~= first) by {
                assert forall|i: int| 0 <= i < p.len() implies p[i] == first[i] by {
                    assert(0 <= p[i] < aggregates::filled(results[i]).len());
                }
            }
            assert(choices[0] == first);
        }
    }
    assert(aggregates::stats(q, read, functions, after));
}

/// The columns of a list are those of its functions, one each.
pub proof fn lemma_list_columns(of: Seq<Reading>, names: Seq<Text>, worths: Seq<Worth>)
    requires
        all_read_as(of, names, worths),
    ensures
        reading_columns(of) == typed(names, worths),
{
    let each = Seq::new(of.len(), |i: int| of[i].columns);
    assert forall|i: int| 0 <= i < each.len() implies #[trigger] each[i] == seq![
        typed(names, worths)[i],
    ] by {
        assert(reads_as_column(of[i], names[i], worths[i]));
    }
    lemma_flatten_ones(each, typed(names, worths));
}

/// Lists of one item each, put together, are the items.
proof fn lemma_flatten_ones<A>(each: Seq<Seq<A>>, items: Seq<A>)
    requires
        each.len() == items.len(),
        forall|i: int| 0 <= i < each.len() ==> #[trigger] each[i] == seq![items[i]],
    ensures
        each.flatten() == items,
    decreases each.len(),
{
    reveal_with_fuel(Seq::flatten, 2);
    if each.len() > 0 {
        let (rest, less) = (each.drop_first(), items.drop_first());
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] == seq![less[i]] by {
            assert(rest[i] == each[i + 1]);
        }
        lemma_flatten_ones(rest, less);
        assert(each.first() == seq![items[0]]);
        assert(each.flatten() =~= items);
    } else {
        assert(each.flatten() =~= items);
    }
}

/// Where the rows that a plan makes of its group are the row of what its functions said,
/// and it gives that row of no event too, it is a flow of `stats()` of the functions.
pub(in crate::cql) proof fn lemma_list_flows(
    j: formal::Json,
    plans: Names,
    s: Shape,
    may: May,
    of_none: spec_fn(Env) -> bool,
    holds: super::folds::Holds,
    t: Shape,
    of: Seq<Reading>,
    names: Seq<Text>,
    worths: Seq<Worth>,
)
    requires
        folded(j, plans, s, may, of_none, holds),
        own_names(names),
        all_read_as(of, names, worths),
        t.cols == sets_in(gathered(), typed(names, worths)),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
        forall|e: Env| #[trigger] of_none(e),
        forall|g: Ground, read: Events, row: Record|
            #![trigger holds(g, read, row)]
            holds(g, read, row) ==> exists|values: Seq<Value>|
                #![trigger shown_all(g.env, read, values)]
                values.len() == names.len() && stands(names, shown_all(g.env, read, values), row)
                    && forall|i: int|
                    0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i]),
    ensures
        flows(j, plans, t, behind(may, alone(stats_of(of)))),
{
    let reading = stats_of(of);
    assert forall|g: Ground, read: Events, row: Record|
        #![trigger read_from(g, s, read), holds(g, read, row)]
        (read.len() > 0 || of_none(g.env)) && read_from(g, s, read) && holds(
            g,
            read,
            row,
        ) implies fit(g, t, row) && (reading.gives)(
        rows_asked(g),
        read,
        seq![row_event(g, t, row)],
    ) by {
        let values = choose|values: Seq<Value>|
            #![trigger shown_all(g.env, read, values)]
            values.len() == names.len() && stands(names, shown_all(g.env, read, values), row)
                && forall|i: int|
                0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i]);
        let q = rows_asked(g);
        let made = shown_all(g.env, read, values);
        let to = typed(names, worths);
        assert forall|i: int| 0 <= i < made.len() implies settled(#[trigger] made[i]) && one_string(
            made[i],
        ) && (to[i].1 ==> a_number(made[i])) by {
            assert(reads_as_column(of[i], names[i], worths[i]));
            assert(said_by(worths[i])(q.env, read, values[i]));
            lemma_column_gives(worths[i], names[i], q, read, values[i]);
            reveal_with_fuel(one, 2);
        }
        lemma_list_row(g, t, names, to, made, row);
        let event = row_event(g, t, row);
        assert forall|i: int| 0 <= i < names.len() implies event(#[trigger] names[i]) == shown(
            q.env,
            read,
            values[i],
        ) by {
            assert(made[i] == shown(g.env, read, values[i]));
        }
        lemma_list_gives(of, names, worths, q, read, values, event);
        assert((t.also)(g, row));
    }
    assert forall|g: Ground| !of_none(g.env) implies #[trigger] (reading.gives)(
        rows_asked(g),
        Seq::empty(),
        Seq::empty(),
    ) by {
        assert(of_none(g.env));
    }
    lemma_folds_flows(j, plans, s, may, of_none, holds, t, reading);
}

} // verus!
