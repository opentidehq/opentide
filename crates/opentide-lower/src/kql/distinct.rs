//! `distinct` (#5243): the lowering of the stage gives one row for each different value of some
//! columns, as KQL's meaning allows.
//!
//! A module's `group` gives such rows with the values of its keys, of which two things differ
//! from a row's own: a list of one is its element, and a whole number of a `real` is a number.
//! So `distinct` is covered where no column has such a value ([`tells`]). A `string` that the
//! query does not name may be absent in a module where KQL has `""`, and the two would be two
//! rows, so `distinct *` is covered where it names each `string` of the table.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use super::staged::typed_split;
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, as_map, each_row};
use opentide_semantics::json as formal;
use opentide_semantics::keys::{as_keys, with_ints};
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{
    Record, Text, Value, column, in_order, key, lemma_one_is_settled, one, over,
};
use opentide_semantics::words::MissingKey;
use vstd::prelude::*;

use super::Kql;
use super::extended::{is_plain, item_name, item_value};
use super::frame::known;
use super::meaning::tables::named::{
    apart, first_names, gives_many, is_made, item_row, items_at, items_of, lacks_value, made_at,
    made_names, made_rows, put_items, refuses_items, says_name, untyped,
};
use super::meaning::tables::rows::{
    has_column, in_any_order, names_of, only_columns, picks, refused_table, row_by_row, then,
};
use super::meaning::tables::shapes::{columns_typed, item_types, shape_projected, shape_step};
use super::meaning::tables::{
    at_row, cell, deduplicated, distinct, distinct_of, has_same, is_of_one, on_row, projected,
    same_in, step,
};
use super::meaning::{Asked, Tabled, found, kept_as, loose, type_of, value};
use super::narrowed::lemma_one_each;
use super::projected::{lemma_apart, lemma_filled};
use super::sorted::{lemma_blends_itself, lemma_stop_orders};
use super::staged::{
    after_stage, all_fit, at_work, bare, bare_rows, carries, covers_stage, fits_row, gives,
    gives_so, runs, sees, stands, stood, walks_stage,
};
use super::tree::{Does, Gives, Item, Says, Stage};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each_pair, says_plan, says_term};
use crate::told::applied::{lemma_column_there, lemma_over_in_order, lemma_over_map};
use crate::told::keyed::{
    has_first, is_one_of_each, key_row, lemma_by_node, lemma_one_of_each, one_of,
};
use crate::told::outcomes;
use crate::told::rows::within;
use crate::told::windowed::ones;
use crate::told::{gives as term_gives, lemma_each};

verus! {

// ------------------------------------------------------------------ what is covered
/// Whether a `distinct` lists columns of the table, each once and of one type, or has every
/// column of a table whose columns are known.
pub(in crate::kql) open spec fn lists_columns(
    columns: Seq<(Text, Type)>,
    open: bool,
    star: bool,
    of: Seq<Item>,
) -> bool {
    if star {
        of.len() == 0 && !open && columns.len() > 0
    } else {
        &&& of.len() > 0
        &&& forall|i: int|
            0 <= i < of.len() ==> is_plain(#[trigger] of[i]) && (found(
                columns,
                item_name(of[i]),
            ) matches Some(ty) && !loose(ty))
        &&& forall|i: int, j: int|
            0 <= i < j < of.len() ==> item_name(#[trigger] of[i]) != item_name(#[trigger] of[j])
    }
}

/// The columns that it leaves, with their types.
pub(in crate::kql) open spec fn listed(
    columns: Seq<(Text, Type)>,
    star: bool,
    of: Seq<Item>,
) -> Seq<(Text, Type)> {
    if star {
        columns
    } else {
        Seq::new(of.len(), |i: int| (item_name(of[i]), found(columns, item_name(of[i]))->0))
    }
}

/// Whether a `group` by some columns gives them as a row has them.
pub(in crate::kql) open spec fn tells(row: Record, columns: Seq<(Text, Type)>, star: bool) -> bool {
    forall|c: int|
        0 <= c < columns.len() ==> tells_cell(
            column(Value::Map(row), (#[trigger] columns[c]).0),
            star,
        )
}

/// The same of what one column has: no whole number of a `real`, and with `*`, which reads a
/// column as it is, no list of one.
pub(in crate::kql) open spec fn tells_cell(v: Value, star: bool) -> bool {
    &&& with_ints(one(v)) == one(v)
    &&& star ==> one(v) == v
}

/// Whether the proof covers a column that is listed.
pub(in crate::kql) open spec fn covers_column(q: Asked, of: (Text, Type)) -> bool {
    &&& doubled(of.0) == of.0
    &&& of.1 == Type::Str ==> q.names.contains(of.0)
}

/// Whether the proof covers a `distinct` of this table.
pub(in crate::kql) open spec fn covers_distinct(
    q: Asked,
    t: Tabled,
    star: bool,
    of: Seq<Item>,
) -> bool {
    let columns = listed(t.columns, star, of);
    &&& lists_columns(t.columns, t.open, star, of)
    &&& forall|i: int| 0 <= i < columns.len() ==> covers_column(q, #[trigger] columns[i])
    &&& forall|i: int, j: int|
        0 <= i < j < columns.len() ==> (#[trigger] columns[i]).0 != (#[trigger] columns[j]).0
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> tells(
            #[trigger] rows[i],
            columns,
            star,
        )
}

// ------------------------------------------------------------------ a row of some columns
/// What a row has in some columns.
pub(in crate::kql) open spec fn held(columns: Seq<(Text, Type)>) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| Seq::new(columns.len(), |c: int| one(column(Value::Map(row), columns[c].0)))
}

/// A row filled a column at a time, each a value under its name, is of those columns alone.
proof fn lemma_only_is(row: Record, names: Seq<Text>, set: Record)
    requires
        set.len() == names.len(),
        forall|c: int| 0 <= c < names.len() ==> doubled(#[trigger] names[c]) == names[c],
        forall|c: int|
            0 <= c < names.len() ==> #[trigger] set[c] == (
                names[c],
                column(Value::Map(row), names[c]),
            ),
    ensures
        only_columns(Map::empty(), row, names) == over(Seq::empty(), set),
    decreases names.len(),
{
    if names.len() > 0 {
        let n = names.len() - 1;
        lemma_only_is(row, names.drop_last(), set.drop_last());
        assert(set[n] == (names[n], column(Value::Map(row), names[n])));
        assert(kept_as(Map::empty(), names.last()) == names.last());
    }
}

/// The row of a key has each column with the key's value.
proof fn lemma_key_row(names: Seq<Text>, values: Seq<Value>)
    requires
        values.len() == names.len(),
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
    ensures
        in_order(key_row(names, values)),
        forall|c: int|
            0 <= c < names.len() ==> as_map(key_row(names, values)).contains_key(
                #[trigger] names[c],
            ) && as_map(key_row(names, values))[names[c]] == with_ints(one_of(values, c)) && column(
                Value::Map(key_row(names, values)),
                names[c],
            ) == with_ints(one_of(values, c)),
{
    let set = Seq::new(names.len(), |c: int| (names[c], with_ints(one_of(values, c))));
    let none: Record = Seq::empty();
    assert(in_order(none));
    lemma_over_in_order(none, set);
    lemma_over_map(none, set);
    lemma_filled(set, names);
    let row = key_row(names, values);
    assert(as_map(row) =~= as_map(set)) by {
        assert(as_map(none) =~= Map::empty());
    }
    assert forall|c: int| 0 <= c < names.len() implies as_map(row).contains_key(#[trigger] names[c])
        && as_map(row)[names[c]] == with_ints(one_of(values, c)) && column(
        Value::Map(row),
        names[c],
    ) == with_ints(one_of(values, c)) by {
        assert(set[c].1 == with_ints(one_of(values, c)));
        lemma_column_there(row, names[c]);
    }
}

// ------------------------------------------------------------------ one row of each
/// Rows of the same values, column by column, have one key.
proof fn lemma_same_key(a: Seq<Value>, b: Seq<Value>)
    requires
        a.len() == b.len(),
    ensures
        as_keys(ones(a)) == as_keys(ones(b)) <==> forall|c: int|
            0 <= c < a.len() ==> key(#[trigger] one_of(a, c)) == key(one_of(b, c)),
{
    let (x, y) = (as_keys(ones(a)), as_keys(ones(b)));
    assert forall|c: int| 0 <= c < a.len() implies x[c] == key(#[trigger] one_of(a, c)) && y[c]
        == key(one_of(b, c)) by {}
    if forall|c: int| 0 <= c < a.len() ==> key(#[trigger] one_of(a, c)) == key(one_of(b, c)) {
        assert forall|c: int| 0 <= c < x.len() implies x[c] == y[c] by {
            assert(key(one_of(a, c)) == key(one_of(b, c)));
        }
        assert(x =~= y);
    }
}

/// Whether a row reads, in each of some columns, as the key of another does.
spec fn reads_as(t: Tabled, row: Record, names: Seq<Text>, values: Seq<Value>) -> bool {
    forall|c: int|
        0 <= c < names.len() ==> column(Value::Map(row), #[trigger] names[c]) == one_of(values, c)
            && cell(t, row, names[c]) == one_of(values, c)
}

/// One row for each different key of some rows is what `distinct` allows of rows that read as
/// those do.
proof fn lemma_distinct_of(
    t: Tabled,
    rows: Tuples,
    names: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
    of: Seq<int>,
    out: Tuples,
    before: Seq<Record>,
)
    requires
        is_one_of_each(rows, names, values, of, out),
        t.stored == Map::<Text, Text>::empty(),
        before.len() == rows.len(),
        forall|row: Record| (#[trigger] values(row)).len() == names.len(),
        forall|c: int| 0 <= c < names.len() ==> doubled(#[trigger] names[c]) == names[c],
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
        forall|i: int|
            0 <= i < rows.len() ==> reads_as(t, #[trigger] before[i], names, values(rows[i].row)),
        forall|i: int, c: int|
            0 <= i < rows.len() && 0 <= c < names.len() ==> with_ints(
                #[trigger] one_of(values(rows[i].row), c),
            ) == one_of(values(rows[i].row), c),
    ensures
        distinct_of(t, before, names, bare_rows(out)),
{
    let all = bare_rows(out);
    let vals = |i: int| values(rows[i].row);
    assert forall|g: int| 0 <= g < all.len() implies #[trigger] all[g] == only_columns(
        t.stored,
        before[of[g]],
        names,
    ) && reads_as(t, all[g], names, vals(of[g])) by {
        let i = of[g];
        assert(0 <= i < rows.len());
        assert(all[g] == key_row(names, vals(i)));
        assert(reads_as(t, before[i], names, vals(i)));
        let set = Seq::new(names.len(), |c: int| (names[c], with_ints(one_of(vals(i), c))));
        lemma_only_is(before[i], names, set);
        lemma_key_row(names, vals(i));
        assert forall|c: int| 0 <= c < names.len() implies column(
            Value::Map(all[g]),
            #[trigger] names[c],
        ) == one_of(vals(i), c) && cell(t, all[g], names[c]) == one_of(vals(i), c) by {
            assert(cell(t, before[i], names[c]) == one_of(vals(i), c));
            assert(kept_as(t.stored, names[c]) == names[c]);
        }
    }
    assert forall|a: Record, b: Record, x: Seq<Value>, y: Seq<Value>|
        #![trigger reads_as(t, a, names, x), reads_as(t, b, names, y)]
        reads_as(t, a, names, x) && reads_as(t, b, names, y) && x.len() == names.len() && y.len()
            == names.len() implies (same_in(t, a, b, names) <==> as_keys(ones(x)) == as_keys(
        ones(y),
    )) by {
        lemma_same_key(x, y);
        if same_in(t, a, b, names) {
            assert forall|c: int| 0 <= c < x.len() implies key(#[trigger] one_of(x, c)) == key(
                one_of(y, c),
            ) by {
                assert(key(cell(t, a, names[c])) == key(cell(t, b, names[c])));
            }
        }
        if as_keys(ones(x)) == as_keys(ones(y)) {
            assert forall|c: int| 0 <= c < names.len() implies key(cell(t, a, #[trigger] names[c]))
                == key(cell(t, b, names[c])) by {
                assert(key(one_of(x, c)) == key(one_of(y, c)));
            }
        }
    }
    assert forall|j: int| 0 <= j < before.len() implies has_same(
        t,
        all,
        names,
        #[trigger] before[j],
    ) by {
        assert(has_first(rows, values, of, as_keys(ones(values(rows[j].row)))));
        let g = choose|g: int|
            0 <= g < of.len() && as_keys(ones(values(rows[#[trigger] of[g]].row))) == as_keys(
                ones(values(rows[j].row)),
            );
        assert(reads_as(t, all[g], names, vals(of[g])));
        assert(reads_as(t, before[j], names, values(rows[j].row)));
        assert(same_in(t, all[g], before[j], names));
    }
    assert forall|g: int, h: int| 0 <= g < h < all.len() implies !same_in(
        t,
        #[trigger] all[g],
        #[trigger] all[h],
        names,
    ) by {
        assert(reads_as(t, all[g], names, vals(of[g])));
        assert(reads_as(t, all[h], names, vals(of[h])));
        assert(as_keys(ones(values(rows[of[g]].row))) != as_keys(ones(values(rows[of[h]].row))));
    }
    assert forall|g: int| 0 <= g < all.len() implies is_of_one(
        t,
        before,
        names,
        #[trigger] all[g],
    ) by {
        let j = of[g];
        assert(0 <= j < before.len());
        assert(all[g] == only_columns(t.stored, before[j], names));
    }
}

// ------------------------------------------------------------------ the columns it lists
/// The names of the columns that it makes are those of its items.
proof fn lemma_listed_names(
    columns: Seq<(Text, Type)>,
    counted: Seq<(Text, Type)>,
    of: Seq<Item>,
    n: nat,
)
    requires
        n <= of.len(),
        forall|i: int| 0 <= i < of.len() ==> is_plain(#[trigger] of[i]),
    ensures
        first_names(columns, counted, of, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] first_names(columns, counted, of, n)[i] == item_name(of[i]),
    decreases n,
{
    if n > 0 {
        lemma_listed_names(columns, counted, of, (n - 1) as nat);
        assert(is_plain(of[n - 1]));
    }
}

/// Their types are those of the columns.
proof fn lemma_listed_types(q: Asked, t: Tabled, s: Stage, of: Seq<Item>, n: nat)
    requires
        s.is matches Does::Distinct(false, items) && items@ == of,
        n <= of.len(),
        lists_columns(t.columns, t.open, false, of),
    ensures
        item_types(q, t, s, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] item_types(q, t, s, n)[i] == found(
                t.columns,
                item_name(of[i]),
            )->0,
    decreases n,
{
    if n > 0 {
        lemma_listed_types(q, t, s, of, (n - 1) as nat);
        let it = of[n - 1];
        assert(is_plain(it));
        let e = item_value(it);
        assert(type_of(on_row(q, t, Seq::empty()), e) == found(t.columns, item_name(it))->0);
        let done = item_types(q, t, s, (n - 1) as nat);
        assert(item_types(q, t, s, n) == done.push(type_of(on_row(q, t, Seq::empty()), e)));
    }
}

/// What Kusto makes of a `distinct` of such columns, before it leaves one row of each.
proof fn lemma_listed(q: Asked, t: Tabled, s: Stage, of: Seq<Item>)
    requires
        s.is matches Does::Distinct(false, items) && items@ == of,
        lists_columns(t.columns, t.open, false, of),
    ensures
        made_names(t.columns, s) == names_of(listed(t.columns, false, of)),
        !refuses_items(t.columns, s),
        !gives_many(s),
        projected(q, t, s) == (Tabled {
            columns: listed(t.columns, false, of),
            open: false,
            may: then(t.may, made_rows(q, t, s)),
            ..t
        }),
        shape_projected(q, t, s) == (Tabled {
            columns: listed(t.columns, false, of),
            open: false,
            ..t
        }),
{
    let columns = listed(t.columns, false, of);
    let names = names_of(columns);
    let n = of.len();
    let once = first_names(t.columns, t.columns, of, n);
    let first = first_names(t.columns, t.columns + untyped(once), of, n);
    assert(items_of(s) == of);
    lemma_listed_names(t.columns, t.columns + untyped(once), of, n);
    assert(first =~= names);
    assert forall|i: int, j: int| 0 <= i < j < first.len() implies #[trigger] first[i]
        != #[trigger] first[j] by {
        assert(item_name(of[i]) != item_name(of[j]));
    }
    lemma_apart(first, first.len());
    assert(first.take(first.len() as int) =~= first);
    lemma_listed_types(q, t, s, of, n);
    assert(columns_typed(names, item_types(q, t, s, n)) =~= columns);
    assert forall|k: int| 0 <= k < of.len() implies !lacks_value(#[trigger] of[k]) && !(
    of[k].gives is Several) && says_name(of[k]) == Some(item_name(of[k])) by {
        assert(is_plain(of[k]));
    }
    assert(!refuses_items(t.columns, s)) by {
        assert forall|j: int, k: int| 0 <= j < k < of.len() implies says_name(#[trigger] of[j])
            != says_name(#[trigger] of[k]) by {
            assert(item_name(of[j]) != item_name(of[k]));
        }
    }
    assert(!gives_many(s));
}

/// A row of some items is filled a column at a time.
proof fn lemma_put(names: Seq<Text>, vs: Seq<Fate<Value>>, set: Record, n: nat)
    requires
        n <= names.len(),
        vs.len() == names.len(),
        set.len() == n,
        forall|c: int| 0 <= c < names.len() ==> doubled(#[trigger] names[c]) == names[c],
        forall|c: int| 0 <= c < n ==> #[trigger] set[c] == (names[c], vs[c]->Ok_0),
    ensures
        put_items(Map::empty(), Seq::empty(), names, vs, n) == over(Seq::empty(), set),
    decreases n,
{
    if n > 0 {
        lemma_put(names, vs, set.drop_last(), (n - 1) as nat);
        assert(set[n - 1] == (names[n - 1], vs[n - 1]->Ok_0));
        assert(kept_as(Map::empty(), names[n - 1]) == names[n - 1]);
    }
}

/// What a column of one type holds is what its name comes to.
proof fn lemma_meant(q: Asked, t: Tabled, rows: Seq<Record>, i: int, it: Item)
    requires
        0 <= i < rows.len(),
        fits_row(q, t, rows[i]),
        t.stored == Map::<Text, Text>::empty(),
        is_plain(it),
        doubled(item_name(it)) == item_name(it),
        found(t.columns, item_name(it)) matches Some(ty) && !loose(ty) && (ty == Type::Str
            ==> q.names.contains(item_name(it))),
    ensures
        value(at_row(q, t, rows, i), item_value(it))(
            Ok(one(column(Value::Map(rows[i]), item_name(it)))),
        ),
{
    let here = at_row(q, t, rows, i);
    let (e, name) = (item_value(it), item_name(it));
    let ty = found(t.columns, name)->0;
    let held = column(Value::Map(rows[i]), name);
    assert(kept_as(t.stored, name) == name);
    assert(value(here, e) == super::meaning::plain(here, e));
    assert(super::meaning::plain(here, e) == super::meaning::read(here, name, ty));
    if ty == Type::Str {
        assert(found(t.columns, name) == Some(Type::Str));
        lemma_column_there(rows[i], name);
    }
}

/// What the columns of a row hold, each as its key has it.
spec fn keyed_cells(columns: Seq<(Text, Type)>, row: Record) -> Seq<Fate<Value>> {
    Seq::new(columns.len(), |c: int| Ok::<Value, Stop>(with_ints(one_of(held(columns)(row), c))))
}

/// The items come to what the columns of the row hold.
proof fn lemma_items_hold(q: Asked, t: Tabled, s: Stage, of: Seq<Item>, rows: Seq<Record>, i: int)
    requires
        s.is matches Does::Distinct(false, items) && items@ == of,
        covers_distinct(q, t, false, of),
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < rows.len(),
        fits_row(q, t, rows[i]),
        tells(rows[i], listed(t.columns, false, of), false),
    ensures
        items_at(q, t, s, rows, i, keyed_cells(listed(t.columns, false, of), rows[i])),
{
    let columns = listed(t.columns, false, of);
    let vs = keyed_cells(columns, rows[i]);
    assert forall|c: int| 0 <= c < of.len() implies is_plain(#[trigger] of[c]) && value(
        at_row(q, t, rows, i),
        item_value(of[c]),
    )(vs[c]) by {
        let it = of[c];
        let name = item_name(it);
        assert(columns[c] == (name, found(t.columns, name)->0));
        assert(covers_column(q, columns[c]));
        let v = column(Value::Map(rows[i]), columns[c].0);
        assert(tells_cell(v, false));
        lemma_one_is_settled(v);
        assert(one_of(held(columns)(rows[i]), c) == one(v));
        lemma_meant(q, t, rows, i, it);
    }
    assert forall|c: int| 0 <= c < of.len() implies match of[c].gives {
        Gives::Named(_, Some(e)) => value(at_row(q, t, rows, i), e)(#[trigger] vs[c]),
        Gives::Unnamed(e) => value(at_row(q, t, rows, i), e)(#[trigger] vs[c]),
        _ => false,
    } by {
        assert(is_plain(of[c]));
    }
}

/// Such items make the row of the key.
proof fn lemma_row_of_key(t: Tabled, s: Stage, columns: Seq<(Text, Type)>, row: Record)
    requires
        s.is is Distinct,
        t.stored == Map::<Text, Text>::empty(),
        made_names(t.columns, s) == names_of(columns),
        forall|c: int|
            0 <= c < columns.len() ==> doubled((#[trigger] columns[c]).0) == columns[c].0,
    ensures
        item_row(t, s, row, keyed_cells(columns, row)) == Ok::<Seq<Record>, Stop>(
            seq![key_row(names_of(columns), held(columns)(row))],
        ),
{
    let names = names_of(columns);
    let mine = held(columns)(row);
    let vs = keyed_cells(columns, row);
    let at = |c: int| vs[c];
    lemma_each(vs.len(), at);
    assert(outcomes::in_order(vs) == opentide_semantics::env::each(vs.len(), at));
    let set = Seq::new(names.len(), |c: int| (names[c], with_ints(one_of(mine, c))));
    assert forall|c: int| 0 <= c < names.len() implies doubled(#[trigger] names[c]) == names[c] by {
        assert(names[c] == columns[c].0);
    }
    lemma_put(names, vs, set, names.len());
}

/// So of all rows that come.
proof fn lemma_item_rows(q: Asked, t: Tabled, s: Stage, of: Seq<Item>, rows: Seq<Record>)
    requires
        s.is matches Does::Distinct(false, items) && items@ == of,
        covers_distinct(q, t, false, of),
        t.stored == Map::<Text, Text>::empty(),
        (t.may)(Ok(rows)),
        all_fit(q, t, rows),
    ensures
        ({
            let columns = listed(t.columns, false, of);
            made_rows(q, t, s)(rows)(
                Ok(rows.map_values(|row: Record| key_row(names_of(columns), held(columns)(row)))),
            )
        }),
{
    let columns = listed(t.columns, false, of);
    let make = |row: Record| key_row(names_of(columns), held(columns)(row));
    let made = |i: int| make(rows[i]);
    let pick = |i: int| Ok::<Seq<Record>, Stop>(seq![made(i)]);
    lemma_listed(q, t, s, of);
    assert forall|c: int| 0 <= c < columns.len() implies doubled((#[trigger] columns[c]).0)
        == columns[c].0 by {
        assert(covers_column(q, columns[c]));
    }
    assert forall|i: int| 0 <= i < rows.len() implies made_at(q, t, s, rows)(
        i,
        #[trigger] pick(i),
    ) by {
        assert(tells(rows[i], columns, false));
        assert(fits_row(q, t, rows[i]));
        let vs = keyed_cells(columns, rows[i]);
        lemma_items_hold(q, t, s, of, rows, i);
        lemma_row_of_key(t, s, columns, rows[i]);
        assert(is_made(s, pick(i), item_row(t, s, rows[i], vs)));
    }
    lemma_one_each(rows.len(), made, pick);
    assert(Seq::new(rows.len(), made) =~= rows.map_values(make));
    lemma_picked(q, t, s, rows, pick, Ok(rows.map_values(make)));
}

/// Rows that are made one by one as the stage does are what it makes of them.
proof fn lemma_picked(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < rows.len() ==> made_at(q, t, s, rows)(i, #[trigger] pick(i)),
        f == each_row(rows.len(), pick),
    ensures
        made_rows(q, t, s)(rows)(f),
{
    let one = made_at(q, t, s, rows);
    assert(picks(rows.len(), one, pick, f));
    assert(row_by_row(rows.len(), one)(f));
}

// ------------------------------------------------------------------ the plan
/// Whether a term is a column by its name.
pub(in crate::kql) open spec fn is_field(of: Term, name: Text) -> bool {
    forall|x: means_as::Term| #[trigger]
        says_term(of.formal(), x) ==> x == means_as::Term::Field(name, None)
}

/// Whether each key is a column under its own name.
pub(in crate::kql) open spec fn keys_are(
    keys: Seq<(String, Term)>,
    columns: Seq<(Text, Type)>,
) -> bool {
    &&& keys.len() == columns.len()
    &&& forall|c: int|
        0 <= c < keys.len() ==> (#[trigger] keys[c]).0@ == columns[c].0 && is_field(
            keys[c].1,
            columns[c].0,
        )
}

/// Whether a table has one row for each different value of these columns of another.
pub(in crate::kql) open spec fn is_distinct(
    from: Table,
    to: Table,
    columns: Seq<(Text, Type)>,
) -> bool {
    &&& known(to.columns@) == columns
    &&& !to.open
    &&& to.order@.len() == 0
    &&& to.copies.keeps_none()
    &&& typed_split(from.split@) ==> typed_split(to.split@)
    &&& exists|keys: Seq<(String, Term)>| #[trigger]
        keys_are(keys, columns) && is_node(
            to.plan.formal(),
            "group"@,
            seq![
                ("input"@, from.plan.formal()),
                ("keys"@, each_pair(keys)),
                ("missing_key"@, MissingKey::Same.formal()),
                ("aggs"@, formal::Json::List(Seq::empty())),
            ],
        )
}

/// What such a `group` gives fits the columns that are left.
proof fn lemma_out_fits(q: Asked, t: Tabled, star: bool, of: Seq<Item>, u: Tabled, row: Record)
    requires
        covers_distinct(q, t, star, of),
        t.stored == Map::<Text, Text>::empty(),
        u.stored == t.stored,
        u.columns == listed(t.columns, star, of),
        fits_row(q, t, row),
        tells(row, u.columns, star),
    ensures
        fits_row(q, u, key_row(names_of(u.columns), held(u.columns)(row))),
{
    let columns = u.columns;
    let names = names_of(columns);
    let mine = held(columns)(row);
    let made = key_row(names, mine);
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        assert(columns[i].0 != columns[j].0);
    }
    lemma_key_row(names, mine);
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        made,
    ).contains_key(kept_as(u.stored, name)) && !(one(
        as_map(made)[kept_as(u.stored, name)],
    ) is Missing) by {
        super::projected::lemma_found_typed(columns, name, Type::Str);
        let c = choose|c: int| 0 <= c < columns.len() && #[trigger] columns[c] == (name, Type::Str);
        assert(names[c] == name);
        assert(covers_column(q, columns[c]));
        assert(kept_as(u.stored, name) == name);
        assert(found(t.columns, name) == Some(Type::Str)) by {
            if !star {
                assert(found(t.columns, item_name(of[c])) is Some);
            }
        }
        lemma_column_there(row, name);
        let v = column(Value::Map(row), name);
        assert(tells_cell(v, star));
        lemma_one_is_settled(v);
        assert(one_of(mine, c) == one(v));
    }
}

/// A column by its name gives what the row has there.
pub(in crate::kql) proof fn lemma_field_here(w: World, name: Text, at: Scope)
    ensures
        term_gives(w, means_as::Term::Field(name, None), at, one(column(Value::Map(at.row), name))),
{
    reveal(term);
    reveal(term_gives);
}

/// The same of the column as the row has it.
pub(in crate::kql) proof fn lemma_held_here(w: World, name: Text, at: Scope)
    ensures
        term_gives(w, means_as::Term::Held(name, None), at, column(Value::Map(at.row), name)),
{
    reveal(term);
    reveal(term_gives);
}

/// The first column of a name says its type.
pub(in crate::kql) proof fn lemma_first_type(columns: Seq<(Text, Type)>, c: int)
    requires
        0 <= c < columns.len(),
        forall|i: int, j: int|
            0 <= i < j < columns.len() ==> (#[trigger] columns[i]).0 != (#[trigger] columns[j]).0,
    ensures
        found(columns, columns[c].0) == Some(columns[c].1),
    decreases columns.len(),
{
    if c > 0 {
        assert(columns[0].0 != columns[c].0);
        let rest = columns.drop_first();
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies (#[trigger] rest[i]).0 != (
        #[trigger] rest[j]).0 by {
            assert(rest[i] == columns[i + 1] && rest[j] == columns[j + 1]);
        }
        assert(rest[c - 1] == columns[c]);
        lemma_first_type(rest, c - 1);
    }
}

/// A `string` that is listed is there in each row.
proof fn lemma_cell_there(q: Asked, t: Tabled, star: bool, of: Seq<Item>, row: Record, c: int)
    requires
        covers_distinct(q, t, star, of),
        t.stored == Map::<Text, Text>::empty(),
        0 <= c < listed(t.columns, star, of).len(),
        fits_row(q, t, row),
    ensures
        ({
            let (name, ty) = listed(t.columns, star, of)[c];
            &&& ty == Type::Str ==> !(one(column(Value::Map(row), name)) is Missing)
            &&& found(listed(t.columns, star, of), name) == Some(ty)
        }),
{
    let columns = listed(t.columns, star, of);
    let (name, ty) = columns[c];
    lemma_first_type(columns, c);
    assert(covers_column(q, columns[c]));
    if ty == Type::Str {
        assert(found(t.columns, name) == Some(Type::Str)) by {
            if !star {
                assert(found(t.columns, item_name(of[c])) is Some);
            }
        }
        assert(kept_as(t.stored, name) == name);
        lemma_column_there(row, name);
    }
}

// ------------------------------------------------------------------ what the stage leaves
/// The columns that are listed, of each row.
spec fn columns_alone(q: Asked, t: Tabled, s: Stage, of: Seq<Item>) -> Tabled {
    Tabled {
        columns: listed(t.columns, false, of),
        open: false,
        may: then(t.may, made_rows(q, t, s)),
        ..t
    }
}

/// What KQL means by the stage, and the columns of its shape. Each is said alone: to read all
/// the stages there are is what costs here.
proof fn lemma_step_is(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Distinct,
    ensures
        step(q, t, s) == distinct(q, t, s),
{
}

proof fn lemma_shape_is(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Distinct,
    ensures
        s.is matches Does::Distinct(star, items) && shape_step(q, t, s) == if star && items@.len()
            == 0 {
            t
        } else if !star {
            shape_projected(q, t, s)
        } else {
            refused_table(t)
        },
{
}

/// The same of a `distinct` of columns, which first makes the rows of its items.
proof fn lemma_named_is(q: Asked, t: Tabled, s: Stage, of: Seq<Item>)
    requires
        s.is matches Does::Distinct(false, items) && items@ == of,
        lists_columns(t.columns, t.open, false, of),
    ensures
        distinct(q, t, s) == deduplicated(columns_alone(q, t, s, of)),
{
    lemma_listed(q, t, s, of);
}

/// What `distinct *` leaves is one row of each.
proof fn lemma_after_star(q: Asked, t: Tabled, s: Stage)
    requires
        s.is matches Does::Distinct(true, items) && items@.len() == 0,
        !t.open,
    ensures
        after_stage(q, t, s) == deduplicated(t),
{
    assert(step(q, t, s) == distinct(q, t, s));
}

/// What `distinct` of columns leaves is one row of each of those that its items make.
proof fn lemma_after_named(q: Asked, t: Tabled, s: Stage, of: Seq<Item>)
    requires
        s.is matches Does::Distinct(false, items) && items@ == of,
        lists_columns(t.columns, t.open, false, of),
    ensures
        after_stage(q, t, s) == deduplicated(columns_alone(q, t, s, of)),
{
    lemma_step_is(q, t, s);
    lemma_shape_is(q, t, s);
    lemma_named_is(q, t, s, of);
    lemma_listed(q, t, s, of);
}

/// Whether a table has of another what such a `group` gives of its rows: what stops them stops
/// it.
#[verifier::opaque]
spec fn allows(q: Asked, t: Tabled, star: bool, of: Seq<Item>, u: Tabled) -> bool {
    let columns = listed(t.columns, star, of);
    &&& u.columns == columns
    &&& !u.open
    &&& u.stored == t.stored
    &&& u.given == t.given
    &&& u.beside == t.beside
    &&& forall|stop: Stop| #[trigger] (t.may)(Err(stop)) ==> (u.may)(Err(stop))
    &&& forall|rows: Tuples, which: Seq<int>, out: Tuples| #[trigger]
        is_one_of_each(rows, names_of(columns), held(columns), which, out) && (t.may)(
            Ok(bare_rows(rows)),
        ) && all_fit(q, t, bare_rows(rows)) ==> (u.may)(Ok(bare_rows(out)))
}

/// One row of each of some rows is allowed, and what stops them.
proof fn lemma_one_of(t: Tabled, before: Seq<Record>, out: Seq<Record>)
    requires
        (t.may)(Ok(before)),
        distinct_of(t, before, names_of(t.columns), out),
    ensures
        (deduplicated(t).may)(Ok(out)),
{
    let names = names_of(t.columns);
    let make = |rows: Seq<Record>|
        |f: Fate<Seq<Record>>| f matches Ok(out) && distinct_of(t, rows, names, out);
    let may = then(t.may, make);
    let f = Ok::<Seq<Record>, Stop>(out);
    let was = Ok::<Seq<Record>, Stop>(before);
    assert((t.may)(was) && make(before)(f));
    assert(may(f));
    lemma_blends_itself(may);
    assert(deduplicated(t).may =~= in_any_order(may));
}

proof fn lemma_one_stop(t: Tabled, stop: Stop)
    requires
        (t.may)(Err(stop)),
    ensures
        (deduplicated(t).may)(Err(stop)),
{
    let names = names_of(t.columns);
    let make = |rows: Seq<Record>|
        |f: Fate<Seq<Record>>| f matches Ok(out) && distinct_of(t, rows, names, out);
    let may = then(t.may, make);
    let g = Err::<Seq<Record>, Stop>(stop);
    assert((t.may)(g));
    assert(may(g));
    lemma_stop_orders(may, stop);
    assert(deduplicated(t).may =~= in_any_order(may));
}

/// The rows of the `group` are one of each of the rows that come, or of those that the items
/// make of them.
proof fn lemma_distinct_rows(
    q: Asked,
    t: Tabled,
    star: bool,
    of: Seq<Item>,
    from: Tabled,
    before: Seq<Record>,
    rows: Tuples,
    which: Seq<int>,
    out: Tuples,
)
    requires
        covers_distinct(q, t, star, of),
        t.stored == Map::<Text, Text>::empty(),
        (t.may)(Ok(bare_rows(rows))),
        all_fit(q, t, bare_rows(rows)),
        from.columns == listed(t.columns, star, of),
        from.stored == t.stored,
        before.len() == rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] before[i] == if star {
                rows[i].row
            } else {
                key_row(names_of(from.columns), held(from.columns)(rows[i].row))
            },
        is_one_of_each(rows, names_of(from.columns), held(from.columns), which, out),
    ensures
        distinct_of(from, before, names_of(from.columns), bare_rows(out)),
{
    let columns = from.columns;
    let names = names_of(columns);
    let values = held(columns);
    let all = bare_rows(rows);
    assert forall|c: int| 0 <= c < names.len() implies doubled(#[trigger] names[c]) == names[c] by {
        assert(covers_column(q, columns[c]));
    }
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        assert(columns[i].0 != columns[j].0);
    }
    assert forall|i: int, c: int| 0 <= i < rows.len() && 0 <= c < names.len() implies with_ints(
        #[trigger] one_of(values(rows[i].row), c),
    ) == one_of(values(rows[i].row), c) by {
        lemma_told(q, t, star, of, all, i, c);
        assert(all[i] == rows[i].row);
    }
    assert forall|i: int| 0 <= i < rows.len() implies reads_as(
        from,
        #[trigger] before[i],
        names,
        values(rows[i].row),
    ) by {
        let mine = values(rows[i].row);
        assert(all[i] == rows[i].row);
        if !star {
            lemma_key_row(names, mine);
        }
        assert forall|c: int| 0 <= c < names.len() implies column(
            Value::Map(before[i]),
            #[trigger] names[c],
        ) == one_of(mine, c) && cell(from, before[i], names[c]) == one_of(mine, c) by {
            lemma_told(q, t, star, of, all, i, c);
            assert(covers_column(q, columns[c]));
            assert(kept_as(from.stored, names[c]) == names[c]);
        }
    }
    lemma_distinct_of(from, rows, names, values, which, out, before);
}

/// What is known of a column of a row that comes.
proof fn lemma_told(
    q: Asked,
    t: Tabled,
    star: bool,
    of: Seq<Item>,
    rows: Seq<Record>,
    i: int,
    c: int,
)
    requires
        covers_distinct(q, t, star, of),
        t.stored == Map::<Text, Text>::empty(),
        (t.may)(Ok(rows)),
        all_fit(q, t, rows),
        0 <= i < rows.len(),
        0 <= c < listed(t.columns, star, of).len(),
    ensures
        ({
            let columns = listed(t.columns, star, of);
            let v = column(Value::Map(rows[i]), columns[c].0);
            let mine = one_of(held(columns)(rows[i]), c);
            &&& mine == one(v)
            &&& with_ints(mine) == mine
            &&& star ==> v == mine
            &&& found(columns, columns[c].0) == Some(columns[c].1)
            &&& columns[c].1 == Type::Str ==> !(mine is Missing)
        }),
{
    let columns = listed(t.columns, star, of);
    let v = column(Value::Map(rows[i]), columns[c].0);
    assert(tells(rows[i], columns, star));
    assert(tells_cell(v, star));
    lemma_one_is_settled(v);
    assert(fits_row(q, t, rows[i]));
    lemma_cell_there(q, t, star, of, rows[i], c);
}

/// What the stage leaves allows what the `group` gives.
proof fn lemma_allows(q: Asked, t: Tabled, s: Stage, star: bool, of: Seq<Item>)
    requires
        s.is matches Does::Distinct(whole, items) && whole == star && items@ == of,
        covers_distinct(q, t, star, of),
        t.stored == Map::<Text, Text>::empty(),
    ensures
        allows(q, t, star, of, after_stage(q, t, s)),
{
    if star {
        lemma_after_star(q, t, s);
        lemma_allows_star(q, t, of);
    } else {
        lemma_after_named(q, t, s, of);
        lemma_allows_named(q, t, s, of);
    }
}

proof fn lemma_allows_star(q: Asked, t: Tabled, of: Seq<Item>)
    requires
        covers_distinct(q, t, true, of),
        t.stored == Map::<Text, Text>::empty(),
    ensures
        allows(q, t, true, of, deduplicated(t)),
{
    reveal(allows);
    let u = deduplicated(t);
    let columns = listed(t.columns, true, of);
    assert forall|stop: Stop| #[trigger] (t.may)(Err(stop)) implies (u.may)(Err(stop)) by {
        lemma_one_stop(t, stop);
    }
    assert forall|rows: Tuples, which: Seq<int>, out: Tuples| #[trigger]
        is_one_of_each(rows, names_of(columns), held(columns), which, out) && (t.may)(
            Ok(bare_rows(rows)),
        ) && all_fit(q, t, bare_rows(rows)) implies (u.may)(Ok(bare_rows(out))) by {
        lemma_distinct_rows(q, t, true, of, t, bare_rows(rows), rows, which, out);
        lemma_one_of(t, bare_rows(rows), bare_rows(out));
    }
}

proof fn lemma_allows_named(q: Asked, t: Tabled, s: Stage, of: Seq<Item>)
    requires
        s.is matches Does::Distinct(false, items) && items@ == of,
        covers_distinct(q, t, false, of),
        t.stored == Map::<Text, Text>::empty(),
    ensures
        allows(q, t, false, of, deduplicated(columns_alone(q, t, s, of))),
{
    reveal(allows);
    let from = columns_alone(q, t, s, of);
    let u = deduplicated(from);
    let columns = listed(t.columns, false, of);
    assert forall|stop: Stop| #[trigger] (t.may)(Err(stop)) implies (u.may)(Err(stop)) by {
        let g = Err::<Seq<Record>, Stop>(stop);
        assert((t.may)(g));
        assert((from.may)(g));
        lemma_one_stop(from, stop);
    }
    assert forall|rows: Tuples, which: Seq<int>, out: Tuples| #[trigger]
        is_one_of_each(rows, names_of(columns), held(columns), which, out) && (t.may)(
            Ok(bare_rows(rows)),
        ) && all_fit(q, t, bare_rows(rows)) implies (u.may)(Ok(bare_rows(out))) by {
        let before = bare_rows(rows).map_values(
            |row: Record| key_row(names_of(columns), held(columns)(row)),
        );
        lemma_item_rows(q, t, s, of, bare_rows(rows));
        let was = Ok::<Seq<Record>, Stop>(bare_rows(rows));
        assert((t.may)(was) && made_rows(q, t, s)(bare_rows(rows))(Ok(before)));
        assert((from.may)(Ok(before)));
        lemma_distinct_rows(q, t, false, of, from, before, rows, which, out);
        lemma_one_of(from, before, bare_rows(out));
    }
}

/// Such a `group` gives what the stage allows, at one place.
proof fn lemma_distinct_here(
    q: Asked,
    t: Tabled,
    u: Tabled,
    star: bool,
    of: Seq<Item>,
    keys: Seq<(String, Term)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        allows(q, t, star, of, u),
        covers_distinct(q, t, star, of),
        t.stored == Map::<Text, Text>::empty(),
        keys_are(keys, listed(t.columns, star, of)),
        p matches means_as::Plan::Group { input, names, keys: by, aggs, max_groups, .. } && {
            &&& gives_so(q, t, w, *input, at.part(0))
            &&& names.len() == keys.len()
            &&& by.terms.len() == keys.len()
            &&& forall|k: int| 0 <= k < keys.len() ==> #[trigger] names[k] == keys[k].0@
            &&& forall|k: int|
                0 <= k < keys.len() ==> says_term(keys[k].1.formal(), #[trigger] by.terms[k])
            &&& by.missing == Some(means_as::Choice::Set(MissingKey::Same))
            &&& by.list == means_as::Choice::Set(opentide_semantics::words::ListKey::Whole)
            &&& aggs.len() == 0
            &&& max_groups is None
        },
    ensures
        gives_so(q, u, w, p, at),
{
    let columns = listed(t.columns, star, of);
    let names = names_of(columns);
    let values = held(columns);
    reveal(allows);
    if let means_as::Plan::Group { input, names: said, keys: by, .. } = p {
        assert(said =~= names) by {
            assert forall|k: int| 0 <= k < said.len() implies said[k] == names[k] by {
                assert(keys[k].0@ == columns[k].0);
            }
        }
        assert forall|here: Scope, k: int|
            within(here, at) && 0 <= k < by.terms.len() implies #[trigger] term_gives(
            w,
            by.terms[k],
            here,
            values(here.row)[k],
        ) by {
            assert(is_field(keys[k].1, columns[k].0));
            assert(by.terms[k] == means_as::Term::Field(columns[k].0, None));
            lemma_field_here(w, columns[k].0, here);
        }
        lemma_one_of_each(w, p, at, values);
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
                lemma_one_of_each(w, p, at, values);
            },
            Ok(rows) => {
                let all = bare_rows(rows);
                let out = table(w, p, at)->Ok_0;
                let which = choose|which: Seq<int>| #[trigger]
                    is_one_of_each(rows, names, values, which, out);
                assert((t.may)(Ok::<Seq<Record>, Stop>(all)));
                assert forall|i: int| 0 <= i < rows.len() implies all[i] == (#[trigger] rows[i]).row
                    && fits_row(q, t, all[i]) && tells(all[i], columns, star) by {}
                assert(is_one_of_each(rows, names_of(columns), held(columns), which, out));
                assert forall|g: int| 0 <= g < out.len() implies fits_row(
                    q,
                    u,
                    #[trigger] bare_rows(out)[g],
                ) by {
                    let i = which[g];
                    assert(0 <= i < rows.len());
                    assert(out[g].row == key_row(names, values(rows[i].row)));
                    assert(all[i] == rows[i].row);
                    lemma_out_fits(q, t, star, of, u, all[i]);
                }
            },
        }
    }
}

/// What the stage makes has the columns of its shape.
pub(in crate::kql) proof fn lemma_same_distinct(
    q: Asked,
    was: Tabled,
    before: Tabled,
    s: Stage,
    star: bool,
    of: Seq<Item>,
)
    requires
        s.is matches Does::Distinct(whole, items) && whole == star && items@ == of,
        lists_columns(before.columns, before.open, star, of),
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, s), after_stage(q, before, s));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
    if star {
        lemma_after_star(q, before, s);
        lemma_shape_is(q, was, s);
    } else {
        lemma_after_named(q, before, s, of);
        lemma_listed(q, was, s, of);
        lemma_shape_is(q, was, s);
    }
}

// ------------------------------------------------------------------ the stage
/// The plan of such a table gives what the stage allows.
proof fn lemma_distinct_plan(
    q: Asked,
    t: Tabled,
    u: Tabled,
    star: bool,
    of: Seq<Item>,
    named: Seq<(Text, formal::Json)>,
    from: Table,
    to: Table,
)
    requires
        allows(q, t, star, of, u),
        covers_distinct(q, t, star, of),
        t.stored == Map::<Text, Text>::empty(),
        is_distinct(from, to, listed(t.columns, star, of)),
        gives(from.plan.formal(), named, q, t),
    ensures
        gives(to.plan.formal(), named, q, u),
{
    reveal(allows);
    reveal(gives);
    let (j, r) = (from.plan.formal(), to.plan.formal());
    let columns = listed(t.columns, star, of);
    let keys = choose|keys: Seq<(String, Term)>| #[trigger]
        keys_are(keys, columns) && is_node(
            r,
            "group"@,
            seq![
                ("input"@, j),
                ("keys"@, each_pair(keys)),
                ("missing_key"@, MissingKey::Same.formal()),
                ("aggs"@, formal::Json::List(Seq::empty())),
            ],
        );
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(u, at) implies #[trigger] gives_so(
        q,
        u,
        w,
        p,
        at,
    ) by {
        lemma_by_node(r, j, keys, Seq::empty(), p);
        if let means_as::Plan::Group { input, .. } = p {
            assert(gives_so(q, t, w, *input, at.part(0)));
            lemma_distinct_here(q, t, u, star, of, keys, w, p, at);
        }
    }
}

/// The same of the table and its lowering.
proof fn lemma_distinct_carries(
    k: Kql,
    from: Table,
    to: Table,
    star: bool,
    of: Seq<Item>,
    q: Asked,
    t: Tabled,
    u: Tabled,
)
    requires
        at_work(k, from, q, t),
        allows(q, t, star, of, u),
        covers_distinct(q, t, star, of),
        is_distinct(from, to, listed(t.columns, star, of)),
    ensures
        carries(k, from, k, to, q, t, u),
{
    assert(at_work(k, to, q, u)) by {
        reveal(allows);
    }
    if stands(k, from, q, t) {
        lemma_distinct_plan(q, t, u, star, of, k.s.named(), from, to);
    }
}

/// What the lowering of `distinct` makes is such a `group` of the table it had.
pub(in crate::kql) proof fn lemma_distinct(
    k: Kql,
    from: Table,
    to: Table,
    star: bool,
    of: Seq<Item>,
    s: Stage,
)
    requires
        s.is matches Does::Distinct(whole, items) && whole == star && items@ == of,
        from.copies.keeps_none() && from.order@.len() == 0 ==> is_distinct(
            from,
            to,
            listed(known(from.columns@), star, of),
        ),
    ensures
        walks_stage(k, from, k, to, s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        k,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        lemma_allows(q, t, s, star, of);
        lemma_distinct_carries(k, from, to, star, of, q, t, after_stage(q, t, s));
    }
}

/// `distinct` of a column of whole numbers is covered.
proof fn check_a_distinct_is_covered(q: Asked, t: Tabled, s: Stage, of: Seq<Item>)
    requires
        s.is matches Does::Distinct(false, items) && items@ == of,
        of.len() == 1 && is_plain(of[0]) && item_name(of[0]) == "n"@,
        t.columns == seq![("n"@, Type::Long)],
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> column(Value::Map(rows[i]), "n"@) is Int,
    ensures
        covers_stage(q, t, s),
{
    let columns = listed(t.columns, false, of);
    lemma_n(q, t);
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() implies tells(
        #[trigger] rows[i],
        columns,
        false,
    ) by {
        assert(column(Value::Map(rows[i]), "n"@) is Int);
    }
    assert(covers_distinct(q, t, false, of));
}

/// `distinct *` of the same table is, too.
proof fn check_a_distinct_of_all_is_covered(q: Asked, t: Tabled, s: Stage)
    requires
        s.is matches Does::Distinct(true, items) && items@.len() == 0,
        t.columns == seq![("n"@, Type::Long)],
        !t.open,
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> column(Value::Map(rows[i]), "n"@) is Int,
    ensures
        covers_stage(q, t, s),
{
    lemma_n(q, t);
    if let Does::Distinct(_, items) = s.is {
        assert(covers_distinct(q, t, true, items@));
    }
}

/// The one column of the two.
proof fn lemma_n(q: Asked, t: Tabled)
    requires
        t.columns == seq![("n"@, Type::Long)],
    ensures
        doubled("n"@) == "n"@,
        found(t.columns, "n"@) == Some(Type::Long),
{
    reveal_strlit("n");
    assert(t.columns[0] == ("n"@, Type::Long));
}

} // verus!
