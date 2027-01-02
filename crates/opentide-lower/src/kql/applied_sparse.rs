//! `mv-apply` gives back each row that its pipeline of `where` and `extend` made, as KQL reads
//! it, also of rows that lack a column (#5243): such a row gets the column as missing, which
//! reads as no column, where the name has no `.`.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, as_map, each_row};
use opentide_semantics::value::{Record, Text, Value, below, column, holds, place, value_at, with};
use vstd::prelude::*;

use super::applied_rows::{gives_back, lemma_applied_stages, plain_stages, run, table_of};
use super::applied_where::{
    adds_only, begins, is_added, lemma_each_all, lemma_same_shape_after, lemma_set_grows,
};
use super::meaning::tables::expanded::{
    applied_stages, expanded_columns, expanded_row, expands, expansion, given_back, list_key,
    list_name, list_values, listed_columns, listed_row, merged, names_once, put_columns,
    rows_expanded, sub_table,
};
use super::meaning::tables::named::{
    first_names, is_named, items_of, made_at, made_names, put_items, same_but_named,
};
use super::meaning::tables::rows::{alike, alike_rows, exactly, has_column, picks, set_column};
use super::meaning::tables::shapes::{columns_typed, item_types, set_columns};
use super::meaning::tables::{where_at, where_rows};
use super::meaning::{Asked, Tabled, kept_as};
use super::staged::after_stages;
use super::tree::{Does, Expand, Gives, Item, Stage};
use super::types::Type;
use crate::esql::value::doubled;
use crate::told::applied::{lemma_keys, lemma_less_map, lemma_with_map, less};

verus! {

// ------------------------------------------------------------------ a column with no value
/// Whether a name has no `.`, which would make it read a part of another column.
pub(in crate::kql) open spec fn dotless(name: Text) -> bool {
    forall|i: int| 0 <= i < name.len() ==> #[trigger] name[i] != '.'
}

/// Whether `a` is `b` with columns more that have no value.
pub(in crate::kql) open spec fn padded(a: Record, b: Record) -> bool {
    &&& forall|key: Text| #[trigger]
        as_map(b).contains_key(key) ==> as_map(a).contains_key(key) && as_map(a)[key] == as_map(
            b,
        )[key]
    &&& forall|key: Text| #[trigger]
        as_map(a).contains_key(key) && !as_map(b).contains_key(key) ==> as_map(a)[key]
            == Value::Missing && dotless(key)
}

proof fn lemma_below_none(of: Value, name: Text, most: nat)
    requires
        forall|i: int| 0 <= i < most && i < name.len() ==> #[trigger] name[i] != '.',
    ensures
        below(of, name, most) == Value::Missing,
    decreases most,
{
    if let Value::Map(r) = of {
        if !(most <= 1 || most > name.len()) {
            let at = (most - 1) as nat;
            assert(name[at as int] != '.');
            lemma_below_none(of, name, at);
        }
    }
}

proof fn lemma_below_padded(a: Record, b: Record, name: Text, most: nat)
    requires
        padded(a, b),
    ensures
        below(Value::Map(a), name, most) == below(Value::Map(b), name, most),
    decreases most,
{
    if !(most <= 1 || most > name.len()) {
        let at = most - 1;
        let front = name.take(at);
        lemma_keys(a, front);
        lemma_keys(b, front);
        lemma_place_in(a, front);
        lemma_place_in(b, front);
        if name[at] == '.' && holds(b, front) {
            assert(as_map(b).contains_key(front));
        } else if name[at] == '.' && holds(a, front) {
            assert(as_map(a).contains_key(front) && !as_map(b).contains_key(front));
            reveal(column);
            assert(column(Value::Missing, name.skip(at + 1)) == Value::Missing);
            assert forall|i: int| 0 <= i < at && i < name.len() implies #[trigger] name[i]
                != '.' by {
                assert(front[i] == name[i]);
            }
            lemma_below_none(Value::Map(b), name, at as nat);
        } else {
            if name[at] == '.' {
                assert(!holds(b, front));
            }
            lemma_below_padded(a, b, name, at as nat);
        }
    }
}

proof fn lemma_place_in(r: Record, name: Text)
    ensures
        place(r, name) < r.len(),
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_place_in(r.drop_last(), name);
    }
}

/// Such rows are one to KQL.
pub(in crate::kql) proof fn lemma_alike_padded(stored: Map<Text, Text>, a: Record, b: Record)
    requires
        padded(a, b),
    ensures
        alike(stored, a, b),
{
    assert forall|name: Text| #[trigger]
        column(Value::Map(a), name) == column(Value::Map(b), name) by {
        reveal(column);
        lemma_keys(a, name);
        lemma_keys(b, name);
        if holds(b, name) {
            assert(as_map(b).contains_key(name));
        } else if holds(a, name) {
            assert(as_map(a).contains_key(name) && !as_map(b).contains_key(name));
            lemma_below_none(Value::Map(b), name, name.len());
        } else {
            lemma_below_padded(a, b, name, name.len());
        }
    }
}

/// A name without a dot reads what stands under it, or nothing.
pub(in crate::kql) proof fn lemma_plain_column(r: Record, name: Text)
    requires
        dotless(name),
    ensures
        column(Value::Map(r), name) == if as_map(r).contains_key(name) {
            as_map(r)[name]
        } else {
            Value::Missing
        },
{
    reveal(column);
    lemma_keys(r, name);
    if !holds(r, name) {
        lemma_below_none(Value::Map(r), name, name.len());
    }
}

// ------------------------------------------------------------------ what is merged
/// Columns that a query can write and read as they are: none with `$` in front or a `.`.
pub(in crate::kql) open spec fn plain_columns(columns: Seq<(Text, Type)>) -> bool {
    forall|i: int|
        0 <= i < columns.len() ==> doubled(#[trigger] columns[i].0) == columns[i].0 && dotless(
            columns[i].0,
        )
}

/// Whether `made` is `row` but for some of these columns.
pub(in crate::kql) open spec fn agrees(
    row: Record,
    made: Record,
    columns: Seq<(Text, Type)>,
) -> bool {
    &&& forall|key: Text|
        #![trigger as_map(made).contains_key(key)]
        !has_column(columns, key) ==> as_map(made).contains_key(key) == as_map(row).contains_key(
            key,
        ) && (as_map(made).contains_key(key) ==> as_map(made)[key] == as_map(row)[key])
}

/// Each of these rows is the expanded row but for the columns.
spec fn all_agree(row: Record, rows: Seq<Record>, columns: Seq<(Text, Type)>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> agrees(row, #[trigger] rows[i], columns)
}

/// A row with columns of another set on it.
pub(in crate::kql) proof fn lemma_put(t: Tabled, sub: Tabled, into: Record, made: Record, n: nat)
    requires
        t.stored == Map::<Text, Text>::empty(),
        sub.stored == Map::<Text, Text>::empty(),
        plain_columns(sub.columns),
        n <= sub.columns.len(),
    ensures
        forall|key: Text|
            #![trigger as_map(put_columns(t, sub, into, made, n)).contains_key(key)]
            {
                let put = as_map(put_columns(t, sub, into, made, n));
                if exists|i: int| 0 <= i < n && (#[trigger] sub.columns[i]).0 == key {
                    put.contains_key(key) && put[key] == column(Value::Map(made), key)
                } else {
                    &&& put.contains_key(key) == as_map(into).contains_key(key)
                    &&& put.contains_key(key) ==> put[key] == as_map(into)[key]
                }
            },
    decreases n,
{
    if 0 < n {
        let m = (n - 1) as nat;
        lemma_put(t, sub, into, made, m);
        let before = put_columns(t, sub, into, made, m);
        let name = sub.columns[n - 1].0;
        assert(kept_as(Map::empty(), sub.columns[n - 1].0) == name);
        let v = column(Value::Map(made), name);
        lemma_with_map(before, name, v);
        assert(put_columns(t, sub, into, made, n) == with(before, name, v));
        assert forall|key: Text|
            #![trigger as_map(put_columns(t, sub, into, made, n)).contains_key(key)]
            {
                let put = as_map(put_columns(t, sub, into, made, n));
                if exists|i: int| 0 <= i < n && (#[trigger] sub.columns[i]).0 == key {
                    put.contains_key(key) && put[key] == column(Value::Map(made), key)
                } else {
                    &&& put.contains_key(key) == as_map(into).contains_key(key)
                    &&& put.contains_key(key) ==> put[key] == as_map(into)[key]
                }
            } by {
            let had = as_map(before).contains_key(key);
            if key != name {
                if exists|i: int| 0 <= i < n && (#[trigger] sub.columns[i]).0 == key {
                    let i = choose|i: int| 0 <= i < n && (#[trigger] sub.columns[i]).0 == key;
                    assert(i < m);
                } else {
                    assert forall|i: int| 0 <= i < m implies (#[trigger] sub.columns[i]).0
                        != key by {}
                }
            } else {
                assert(sub.columns[n - 1].0 == key);
            }
        }
    }
}

/// `mv-apply` gives back a row that its pipeline made, as KQL reads it.
proof fn lemma_merged(t: Tabled, x: Expand, sub: Tabled, row: Record, made: Record)
    requires
        t.stored == Map::<Text, Text>::empty(),
        sub.stored == Map::<Text, Text>::empty(),
        !sub.open,
        plain_columns(sub.columns),
        agrees(row, made, sub.columns),
        forall|key: Text| #[trigger] list_key(t, x)(key) ==> has_column(sub.columns, key),
    ensures
        alike(t.stored, merged(t, x, sub, row, made), made),
{
    let gone = list_key(t, x);
    let kept = less(row, gone);
    lemma_less_map(row, gone);
    let n = sub.columns.len();
    lemma_put(t, sub, kept, made, n);
    let out = put_columns(t, sub, kept, made, n);
    assert(merged(t, x, sub, row, made) == out);
    assert forall|key: Text|
        #![trigger as_map(out).contains_key(key)]
        #![trigger as_map(made).contains_key(key)]
        {
            &&& as_map(made).contains_key(key) ==> as_map(out).contains_key(key) && as_map(out)[key]
                == as_map(made)[key]
            &&& as_map(out).contains_key(key) && !as_map(made).contains_key(key) ==> as_map(
                out,
            )[key] == Value::Missing && dotless(key)
        } by {
        let had = as_map(out).contains_key(key);
        if has_column(sub.columns, key) {
            let i = choose|i: int|
                0 <= i < sub.columns.len() && (#[trigger] sub.columns[i]).0 == key;
            assert(dotless(sub.columns[i].0));
            lemma_plain_column(made, key);
        } else {
            assert(!gone(key));
            assert(as_map(made).contains_key(key) == as_map(row).contains_key(key));
        }
    }
    assert(padded(out, made));
    lemma_alike_padded(t.stored, out, made);
}

// ------------------------------------------------------------------ what the rows are
/// Whether every name of `a` is one of `b`.
pub(in crate::kql) open spec fn within(a: Seq<(Text, Type)>, b: Seq<(Text, Type)>) -> bool {
    forall|name: Text| #[trigger] has_column(a, name) ==> has_column(b, name)
}

/// A column set is there, with those that were.
proof fn lemma_set_within(columns: Seq<(Text, Type)>, name: Text, ty: Type)
    ensures
        within(columns, set_column(columns, name, ty)),
        has_column(set_column(columns, name, ty), name),
{
    let out = set_column(columns, name, ty);
    let there = exists|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name;
    assert forall|i: int| 0 <= i < columns.len() implies (#[trigger] out[i]).0 == columns[i].0 by {}
    assert forall|other: Text| #[trigger] has_column(columns, other) implies has_column(
        out,
        other,
    ) by {
        let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == other;
        assert(out[i].0 == other);
    }
    if there {
        let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name;
        assert(out[i].0 == name);
    } else {
        assert(out[columns.len() as int].0 == name);
    }
}

proof fn lemma_sets_within(columns: Seq<(Text, Type)>, more: Seq<(Text, Type)>, n: nat)
    requires
        n <= more.len(),
    ensures
        within(columns, set_columns(columns, more, n)),
        forall|i: int|
            0 <= i < n ==> has_column(set_columns(columns, more, n), #[trigger] more[i].0),
    decreases n,
{
    if 0 < n {
        let m = (n - 1) as nat;
        lemma_sets_within(columns, more, m);
        let had = set_columns(columns, more, m);
        lemma_set_within(had, more[n - 1].0, more[n - 1].1);
        assert forall|i: int| 0 <= i < n implies has_column(
            set_columns(columns, more, n),
            #[trigger] more[i].0,
        ) by {
            if i < m {
                assert(has_column(had, more[i].0));
            }
        }
    }
}

/// A value set in a column leaves the row as it was beside it.
proof fn lemma_set_agrees(
    row: Record,
    made: Record,
    columns: Seq<(Text, Type)>,
    name: Text,
    v: Value,
)
    requires
        agrees(row, made, columns),
        has_column(columns, name),
    ensures
        agrees(row, with(made, name, v), columns),
{
    lemma_with_map(made, name, v);
    assert forall|key: Text|
        #![trigger as_map(with(made, name, v)).contains_key(key)]
        !has_column(columns, key) implies as_map(with(made, name, v)).contains_key(key) == as_map(
        row,
    ).contains_key(key) && (as_map(with(made, name, v)).contains_key(key) ==> as_map(
        with(made, name, v),
    )[key] == as_map(row)[key]) by {
        let had = as_map(made).contains_key(key);
    }
}

/// The lists of a row, and the columns they are set in.
proof fn lemma_listed(
    t: Tabled,
    x: Expand,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    k: nat,
    columns: Seq<(Text, Type)>,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        plain_columns(columns),
        within(listed_columns(t, x, k), columns),
        k <= x.lists@.len(),
    ensures
        agrees(row, listed_row(t, x, row, cs, j, k), columns),
        forall|i: int|
            0 <= i < k ==> (list_name(t, (#[trigger] x.lists@[i]).0) matches Some(name)
                ==> has_column(listed_columns(t, x, k), name)),
    decreases k,
{
    if 0 < k {
        let m = (k - 1) as nat;
        let had = listed_columns(t, x, m);
        if let Some(name) = list_name(t, x.lists@[k - 1].0) {
            let ty = match x.lists@[k - 1].1 {
                Some(to) => to,
                None => Type::Dyn,
            };
            lemma_set_within(had, name, ty);
            assert(listed_columns(t, x, k) == set_column(had, name, ty));
            assert(within(had, columns));
            lemma_listed(t, x, row, cs, j, m, columns);
            assert(has_column(columns, name));
            let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name;
            assert(kept_as(Map::empty(), columns[i].0) == name);
            lemma_set_agrees(
                row,
                listed_row(t, x, row, cs, j, m),
                columns,
                name,
                cs[k - 1][j]->Ok_0,
            );
        } else {
            assert(listed_columns(t, x, k) == had);
            lemma_listed(t, x, row, cs, j, m, columns);
        }
    }
}

/// Each row that a row expands to is that row but for the columns of its lists.
proof fn lemma_expanded(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    row: Record,
    r: Seq<Record>,
    columns: Seq<(Text, Type)>,
)
    requires
        s.is matches Does::Apply(y, _, _) && y == x,
        expands(q, t, s, row, Ok(r)),
        names_once(t.columns, x),
        x.index is None,
        t.stored == Map::<Text, Text>::empty(),
        plain_columns(columns),
        within(expanded_columns(t, x, x.lists@.len()), columns),
    ensures
        forall|i: int| 0 <= i < r.len() ==> agrees(row, #[trigger] r[i], columns),
{
    let n = x.lists@.len();
    let listed = listed_columns(t, x, n);
    if let Some(index) = x.index {
        lemma_set_within(listed, index@, Type::Long);
    }
    assert(within(listed, columns));
    let (vs, cs) = choose|vs: Seq<Fate<Value>>, cs: Seq<Seq<Fate<Value>>>|
        list_values(q, t, s, row, vs) && #[trigger] expansion(q, t, x, row, vs, cs, Ok(r));
    let f = rows_expanded(t, x, row, cs, n);
    let p = |m: Record| agrees(row, m, columns);
    assert forall|j: int| 0 <= j implies (#[trigger] f(j) matches Ok(s) ==> s.len() == 1 && p(
        s[0],
    )) by {
        lemma_listed(t, x, row, cs, j, n, columns);
        if let Some(index) = x.index {
            assert(has_column(columns, index@));
            let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == index@;
            assert(kept_as(Map::empty(), columns[i].0) == index@);
            lemma_set_agrees(row, listed_row(t, x, row, cs, j, n), columns, index@, Value::Int(j));
        }
    }
    let many = choose|many: nat| Ok::<Seq<Record>, Stop>(r) == #[trigger] each_row(many, f);
    assert forall|j: int| 0 <= j < many implies (#[trigger] f(j) matches Ok(s) ==> forall|i: int|
        0 <= i < s.len() ==> p(#[trigger] s[i])) by {}
    lemma_each_all(many, f, p);
}

/// A column that an item names is among the names that the items give.
proof fn lemma_named_there(
    columns: Seq<(Text, Type)>,
    counted: Seq<(Text, Type)>,
    items: Seq<Item>,
    n: nat,
    k: int,
)
    requires
        0 <= k < n <= items.len(),
        items[k].gives is Named,
    ensures
        items[k].gives matches Gives::Named(name, _) && first_names(
            columns,
            counted,
            items,
            n,
        ).contains(name@),
    decreases n,
{
    let now = first_names(columns, counted, items, n);
    let before = first_names(columns, counted, items, (n - 1) as nat);
    if let Gives::Named(name, _) = items[k].gives {
        if k == n - 1 {
            assert(now[before.len() as int] == name@);
        } else {
            lemma_named_there(columns, counted, items, (n - 1) as nat, k);
            let i = choose|i: int| 0 <= i < before.len() && before[i] == name@;
            assert(now[i] == name@);
        }
    }
}

/// A row that an `extend` may leave with a column as it was agrees where the one that it makes
/// does: it is another under the names of the items alone.
proof fn lemma_left_agrees(
    row: Record,
    a: Record,
    b: Record,
    before: Seq<(Text, Type)>,
    st: Stage,
    columns: Seq<(Text, Type)>,
)
    requires
        st.is is Extend,
        same_but_named(items_of(st), a, b),
        agrees(row, b, columns),
        forall|i: int|
            0 <= i < made_names(before, st).len() ==> has_column(
                columns,
                #[trigger] made_names(before, st)[i],
            ),
    ensures
        agrees(row, a, columns),
{
    let (items, names) = (items_of(st), made_names(before, st));
    assert forall|key: Text|
        #![trigger as_map(a).contains_key(key)]
        !has_column(columns, key) implies as_map(a).contains_key(key) == as_map(row).contains_key(
        key,
    ) && (as_map(a).contains_key(key) ==> as_map(a)[key] == as_map(row)[key]) by {
        if is_named(items, key) {
            let k = choose|k: int|
                0 <= k < items.len() && ((#[trigger] items[k]).gives matches Gives::Named(name, _)
                    && name@ == key);
            lemma_named_there(before, before, items, items.len(), k);
            let i = choose|i: int| 0 <= i < names.len() && names[i] == key;
            assert(has_column(columns, names[i]));
        }
        assert(as_map(b).contains_key(key) == as_map(a).contains_key(key));
    }
}

/// The names of an `extend` are among its columns, and what they are set to leaves a row as
/// it was beside them.
proof fn lemma_items_agree(
    row: Record,
    into: Record,
    names: Seq<Text>,
    vs: Seq<Fate<Value>>,
    n: nat,
    columns: Seq<(Text, Type)>,
)
    requires
        plain_columns(columns),
        agrees(row, into, columns),
        forall|i: int| 0 <= i < names.len() ==> has_column(columns, #[trigger] names[i]),
    ensures
        agrees(row, put_items(Map::empty(), into, names, vs, n), columns),
    decreases n,
{
    if 0 < n <= names.len() && n <= vs.len() {
        let m = (n - 1) as nat;
        lemma_items_agree(row, into, names, vs, m, columns);
        let name = names[n - 1];
        assert(has_column(columns, name));
        let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name;
        assert(kept_as(Map::empty(), columns[i].0) == name);
        lemma_set_agrees(
            row,
            put_items(Map::empty(), into, names, vs, m),
            columns,
            name,
            vs[n - 1]->Ok_0,
        );
    }
}

/// `where` and `extend` only add columns.
proof fn lemma_stages_within(q: Asked, start: Tabled, of: Seq<Stage>, n: nat, m: nat)
    requires
        adds_only(of),
        n <= m <= of.len(),
    ensures
        within(after_stages(q, start, of, n).columns, after_stages(q, start, of, m).columns),
    decreases m,
{
    if n < m {
        let k = (m - 1) as nat;
        lemma_stages_within(q, start, of, n, k);
        let before = after_stages(q, start, of, k);
        let st = of[m - 1];
        assert(is_added(of[m - 1]));
        if let Does::Extend(_) = st.is {
            let made = columns_typed(
                made_names(before.columns, st),
                item_types(q, before, st, items_of(st).len()),
            );
            lemma_sets_within(before.columns, made, made.len());
        }
    }
}

/// The rows of the stages are the expanded rows but for their columns.
proof fn lemma_stages_agree(
    q: Asked,
    start: Tabled,
    of: Seq<Stage>,
    n: nat,
    f: Fate<Seq<Record>>,
    row: Record,
    columns: Seq<(Text, Type)>,
)
    requires
        adds_only(of),
        n <= of.len(),
        !start.open,
        start.stored == Map::<Text, Text>::empty(),
        forall|k: int|
            0 <= k < n && (#[trigger] of[k]).is is Extend
                ==> !super::meaning::tables::named::gives_many(of[k])
                && !super::meaning::tables::named::refuses_items(
                after_stages(q, start, of, k as nat).columns,
                of[k],
            ),
        within(after_stages(q, start, of, n).columns, columns),
        plain_columns(columns),
        (after_stages(q, start, of, n).may)(f),
        forall|g: Fate<Seq<Record>>| #[trigger]
            (start.may)(g) ==> (g matches Ok(rows) ==> forall|i: int|
                0 <= i < rows.len() ==> agrees(row, #[trigger] rows[i], columns)),
    ensures
        f matches Ok(made) ==> all_agree(row, made, columns),
        !after_stages(q, start, of, n).open,
        after_stages(q, start, of, n).stored == start.stored,
    decreases n,
{
    if 0 < n {
        let k = (n - 1) as nat;
        let before = after_stages(q, start, of, k);
        let st = of[n - 1];
        assert(is_added(of[n - 1]));
        lemma_stages_within(q, start, of, k, n);
        assert(within(before.columns, columns));
        let p = |m: Record| agrees(row, m, columns);
        let after = after_stages(q, start, of, n);
        let g = match st.is {
            Does::Where(Some(e)) => choose|g: Fate<Seq<Record>>| #[trigger]
                (before.may)(g) && match g {
                    Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                    Ok(rows) => where_rows(q, before, e)(rows)(f),
                },
            _ => choose|g: Fate<Seq<Record>>| #[trigger]
                (before.may)(g) && match g {
                    Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                    Ok(rows) => super::meaning::tables::named::made_rows(q, before, st)(rows)(f),
                },
        };
        lemma_stages_agree(q, start, of, k, g, row, columns);
        if let (Ok(rows), Ok(made)) = (g, f) {
            if let Does::Where(Some(e)) = st.is {
                let at = where_at(q, before, e, rows);
                let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
                    picks(rows.len(), at, pick, f);
                assert forall|j: int| 0 <= j < rows.len() implies (#[trigger] pick(j) matches Ok(s)
                    ==> forall|i: int| 0 <= i < s.len() ==> p(#[trigger] s[i])) by {
                    assert(at(j, pick(j)));
                    assert(agrees(row, rows[j], columns));
                }
                lemma_each_all(rows.len(), pick, p);
            } else {
                let at = made_at(q, before, st, rows);
                let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
                    picks(rows.len(), at, pick, f);
                let names = made_names(before.columns, st);
                let typed = columns_typed(names, item_types(q, before, st, items_of(st).len()));
                lemma_sets_within(before.columns, typed, typed.len());
                assert(after.columns == set_columns(before.columns, typed, typed.len()));
                assert forall|i: int| 0 <= i < names.len() implies has_column(
                    columns,
                    #[trigger] names[i],
                ) by {
                    assert(typed[i].0 == names[i]);
                    assert(has_column(after.columns, typed[i].0));
                }
                assert forall|j: int| 0 <= j < rows.len() implies (#[trigger] pick(j) matches Ok(s)
                    ==> forall|i: int| 0 <= i < s.len() ==> p(#[trigger] s[i])) by {
                    assert(at(j, pick(j)));
                    assert(agrees(row, rows[j], columns));
                    if pick(j) is Ok {
                        let vs = choose|vs: Seq<Fate<Value>>|
                            super::meaning::tables::named::items_at(q, before, st, rows, j, vs)
                                && super::meaning::tables::named::is_made(
                                st,
                                pick(j),
                                #[trigger] super::meaning::tables::named::item_row(
                                    before,
                                    st,
                                    rows[j],
                                    vs,
                                ),
                            );
                        lemma_items_agree(row, rows[j], names, vs, names.len(), columns);
                        let made = super::meaning::tables::named::item_row(before, st, rows[j], vs);
                        if pick(j) != made {
                            lemma_left_agrees(
                                row,
                                pick(j)->Ok_0[0],
                                made->Ok_0[0],
                                before.columns,
                                st,
                                columns,
                            );
                        }
                    }
                }
                lemma_each_all(rows.len(), pick, p);
            }
        }
    }
}

// ------------------------------------------------------------------ what `fits` asks
/// `mv-apply` of `where` and `extend` gives back each row that its pipeline made.
pub(in crate::kql) proof fn lemma_gives_back(q: Asked, t: Tabled, s: Stage)
    requires
        s.is matches Does::Apply(x, stages, _) && adds_only(stages@) && plain_stages(
            q,
            t,
            x,
            stages@,
        ) && plain_columns(table_of(q, t, x, stages@, stages@.len()).columns) && names_once(
            t.columns,
            x,
        ) && x.index is None,
        t.stored == Map::<Text, Text>::empty(),
        !t.open,
    ensures
        s.is matches Does::Apply(x, stages, _) && gives_back(q, t, s, x, stages@),
{
    // What it says of each column is the lemmas' matter, not this one's.
    hide(agrees);
    if let Does::Apply(x, stages, _) = s.is {
        let of = stages@;
        let n = of.len();
        let empty = sub_table(t, x, Seq::empty());
        let columns = table_of(q, t, x, of, n).columns;
        assert forall|rows: Seq<Record>, i: int, r: Seq<Record>, made: Seq<Record>|
            (t.may)(Ok(rows)) && 0 <= i < rows.len() && #[trigger] expands(q, t, s, rows[i], Ok(r))
                && #[trigger] run(q, t, x, of, n, r)(Ok(made)) implies alike_rows(
            t.stored,
            given_back(t, x, applied_stages(q, sub_table(t, x, r), s, n), rows[i], made),
            made,
        ) by {
            let row = rows[i];
            let start = sub_table(t, x, r);
            assert(start == super::applied_rows::said_of(empty, exactly(Ok(r))));
            lemma_same_shape_after(q, empty, start, of, n);
            lemma_stages_within(q, empty, of, 0, n);
            lemma_expanded(q, t, s, x, row, r, columns);
            assert forall|k: int|
                0 <= k < n && (
                #[trigger] of[k]).is is Extend implies !super::meaning::tables::named::gives_many(
                of[k],
            ) && !super::meaning::tables::named::refuses_items(
                after_stages(q, start, of, k as nat).columns,
                of[k],
            ) by {
                reveal(plain_stages);
                assert(super::applied_rows::is_plain(table_of(q, t, x, of, k as nat), of[k]));
                lemma_same_shape_after(q, empty, start, of, k as nat);
            }
            lemma_stages_agree(q, start, of, n, Ok(made), row, columns);
            assert(all_agree(row, made, columns));
            assert forall|k: int| 0 <= k < n implies !((#[trigger] of[k]).is is Sort) by {
                assert(is_added(of[k]));
            }
            lemma_applied_stages(q, start, s, n);
            let made_of = applied_stages(q, start, s, n);
            assert(made_of.columns == columns);
            assert forall|key: Text| #[trigger] list_key(t, x)(key) implies has_column(
                columns,
                key,
            ) by {
                let k = choose|k: int|
                    0 <= k < x.lists@.len() && (list_name(
                        t,
                        (#[trigger] x.lists@[k]).0,
                    ) matches Some(name) && kept_as(t.stored, name) == key);
                let name = list_name(t, x.lists@[k].0)->Some_0;
                let listed = listed_columns(t, x, x.lists@.len());
                if let Some(index) = x.index {
                    lemma_set_within(listed, index@, Type::Long);
                }
                assert(within(listed, columns));
                lemma_listed(t, x, row, Seq::empty(), 0, x.lists@.len(), columns);
                assert(has_column(columns, name));
                let c = choose|c: int| 0 <= c < columns.len() && (#[trigger] columns[c]).0 == name;
                assert(kept_as(Map::empty(), columns[c].0) == name);
            }
            let out = given_back(t, x, made_of, row, made);
            assert forall|j: int| 0 <= j < made.len() implies alike(
                t.stored,
                #[trigger] out[j],
                made[j],
            ) by {
                assert(agrees(row, made[j], columns));
                lemma_merged(t, x, made_of, row, made[j]);
            }
        }
        reveal(gives_back);
    }
}

} // verus!
