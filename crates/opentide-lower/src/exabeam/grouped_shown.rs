//! What a row of the result of a `GROUP-BY` shows of its group, and what `ORDER-BY`
//! sorts it by, as `results` has them.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::Selected;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, as_map};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, decimal};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, column, in_order, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::Holds;
#[cfg(verus_keep_ghost)]
use super::given::row_alone;
#[cfg(verus_keep_ghost)]
use super::grouped_columns::{
    agg_places, all_keys, counted_name, has_column_name, has_source, is_from, is_listed,
    lemma_own_counted, made_name,
};
#[cfg(verus_keep_ghost)]
use super::grouped_keys::joined;
#[cfg(verus_keep_ghost)]
use super::grouped_made::is_result_row;
#[cfg(verus_keep_ghost)]
use super::grouped_runs::lemma_agg_places;
#[cfg(verus_keep_ghost)]
use super::grouped_told::apart;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Named, lower, starts, value_of};
#[cfg(verus_keep_ghost)]
use super::results::{self};
#[cfg(verus_keep_ghost)]
use super::select_asked_told::lemma_dollar_in_any_case;
#[cfg(verus_keep_ghost)]
use crate::told::applied::lemma_column_there;

verus! {

/// What the key of a group has for a field: the one of its name, or what no page says
/// of a read.
pub open spec fn key_read(e: Env, keys: Seq<Named>, key: Seq<Value>, field: Named) -> Value {
    match field.unsaid {
        Some(id) => one((e.opened)(id).value),
        None => key[choose|j: int| 0 <= j < keys.len() && lower(#[trigger] keys[j].name) == lower(
            field.name,
        )],
    }
}

/// Which of the functions of rows the `c`th column is.
pub open spec fn function_at(columns: Seq<Selected>, c: int) -> int {
    let places = agg_places(columns, columns.len() as int);
    choose|n: int| 0 <= n < places.len() && #[trigger] places[n] == c
}

/// What the `c`th column has in the row of a group.
pub open spec fn shown_of(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    key: Seq<Value>,
    said: Seq<Value>,
    c: int,
) -> Value {
    if columns[c].shows is Aggregate {
        said[function_at(columns, c)]
    } else {
        key_read(e, keys, key, results::read_by(q, columns[c]))
    }
}

/// What the columns have, one for each.
pub open spec fn shown_values(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    key: Seq<Value>,
    said: Seq<Value>,
) -> Seq<Value> {
    Seq::new(columns.len(), |c: int| shown_of(e, q, keys, columns, key, said, c))
}

/// What a search needs of a `SELECT` over a group, for its rows to be those of
/// `results`: the columns that it lists and the names of what it says of functions.
pub open spec fn is_shape(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
) -> bool {
    &&& !results::clash(q, columns)
    &&& forall|c: int|
        0 <= c < columns.len() && !((#[trigger] columns[c]).shows is Aggregate) ==> results::name_of(
            q,
            columns,
            c,
        ) is Some
    &&& !results::has_own_name(q, columns)
    &&& forall|c: int| 0 <= c < columns.len() ==> !((#[trigger] columns[c]).shows is Star)
    &&& apart(keys)
    &&& all_keys(q, keys, columns)
    &&& is_listed(q, keys, columns, columns.len() as int, out)
    &&& counted.len() == agg_places(columns, columns.len() as int).len()
    &&& forall|n: int|
        0 <= n < counted.len() ==> #[trigger] counted[n] == counted_name(
            q,
            keys,
            columns,
            agg_places(columns, columns.len() as int)[n],
        )
}

/// A column that a page names has no name as the module's own, and a function of rows
/// that has it is called so.
pub(super) proof fn lemma_counted_plain(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    c: int,
)
    requires
        !results::has_own_name(q, columns),
        0 <= c < columns.len(),
        results::name_of(q, columns, c) is Some,
    ensures
        results::name_of(q, columns, c) == Some(made_name(q, columns, c)),
        !starts(made_name(q, columns, c), "$"@),
        counted_name(q, keys, columns, c) == made_name(q, columns, c),
{
    if starts(made_name(q, columns, c), "$"@) {
        assert(results::name_of(q, columns, c) matches Some(name) && starts(name, "$"@));
    }
}

/// Names of the module's own for two columns differ in every case.
proof fn lemma_own_apart(a: nat, b: nat, rest: Seq<char>)
    requires
        lower(seq!['$', 'f'] + decimal(a) + rest) == lower(seq!['$', 'f'] + decimal(b) + rest),
    ensures
        a == b,
{
    let (x, y) = (seq!['$', 'f'] + decimal(a) + rest, seq!['$', 'f'] + decimal(b) + rest);
    lemma_decimal(a);
    lemma_decimal(b);
    assert(lower(x).len() == x.len() && lower(y).len() == y.len());
    assert(decimal(a).len() == decimal(b).len());
    assert forall|i: int| 0 <= i < decimal(a).len() implies decimal(a)[i] == decimal(b)[i] by {
        assert(x[i + 2] == decimal(a)[i]);
        assert(y[i + 2] == decimal(b)[i]);
        assert(lower(x)[i + 2] == ascii_lower(x[i + 2]));
        assert(lower(y)[i + 2] == ascii_lower(y[i + 2]));
    }
    assert(decimal(a) =~= decimal(b));
}

/// A column that no page names is called as no other in any case.
proof fn lemma_own_alone(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    a: int,
    b: int,
)
    requires
        !results::has_own_name(q, columns),
        0 <= a < columns.len(),
        0 <= b < columns.len(),
        a != b,
        results::name_of(q, columns, a) is None,
    ensures
        lower(made_name(q, columns, a)) != lower(made_name(q, columns, b)),
        lower(counted_name(q, keys, columns, a)) != lower(counted_name(q, keys, columns, b)),
{
    lemma_own_counted(q, keys, columns, a);
    lemma_own_counted(q, Seq::empty(), columns, a);
    assert(counted_name(q, Seq::empty(), columns, a) == made_name(q, columns, a));
    if results::name_of(q, columns, b) is Some {
        lemma_counted_plain(q, keys, columns, b);
        reveal_strlit("$");
        if lower(made_name(q, columns, a)) == lower(made_name(q, columns, b)) {
            lemma_dollar_in_any_case(made_name(q, columns, a), made_name(q, columns, b));
        }
        if lower(counted_name(q, keys, columns, a)) == lower(counted_name(q, keys, columns, b)) {
            lemma_dollar_in_any_case(
                counted_name(q, keys, columns, a),
                counted_name(q, keys, columns, b),
            );
        }
    } else {
        if lower(made_name(q, columns, a)) == lower(made_name(q, columns, b)) {
            assert(made_name(q, columns, a) =~= seq!['$', 'f'] + decimal(a as nat) + Seq::empty());
            assert(made_name(q, columns, b) =~= seq!['$', 'f'] + decimal(b as nat) + Seq::empty());
            lemma_own_apart(a as nat, b as nat, Seq::empty());
        }
        if lower(counted_name(q, keys, columns, a)) == lower(counted_name(q, keys, columns, b)) {
            lemma_own_counted(q, keys, columns, b);
            lemma_own_counted(q, Seq::empty(), columns, b);
            let rest = if has_column_name(keys) {
                joined(keys, keys.len() as int)
            } else {
                Seq::empty()
            };
            assert(counted_name(q, keys, columns, a) =~= seq!['$', 'f'] + decimal(a as nat) + rest);
            assert(counted_name(q, keys, columns, b) =~= seq!['$', 'f'] + decimal(b as nat) + rest);
            lemma_own_apart(a as nat, b as nat, rest);
        }
    }
}

/// Each column that is no function of rows has a name that a page gives.
pub(super) proof fn lemma_named(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    c: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        0 <= c < columns.len(),
    ensures
        !(columns[c].shows is Aggregate) ==> results::name_of(q, columns, c) == Some(
            made_name(q, columns, c),
        ),
{
}

/// Two columns of one name, in any case, are two of one field.
pub(super) proof fn lemma_one_name(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    a: int,
    b: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        0 <= a < columns.len(),
        0 <= b < columns.len(),
        a != b,
        lower(made_name(q, columns, a)) == lower(made_name(q, columns, b)),
    ensures
        columns[a].shows is Field,
        columns[b].shows is Field,
        lower(results::read_by(q, columns[a]).name) == lower(
            results::read_by(q, columns[b]).name,
        ),
{
    if results::name_of(q, columns, a) is None {
        lemma_own_alone(q, keys, columns, a, b);
    }
    if results::name_of(q, columns, b) is None {
        lemma_own_alone(q, keys, columns, b, a);
    }
    lemma_counted_plain(q, keys, columns, a);
    lemma_counted_plain(q, keys, columns, b);
    let (i, j) = if a < b {
        (a, b)
    } else {
        (b, a)
    };
    assert(results::name_twice(q, columns, i, j));
    assert(results::field_at(q, columns[i]) is Some && results::field_at(q, columns[i])
        == results::field_at(q, columns[j]));
}

/// The names of what the functions say are each once, in any case, and no key and no
/// column that shows a key has one of them.
pub(super) proof fn lemma_counted_apart(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
)
    requires
        is_shape(q, keys, columns, out, counted),
    ensures
        forall|a: int, b: int|
            0 <= a < b < counted.len() ==> lower(#[trigger] counted[a]) != lower(
                #[trigger] counted[b],
            ),
        forall|e: int, n: int|
            0 <= e < out.len() && 0 <= n < counted.len() ==> lower((#[trigger] out[e]).0) != lower(
                #[trigger] counted[n],
            ),
{
    assert forall|a: int, b: int| 0 <= a < b < counted.len() implies lower(#[trigger] counted[a])
        != lower(#[trigger] counted[b]) by {
        lemma_two_counted(q, keys, columns, out, counted, a, b);
    }
    assert forall|e: int, n: int| 0 <= e < out.len() && 0 <= n < counted.len() implies lower(
        (#[trigger] out[e]).0,
    ) != lower(#[trigger] counted[n]) by {
        lemma_shown_counted(q, keys, columns, out, counted, e, n);
    }
}

/// Two functions of rows are called differently in every case.
proof fn lemma_two_counted(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    a: int,
    b: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        0 <= a < b < counted.len(),
    ensures
        lower(counted[a]) != lower(counted[b]),
{
    let places = agg_places(columns, columns.len() as int);
    lemma_agg_places(columns, columns.len() as int);
    lemma_agg_places_rise(columns, columns.len() as int, a, b);
    let (i, j) = (places[a], places[b]);
    assert(counted[a] == counted_name(q, keys, columns, i));
    assert(counted[b] == counted_name(q, keys, columns, j));
    if results::name_of(q, columns, i) is None {
        lemma_own_alone(q, keys, columns, i, j);
    } else if results::name_of(q, columns, j) is None {
        lemma_own_alone(q, keys, columns, j, i);
    } else {
        lemma_counted_plain(q, keys, columns, i);
        lemma_counted_plain(q, keys, columns, j);
        if lower(counted[a]) == lower(counted[b]) {
            lemma_one_name(q, keys, columns, out, counted, i, j);
        }
    }
}

/// A column that shows a key is called differently from every function of rows.
proof fn lemma_shown_counted(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    e: int,
    n: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        0 <= e < out.len(),
        0 <= n < counted.len(),
    ensures
        lower(out[e].0) != lower(counted[n]),
{
    let places = agg_places(columns, columns.len() as int);
    lemma_agg_places(columns, columns.len() as int);
    assert(has_source(q, keys, columns, columns.len() as int, out[e].0, out[e].1));
    let c = choose|c: int|
        c < columns.len() && #[trigger] is_from(q, keys, columns, c, out[e].0, out[e].1);
    let j = places[n];
    assert(counted[n] == counted_name(q, keys, columns, j));
    lemma_counted_plain(q, keys, columns, c);
    if results::name_of(q, columns, j) is None {
        lemma_own_alone(q, keys, columns, j, c);
        lemma_own_counted(q, keys, columns, j);
        if lower(out[e].0) == lower(counted[n]) {
            reveal_strlit("$");
            lemma_dollar_in_any_case(counted[n], out[e].0);
        }
    } else {
        lemma_counted_plain(q, keys, columns, j);
        if lower(out[e].0) == lower(counted[n]) {
            lemma_one_name(q, keys, columns, out, counted, c, j);
        }
    }
}

/// The places of the functions of rows go up.
pub(super) proof fn lemma_agg_places_rise(columns: Seq<Selected>, m: int, a: int, b: int)
    requires
        0 <= m <= columns.len(),
        0 <= a < b < agg_places(columns, m).len(),
    ensures
        agg_places(columns, m)[a] < agg_places(columns, m)[b],
    decreases m,
{
    if m > 0 {
        let before = agg_places(columns, m - 1);
        lemma_agg_places(columns, m - 1);
        if b < before.len() {
            lemma_agg_places_rise(columns, m - 1, a, b);
        }
    }
}

/// The `n`th function of rows shows what it says, under its name.
pub(super) proof fn lemma_function_column(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    said: Seq<Value>,
    n: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        0 <= n < counted.len(),
    ensures
        ({
            let c = agg_places(columns, columns.len() as int)[n];
            &&& 0 <= c < columns.len()
            &&& columns[c].shows is Aggregate
            &&& results::name_of(q, columns, c) is Some ==> results::name_of(q, columns, c) == Some(
                counted[n],
            )
            &&& results::name_of(q, columns, c) is None ==> results::hidden(counted[n])
            &&& shown_of(e, q, keys, columns, key, said, c) == said[n]
        }),
{
    let places = agg_places(columns, columns.len() as int);
    lemma_agg_places(columns, columns.len() as int);
    let c = places[n];
    assert(counted[n] == counted_name(q, keys, columns, c));
    if results::name_of(q, columns, c) is Some {
        lemma_counted_plain(q, keys, columns, c);
    } else {
        lemma_own_counted(q, keys, columns, c);
    }
    assert(places[n] == c);
    let m = function_at(columns, c);
    assert(0 <= m < places.len() && places[m] == c);
    if m < n {
        lemma_agg_places_rise(columns, columns.len() as int, m, n);
    }
    if n < m {
        lemma_agg_places_rise(columns, columns.len() as int, n, m);
    }
}

/// A column that shows a key has, in the row of the result, what `results` shows.
pub(super) proof fn lemma_key_column(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    said: Seq<Value>,
    grouped: Record,
    after: Record,
    i: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        is_result_row(e, out, counted, said, grouped, after),
        holds_key(keys, key, grouped),
        0 <= i < out.len(),
    ensures
        forall|c: int| #[trigger]
            is_from(q, keys, columns, c, out[i].0, out[i].1) ==> one(as_map(after)[out[i].0])
                == shown_of(e, q, keys, columns, key, said, c),
{
    assert forall|c: int| #[trigger]
        is_from(q, keys, columns, c, out[i].0, out[i].1) implies one(as_map(after)[out[i].0])
        == shown_of(e, q, keys, columns, key, said, c) by {
        let read = results::read_by(q, columns[c]);
        let from = out[i].1;
        assert(as_map(after).contains_key(out[i].0));
        assert(one(as_map(after)[out[i].0]) == value_of(row_alone(e, grouped), from));
        if read.unsaid is None {
            let j = choose|j: int|
                0 <= j < keys.len() && lower((#[trigger] keys[j]).name) == lower(read.name) && from
                    == (Named { name: keys[j].name, holds: read.holds, unsaid: None, other: None });
            lemma_key_value(e, keys, key, grouped, read, j);
            assert(from == read_as(keys[j].name, read.holds));
        }
    }
}

/// Whether the row of a group has, under the name of each key, its value.
pub open spec fn holds_key(keys: Seq<Named>, key: Seq<Value>, grouped: Record) -> bool {
    &&& in_order(grouped)
    &&& key.len() == keys.len()
    &&& forall|j: int|
        0 <= j < keys.len() ==> as_map(grouped).contains_key((#[trigger] keys[j]).name) && as_map(
            grouped,
        )[keys[j].name] == key[j]
    &&& forall|j: int| 0 <= j < key.len() ==> one(#[trigger] key[j]) == key[j]
}

/// A read of a column under a name.
pub open spec fn read_as(name: Seq<char>, holds: Holds) -> Named {
    Named { name, holds, unsaid: None, other: None }
}

/// The row of a group has the value of the key of each name.
pub(super) proof fn lemma_key_value(
    e: Env,
    keys: Seq<Named>,
    key: Seq<Value>,
    grouped: Record,
    field: Named,
    j: int,
)
    requires
        apart(keys),
        holds_key(keys, key, grouped),
        0 <= j < keys.len(),
        lower(keys[j].name) == lower(field.name),
        field.unsaid is None,
    ensures
        key_read(e, keys, key, field) == key[j],
        forall|holds: Holds|
            value_of(row_alone(e, grouped), #[trigger] read_as(keys[j].name, holds)) == key[j],
{
    let m = choose|m: int| 0 <= m < keys.len() && lower(#[trigger] keys[m].name) == lower(
        field.name,
    );
    if m < j {
        assert(lower(keys[m].name) != lower(keys[j].name));
    }
    if j < m {
        assert(lower(keys[j].name) != lower(keys[m].name));
    }
    assert(as_map(grouped).contains_key(keys[j].name));
    lemma_column_there(grouped, keys[j].name);
}

/// The column of the result that has a name is the first of it, and the row has its
/// value there.
pub(super) proof fn lemma_shown_column(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    said: Seq<Value>,
    grouped: Record,
    after: Record,
    c: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        is_result_row(e, out, counted, said, grouped, after),
        holds_key(keys, key, grouped),
        forall|n: int| 0 <= n < said.len() ==> one(#[trigger] said[n]) == said[n],
        said.len() == counted.len(),
        0 <= c < columns.len(),
        !results::is_again(results::names_of(q, columns), c),
        results::name_of(q, columns, c) is Some,
    ensures
        ({
            let name = made_name(q, columns, c);
            &&& results::name_of(q, columns, c) == Some(name)
            &&& results::has(after, name, shown_of(e, q, keys, columns, key, said, c))
        }),
{
    let places = agg_places(columns, columns.len() as int);
    let name = made_name(q, columns, c);
    lemma_counted_plain(q, keys, columns, c);
    lemma_agg_places(columns, columns.len() as int);
    if columns[c].shows is Aggregate {
        let n = choose|n: int| 0 <= n < places.len() && #[trigger] places[n] == c;
        lemma_function_column(e, q, keys, columns, out, counted, key, said, n);
        assert(counted[n] == name);
        assert(as_map(after).contains_key(counted[n]));
        lemma_column_there(after, name);
        assert(one(said[n]) == said[n]);
    } else {
        let i = choose|i: int|
            0 <= i < out.len() && lower((#[trigger] out[i]).0) == lower(made_name(q, columns, c));
        assert(has_source(q, keys, columns, columns.len() as int, out[i].0, out[i].1));
        let first = choose|first: int|
            first < columns.len() && #[trigger] is_from(q, keys, columns, first, out[i].0, out[i].1);
        if first < c {
            lemma_named(q, keys, columns, out, counted, first);
            let names = results::names_of(q, columns);
            assert(names[first] == Some(made_name(q, columns, first)));
            assert(names[c] == Some(name));
            assert(results::is_again(names, c));
        }
        if c < first {
            assert(!(columns[c].shows is Aggregate));
            assert(lower(made_name(q, columns, c)) != lower(out[i].0));
        }
        lemma_key_column(e, q, keys, columns, out, counted, key, said, grouped, after, i);
        assert(as_map(after).contains_key(out[i].0));
        lemma_column_there(after, name);
    }
}

/// The row of the result has the columns that `results` says, and no others.
pub(super) proof fn lemma_has_only(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    said: Seq<Value>,
    grouped: Record,
    after: Record,
)
    requires
        is_shape(q, keys, columns, out, counted),
        is_result_row(e, out, counted, said, grouped, after),
        holds_key(keys, key, grouped),
        forall|n: int| 0 <= n < said.len() ==> one(#[trigger] said[n]) == said[n],
        said.len() == counted.len(),
    ensures
        results::has_only(
            after,
            results::names_of(q, columns),
            shown_values(e, q, keys, columns, key, said),
        ),
{
    let names = results::names_of(q, columns);
    let values = shown_values(e, q, keys, columns, key, said);
    assert forall|i: int|
        0 <= i < names.len() && !results::is_again(names, i) implies ((#[trigger] names[i]) matches Some(
        name,
    ) ==> results::has(after, name, values[i])) by {
        assert(names[i] == results::name_of(q, columns, i));
        if names[i] is Some {
            lemma_shown_column(e, q, keys, columns, out, counted, key, said, grouped, after, i);
        }
    }
    assert forall|name: Seq<char>| #[trigger] as_map(after).contains_key(name) implies results::hidden(
        name,
    ) || results::is_before(name) || results::is_named(names, name) by {
        if !results::hidden(name) {
            if super::grouped_made::out_named(out, name) {
                let i = choose|i: int| 0 <= i < out.len() && (#[trigger] out[i]).0 == name;
                lemma_out_is_named(q, keys, columns, out, counted, i);
            } else {
                assert(counted.contains(name));
                let n = choose|n: int| 0 <= n < counted.len() && counted[n] == name;
                lemma_counted_is_named(e, q, keys, columns, out, counted, key, said, n);
            }
        }
    }
}

/// The first column of a name that shows a key has it in the result.
proof fn lemma_out_is_named(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    i: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        0 <= i < out.len(),
    ensures
        results::is_named(results::names_of(q, columns), out[i].0),
{
    let names = results::names_of(q, columns);
    let name = out[i].0;
    assert(has_source(q, keys, columns, columns.len() as int, out[i].0, out[i].1));
    let c = choose|c: int|
        c < columns.len() && #[trigger] is_from(q, keys, columns, c, out[i].0, out[i].1);
    lemma_named(q, keys, columns, out, counted, c);
    assert(names[c] == Some(name));
    if results::is_again(names, c) {
        let j = choose|j: int|
            0 <= j < c && ((#[trigger] names[j]) matches Some(a) && names[c] matches Some(b)
                && lower(a) == lower(b));
        assert(names[j] == results::name_of(q, columns, j));
        lemma_counted_plain(q, keys, columns, j);
        lemma_one_name(q, keys, columns, out, counted, j, c);
        assert(!(columns[j].shows is Aggregate));
        assert(lower(made_name(q, columns, j)) != lower(name));
    }
    assert(names[c] == Some(name) && !results::is_again(names, c));
}

/// A function of rows has its name in the result, or one that no query can say.
proof fn lemma_counted_is_named(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    said: Seq<Value>,
    n: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        0 <= n < counted.len(),
    ensures
        results::hidden(counted[n]) || results::is_named(results::names_of(q, columns), counted[n]),
{
    let names = results::names_of(q, columns);
    let places = agg_places(columns, columns.len() as int);
    lemma_function_column(e, q, keys, columns, out, counted, key, said, n);
    let c = places[n];
    assert(names[c] == results::name_of(q, columns, c));
    if names[c] is Some {
        if results::is_again(names, c) {
            let j = choose|j: int|
                0 <= j < c && ((#[trigger] names[j]) matches Some(a) && names[c] matches Some(b)
                    && lower(a) == lower(b));
            assert(names[j] == results::name_of(q, columns, j));
            lemma_counted_plain(q, keys, columns, j);
            lemma_counted_plain(q, keys, columns, c);
            lemma_one_name(q, keys, columns, out, counted, j, c);
        }
        assert(names[c] == Some(counted[n]) && !results::is_again(names, c));
    }
}

/// A function of rows that no page names has its value in a column that no query can
/// name.
pub(super) proof fn lemma_has_nameless(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    said: Seq<Value>,
    grouped: Record,
    after: Record,
)
    requires
        is_shape(q, keys, columns, out, counted),
        is_result_row(e, out, counted, said, grouped, after),
        forall|n: int| 0 <= n < said.len() ==> one(#[trigger] said[n]) == said[n],
        said.len() == counted.len(),
    ensures
        results::has_nameless(
            after,
            columns,
            results::names_of(q, columns),
            shown_values(e, q, keys, columns, key, said),
        ),
{
    let names = results::names_of(q, columns);
    let values = shown_values(e, q, keys, columns, key, said);
    let places = agg_places(columns, columns.len() as int);
    lemma_agg_places(columns, columns.len() as int);
    assert forall|i: int|
        0 <= i < columns.len() && results::is_made(#[trigger] columns[i]) && names[i] is None
            implies exists|name: Seq<char>| #[trigger]
        results::hidden(name) && results::has(after, name, values[i]) by {
        assert(names[i] == results::name_of(q, columns, i));
        assert(columns[i].shows is Aggregate);
        let n = choose|n: int| 0 <= n < places.len() && #[trigger] places[n] == i;
        lemma_function_column(e, q, keys, columns, out, counted, key, said, n);
        assert(as_map(after).contains_key(counted[n]));
        lemma_column_there(after, counted[n]);
        assert(one(said[n]) == said[n]);
        assert(values[i] == said[n]);
        assert(results::hidden(counted[n]) && results::has(after, counted[n], values[i]));
    }
}

} // verus!
