//! A `GROUP-BY` or `DISTINCT` as one step of a search: the rows that the `group` of
//! the lowering and the `map` over it give are those that `results` selects.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::{Selected, Shows, Statement};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Table, as_map};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::given::{given, lemma_same_names, place_of, row_alone, rows_of};
#[cfg(verus_keep_ghost)]
use super::grouped_columns::{
    agg_places, all_keys, are_counted, counted_name, has_source, is_from, is_listed,
    lemma_own_counted, listed_names, made_name,
};
#[cfg(verus_keep_ghost)]
use super::grouped_keys::{
    any_names, group_names, lemma_any_places, lemma_columns_apart, lemma_group_names, shown_anys,
    shown_places, shows,
};
#[cfg(verus_keep_ghost)]
use super::grouped_made::{are_plain, is_result_row, sort_name};
#[cfg(verus_keep_ghost)]
use super::grouped_runs::{
    are_aggregates, has_group, is_run, is_run_of, lemma_agg_places, lemma_group_row, names_in,
};
#[cfg(verus_keep_ghost)]
use super::grouped_shown::{
    holds_key, is_shape, lemma_counted_apart, lemma_counted_plain, lemma_one_name,
};
#[cfg(verus_keep_ghost)]
use super::grouped_sorted::{holds_sorted, is_sorter, lemma_made_of_group};
#[cfg(verus_keep_ghost)]
use super::grouped_told::{apart, reads_fields};
#[cfg(verus_keep_ghost)]
use super::grouped_whole::*;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Named, field_of, lower, starts, value_of};
#[cfg(verus_keep_ghost)]
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting, asked_names};
#[cfg(verus_keep_ghost)]
use super::select::{Listed, none_beside, projected};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::told::applied::lemma_column_there;

verus! {

// ---- The fields that rows are put together by
/// The fields each once are among those given, and have the name of every one.
pub proof fn lemma_each_once(of: Seq<Named>)
    ensures
        forall|j: int|
            0 <= j < results::each_once(of).len() ==> of.contains(
                #[trigger] results::each_once(of)[j],
            ),
        forall|m: int|
            0 <= m < of.len() ==> results::is_among(results::each_once(of), #[trigger] of[m]),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_last();
        lemma_each_once(rest);
        let before = results::each_once(rest);
        let now = results::each_once(of);
        assert forall|j: int| 0 <= j < now.len() implies of.contains(#[trigger] now[j]) by {
            if j < before.len() {
                assert(now[j] == before[j]);
                assert(rest.contains(before[j]));
                let m = choose|m: int| 0 <= m < rest.len() && rest[m] == before[j];
                assert(of[m] == now[j]);
            } else {
                assert(of[of.len() - 1] == now[j]);
            }
        }
        assert forall|m: int| 0 <= m < of.len() implies results::is_among(
            now,
            #[trigger] of[m],
        ) by {
            if m < rest.len() {
                assert(of[m] == rest[m]);
                assert(results::is_among(before, rest[m]));
                let j = choose|j: int|
                    0 <= j < before.len() && lower((#[trigger] before[j]).name) == lower(
                        rest[m].name,
                    );
                assert(now[j] == before[j]);
            } else if results::is_among(before, of.last()) {
                let j = choose|j: int|
                    0 <= j < before.len() && lower((#[trigger] before[j]).name) == lower(
                        of.last().name,
                    );
                assert(now[j] == before[j]);
            } else {
                assert(now[before.len() as int] == of[m]);
            }
        }
    }
}

/// Where each column but a function of rows has a name, what the group and the columns
/// of its result are is all that the rows need.
pub(super) proof fn lemma_shape(
    q: Asked,
    of: Statement,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    aggs: Seq<formal::Json>,
)
    requires
        results::listed_columns(of) == Some(columns),
        !results::clash(q, columns),
        !results::has_own_name(q, columns),
        results::groups(of) ==> results::groups_plainly(q, of, columns),
        !results::groups(of) ==> !results::shows_all(columns),
        apart(keys),
        results::groups(of) || reads_fields(columns),
        results::groups(of) || reads_fields(columns) ==> keys == results::keys_of(q, of, columns),
        are_aggregates(q, keys, columns, counted, aggs),
        all_keys(q, keys, columns) ==> is_listed(q, keys, columns, columns.len() as int, out),
    ensures
        is_shape(q, keys, columns, out, counted),
        keys == results::keys_of(q, of, columns),
        are_plain(out),
        are_counted(counted),
        forall|j: int, n: int|
            0 <= j < keys.len() && 0 <= n < counted.len() ==> lower((#[trigger] keys[j]).name)
                != lower(#[trigger] counted[n]),
{
    let places = agg_places(columns, columns.len() as int);
    lemma_agg_places(columns, columns.len() as int);
    assert forall|c: int| 0 <= c < columns.len() implies !((#[trigger] columns[c]).shows is Star)
        && (!(columns[c].shows is Aggregate) ==> results::name_of(q, columns, c) is Some && (
    columns[c].shows is Field || columns[c].alias is Some)) by {
        if results::groups(of) {
            assert(!(columns[c].shows is Star));
        }
    }
    if !results::groups(of) {
        assert(reads_fields(columns));
    }
    let fields = results::group_fields(of);
    let read = if results::groups(of) {
        fields.map_values(|field: String| field_of(q, field@))
    } else {
        columns.map_values(|column: Selected| results::read_by(q, column))
    };
    assert(keys == results::each_once(read));
    lemma_each_once(read);
    assert forall|c: int|
        0 <= c < columns.len() && !((#[trigger] columns[c]).shows is Aggregate) implies (
    columns[c].shows is Field || !(columns[c].shows is Star) && columns[c].alias is Some)
        && results::is_among(keys, results::read_by(q, columns[c])) by {
        let by = results::read_by(q, columns[c]);
        assert(!(columns[c].shows is Star));
        if results::groups(of) {
            assert(match columns[c].shows {
                Shows::Star => false,
                Shows::Field(written) => results::is_key(q, fields, field_of(q, written@)),
                Shows::Extract(..) => columns[c].alias matches Some(alias) && results::is_key(
                    q,
                    fields,
                    field_of(q, alias@),
                ),
                Shows::Aggregate(..) => true,
            });
            assert(results::is_key(q, fields, by));
            let j = choose|j: int|
                0 <= j < fields.len() && lower(#[trigger] field_of(q, fields[j]@).name) == lower(
                    by.name,
                );
            assert(read[j] == field_of(q, fields[j]@));
            assert(results::is_among(keys, read[j]));
        } else {
            assert(read[c] == by);
            assert(results::is_among(keys, read[c]));
        }
    }
    assert(all_keys(q, keys, columns));
    assert forall|n: int| 0 <= n < counted.len() implies #[trigger] counted[n] == counted_name(
        q,
        keys,
        columns,
        places[n],
    ) by {}
    assert forall|n: int|
        0 <= n < counted.len() && starts(#[trigger] counted[n], "$"@) implies starts(
        counted[n],
        "$f"@,
    ) by {
        let c = places[n];
        assert(counted[n] == counted_name(q, keys, columns, c));
        if results::name_of(q, columns, c) is Some {
            lemma_counted_plain(q, keys, columns, c);
        } else {
            lemma_own_counted(q, keys, columns, c);
        }
    }
    assert forall|e: int| 0 <= e < out.len() implies !starts((#[trigger] out[e]).0, "$"@) by {
        assert(has_source(q, keys, columns, columns.len() as int, out[e].0, out[e].1));
        let c = choose|c: int|
            c < columns.len() && #[trigger] is_from(q, keys, columns, c, out[e].0, out[e].1);
        lemma_counted_plain(q, keys, columns, c);
    }
    assert forall|j: int, n: int| 0 <= j < keys.len() && 0 <= n < counted.len() implies lower(
        (#[trigger] keys[j]).name,
    ) != lower(#[trigger] counted[n]) by {
        let c = places[n];
        assert(columns[c].shows is Aggregate);
        assert(results::groups(of));
        assert(counted[n] == counted_name(q, keys, columns, c));
        if results::name_of(q, columns, c) is Some {
            lemma_counted_plain(q, keys, columns, c);
            lemma_key_no_function(q, of, columns, keys, c, j);
        } else {
            lemma_own_counted(q, keys, columns, c);
        }
    }
}

/// A function of rows that has a name is called as no field that is grouped by.
proof fn lemma_key_no_function(
    q: Asked,
    of: Statement,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    c: int,
    j: int,
)
    requires
        results::groups(of),
        results::groups_plainly(q, of, columns),
        keys == results::keys_of(q, of, columns),
        0 <= c < columns.len(),
        columns[c].shows is Aggregate,
        results::name_of(q, columns, c) is Some,
        0 <= j < keys.len(),
    ensures
        lower(keys[j].name) != lower(results::name_of(q, columns, c)->0),
{
    let fields = results::group_fields(of);
    let read = fields.map_values(|field: String| field_of(q, field@));
    assert(keys == results::each_once(read));
    lemma_each_once(read);
    assert(read.contains(keys[j]));
    let m = choose|m: int| 0 <= m < read.len() && read[m] == keys[j];
    assert(match columns[c].shows {
        Shows::Aggregate(..) => results::name_of(q, columns, c) matches Some(name) ==> !exists|
            j: int,
        |
            0 <= j < fields.len() && lower((#[trigger] field_of(q, fields[j]@)).name) == lower(
                name,
            ),
        _ => true,
    });
    assert(field_of(q, fields[m]@) == keys[j]);
}

/// Whether a column of the result shows the key of each name.
pub(super) proof fn lemma_keys_shown(
    of: Lower<'_, '_>,
    q: Asked,
    statement: Statement,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    out: Seq<Listed>,
    counted: Seq<Seq<char>>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Seq<String>,
)
    requires
        statement.group is None,
        results::listed_columns(statement) == Some(columns),
        keys == results::keys_of(q, statement, columns),
        is_shape(q, keys, columns, listed_names(out), counted),
        projected(of, out, none_beside(out.len()), out.len() as int, Seq::empty(), wants, keep),
    ensures
        forall|j: int|
            0 <= j < keys.len() ==> super::grouped_made::out_named(
                listed_names(out),
                (#[trigger] keys[j]).name,
            ),
{
    let named = listed_names(out);
    assert forall|j: int| 0 <= j < keys.len() implies super::grouped_made::out_named(
        named,
        (#[trigger] keys[j]).name,
    ) by {
        if results::groups(statement) {
            assert(results::group_fields(statement).map_values(|field: String| field_of(q, field@))
                =~= Seq::<Named>::empty());
            assert(keys =~= Seq::<Named>::empty());
        } else {
            lemma_key_shown(of, q, statement, columns, keys, out, counted, wants, keep, j);
        }
    }
}

/// Without a function of rows, the key of this name is shown by a column.
pub(super) proof fn lemma_key_shown(
    of: Lower<'_, '_>,
    q: Asked,
    statement: Statement,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    out: Seq<Listed>,
    counted: Seq<Seq<char>>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Seq<String>,
    j: int,
)
    requires
        statement.group is None,
        !results::groups(statement),
        0 <= j < keys.len(),
        results::listed_columns(statement) == Some(columns),
        keys == results::keys_of(q, statement, columns),
        is_shape(q, keys, columns, listed_names(out), counted),
        projected(of, out, none_beside(out.len()), out.len() as int, Seq::empty(), wants, keep),
    ensures
        super::grouped_made::out_named(listed_names(out), keys[j].name),
{
    let named = listed_names(out);
    let read = columns.map_values(|column: Selected| results::read_by(q, column));
    lemma_each_once(read);
    assert(read.contains(keys[j]));
    let c = choose|c: int| 0 <= c < read.len() && read[c] == keys[j];
    assert(!(columns[c].shows is Aggregate)) by {
        let select = statement.select->0;
        assert(columns == select.columns@);
        if columns[c].shows is Aggregate {
            assert(select.columns@[c].shows is Aggregate);
        }
    }
    lemma_key_read(of, q, statement, columns, keys, out, counted, wants, keep, j, c);
}

/// The key that a column of this place reads is shown by a column of the result.
pub(super) proof fn lemma_key_read(
    of: Lower<'_, '_>,
    q: Asked,
    statement: Statement,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    out: Seq<Listed>,
    counted: Seq<Seq<char>>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Seq<String>,
    j: int,
    c: int,
)
    requires
        statement.group is None,
        !results::groups(statement),
        0 <= j < keys.len(),
        0 <= c < columns.len(),
        !(columns[c].shows is Aggregate),
        results::read_by(q, columns[c]) == keys[j],
        results::listed_columns(statement) == Some(columns),
        keys == results::keys_of(q, statement, columns),
        is_shape(q, keys, columns, listed_names(out), counted),
        projected(of, out, none_beside(out.len()), out.len() as int, Seq::empty(), wants, keep),
    ensures
        super::grouped_made::out_named(listed_names(out), keys[j].name),
{
    let named = listed_names(out);
    let e = choose|e: int|
        0 <= e < named.len() && lower((#[trigger] named[e]).0) == lower(made_name(q, columns, c));
    assert(has_source(q, keys, columns, columns.len() as int, named[e].0, named[e].1));
    let first = choose|first: int|
        first < columns.len() && #[trigger] is_from(
            q,
            keys,
            columns,
            first,
            named[e].0,
            named[e].1,
        );
    assert(keeps_entry(of, out, e));
    let by = results::read_by(q, columns[first]);
    assert(named[e].1 == out[e].from.means());
    assert(by.unsaid is None);
    let other = choose|other: int|
        0 <= other < keys.len() && lower((#[trigger] keys[other]).name) == lower(by.name)
            && named[e].1 == (Named {
            name: keys[other].name,
            holds: by.holds,
            unsaid: None,
            other: None,
        });
    if first != c {
        lemma_one_name(q, keys, columns, named, counted, first, c);
    }
    if other < j {
        assert(lower(keys[other].name) != lower(keys[j].name));
    }
    if j < other {
        assert(lower(keys[j].name) != lower(keys[other].name));
    }
    assert(named[e].0 == keys[j].name);
}

/// Whether the column of the result at this place is one of the group's rows as it is.
pub(super) open spec fn keeps_entry(of: Lower<'_, '_>, out: Seq<Listed>, e: int) -> bool {
    super::select::keeps(of, out[e], false)
}

/// Where nothing is set, each column of the result is one of the group's as it is.
pub(super) proof fn lemma_all_kept(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Seq<String>,
)
    requires
        projected(of, out, none_beside(out.len()), out.len() as int, Seq::empty(), wants, keep),
    ensures
        forall|e: int| 0 <= e < out.len() ==> #[trigger] keeps_entry(of, out, e),
{
    assert forall|e: int| 0 <= e < out.len() implies #[trigger] keeps_entry(of, out, e) by {
        let beside = none_beside(out.len());
        assert(super::select::keeps(of, out[e], beside[e]));
    }
}

/// A column of the result that reads no open value reads a key, which the row of the
/// group has.
pub(super) proof fn lemma_from_key(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    grouped: Record,
    e: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        holds_key(keys, key, grouped),
        0 <= e < out.len(),
        out[e].1.unsaid is None,
    ensures
        as_map(grouped).contains_key(out[e].1.name),
        out[e].1.other is None,
        exists|j: int| 0 <= j < keys.len() && (#[trigger] keys[j]).name == out[e].1.name,
{
    assert(has_source(q, keys, columns, columns.len() as int, out[e].0, out[e].1));
    let c = choose|c: int|
        c < columns.len() && #[trigger] is_from(q, keys, columns, c, out[e].0, out[e].1);
    let by = results::read_by(q, columns[c]);
    let j = choose|j: int|
        0 <= j < keys.len() && lower((#[trigger] keys[j]).name) == lower(by.name) && out[e].1 == (
        Named { name: keys[j].name, holds: by.holds, unsaid: None, other: None });
    assert(as_map(grouped).contains_key(keys[j].name));
}

/// Where nothing is set over the group, its row is the row of the result.
pub(super) proof fn lemma_plain_row(
    of: Lower<'_, '_>,
    e: Env,
    q: Asked,
    statement: Statement,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    out: Seq<Listed>,
    counted: Seq<Seq<char>>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Seq<String>,
    key: Seq<Value>,
    said: Seq<Value>,
    grouped: Record,
)
    requires
        statement.group is None,
        results::listed_columns(statement) == Some(columns),
        keys == results::keys_of(q, statement, columns),
        is_shape(q, keys, columns, listed_names(out), counted),
        projected(of, out, none_beside(out.len()), out.len() as int, Seq::empty(), wants, keep),
        holds_key(keys, key, grouped),
        said.len() == counted.len(),
        forall|n: int|
            0 <= n < counted.len() ==> as_map(grouped).contains_key(#[trigger] counted[n])
                && as_map(grouped)[counted[n]] == said[n],
        forall|name: Seq<char>| #[trigger]
            as_map(grouped).contains_key(name) ==> names_in(keys).contains(name)
                || counted.contains(name) || results::hidden(name),
    ensures
        is_result_row(e, listed_names(out), counted, said, grouped, grouped),
{
    hide(is_shape);
    hide(projected);
    hide(results::keys_of);
    let named = listed_names(out);
    lemma_keys_shown(of, q, statement, columns, keys, out, counted, wants, keep);
    lemma_all_kept(of, out, wants, keep);
    assert forall|i: int| 0 <= i < named.len() implies as_map(grouped).contains_key(
        (#[trigger] named[i]).0,
    ) && one(as_map(grouped)[named[i].0]) == value_of(row_alone(e, grouped), named[i].1) by {
        assert(keeps_entry(of, out, i));
        assert(named[i] == (out[i].name@, out[i].from.means()));
        lemma_from_key(q, keys, columns, named, counted, key, grouped, i);
        lemma_column_there(grouped, named[i].1.name);
    }
    assert forall|name: Seq<char>| #[trigger]
        as_map(grouped).contains_key(name) implies results::hidden(name)
        || super::grouped_made::out_named(named, name) || counted.contains(name) by {
        if names_in(keys).contains(name) {
            let j = choose|j: int| 0 <= j < names_in(keys).len() && names_in(keys)[j] == name;
            assert(keys[j].name == name);
        }
    }
}

/// The row of each group has what the group shows of each key and what each function
/// says, and no more that is not hidden.
pub(super) proof fn lemma_rows_of_groups(
    s: Setting,
    k: Known,
    once: bool,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    before: Seq<Row>,
    groups: Seq<opentide_semantics::keys::Group>,
    said: Seq<Seq<Value>>,
    shown: Seq<Seq<Value>>,
    grows: Table,
    g: int,
)
    requires
        is_shape(asked_names(k), keys, columns, out, counted),
        forall|j: int, n: int|
            0 <= j < keys.len() && 0 <= n < counted.len() ==> lower((#[trigger] keys[j]).name)
                != lower(#[trigger] counted[n]),
        are_counted(counted),
        is_run(s, k, once, columns, keys, counted, before, groups, said, shown, grows),
        0 <= g < groups.len(),
    ensures
        holds_key(keys, shown[g], grows[g].row),
        said[g].len() == counted.len(),
        forall|n: int|
            0 <= n < counted.len() ==> as_map(grows[g].row).contains_key(#[trigger] counted[n])
                && as_map(grows[g].row)[counted[n]] == said[g][n],
        forall|name: Seq<char>| #[trigger]
            as_map(grows[g].row).contains_key(name) ==> names_in(keys).contains(name)
                || counted.contains(name) || results::hidden(name),
{
    let names = names_in(keys);
    let values = groups[g].values;
    let row = grows[g].row;
    assert(is_run_of(
        s,
        k,
        once,
        columns,
        keys,
        counted,
        before,
        groups[g],
        said[g],
        shown[g],
        row,
    ));
    lemma_counted_apart(asked_names(k), keys, columns, out, counted);
    assert forall|a: int, b: int| 0 <= a < b < counted.len() implies counted[a] != counted[b] by {
        assert(lower(counted[a]) != lower(counted[b]));
    }
    lemma_columns_apart(keys, counted);
    lemma_group_names(keys);
    lemma_any_places(keys, keys.len() as int);
    let places = shown_places(keys);
    let by_names = group_names(keys);
    let all = counted + any_names(keys);
    let got = said[g] + shown_anys(keys, shown[g]);
    lemma_group_row(by_names, values, all, got);
    assert forall|j: int| 0 <= j < keys.len() implies as_map(row).contains_key(
        (#[trigger] keys[j]).name,
    ) && as_map(row)[keys[j].name] == shown[g][j] by {
        assert(results::is_shown_key(
            s,
            k,
            before,
            groups[g].rows,
            keys,
            j,
            values[j],
            shown[g][j],
        ));
        if shows(keys, j) {
            let m = choose|m: int| 0 <= m < places.len() && #[trigger] places[m] == j;
            assert(all[counted.len() + m] == keys[j].name);
            assert(got[counted.len() + m] == shown[g][j]);
        } else {
            assert(by_names[j] == keys[j].name);
        }
    }
    assert forall|j: int| 0 <= j < shown[g].len() implies one(#[trigger] shown[g][j])
        == shown[g][j] by {
        assert(results::is_shown_key(
            s,
            k,
            before,
            groups[g].rows,
            keys,
            j,
            values[j],
            shown[g][j],
        ));
    }
    assert forall|n: int| 0 <= n < counted.len() implies as_map(row).contains_key(
        #[trigger] counted[n],
    ) && as_map(row)[counted[n]] == said[g][n] by {
        assert(all[n] == counted[n]);
        assert(got[n] == said[g][n]);
    }
    assert forall|name: Seq<char>| #[trigger] as_map(row).contains_key(name) implies names.contains(
        name,
    ) || counted.contains(name) || results::hidden(name) by {
        if by_names.contains(name) {
            let j = choose|j: int| 0 <= j < by_names.len() && by_names[j] == name;
            if !shows(keys, j) {
                assert(names[j] == name);
            }
        } else {
            let n = choose|n: int| 0 <= n < all.len() && all[n] == name;
            if n < counted.len() {
                assert(counted[n] == name);
            } else {
                assert(names[places[n - counted.len()]] == name);
            }
        }
    }
}

/// The keys of the groups of some rows are apart, each row's key is one of them, and
/// each is the key of some row, unless there is no key and no row.
proof fn lemma_keys_of_groups(
    s: Setting,
    k: Known,
    once: bool,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    counted: Seq<Seq<char>>,
    before: Seq<Row>,
    groups: Seq<opentide_semantics::keys::Group>,
    said: Seq<Seq<Value>>,
    shown: Seq<Seq<Value>>,
    grows: Table,
    found: Seq<Seq<Value>>,
)
    requires
        is_run(s, k, once, columns, keys, counted, before, groups, said, shown, grows),
        found == Seq::new(groups.len(), |g: int| groups[g].values),
    ensures
        forall|g: int, h: int|
            0 <= g < h < found.len() ==> !results::same_key(
                #[trigger] found[g],
                #[trigger] found[h],
            ),
        forall|i: int, v: Seq<Value>|
            0 <= i < before.len() && #[trigger] results::is_in_group(
                s,
                k,
                once,
                before[i].row,
                keys,
                v,
            ) ==> exists|g: int| 0 <= g < found.len() && results::same_key(v, #[trigger] found[g]),
        forall|g: int|
            0 <= g < found.len() && !(keys.len() == 0 && before.len() == 0) ==> results::has_row(
                s,
                k,
                once,
                before,
                keys,
                #[trigger] found[g],
            ),
{
    assert forall|g: int, h: int| 0 <= g < h < found.len() implies !results::same_key(
        #[trigger] found[g],
        #[trigger] found[h],
    ) by {
        assert(!results::same_key(groups[g].values, groups[h].values));
    }
    assert forall|i: int, v: Seq<Value>|
        0 <= i < before.len() && #[trigger] results::is_in_group(
            s,
            k,
            once,
            before[i].row,
            keys,
            v,
        ) implies exists|g: int|
        0 <= g < found.len() && results::same_key(v, #[trigger] found[g]) by {
        assert(has_group(groups, v));
        let g = choose|g: int|
            0 <= g < groups.len() && results::same_key(v, (#[trigger] groups[g]).values);
        assert(found[g] == groups[g].values);
    }
    assert forall|g: int|
        0 <= g < found.len() && !(keys.len() == 0 && before.len() == 0) implies results::has_row(
        s,
        k,
        once,
        before,
        keys,
        #[trigger] found[g],
    ) by {
        assert(results::has_row(s, k, once, before, keys, groups[g].values));
        assert(found[g] == groups[g].values);
    }
}

/// Each group of a run has a row that the statement makes of it.
proof fn lemma_each_group_made(
    of: Lower<'_, '_>,
    s: Setting,
    k: Known,
    statement: Statement,
    columns: Seq<Selected>,
    before: Seq<Row>,
    keys: Seq<Named>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    groups: Seq<opentide_semantics::keys::Group>,
    said: Seq<Seq<Value>>,
    shown: Seq<Seq<Value>>,
    grows: Table,
    base: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    by: Seq<Named>,
    after: Table,
)
    requires
        results::groups(statement) || (statement.select matches Some(select) && select.distinct),
        !results::groups(statement) ==> !results::shows_all(columns),
        keys == results::keys_of(asked_names(k), statement, columns),
        is_shape(asked_names(k), keys, columns, out, counted),
        forall|j: int, n: int|
            0 <= j < keys.len() && 0 <= n < counted.len() ==> lower((#[trigger] keys[j]).name)
                != lower(#[trigger] counted[n]),
        are_counted(counted),
        is_run(
            s,
            k,
            statement.group is None,
            columns,
            keys,
            counted,
            before,
            groups,
            said,
            shown,
            grows,
        ),
        after.len() == grows.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_result_row(
                s.env,
                out,
                counted,
                #[trigger] said[g],
                grows[g].row,
                after[g].row,
            ) && holds_sorted(of, s.env, set, base.len() as int, grows[g].row, after[g].row),
        base.len() <= set.len(),
        forall|p: int, n: nat|
            0 <= p < base.len() ==> (#[trigger] set[p]).0@ != #[trigger] sort_name(n),
        by.len() == results::order_fields(statement).len(),
        forall|n: int|
            0 <= n < by.len() ==> is_sorter(
                of,
                asked_names(k),
                keys,
                out,
                counted,
                results::order_fields(statement)[n].0@,
                n as nat,
                #[trigger] by[n],
                set,
            ),
    ensures
        ({
            let rows = rows_of(s.env, by, after);
            &&& rows.len() == groups.len()
            &&& forall|g: int|
                0 <= g < groups.len() ==> results::is_made_of_group(
                    s,
                    k,
                    statement,
                    columns,
                    before,
                    keys,
                    groups[g].values,
                    #[trigger] rows[g],
                )
        }),
{
    let once = statement.group is None;
    let rows = rows_of(s.env, by, after);
    let found = Seq::new(groups.len(), |g: int| groups[g].values);
    assert forall|g: int| 0 <= g < found.len() implies results::is_made_of_group(
        s,
        k,
        statement,
        columns,
        before,
        keys,
        found[g],
        #[trigger] rows[g],
    ) by {
        assert(is_run_of(
            s,
            k,
            once,
            columns,
            keys,
            counted,
            before,
            groups[g],
            said[g],
            shown[g],
            grows[g].row,
        ));
        lemma_rows_of_groups(
            s,
            k,
            once,
            columns,
            keys,
            out,
            counted,
            before,
            groups,
            said,
            shown,
            grows,
            g,
        );
        assert(rows[g].row == after[g].row);
        assert(rows[g].place == place_of(s.env, by, after[g].row));
        assert(is_result_row(s.env, out, counted, said[g], grows[g].row, after[g].row));
        lemma_made_of_group(
            of,
            s,
            k,
            statement,
            columns,
            before,
            keys,
            out,
            counted,
            groups[g],
            said[g],
            shown[g],
            grows[g].row,
            base,
            set,
            by,
            rows[g],
        );
    }
}

/// Values of keys that each make a row, that differ and that every row read has a group in
/// are what a statement that groups its rows gives.
proof fn lemma_found_is_grouped(
    s: Setting,
    k: Known,
    statement: Statement,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    before: Seq<Row>,
    found: Seq<Seq<Value>>,
    rows: Seq<Row>,
)
    requires
        found.len() == rows.len(),
        forall|g: int|
            0 <= g < found.len() ==> results::is_made_of_group(
                s,
                k,
                statement,
                columns,
                before,
                keys,
                found[g],
                #[trigger] rows[g],
            ),
        forall|g: int, h: int|
            0 <= g < h < found.len() ==> !results::same_key(
                #[trigger] found[g],
                #[trigger] found[h],
            ),
        forall|i: int, v: Seq<Value>|
            0 <= i < before.len() && #[trigger] results::is_in_group(
                s,
                k,
                statement.group is None,
                before[i].row,
                keys,
                v,
            ) ==> exists|g: int| 0 <= g < found.len() && results::same_key(v, #[trigger] found[g]),
        forall|g: int|
            0 <= g < found.len() && !(keys.len() == 0 && before.len() == 0) ==> results::has_row(
                s,
                k,
                statement.group is None,
                before,
                keys,
                #[trigger] found[g],
            ),
        keys.len() == 0 && before.len() == 0 ==> found.len() == if results::picks_second(
            s.env,
            "empty_aggregate"@,
        ) {
            0nat
        } else {
            1
        },
    ensures
        results::is_grouped_by(s, k, statement, columns, keys, before, rows),
{
    hide(results::is_made_of_group);
    hide(results::has_row);
    assert(results::is_grouped_by(s, k, statement, columns, keys, before, rows));
}

/// So the result has one row for each group.
proof fn lemma_is_grouped(
    of: Lower<'_, '_>,
    s: Setting,
    k: Known,
    statement: Statement,
    columns: Seq<Selected>,
    before: Seq<Row>,
    keys: Seq<Named>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    groups: Seq<opentide_semantics::keys::Group>,
    said: Seq<Seq<Value>>,
    shown: Seq<Seq<Value>>,
    grows: Table,
    base: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    by: Seq<Named>,
    after: Table,
)
    requires
        results::groups(statement) || (statement.select matches Some(select) && select.distinct),
        !results::groups(statement) ==> !results::shows_all(columns),
        keys == results::keys_of(asked_names(k), statement, columns),
        is_shape(asked_names(k), keys, columns, out, counted),
        forall|j: int, n: int|
            0 <= j < keys.len() && 0 <= n < counted.len() ==> lower((#[trigger] keys[j]).name)
                != lower(#[trigger] counted[n]),
        are_counted(counted),
        is_run(
            s,
            k,
            statement.group is None,
            columns,
            keys,
            counted,
            before,
            groups,
            said,
            shown,
            grows,
        ),
        after.len() == grows.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_result_row(
                s.env,
                out,
                counted,
                #[trigger] said[g],
                grows[g].row,
                after[g].row,
            ) && holds_sorted(of, s.env, set, base.len() as int, grows[g].row, after[g].row),
        base.len() <= set.len(),
        forall|p: int, n: nat|
            0 <= p < base.len() ==> (#[trigger] set[p]).0@ != #[trigger] sort_name(n),
        by.len() == results::order_fields(statement).len(),
        forall|n: int|
            0 <= n < by.len() ==> is_sorter(
                of,
                asked_names(k),
                keys,
                out,
                counted,
                results::order_fields(statement)[n].0@,
                n as nat,
                #[trigger] by[n],
                set,
            ),
    ensures
        results::is_grouped_by(s, k, statement, columns, keys, before, rows_of(s.env, by, after)),
{
    hide(results::is_made_of_group);
    hide(is_result_row);
    hide(holds_sorted);
    let once = statement.group is None;
    let rows = rows_of(s.env, by, after);
    let found = Seq::new(groups.len(), |g: int| groups[g].values);
    assert(found.len() == rows.len());
    lemma_each_group_made(
        of,
        s,
        k,
        statement,
        columns,
        before,
        keys,
        out,
        counted,
        groups,
        said,
        shown,
        grows,
        base,
        set,
        by,
        after,
    );
    assert forall|g: int| 0 <= g < found.len() implies results::is_made_of_group(
        s,
        k,
        statement,
        columns,
        before,
        keys,
        found[g],
        #[trigger] rows[g],
    ) by {
        assert(found[g] == groups[g].values);
    }
    lemma_keys_of_groups(
        s,
        k,
        once,
        columns,
        keys,
        counted,
        before,
        groups,
        said,
        shown,
        grows,
        found,
    );
    lemma_found_is_grouped(s, k, statement, columns, keys, before, found, rows);
}

/// Rows made of those of the groups are what a statement that groups its rows may
/// select.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_selected(
    of: Lower<'_, '_>,
    s: Setting,
    k: Known,
    statement: Statement,
    columns: Seq<Selected>,
    before: Seq<Row>,
    keys: Seq<Named>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    groups: Seq<opentide_semantics::keys::Group>,
    said: Seq<Seq<Value>>,
    shown: Seq<Seq<Value>>,
    grows: Table,
    base: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    by: Seq<Named>,
    after: Table,
)
    requires
        results::groups(statement) || (statement.select matches Some(select) && select.distinct),
        !results::groups(statement) ==> !results::shows_all(columns),
        keys == results::keys_of(asked_names(k), statement, columns),
        is_shape(asked_names(k), keys, columns, out, counted),
        forall|j: int, n: int|
            0 <= j < keys.len() && 0 <= n < counted.len() ==> lower((#[trigger] keys[j]).name)
                != lower(#[trigger] counted[n]),
        are_counted(counted),
        is_run(
            s,
            k,
            statement.group is None,
            columns,
            keys,
            counted,
            before,
            groups,
            said,
            shown,
            grows,
        ),
        after.len() == grows.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_result_row(
                s.env,
                out,
                counted,
                #[trigger] said[g],
                grows[g].row,
                after[g].row,
            ) && holds_sorted(of, s.env, set, base.len() as int, grows[g].row, after[g].row),
        base.len() <= set.len(),
        forall|p: int, n: nat|
            0 <= p < base.len() ==> (#[trigger] set[p]).0@ != #[trigger] sort_name(n),
        by.len() == results::order_fields(statement).len(),
        forall|n: int|
            0 <= n < by.len() ==> is_sorter(
                of,
                asked_names(k),
                keys,
                out,
                counted,
                results::order_fields(statement)[n].0@,
                n as nat,
                #[trigger] by[n],
                set,
            ),
    ensures
        results::is_selected(
            s,
            k,
            statement,
            columns,
            Seq::empty(),
            before,
            rows_of(s.env, by, after),
        ),
{
    hide(results::is_grouped_by);
    let q0 = results::asked(s, k, Seq::empty());
    lemma_same_names(q0, asked_names(k), columns);
    assert(results::keys_of(q0, statement, columns) == keys);
    lemma_is_grouped(
        of,
        s,
        k,
        statement,
        columns,
        before,
        keys,
        out,
        counted,
        groups,
        said,
        shown,
        grows,
        base,
        set,
        by,
        after,
    );
}

} // verus!
