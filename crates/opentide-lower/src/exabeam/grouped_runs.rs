//! The run of a group over its rows: the groups it makes, and the record of each.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::{Selected, Shows};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table, as_map, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{as_keys, lemma_ints_are_the_same_key, with_ints};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, column, in_order, key, one, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::MissingKey;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::raw;
#[cfg(verus_keep_ghost)]
use super::given::{all_in_order, rows_of};
#[cfg(verus_keep_ghost)]
use super::grouped_columns::{agg_places, counted_name, is_made_agg};
#[cfg(verus_keep_ghost)]
use super::grouped_keys::{
    any_names, any_values, are_shown, group_names, is_any_agg, lemma_all_read, lemma_picked,
    picked, shown_anys, shown_places,
};
#[cfg(verus_keep_ghost)]
use super::grouped_rows::*;
#[cfg(verus_keep_ghost)]
use super::grouped_told::{empty_taken, is_group_of, key_term, list_taken};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Named};
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting, picks_second};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::says_aggregate;
#[cfg(verus_keep_ghost)]
use crate::told::applied::{lemma_over_in_order, lemma_over_map};
#[cfg(verus_keep_ghost)]
use crate::told::gives;
#[cfg(verus_keep_ghost)]
use crate::told::groups::{
    has_key, in_a_group, is_grouped, is_row_of, is_said, is_simple, keys_by, keys_in,
    lemma_group_tells, read_by, rises,
};

verus! {

// ---- The group
/// The row of a group: its key under these names, and what the functions say.
pub open spec fn group_row(
    names: Seq<Seq<char>>,
    values: Seq<Value>,
    counted: Seq<Seq<char>>,
    said: Seq<Value>,
) -> Record {
    over(
        over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], values[c]))),
        Seq::new(counted.len(), |n: int| (counted[n], said[n])),
    )
}

/// The names of some columns.
pub open spec fn names_in(of: Seq<Named>) -> Seq<Seq<char>> {
    of.map_values(|one: Named| one.name)
}

/// Whether these are the aggregates of the columns of a `SELECT` that are functions of
/// rows, under these names.
pub open spec fn are_aggregates(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    counted: Seq<Seq<char>>,
    aggs: Seq<formal::Json>,
) -> bool {
    &&& counted.len() == agg_places(columns, columns.len() as int).len()
    &&& aggs.len() == counted.len()
    &&& forall|n: int|
        #![trigger counted[n]]
        0 <= n < counted.len() ==> {
            let place = agg_places(columns, columns.len() as int)[n];
            &&& counted[n] == counted_name(q, keys, columns, place)
            &&& is_made_agg(q, columns[place], counted[n], aggs[n])
        }
}

/// Whether one of some groups has a key that is the same as this one.
pub open spec fn has_group(groups: Seq<opentide_semantics::keys::Group>, v: Seq<Value>) -> bool {
    exists|g: int| 0 <= g < groups.len() && results::same_key(v, (#[trigger] groups[g]).values)
}

/// Whether some row is of the group with this key, or one that is the same.
pub open spec fn has_row(
    s: Setting,
    k: Known,
    once: bool,
    before: Seq<Row>,
    keys: Seq<Named>,
    of: Seq<Value>,
) -> bool {
    exists|i: int|
        0 <= i < before.len() && results::belongs(
            s,
            k,
            once,
            (#[trigger] before[i]).row,
            keys,
            of,
        )
}

/// A group of the node with its key as the row of the group shows it.
pub open spec fn as_shown(
    of: opentide_semantics::keys::Group,
) -> opentide_semantics::keys::Group {
    opentide_semantics::keys::Group {
        values: of.values.map_values(|v: Value| with_ints(v)),
        rows: of.rows,
    }
}

/// What a group shows is the same key as its own, and as settled.
proof fn lemma_as_shown(of: opentide_semantics::keys::Group)
    ensures
        as_keys(as_shown(of).values) == as_keys(of.values),
        as_shown(of).values.len() == of.values.len(),
        forall|j: int|
            0 <= j < of.values.len() && one(of.values[j]) == of.values[j] ==> one(
                #[trigger] as_shown(of).values[j],
            ) == as_shown(of).values[j],
{
    assert forall|j: int| 0 <= j < of.values.len() implies {
        &&& key(#[trigger] as_shown(of).values[j]) == key(of.values[j])
        &&& one(of.values[j]) == of.values[j] ==> one(as_shown(of).values[j]) == as_shown(
            of,
        ).values[j]
    } by {
        lemma_ints_are_the_same_key(of.values[j]);
    }
    assert(as_keys(as_shown(of).values) =~= as_keys(of.values));
}

/// Whether these are the groups of some rows, as `results` has them, with what the
/// functions give of each, what each shows of its keys and the rows of the result.
pub open spec fn is_run(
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
    out: Table,
) -> bool {
    &&& out.len() == groups.len()
    &&& said.len() == groups.len()
    &&& shown.len() == groups.len()
    &&& forall|g: int|
        0 <= g < groups.len() ==> is_run_of(
            s,
            k,
            once,
            columns,
            keys,
            counted,
            before,
            #[trigger] groups[g],
            said[g],
            shown[g],
            out[g].row,
        )
    &&& forall|g: int, h: int|
        0 <= g < h < groups.len() ==> !results::same_key(
            (#[trigger] groups[g]).values,
            (#[trigger] groups[h]).values,
        )
    &&& forall|i: int, v: Seq<Value>|
        0 <= i < before.len() && #[trigger] results::is_in_group(s, k, once, before[i].row, keys, v)
            ==> has_group(groups, v)
    &&& if keys.len() == 0 && before.len() == 0 {
        groups.len() == if picks_second(s.env, "empty_aggregate"@) {
            0nat
        } else {
            1
        }
    } else {
        forall|g: int|
            0 <= g < groups.len() ==> has_row(
                s,
                k,
                once,
                before,
                keys,
                (#[trigger] groups[g]).values,
            )
    }
}

/// The place of each function of rows is that of one, and each one has a place.
pub proof fn lemma_agg_places(columns: Seq<Selected>, m: int)
    requires
        0 <= m <= columns.len(),
    ensures
        forall|n: int|
            0 <= n < agg_places(columns, m).len() ==> 0 <= #[trigger] agg_places(columns, m)[n] < m
                && columns[agg_places(columns, m)[n]].shows is Aggregate,
        forall|c: int|
            0 <= c < m && (#[trigger] columns[c]).shows is Aggregate ==> exists|n: int|
                0 <= n < agg_places(columns, m).len() && #[trigger] agg_places(columns, m)[n] == c,
    decreases m,
{
    if m > 0 {
        lemma_agg_places(columns, m - 1);
        let before = agg_places(columns, m - 1);
        let now = agg_places(columns, m);
        assert forall|c: int|
            0 <= c < m && (#[trigger] columns[c]).shows is Aggregate implies exists|n: int|
            0 <= n < now.len() && #[trigger] now[n] == c by {
            if c < m - 1 {
                let n = choose|n: int| 0 <= n < before.len() && #[trigger] before[n] == c;
                assert(now[n] == c);
            } else {
                assert(now[before.len() as int] == c);
            }
        }
        assert forall|n: int| 0 <= n < now.len() implies 0 <= #[trigger] now[n] < m
            && columns[now[n]].shows is Aggregate by {
            if n < before.len() {
                assert(now[n] == before[n]);
            }
        }
    }
}

/// What the functions of a group read of each row, one for each.
pub open spec fn agg_values(e: Env, q: Asked, columns: Seq<Selected>) -> Seq<
    Option<spec_fn(Record) -> Value>,
> {
    let places = agg_places(columns, columns.len() as int);
    Seq::new(places.len(), |n: int| agg_value(e, q, columns[places[n]]))
}

/// The functions of a group, as made, read what their columns say.
pub(super) proof fn lemma_aggs_read(
    w: World,
    at: Scope,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    counted: Seq<Seq<char>>,
    aggs: Seq<formal::Json>,
    made: Seq<means::Aggregate>,
)
    requires
        are_aggregates(q, keys, columns, counted, aggs),
        made.len() == aggs.len(),
        forall|n: int| 0 <= n < made.len() ==> says_aggregate(aggs[n], #[trigger] made[n]),
    ensures
        read_by(w, made, at, agg_values(w.env, q, columns)),
        forall|n: int|
            0 <= n < made.len() ==> {
                let column = columns[agg_places(columns, columns.len() as int)[n]];
                &&& (#[trigger] made[n]).name == counted[n]
                &&& made[n].empty == Some(Value::Missing)
                &&& column.shows matches Shows::Aggregate(function, field) && (field is None
                    ==> made[n].agg is Count) && (field is Some ==> is_of_function(
                    made[n].agg,
                    function,
                ))
            },
{
    let places = agg_places(columns, columns.len() as int);
    let read = agg_values(w.env, q, columns);
    assert forall|n: int| 0 <= n < made.len() implies {
        let column = columns[places[n]];
        &&& (#[trigger] made[n]).name == counted[n]
        &&& made[n].empty == Some(Value::Missing)
        &&& column.shows matches Shows::Aggregate(function, field) && (field is None
            ==> made[n].agg is Count) && (field is Some ==> is_of_function(made[n].agg, function))
        &&& is_simple(made[n])
        &&& (made[n].of is None <==> read[n] is None)
        &&& made[n].of is None ==> made[n].agg is Count
    } by {
        assert(counted[n] == counted_name(q, keys, columns, places[n]));
        lemma_agg_read(w.env, q, columns[places[n]], counted[n], aggs[n], made[n]);
    }
    assert forall|here: Scope, n: int|
        #![trigger crate::told::rows::within(here, at), made[n]]
        crate::told::rows::within(here, at) && 0 <= n < made.len() implies (made[n].of matches Some(
        x,
    ) ==> gives(w, x, here, (read[n]->Some_0)(here.row))) by {
        assert(counted[n] == counted_name(q, keys, columns, places[n]));
        lemma_agg_read(w.env, q, columns[places[n]], counted[n], aggs[n], made[n]);
    }
}

/// What one group of the node, and its row, are.
pub open spec fn is_run_of(
    s: Setting,
    k: Known,
    once: bool,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    counted: Seq<Seq<char>>,
    before: Seq<Row>,
    group: opentide_semantics::keys::Group,
    said: Seq<Value>,
    shown: Seq<Value>,
    row: Record,
) -> bool {
    let places = agg_places(columns, columns.len() as int);
    &&& row == group_row(
        group_names(keys),
        group.values,
        counted + any_names(keys),
        said + shown_anys(keys, shown),
    )
    &&& said.len() == counted.len()
    &&& forall|n: int|
        0 <= n < counted.len() ==> gives_agg(
            s,
            k,
            columns[places[n]],
            before,
            group.rows,
            #[trigger] said[n],
        ) && one(said[n]) == said[n]
    &&& group.values.len() == keys.len()
    &&& forall|j: int| 0 <= j < keys.len() ==> one(#[trigger] group.values[j]) == group.values[j]
    &&& results::are_members(s, k, once, before, keys, group.values, group.rows)
    &&& are_shown(s, k, before, group.rows, keys, group.values, shown)
}

/// Whether the keys that are taken of each row are those that `results` puts it by.
pub open spec fn takes_keys(
    e: Env,
    once: bool,
    keys: Seq<Named>,
    of_row: spec_fn(Record) -> Seq<Seq<Value>>,
) -> bool {
    forall|row: Record| #[trigger]
        of_row(row) == keys_in(
            missing_of(e, once, keys),
            list_taken(e, keys),
            key_terms(e, keys, row),
        )
}

/// The members of a group of the node are those of the group of `results`, and its key
/// is one value for each.
pub(super) proof fn lemma_members_of(
    s: Setting,
    k: Known,
    once: bool,
    keys: Seq<Named>,
    rows: Table,
    before: Seq<Row>,
    of_row: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<opentide_semantics::keys::Group>,
    g: int,
)
    requires
        is_grouped(rows, of_row, groups),
        takes_keys(s.env, once, keys, of_row),
        0 <= g < groups.len(),
        before.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] before[i]).row == rows[i].row,
    ensures
        groups[g].values.len() == keys.len(),
        forall|j: int|
            0 <= j < keys.len() ==> one(#[trigger] groups[g].values[j]) == groups[g].values[j],
        results::are_members(s, k, once, before, keys, groups[g].values, groups[g].rows),
        groups[g].rows.len() > 0,
        has_row(s, k, once, before, keys, groups[g].values),
        results::are_members(s, k, once, before, keys, as_shown(groups[g]).values, groups[g].rows),
        has_row(s, k, once, before, keys, as_shown(groups[g]).values),
{
    let group = groups[g];
    lemma_as_shown(group);
    assert(group.rows.len() > 0 && rises(group.rows));
    let i = group.rows[0];
    assert(of_row(rows[i].row).contains(group.values));
    assert(groups[g].rows.contains(i));
    let all = of_row(rows[i].row);
    assert(all == keys_in(
        missing_of(s.env, once, keys),
        list_taken(s.env, keys),
        key_terms(s.env, keys, rows[i].row),
    ));
    lemma_keys_of_row(s, k, once, rows[i].row, keys);
    let m = choose|m: int| 0 <= m < all.len() && all[m] == group.values;
    assert(results::is_in_group(s, k, once, rows[i].row, keys, all[m]));
    assert(before[i].row == rows[i].row);
    assert(results::same_key(all[m], group.values));
    assert(results::belongs(s, k, once, before[i].row, keys, group.values));
    assert(results::belongs(s, k, once, before[i].row, keys, as_shown(group).values));
    assert forall|j: int| 0 <= j < keys.len() implies one(#[trigger] group.values[j])
        == group.values[j] by {
        assert(one(all[m][j]) == all[m][j]);
    }
    assert forall|a: int, b: int| 0 <= a < b < group.rows.len() implies #[trigger] group.rows[a]
        != #[trigger] group.rows[b] by {}
    assert forall|i: int| #[trigger]
        group.rows.contains(i) <==> 0 <= i < before.len() && results::belongs(
            s,
            k,
            once,
            before[i].row,
            keys,
            group.values,
        ) by {
        assert(groups[g].rows.contains(i) <==> 0 <= i < rows.len() && has_key(
            of_row(rows[i].row),
            groups[g].values,
        ));
        if 0 <= i < rows.len() {
            assert(before[i].row == rows[i].row);
            assert(of_row(rows[i].row) == keys_in(
                missing_of(s.env, once, keys),
                list_taken(s.env, keys),
                key_terms(s.env, keys, rows[i].row),
            ));
            lemma_belongs(s, k, once, rows[i].row, keys, group.values);
        }
    }
    assert forall|i: int| 0 <= i < before.len() implies results::belongs(
        s,
        k,
        once,
        (#[trigger] before[i]).row,
        keys,
        as_shown(group).values,
    ) == results::belongs(s, k, once, before[i].row, keys, group.values) by {
        lemma_belongs_alike(s, k, once, before[i].row, keys, group.values, as_shown(group).values);
    }
}

/// A row is of the group with one key exactly when it is of that with the same key.
proof fn lemma_belongs_alike(
    s: Setting,
    k: Known,
    once: bool,
    row: Record,
    keys: Seq<Named>,
    a: Seq<Value>,
    b: Seq<Value>,
)
    requires
        as_keys(a) == as_keys(b),
    ensures
        results::belongs(s, k, once, row, keys, a) == results::belongs(s, k, once, row, keys, b),
{
    if results::belongs(s, k, once, row, keys, a) {
        let v = choose|v: Seq<Value>| #[trigger]
            results::is_in_group(s, k, once, row, keys, v) && results::same_key(v, a);
        assert(results::same_key(v, b));
    }
    if results::belongs(s, k, once, row, keys, b) {
        let v = choose|v: Seq<Value>| #[trigger]
            results::is_in_group(s, k, once, row, keys, v) && results::same_key(v, b);
        assert(results::same_key(v, a));
    }
}

/// Every group of `results` that a row is in is one of the node's.
pub(super) proof fn lemma_covered(
    s: Setting,
    k: Known,
    once: bool,
    keys: Seq<Named>,
    rows: Table,
    before: Seq<Row>,
    of_row: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<opentide_semantics::keys::Group>,
)
    requires
        is_grouped(rows, of_row, groups),
        takes_keys(s.env, once, keys, of_row),
        before.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] before[i]).row == rows[i].row,
    ensures
        forall|i: int, v: Seq<Value>|
            0 <= i < before.len() && #[trigger] results::is_in_group(
                s,
                k,
                once,
                before[i].row,
                keys,
                v,
            ) ==> has_group(groups, v),
{
    assert forall|i: int, v: Seq<Value>|
        0 <= i < before.len() && #[trigger] results::is_in_group(
            s,
            k,
            once,
            before[i].row,
            keys,
            v,
        ) implies has_group(groups, v) by {
        let row = rows[i].row;
        assert(before[i].row == row);
        let all = of_row(row);
        assert(all == keys_in(
            missing_of(s.env, once, keys),
            list_taken(s.env, keys),
            key_terms(s.env, keys, row),
        ));
        lemma_keys_of_row(s, k, once, row, keys);
        assert(has_key(all, v));
        let m = choose|m: int| 0 <= m < all.len() && as_keys(#[trigger] all[m]) == as_keys(v);
        assert(in_a_group(groups, of_row(rows[i].row)[m]));
        let g = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(all[m]);
        assert(results::same_key(v, groups[g].values));
    }
}

/// The row of one group of the node is what `results` says of that group.
pub(super) proof fn lemma_run_of_group(
    w: World,
    s: Setting,
    k: Known,
    once: bool,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    counted: Seq<Seq<char>>,
    made: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    rows: Table,
    before: Seq<Row>,
    of_row: spec_fn(Record) -> Seq<Seq<Value>>,
    names: Seq<Seq<char>>,
    groups: Seq<opentide_semantics::keys::Group>,
    g: int,
    got: Seq<Value>,
    one_empty: bool,
    row: Record,
)
    requires
        s.env == w.env,
        counted.len() == agg_places(columns, columns.len() as int).len(),
        made.len() == counted.len() + shown_places(keys).len(),
        read == agg_values(w.env, results::asked_names(k), columns) + any_values(w.env, keys),
        names =~= group_names(keys),
        Seq::new(made.len(), |n: int| made[n].name) =~= counted + any_names(keys),
        forall|n: int|
            0 <= n < counted.len() ==> {
                let column = columns[agg_places(columns, columns.len() as int)[n]];
                &&& (#[trigger] made.take(counted.len() as int)[n]).name == counted[n]
                &&& made.take(counted.len() as int)[n].empty == Some(Value::Missing)
                &&& column.shows matches Shows::Aggregate(function, field) && (field is None
                    ==> made.take(counted.len() as int)[n].agg is Count) && (field is Some
                    ==> is_of_function(made.take(counted.len() as int)[n].agg, function))
            },
        forall|m: int|
            0 <= m < shown_places(keys).len() ==> is_any_agg(
                keys[#[trigger] shown_places(keys)[m]],
                made[counted.len() + m],
            ),
        before.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] before[i]).row == rows[i].row,
        takes_keys(s.env, once, keys, of_row),
        one_empty ==> rows.len() == 0 && keys.len() == 0 && groups == seq![
            opentide_semantics::keys::Group { values: Seq::empty(), rows: Seq::empty() },
        ],
        !one_empty ==> is_grouped(rows, of_row, groups),
        0 <= g < groups.len(),
        got.len() == made.len(),
        forall|n: int|
            0 <= n < made.len() ==> is_said(
                w.env,
                made[n],
                rows,
                groups[g].rows,
                read[n],
                #[trigger] got[n],
            ),
        row == over(
            over(
                Seq::empty(),
                Seq::new(names.len(), |c: int| (names[c], with_ints(groups[g].values[c]))),
            ),
            Seq::new(made.len(), |n: int| (made[n].name, got[n])),
        ),
    ensures
        is_run_of(
            s,
            k,
            once,
            columns,
            keys,
            counted,
            before,
            as_shown(groups[g]),
            got.take(counted.len() as int),
            picked(keys, as_shown(groups[g]).values, got.skip(counted.len() as int)),
            row,
        ),
{
    let q = results::asked_names(k);
    let n = counted.len() as int;
    let group = as_shown(groups[g]);
    lemma_as_shown(groups[g]);
    let said = got.take(n);
    let shown = picked(keys, group.values, got.skip(n));
    if one_empty {
        assert(group.rows =~= Seq::<int>::empty());
        assert(group.values =~= Seq::<Value>::empty());
        assert forall|i: int| #[trigger]
            group.rows.contains(i) <==> 0 <= i < before.len() && results::belongs(
                s,
                k,
                once,
                before[i].row,
                keys,
                group.values,
            ) by {}
    } else {
        lemma_members_of(s, k, once, keys, rows, before, of_row, groups, g);
    }
    assert forall|m: int| 0 <= m < group.rows.len() implies 0 <= #[trigger] group.rows[m]
        < rows.len() by {
        assert(group.rows.contains(group.rows[m]));
    }
    let counted_values = agg_values(s.env, q, columns);
    assert forall|m: int| 0 <= m < n implies is_said(
        s.env,
        #[trigger] made.take(n)[m],
        rows,
        group.rows,
        counted_values[m],
        said[m],
    ) by {
        assert(made.take(n)[m] == made[m]);
        assert(read[m] == counted_values[m]);
        assert(said[m] == got[m]);
    }
    lemma_said(s, k, columns, counted, made.take(n), rows, before, group.rows, said);
    assert forall|m: int| 0 <= m < shown_places(keys).len() implies is_said(
        w.env,
        made[counted.len() + m],
        rows,
        group.rows,
        #[trigger] any_values(w.env, keys)[m],
        got[counted.len() + m],
    ) by {
        assert(read[n + m] == any_values(w.env, keys)[m]);
        assert(is_said(w.env, made[n + m], rows, group.rows, read[n + m], got[n + m]));
    }
    lemma_picked(w, s, k, keys, counted, made, rows, before, group, got);
    let all_names = counted + any_names(keys);
    let all_said = said + shown_anys(keys, shown);
    assert(all_said =~= got);
    assert(Seq::new(made.len(), |m: int| (made[m].name, got[m])) =~= Seq::new(
        all_names.len(),
        |m: int| (all_names[m], all_said[m]),
    )) by {
        assert forall|m: int| 0 <= m < made.len() implies #[trigger] made[m].name
            == all_names[m] by {
            assert(Seq::new(made.len(), |n: int| made[n].name)[m] == all_names[m]);
        }
    }
    assert(groups[g].values.len() == keys.len());
    assert(Seq::new(names.len(), |c: int| (names[c], with_ints(groups[g].values[c]))) =~= Seq::new(
        group_names(keys).len(),
        |c: int| (group_names(keys)[c], group.values[c]),
    ));
}

/// The `group` of the lowering gives the rows of the groups of `results`.
pub proof fn lemma_group_runs(
    w: World,
    p: means::Plan,
    at: Scope,
    input: formal::Json,
    rows: Table,
    by: Seq<Named>,
    s: Setting,
    k: Known,
    once: bool,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    counted: Seq<Seq<char>>,
    aggs: Seq<formal::Json>,
) -> (found: (Table, Seq<opentide_semantics::keys::Group>, Seq<Seq<Value>>, Seq<Seq<Value>>))
    requires
        is_group_of(p, input, once, keys, aggs),
        are_aggregates(results::asked_names(k), keys, columns, counted, aggs),
        s.env == w.env,
        p matches means::Plan::Group { input: inner, .. } && table(w, *inner, at.part(0)) == Ok::<
            Table,
            opentide_semantics::env::Stop,
        >(rows),
    ensures
        table(w, p, at) == Ok::<Table, opentide_semantics::env::Stop>(found.0),
        all_in_order(found.0),
        is_run(
            s,
            k,
            once,
            columns,
            keys,
            counted,
            rows_of(w.env, by, rows),
            found.1,
            found.2,
            found.3,
            found.0,
        ),
{
    let q = results::asked_names(k);
    let before = rows_of(w.env, by, rows);
    let values = |row: Record| key_terms(w.env, keys, row);
    let read = agg_values(w.env, q, columns) + any_values(w.env, keys);
    let made = p->Group_aggs;
    let names = p->Group_names;
    let by_keys = p->Group_keys;
    let on_empty = p->Group_on_empty;
    let n = counted.len() as int;
    lemma_all_read(w, at, q, columns, keys, counted, aggs, made);
    let missing = missing_of(w.env, once, keys);
    let list = list_taken(w.env, keys);
    assert(taken(w.env, by_keys.list) == list);
    if keys.len() > 0 {
        assert(taken(w.env, by_keys.missing->0) == missing);
    }
    assert forall|here: Scope, j: int|
        crate::told::rows::within(here, at) && 0 <= j
            < by_keys.terms.len() implies #[trigger] gives(
        w,
        by_keys.terms[j],
        here,
        values(here.row)[j],
    ) by {
        assert(gives(w, by_keys.terms[j], here, key_term(w.env, keys[j], here.row)));
    }
    assert forall|row: Record| (#[trigger] values(row)).len() == by_keys.terms.len() by {}
    lemma_group_tells(w, p, at, values, read);
    let out = table(w, p, at)->Ok_0;
    let one_empty = rows.len() == 0 && names.len() == 0 && on_empty is Some && taken(
        w.env,
        on_empty->Some_0,
    ) is Row;
    let groups = choose|groups: Seq<opentide_semantics::keys::Group>|
        #![trigger groups.len()]
        {
            &&& out.len() == groups.len()
            &&& if one_empty {
                groups == seq![
                    opentide_semantics::keys::Group { values: Seq::empty(), rows: Seq::empty() },
                ]
            } else {
                is_grouped(rows, keys_by(w.env, by_keys, values), groups)
            }
            &&& forall|g: int|
                0 <= g < groups.len() ==> is_row_of(
                    w.env,
                    rows,
                    names,
                    made,
                    read,
                    groups[g],
                    #[trigger] out[g],
                )
        };
    let all = Seq::new(
        groups.len(),
        |g: int|
            choose|said: Seq<Value>|
                #![trigger said.len()]
                said.len() == made.len() && (forall|n: int|
                    0 <= n < made.len() ==> is_said(
                        w.env,
                        made[n],
                        rows,
                        groups[g].rows,
                        read[n],
                        #[trigger] said[n],
                    )) && out[g].row == over(
                    over(
                        Seq::empty(),
                        Seq::new(names.len(), |c: int| (names[c], with_ints(groups[g].values[c]))),
                    ),
                    Seq::new(made.len(), |n: int| (made[n].name, said[n])),
                ),
    );
    let said = Seq::new(groups.len(), |g: int| all[g].take(n));
    let as_said = groups.map_values(|group: opentide_semantics::keys::Group| as_shown(group));
    let shown = Seq::new(groups.len(), |g: int| picked(keys, as_said[g].values, all[g].skip(n)));
    let of_row = keys_by(w.env, by_keys, values);
    assert(takes_keys(s.env, once, keys, of_row)) by {
        assert forall|row: Record| #[trigger]
            of_row(row) == keys_in(missing, list, key_terms(w.env, keys, row)) by {
            if keys.len() == 0 {
                assert(key_terms(w.env, keys, row) =~= Seq::<Value>::empty());
                let taken_missing = match by_keys.missing {
                    Some(missing) => taken(w.env, missing),
                    None => MissingKey::Same,
                };
                lemma_no_keys(taken_missing, missing, list);
            }
        }
    }
    assert(before.len() == rows.len());
    assert(names.len() == keys.len());
    assert(made.len() == n + shown_places(keys).len());
    assert forall|m: int| 0 <= m < shown_places(keys).len() implies is_any_agg(
        keys[#[trigger] shown_places(keys)[m]],
        made[n + m],
    ) by {
        assert(made[aggs.len() + m] == made[n + m]);
    }
    assert forall|g: int| 0 <= g < groups.len() implies is_run_of(
        s,
        k,
        once,
        columns,
        keys,
        counted,
        before,
        #[trigger] as_said[g],
        said[g],
        shown[g],
        out[g].row,
    ) by {
        assert(is_row_of(w.env, rows, names, made, read, groups[g], out[g]));
        let got = all[g];
        assert(got.len() == made.len() && (forall|n: int|
            0 <= n < made.len() ==> is_said(
                w.env,
                made[n],
                rows,
                groups[g].rows,
                read[n],
                #[trigger] got[n],
            )) && out[g].row == over(
            over(
                Seq::empty(),
                Seq::new(names.len(), |c: int| (names[c], with_ints(groups[g].values[c]))),
            ),
            Seq::new(made.len(), |n: int| (made[n].name, got[n])),
        ));
        lemma_run_of_group(
            w,
            s,
            k,
            once,
            columns,
            keys,
            counted,
            made,
            read,
            rows,
            before,
            of_row,
            names,
            groups,
            g,
            got,
            one_empty,
            out[g].row,
        );
    }
    assert forall|g: int, h: int| 0 <= g < h < groups.len() implies !results::same_key(
        (#[trigger] as_said[g]).values,
        (#[trigger] as_said[h]).values,
    ) by {
        lemma_as_shown(groups[g]);
        lemma_as_shown(groups[h]);
    }
    if one_empty {
        assert(before.len() == 0);
        assert forall|i: int, v: Seq<Value>|
            0 <= i < before.len() && #[trigger] results::is_in_group(
                s,
                k,
                once,
                before[i].row,
                keys,
                v,
            ) implies has_group(as_said, v) by {}
    } else {
        lemma_covered(s, k, once, keys, rows, before, of_row, groups);
        assert forall|i: int, v: Seq<Value>|
            0 <= i < before.len() && #[trigger] results::is_in_group(
                s,
                k,
                once,
                before[i].row,
                keys,
                v,
            ) implies has_group(as_said, v) by {
            assert(has_group(groups, v));
            let g = choose|g: int|
                0 <= g < groups.len() && results::same_key(v, (#[trigger] groups[g]).values);
            lemma_as_shown(groups[g]);
            assert(results::same_key(v, as_said[g].values));
        }
    }
    if keys.len() == 0 && before.len() == 0 {
        assert(taken(w.env, on_empty->Some_0) == empty_taken(w.env));
        if picks_second(s.env, "empty_aggregate"@) {
            if groups.len() > 0 {
                assert(groups[0].rows.len() > 0);
                assert(groups[0].rows.contains(groups[0].rows[0]));
            }
        }
    } else {
        assert(!one_empty);
        assert forall|g: int| 0 <= g < groups.len() implies has_row(
            s,
            k,
            once,
            before,
            keys,
            (#[trigger] as_said[g]).values,
        ) by {
            lemma_members_of(s, k, once, keys, rows, before, of_row, groups, g);
        }
    }
    assert(all_in_order(out)) by {
        assert forall|g: int| 0 <= g < out.len() implies in_order((#[trigger] out[g]).row) by {
            assert(is_run_of(
                s,
                k,
                once,
                columns,
                keys,
                counted,
                before,
                as_said[g],
                said[g],
                shown[g],
                out[g].row,
            ));
            lemma_group_row_in_order(
                group_names(keys),
                as_said[g].values,
                counted + any_names(keys),
                said[g] + shown_anys(keys, shown[g]),
            );
        }
    }
    (out, as_said, said, shown)
}

/// The row of a group has its names in order.
pub proof fn lemma_group_row_in_order(
    names: Seq<Seq<char>>,
    values: Seq<Value>,
    counted: Seq<Seq<char>>,
    said: Seq<Value>,
)
    ensures
        in_order(group_row(names, values, counted, said)),
{
    let first = Seq::new(names.len(), |c: int| (names[c], values[c]));
    lemma_over_in_order(Seq::empty(), first);
    lemma_over_in_order(
        over(Seq::empty(), first),
        Seq::new(counted.len(), |n: int| (counted[n], said[n])),
    );
}

// ---- Records
/// Whether no two columns of a record have one name.
pub open spec fn once_each(r: Record) -> bool {
    forall|i: int, j: int| 0 <= i < j < r.len() ==> (#[trigger] r[i]).0 != (#[trigger] r[j]).0
}

/// The map of a record has its columns and no others.
pub proof fn lemma_record_map(r: Record)
    ensures
        forall|n: Seq<char>| #[trigger]
            as_map(r).contains_key(n) ==> exists|i: int|
                0 <= i < r.len() && (#[trigger] r[i]).0 == n,
        once_each(r) ==> forall|i: int|
            0 <= i < r.len() ==> as_map(r).contains_key((#[trigger] r[i]).0) && as_map(r)[r[i].0]
                == r[i].1,
    decreases r.len(),
{
    if r.len() > 0 {
        let rest = r.drop_last();
        lemma_record_map(rest);
        assert(as_map(r) == as_map(rest).insert(r.last().0, r.last().1));
        assert forall|n: Seq<char>| #[trigger] as_map(r).contains_key(n) implies exists|i: int|
            0 <= i < r.len() && (#[trigger] r[i]).0 == n by {
            if n == r.last().0 {
                assert(r[r.len() - 1].0 == n);
            } else {
                assert(as_map(rest).contains_key(n));
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == n;
                assert(r[i].0 == n);
            }
        }
        if once_each(r) {
            assert(once_each(rest)) by {
                assert forall|i: int, j: int| 0 <= i < j < rest.len() implies (#[trigger] rest[i]).0
                    != (#[trigger] rest[j]).0 by {
                    assert(rest[i] == r[i]);
                    assert(rest[j] == r[j]);
                }
            }
            assert forall|i: int| 0 <= i < r.len() implies as_map(r).contains_key(
                (#[trigger] r[i]).0,
            ) && as_map(r)[r[i].0] == r[i].1 by {
                if i < rest.len() {
                    assert(rest[i] == r[i]);
                    assert(r[i].0 != r[r.len() - 1].0);
                }
            }
        }
    }
}

/// What the row of a group has under each name.
pub proof fn lemma_group_row(
    names: Seq<Seq<char>>,
    values: Seq<Value>,
    counted: Seq<Seq<char>>,
    said: Seq<Value>,
)
    requires
        values.len() == names.len(),
        said.len() == counted.len(),
        forall|a: int, b: int| 0 <= a < b < names.len() ==> names[a] != names[b],
        forall|a: int, b: int| 0 <= a < b < counted.len() ==> counted[a] != counted[b],
        forall|j: int, n: int|
            0 <= j < names.len() && 0 <= n < counted.len() ==> #[trigger] names[j]
                != #[trigger] counted[n],
    ensures
        ({
            let row = group_row(names, values, counted, said);
            &&& in_order(row)
            &&& forall|j: int|
                0 <= j < names.len() ==> as_map(row).contains_key(#[trigger] names[j]) && as_map(
                    row,
                )[names[j]] == values[j]
            &&& forall|n: int|
                0 <= n < counted.len() ==> as_map(row).contains_key(#[trigger] counted[n])
                    && as_map(row)[counted[n]] == said[n]
            &&& forall|name: Seq<char>| #[trigger]
                as_map(row).contains_key(name) ==> names.contains(name) || counted.contains(name)
        }),
{
    let first = Seq::new(names.len(), |c: int| (names[c], values[c]));
    let then = Seq::new(counted.len(), |n: int| (counted[n], said[n]));
    let inner = over(Seq::empty(), first);
    let row = over(inner, then);
    assert(row == group_row(names, values, counted, said));
    lemma_over_in_order(Seq::empty(), first);
    lemma_over_map(Seq::empty(), first);
    lemma_over_in_order(inner, then);
    lemma_over_map(inner, then);
    assert(once_each(first));
    assert(once_each(then));
    lemma_record_map(first);
    lemma_record_map(then);
    assert(as_map(inner) =~= as_map(first));
    assert forall|j: int| 0 <= j < names.len() implies as_map(row).contains_key(#[trigger] names[j])
        && as_map(row)[names[j]] == values[j] by {
        assert(first[j].0 == names[j]);
        if as_map(then).contains_key(names[j]) {
            let n = choose|n: int| 0 <= n < then.len() && (#[trigger] then[n]).0 == names[j];
            assert(names[j] != counted[n]);
        }
    }
    assert forall|n: int| 0 <= n < counted.len() implies as_map(row).contains_key(
        #[trigger] counted[n],
    ) && as_map(row)[counted[n]] == said[n] by {
        assert(then[n].0 == counted[n]);
    }
    assert forall|name: Seq<char>| #[trigger] as_map(row).contains_key(name) implies names.contains(
        name,
    ) || counted.contains(name) by {
        if as_map(then).contains_key(name) {
            let n = choose|n: int| 0 <= n < then.len() && (#[trigger] then[n]).0 == name;
            assert(counted[n] == name);
        } else {
            let j = choose|j: int| 0 <= j < first.len() && (#[trigger] first[j]).0 == name;
            assert(names[j] == name);
        }
    }
}

} // verus!
