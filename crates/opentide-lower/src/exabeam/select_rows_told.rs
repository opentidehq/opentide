//! That a row of the `map` is what `results` says the statement makes of its row.
//!
//! Only ghost code: a normal build has none of it.
use opentide_exabeam::statements::{Selected, Shows, Statement};
use opentide_semantics::env::{Scope, Table, Tuple, as_map};
use opentide_semantics::json::{self as formal};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::text::decimal;
use opentide_semantics::value::{Record, Text, Value, below, column, in_order, one, over};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::column::Shown;
use super::column::{Column, names_of};
use super::extracted_told::{lemma_each_set, lemma_fits_there, lemma_gives_there, lemma_reads_map};
use super::given::{
    How, May, all_in_order, given, is_below, is_read, knows, lemma_given_boxed,
    lemma_given_dressed, lemma_given_step, lemma_given_wider, lemma_part_is_below,
    lemma_same_names, lowers, place_of, row_alone, rows_of, setting, sorts, steps, then,
};
use super::meaning::{self, Asked, Named, field_of, value_of};
use super::names_told::{asked_of, lemma_asked};
use super::place::Lower;
use super::results::{self, Known, Row, Setting, asked, asked_names};
use super::select::{
    Listed, apart, column_want, is_set, keeps, listed_from, listed_name, name_among, projected,
    read_want, shown_value,
};
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Term};
use crate::made::nodes::{is_node, lemma_box_says, lemma_map_says, pairs_say};
use crate::made::{each, each_pair, lemma_there, pair, says_plan, says_term};
use crate::told::applied::{
    lemma_column_there, lemma_keys, lemma_less_map, lemma_less_over, lemma_over_in_order,
    lemma_over_map, lemma_staying_less, less, not_listed,
};
use crate::told::rows::{lemma_map_tells, set_on, within};
use crate::told::{gives, worth};
use crate::words::{BoxRows, OnFailure};

use super::select_asked_told::*;
use super::select_each_told::*;
use super::select_node_told::*;
use super::select_sort_told::*;
use super::select_told::*;

verus! {

/// What a query is asked tells of one listed column.
pub proof fn lemma_tells_one(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    q: Asked,
    p: int,
)
    requires
        0 <= p < out.len(),
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        q.shown == names_of(of.shown.names@),
        q.closed == of.shown.closed,
        q.before == super::column::before_of(of.shown.before),
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
        !results::has_own_name(asked_names(k), columns),
    ensures
        out[p].name@ == listed_name(q, columns, src[p]),
        results::name_of(q, columns, src[p]) is Some ==> results::value_shown(q, columns, src[p])
            == shown_value(q, out[p], results::shows_all(columns) && aliased[p]),
{
    let i = src[p];
    assert(0 <= i < columns.len() && listed_as(of, columns, i, out[p]));
    lemma_same_names(asked_names(k), q, columns);
    assert(out[p].name@ == listed_name(asked_names(k), columns, i));
    if results::name_of(q, columns, i) is Some {
        lemma_listed_value(of, k, columns, q, out[p], i);
    }
}

/// What a query is asked of tells of the columns that are listed.
#[verifier::spinoff_prover]
pub proof fn lemma_tells_of(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    q: Asked,
)
    requires
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
        !results::has_own_name(asked_names(k), columns),
    ensures
        tells_of(
            q,
            columns,
            out,
            src,
            Seq::new(out.len(), |m: int| results::shows_all(columns) && aliased[m]),
        ),
{
    hide(read);
    hide(listed_name);
    let beside = Seq::new(out.len(), |m: int| results::shows_all(columns) && aliased[m]);
    lemma_asked_by(of, k, q);
    assert(out.len() == src.len() && aliased.len() == out.len()) by {
        reveal(read);
    }
    assert forall|p: int| 0 <= p < out.len() implies {
        &&& out[p].name@ == listed_name(q, columns, #[trigger] src[p])
        &&& results::name_of(q, columns, src[p]) is Some ==> results::value_shown(
            q,
            columns,
            src[p],
        ) == shown_value(q, out[p], beside[p])
    } by {
        lemma_tells_one(of, k, columns, out, aliased, src, q, p);
    }
}

/// A row of a `map` of these has every column of the statement, and no other name of a
/// query is set.
#[verifier::spinoff_prover]
pub proof fn lemma_row_values(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    set0: Seq<(String, Term)>,
    first: Seq<spec_fn(Asked) -> Value>,
    kept: Seq<String>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Option<Seq<Text>>,
    s: Setting,
    row: Record,
    order_len: int,
    after: Record,
)
    requires
        knows(*of.shown, k),
        !results::has_own_name(asked_names(k), columns),
        !results::clash(asked_names(k), columns),
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
        read(of, columns, out, aliased, src, columns.len() as int),
        projected(
            of,
            out,
            Seq::new(out.len(), |m: int| results::shows_all(columns) && aliased[m]),
            out.len() as int,
            set0,
            first,
            kept,
        ),
        sorting(of, out, set0, first, order_len, set, wants),
        keep == if results::shows_all(columns) {
            None::<Seq<Text>>
        } else {
            Some(kept.map_values(|s: String| s@))
        },
        in_order(row),
        mapped_row(row, keep, set, wants, asked(s, k, row), after),
    ensures
        plain_names(out),
        in_order(after),
        tells_of(
            asked(s, k, row),
            columns,
            out,
            src,
            Seq::new(out.len(), |m: int| results::shows_all(columns) && aliased[m]),
        ),
        forall|m: int|
            0 <= m < out.len() ==> results::has(
                after,
                (#[trigger] out[m]).name@,
                shown_value(asked(s, k, row), out[m], results::shows_all(columns) && aliased[m]),
            ),
        results::has_all(
            after,
            results::names_of(asked(s, k, row), columns),
            shown_values(asked(s, k, row), columns, after),
        ),
        forall|p: int|
            0 <= p < set.len() ==> results::hidden((#[trigger] set[p]).0@) || results::is_named(
                results::names_of(asked(s, k, row), columns),
                set[p].0@,
            ),
        forall|m: int|
            0 <= m < out.len() ==> results::hidden((#[trigger] out[m]).name@) || results::is_named(
                results::names_of(asked(s, k, row), columns),
                out[m].name@,
            ),
        results::has_nameless(
            after,
            columns,
            results::names_of(asked(s, k, row), columns),
            shown_values(asked(s, k, row), columns, after),
        ),
        forall|p: int|
            0 <= p < set.len() ==> results::has(
                after,
                (#[trigger] set[p]).0@,
                (wants[p])(asked(s, k, row)),
            ),
        forall|name: Text| #[trigger]
            as_map(after).contains_key(name) ==> (exists|p: int|
                0 <= p < set.len() && (#[trigger] set[p]).0@ == name) || match keep {
                Some(names) => names.contains(name),
                None => true,
            },
        forall|name: Text|
            (forall|p: int| 0 <= p < set.len() ==> (#[trigger] set[p]).0@ != name) && (
            keep matches Some(names) ==> names.contains(name)) ==> #[trigger] results::same_at(
                after,
                row,
                name,
            ),
{
    let q = asked(s, k, row);
    let beside = Seq::new(out.len(), |m: int| results::shows_all(columns) && aliased[m]);
    lemma_names_plain(of, k, columns, out, aliased, src);
    lemma_asked_by(of, k, q);
    lemma_same_names(asked_names(k), q, columns);
    lemma_tells_of(of, k, columns, out, aliased, src, q);
    lemma_row_has(row, keep, set, wants, q, after);
    lemma_columns_there(
        of,
        out,
        beside,
        set0,
        first,
        kept,
        order_len,
        set,
        wants,
        keep,
        q,
        row,
        after,
    );
    assert forall|m: int| 0 <= m < out.len() implies results::has(
        after,
        (#[trigger] out[m]).name@,
        shown_value(q, out[m], results::shows_all(columns) && aliased[m]),
    ) by {
        assert(beside[m] == (results::shows_all(columns) && aliased[m]));
    }
    lemma_has_all(of, k, columns, out, aliased, src, beside, q, after);
    assert(src.len() == out.len());
    assert forall|p: int| 0 <= p < out.len() implies 0 <= #[trigger] src[p] < columns.len() by {}
    lemma_set_names(of, k, columns, out, aliased, src, set0, first, order_len, set, wants, q);
    lemma_nameless_there(q, columns, after);
}

/// The names that no column has and that are not the module's own have what they had.
pub proof fn lemma_star_others(
    row: Record,
    after: Record,
    set: Seq<(String, Term)>,
    keep: Option<Seq<Text>>,
    names: Seq<Option<Text>>,
)
    requires
        keep is None,
        forall|p: int|
            0 <= p < set.len() ==> results::hidden((#[trigger] set[p]).0@) || results::is_named(
                names,
                set[p].0@,
            ),
        forall|name: Text|
            (forall|p: int| 0 <= p < set.len() ==> (#[trigger] set[p]).0@ != name) && (
            keep matches Some(names) ==> names.contains(name)) ==> #[trigger] results::same_at(
                after,
                row,
                name,
            ),
    ensures
        forall|name: Text|
            !results::hidden(name) && !names.contains(Some(name)) ==> #[trigger] results::same_at(
                after,
                row,
                name,
            ),
{
    assert forall|name: Text|
        !results::hidden(name) && !names.contains(Some(name)) implies #[trigger] results::same_at(
        after,
        row,
        name,
    ) by {
        assert forall|p: int| 0 <= p < set.len() implies (#[trigger] set[p]).0@ != name by {
            assert(results::hidden(set[p].0@) || names.contains(Some(set[p].0@)));
        }
    }
}

/// A row with every column is placed by what the fields of the order read of it.
pub proof fn lemma_star_places(
    k: Known,
    columns: Seq<Selected>,
    order: Seq<(String, Option<bool>)>,
    shown: Shown,
    by: Seq<Column>,
    s: Setting,
    after: Record,
    place: Seq<Value>,
    fields: Seq<(String, Option<bool>)>,
)
    requires
        fields == order,
        by.len() == order.len(),
        forall|m: int|
            0 <= m < order.len() ==> read_after(shown, order[m].0@, (#[trigger] by[m]).means()),
        knows(shown, results::selected(k, columns, false)),
        place == place_of(s.env, sorts(by), Row { row: after, place: place }.row),
    ensures
        place.len() == fields.len(),
        forall|n: int|
            0 <= n < fields.len() ==> #[trigger] place[n] == results::read_there(
                asked(s, results::selected(k, columns, false), after),
                fields[n].0@,
            ),
{
    assert(place.len() == fields.len());
    assert forall|n: int| 0 <= n < fields.len() implies #[trigger] place[n] == results::read_there(
        asked(s, results::selected(k, columns, false), after),
        fields[n].0@,
    ) by {
        let there = asked(s, results::selected(k, columns, false), after);
        assert(read_after(shown, order[n].0@, by[n].means()));
        assert(there.shown == names_of(shown.names@) && there.closed == shown.closed);
        assert(by[n].means() == field_of(there, order[n].0@));
        assert(place[n] == value_of(row_alone(s.env, after), by[n].means()));
    }
}

/// The same, where the statement shows the columns of the row too.
#[verifier::spinoff_prover]
pub proof fn lemma_row_made_star(
    of: Lower<'_, '_>,
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    order: Seq<(String, Option<bool>)>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    set0: Seq<(String, Term)>,
    first: Seq<spec_fn(Asked) -> Value>,
    kept: Seq<String>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    shown: Shown,
    by: Seq<Column>,
    keep: Option<Seq<Text>>,
    s: Setting,
    row: Record,
    made: Row,
)
    requires
        knows(*of.shown, k),
        results::order_fields(stmt) == order,
        !results::has_own_name(asked_names(k), columns),
        !results::clash(asked_names(k), columns),
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
        read(of, columns, out, aliased, src, columns.len() as int),
        projected(
            of,
            out,
            Seq::new(out.len(), |m: int| results::shows_all(columns) && aliased[m]),
            out.len() as int,
            set0,
            first,
            kept,
        ),
        sorting(of, out, set0, first, order.len() as int, set, wants),
        by.len() == order.len(),
        results::shows_all(columns) ==> forall|m: int|
            0 <= m < order.len() ==> read_after(shown, order[m].0@, (#[trigger] by[m]).means()),
        !results::shows_all(columns) ==> forall|m: int|
            0 <= m < order.len() ==> sorts_by(
                of,
                out,
                order[m].0@,
                (#[trigger] by[m]).means(),
                set,
                wants,
            ),
        knows(shown, results::selected(k, columns, false)),
        keep == if results::shows_all(columns) {
            None::<Seq<Text>>
        } else {
            Some(kept.map_values(|s: String| s@))
        },
        in_order(row),
        mapped_row(row, keep, set, wants, asked(s, k, row), made.row),
        made.place == place_of(s.env, sorts(by), made.row),
        results::shows_all(columns),
    ensures
        results::is_made_of(s, k, stmt, columns, Seq::empty(), row, made),
{
    hide(read);
    hide(projected);
    hide(sorting);
    hide(sorts_by);
    let q = asked(s, k, row);
    let after = made.row;
    let names = results::names_of(q, columns);
    let values = shown_values(q, columns, after);
    let fields = results::order_fields(stmt);
    lemma_row_values(
        of,
        k,
        columns,
        out,
        aliased,
        src,
        set0,
        first,
        kept,
        set,
        wants,
        keep,
        s,
        row,
        order.len() as int,
        made.row,
    );
    lemma_star_others(row, after, set, keep, names);
    assert(made.place.len() == fields.len());
    lemma_star_places(k, columns, order, shown, by, s, after, made.place, fields);
    assert(values.len() == columns.len());
    assert forall|i: int|
        0 <= i < columns.len() && !((#[trigger] columns[i]).shows is Star) implies values[i]
        == results::value_shown(q, columns, i) by {}
}

/// A row with no name but those of the columns, and of the module, has only these.
pub proof fn lemma_listed_only(
    out: Seq<Listed>,
    kept: Seq<String>,
    set: Seq<(String, Term)>,
    keep: Option<Seq<Text>>,
    after: Record,
    names: Seq<Option<Text>>,
    values: Seq<Value>,
)
    requires
        keep == Some(kept.map_values(|s: String| s@)),
        results::has_all(after, names, values),
        in_order(after),
        forall|j: int|
            0 <= j < kept.len() ==> name_among(out, out.len() as int, (#[trigger] kept[j])@),
        forall|m: int|
            0 <= m < out.len() ==> results::hidden((#[trigger] out[m]).name@) || results::is_named(
                names,
                out[m].name@,
            ),
        forall|p: int|
            0 <= p < set.len() ==> results::hidden((#[trigger] set[p]).0@) || results::is_named(
                names,
                set[p].0@,
            ),
        forall|name: Text| #[trigger]
            as_map(after).contains_key(name) ==> (exists|p: int|
                0 <= p < set.len() && (#[trigger] set[p]).0@ == name) || match keep {
                Some(names) => names.contains(name),
                None => true,
            },
    ensures
        results::has_only(after, names, values),
{
    assert(results::has_only(after, names, values)) by {
        assert forall|name: Text| #[trigger]
            as_map(after).contains_key(name) implies results::hidden(name) || results::is_before(
            name,
        ) || results::is_named(names, name) by {
            if exists|p: int| 0 <= p < set.len() && (#[trigger] set[p]).0@ == name {
                let p = choose|p: int| 0 <= p < set.len() && (#[trigger] set[p]).0@ == name;
                assert(results::hidden(set[p].0@) || results::is_named(names, set[p].0@));
            } else {
                let listed = keep->0;
                assert(listed.contains(name));
                let j = choose|j: int| 0 <= j < listed.len() && listed[j] == name;
                assert(kept[j]@ == name);
                assert(name_among(out, out.len() as int, kept[j]@));
                let n = choose|n: int| 0 <= n < out.len() && kept[j]@ == (#[trigger] out[n]).name@;
                assert(results::hidden(out[n].name@) || results::is_named(names, out[n].name@));
            }
        }
    }
}

/// A row with the columns listed is placed as each field of the order asks.
pub proof fn lemma_listed_places(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    order: Seq<(String, Option<bool>)>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    by: Seq<Column>,
    q: Asked,
    row: Record,
    after: Record,
    place: Seq<Value>,
    fields: Seq<(String, Option<bool>)>,
)
    requires
        fields == order,
        by.len() == order.len(),
        !results::shows_all(columns),
        !results::has_own_name(q, columns),
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        q.row == row,
        tells_of(
            q,
            columns,
            out,
            src,
            Seq::new(out.len(), |m: int| results::shows_all(columns) && aliased[m]),
        ),
        forall|m: int|
            0 <= m < out.len() ==> results::has(
                after,
                (#[trigger] out[m]).name@,
                shown_value(q, out[m], results::shows_all(columns) && aliased[m]),
            ),
        forall|p: int|
            0 <= p < set.len() ==> results::has(after, (#[trigger] set[p]).0@, (wants[p])(q)),
        forall|m: int|
            0 <= m < order.len() ==> sorts_by(
                of,
                out,
                order[m].0@,
                (#[trigger] by[m]).means(),
                set,
                wants,
            ),
        place == place_of(q.env, sorts(by), after),
    ensures
        place.len() == fields.len(),
        forall|n: int|
            0 <= n < fields.len() ==> results::is_sorted_by(
                q,
                columns,
                shown_values(q, columns, after),
                (#[trigger] fields[n]).0@,
                |field: Named, v: Value| v == value_of(q, field),
                place[n],
            ),
{
    let beside = Seq::new(out.len(), |m: int| results::shows_all(columns) && aliased[m]);
    assert(place.len() == fields.len());
    assert forall|m: int| 0 <= m < out.len() implies !#[trigger] beside[m] by {}
    assert forall|m: int| 0 <= m < out.len() implies results::has(
        after,
        (#[trigger] out[m]).name@,
        shown_value(q, out[m], beside[m]),
    ) by {
        assert(beside[m] == (results::shows_all(columns) && aliased[m]));
    }
    assert forall|n: int| 0 <= n < fields.len() implies results::is_sorted_by(
        q,
        columns,
        shown_values(q, columns, after),
        (#[trigger] fields[n]).0@,
        |field: Named, v: Value| v == value_of(q, field),
        place[n],
    ) by {
        assert(sorts_by(of, out, order[n].0@, by[n].means(), set, wants));
        assert(place[n] == value_of(row_alone(q.env, after), by[n].means()));
        lemma_sorted_place(
            of,
            k,
            columns,
            out,
            aliased,
            src,
            beside,
            q,
            row,
            order[n].0@,
            by[n].means(),
            set,
            wants,
            after,
        );
    }
}

/// A row with only the columns listed, placed as the order asks, is made of the row read.
pub proof fn lemma_listed_made(
    s: Setting,
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    row: Record,
    made: Row,
)
    requires
        !results::shows_all(columns),
        results::has_only(
            made.row,
            results::names_of(asked(s, k, row), columns),
            shown_values(asked(s, k, row), columns, made.row),
        ),
        results::has_nameless(
            made.row,
            columns,
            results::names_of(asked(s, k, row), columns),
            shown_values(asked(s, k, row), columns, made.row),
        ),
        made.place.len() == results::order_fields(stmt).len(),
        forall|n: int|
            0 <= n < results::order_fields(stmt).len() ==> results::is_sorted_by(
                asked(s, k, row),
                columns,
                shown_values(asked(s, k, row), columns, made.row),
                (#[trigger] results::order_fields(stmt)[n]).0@,
                |field: Named, v: Value| v == value_of(asked(s, k, row), field),
                made.place[n],
            ),
    ensures
        results::is_made_of(s, k, stmt, columns, Seq::empty(), row, made),
{
    let q = asked(s, k, row);
    let values = shown_values(q, columns, made.row);
    assert(values.len() == columns.len());
    assert forall|i: int|
        0 <= i < columns.len() && !((#[trigger] columns[i]).shows is Star) implies values[i]
        == results::value_shown(q, columns, i) by {}
}

/// Every name that is kept is that of a listed column.
pub proof fn lemma_kept_listed(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    beside: Seq<bool>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    kept: Seq<String>,
)
    requires
        projected(of, out, beside, out.len() as int, set, wants, kept),
    ensures
        forall|j: int|
            0 <= j < kept.len() ==> name_among(out, out.len() as int, (#[trigger] kept[j])@),
{
}

/// Every column that is set has, on a row, what is wanted of it.
pub proof fn lemma_all_set(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    first: Seq<(String, Term)>,
    firsts: Seq<spec_fn(Asked) -> Value>,
    n: int,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
)
    requires
        sorting(of, out, first, firsts, n, set, wants),
    ensures
        wants.len() == set.len(),
        forall|p: int| 0 <= p < set.len() ==> is_set(of, (#[trigger] set[p]).1, wants[p]),
{
}

/// The same, where the statement shows its columns only.
#[verifier::spinoff_prover]
pub proof fn lemma_row_made_listed(
    of: Lower<'_, '_>,
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    order: Seq<(String, Option<bool>)>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    set0: Seq<(String, Term)>,
    first: Seq<spec_fn(Asked) -> Value>,
    kept: Seq<String>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    shown: Shown,
    by: Seq<Column>,
    keep: Option<Seq<Text>>,
    s: Setting,
    row: Record,
    made: Row,
)
    requires
        knows(*of.shown, k),
        results::order_fields(stmt) == order,
        !results::has_own_name(asked_names(k), columns),
        !results::clash(asked_names(k), columns),
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
        read(of, columns, out, aliased, src, columns.len() as int),
        projected(
            of,
            out,
            Seq::new(out.len(), |m: int| results::shows_all(columns) && aliased[m]),
            out.len() as int,
            set0,
            first,
            kept,
        ),
        sorting(of, out, set0, first, order.len() as int, set, wants),
        by.len() == order.len(),
        results::shows_all(columns) ==> forall|m: int|
            0 <= m < order.len() ==> read_after(shown, order[m].0@, (#[trigger] by[m]).means()),
        !results::shows_all(columns) ==> forall|m: int|
            0 <= m < order.len() ==> sorts_by(
                of,
                out,
                order[m].0@,
                (#[trigger] by[m]).means(),
                set,
                wants,
            ),
        knows(shown, results::selected(k, columns, false)),
        keep == if results::shows_all(columns) {
            None::<Seq<Text>>
        } else {
            Some(kept.map_values(|s: String| s@))
        },
        in_order(row),
        mapped_row(row, keep, set, wants, asked(s, k, row), made.row),
        made.place == place_of(s.env, sorts(by), made.row),
        !results::shows_all(columns),
    ensures
        results::is_made_of(s, k, stmt, columns, Seq::empty(), row, made),
{
    hide(read);
    hide(projected);
    hide(sorting);
    hide(sorts_by);
    let q = asked(s, k, row);
    let after = made.row;
    let names = results::names_of(q, columns);
    let values = shown_values(q, columns, after);
    let fields = results::order_fields(stmt);
    lemma_row_values(
        of,
        k,
        columns,
        out,
        aliased,
        src,
        set0,
        first,
        kept,
        set,
        wants,
        keep,
        s,
        row,
        order.len() as int,
        made.row,
    );
    lemma_kept_listed(
        of,
        out,
        Seq::new(out.len(), |m: int| results::shows_all(columns) && aliased[m]),
        set0,
        first,
        kept,
    );
    lemma_listed_only(out, kept, set, keep, after, names, values);
    lemma_same_names(asked_names(k), q, columns);
    assert(made.place.len() == fields.len());
    lemma_listed_places(
        of,
        k,
        columns,
        order,
        out,
        aliased,
        src,
        set,
        wants,
        by,
        q,
        row,
        after,
        made.place,
        fields,
    );
    lemma_listed_made(s, k, stmt, columns, row, made);
}

/// A row of a `map` of these is what the statement makes of the row that was read.
pub proof fn lemma_row_made(
    of: Lower<'_, '_>,
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    order: Seq<(String, Option<bool>)>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    set0: Seq<(String, Term)>,
    first: Seq<spec_fn(Asked) -> Value>,
    kept: Seq<String>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    shown: Shown,
    by: Seq<Column>,
    keep: Option<Seq<Text>>,
    s: Setting,
    row: Record,
    made: Row,
)
    requires
        knows(*of.shown, k),
        results::order_fields(stmt) == order,
        !results::has_own_name(asked_names(k), columns),
        !results::clash(asked_names(k), columns),
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
        read(of, columns, out, aliased, src, columns.len() as int),
        projected(
            of,
            out,
            Seq::new(out.len(), |m: int| results::shows_all(columns) && aliased[m]),
            out.len() as int,
            set0,
            first,
            kept,
        ),
        sorting(of, out, set0, first, order.len() as int, set, wants),
        by.len() == order.len(),
        results::shows_all(columns) ==> forall|m: int|
            0 <= m < order.len() ==> read_after(shown, order[m].0@, (#[trigger] by[m]).means()),
        !results::shows_all(columns) ==> forall|m: int|
            0 <= m < order.len() ==> sorts_by(
                of,
                out,
                order[m].0@,
                (#[trigger] by[m]).means(),
                set,
                wants,
            ),
        knows(shown, results::selected(k, columns, false)),
        keep == if results::shows_all(columns) {
            None::<Seq<Text>>
        } else {
            Some(kept.map_values(|s: String| s@))
        },
        in_order(row),
        mapped_row(row, keep, set, wants, asked(s, k, row), made.row),
        made.place == place_of(s.env, sorts(by), made.row),
    ensures
        results::is_made_of(s, k, stmt, columns, Seq::empty(), row, made),
{
    if results::shows_all(columns) {
        lemma_row_made_star(
            of,
            k,
            stmt,
            columns,
            order,
            out,
            aliased,
            src,
            set0,
            first,
            kept,
            set,
            wants,
            shown,
            by,
            keep,
            s,
            row,
            made,
        );
    } else {
        lemma_row_made_listed(
            of,
            k,
            stmt,
            columns,
            order,
            out,
            aliased,
            src,
            set0,
            first,
            kept,
            set,
            wants,
            shown,
            by,
            keep,
            s,
            row,
            made,
        );
    }
}

/// A column that stays has, where a query is asked, the value that the column has.
pub proof fn lemma_stays(of: Lower<'_, '_>, listed: Listed, beside: bool, q: Asked)
    requires
        keeps(of, listed, beside),
        q.shown == names_of(of.shown.names@),
        q.closed == of.shown.closed,
        q.before == super::column::before_of(of.shown.before),
    ensures
        value_of(q, listed.from.means()) == shown_value(q, listed, beside),
{
}

} // verus!
