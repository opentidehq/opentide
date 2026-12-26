//! What is proved of `each_row`: it gives the rows that `results` says, with what a
//! later `LIMIT` sorts them by.
//!
//! Only ghost code: a normal build has none of it.
use opentide_exabeam::statements::{Selected, Shows, Stage, Statement};
use opentide_semantics::env::{Env, Scope, Table, Tuple, as_map};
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
use super::later::reads_later;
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
use super::select_before_told::*;
use super::select_node_told::*;
use super::select_rows_told::*;
use super::select_sort_told::*;
use super::select_told::*;

verus! {

// ---- A `SELECT`
/// A statement that does not group shows no function of rows.
pub proof fn lemma_no_function(stmt: Statement, columns: Seq<Selected>)
    requires
        results::listed_columns(stmt) == Some(columns),
        !results::groups(stmt),
    ensures
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
{
}

/// The columns that a `map` keeps: none where the statement shows those of the row too.
pub open spec fn kept_of(columns: Seq<Selected>, kept: Seq<String>) -> Option<Seq<String>> {
    if results::shows_all(columns) {
        None
    } else {
        Some(kept)
    }
}

/// What a row is made into, where the statement says its columns and these stages come
/// behind it.
pub open spec fn made_rel(
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    later: Seq<Stage>,
) -> spec_fn(Setting, Record, Row) -> bool {
    |s: Setting, row: Record, after: Row|
        results::is_made_of(
            s,
            k,
            stmt,
            columns,
            later,
            row,
            after,
        )
}

/// Each row that the `map` of `each_row` makes is what the statement makes of its row.
pub proof fn lemma_rows_made(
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
    how: How,
    into: Seq<Named>,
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
        into == sorts(by),
    ensures
        forall|w: World, at: Scope, row: Record, after: Record|
            is_read(how, w, at) && in_order(row) && #[trigger] mapped_row(
                row,
                kept_names(kept_of(columns, kept)),
                set,
                wants,
                asked(setting(how, w, at), k, row),
                after,
            ) ==> made_rel(k, stmt, columns, Seq::empty())(
                setting(how, w, at),
                row,
                Row { row: after, place: place_of(w.env, into, after) },
            ),
{
    let keep = kept_of(columns, kept);
    assert forall|w: World, at: Scope, row: Record, after: Record|
        is_read(how, w, at) && in_order(row) && #[trigger] mapped_row(
            row,
            kept_names(keep),
            set,
            wants,
            asked(setting(how, w, at), k, row),
            after,
        ) implies made_rel(k, stmt, columns, Seq::empty())(
        setting(how, w, at),
        row,
        Row { row: after, place: place_of(w.env, into, after) },
    ) by {
        if true {
            let s = setting(how, w, at);
            assert(s.env == w.env);
            lemma_row_made(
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
                kept_names(keep),
                s,
                row,
                Row { row: after, place: place_of(w.env, into, after) },
            );
        }
    }
}

/// Whether what sorts by a column reads none that a box of column names sets.
pub open spec fn reads_no_names(of: Named) -> bool {
    of.unsaid is Some || of.other is None && !meaning::starts(of.name, "$names"@)
}

/// Such a column has the same value once that box has been asked.
proof fn lemma_same_value(e: Env, of: Named, a: Record, b: Record)
    requires
        reads_no_names(of),
        same_but_names(a, b),
    ensures
        value_of(row_alone(e, a), of) == value_of(row_alone(e, b), of),
{
    if of.unsaid is None {
        lemma_renamed_column(a, b, of.name);
    }
}

/// Rows that differ in the column of that box alone read the same under another name.
pub proof fn lemma_renamed_column(a: Record, b: Record, name: Text)
    requires
        !meaning::starts(name, "$names"@),
        same_but_names(a, b),
    ensures
        column(Value::Map(a), name) == column(Value::Map(b), name),
{
    reveal_strlit("$names");
    assert forall|key: Text| !meaning::starts(key, "$names"@) implies #[trigger] results::same_at(
        a,
        b,
        key,
    ) by {
        if key == "$names"@ {
            assert(key.take(6) =~= "$names"@);
        }
    }
    lemma_same_column(a, b, name, "$names"@);
}

/// A row that the statement makes stays one when a box of column names is asked of it.
proof fn lemma_made_renamed(
    s: Setting,
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    later: Seq<Stage>,
    order: Seq<(String, Option<bool>)>,
    shown: Shown,
    by: Seq<Column>,
    row: Record,
    mid: Row,
    out: Row,
)
    requires
        !results::has_own_name(asked_names(k), columns),
        !results::clash(asked_names(k), columns),
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
        results::order_fields(stmt) == order,
        by.len() == order.len(),
        results::shows_all(columns) ==> forall|m: int|
            0 <= m < order.len() ==> read_after(shown, order[m].0@, (#[trigger] by[m]).means()),
        results::shows_all(columns) ==> knows(shown, results::selected(k, columns, false)),
        !results::shows_all(columns) ==> forall|m: int|
            0 <= m < order.len() ==> reads_no_names((#[trigger] by[m]).means()),
        results::is_made_of(s, k, stmt, columns, later, row, mid),
        same_but_names(mid.row, out.row),
        mid.place == place_of(s.env, sorts(by), mid.row),
        out.place == place_of(s.env, sorts(by), out.row),
    ensures
        results::is_made_of(s, k, stmt, columns, later, row, out),
{
    reveal_strlit("$");
    reveal_strlit("$names");
    reveal_strlit("$before");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    reveal_strlit("$before$time");
    reveal_strlit("$before$arrived");
    let q = results::asked(s, k, row);
    let names = results::names_of(q, columns);
    let fields = results::order_fields(stmt);
    let star = results::shows_all(columns);
    lemma_same_names(asked_names(k), q, columns);
    assert(results::hidden("$names"@)) by {
        let n = "$names"@;
        assert(n[1] == 'n');
        assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i' && "$source"@[1] == 's');
        if results::is_before(n) {
            assert(n.take(7).len() == 7);
        }
    }
    let values = choose|values: Seq<Value>|
        #![trigger values.len()]
        {
            &&& values.len() == columns.len()
            &&& forall|i: int|
                0 <= i < columns.len() && !((#[trigger] columns[i]).shows is Star) ==> values[i]
                    == results::value_shown(q, columns, i)
            &&& if star {
                &&& results::has_all(mid.row, names, values)
                &&& forall|name: Text|
                    !results::hidden(name) && !results::is_named(names, name)
                        ==> #[trigger] results::same_at(mid.row, row, name)
            } else {
                results::has_only(mid.row, names, values)
            }
            &&& results::has_nameless(mid.row, columns, names, values)
            &&& results::carries(k, stmt, later) ==> results::has_before(
                mid.row,
                row,
                k,
                results::selected(k, columns, true),
                later,
            )
            &&& mid.place.len() == fields.len()
            &&& !star ==> forall|n: int|
                0 <= n < fields.len() ==> results::is_sorted_by(
                    q,
                    columns,
                    values,
                    (#[trigger] fields[n]).0@,
                    |field: Named, v: Value| v == value_of(q, field),
                    mid.place[n],
                )
        };
    assert(results::has_all(out.row, names, values)) by {
        assert(results::has_all(mid.row, names, values));
        assert forall|i: int| 0 <= i < names.len() && !results::is_again(names, i) implies ((
        #[trigger] names[i]) matches Some(name) ==> results::has(out.row, name, values[i])) by {
            if let Some(name) = names[i] {
                assert(results::name_of(asked_names(k), columns, i) == names[i]);
                assert(!meaning::starts(name, "$"@));
                if meaning::starts(name, "$names"@) {
                    assert(name.take(1) =~= name.take(6).take(1));
                    assert(name.take(1) =~= "$"@);
                }
                lemma_renamed_column(mid.row, out.row, name);
                assert(results::has(mid.row, name, values[i]));
            }
        }
    }
    if star {
        assert forall|name: Text|
            !results::hidden(name) && !results::is_named(names, name) implies #[trigger] results::same_at(
            out.row,
            row,
            name,
        ) by {
            assert(results::same_at(mid.row, row, name));
            assert(results::same_at(mid.row, out.row, name));
        }
    } else {
        assert forall|name: Text| #[trigger] as_map(out.row).contains_key(name) implies results::hidden(
            name,
        ) || results::is_before(name) || results::is_named(names, name) by {
            if !results::hidden(name) {
                assert(results::same_at(mid.row, out.row, name));
                assert(as_map(mid.row).contains_key(name));
            }
        }
    }
    assert forall|i: int|
        0 <= i < columns.len() && results::is_made(#[trigger] columns[i]) && names[i] is None
            implies exists|name: Text| #[trigger]
        results::hidden(name) && results::has(out.row, name, values[i]) by {
        assert(!(columns[i].shows is Star));
        assert(values[i] == results::value_shown(q, columns, i));
        lemma_hidden_absent(out.row);
    }
    if results::carries(k, stmt, later) {
        let left = results::selected(k, columns, true);
        assert(results::has_before(out.row, row, k, left, later)) by {
            assert forall|name: Text| #[trigger]
                reads_later(later, name) && meaning::last_named(left.shown, meaning::lower(name))
                    is None implies {
                let of = meaning::field_among(k.shown, name);
                results::has(
                    out.row,
                    meaning::before_name(of.name),
                    one(column(Value::Map(row), of.name)),
                )
            } by {
                let of = meaning::field_among(k.shown, name);
                let carried = meaning::before_name(of.name);
                lemma_before_named(of.name);
                if meaning::starts(carried, "$names"@) {
                    assert(carried.take(7)[1] == carried[1]);
                    assert(carried.take(6)[1] == carried[1]);
                }
                lemma_renamed_column(mid.row, out.row, carried);
            }
        }
    }
    if star {
        lemma_star_places(k, columns, order, shown, by, s, out.row, out.place, fields);
    } else {
        assert forall|n: int| 0 <= n < fields.len() implies results::is_sorted_by(
            q,
            columns,
            values,
            (#[trigger] fields[n]).0@,
            |field: Named, v: Value| v == value_of(q, field),
            out.place[n],
        ) by {
            assert(reads_no_names(by[n].means()));
            assert(sorts(by)[n] == by[n].means());
            lemma_same_value(s.env, by[n].means(), mid.row, out.row);
            assert(out.place[n] == mid.place[n]);
        }
    }
    assert(out.place.len() == fields.len());
}

/// Rows that are each made of those that may come, and then asked of a box of column
/// names, are rows that the statement selects.
pub proof fn lemma_each_wider(
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    order: Seq<(String, Option<bool>)>,
    shown: Shown,
    by: Seq<Column>,
    may: May,
    how: How,
    r: formal::Json,
    later: Seq<Stage>,
)
    requires
        results::listed_columns(stmt) == Some(columns),
        !results::groups(stmt),
        (stmt.select matches Some(select) && select.distinct) ==> results::shows_all(columns),
        !results::has_own_name(asked_names(k), columns),
        !results::clash(asked_names(k), columns),
        results::order_fields(stmt) == order,
        by.len() == order.len(),
        results::shows_all(columns) ==> forall|m: int|
            0 <= m < order.len() ==> read_after(shown, order[m].0@, (#[trigger] by[m]).means()),
        results::shows_all(columns) ==> knows(shown, results::selected(k, columns, false)),
        !results::shows_all(columns) ==> forall|m: int|
            0 <= m < order.len() ==> reads_no_names((#[trigger] by[m]).means()),
        given(
            r,
            how,
            sorts(by),
            then(then(may, each_of(made_rel(k, stmt, columns, later))), renaming(sorts(by))),
        ),
    ensures
        given(
            r,
            how,
            sorts(by),
            then(
                may,
                |s: Setting, before: Seq<Row>, rows: Seq<Row>|
                    results::is_selected(
                        s,
                        k,
                        stmt,
                        columns,
                        later,
                        before,
                        rows,
                    ),
            ),
        ),
{
    let goal = |s: Setting, before: Seq<Row>, rows: Seq<Row>|
        results::is_selected(
            s,
            k,
            stmt,
            columns,
            later,
            before,
            rows,
        );
    let rel = made_rel(k, stmt, columns, later);
    let made = then(may, each_of(rel));
    let got = then(made, renaming(sorts(by)));
    let wider = then(may, goal);
    lemma_no_function(stmt, columns);
    assert forall|s: Setting, rows: Seq<Row>| #[trigger] got(s, rows) implies wider(s, rows) by {
        let mid = choose|mid: Seq<Row>| #[trigger] made(s, mid) && renaming(sorts(by))(s, mid, rows);
        let before = choose|before: Seq<Row>| #[trigger] may(s, before) && each_of(rel)(s, before, mid);
        assert(renamed(s.env, sorts(by), mid, rows));
        assert(mid.len() == before.len());
        assert forall|i: int| 0 <= i < before.len() implies rel(s, before[i].row, #[trigger] rows[i]) by {
            assert(rel(s, before[i].row, mid[i]));
            assert(same_but_names(mid[i].row, rows[i].row));
            lemma_made_renamed(
                s,
                k,
                stmt,
                columns,
                later,
                order,
                shown,
                by,
                before[i].row,
                mid[i],
                rows[i],
            );
        }
        assert(each_of(rel)(s, before, rows));
        lemma_selected(k, stmt, columns, later, s, before, rows, rel);
        assert(may(s, before) && goal(s, before, rows));
    }
    lemma_given_wider(r, how, sorts(by), got, wider);
}

/// Rows of which each is made of one that was read are those that the statement selects.
pub proof fn lemma_selected(
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    later: Seq<Stage>,
    s: Setting,
    before: Seq<Row>,
    rows: Seq<Row>,
    rel: spec_fn(Setting, Record, Row) -> bool,
)
    requires
        !results::groups(stmt),
        (stmt.select matches Some(select) && select.distinct) ==> results::shows_all(columns),
        each_of(rel)(s, before, rows),
        forall|row: Record, after: Row| #[trigger]
            rel(s, row, after) ==> results::is_made_of(
                s,
                k,
                stmt,
                columns,
                later,
                row,
                after,
            ),
    ensures
        results::is_selected(s, k, stmt, columns, later, before, rows),
{
    assert forall|i: int| 0 <= i < before.len() implies results::is_made_of(
        s,
        k,
        stmt,
        columns,
        later,
        before[i].row,
        #[trigger] rows[i],
    ) by {
        assert(rel(s, before[i].row, rows[i]));
    }
}

/// What stands over the `map` of `each_row` gives rows that are each made so.
pub proof fn lemma_map_given(
    of: Lower<'_, '_>,
    k: Known,
    stmt: Statement,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    names: Seq<String>,
    by: Seq<Column>,
    input: formal::Json,
    node: formal::Json,
    placed: formal::Json,
    r: formal::Json,
    how: How,
    by_in: Seq<Named>,
    may: May,
    later: Seq<Stage>,
)
    requires
        given(input, how, by_in, may),
        knows(*of.shown, k),
        lowers(of, how),
        wants.len() == set.len(),
        forall|p: int| 0 <= p < set.len() ==> is_set(of, (#[trigger] set[p]).1, wants[p]),
        forall|w: World, at: Scope, row: Record, after: Record|
            is_read(how, w, at) && in_order(row) && #[trigger] mapped_row(
                row,
                kept_names(kept_of(columns, names)),
                set,
                wants,
                asked(setting(how, w, at), k, row),
                after,
            ) ==> made_rel(k, stmt, columns, later)(
                setting(how, w, at),
                row,
                Row { row: after, place: place_of(w.env, sorts(by), after) },
            ),
        if results::shows_all(columns) {
            is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))])
        } else {
            is_node(
                node,
                "map"@,
                seq![("input"@, input), ("set"@, each_pair(set)), ("keep"@, each(names))],
            )
        },
        crate::made::dressed(placed, node),
        forall|how: How, by: Seq<Named>, may: May| #[trigger]
            given(placed, how, by, may) && lowers(of, how) ==> given(
                r,
                how,
                by,
                then(may, renaming(by)),
            ),
    ensures
        given(
            r,
            how,
            sorts(by),
            then(then(may, each_of(made_rel(k, stmt, columns, later))), renaming(sorts(by))),
        ),
{
    let rel = made_rel(k, stmt, columns, later);
    let keep = kept_of(columns, names);
    let into = sorts(by);
    lemma_mapped(of, k, input, node, how, by_in, into, may, set, wants, keep, rel);
    let made = then(may, each_of(rel));
    lemma_given_dressed(placed, node, how, into, made);
    assert(given(placed, how, into, made));
}

/// The `map` of `each_row` and what stands over it give the rows of the statement.
pub proof fn lemma_each_row(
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
    names: Seq<String>,
    shown: Shown,
    by: Seq<Column>,
    input: formal::Json,
    node: formal::Json,
    placed: formal::Json,
    r: formal::Json,
    how: How,
    by_in: Seq<Named>,
    may: May,
    later: Seq<Stage>,
    cols: Seq<Text>,
    full: Seq<(String, Term)>,
)
    requires
        given(input, how, by_in, may),
        knows(*of.shown, k),
        lowers(of, how),
        results::listed_columns(stmt) == Some(columns),
        cols.no_duplicates(),
        with_before(cols, set, full),
        forall|i: int|
            0 <= i < cols.len() ==> is_set(
                of,
                (#[trigger] full[set.len() + i]).1,
                want_column(cols[i]),
            ),
        !results::carries(k, stmt, later) ==> cols.len() == 0,
        results::carries(k, stmt, later) ==> !results::shows_all(columns) && handed_on(
            cols,
            k,
            results::selected(k, columns, true),
            later,
        ),
        results::order_fields(stmt) == order,
        !results::groups(stmt),
        (stmt.select matches Some(select) && select.distinct) ==> results::shows_all(columns),
        !results::has_own_name(asked_names(k), columns),
        !results::clash(asked_names(k), columns),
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
        names == kept,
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
        if results::shows_all(columns) {
            is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(full))])
        } else {
            is_node(
                node,
                "map"@,
                seq![("input"@, input), ("set"@, each_pair(full)), ("keep"@, each(names))],
            )
        },
        crate::made::dressed(placed, node),
        forall|how: How, by: Seq<Named>, may: May| #[trigger]
            given(placed, how, by, may) && lowers(of, how) ==> given(
                r,
                how,
                by,
                then(may, renaming(by)),
            ),
    ensures
        given(
            r,
            how,
            sorts(by),
            then(
                may,
                |s: Setting, before: Seq<Row>, rows: Seq<Row>|
                    results::is_selected(
                        s,
                        k,
                        stmt,
                        columns,
                        later,
                        before,
                        rows,
                    ),
            ),
        ),
{
    hide(read);
    hide(projected);
    hide(sorting);
    hide(sorts_by);
    let star = results::shows_all(columns);
    let carried = results::carries(k, stmt, later);
    let rel = made_rel(k, stmt, columns, later);
    let keep = kept_of(columns, names);
    let into = sorts(by);
    lemma_no_function(stmt, columns);
    lemma_all_set(of, out, set0, first, order.len() as int, set, wants);
    lemma_rows_made(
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
        how,
        into,
    );
    if carried {
        lemma_rows_carried(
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
            by,
            how,
            into,
            later,
            cols,
            full,
        );
    } else {
        assert(cols =~= Seq::<Text>::empty());
        assert(full.take(set.len() as int) =~= full);
        assert(full_wants(cols, wants) =~= wants);
        assert forall|w: World, at: Scope, row: Record, after: Record|
            is_read(how, w, at) && in_order(row) && #[trigger] mapped_row(
                row,
                kept_names(keep),
                full,
                full_wants(cols, wants),
                asked(setting(how, w, at), k, row),
                after,
            ) implies rel(
            setting(how, w, at),
            row,
            Row { row: after, place: place_of(w.env, into, after) },
        ) by {
            let made = Row { row: after, place: place_of(w.env, into, after) };
            assert(made_rel(k, stmt, columns, Seq::empty())(setting(how, w, at), row, made));
            assert(!results::carries(k, stmt, Seq::empty()));
        }
    }
    lemma_full_set(of, cols, set, wants, full);
    lemma_map_given(
        of,
        k,
        stmt,
        columns,
        out,
        full,
        full_wants(cols, wants),
        names,
        by,
        input,
        node,
        placed,
        r,
        how,
        by_in,
        may,
        later,
    );
    if !results::shows_all(columns) {
        assert(read(of, columns, out, aliased, src, columns.len() as int) ==> plain_names(out)) by {
            reveal(read);
            if read(of, columns, out, aliased, src, columns.len() as int) {
                lemma_names_plain(of, k, columns, out, aliased, src);
            }
        }
        lemma_names_plain(of, k, columns, out, aliased, src);
        lemma_set_plain(of, out, set0, first, order.len() as int, set, wants);
        assert forall|m: int| 0 <= m < order.len() implies reads_no_names(
            (#[trigger] by[m]).means(),
        ) by {
            lemma_by_apart(of, out, order[m].0@, by[m].means(), set, wants);
            if by[m].means().unsaid is None {
                lemma_plain_read(by[m].means().name);
            }
        }
    }
    lemma_each_wider(k, stmt, columns, order, shown, by, may, how, r, later);
}

/// The same for every statement with these columns and this order.
pub proof fn lemma_each_row_all(
    of: Lower<'_, '_>,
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
    names: Seq<String>,
    shown: Shown,
    by: Seq<Column>,
    input: formal::Json,
    node: formal::Json,
    placed: formal::Json,
    r: formal::Json,
    behind: Seq<Stage>,
    cols: Seq<Text>,
    full: Seq<(String, Term)>,
)
    requires
        cols.no_duplicates(),
        with_before(cols, set, full),
        forall|i: int|
            0 <= i < cols.len() ==> is_set(
                of,
                (#[trigger] full[set.len() + i]).1,
                want_column(cols[i]),
            ),
        behind.len() == 0 ==> cols.len() == 0,
        behind.len() > 0 ==> !results::shows_all(columns) && forall|k: Known| #[trigger]
            knows(*of.shown, k) ==> handed_on(
                cols,
                k,
                results::selected(k, columns, true),
                behind,
            ),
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
        names == kept,
        by.len() == order.len(),
        sorted_as(of, out, order, results::shows_all(columns), shown, by, set, wants),
        forall|k: Known| #[trigger]
            knows(*of.shown, k) ==> knows(shown, results::selected(k, columns, false)),
        if results::shows_all(columns) {
            is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(full))])
        } else {
            is_node(
                node,
                "map"@,
                seq![("input"@, input), ("set"@, each_pair(full)), ("keep"@, each(names))],
            )
        },
        crate::made::dressed(placed, node),
        forall|how: How, by: Seq<Named>, may: May| #[trigger]
            given(placed, how, by, may) && lowers(of, how) ==> given(
                r,
                how,
                by,
                then(may, renaming(by)),
            ),
    ensures
        forall|how: How, by_in: Seq<Named>, may: May, k: Known, stmt: Statement, later: Seq<Stage>|
            #![trigger given(input, how, by_in, may), knows(*of.shown, k), results::carries(k, stmt, later)]
            given(input, how, by_in, may) && knows(*of.shown, k) && lowers(of, how)
                && results::carries(k, stmt, later) == (behind.len() > 0) && (behind.len() > 0
                ==> later == behind) && results::listed_columns(stmt)
                == Some(columns) && results::order_fields(stmt) == order && !results::groups(stmt)
                && ((stmt.select matches Some(select) && select.distinct) ==> results::shows_all(
                columns,
            )) && !results::clash(asked_names(k), columns) && !results::has_own_name(
                asked_names(k),
                columns,
            ) ==> given(
                r,
                how,
                sorts(by),
                then(
                    may,
                    |s: Setting, before: Seq<Row>, rows: Seq<Row>|
                        results::is_selected(
                            s,
                            k,
                            stmt,
                            columns,
                            later,
                            before,
                            rows,
                        ),
                ),
            ),
{
    assert forall|how: How, by_in: Seq<Named>, may: May, k: Known, stmt: Statement, later: Seq<Stage>|
        #![trigger given(input, how, by_in, may), knows(*of.shown, k), results::carries(k, stmt, later)]
        given(input, how, by_in, may) && knows(*of.shown, k) && lowers(of, how) && results::carries(
            k,
            stmt,
            later,
        ) == (behind.len() > 0) && (behind.len() > 0 ==> later == behind)
            && results::listed_columns(stmt) == Some(columns) && results::order_fields(
            stmt,
        ) == order && !results::groups(stmt) && ((stmt.select matches Some(select)
            && select.distinct) ==> results::shows_all(columns)) && !results::clash(
            asked_names(k),
            columns,
        ) && !results::has_own_name(asked_names(k), columns) implies given(
        r,
        how,
        sorts(by),
        then(
            may,
            |s: Setting, before: Seq<Row>, rows: Seq<Row>|
                results::is_selected(
                    s,
                    k,
                    stmt,
                    columns,
                    later,
                    before,
                    rows,
                ),
        ),
    ) by {
        assert(knows(shown, results::selected(k, columns, false)));
        lemma_each_row(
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
            names,
            shown,
            by,
            input,
            node,
            placed,
            r,
            how,
            by_in,
            may,
            later,
            cols,
            full,
        );
    }
}

} // verus!
