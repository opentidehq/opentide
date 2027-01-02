//! What a module's `keep` of one row of each group gives is what KQL's `summarize` with
//! `arg_max(t, *)` allows (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6015
use opentide_semantics::env::{Scope, Stop, Table as Tuples, Tuple, as_map};
use opentide_semantics::keys::with_ints;
use opentide_semantics::keys::{Group, as_keys};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::value::{Record, Text, Value, column, in_order, key, one};
use opentide_semantics::words::{Dir, ListKey, MissingKey, Place};
use vstd::prelude::*;

use super::super::Kql;
use super::super::extended::{bared, item_value, lemma_bare_each, values_in};
use super::super::frame::{covered, had_room, known, walks_terms};
use super::super::grouped::{
    aggregate_name, as_fates, covers_groups, covers_key, covers_keys, is_good, key_values,
    keys_one, lemma_after_is, lemma_given, lemma_grouping, lemma_key_given, lemma_key_value,
    lemma_keys_mean, lemma_members, lemma_shape_is, members_of, only, tells_groups, which_of,
};
use super::super::meaning::tables::cell;
use super::super::meaning::tables::grouped::{
    aggregates_of, better, in_a_group, keyed_plainly, keys_of, summaries, summary_columns,
    summary_names,
};
use super::super::meaning::tables::on_row;
use super::super::meaning::tables::rows::then;
use super::super::meaning::tables::shapes::shape_step;
use super::super::meaning::{Asked, Tabled, found, kept_as, plain, read, type_of, value};
use super::super::narrowed::{lemma_one_each, read as read_names};
use super::super::projected::{lemma_found_typed, lemma_held};
use super::super::scalar::Row;
use super::super::sorted::lemma_stop_orders;
use super::super::staged::{
    after_stage, all_fit, at_work, bare, bare_rows, carries, covers_stage, fits_row, gives,
    gives_so, reads_table, runs, sees, stands, stood, walks_stage,
};
use super::super::tabular::picked::{
    is_keep_of, is_only, is_row_of, makes_picked, order_said, per_of, picked_expr, picked_values,
};
use super::super::tree::{Expr, Gives, Item, Says, Stage};
use super::super::types::{Table, Type};
use super::columns::*;
use super::picks_some;
use super::rows::*;
use super::*;
use crate::cql::flow::maps::lemma_projects;
use crate::esql::value::doubled;
use crate::form::{From, Order, Term, Value as _};
use crate::made::nodes::{by_whom, lemma_order_key, lemma_set, order_key, says_order_key};
use crate::made::{says_plan, says_term};
use crate::told::applied::{lemma_filter_in_order, lemma_less_map, less};
use crate::told::best::{is_best_of_each, lemma_best_node, lemma_best_rows};
use crate::told::gives as term_gives;
use crate::told::groups::{is_grouped, keys_by, lemma_one_key_in};
use crate::told::outcomes;
use crate::told::rows::{
    directions, lemma_map_each, lemma_stands_order, mapped, set_fates, set_on,
    stands as row_stands, within,
};
use crate::told::windowed::ones;

verus! {

/// The direction of the order.
pub(super) open spec fn way(greatest: bool) -> Dir {
    if greatest {
        Dir::Desc
    } else {
        Dir::Asc
    }
}

/// The keys, then the value that a row is picked by as one more, where there is one: all that
/// is walked.
pub(in crate::kql) open spec fn ends(keys: Seq<Item>, aggs: Seq<Item>) -> Seq<Item> {
    if shown_of(aggs).ordered {
        keys.push(Item { at: aggs[0].at, gives: Gives::Unnamed(picked_expr(aggs)) })
    } else {
        keys
    }
}

/// The order of the `keep`, as it is read: none for `take_any`.
pub(super) open spec fn order_read(greatest: bool, ordered: bool) -> Seq<(Dir, Place)> {
    if ordered {
        seq![(way(greatest), Place::Last)]
    } else {
        Seq::empty()
    }
}

/// Whether the proof covers the picking at a row that may come.
pub(in crate::kql) open spec fn picked_covers(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    row: Record,
) -> bool {
    &&& covers_keys(on_row(q, t, row), on_row(q, t, Seq::empty()), ends(keys, aggs))
    &&& picks_at(t, row, picked_by(keys, aggs), shown_of(aggs))
}

/// Whether the proof covers a `summarize` that picks rows, over the rows of a table.
pub(in crate::kql) open spec fn covers_picked(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
) -> bool {
    &&& picks_rows(keys, aggs)
    &&& picks_from(t, picked_by(keys, aggs), shown_of(aggs))
    &&& exists|row: Record|
        fits_row(q, t, row) && #[trigger] covers_keys(
            on_row(q, t, row),
            on_row(q, t, Seq::empty()),
            ends(keys, aggs),
        )
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len()
            ==> #[trigger] picked_covers(q, t, keys, aggs, rows[i])
}

/// A stage that picks rows is not one whose aggregates are told.
pub(in crate::kql) proof fn lemma_told_picks_none(keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_rows(keys, aggs),
    ensures
        !tells_groups(keys, aggs),
{
    if tells_groups(keys, aggs) {
        assert(aggregate_name(aggs[0]) is Some);
        reveal(which_of);
        reveal_strlit("arg_max");
        reveal_strlit("arg_min");
        letters!["count" "countif" "dcount" "dcountif" "count_distinct" "count_distinctif" "make_list"
            "makelist" "make_list_if" "make_set" "makeset" "make_set_if" "sum" "sumif" "min" "minif"
            "max" "maxif" "any" "take_any" "take_anyif" "anyif" "avg" "avgif" "stdev" "stdevif" "stdevp"
            "variance" "varianceif" "variancep" "variancepif" "binary_all_and" "binary_all_or" "binary_all_xor"
            "percentile" "covariance" "covariancep" "covarianceif" "covariancepif"];
    }
}

/// What is walked is the keys, then the value picked by, each a column by its name.
pub(super) proof fn lemma_ends_said(keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_some(keys, aggs),
    ensures
        values_in(ends(keys, aggs)) == picked_values(keys, aggs),
        ends(keys, aggs).len() == picked_by(keys, aggs).len(),
        forall|k: int|
            0 <= k < ends(keys, aggs).len() ==> column_said(
                item_value(#[trigger] ends(keys, aggs)[k]),
            ) == Some(picked_by(keys, aggs)[k]),
{
    let e = ends(keys, aggs);
    assert(values_in(e) =~= picked_values(keys, aggs));
    assert(!shown_of(aggs).ordered ==> picked_by(keys, aggs) =~= keys.map_values(
        |it: Item| key_column(it)->0,
    ));
    assert forall|k: int| 0 <= k < e.len() implies column_said(item_value(#[trigger] e[k])) == Some(
        picked_by(keys, aggs)[k],
    ) by {
        if k < keys.len() {
            assert(e[k] == keys[k]);
            assert(key_column(keys[k]) is Some);
        }
    }
}

/// At a covered row what is walked comes to the row's cells.
proof fn lemma_cells(q: Asked, t: Tabled, keys: Seq<Item>, aggs: Seq<Item>, row: Record)
    requires
        picks_some(keys, aggs),
        picks_from(t, picked_by(keys, aggs), shown_of(aggs)),
        is_good(q, t, ends(keys, aggs))(row),
        picks_at(t, row, picked_by(keys, aggs), shown_of(aggs)),
    ensures
        key_values(q, t, ends(keys, aggs))(row) == cells_of(t, row, picked_by(keys, aggs)),
{
    let e = ends(keys, aggs);
    let by = picked_by(keys, aggs);
    lemma_ends_said(keys, aggs);
    assert forall|k: int| 0 <= k < by.len() implies key_values(q, t, e)(row)[k] == cell(
        t,
        row,
        #[trigger] by[k],
    ) by {
        let x = item_value(e[k]);
        assert(found(t.columns, by[k]) is Some);
        if k < few_of(by, shown_of(aggs)).len() {
            assert(is_simple(cell(t, row, by[k])));
        } else {
            assert(by[k] == by.last());
        }
        lemma_key_value(q, t, e, row, k);
        lemma_name_said(q, t, row, x, by[k]);
        let v = key_values(q, t, e)(row)[k];
        assert(Ok::<Value, Stop>(cell(t, row, by[k])) == Ok::<Value, Stop>(v));
    }
    assert(key_values(q, t, e)(row) =~= cells_of(t, row, by));
}

/// The keys that are walked, without the value picked by.
pub(super) open spec fn picked_keys(q: Asked, t: Tabled, e: Seq<Item>, ordered: bool) -> spec_fn(
    Record,
) -> Seq<Value> {
    |row: Record|
        if ordered {
            key_values(q, t, e)(row).drop_last()
        } else {
            key_values(q, t, e)(row)
        }
}

/// The value that a row is picked by, alone.
pub(super) open spec fn picked_x(q: Asked, t: Tabled, e: Seq<Item>, ordered: bool) -> spec_fn(
    Record,
) -> Seq<Value> {
    |row: Record|
        if ordered {
            seq![key_values(q, t, e)(row).last()]
        } else {
            Seq::empty()
        }
}

/// Whether the proof covers a row that the `keep` reads.
pub(super) open spec fn picked_good(
    q: Asked,
    t: Tabled,
    e: Seq<Item>,
    by: Seq<Text>,
    shown: Shown,
) -> spec_fn(Record) -> bool {
    |row: Record| is_good(q, t, e)(row) && picks_at(t, row, by, shown)
}

/// Two lists of plain values have the same keys only where they are the same.
proof fn lemma_simple_keys(x: Seq<Value>, y: Seq<Value>)
    requires
        x.len() == y.len(),
        forall|j: int| 0 <= j < x.len() ==> is_simple(#[trigger] x[j]),
        forall|j: int| 0 <= j < y.len() ==> is_simple(#[trigger] y[j]),
    ensures
        as_keys(x) == as_keys(y) <==> x == y,
{
    if as_keys(x) == as_keys(y) {
        assert forall|j: int| 0 <= j < x.len() implies x[j] == y[j] by {
            assert(as_keys(x)[j] == key(x[j]) && as_keys(y)[j] == key(y[j]));
            lemma_simple_key(x[j], y[j]);
        }
        assert(x =~= y);
    }
}

/// Whether what the rows are grouped by is their cells, each a plain value.
pub(super) open spec fn keyed_cells(
    t: Tabled,
    all: Seq<Record>,
    keyed: Seq<Seq<Value>>,
    few: Seq<Text>,
) -> bool {
    &&& keyed.len() == all.len()
    &&& forall|i: int| 0 <= i < all.len() ==> #[trigger] keyed[i] == cells_of(t, all[i], few)
    &&& forall|i: int, j: int|
        0 <= i < all.len() && 0 <= j < few.len() ==> is_simple(#[trigger] keyed[i][j])
}

/// Such rows are of one group where their keys are the same.
proof fn lemma_alike_keys(
    t: Tabled,
    all: Seq<Record>,
    keyed: Seq<Seq<Value>>,
    few: Seq<Text>,
    a: int,
    b: int,
)
    requires
        keyed_cells(t, all, keyed, few),
        0 <= a < all.len(),
        0 <= b < all.len(),
    ensures
        as_keys(keyed[a]) == as_keys(keyed[b]) <==> is_one_group(t, all[a], all[b], few),
{
    assert(keyed[a] == cells_of(t, all[a], few) && keyed[b] == cells_of(t, all[b], few));
    assert(keyed[a].len() == few.len() && keyed[b].len() == few.len());
    lemma_simple_keys(keyed[a], keyed[b]);
}

/// The groups of a module by such keys are those of the rows' cells.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_groups_cells(
    t: Tabled,
    rows: Tuples,
    of: spec_fn(Record) -> Seq<Seq<Value>>,
    keyed: Seq<Seq<Value>>,
    few: Seq<Text>,
    groups: Seq<Group>,
)
    requires
        is_grouped(rows, of, groups),
        keys_one(of, rows, keyed),
        keyed_cells(t, bare_rows(rows), keyed, few),
    ensures
        groups_rows(t, bare_rows(rows), few, members_of(groups)),
{
    let all = bare_rows(rows);
    let members = members_of(groups);
    assert forall|g: int| 0 <= g < members.len() implies (#[trigger] members[g]).len() > 0 by {
        lemma_members(of, rows, keyed, groups, g);
    }
    assert forall|g: int, k: int| 0 <= g < members.len() && 0 <= k < members[g].len() implies 0
        <= #[trigger] members[g][k] < all.len() by {
        lemma_members(of, rows, keyed, groups, g);
        assert(groups[g].rows.contains(groups[g].rows[k]));
    }
    assert forall|g: int, k: int, m: int|
        0 <= g < members.len() && 0 <= k < m < members[g].len() implies #[trigger] members[g][k]
        < #[trigger] members[g][m] && is_one_group(
        t,
        all[members[g][k]],
        all[members[g][m]],
        few,
    ) by {
        lemma_members(of, rows, keyed, groups, g);
        let (a, b) = (groups[g].rows[k], groups[g].rows[m]);
        assert(groups[g].rows.contains(a) && groups[g].rows.contains(b));
        lemma_alike_keys(t, all, keyed, few, a, b);
    }
    assert forall|g: int, h: int| 0 <= g < h < members.len() implies !is_one_group(
        t,
        all[(#[trigger] members[g])[0]],
        all[(#[trigger] members[h])[0]],
        few,
    ) by {
        lemma_members(of, rows, keyed, groups, g);
        lemma_members(of, rows, keyed, groups, h);
        assert(as_keys(groups[g].values) != as_keys(groups[h].values));
        lemma_alike_keys(t, all, keyed, few, groups[g].rows[0], groups[h].rows[0]);
    }
    assert forall|i: int| 0 <= i < keyed.len() implies (#[trigger] keyed[i]).len() == few.len() by {
        assert(keyed[i] == cells_of(t, all[i], few));
    }
    lemma_grouping(of, rows, keyed, few.len(), groups);
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] in_a_group(members, i) by {
        assert(0 <= i < keyed.map_values(|of: Seq<Value>| as_fates(of)).len());
    }
}

/// A value that does not stand after another in the order has none that is better than it.
proof fn lemma_not_better(a: Value, b: Value, greatest: bool)
    requires
        key(a) is Missing <==> a is Missing,
        key(b) is Missing <==> b is Missing,
        !(row_stands(
            seq![(way(greatest), Place::Last)],
            as_keys(seq![b]),
            as_keys(seq![a]),
            1,
        ) is After),
    ensures
        b is Missing ==> a is Missing,
        a is Missing || !better(a, b, greatest),
{
    let d = seq![(way(greatest), Place::Last)];
    lemma_stands_order(d, as_keys(seq![b]), as_keys(seq![a]), as_keys(seq![a]));
    assert(as_keys(seq![a]) =~= seq![key(a)]);
    assert(as_keys(seq![b]) =~= seq![key(b)]);
    assert(row_stands(d, seq![key(a)], seq![key(b)], 0) is Tied);
    assert(row_stands(d, seq![key(b)], seq![key(a)], 0) is Tied);
}

/// The row that is picked of a group is the best of it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pick_is_best(
    t: Tabled,
    rows: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    members: Seq<int>,
    pick: int,
    greatest: bool,
    x: Text,
)
    requires
        members.contains(pick),
        forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> values((#[trigger] rows[i]).row) == seq![
                cell(t, rows[i].row, x),
            ] && (key(cell(t, rows[i].row, x)) is Missing <==> cell(t, rows[i].row, x) is Missing),
        forall|k: int|
            0 <= k < members.len() ==> !(row_stands(
                seq![(way(greatest), Place::Last)],
                as_keys(values(rows[pick].row)),
                as_keys(values(rows[#[trigger] members[k]].row)),
                1,
            ) is After),
    ensures
        is_best(t, bare_rows(rows), members, pick, greatest, Some(x)),
{
    let all = bare_rows(rows);
    assert forall|k: int| 0 <= k < members.len() implies {
        let (a, b) = (cell(t, all[#[trigger] members[k]], x), cell(t, all[pick], x));
        (b is Missing ==> a is Missing) && (a is Missing || !better(a, b, greatest))
    } by {
        let m = members[k];
        assert(all[m] == rows[m].row && all[pick] == rows[pick].row);
        lemma_not_better(cell(t, all[m], x), cell(t, all[pick], x), greatest);
    }
}

/// A row of the table has, for the stage after, the texts that its columns say.
pub(super) proof fn lemma_picked_fits(q: Asked, t: Tabled, s: Stage, row: Record)
    requires
        s.is is Summarize,
        picks_some(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        fits_row(q, t, row),
        after_stage(q, t, s).columns == summary_columns(q, t, s),
        after_stage(q, t, s).stored == t.stored,
    ensures
        fits_row(q, after_stage(q, t, s), row),
{
    let u = after_stage(q, t, s);
    lemma_picked_columns(q, t, s);
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies found(
        t.columns,
        name,
    ) == Some(Type::Str) by {
        lemma_found_typed(u.columns, name, Type::Str);
        let c = choose|c: int|
            0 <= c < u.columns.len() && #[trigger] u.columns[c] == (name, Type::Str);
        assert(summary_columns(q, t, s)[c].0 == summary_names(t, s)[c]);
    }
}

/// No key of such a stage gives several columns.
pub(super) proof fn lemma_picked_plainly(s: Stage)
    requires
        s.is is Summarize,
        picks_some(keys_of(s), aggregates_of(s)),
    ensures
        keyed_plainly(s),
{
    let keys = keys_of(s);
    assert forall|j: int| 0 <= j < keys.len() implies !((#[trigger] keys[j]).gives is Several) by {
        assert(key_column(keys[j]) is Some);
    }
}

/// What the rows are grouped and picked by is their cells.
pub(super) proof fn lemma_rows_cells(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    rows: Tuples,
)
    requires
        picks_some(keys, aggs),
        picks_from(t, picked_by(keys, aggs), shown_of(aggs)),
        forall|i: int|
            0 <= i < rows.len() ==> picked_good(
                q,
                t,
                ends(keys, aggs),
                picked_by(keys, aggs),
                shown_of(aggs),
            )(#[trigger] rows[i].row),
    ensures
        keyed_cells(
            t,
            bare_rows(rows),
            rows.map_values(
                |one: Tuple| picked_keys(q, t, ends(keys, aggs), shown_of(aggs).ordered)(one.row),
            ),
            few_of(picked_by(keys, aggs), shown_of(aggs)),
        ),
        forall|i: int|
            0 <= i < rows.len() ==> {
                let x = cell(t, (#[trigger] rows[i]).row, picked_by(keys, aggs).last());
                &&& shown_of(aggs).ordered ==> picked_x(q, t, ends(keys, aggs), true)(rows[i].row)
                    == seq![x]
                &&& shown_of(aggs).ordered ==> (key(x) is Missing <==> x is Missing)
                &&& picks_at(t, rows[i].row, picked_by(keys, aggs), shown_of(aggs))
            },
{
    let (e, by) = (ends(keys, aggs), picked_by(keys, aggs));
    let few = few_of(by, shown_of(aggs));
    let all = bare_rows(rows);
    let kf = picked_keys(q, t, e, shown_of(aggs).ordered);
    let keyed = rows.map_values(|one: Tuple| kf(one.row));
    assert(keyed =~= rows.map_values(
        |one: Tuple| picked_keys(q, t, ends(keys, aggs), shown_of(aggs).ordered)(one.row),
    ));
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] keyed[i] == cells_of(
        t,
        all[i],
        few,
    ) && (shown_of(aggs).ordered ==> picked_x(q, t, e, true)(rows[i].row) == seq![
        cell(t, rows[i].row, by.last()),
    ]) && picks_at(t, rows[i].row, by, shown_of(aggs)) by {
        assert(picked_good(q, t, e, by, shown_of(aggs))(rows[i].row));
        lemma_cells(q, t, keys, aggs, rows[i].row);
        assert(keyed[i] =~= cells_of(t, all[i], few));
    }
    assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < few.len() implies is_simple(
        #[trigger] keyed[i][j],
    ) by {
        assert(keyed[i] == cells_of(t, all[i], few));
        assert(picks_at(t, rows[i].row, by, shown_of(aggs)));
        assert(few[j] == by[j]);
        assert(is_simple(cell(t, all[i], by[j])));
    }
    assert forall|i: int| 0 <= i < rows.len() implies {
        let x = cell(t, (#[trigger] rows[i]).row, by.last());
        &&& shown_of(aggs).ordered ==> picked_x(q, t, e, true)(rows[i].row) == seq![x]
        &&& shown_of(aggs).ordered ==> (key(x) is Missing <==> x is Missing)
        &&& picks_at(t, rows[i].row, by, shown_of(aggs))
    } by {
        assert(keyed[i] == cells_of(t, all[i], few));
    }
}

/// Whether rows are one of each group of `all`, the best of it, as `all` are rows of the table
/// that the proof covers.
pub(super) open spec fn is_picked(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    out: Seq<Record>,
) -> bool {
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    &&& (t.may)(Ok(all))
    &&& all_fit(q, t, all)
    &&& forall|i: int| 0 <= i < all.len() ==> picks_at(t, #[trigger] all[i], by, shown_of(aggs))
    &&& groups_rows(t, all, few_of(by, shown_of(aggs)), members)
    &&& picks.len() == members.len()
    &&& forall|g: int|
        0 <= g < members.len() ==> is_best(
            t,
            all,
            members[g],
            #[trigger] picks[g],
            greatest_of(aggs),
            x_of(by, shown_of(aggs)),
        )
    &&& forall|g: int| 0 <= g < picks.len() ==> 0 <= #[trigger] picks[g] < all.len()
    &&& out.len() == picks.len()
    &&& forall|g: int| 0 <= g < out.len() ==> #[trigger] out[g] == all[picks[g]]
}

/// One row of each group that no other stands before is picked so.
#[verifier::spinoff_prover]
proof fn lemma_best_is_picked(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Tuples,
    of: spec_fn(Record) -> Seq<Seq<Value>>,
    d: Seq<(Dir, Place)>,
    groups: Seq<Group>,
    picks: Seq<int>,
    out: Tuples,
)
    requires
        s.is is Summarize,
        covers_picked(q, t, keys_of(s), aggregates_of(s)),
        (t.may)(Ok(bare_rows(rows))),
        all_fit(q, t, bare_rows(rows)),
        forall|i: int|
            0 <= i < rows.len() ==> picked_good(
                q,
                t,
                ends(keys_of(s), aggregates_of(s)),
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            )(#[trigger] rows[i].row),
        forall|i: int|
            0 <= i < rows.len() ==> of((#[trigger] rows[i]).row) == seq![
                picked_keys(
                    q,
                    t,
                    ends(keys_of(s), aggregates_of(s)),
                    shown_of(aggregates_of(s)).ordered,
                )(rows[i].row),
            ],
        d == order_read(greatest_of(aggregates_of(s)), shown_of(aggregates_of(s)).ordered),
        is_best_of_each(
            rows,
            of,
            d,
            picked_x(q, t, ends(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s)).ordered),
            groups,
            picks,
            out,
        ),
    ensures
        is_picked(q, t, s, bare_rows(rows), members_of(groups), picks, bare_rows(out)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (e, by) = (ends(keys, aggs), picked_by(keys, aggs));
    let all = bare_rows(rows);
    let kf = picked_keys(q, t, e, shown_of(aggs).ordered);
    let keyed = rows.map_values(|one: Tuple| kf(one.row));
    let members = members_of(groups);
    lemma_rows_cells(q, t, keys, aggs, rows);
    assert(keyed =~= rows.map_values(
        |one: Tuple| picked_keys(q, t, ends(keys, aggs), shown_of(aggs).ordered)(one.row),
    ));
    assert(keys_one(of, rows, keyed));
    lemma_groups_cells(t, rows, of, keyed, few_of(by, shown_of(aggs)), groups);
    assert forall|g: int| 0 <= g < members.len() implies is_best(
        t,
        all,
        members[g],
        #[trigger] picks[g],
        greatest_of(aggs),
        x_of(by, shown_of(aggs)),
    ) && 0 <= picks[g] < rows.len() by {
        assert(groups[g].rows.contains(picks[g]));
        assert forall|k: int| 0 <= k < members[g].len() implies 0 <= #[trigger] members[g][k]
            < rows.len() by {
            assert(groups[g].rows.contains(groups[g].rows[k]));
        }
        if shown_of(aggs).ordered {
            assert forall|k: int| 0 <= k < members[g].len() implies !(row_stands(
                d,
                as_keys(picked_x(q, t, e, shown_of(aggs).ordered)(rows[picks[g]].row)),
                as_keys(
                    picked_x(q, t, e, shown_of(aggs).ordered)(rows[#[trigger] members[g][k]].row),
                ),
                1,
            ) is After) by {
                assert(groups[g].rows[k] == members[g][k]);
            }
            lemma_pick_is_best(
                t,
                rows,
                picked_x(q, t, e, shown_of(aggs).ordered),
                members[g],
                picks[g],
                greatest_of(aggs),
                by.last(),
            );
        }
    }
    assert(picks.map_values(|i: int| all[i]) =~= bare_rows(out));
    assert forall|i: int| 0 <= i < all.len() implies picks_at(
        t,
        #[trigger] all[i],
        by,
        shown_of(aggs),
    ) by {
        assert(all[i] == rows[i].row);
    }
    assert forall|g: int| 0 <= g < bare_rows(out).len() implies #[trigger] bare_rows(out)[g]
        == all[picks[g]] by {
        assert(bare_rows(out)[g] == picks.map_values(|i: int| all[i])[g]);
    }
}

/// Rows that show what the picked rows do are what the stage allows.
#[verifier::spinoff_prover]
proof fn lemma_picked_out(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    kept: Seq<Record>,
    last: Seq<Record>,
)
    requires
        s.is is Summarize,
        covers_picked(q, t, keys_of(s), aggregates_of(s)),
        is_picked(q, t, s, all, members, picks, kept),
        last.len() == picks.len(),
        forall|g: int|
            0 <= g < last.len() ==> shows_alike(
                shown_as(q, t, s),
                #[trigger] last[g],
                all[picks[g]],
            ),
        forall|g: int|
            0 <= g < last.len() ==> fits_row(q, after_stage(q, t, s), #[trigger] last[g]),
    ensures
        (after_stage(q, t, s).may)(Ok(last)),
        all_fit(q, after_stage(q, t, s), last),
{
    lemma_picked_sums_up(q, t, s, all, members, picks, last);
    lemma_picked_plainly(s);
    lemma_after_is(q, t, s);
    lemma_given(t.may, summaries(q, t, s, summary_names(t, s)), all, last);
}

/// Each row picked, whole, shows what it does and has the texts that the columns say.
#[verifier::spinoff_prover]
proof fn lemma_whole_rows(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    kept: Seq<Record>,
)
    requires
        s.is is Summarize,
        covers_picked(q, t, keys_of(s), aggregates_of(s)),
        is_picked(q, t, s, all, members, picks, kept),
    ensures
        forall|g: int|
            0 <= g < kept.len() ==> shows_alike(
                shown_as(q, t, s),
                #[trigger] kept[g],
                all[picks[g]],
            ),
        forall|g: int|
            0 <= g < kept.len() ==> fits_row(q, after_stage(q, t, s), #[trigger] kept[g]),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    lemma_picked_plainly(s);
    lemma_after_is(q, t, s);
    assert forall|g: int| 0 <= g < kept.len() implies shows_alike(
        shown_as(q, t, s),
        #[trigger] kept[g],
        all[picks[g]],
    ) && fits_row(q, after_stage(q, t, s), kept[g]) by {
        assert(0 <= picks[g] < all.len());
        assert(kept[g] == all[picks[g]]);
        assert(picks_at(t, all[picks[g]], by, shown_of(aggs)));
        assert(fits_row(q, t, all[picks[g]]));
        lemma_picked_fits(q, t, s, all[picks[g]]);
    }
}

// ------------------------------------------------------------------ the columns named
/// What a `keep` of some names leaves of a row.
pub(super) open spec fn cut(row: Record, names: Seq<Text>) -> Record {
    row.filter(|c: (Text, Value)| names.contains(c.0))
}

/// A `map` that sets nothing and keeps some names gives, of each row of its input, those
/// columns.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_cut_rows(w: World, p: means_as::Plan, at: Scope, names: Seq<Text>)
    requires
        p matches means_as::Plan::Map { input, set, keep, drop } && set.len() == 0 && keep == Some(
            means_as::Naming { names, like: Seq::empty() },
        ) && drop.names.len() == 0 && drop.like.len() == 0,
    ensures
        p matches means_as::Plan::Map { input, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && bare_rows(out) == Seq::new(
                rows.len(),
                |i: int| cut(rows[i].row, names),
            ),
        },
{
    lemma_map_each(w, p, at);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let f = |i: int|
                mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
            let pick = |i: int| bared(f(i));
            let made = |i: int| cut(rows[i].row, names);
            let good = |row: Record| true;
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] pick(i) == Ok::<
                Seq<Record>,
                Stop,
            >(seq![made(i)]) by {
                let here = at.part(9).on(i as nat, rows[i].row);
                let vs = set_fates(w, set, here);
                assert(vs =~= Seq::empty());
                assert(outcomes::in_order(vs) is Ok);
                let values = outcomes::in_order(vs)->Ok_0;
                lemma_cut_row_is(rows[i].row, set, keep, drop, names, values);
                assert(pick(i)->Ok_0 =~= seq![made(i)]);
            }
            lemma_bare_each(rows.len(), f, pick, good);
            lemma_one_each(rows.len(), made, pick);
            assert(Seq::new(rows.len(), made) =~= Seq::new(
                rows.len(),
                |i: int| cut(rows[i].row, names),
            ));
        }
    }
}

/// What such a `map` makes of one row.
proof fn lemma_cut_row_is(
    row: Record,
    set: Seq<(Text, means_as::Term)>,
    keep: Option<means_as::Naming>,
    drop: means_as::Naming,
    names: Seq<Text>,
    values: Seq<Value>,
)
    requires
        set.len() == 0,
        keep == Some(means_as::Naming { names, like: Seq::empty() }),
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        set_on(row, set, keep, drop, values) == cut(row, names),
{
    let same = |c: (Text, Value)|
        !names_it(drop, c.0) && match keep {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    let left = |c: (Text, Value)| names.contains(c.0);
    assert(staying(row, keep, drop) == row.filter(same));
    assert forall|c: (Text, Value)| #[trigger] same(c) == left(c) by {}
    assert(same =~= left);
    assert(Seq::new(set.len(), |k: int| (set[k].0, values[k])) =~= Seq::empty());
}

/// Of a row cut to the columns given, each of them is as it was, and the texts are there.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_cut_shows(q: Asked, t: Tabled, s: Stage, row: Record, names: Seq<Text>)
    requires
        s.is is Summarize,
        picks_some(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        shown_of(aggregates_of(s)).names is Some,
        names == picked_by(keys_of(s), aggregates_of(s)) + named_in(shown_of(aggregates_of(s))),
        fits_row(q, t, row),
    ensures
        shows_alike(shown_as(q, t, s), cut(row, names), row),
        fits_row(q, after_stage(q, t, s), cut(row, names)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (by, shown) = (picked_by(keys, aggs), shown_of(aggs));
    let u = after_stage(q, t, s);
    let seen = shown_as(q, t, s);
    let few = cut(row, names);
    let gone = |c: Text| !names.contains(c);
    let left = |c: (Text, Value)| !gone(c.0);
    let same = |c: (Text, Value)| names.contains(c.0);
    assert(left =~= same);
    assert(few == less(row, gone));
    lemma_less_map(row, gone);
    lemma_filter_in_order(row, left);
    lemma_picked_plainly(s);
    lemma_after_is(q, t, s);
    lemma_picked_columns(q, t, s);
    lemma_names_given(q, t, s);
    assert(u.columns == summary_columns(q, t, s));
    assert forall|c: int| 0 <= c < seen.columns.len() implies cell(
        seen,
        few,
        (#[trigger] seen.columns[c]).0,
    ) == cell(seen, row, seen.columns[c].0) by {
        let name = names[c];
        assert(seen.columns[c].0 == name);
        assert(names.contains(name));
        assert(!name.contains('.'));
        assert(doubled(name) == name);
        assert(kept_as(seen.stored, name) == name);
        lemma_held(row, name);
        lemma_held(few, name);
    }
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        few,
    ).contains_key(kept_as(u.stored, name)) && !(one(
        as_map(few)[kept_as(u.stored, name)],
    ) is Missing) by {
        lemma_found_typed(u.columns, name, Type::Str);
        let c = choose|c: int|
            0 <= c < u.columns.len() && #[trigger] u.columns[c] == (name, Type::Str);
        assert(names[c] == name);
        assert(names.contains(name));
        assert(found(t.columns, name) == Some(Type::Str));
        assert(doubled(name) == name);
        assert(kept_as(u.stored, name) == name);
        assert(kept_as(t.stored, name) == name);
    }
}

/// The columns of such a stage are the names given, each found as the table has it, with no `.`
/// and written as it is.
#[verifier::spinoff_prover]
proof fn lemma_names_given(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        picks_some(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        shown_of(aggregates_of(s)).names is Some,
    ensures
        ({
            let names = picked_by(keys_of(s), aggregates_of(s)) + named_in(
                shown_of(aggregates_of(s)),
            );
            let columns = summary_columns(q, t, s);
            &&& columns.len() == names.len()
            &&& forall|c: int|
                0 <= c < names.len() ==> (#[trigger] columns[c]).0 == names[c] && found(
                    columns,
                    names[c],
                ) == found(t.columns, names[c])
            &&& forall|c: int|
                0 <= c < names.len() ==> !(#[trigger] names[c]).contains('.') && doubled(names[c])
                    == names[c]
        }),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (by, shown) = (picked_by(keys, aggs), shown_of(aggs));
    let names = by + named_in(shown);
    lemma_picked_columns(q, t, s);
    let columns = picked_columns(t.columns, by, shown);
    assert(columns.len() == names.len());
    assert forall|c: int| 0 <= c < names.len() implies summary_names(t, s)[c]
        == #[trigger] names[c] by {
        assert(columns[c].0 == names[c]);
    }
    assert forall|c: int| 0 <= c < names.len() implies !(#[trigger] names[c]).contains('.')
        && doubled(names[c]) == names[c] by {
        if c < by.len() {
            assert(names[c] == by[c]);
            assert(found(t.columns, by[c]) is Some);
        } else {
            assert(names[c] == named_in(shown)[c - by.len()]);
            assert(found(t.columns, named_in(shown)[c - by.len()]) is Some);
        }
        let ty = found(t.columns, names[c])->0;
        lemma_found_typed(t.columns, names[c], ty);
        let i = choose|i: int|
            0 <= i < t.columns.len() && #[trigger] t.columns[i] == (names[c], ty);
        assert(doubled(t.columns[i].0) == t.columns[i].0);
    }
}

/// The picked rows cut to the columns given are what the stage allows.
#[verifier::spinoff_prover]
proof fn lemma_cut_out(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    kept: Seq<Record>,
    names: Seq<Text>,
    last: Seq<Record>,
)
    requires
        s.is is Summarize,
        covers_picked(q, t, keys_of(s), aggregates_of(s)),
        shown_of(aggregates_of(s)).names is Some,
        names == picked_by(keys_of(s), aggregates_of(s)) + named_in(shown_of(aggregates_of(s))),
        is_picked(q, t, s, all, members, picks, kept),
        last.len() == kept.len(),
        forall|g: int| 0 <= g < last.len() ==> #[trigger] last[g] == cut(kept[g], names),
    ensures
        (after_stage(q, t, s).may)(Ok(last)),
        all_fit(q, after_stage(q, t, s), last),
{
    assert forall|g: int| 0 <= g < last.len() implies shows_alike(
        shown_as(q, t, s),
        #[trigger] last[g],
        all[picks[g]],
    ) && fits_row(q, after_stage(q, t, s), last[g]) by {
        assert(0 <= picks[g] < all.len());
        assert(kept[g] == all[picks[g]]);
        assert(fits_row(q, t, all[picks[g]]));
        lemma_cut_shows(q, t, s, all[picks[g]], names);
    }
    lemma_picked_out(q, t, s, all, members, picks, kept, last);
}

/// What the order of the `keep` is read as: the value, its direction, a missing one last.
pub(super) proof fn lemma_order_read(
    w: World,
    order: Order,
    x: Term,
    greatest: bool,
    ordered: bool,
    said: Seq<means_as::OrderKey>,
)
    requires
        order.formal() == order_said(x, greatest, ordered),
        said.len() == order.0@.len(),
        forall|i: int|
            0 <= i < said.len() ==> says_order_key(order_key(order.0@[i]), #[trigger] said[i]),
    ensures
        said.len() == (if ordered {
            1int
        } else {
            0
        }),
        ordered ==> says_term(x.formal(), said[0].by),
        directions(w.env, said) == order_read(greatest, ordered),
{
    let list = order.0@.map_values(
        |k: (Term, crate::form::Choice<Dir>, crate::form::Choice<Place>)| order_key(k),
    );
    assert(order.formal() == opentide_semantics::json::Json::List(list));
    assert(list == order_said(x, greatest, ordered)->List_0);
    assert(list.len() == order.0@.len());
    if !ordered {
        assert(said.len() == 0);
        assert(directions(w.env, said) =~= Seq::empty());
        return;
    }
    assert(list.len() == 1);
    let first = order.0@[0];
    assert(list[0] == order_key(first));
    let (a, b) = (
        order_key(first)->Object_0,
        order_said(x, greatest, ordered)->List_0[0]->Object_0,
    );
    assert(a == b);
    assert(a[0].1 == first.0.formal() && b[0].1 == x.formal());
    assert(a[1].1 == first.1.formal() && b[1].1 == way(greatest).formal());
    assert(a[2].1 == first.2.formal() && b[2].1 == Place::Last.formal());
    assert(says_order_key(order_key(first), said[0]));
    lemma_order_key(first, said[0]);
    lemma_set::<Dir>(way(greatest), said[0].dir);
    lemma_set::<Place>(Place::Last, said[0].missing);
    assert(directions(w.env, said) =~= seq![(way(greatest), Place::Last)]);
}

/// The term of each value that is walked gives it at a covered row.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_end_given(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    q: Asked,
    t: Tabled,
    e: Seq<Item>,
    made: Seq<(Term, Type)>,
    w: World,
    here: Scope,
    term: means_as::Term,
    n: int,
)
    requires
        walks_terms(k, row0, after, row1, values_in(e), made),
        reads_table(k, row0, q, t),
        had_room(k, after),
        crate::kql::frame::plans_said(after.s.named(), w),
        sees(q, w),
        bare(here),
        is_good(q, t, e)(here.row),
        made.len() == e.len(),
        0 <= n < e.len(),
        says_term(made[n].0.formal(), term),
    ensures
        term_gives(w, term, here, key_values(q, t, e)(here.row)[n]),
{
    lemma_keys_mean(k, row0, after, row1, e, made, q, t, here.row, w, here);
    lemma_key_given(q, t, e, made, w, here, term, n);
}

/// A row has one key, which is its values, each being no list.
pub(super) proof fn lemma_row_key(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    w: World,
    by_k: means_as::Keyed,
    row: Record,
)
    requires
        picks_rows(keys, aggs),
        picks_from(t, picked_by(keys, aggs), shown_of(aggs)),
        picked_good(q, t, ends(keys, aggs), picked_by(keys, aggs), shown_of(aggs))(row),
        by_k.missing == Some(means_as::Choice::Set(MissingKey::Same)),
        by_k.list == means_as::Choice::Set(ListKey::Whole),
    ensures
        keys_by(w.env, by_k, picked_keys(q, t, ends(keys, aggs), shown_of(aggs).ordered))(row)
            == seq![picked_keys(q, t, ends(keys, aggs), shown_of(aggs).ordered)(row)],
{
    let (e, by) = (ends(keys, aggs), picked_by(keys, aggs));
    let mine = picked_keys(q, t, e, shown_of(aggs).ordered)(row);
    lemma_cells(q, t, keys, aggs, row);
    assert forall|n: int| 0 <= n < mine.len() implies one(#[trigger] mine[n]) == mine[n] by {
        assert(mine[n] == cell(t, row, by[n]));
        assert(is_simple(cell(t, row, by[n])));
    }
    assert(ones(mine) =~= mine);
    lemma_one_key_in(mine);
}

/// A table that stops stops the stage.
proof fn lemma_picked_stops(q: Asked, t: Tabled, s: Stage, stop: Stop)
    requires
        s.is is Summarize,
        picks_rows(keys_of(s), aggregates_of(s)),
        (t.may)(Err(stop)),
    ensures
        (after_stage(q, t, s).may)(Err(stop)),
{
    lemma_picked_plainly(s);
    lemma_after_is(q, t, s);
    let may = then(t.may, summaries(q, t, s, summary_names(t, s)));
    let g = Err::<Seq<Record>, Stop>(stop);
    assert((t.may)(g));
    assert(may(g));
    lemma_stop_orders(may, stop);
}

/// Each row that the table gives is covered.
proof fn lemma_rows_good(q: Asked, t: Tabled, s: Stage, rows: Tuples)
    requires
        covers_picked(q, t, keys_of(s), aggregates_of(s)),
        (t.may)(Ok(bare_rows(rows))),
        all_fit(q, t, bare_rows(rows)),
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> picked_good(
                q,
                t,
                ends(keys_of(s), aggregates_of(s)),
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            )(#[trigger] rows[i].row),
{
    let all = bare_rows(rows);
    assert forall|i: int| 0 <= i < rows.len() implies picked_good(
        q,
        t,
        ends(keys_of(s), aggregates_of(s)),
        picked_by(keys_of(s), aggregates_of(s)),
        shown_of(aggregates_of(s)),
    )(#[trigger] rows[i].row) by {
        assert(all[i] == rows[i].row);
        assert(picked_covers(q, t, keys_of(s), aggregates_of(s), all[i]));
        assert(fits_row(q, t, all[i]));
    }
}

/// The `keep` gives, at one reading and one place, one row of each group that is picked so.
#[verifier::spinoff_prover]
proof fn lemma_kept_at(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    from: Table,
    r: opentide_semantics::json::Json,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Summarize,
        covers_picked(q, t, keys_of(s), aggregates_of(s)),
        walks_terms(k, row0, after, row1, values_in(ends(keys_of(s), aggregates_of(s))), made),
        reads_table(k, row0, q, t),
        had_room(k, after),
        exists|order: Order| #[trigger]
            order.formal() == order_said(
                made.last().0,
                greatest_of(aggregates_of(s)),
                shown_of(aggregates_of(s)).ordered,
            ),
        is_keep_of(
            r,
            from.plan.formal(),
            per_of(made, shown_of(aggregates_of(s))),
            made.last().0,
            greatest_of(aggregates_of(s)),
            shown_of(aggregates_of(s)).ordered,
        ),
        gives(from.plan.formal(), k.s.named(), q, t),
        says_plan(r, p),
        runs(q, w, after.s.named()),
        stood(t, at),
        crate::kql::frame::extends(k.s.named(), after.s.named()),
    ensures
        match table(w, p, at) {
            Err(stop) => (t.may)(Err(stop)),
            Ok(out) => exists|all: Seq<Record>, members: Seq<Seq<int>>, picks: Seq<int>| #[trigger]
                is_picked(q, t, s, all, members, picks, bare_rows(out)),
        },
{
    crate::kql::staged::lemma_more_named(from.plan.formal(), k.s.named(), after.s.named(), q, t);
    crate::kql::frame::lemma_fewer_plans(k.s.named(), after.s.named(), w);
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (e, by) = (ends(keys, aggs), picked_by(keys, aggs));
    let per = per_of(made, shown_of(aggs));
    let x = made.last().0;
    let greatest = greatest_of(aggs);
    let j = from.plan.formal();
    lemma_ends_said(keys, aggs);
    assert(made.len() == e.len());
    let ordered = shown_of(aggs).ordered;
    let order = choose|order: Order| #[trigger] order.formal() == order_said(x, greatest, ordered);
    lemma_best_node(
        r,
        j,
        by_whom(1u32.formal(), From::Engine),
        per,
        MissingKey::Same.formal(),
        order,
        p,
    );
    if let means_as::Plan::Keep { input, per: by_k, order: said, .. } = p {
        assert(gives_so(q, t, w, *input, at.part(0))) by {
            reveal(gives);
        }
        let kf = picked_keys(q, t, e, shown_of(aggs).ordered);
        let vf = picked_x(q, t, e, shown_of(aggs).ordered);
        let good = picked_good(q, t, e, by, shown_of(aggs));
        let keys_said = said->Set_0;
        lemma_order_read(w, order, x, greatest, ordered, keys_said);
        let d = directions(w.env, keys_said);
        assert forall|here: Scope, n: int|
            within(here, at) && good(here.row) && 0 <= n
                < by_k.terms.len() implies #[trigger] term_gives(
            w,
            by_k.terms[n],
            here,
            kf(here.row)[n],
        ) by {
            assert(per[n] == made[n].0);
            lemma_end_given(k, row0, after, row1, q, t, e, made, w, here, by_k.terms[n], n);
        }
        assert forall|here: Scope, n: int|
            within(here, at) && good(here.row) && 0 <= n
                < keys_said.len() implies #[trigger] term_gives(
            w,
            keys_said[n].by,
            here,
            vf(here.row)[n],
        ) by {
            lemma_end_given(
                k,
                row0,
                after,
                row1,
                q,
                t,
                e,
                made,
                w,
                here,
                keys_said[n].by,
                made.len() - 1,
            );
        }
        let of = keys_by(w.env, by_k, kf);
        assert forall|row: Record| (#[trigger] of(row)).len() == 1 by {
            lemma_one_key_in(kf(row));
        }
        let given = table(w, *input, at.part(0));
        if let Ok(rows) = given {
            lemma_rows_good(q, t, s, rows);
        }
        lemma_best_rows(w, p, at, kf, vf, good);
        match given {
            Err(stop) => {},
            Ok(rows) => {
                let out = table(w, p, at)->Ok_0;
                let (groups, picks) = choose|groups: Seq<Group>, picks: Seq<int>| #[trigger]
                    is_best_of_each(rows, of, d, vf, groups, picks, out);
                assert forall|i: int| 0 <= i < rows.len() implies of((#[trigger] rows[i]).row)
                    == seq![kf(rows[i].row)] by {
                    lemma_row_key(q, t, keys, aggs, w, by_k, rows[i].row);
                }
                lemma_best_is_picked(q, t, s, rows, of, d, groups, picks, out);
                assert(is_picked(
                    q,
                    t,
                    s,
                    bare_rows(rows),
                    members_of(groups),
                    picks,
                    bare_rows(out),
                ));
            },
        }
    }
}

/// The plan of such a table gives what the stage allows, at one reading and one place.
#[verifier::spinoff_prover]
proof fn lemma_picked_at(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    from: Table,
    to: Table,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Summarize,
        covers_picked(q, t, keys_of(s), aggregates_of(s)),
        shown_of(aggregates_of(s)).names is None,
        walks_terms(k, row0, after, row1, values_in(ends(keys_of(s), aggregates_of(s))), made),
        reads_table(k, row0, q, t),
        had_room(k, after),
        makes_picked(
            from,
            to,
            per_of(made, shown_of(aggregates_of(s))),
            made.last().0,
            greatest_of(aggregates_of(s)),
            picked_by(keys_of(s), aggregates_of(s)),
            shown_of(aggregates_of(s)),
        ),
        gives(from.plan.formal(), k.s.named(), q, t),
        says_plan(to.plan.formal(), p),
        runs(q, w, after.s.named()),
        crate::kql::frame::extends(k.s.named(), after.s.named()),
        stood(after_stage(q, t, s), at),
    ensures
        gives_so(q, after_stage(q, t, s), w, p, at),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let per = per_of(made, shown_of(aggs));
    lemma_kept_at(k, row0, after, row1, q, t, s, made, from, to.plan.formal(), w, p, at);
    match table(w, p, at) {
        Err(stop) => {
            lemma_picked_stops(q, t, s, stop);
        },
        Ok(out) => {
            let (all, members, picks) = choose|
                all: Seq<Record>,
                members: Seq<Seq<int>>,
                picks: Seq<int>,
            | #[trigger]
                is_picked(q, t, s, all, members, picks, bare_rows(out));
            let kept = bare_rows(out);
            lemma_whole_rows(q, t, s, all, members, picks, kept);
            lemma_picked_out(q, t, s, all, members, picks, kept, kept);
        },
    }
}

/// The plan of such a table gives what the stage allows, at one reading and one place,
/// where the call names its columns.
#[verifier::spinoff_prover]
proof fn lemma_named_at(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    from: Table,
    to: Table,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Summarize,
        covers_picked(q, t, keys_of(s), aggregates_of(s)),
        shown_of(aggregates_of(s)).names is Some,
        walks_terms(k, row0, after, row1, values_in(ends(keys_of(s), aggregates_of(s))), made),
        reads_table(k, row0, q, t),
        had_room(k, after),
        makes_picked(
            from,
            to,
            per_of(made, shown_of(aggregates_of(s))),
            made.last().0,
            greatest_of(aggregates_of(s)),
            picked_by(keys_of(s), aggregates_of(s)),
            shown_of(aggregates_of(s)),
        ),
        gives(from.plan.formal(), k.s.named(), q, t),
        says_plan(to.plan.formal(), p),
        runs(q, w, after.s.named()),
        crate::kql::frame::extends(k.s.named(), after.s.named()),
        stood(after_stage(q, t, s), at),
    ensures
        gives_so(q, after_stage(q, t, s), w, p, at),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    let shown = shown_of(aggs);
    let per = per_of(made, shown_of(aggs));
    let (x, greatest) = (made.last().0, greatest_of(aggs));
    let (kept_node, list) = choose|kept: opentide_semantics::json::Json, list: Seq<String>|
        {
            &&& #[trigger] is_only(to.plan.formal(), kept, list)
            &&& is_keep_of(kept, from.plan.formal(), per, x, greatest, shown.ordered)
            &&& read_names(list) == by + named_in(shown)
        };
    let names = by + named_in(shown);
    lemma_projects(to.plan.formal(), kept_node, Seq::empty(), list, p);
    assert(list.map_values(|n: String| n@) =~= names);
    lemma_cut_rows(w, p, at, names);
    if let means_as::Plan::Map { input, .. } = p {
        lemma_kept_at(k, row0, after, row1, q, t, s, made, from, kept_node, w, *input, at.part(0));
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                lemma_picked_stops(q, t, s, stop);
            },
            Ok(rows) => {
                let (all, members, picks) = choose|
                    all: Seq<Record>,
                    members: Seq<Seq<int>>,
                    picks: Seq<int>,
                | #[trigger]
                    is_picked(q, t, s, all, members, picks, bare_rows(rows));
                let last = bare_rows(table(w, p, at)->Ok_0);
                assert forall|g: int| 0 <= g < last.len() implies #[trigger] last[g] == cut(
                    bare_rows(rows)[g],
                    names,
                ) by {
                    assert(bare_rows(rows)[g] == rows[g].row);
                }
                lemma_cut_out(q, t, s, all, members, picks, bare_rows(rows), names, last);
            },
        }
    }
}

/// The same of each reading and place.
proof fn lemma_picked_plan(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    from: Table,
    to: Table,
)
    requires
        s.is is Summarize,
        covers_picked(q, t, keys_of(s), aggregates_of(s)),
        walks_terms(k, row0, after, row1, values_in(ends(keys_of(s), aggregates_of(s))), made),
        reads_table(k, row0, q, t),
        had_room(k, after),
        makes_picked(
            from,
            to,
            per_of(made, shown_of(aggregates_of(s))),
            made.last().0,
            greatest_of(aggregates_of(s)),
            picked_by(keys_of(s), aggregates_of(s)),
            shown_of(aggregates_of(s)),
        ),
        gives(from.plan.formal(), k.s.named(), q, t),
        crate::kql::frame::extends(k.s.named(), after.s.named()),
    ensures
        gives(to.plan.formal(), after.s.named(), q, after_stage(q, t, s)),
{
    crate::kql::staged::lemma_more_named(from.plan.formal(), k.s.named(), after.s.named(), q, t);
    reveal(gives);
    let u = after_stage(q, t, s);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(to.plan.formal(), p) && runs(q, w, after.s.named()) && stood(
            u,
            at,
        ) implies #[trigger] gives_so(q, u, w, p, at) by {
        crate::kql::frame::lemma_fewer_plans(k.s.named(), after.s.named(), w);
        if shown_of(aggregates_of(s)).names is None {
            lemma_picked_at(k, row0, after, row1, q, t, s, made, from, to, w, p, at);
        } else {
            lemma_named_at(k, row0, after, row1, q, t, s, made, from, to, w, p, at);
        }
    }
}

/// The same for one query, its rows and the table before.
proof fn lemma_picked_carry(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    s: Stage,
    made: Seq<(Term, Type)>,
    to: Table,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        s.is is Summarize,
        covers_picked(q, t, keys_of(s), aggregates_of(s)),
        walks_terms(k, row0, after, row1, picked_values(keys_of(s), aggregates_of(s)), made),
        is_row_of(row0, from),
        from.copies.keeps_none() && from.order@.len() == 0 ==> makes_picked(
            from,
            to,
            per_of(made, shown_of(aggregates_of(s))),
            made.last().0,
            greatest_of(aggregates_of(s)),
            picked_by(keys_of(s), aggregates_of(s)),
            shown_of(aggregates_of(s)),
        ),
        at_work(k, from, q, t),
        sees(q, w),
    ensures
        carries(k, from, after, to, q, t, after_stage(q, t, s)),
{
    hide(after_stage);
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (e, by) = (ends(keys, aggs), picked_by(keys, aggs));
    let u = after_stage(q, t, s);
    lemma_ends_said(keys, aggs);
    crate::kql::sourced::lemma_at_hand(k, q);
    assert(reads_table(k, row0, q, t));
    let row = choose|row: Record|
        fits_row(q, t, row) && #[trigger] covers_keys(
            on_row(q, t, row),
            on_row(q, t, Seq::empty()),
            e,
        );
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: opentide_semantics::env::Site { run: arbitrary(), way: Seq::empty() },
    };
    lemma_keys_mean(k, row0, after, row1, e, made, q, t, row, w, here);
    let v = super::super::frame::lemma_run_with(q, w, after.s.named());
    lemma_keys_mean(k, row0, after, row1, e, made, q, t, row, v, here);
    assert(keyed_plainly(s)) by {
        assert forall|j: int| 0 <= j < keys.len() implies !((
        #[trigger] keys[j]).gives is Several) by {
            assert(key_column(keys[j]) is Some);
        }
    }
    lemma_after_is(q, t, s);
    lemma_picked_columns(q, t, s);
    if had_room(k, after) {
        assert(known(to.columns@) == u.columns);
        crate::kql::staged::lemma_at_work_on(k, after, from, q, t);
        assert(at_work(after, to, q, u));
        if stands(k, from, q, t) {
            lemma_picked_plan(k, row0, after, row1, q, t, s, made, from, to);
        }
    }
}

/// What the lowering of such a `summarize` makes is such a `keep` of the table it had.
pub(in crate::kql) proof fn lemma_picked(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    s: Stage,
    made: Seq<(Term, Type)>,
    to: Table,
)
    requires
        s.is is Summarize,
        picks_rows(keys_of(s), aggregates_of(s)),
        walks_terms(k, row0, after, row1, picked_values(keys_of(s), aggregates_of(s)), made),
        is_row_of(row0, from),
        from.copies.keeps_none() && from.order@.len() == 0 ==> makes_picked(
            from,
            to,
            per_of(made, shown_of(aggregates_of(s))),
            made.last().0,
            greatest_of(aggregates_of(s)),
            picked_by(keys_of(s), aggregates_of(s)),
            shown_of(aggregates_of(s)),
        ),
    ensures
        walks_stage(k, from, after, to, s),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    lemma_told_picks_none(keys, aggs);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        if crate::kql::around::rounds::covers_around(q, t, keys, aggs) {
            crate::kql::around::walked::lemma_around_alone(keys, aggs);
        }
        assert(covers_picked(q, t, keys, aggs));
        lemma_picked_carry(k, from, row0, after, row1, s, made, to, q, w, t);
    }
}

/// What such a stage makes has the columns of its shape.
pub(in crate::kql) proof fn lemma_same_picked(q: Asked, was: Tabled, before: Tabled, s: Stage)
    requires
        s.is is Summarize,
        covers_picked(q, before, keys_of(s), aggregates_of(s)),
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
    assert(keyed_plainly(s)) by {
        assert forall|j: int| 0 <= j < keys_of(s).len() implies !((#[trigger] keys_of(
            s,
        )[j]).gives is Several) by {
            assert(key_column(keys_of(s)[j]) is Some);
        }
    }
    lemma_picked_columns(q, was, s);
    lemma_picked_columns(q, before, s);
    lemma_shape_is(q, was, s);
    lemma_after_is(q, before, s);
}

/// A column of whole numbers is a covered key.
pub(super) proof fn lemma_long_covered(q: Asked, t: Tabled, row: Record, e: Expr, name: Text)
    requires
        e.says matches Says::Name(n) && n.text@ == name && n.stands is Nothing,
        found(t.columns, name) == Some(Type::Long),
        t.stored == Map::<Text, Text>::empty(),
        column(Value::Map(row), name) is Int,
        doubled(name) == name,
    ensures
        covers_key(on_row(q, t, row), on_row(q, t, Seq::empty()), e),
{
    let here = on_row(q, t, row);
    let v = column(Value::Map(row), name);
    assert(value(here, e) == plain(here, e));
    assert(plain(here, e) == read(here, name, Type::Long));
    assert(covered(here, e));
    assert(one(v) == v && with_ints(v) == v);
    assert(only(value(here, e), v));
}

/// `summarize arg_max(t, *) by a` is covered, over a closed table of two columns of whole
/// numbers.
proof fn check_a_picked_row_is_covered(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    row: Record,
)
    requires
        keys.len() == 1,
        aggs.len() == 1,
        key_column(keys[0]) == Some("a"@),
        pick_of(aggs[0]) == Some((true, "t"@, Shown { ordered: true, names: None })),
        item_value(keys[0]).says matches Says::Name(n) && n.stands is Nothing,
        picked_expr(aggs).says matches Says::Name(n) && n.stands is Nothing,
        t.columns == seq![("a"@, Type::Long), ("t"@, Type::Long)],
        !t.open,
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        column(Value::Map(row), "a"@) is Int,
        column(Value::Map(row), "t"@) is Int,
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> in_order(rows[i]) && column(
                Value::Map(rows[i]),
                "a"@,
            ) is Int && column(Value::Map(rows[i]), "t"@) is Int,
    ensures
        covers_picked(q, t, keys, aggs),
{
    reveal_strlit("a");
    reveal_strlit("t");
    let by = picked_by(keys, aggs);
    let e = ends(keys, aggs);
    assert(by =~= seq!["a"@, "t"@]);
    assert("a"@[0] != "t"@[0]);
    assert(t.columns[0] == ("a"@, Type::Long) && t.columns[1] == ("t"@, Type::Long));
    assert(found(t.columns, "a"@) == Some(Type::Long));
    assert(found(t.columns, "t"@) == Some(Type::Long)) by {
        reveal_with_fuel(found, 3);
    }
    assert(doubled("a"@) == "a"@);
    assert(doubled("t"@) == "t"@);
    assert(by + named_in(shown_of(aggs)) =~= by);
    assert(picks_rows(keys, aggs));
    assert(picks_from(t, by, shown_of(aggs)));
    lemma_ends_said(keys, aggs);
    assert forall|r: Record|
        column(Value::Map(r), "a"@) is Int && column(Value::Map(r), "t"@) is Int && in_order(
            r,
        ) implies #[trigger] picked_covers(q, t, keys, aggs, r) by {
        assert(e[0] == keys[0]);
        assert(item_value(e[1]) == picked_expr(aggs));
        lemma_long_covered(q, t, r, item_value(e[0]), "a"@);
        lemma_long_covered(q, t, r, item_value(e[1]), "t"@);
        assert(cell(t, r, "a"@) == column(Value::Map(r), "a"@));
        assert(cell(t, r, "t"@) == column(Value::Map(r), "t"@));
    }
    assert(picked_covers(q, t, keys, aggs, row));
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i
            < rows.len() implies #[trigger] picked_covers(q, t, keys, aggs, rows[i]) by {
        assert(column(Value::Map(rows[i]), "a"@) is Int);
    }
}

/// `summarize arg_max(t, b) by a` is covered, over a closed table of three columns of whole
/// numbers.
#[verifier::spinoff_prover]
proof fn check_a_picked_named_column_is_covered(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    row: Record,
)
    requires
        keys.len() == 1,
        aggs.len() == 1,
        key_column(keys[0]) == Some("a"@),
        pick_of(aggs[0]) == Some((true, "t"@, Shown { ordered: true, names: Some(seq!["b"@]) })),
        item_value(keys[0]).says matches Says::Name(n) && n.stands is Nothing,
        picked_expr(aggs).says matches Says::Name(n) && n.stands is Nothing,
        t.columns == seq![("a"@, Type::Long), ("b"@, Type::Long), ("t"@, Type::Long)],
        !t.open,
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        column(Value::Map(row), "a"@) is Int,
        column(Value::Map(row), "b"@) is Int,
        column(Value::Map(row), "t"@) is Int,
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> in_order(rows[i]) && column(
                Value::Map(rows[i]),
                "a"@,
            ) is Int && column(Value::Map(rows[i]), "b"@) is Int && column(
                Value::Map(rows[i]),
                "t"@,
            ) is Int,
    ensures
        covers_picked(q, t, keys, aggs),
{
    letters!["a" "b" "t"];
    let by = picked_by(keys, aggs);
    let e = ends(keys, aggs);
    let shown = shown_of(aggs);
    assert(by =~= seq!["a"@, "t"@]);
    assert(named_in(shown) =~= seq!["b"@]);
    assert(by + named_in(shown) =~= seq!["a"@, "t"@, "b"@]);
    assert("a"@[0] != "b"@[0] && "a"@[0] != "t"@[0] && "b"@[0] != "t"@[0]);
    assert(t.columns[0] == ("a"@, Type::Long) && t.columns[1] == ("b"@, Type::Long) && t.columns[2]
        == ("t"@, Type::Long));
    assert(found(t.columns, "a"@) == Some(Type::Long) && found(t.columns, "b"@) == Some(Type::Long)
        && found(t.columns, "t"@) == Some(Type::Long)) by {
        reveal_with_fuel(found, 4);
    }
    assert(doubled("a"@) == "a"@);
    assert(doubled("t"@) == "t"@);
    assert(picks_rows(keys, aggs));
    assert(picks_from(t, by, shown));
    lemma_ends_said(keys, aggs);
    assert forall|r: Record|
        column(Value::Map(r), "a"@) is Int && column(Value::Map(r), "b"@) is Int && column(
            Value::Map(r),
            "t"@,
        ) is Int && in_order(r) implies #[trigger] picked_covers(q, t, keys, aggs, r) by {
        assert(e[0] == keys[0]);
        assert(item_value(e[1]) == picked_expr(aggs));
        lemma_long_covered(q, t, r, item_value(e[0]), "a"@);
        lemma_long_covered(q, t, r, item_value(e[1]), "t"@);
        assert(cell(t, r, "a"@) == column(Value::Map(r), "a"@));
        assert(cell(t, r, "b"@) == column(Value::Map(r), "b"@));
        assert(cell(t, r, "t"@) == column(Value::Map(r), "t"@));
    }
    assert(picked_covers(q, t, keys, aggs, row));
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i
            < rows.len() implies #[trigger] picked_covers(q, t, keys, aggs, rows[i]) by {
        assert(column(Value::Map(rows[i]), "a"@) is Int);
    }
}

/// `summarize take_any(*) by a` and `summarize take_any(b, c) by a` are covered, over a closed
/// table of three columns of whole numbers.
#[verifier::spinoff_prover]
proof fn check_a_taken_row_is_covered(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    names: Option<Seq<Text>>,
    row: Record,
)
    requires
        keys.len() == 1,
        aggs.len() == 1,
        key_column(keys[0]) == Some("a"@),
        pick_of(aggs[0]) == Some((false, Seq::<char>::empty(), Shown { ordered: false, names })),
        names is None || names == Some(seq!["b"@, "c"@]),
        item_value(keys[0]).says matches Says::Name(n) && n.stands is Nothing,
        t.columns == seq![("a"@, Type::Long), ("b"@, Type::Long), ("c"@, Type::Long)],
        !t.open,
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        column(Value::Map(row), "a"@) is Int,
        column(Value::Map(row), "b"@) is Int,
        column(Value::Map(row), "c"@) is Int,
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> in_order(rows[i]) && column(
                Value::Map(rows[i]),
                "a"@,
            ) is Int && column(Value::Map(rows[i]), "b"@) is Int && column(
                Value::Map(rows[i]),
                "c"@,
            ) is Int,
    ensures
        covers_picked(q, t, keys, aggs),
{
    letters!["a" "b" "c"];
    let by = picked_by(keys, aggs);
    let e = ends(keys, aggs);
    let shown = shown_of(aggs);
    assert(by =~= seq!["a"@]);
    assert("a"@[0] != "b"@[0] && "a"@[0] != "c"@[0] && "b"@[0] != "c"@[0]);
    if names is None {
        assert(by + named_in(shown) =~= seq!["a"@]);
    } else {
        assert(named_in(shown) =~= seq!["b"@, "c"@]);
        assert(by + named_in(shown) =~= seq!["a"@, "b"@, "c"@]);
    }
    assert(t.columns[0] == ("a"@, Type::Long) && t.columns[1] == ("b"@, Type::Long) && t.columns[2]
        == ("c"@, Type::Long));
    assert(found(t.columns, "a"@) == Some(Type::Long) && found(t.columns, "b"@) == Some(Type::Long)
        && found(t.columns, "c"@) == Some(Type::Long)) by {
        reveal_with_fuel(found, 4);
    }
    assert(doubled("a"@) == "a"@);
    assert(picks_rows(keys, aggs));
    assert(picks_from(t, by, shown));
    lemma_ends_said(keys, aggs);
    assert forall|r: Record|
        column(Value::Map(r), "a"@) is Int && column(Value::Map(r), "b"@) is Int && column(
            Value::Map(r),
            "c"@,
        ) is Int && in_order(r) implies #[trigger] picked_covers(q, t, keys, aggs, r) by {
        assert(e[0] == keys[0]);
        lemma_long_covered(q, t, r, item_value(e[0]), "a"@);
        assert(cell(t, r, "a"@) == column(Value::Map(r), "a"@));
        assert(cell(t, r, "b"@) == column(Value::Map(r), "b"@));
        assert(cell(t, r, "c"@) == column(Value::Map(r), "c"@));
    }
    assert(picked_covers(q, t, keys, aggs, row));
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i
            < rows.len() implies #[trigger] picked_covers(q, t, keys, aggs, rows[i]) by {
        assert(column(Value::Map(rows[i]), "a"@) is Int);
    }
}

} // verus!
