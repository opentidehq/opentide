//! The module of a picked row with other aggregates beside it gives one row of each group, and
//! each shows what the meaning makes of some values of the others (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6100
use crate::kql::grouped::what_asks;
use crate::kql::grouped::{lemma_calls_asked, saids_of};
use opentide_semantics::demand::read_from;
use opentide_semantics::env::{Scope, Stop, Table as Tuples, Tuple, as_map};
use opentide_semantics::keys::{Group, as_keys, those};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over};
use opentide_semantics::words::{Dir, MissingKey, Place};
use vstd::prelude::*;

use super::super::super::Kql;
use super::super::super::extended::item_value;
use super::super::super::extended::values_in;
use super::super::super::frame::covered;
use super::super::super::frame::{had_room, known, walks_terms};
use super::super::super::grouped::all_suit;
use super::super::super::grouped::item_type;
use super::super::super::grouped::{
    covers_call, covers_read, is_whole, lemma_calls_mean, lemma_keys_mean, means_call, read_of,
    same_table,
};
use super::super::super::grouped::{covers_key, keys_one, made_ty, members_of, read_type, said};
use super::super::super::meaning::tables::cell;
use super::super::super::meaning::tables::grouped::{
    aggregates_of, keys_of, rows_at, shown_as, shows_alike,
};
use super::super::super::meaning::tables::grouped::{better, in_a_group};
use super::super::super::meaning::tables::on_row;
use super::super::super::meaning::{Asked, Tabled, found};
use super::super::super::meaning::{type_of, value};
use super::super::super::narrowed::read as read_names;
use super::super::super::projected::lemma_found_typed;
use super::super::super::staged::{
    after_stage, all_fit, at_work, bare_rows, fits_row, gives, reads_table, runs, sees, stood,
};
use super::super::super::tabular::picked::{is_keep_of, is_only, order_said, per_of};
use super::super::super::tree::{Expr, Item, Stage};
use super::super::super::types::{Table, Type};
use super::super::told::{
    cut, ends, lemma_cut_rows, lemma_end_given, lemma_ends_said, lemma_groups_cells,
    lemma_order_read, lemma_pick_is_best, lemma_row_key, lemma_rows_cells, order_read, picked_good,
    picked_keys, picked_x,
};
use super::super::{
    cells_of, column_said, few_of, greatest_of, named_in, picked_by, shown_of, x_of,
};
use super::super::{groups_rows, is_best, is_one_group, is_simple, picks_at, picks_rows};
use super::ended::lemma_beside_completed;
use super::shown::lemma_beside_shown;
use super::told::{made_rows, shows_made};
use super::*;
use crate::cql::flow::maps::lemma_projects;
use crate::esql::value::doubled;
use crate::form::{Order, Term, Value as _};
use crate::kql::meaning::kept_as;
use crate::made::nodes::by_whom;
use crate::made::{says_plan, says_term};
use crate::told::applied::{
    lemma_column_less, lemma_filter_in_order, lemma_less_map, lemma_over_in_order, lemma_over_map,
    lemma_same_columns, less,
};
use crate::told::best::{is_best_of_each, lemma_best_node, lemma_best_rows};
use crate::told::groups::{is_grouped, keys_by, lemma_one_key_in};
use crate::told::rows::{directions, stands as row_stands, within};

verus! {

/// The columns that the other aggregates add to a row.
pub(super) open spec fn added(aggs: Seq<Item>, said: Seq<Value>) -> Seq<(Text, Value)> {
    Seq::new(others_of(aggs).len(), |j: int| (other_names(aggs)[j], said[j]))
}

/// Whether these are what the other aggregates may say of some rows, where a text is there.
pub(super) open spec fn is_said_beside(
    q: Asked,
    t: Tabled,
    aggs: Seq<Item>,
    rows: Seq<Record>,
    said: Seq<Value>,
) -> bool {
    &&& said.len() == others_of(aggs).len()
    &&& forall|j: int|
        0 <= j < others_of(aggs).len() ==> super::super::super::grouped::may_say(
            q,
            t,
            others_of(aggs)[j],
            rows,
            #[trigger] said[j],
        ) && (item_type(on_row(q, t, Seq::empty()), others_of(aggs)[j]) == Type::Str ==> !(one(
            said[j],
        ) is Missing))
}

/// Whether this is the row `i` with what is said of its group.
pub(super) open spec fn is_row_beside(
    q: Asked,
    t: Tabled,
    aggs: Seq<Item>,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    i: int,
    row: Record,
) -> bool {
    exists|g: int, said: Seq<Value>|
        {
            &&& 0 <= g < members.len()
            &&& members[g].contains(i)
            &&& #[trigger] is_said_beside(q, t, aggs, rows_at(all, members[g]), said)
            &&& row == over(all[i], added(aggs, said))
        }
}

/// Whether the rows of the `window` are each row once, with what is said of its group.
pub(super) open spec fn is_windowed(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    which: Seq<int>,
    out: Seq<Record>,
) -> bool {
    let pick = the_pick(aggs);
    &&& groups_rows(t, all, few_of(picked_by(keys, pick), shown_of(pick)), members)
    &&& which.len() == all.len()
    &&& out.len() == all.len()
    &&& which.no_duplicates()
    &&& forall|i: int| 0 <= i < all.len() ==> #[trigger] which.contains(i)
    &&& forall|k: int|
        #![trigger which[k]]
        #![trigger out[k]]
        0 <= k < out.len() ==> 0 <= which[k] < all.len() && is_row_beside(
            q,
            t,
            aggs,
            all,
            members,
            which[k],
            out[k],
        )
}

/// Each row of a table that may come is one to pick from.
pub(super) open spec fn rows_covered(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    all: Seq<Record>,
) -> bool {
    let pick = the_pick(aggs);
    &&& (t.may)(Ok(all))
    &&& all_fit(q, t, all)
    &&& forall|i: int|
        0 <= i < all.len() ==> picked_good(
            q,
            t,
            ends(keys, pick),
            picked_by(keys, pick),
            shown_of(pick),
        )(#[trigger] all[i])
}

/// What the walk made of each other aggregate's value has the type that the meaning says.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(super) proof fn lemma_beside_typed(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Walked,
    to: Table,
    q: Asked,
    t: Tabled,
    w: World,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_walked_beside(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
        had_room(k, after),
        sees(q, w),
        crate::kql::frame::plans_said(after.s.named(), w),
    ensures
        walked.calls.len() == others_of(aggregates_of(s)).len(),
        had_room(k, walked.mid),
        crate::kql::frame::plans_said(walked.mid.s.named(), w),
        forall|n: int|
            0 <= n < walked.calls.len() ==> made_ty(#[trigger] walked.calls[n]) == read_type(
                on_row(q, t, Seq::empty()),
                what_asks(item_value(others_of(aggregates_of(s))[n])),
            ),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (e, others) = (ends(keys, the_pick(aggs)), others_of(aggs));
    let shape = on_row(q, t, Seq::empty());
    super::told::lemma_beside_seen(q, t, keys, aggs);
    lemma_ends_said(keys, the_pick(aggs));
    crate::kql::sourced::lemma_at_hand(k, q);
    assert(reads_table(k, walked.row0, q, t));
    assert(same_table(walked.row0, walked.rowb));
    let row = choose|row: Record| #[trigger] super::told::is_seen(q, t, e, others, row);
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: opentide_semantics::env::Site { run: arbitrary(), way: Seq::empty() },
    };
    lemma_keys_mean(k, walked.row0, walked.mid, walked.row1, e, walked.made, q, t, row, w, here);
    crate::kql::staged::lemma_reads_on(k, walked.mid, walked.row0, walked.rowb, q, t);
    lemma_calls_asked(on_row(q, t, row), on_row(q, t, Seq::empty()), values_in(others));
    lemma_calls_mean(
        walked.mid,
        walked.rowb,
        after,
        walked.row2,
        saids_of(values_in(others)),
        walked.calls,
        q,
        t,
        row,
        w,
        here,
    );
    assert(had_room(k, walked.mid));
    crate::kql::frame::lemma_fewer_plans(walked.mid.s.named(), after.s.named(), w);
    assert forall|n: int| 0 <= n < walked.calls.len() implies made_ty(#[trigger] walked.calls[n])
        == read_type(shape, what_asks(item_value(others[n]))) by {
        let x = item_value(others[n]);
        assert(values_in(others)[n] == x);
        assert(is_whole(walked.calls[n], what_asks(values_in(others)[n])));
        assert(means_call(
            walked.calls[n],
            on_row(q, t, row),
            w,
            here,
            what_asks(values_in(others)[n]),
        ));
        assert(covers_call(on_row(q, t, row), shape, values_in(others)[n]));
        if let Some(y) = read_of(x) {
            assert(covers_read(on_row(q, t, row), shape, what_asks(x).which, y));
            assert(crate::kql::frame::means_term(
                walked.calls[n].value->0,
                on_row(q, t, row),
                w,
                here,
                y,
            ));
        }
    }
}

/// A column that is read as itself means the same at two rows that have the same in it.
proof fn lemma_column_same(q: Asked, t: Tabled, a: Record, b: Record, e: Expr, name: Text)
    requires
        column_said(e) == Some(name),
        found(t.columns, name) is Some,
        t.stored == Map::<Text, Text>::empty(),
        column(Value::Map(b), name) == column(Value::Map(a), name),
        covers_key(on_row(q, t, a), on_row(q, t, Seq::empty()), e),
    ensures
        covers_key(on_row(q, t, b), on_row(q, t, Seq::empty()), e),
{
    reveal_with_fuel(value, 2);
    reveal_with_fuel(type_of, 2);
    reveal_with_fuel(covered, 2);
    let (here, there) = (on_row(q, t, b), on_row(q, t, a));
    assert(value(here, e) == value(there, e));
    assert(type_of(here, e) == type_of(there, e));
    assert(covered(here, e) == covered(there, e));
}

/// A column that is found is one of the columns.
proof fn lemma_found_column(columns: Seq<(Text, Type)>, name: Text)
    requires
        found(columns, name) is Some,
    ensures
        exists|c: int| 0 <= c < columns.len() && (#[trigger] columns[c]).0 == name,
{
    lemma_found_typed(columns, name, found(columns, name)->0);
}

/// A name in the map of a record is the name of a column of it.
proof fn lemma_as_map_name(r: Record, n: Text)
    requires
        as_map(r).contains_key(n),
    ensures
        exists|j: int| 0 <= j < r.len() && (#[trigger] r[j]).0 == n,
    decreases r.len(),
{
    if r.last().0 != n {
        lemma_as_map_name(r.drop_last(), n);
        let j = choose|j: int| 0 <= j < r.drop_last().len() && (#[trigger] r.drop_last()[j]).0 == n;
        assert(r[j] == r.drop_last()[j]);
    } else {
        assert(r[r.len() - 1].0 == n);
    }
}

/// (C) A row of the `window` is one to pick from as the row it is made of, with the same cells.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_beside_cells(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    row: Record,
    said: Seq<Value>,
)
    requires
        covers_beside(q, t, keys, aggs),
        said.len() == others_of(aggs).len(),
        picked_good(
            q,
            t,
            ends(keys, the_pick(aggs)),
            picked_by(keys, the_pick(aggs)),
            shown_of(the_pick(aggs)),
        )(row),
    ensures
        picked_good(
            q,
            t,
            ends(keys, the_pick(aggs)),
            picked_by(keys, the_pick(aggs)),
            shown_of(the_pick(aggs)),
        )(over(row, added(aggs, said))),
        forall|name: Text|
            found(t.columns, name) is Some ==> #[trigger] cell(
                t,
                over(row, added(aggs, said)),
                name,
            ) == cell(t, row, name),
{
    let pick = the_pick(aggs);
    let (e, by, shown) = (ends(keys, pick), picked_by(keys, pick), shown_of(pick));
    let o = added(aggs, said);
    let new = over(row, o);
    super::told::lemma_beside_seen(q, t, keys, aggs);
    lemma_ends_said(keys, pick);
    assert(in_order(row));
    let gone = |n: Text| other_names(aggs).contains(n);
    lemma_over_in_order(row, o);
    lemma_over_map(row, o);
    assert forall|n: Text| !gone(n) implies !#[trigger] as_map(o).contains_key(n) by {
        if as_map(o).contains_key(n) {
            lemma_as_map_name(o, n);
            let j = choose|j: int| 0 <= j < o.len() && (#[trigger] o[j]).0 == n;
            assert(other_names(aggs)[j] == n);
        }
    }
    let left = |c: (Text, Value)| !gone(c.0);
    lemma_filter_in_order(row, left);
    lemma_filter_in_order(new, left);
    lemma_less_map(row, gone);
    lemma_less_map(new, gone);
    assert(less(row, gone) =~= row.filter(left));
    assert(less(new, gone) =~= new.filter(left));
    assert(as_map(less(new, gone)) =~= as_map(less(row, gone)));
    lemma_same_columns(less(new, gone), less(row, gone));
    assert forall|name: Text| found(t.columns, name) is Some implies !gone(name) && column(
        Value::Map(new),
        name,
    ) == #[trigger] column(Value::Map(row), name) by {
        lemma_found_column(t.columns, name);
        let c = choose|c: int| 0 <= c < t.columns.len() && (#[trigger] t.columns[c]).0 == name;
        assert forall|n: Text| #[trigger] read_from(name, n) implies !gone(n) by {
            if gone(n) {
                let i = choose|i: int|
                    0 <= i < other_names(aggs).len() && #[trigger] other_names(aggs)[i] == n;
                assert(!read_from(t.columns[c].0, other_names(aggs)[i]));
            }
        }
        assert(read_from(name, name));
        lemma_column_less(row, gone, name);
        lemma_column_less(new, gone, name);
        assert(doubled(t.columns[c].0) == t.columns[c].0);
    }
    assert forall|name: Text| found(t.columns, name) is Some implies #[trigger] kept_as(
        t.stored,
        name,
    ) == name by {
        lemma_found_column(t.columns, name);
        let c = choose|c: int| 0 <= c < t.columns.len() && (#[trigger] t.columns[c]).0 == name;
        assert(doubled(t.columns[c].0) == t.columns[c].0);
    }
    assert(t.stored == Map::<Text, Text>::empty());
    assert forall|name: Text| found(t.columns, name) is Some implies #[trigger] cell(t, new, name)
        == cell(t, row, name) by {
        assert(column(Value::Map(new), name) == column(Value::Map(row), name));
        assert(kept_as(t.stored, name) == name);
    }
    assert(fits_row(q, t, row));
    assert(fits_row(q, t, new)) by {
        assert forall|name: Text| #[trigger]
            found(t.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
            new,
        ).contains_key(kept_as(t.stored, name)) && !(one(
            as_map(new)[kept_as(t.stored, name)],
        ) is Missing) by {
            assert(column(Value::Map(new), name) == column(Value::Map(row), name));
            assert(!gone(name));
            assert(kept_as(t.stored, name) == name);
            assert(as_map(row).contains_key(name));
            assert(!as_map(o).contains_key(name));
        }
    }
    let shape = on_row(q, t, Seq::empty());
    assert forall|k: int| 0 <= k < e.len() implies covers_key(
        on_row(q, t, new),
        shape,
        item_value(#[trigger] e[k]),
    ) by {
        let x = item_value(e[k]);
        assert(covers_key(on_row(q, t, row), shape, item_value(e[k])));
        assert(column_said(x) == Some(by[k]));
        assert(found(t.columns, by[k]) is Some);
        assert(column(Value::Map(new), by[k]) == column(Value::Map(row), by[k]));
        lemma_column_same(q, t, row, new, x, by[k]);
    }
    assert forall|i: int| 0 <= i < named_in(shown).len() implies one(
        cell(t, new, #[trigger] named_in(shown)[i]),
    ) == cell(t, new, named_in(shown)[i]) by {
        assert(found(t.columns, named_in(shown)[i]) is Some);
        assert(cell(t, new, named_in(shown)[i]) == cell(t, row, named_in(shown)[i]));
    }
    assert forall|i: int| 0 <= i < few_of(by, shown).len() implies is_simple(
        cell(t, new, #[trigger] by[i]),
    ) by {
        assert(found(t.columns, by[i]) is Some);
        assert(cell(t, new, by[i]) == cell(t, row, by[i]));
    }
    if shown.ordered {
        assert(found(t.columns, by.last()) is Some);
        assert(cell(t, new, by.last()) == cell(t, row, by.last()));
    }
}

/// (B) The `keep` reads the groups of the cells and picks the best of each.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_beside_best(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    w: World,
    by_k: means_as::Keyed,
    rows: Tuples,
    d: Seq<(Dir, Place)>,
    groups: Seq<Group>,
    picks: Seq<int>,
    out: Tuples,
)
    requires
        covers_beside(q, t, keys, aggs),
        picks_rows(keys, the_pick(aggs)),
        by_k.missing == Some(means_as::Choice::Set(MissingKey::Same)),
        by_k.list == means_as::Choice::Set(opentide_semantics::words::ListKey::Whole),
        forall|i: int|
            0 <= i < rows.len() ==> picked_good(
                q,
                t,
                ends(keys, the_pick(aggs)),
                picked_by(keys, the_pick(aggs)),
                shown_of(the_pick(aggs)),
            )(#[trigger] rows[i].row),
        d == order_read(greatest_of(the_pick(aggs)), shown_of(the_pick(aggs)).ordered),
        is_best_of_each(
            rows,
            keys_by(
                w.env,
                by_k,
                picked_keys(q, t, ends(keys, the_pick(aggs)), shown_of(the_pick(aggs)).ordered),
            ),
            d,
            picked_x(q, t, ends(keys, the_pick(aggs)), shown_of(the_pick(aggs)).ordered),
            groups,
            picks,
            out,
        ),
    ensures
        groups_rows(
            t,
            bare_rows(rows),
            few_of(picked_by(keys, the_pick(aggs)), shown_of(the_pick(aggs))),
            members_of(groups),
        ),
        picks.len() == groups.len(),
        out.len() == picks.len(),
        forall|g: int| 0 <= g < picks.len() ==> 0 <= #[trigger] picks[g] < rows.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_best(
                t,
                bare_rows(rows),
                members_of(groups)[g],
                #[trigger] picks[g],
                greatest_of(the_pick(aggs)),
                x_of(picked_by(keys, the_pick(aggs)), shown_of(the_pick(aggs))),
            ),
        forall|g: int| 0 <= g < out.len() ==> #[trigger] out[g].row == rows[picks[g]].row,
{
    let pick = the_pick(aggs);
    let (e, by, shown) = (ends(keys, pick), picked_by(keys, pick), shown_of(pick));
    let few = few_of(by, shown);
    let all = bare_rows(rows);
    let kf = picked_keys(q, t, e, shown.ordered);
    let vf = picked_x(q, t, e, shown.ordered);
    let of = keys_by(w.env, by_k, kf);
    let keyed = rows.map_values(|one: Tuple| kf(one.row));
    let members = members_of(groups);
    lemma_rows_cells(q, t, keys, pick, rows);
    assert(keyed =~= rows.map_values(
        |one: Tuple| picked_keys(q, t, ends(keys, pick), shown_of(pick).ordered)(one.row),
    ));
    assert(keys_one(of, rows, keyed)) by {
        assert forall|i: int| 0 <= i < rows.len() implies of((#[trigger] rows[i]).row) == seq![
            kf(rows[i].row),
        ] by {
            lemma_row_key(q, t, keys, pick, w, by_k, rows[i].row);
        }
    }
    lemma_groups_cells(t, rows, of, keyed, few, groups);
    assert forall|g: int| 0 <= g < members.len() implies is_best(
        t,
        all,
        members[g],
        #[trigger] picks[g],
        greatest_of(pick),
        x_of(by, shown),
    ) && 0 <= picks[g] < rows.len() by {
        assert(groups[g].rows.contains(picks[g]));
        assert forall|k: int| 0 <= k < members[g].len() implies 0 <= #[trigger] members[g][k]
            < rows.len() by {
            assert(groups[g].rows.contains(groups[g].rows[k]));
        }
        if shown.ordered {
            assert forall|k: int| 0 <= k < members[g].len() implies !(row_stands(
                d,
                as_keys(vf(rows[picks[g]].row)),
                as_keys(vf(rows[#[trigger] members[g][k]].row)),
                1,
            ) is After) by {
                assert(groups[g].rows[k] == members[g][k]);
            }
            lemma_pick_is_best(t, rows, vf, members[g], picks[g], greatest_of(pick), by.last());
        }
    }
    assert forall|g: int| 0 <= g < picks.len() implies 0 <= #[trigger] picks[g] < rows.len() by {
        assert(members[g] == groups[g].rows);
    }
    assert forall|g: int| 0 <= g < out.len() implies #[trigger] out[g].row
        == rows[picks[g]].row by {
        assert(out == those(rows, picks));
    }
}

/// Two rows of one of the groups are of one group.
proof fn lemma_in_one(
    t: Tabled,
    rows: Seq<Record>,
    few: Seq<Text>,
    groups: Seq<Seq<int>>,
    g: int,
    i: int,
    j: int,
)
    requires
        groups_rows(t, rows, few, groups),
        0 <= g < groups.len(),
        groups[g].contains(i),
        groups[g].contains(j),
    ensures
        is_one_group(t, rows[i], rows[j], few),
{
    let a = choose|a: int| 0 <= a < groups[g].len() && groups[g][a] == i;
    let b = choose|b: int| 0 <= b < groups[g].len() && groups[g][b] == j;
    if a < b {
        assert(groups[g][a] < groups[g][b]);
    } else if b < a {
        assert(groups[g][b] < groups[g][a]);
    }
}

/// Rows of one group are in the same of them.
proof fn lemma_same_set(
    t: Tabled,
    rows: Seq<Record>,
    few: Seq<Text>,
    groups: Seq<Seq<int>>,
    g: int,
    h: int,
    i: int,
    j: int,
)
    requires
        groups_rows(t, rows, few, groups),
        0 <= g < groups.len(),
        0 <= h < groups.len(),
        groups[g].contains(i),
        groups[h].contains(j),
        is_one_group(t, rows[i], rows[j], few),
    ensures
        g == h,
{
    assert(groups[g].contains(groups[g][0]));
    assert(groups[h].contains(groups[h][0]));
    lemma_in_one(t, rows, few, groups, g, groups[g][0], i);
    lemma_in_one(t, rows, few, groups, h, groups[h][0], j);
    if g < h {
        assert(!is_one_group(t, rows[groups[g][0]], rows[groups[h][0]], few));
    } else if h < g {
        assert(!is_one_group(t, rows[groups[h][0]], rows[groups[g][0]], few));
    }
}

/// The best row of a group of the rows out is the best of its group of the rows in.
#[verifier::spinoff_prover]
proof fn lemma_group_best(
    t: Tabled,
    all: Seq<Record>,
    mid: Seq<Record>,
    few: Seq<Text>,
    members: Seq<Seq<int>>,
    which: Seq<int>,
    heaps: Seq<Seq<int>>,
    h: int,
    g: int,
    best: int,
    greatest: bool,
    x: Option<Text>,
)
    requires
        groups_rows(t, all, few, members),
        groups_rows(t, mid, few, heaps),
        0 <= h < members.len(),
        0 <= g < heaps.len(),
        0 <= best < mid.len(),
        which.len() == mid.len(),
        members[h].contains(which[best]),
        is_best(t, mid, heaps[g], best, greatest, x),
        forall|i: int| 0 <= i < all.len() ==> #[trigger] which.contains(i),
        forall|k: int|
            0 <= k < mid.len() ==> 0 <= #[trigger] which[k] < all.len() && cells_of(t, mid[k], few)
                == cells_of(t, all[which[k]], few) && (x matches Some(c) ==> cell(t, mid[k], c)
                == cell(t, all[which[k]], c)),
    ensures
        is_best(t, all, members[h], which[best], greatest, x),
{
    assert(0 <= which[best] < all.len());
    assert forall|m: int| 0 <= m < members[h].len() && x is Some implies {
        let c = x->0;
        let (a, b) = (cell(t, all[#[trigger] members[h][m]], c), cell(t, all[which[best]], c));
        &&& b is Missing ==> a is Missing
        &&& a is Missing || !better(a, b, greatest)
    } by {
        let i = members[h][m];
        assert(members[h].contains(i));
        assert(which.contains(i));
        let k = choose|k: int| 0 <= k < which.len() && which[k] == i;
        assert(which[k] == i);
        lemma_in_one(t, all, few, members, h, i, which[best]);
        assert(in_a_group(heaps, k));
        let g2 = choose|g2: int| 0 <= g2 < heaps.len() && (#[trigger] heaps[g2]).contains(k);
        lemma_same_set(t, mid, few, heaps, g2, g, k, best);
        let j = choose|j: int| 0 <= j < heaps[g].len() && heaps[g][j] == k;
        assert(heaps[g][j] == k);
    }
}

/// The sets that the picked rows come from are the groups of the rows in, where the window's rows
/// are those rows by another order and fall into the same groups.
#[verifier::spinoff_prover]
proof fn lemma_homes_group(
    t: Tabled,
    all: Seq<Record>,
    mid: Seq<Record>,
    few: Seq<Text>,
    members: Seq<Seq<int>>,
    which: Seq<int>,
    heaps: Seq<Seq<int>>,
    chosen: Seq<int>,
    homes: Seq<int>,
)
    requires
        groups_rows(t, all, few, members),
        groups_rows(t, mid, few, heaps),
        which.len() == all.len(),
        mid.len() == all.len(),
        forall|i: int| 0 <= i < all.len() ==> #[trigger] which.contains(i),
        forall|k: int|
            #![trigger which[k]]
            #![trigger mid[k]]
            0 <= k < mid.len() ==> 0 <= which[k] < all.len() && cells_of(t, mid[k], few)
                == cells_of(t, all[which[k]], few),
        chosen.len() == heaps.len(),
        homes.len() == chosen.len(),
        forall|g: int| 0 <= g < chosen.len() ==> 0 <= #[trigger] chosen[g] < mid.len(),
        forall|g: int|
            0 <= g < homes.len() ==> 0 <= #[trigger] homes[g] < members.len()
                && members[homes[g]].contains(which[chosen[g]]) && heaps[g].contains(chosen[g]),
    ensures
        groups_rows(t, all, few, Seq::new(homes.len(), |g: int| members[homes[g]])),
{
    let picks = Seq::new(chosen.len(), |g: int| which[chosen[g]]);
    let sets = Seq::new(homes.len(), |g: int| members[homes[g]]);
    assert forall|g: int| 0 <= g < chosen.len() implies {
        &&& (#[trigger] sets[g]).len() > 0
        &&& sets[g].contains(picks[g])
        &&& 0 <= picks[g] < all.len()
    } by {
        assert(0 <= homes[g] < members.len());
        assert(0 <= homes[g] < members.len() && 0 <= which[chosen[g]] < all.len());
    }
    assert forall|g: int, k: int| 0 <= g < sets.len() && 0 <= k < sets[g].len() implies 0
        <= #[trigger] sets[g][k] < all.len() by {
        assert(0 <= homes[g] < members.len() && 0 <= which[chosen[g]] < all.len());
    }
    assert forall|g: int, k: int, m: int|
        0 <= g < sets.len() && 0 <= k < m < sets[g].len() implies #[trigger] sets[g][k]
        < #[trigger] sets[g][m] && is_one_group(t, all[sets[g][k]], all[sets[g][m]], few) by {
        assert(0 <= homes[g] < members.len() && 0 <= which[chosen[g]] < all.len());
    }
    assert forall|g: int, h: int| 0 <= g < h < sets.len() implies !is_one_group(
        t,
        all[(#[trigger] sets[g])[0]],
        all[(#[trigger] sets[h])[0]],
        few,
    ) by {
        assert(0 <= homes[g] < members.len() && 0 <= which[chosen[g]] < all.len());
        assert(0 <= homes[h] < members.len() && 0 <= which[chosen[h]] < all.len());
        lemma_in_one(t, all, few, members, homes[g], sets[g][0], picks[g]);
        lemma_in_one(t, all, few, members, homes[h], sets[h][0], picks[h]);
        if is_one_group(t, mid[chosen[g]], mid[chosen[h]], few) {
            lemma_same_set(t, mid, few, heaps, g, h, chosen[g], chosen[h]);
        }
    }
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] in_a_group(sets, i) by {
        assert(which.contains(i));
        let k = choose|k: int| 0 <= k < which.len() && which[k] == i;
        assert(in_a_group(heaps, k));
        let g = choose|g: int| 0 <= g < heaps.len() && (#[trigger] heaps[g]).contains(k);
        assert(0 <= homes[g] < members.len());
        lemma_in_one(t, mid, few, heaps, g, k, chosen[g]);
        assert(0 <= which[chosen[g]] < all.len());
        assert(in_a_group(members, i));
        let a = choose|a: int| 0 <= a < members.len() && (#[trigger] members[a]).contains(i);
        assert(0 <= which[k] < all.len());
        lemma_same_set(t, all, few, members, a, homes[g], i, picks[g]);
        assert(sets[g].contains(i));
    }
}

/// (K) The groups and picks over the window's rows are groups and picks over the rows in.
#[verifier::spinoff_prover]
proof fn lemma_beside_groups(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    which: Seq<int>,
    mid: Seq<Record>,
    heaps: Seq<Seq<int>>,
    chosen: Seq<int>,
    kept: Seq<Record>,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        rows_covered(q, t, keys_of(s), aggregates_of(s), all),
        is_windowed(q, t, keys_of(s), aggregates_of(s), all, members, which, mid),
        groups_rows(
            t,
            mid,
            few_of(
                picked_by(keys_of(s), the_pick(aggregates_of(s))),
                shown_of(the_pick(aggregates_of(s))),
            ),
            heaps,
        ),
        chosen.len() == heaps.len(),
        kept.len() == chosen.len(),
        forall|g: int| 0 <= g < chosen.len() ==> 0 <= #[trigger] chosen[g] < mid.len(),
        forall|g: int|
            0 <= g < heaps.len() ==> is_best(
                t,
                mid,
                heaps[g],
                #[trigger] chosen[g],
                greatest_of(the_pick(aggregates_of(s))),
                x_of(
                    picked_by(keys_of(s), the_pick(aggregates_of(s))),
                    shown_of(the_pick(aggregates_of(s))),
                ),
            ),
        forall|g: int| 0 <= g < kept.len() ==> #[trigger] kept[g] == mid[chosen[g]],
    ensures
        exists|sets: Seq<Seq<int>>, picks: Seq<int>, vals: Seq<Seq<Value>>|
            #![trigger is_kept(q, t, s, all, sets, picks, vals, kept)]
            is_kept(q, t, s, all, sets, picks, vals, kept),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    let (e, by, shown) = (ends(keys, pick), picked_by(keys, pick), shown_of(pick));
    let few = few_of(by, shown);
    super::told::lemma_beside_seen(q, t, keys, aggs);
    let wit = |k: int|
        choose|h: int, said: Seq<Value>|
            {
                &&& 0 <= h < members.len()
                &&& members[h].contains(which[k])
                &&& #[trigger] is_said_beside(q, t, aggs, rows_at(all, members[h]), said)
                &&& mid[k] == over(all[which[k]], added(aggs, said))
            };
    assert forall|k: int| 0 <= k < mid.len() implies {
        &&& 0 <= #[trigger] which[k] < all.len()
        &&& 0 <= wit(k).0 < members.len()
        &&& members[wit(k).0].contains(which[k])
        &&& is_said_beside(q, t, aggs, rows_at(all, members[wit(k).0]), wit(k).1)
        &&& mid[k] == over(all[which[k]], added(aggs, wit(k).1))
        &&& cells_of(t, mid[k], few) == cells_of(t, all[which[k]], few)
        &&& x_of(by, shown) matches Some(x) ==> cell(t, mid[k], x) == cell(t, all[which[k]], x)
    } by {
        assert(is_row_beside(q, t, aggs, all, members, which[k], mid[k]));
        let a = all[which[k]];
        assert(picked_good(q, t, e, by, shown)(a));
        lemma_beside_cells(q, t, keys, aggs, a, wit(k).1);
        assert forall|j: int| 0 <= j < few.len() implies cell(t, mid[k], #[trigger] few[j]) == cell(
            t,
            a,
            few[j],
        ) by {
            assert(few[j] == by[j]);
            assert(found(t.columns, by[j]) is Some);
        }
        assert(cells_of(t, mid[k], few) =~= cells_of(t, a, few));
        if x_of(by, shown) is Some {
            assert(found(t.columns, by.last()) is Some);
        }
    }
    let picks = Seq::new(chosen.len(), |g: int| which[chosen[g]]);
    let sets = Seq::new(chosen.len(), |g: int| members[wit(chosen[g]).0]);
    let vals = Seq::new(chosen.len(), |g: int| wit(chosen[g]).1);
    let homes = Seq::new(chosen.len(), |g: int| wit(chosen[g]).0);
    assert forall|g: int| 0 <= g < chosen.len() implies {
        &&& 0 <= #[trigger] homes[g] < members.len()
        &&& members[homes[g]].contains(which[chosen[g]])
        &&& heaps[g].contains(chosen[g])
    } by {
        assert(0 <= chosen[g] < mid.len());
        assert(0 <= which[chosen[g]] < all.len());
        assert(is_best(t, mid, heaps[g], chosen[g], greatest_of(pick), x_of(by, shown)));
    }
    lemma_homes_group(t, all, mid, few, members, which, heaps, chosen, homes);
    assert(sets =~= Seq::new(homes.len(), |g: int| members[homes[g]]));
    assert forall|g: int| 0 <= g < chosen.len() implies (#[trigger] sets[g]).contains(picks[g]) && 0
        <= picks[g] < all.len() by {
        assert(0 <= homes[g] < members.len());
        assert(0 <= which[chosen[g]] < all.len());
    }
    assert(groups_rows(t, all, few, sets));
    assert forall|g: int| 0 <= g < sets.len() implies is_best(
        t,
        all,
        sets[g],
        #[trigger] picks[g],
        greatest_of(pick),
        x_of(by, shown),
    ) by {
        assert(0 <= chosen[g] < mid.len());
        assert(sets[g].contains(picks[g]));
        lemma_group_best(
            t,
            all,
            mid,
            few,
            members,
            which,
            heaps,
            wit(chosen[g]).0,
            g,
            chosen[g],
            greatest_of(pick),
            x_of(by, shown),
        );
    }
    assert forall|g: int| 0 <= g < sets.len() implies (#[trigger] vals[g]).len() == others_of(
        aggs,
    ).len() && forall|j: int|
        0 <= j < others_of(aggs).len() ==> super::super::super::grouped::may_say(
            q,
            t,
            others_of(aggs)[j],
            rows_at(all, sets[g]),
            #[trigger] vals[g][j],
        ) by {
        assert(0 <= chosen[g] < mid.len());
        assert(0 <= which[chosen[g]] < all.len());
        assert(is_said_beside(q, t, aggs, rows_at(all, sets[g]), vals[g]));
    }
    assert forall|i: int| 0 <= i < all.len() implies picks_at(t, #[trigger] all[i], by, shown) by {
        assert(picked_good(q, t, e, by, shown)(all[i]));
    }
    assert forall|g: int| 0 <= g < kept.len() implies #[trigger] kept[g] == over(
        all[picks[g]],
        added(aggs, vals[g]),
    ) by {
        assert(kept[g] == mid[chosen[g]]);
        assert(0 <= chosen[g] < mid.len());
        assert(0 <= which[chosen[g]] < all.len());
    }
    assert(is_kept(q, t, s, all, sets, picks, vals, kept));
}

/// One row of each group of the rows in, with what is said of the group.
pub(super) open spec fn is_kept(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
    kept: Seq<Record>,
) -> bool {
    &&& super::told::is_made(q, t, s, all, members, picks, vals)
    &&& kept.len() == members.len()
    &&& forall|g: int|
        0 <= g < kept.len() ==> #[trigger] kept[g] == over(
            all[picks[g]],
            added(aggregates_of(s), vals[g]),
        )
    &&& forall|g: int|
        0 <= g < kept.len() ==> #[trigger] is_said_beside(
            q,
            t,
            aggregates_of(s),
            rows_at(all, members[g]),
            vals[g],
        )
}

/// The `keep` over the `window` gives one row of each group of the rows in.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_beside_keep_at(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Walked,
    to: Table,
    q: Asked,
    t: Tabled,
    w: World,
    window: opentide_semantics::json::Json,
    made: opentide_semantics::json::Json,
    kept: opentide_semantics::json::Json,
    order: Order,
    p1: means_as::Plan,
    at1: Scope,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_walked_beside(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
        all_suit(walked.calls, saids_of(values_in(others_of(aggregates_of(s))))),
        had_room(k, after),
        gives(from.plan.formal(), after.s.named(), q, t),
        is_window_of(
            window,
            from.plan.formal(),
            per_of(walked.made, shown_of(the_pick(aggregates_of(s)))),
            walked.aggs,
        ),
        is_completed(made, window, walked.set),
        is_keep_of(
            kept,
            made,
            per_of(walked.made, shown_of(the_pick(aggregates_of(s)))),
            walked.made.last().0,
            greatest_of(the_pick(aggregates_of(s))),
            shown_of(the_pick(aggregates_of(s))).ordered,
        ),
        order.formal() == order_said(
            walked.made.last().0,
            greatest_of(the_pick(aggregates_of(s))),
            shown_of(the_pick(aggregates_of(s))).ordered,
        ),
        says_plan(kept, p1),
        runs(q, w, after.s.named()),
        stood(t, at1),
    ensures
        match table(w, p1, at1) {
            Err(stop) => (t.may)(Err(stop)),
            Ok(out) => exists|
                all: Seq<Record>,
                sets: Seq<Seq<int>>,
                chosen: Seq<int>,
                vals: Seq<Seq<Value>>,
            |
                #![trigger is_kept(q, t, s, all, sets, chosen, vals, bare_rows(out))]
                is_kept(q, t, s, all, sets, chosen, vals, bare_rows(out)),
        },
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    let (e, by, shown) = (ends(keys, pick), picked_by(keys, pick), shown_of(pick));
    let per = per_of(walked.made, shown);
    let x = walked.made.last().0;
    let greatest = greatest_of(pick);
    let ordered = shown.ordered;
    super::told::lemma_beside_seen(q, t, keys, aggs);
    lemma_ends_said(keys, pick);
    assert(picked_values(keys, pick) == values_in(e));
    crate::kql::sourced::lemma_at_hand(k, q);
    assert(reads_table(k, walked.row0, q, t));
    assert(walked.made.len() == e.len());
    lemma_beside_typed(k, from, after, s, walked, to, q, t, w);
    lemma_best_node(
        kept,
        made,
        by_whom(1u32.formal(), crate::form::From::Engine),
        per,
        MissingKey::Same.formal(),
        order,
        p1,
    );
    if let means_as::Plan::Keep { input: p2, per: by_k, order: said, .. } = p1 {
        let at2 = at1.part(0);
        lemma_beside_completed(k, from, after, s, walked, to, q, t, w, window, made, *p2, at2);
        let kf = picked_keys(q, t, e, ordered);
        let vf = picked_x(q, t, e, ordered);
        let good = picked_good(q, t, e, by, shown);
        let keys_said = said->Set_0;
        lemma_order_read(w, order, x, greatest, ordered, keys_said);
        let d = directions(w.env, keys_said);
        assert forall|here: Scope, n: int|
            within(here, at1) && good(here.row) && 0 <= n
                < by_k.terms.len() implies #[trigger] crate::told::gives(
            w,
            by_k.terms[n],
            here,
            kf(here.row)[n],
        ) by {
            assert(per[n] == walked.made[n].0);
            lemma_end_given(
                k,
                walked.row0,
                walked.mid,
                walked.row1,
                q,
                t,
                e,
                walked.made,
                w,
                here,
                by_k.terms[n],
                n,
            );
        }
        assert forall|here: Scope, n: int|
            within(here, at1) && good(here.row) && 0 <= n
                < keys_said.len() implies #[trigger] crate::told::gives(
            w,
            keys_said[n].by,
            here,
            vf(here.row)[n],
        ) by {
            lemma_end_given(
                k,
                walked.row0,
                walked.mid,
                walked.row1,
                q,
                t,
                e,
                walked.made,
                w,
                here,
                keys_said[n].by,
                walked.made.len() - 1,
            );
        }
        let of = keys_by(w.env, by_k, kf);
        assert forall|row: Record| (#[trigger] of(row)).len() == 1 by {
            lemma_one_key_in(kf(row));
        }
        let given = table(w, *p2, at2);
        if let Err(stop) = given {
            lemma_best_rows(w, p1, at1, kf, vf, good);
        }
        if let Ok(rows) = given {
            let (all, members, which) = choose|
                all: Seq<Record>,
                members: Seq<Seq<int>>,
                which: Seq<int>,
            |
                #![trigger is_windowed(q, t, keys, aggs, all, members, which, bare_rows(rows))]
                rows_covered(q, t, keys, aggs, all) && is_windowed(
                    q,
                    t,
                    keys,
                    aggs,
                    all,
                    members,
                    which,
                    bare_rows(rows),
                );
            assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
                let mid = bare_rows(rows);
                assert(mid[i] == rows[i].row);
                let j = which[i];
                assert(is_row_beside(q, t, aggs, all, members, j, mid[i]));
                let (g, said) = choose|g: int, said: Seq<Value>|
                    {
                        &&& 0 <= g < members.len()
                        &&& members[g].contains(j)
                        &&& #[trigger] is_said_beside(q, t, aggs, rows_at(all, members[g]), said)
                        &&& mid[i] == over(all[j], added(aggs, said))
                    };
                assert(good(all[j]));
                lemma_beside_cells(q, t, keys, aggs, all[j], said);
            }
            lemma_best_rows(w, p1, at1, kf, vf, good);
            let out1 = table(w, p1, at1)->Ok_0;
            let (groups, picks) = choose|groups: Seq<Group>, picks: Seq<int>| #[trigger]
                is_best_of_each(rows, of, d, vf, groups, picks, out1);
            lemma_beside_best(q, t, keys, aggs, w, by_k, rows, d, groups, picks, out1);
            let mid = bare_rows(rows);
            let few = bare_rows(out1);
            assert forall|g: int| 0 <= g < few.len() implies #[trigger] few[g] == mid[picks[g]] by {
                assert(out1[g].row == rows[picks[g]].row);
            }
            lemma_beside_groups(q, t, s, all, members, which, mid, members_of(groups), picks, few);
        }
    }
}

/// The plan gives, at one reading and one place, rows that show one of each group.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(super) proof fn lemma_beside_kept(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Walked,
    to: Table,
    q: Asked,
    t: Tabled,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_walked_beside(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
        all_suit(walked.calls, saids_of(values_in(others_of(aggregates_of(s))))),
        had_room(k, after),
        gives(from.plan.formal(), after.s.named(), q, t),
        known(to.columns@) == after_stage(q, t, s).columns,
        says_plan(to.plan.formal(), p),
        runs(q, w, after.s.named()),
        stood(t, at),
    ensures
        match table(w, p, at) {
            Err(stop) => (t.may)(Err(stop)),
            Ok(out) => exists|
                all: Seq<Record>,
                members: Seq<Seq<int>>,
                picks: Seq<int>,
                vals: Seq<Seq<Value>>,
            | #[trigger]
                shows_made(q, t, s, all, members, picks, vals, bare_rows(out)),
        },
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    let (e, by, shown) = (ends(keys, pick), picked_by(keys, pick), shown_of(pick));
    let per = per_of(walked.made, shown);
    let x = walked.made.last().0;
    let greatest = greatest_of(pick);
    let ordered = shown.ordered;
    super::told::lemma_beside_seen(q, t, keys, aggs);
    lemma_ends_said(keys, pick);
    assert(picked_values(keys, pick) == values_in(e));
    crate::kql::sourced::lemma_at_hand(k, q);
    assert(reads_table(k, walked.row0, q, t));
    assert(walked.made.len() == e.len());
    assert(walked.calls.len() == others_of(aggs).len());
    let (window, made, kept, list) = choose|
        window: opentide_semantics::json::Json,
        made: opentide_semantics::json::Json,
        kept: opentide_semantics::json::Json,
        list: Seq<String>,
    |
        {
            &&& #[trigger] is_only(to.plan.formal(), kept, list)
            &&& #[trigger] is_window_of(window, from.plan.formal(), per, walked.aggs)
            &&& #[trigger] is_completed(made, window, walked.set)
            &&& is_keep_of(kept, made, per, x, greatest, ordered)
            &&& read_names(list) == known(to.columns@).map_values(|c: (Text, Type)| c.0)
        };
    let names = known(to.columns@).map_values(|c: (Text, Type)| c.0);
    lemma_projects(to.plan.formal(), kept, Seq::empty(), list, p);
    assert(list.map_values(|n: String| n@) =~= names);
    lemma_cut_rows(w, p, at, names);
    let order = choose|order: Order| #[trigger] order.formal() == order_said(x, greatest, ordered);
    if let means_as::Plan::Map { input: p1, .. } = p {
        let at1 = at.part(0);
        lemma_beside_keep_at(
            k,
            from,
            after,
            s,
            walked,
            to,
            q,
            t,
            w,
            window,
            made,
            kept,
            order,
            *p1,
            at1,
        );
        if let Ok(out1) = table(w, *p1, at1) {
            let few = bare_rows(out1);
            let (all, sets, chosen, vals) = choose|
                all: Seq<Record>,
                sets: Seq<Seq<int>>,
                chosen: Seq<int>,
                vals: Seq<Seq<Value>>,
            |
                #![trigger is_kept(q, t, s, all, sets, chosen, vals, few)]
                is_kept(q, t, s, all, sets, chosen, vals, few);
            let last = bare_rows(table(w, p, at)->Ok_0);
            assert(last.len() == few.len());
            assert forall|g: int| 0 <= g < last.len() implies shows_alike(
                shown_as(q, t, s),
                #[trigger] last[g],
                made_rows(t, s, all, sets, chosen, vals)[g],
            ) && fits_row(q, after_stage(q, t, s), last[g]) by {
                assert(last[g] == cut(out1[g].row, names));
                assert(few[g] == out1[g].row);
                let typed = typed_of(aggs, walked.calls);
                assert(typed.map_values(|c: (Text, Type)| c.0) =~= other_names(aggs));
                assert(known(from.columns@) == t.columns);
                assert(beside_columns(t.columns, by, shown, typed, picking_at(aggs)) == known(
                    to.columns@,
                ));
                lemma_beside_shown(q, t, s, all, sets, chosen, vals, few, names, typed, g);
            }
            assert(shows_made(q, t, s, all, sets, chosen, vals, last));
        }
    }
}

} // verus!
