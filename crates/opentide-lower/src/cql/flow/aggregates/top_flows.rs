//! The nodes of `top()` are a flow of the shape behind the stage of `top()`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{as_keys, with_ints};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, key, keys, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{estimates_counts, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{self, more, top_exact, weigh_count};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{Reading, alone, gathered, texts};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::orders::in_any_order;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Events, there};
#[cfg(verus_keep_ghost)]
use super::super::columns::{lemma_columns_apart, lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::super::folds::row_event;
#[cfg(verus_keep_ghost)]
use super::super::folds_extreme::a_number;
#[cfg(verus_keep_ghost)]
use super::super::folds_list::{own_names, stands};
#[cfg(verus_keep_ghost)]
use super::super::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::ways::by_keys;
#[cfg(verus_keep_ghost)]
use super::super::{
    May, Shape, alike, all_alike, arranged, asked, behind, events, fit, flows, in_turn, sits,
};
#[cfg(verus_keep_ghost)]
use super::general_rows::{lemma_mixed_row, names_in};
#[cfg(verus_keep_ghost)]
use super::groups::{can_group, key_values};
#[cfg(verus_keep_ghost)]
use super::top::greatest;
#[cfg(verus_keep_ghost)]
use super::top_chain::{
    aside, counts_under, grouped_rows, lemma_shown_rows, most_first, read_texts, reordered,
    rows_in_turn, shown_events,
};
#[cfg(verus_keep_ghost)]
use super::top_nodes::{
    counted_row, groups_by, keeps_most, lemma_top_plan, numbers_groups, passes_few, remade_column,
    shown_count,
};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{is_sorted, stands as stand};
#[cfg(verus_keep_ghost)]
use crate::told::{arranged::lemma_some_order, gives};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;

verus! {

/// The input of the `group` under the other five nodes of `top()`.
pub open spec fn under_top(p: means::Plan) -> means::Plan {
    *p->Map_input->Map_input->Filter_input->Keep_input->Window_input->Group_input
}

/// Where that input is read.
pub open spec fn at_top(at: Scope) -> Scope {
    at.part(0).part(0).part(0).part(0).part(0).part(0)
}

/// The six nodes are those of `top()`, over these rows.
pub open spec fn top_shaped(
    w: World,
    p: means::Plan,
    at: Scope,
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    column: Text,
    count: Text,
    estimate: Text,
    total: Text,
    limit: nat,
    rows: Table,
) -> bool {
    &&& p matches means::Plan::Map { input, set, keep, drop } && {
        &&& set.len() == 0 && keep is None && drop.like.len() == 0 && drop.names.len() == 3
        &&& forall|c: Text| #[trigger]
            drop.names.contains(c) <==> c == count || c == estimate || c == total
    }
    &&& *p->Map_input matches means::Plan::Map { input, set, keep, drop } && {
        &&& set.len() == 1 && set[0].0 == column && keep is None
        &&& drop.names.len() == 0 && drop.like.len() == 0
        &&& forall|here: Scope|
            crate::told::rows::within(here, at.part(0)) && counted_row(count, estimate, total)(
                here.row,
            ) ==> #[trigger] gives(w, set[0].1, here, shown_count(count, estimate, total)(here.row))
    }
    &&& passes_few(w, *p->Map_input->Map_input, at.part(0).part(0), count, estimate, total)
    &&& keeps_most(w, *p->Map_input->Map_input->Filter_input, count, limit)
    &&& numbers_groups(w, *p->Map_input->Map_input->Filter_input->Keep_input, total)
    &&& groups_by(
        w,
        *p->Map_input->Map_input->Filter_input->Keep_input->Window_input,
        at.part(0).part(0).part(0).part(0).part(0),
        g,
        s,
        fields,
        rows,
        count,
        estimate,
    )
}

/// A plan of the draft is those six nodes over the input, wherever it stands.
#[verifier::opaque]
pub open spec fn top_node(
    j: formal::Json,
    input: formal::Json,
    names_p: Names,
    s: Shape,
    may: May,
    fields: Seq<Text>,
    column: Text,
    count: Text,
    estimate: Text,
    total: Text,
    limit: nat,
) -> bool {
    forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names_p) && #[trigger] says_plan(j, p) ==> says_plan(input, under_top(p)) && (
        #[trigger] table(w, under_top(p), at_top(at)) matches Ok(rows) ==> sits(
            ground(w),
            s,
            may,
            rows,
        ) ==> top_shaped(
            w,
            p,
            at,
            ground(w),
            s,
            fields,
            column,
            count,
            estimate,
            total,
            limit,
            rows,
        ))
}

/// The columns of `top()`: the fields of the key, then the number.
pub open spec fn top_to(fields: Seq<Text>, name: Text) -> Seq<(Text, bool)> {
    texts(fields).push((name, true))
}

/// What the key of each row of a flow reads is one string of its event.
proof fn lemma_read_texts(g: Ground, s: Shape, fields: Seq<Text>, rows: Table)
    requires
        can_group(fields),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
    ensures
        read_texts(g, s, fields, rows),
        forall|i: int, f: int|
            0 <= i < rows.len() && 0 <= f < fields.len() ==> one_string(
                #[trigger] events(g, s, rows)[i](fields[f]),
            ),
{
    reveal(read_texts);
    assert forall|i: int, f: int| 0 <= i < rows.len() && 0 <= f < fields.len() implies {
        let read = #[trigger] events(g, s, rows)[i](fields[f]);
        let k = key_values(g, s, fields, rows[i].row)[f];
        &&& one_string(read)
        &&& k == cast(read, Kind::Str, None, Fraction::Cut)
        &&& (k is Missing) == (read is Missing)
        &&& one(k) == k
    } by {
        assert(fit(g, s, rows[i].row));
        assert(fields[f].len() > 0);
        lemma_field_settled(g, s.query, s.cols, rows[i].row, fields[f]);
        let read = field(asked(g, s.query, s.cols, rows[i].row), fields[f]);
        assert(events(g, s, rows)[i](fields[f]) == read);
        reveal_with_fuel(one, 2);
    }
}

/// A row of the last node is one of the flow behind `top()`: a field of its event is the
/// field of its group, or the number that the group shows.
proof fn lemma_top_row(
    g: Ground,
    t: Shape,
    fields: Seq<Text>,
    name: Text,
    of: Record,
    row: Record,
    count: Text,
    estimate: Text,
    total: Text,
)
    requires
        own_names(fields.push(name)),
        t.cols == sets_in(gathered(), top_to(fields, name)),
        forall|r: Record| #[trigger] (t.also)(g, r),
        counted_row(count, estimate, total)(of),
        aside(fields, count),
        aside(fields, estimate),
        aside(fields, total),
        column_of(name) != count,
        column_of(name) != estimate,
        column_of(name) != total,
        forall|f: int|
            0 <= f < fields.len() ==> value_at(of, column_of(#[trigger] fields[f])) is Str
                || value_at(of, column_of(fields[f])) is Missing,
        forall|c: Text| #[trigger]
            value_at(of, c) is Missing || c == count || c == estimate || c == total || !aside(
                fields,
                c,
            ),
        forall|c: Text| #[trigger]
            value_at(row, c) == remade_column(of, c, column_of(name), count, estimate, total),
    ensures
        fit(g, t, row),
        value_at(row, column_of(name)) == shown_count(count, estimate, total)(of),
        row_event(g, t, row)(name) == shown_count(count, estimate, total)(of),
        forall|f: int|
            0 <= f < fields.len() ==> row_event(g, t, row)(#[trigger] fields[f]) == value_at(
                of,
                column_of(fields[f]),
            ),
        forall|n: Text|
            n != name && !(n.len() > 0 && fields.contains(n)) ==> #[trigger] row_event(g, t, row)(
                n,
            ) is Missing,
{
    let all = fields.push(name);
    let to = top_to(fields, name);
    let shown = shown_count(count, estimate, total)(of);
    assert(names_in(to) =~= all);
    let values = Seq::new(
        all.len(),
        |i: int|
            if i < fields.len() {
                value_at(of, column_of(fields[i]))
            } else {
                shown
            },
    );
    assert(shown is Int || shown is Real);
    assert forall|i: int| 0 <= i < all.len() implies value_at(row, column_of(#[trigger] all[i]))
        == values[i] by {
        let c = column_of(all[i]);
        assert(value_at(row, c) == remade_column(of, c, column_of(name), count, estimate, total));
        if i < fields.len() {
            assert(all[i] == fields[i]);
            assert(all[i] != all[fields.len() as int]);
            lemma_columns_apart(fields[i], name);
        }
    }
    assert forall|c: Text| #[trigger]
        value_at(row, c) is Missing || exists|i: int|
            0 <= i < all.len() && c == column_of(#[trigger] all[i]) by {
        if !(value_at(row, c) is Missing) {
            if c == column_of(name) {
                assert(c == column_of(all[fields.len() as int]));
            } else {
                assert(value_at(row, c) == value_at(of, c));
                let f = choose|f: int|
                    0 <= f < fields.len() && c == column_of(#[trigger] fields[f]);
                assert(c == column_of(all[f]));
            }
        }
    }
    assert(stands(names_in(to), values, row));
    assert forall|i: int| 0 <= i < values.len() implies settled(#[trigger] values[i]) && one_string(
        values[i],
    ) && (to[i].1 ==> a_number(values[i])) by {
        reveal_with_fuel(one, 2);
        if i < fields.len() {
            assert(values[i] == value_at(of, column_of(fields[i])));
            assert(!to[i].1);
        }
    }
    lemma_mixed_row(g, t, to, values, row);
    assert(name == all[fields.len() as int]);
    assert(name.len() > 0);
    assert(values[fields.len() as int] == shown);
    assert forall|f: int| 0 <= f < fields.len() implies row_event(g, t, row)(#[trigger] fields[f])
        == value_at(of, column_of(fields[f])) by {
        assert(all[f] == fields[f]);
        assert(values[f] == value_at(of, column_of(fields[f])));
    }
    assert forall|n: Text|
        n != name && !(n.len() > 0 && fields.contains(n)) implies #[trigger] row_event(g, t, row)(
        n,
    ) is Missing by {
        if n.len() > 0 {
            let c = column_of(n);
            if !(value_at(row, c) is Missing) {
                let i = choose|i: int| 0 <= i < all.len() && c == column_of(#[trigger] all[i]);
                lemma_columns_apart(n, all[i]);
                if i < fields.len() {
                    assert(all[i] == fields[i]);
                } else {
                    assert(all[i] == name);
                }
            }
        }
    }
}

/// The fields of a group's row are texts.
proof fn lemma_top_texts(
    present: Events,
    fields: Seq<Text>,
    members: Seq<Seq<int>>,
    numbered: Table,
    count: Text,
    estimate: Text,
    total: Text,
)
    requires
        grouped_rows(present, fields, members, numbered, count, estimate, total),
        forall|k: int, f: int|
            0 <= k < present.len() && 0 <= f < fields.len() ==> one_string(
                #[trigger] present[k](fields[f]),
            ),
    ensures
        numbered.len() == members.len(),
        forall|i: int|
            0 <= i < numbered.len() ==> value_at((#[trigger] numbered[i]).row, total) == Value::Int(
                members.len() as int,
            ) && value_at(numbered[i].row, count) == Value::Int(members[i].len() as int),
        forall|i: int, f: int|
            0 <= i < numbered.len() && 0 <= f < fields.len() ==> value_at(
                (#[trigger] numbered[i]).row,
                column_of(#[trigger] fields[f]),
            ) is Str || value_at(numbered[i].row, column_of(fields[f])) is Missing,
        forall|i: int, c: Text|
            0 <= i < numbered.len() ==> #[trigger] value_at(numbered[i].row, c) is Missing || c
                == count || c == estimate || c == total || !aside(fields, c),
{
    reveal(grouped_rows);
    assert forall|i: int, f: int| 0 <= i < numbered.len() && 0 <= f < fields.len() implies value_at(
        (#[trigger] numbered[i]).row,
        column_of(#[trigger] fields[f]),
    ) is Str || value_at(numbered[i].row, column_of(fields[f])) is Missing by {
        assert(members[i].len() > 0 && aggregates::places(members[i], present.len()));
        let k = members[i][0];
        assert(0 <= k < present.len());
        assert(one_string(present[k](fields[f])));
        reveal_with_fuel(with_ints, 2);
    }
}

/// The order of some rows by their numbers, the greatest first.
proof fn lemma_by_number(out: Table, column: Text, made: Events, name: Text) -> (turn: Seq<int>)
    requires
        made.len() == out.len(),
        forall|i: int|
            0 <= i < out.len() ==> #[trigger] made[i](name) == value_at(out[i].row, column),
        forall|i: int|
            0 <= i < out.len() ==> (#[trigger] value_at(out[i].row, column) is Int || value_at(
                out[i].row,
                column,
            ) is Real),
    ensures
        is_order(turn, out.len()),
        forall|i: int, j: int|
            0 <= i < j < out.len() ==> !more(
                (#[trigger] made[turn[j]])(name),
                (#[trigger] made[turn[i]])(name),
            ),
{
    let read = |r: Record| seq![value_at(r, column)];
    let turn = lemma_some_order(out, most_first(), read);
    assert forall|i: int, j: int| 0 <= i < j < out.len() implies !more(
        (#[trigger] made[turn[j]])(name),
        (#[trigger] made[turn[i]])(name),
    ) by {
        assert(0 <= turn[i] < out.len() && 0 <= turn[j] < out.len());
        let a = value_at(out[turn[i]].row, column);
        let b = value_at(out[turn[j]].row, column);
        assert(made[turn[i]](name) == a && made[turn[j]](name) == b);
        let x = as_keys(read(out[turn[i]].row));
        let y = as_keys(read(out[turn[j]].row));
        assert(x[0] == key(a) && y[0] == key(b));
        assert(turn[i] == turn[i] && turn[j] == turn[j]);
        assert(!(stand(most_first(), x, y, 1) is After));
        assert(stand(most_first(), x, y, 0) is Tied);
        reveal_with_fuel(stand, 2);
        reveal_with_fuel(keys, 2);
    }
    turn
}

/// The rows behind the six nodes are of the flow behind the stage of `top()`, which gives
/// them in any order.
#[verifier::spinoff_prover]
proof fn lemma_top_sits(
    g: Ground,
    s: Shape,
    may: May,
    t: Shape,
    fields: Seq<Text>,
    name: Text,
    rows: Table,
    members: Seq<Seq<int>>,
    numbered: Table,
    kept: Seq<int>,
    shown: Seq<int>,
    out: Table,
    count: Text,
    estimate: Text,
    total: Text,
    limit: nat,
    reading: Reading,
)
    requires
        can_group(fields),
        own_names(fields.push(name)),
        column_of(name) != count,
        column_of(name) != estimate,
        column_of(name) != total,
        aside(fields, count),
        aside(fields, estimate),
        aside(fields, total),
        sits(g, s, may, rows),
        t.cols == sets_in(gathered(), top_to(fields, name)),
        t.by == by_keys(Seq::empty(), false),
        forall|r: Record| #[trigger] (t.also)(g, r),
        grouped_rows(
            aggregates::present_in(events(g, s, rows), fields),
            fields,
            members,
            numbered,
            count,
            estimate,
            total,
        ),
        greatest(
            aggregates::present_in(events(g, s, rows), fields),
            members,
            weigh_count(),
            limit,
            kept,
        ),
        shown.no_duplicates(),
        forall|i: int| 0 <= i < shown.len() ==> kept.contains(#[trigger] shown[i]),
        members.len() <= top_exact() ==> shown.len() == kept.len(),
        forall|i: int| 0 <= i < shown.len() ==> 0 <= #[trigger] shown[i] < numbered.len(),
        forall|i: int|
            0 <= i < numbered.len() ==> counted_row(count, estimate, total)(
                #[trigger] numbered[i].row,
            ),
        out.len() == shown.len(),
        forall|i: int, c: Text|
            0 <= i < shown.len() ==> #[trigger] value_at(out[i].row, c) == remade_column(
                numbered[shown[i]].row,
                c,
                column_of(name),
                count,
                estimate,
                total,
            ),
        forall|before: Events, after: Events| #[trigger]
            aggregates::top(rows_asked(g), before, fields, limit, weigh_count(), name, None, after)
                ==> (reading.gives)(rows_asked(g), before, after),
    ensures
        sits(g, t, behind(may, in_any_order(true, alone(reading))), out),
{
    hide(fit);
    let stage = in_any_order(true, alone(reading));
    let after_may = behind(may, stage);
    let all = events(g, s, rows);
    let present = aggregates::present_in(all, fields);
    assert forall|i: int| 0 <= i < rows.len() implies fit(g, s, (#[trigger] rows[i]).row) by {}
    lemma_read_texts(g, s, fields, rows);
    assert forall|k: int, f: int|
        0 <= k < present.len() && 0 <= f < fields.len() implies one_string(
        #[trigger] present[k](fields[f]),
    ) by {
        let has = |e: super::super::super::stages::Event| aggregates::has_all(e, fields);
        all.lemma_filter_contains_rev(has, present[k]);
        let i = choose|i: int| 0 <= i < all.len() && all[i] == present[k];
        assert(one_string(all[i](fields[f])));
    }
    lemma_top_texts(present, fields, members, numbered, count, estimate, total);
    let made = Seq::new(out.len(), |i: int| row_event(g, t, out[i].row));
    assert forall|i: int| 0 <= i < out.len() implies {
        let of = numbered[shown[i]].row;
        &&& fit(g, t, (#[trigger] out[i]).row)
        &&& value_at(out[i].row, column_of(name)) == shown_count(count, estimate, total)(of)
        &&& made[i](name) == shown_count(count, estimate, total)(of)
        &&& forall|f: int|
            0 <= f < fields.len() ==> made[i](#[trigger] fields[f]) == value_at(
                of,
                column_of(fields[f]),
            )
        &&& forall|n: Text|
            n != name && !(n.len() > 0 && fields.contains(n)) ==> #[trigger] made[i](n) is Missing
    } by {
        let j = shown[i];
        assert(0 <= shown[i] < numbered.len());
        assert(counted_row(count, estimate, total)(numbered[j].row));
        assert forall|f: int| 0 <= f < fields.len() implies value_at(
            numbered[j].row,
            column_of(#[trigger] fields[f]),
        ) is Str || value_at(numbered[j].row, column_of(fields[f])) is Missing by {}
        assert forall|c: Text| #[trigger]
            value_at(numbered[j].row, c) is Missing || c == count || c == estimate || c == total
                || !aside(fields, c) by {}
        assert forall|c: Text| #[trigger]
            value_at(out[i].row, c) == remade_column(
                numbered[j].row,
                c,
                column_of(name),
                count,
                estimate,
                total,
            ) by {}
        lemma_top_row(g, t, fields, name, numbered[j].row, out[i].row, count, estimate, total);
    }
    assert(shown_events(fields, members, numbered, shown, name, made)) by {
        assert forall|i: int| 0 <= i < shown.len() && members.len() <= top_exact() implies (
        #[trigger] made[i])(name) == Value::Int(members[shown[i]].len() as int) by {
            assert(fit(g, t, out[i].row));
            assert(0 <= shown[i] < numbered.len());
        }
        assert forall|i: int, n: Text|
            0 <= i < shown.len() && n != name && n.len() > 0 && fields.contains(
                n,
            ) implies #[trigger] made[i](n) == value_at(numbered[shown[i]].row, column_of(n)) by {
            assert(fit(g, t, out[i].row));
            let f = fields.index_of(n);
            assert(fields[f] == n);
        }
        assert forall|i: int, n: Text|
            0 <= i < shown.len() && n != name && !(n.len() > 0 && fields.contains(
                n,
            )) implies #[trigger] made[i](n) is Missing by {
            assert(fit(g, t, out[i].row));
        }
    }
    assert forall|i: int| 0 <= i < out.len() implies (#[trigger] value_at(
        out[i].row,
        column_of(name),
    ) is Int || value_at(out[i].row, column_of(name)) is Real) by {
        assert(fit(g, t, out[i].row));
        assert(0 <= shown[i] < numbered.len());
        assert(counted_row(count, estimate, total)(numbered[shown[i]].row));
    }
    assert forall|i: int| 0 <= i < out.len() implies #[trigger] made[i](name) == value_at(
        out[i].row,
        column_of(name),
    ) by {
        assert(fit(g, t, out[i].row));
    }
    let turn = lemma_by_number(out, column_of(name), made, name);
    assert(!fields.contains(name)) by {
        if fields.contains(name) {
            let f = fields.index_of(name);
            assert(fields.push(name)[f] == fields.push(name)[fields.len() as int]);
        }
    }
    lemma_shown_rows(
        present,
        fields,
        members,
        numbered,
        count,
        estimate,
        total,
        limit,
        kept,
        shown,
        name,
        made,
        turn,
    );
    let given = reordered(made, turn);
    assert(aggregates::top(rows_asked(g), all, fields, limit, weigh_count(), name, None, given))
        by {
        assert(rows_in_turn(present, fields, members, limit, name, turn, shown, made));
    }
    // What the stages so far gave, in an order the rows may stand in.
    let order = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
    let before = arranged(all, order);
    assert(may(g, before));
    assert(crate::cql::stages::in_any_order(all, all)) by {
        let same_order = Seq::new(all.len(), |i: int| i);
        assert(is_order(same_order, all.len()));
        assert(all =~= same_order.map_values(|i: int| all[i]));
    }
    crate::cql::flow::folds::lemma_read_of_arranged(all, order, all);
    assert(alone(reading)(g, before, given)) by {
        assert((reading.gives)(rows_asked(g), all, given));
        assert(crate::cql::stages::in_any_order(before, all));
    }
    assert forall|i: int| 0 <= i < out.len() implies fit(g, t, (#[trigger] out[i]).row) by {}
    assert forall|o: Seq<int>| #[trigger] in_turn(g, t.by, out, o) implies after_may(
        g,
        arranged(events(g, t, out), o),
    ) by {
        assert(is_order(o, out.len()));
        lemma_top_given(g, t, out, made, turn, o, alone(reading), before, given);
        let after = arranged(events(g, t, out), o);
        let gave = arranged(made, o);
        assert(may(g, before) && stage(g, before, gave) && all_alike(gave, after));
    }
    assert(sits(g, t, after_may, out)) by {
        let same_order = Seq::new(out.len(), |i: int| i);
        assert(is_order(same_order, out.len()));
        assert(in_turn(g, t.by, out, same_order)) by {
            reveal_with_fuel(stand, 1);
        }
    }
}

/// The events of the rows in any order are what a stage that loses the order gives.
proof fn lemma_top_given(
    g: Ground,
    t: Shape,
    out: Table,
    made: Events,
    turn: Seq<int>,
    o: Seq<int>,
    stage: super::super::Stage,
    before: Events,
    given: Events,
)
    requires
        made == Seq::new(out.len(), |i: int| row_event(g, t, out[i].row)),
        is_order(turn, out.len()),
        is_order(o, out.len()),
        stage(g, before, given),
        given == reordered(made, turn),
    ensures
        in_any_order(true, stage)(g, before, arranged(made, o)),
        all_alike(arranged(made, o), arranged(events(g, t, out), o)),
{
    // Every place is in the order `turn`.
    turn.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, out.len() as int);
    assert(turn.to_set().subset_of(vstd::set_lib::set_int_range(0, out.len() as int))) by {
        assert forall|n: int| turn.to_set().contains(n) implies 0 <= n < out.len() by {
            let i = choose|i: int| 0 <= i < turn.len() && turn[i] == n;
            assert(0 <= turn[i] < out.len());
        }
    }
    vstd::set_lib::lemma_subset_equality(
        turn.to_set(),
        vstd::set_lib::set_int_range(0, out.len() as int),
    );
    assert forall|k: int| 0 <= k < o.len() implies turn.contains(#[trigger] o[k]) by {
        assert(0 <= o[k] < out.len());
        assert(vstd::set_lib::set_int_range(0, out.len() as int).contains(o[k]));
        assert(turn.to_set().contains(o[k]));
    }
    let back = Seq::new(o.len(), |k: int| turn.index_of(o[k]));
    assert forall|k: int| 0 <= k < o.len() implies 0 <= #[trigger] back[k] < out.len()
        && turn[back[k]] == o[k] by {
        assert(turn.contains(o[k]));
    }
    assert(is_order(back, given.len())) by {
        assert forall|i: int, j: int|
            0 <= i < back.len() && 0 <= j < back.len() && i != j implies back[i] != back[j] by {
            assert(turn[back[i]] == o[i] && turn[back[j]] == o[j]);
        }
    }
    assert(arranged(made, o) =~= arranged(given, back)) by {
        assert forall|k: int| 0 <= k < o.len() implies made[o[k]] == #[trigger] arranged(
            given,
            back,
        )[k] by {
            assert(turn[back[k]] == o[k]);
        }
    }
    assert(in_any_order(true, stage)(g, before, arranged(made, o)));
    let (gave, after) = (arranged(made, o), arranged(events(g, t, out), o));
    assert forall|k: int| 0 <= k < gave.len() implies alike(
        #[trigger] gave[k],
        #[trigger] after[k],
    ) by {
        assert(0 <= o[k] < out.len());
    }
}

/// The six nodes of `top()` over a flow are a flow behind the stage of `top()`.
pub(in crate::cql) proof fn lemma_top_flows(
    j: formal::Json,
    input: formal::Json,
    names_p: Names,
    s: Shape,
    may: May,
    t: Shape,
    fields: Seq<Text>,
    name: Text,
    count: Text,
    estimate: Text,
    total: Text,
    limit: nat,
    reading: Reading,
)
    requires
        top_node(j, input, names_p, s, may, fields, column_of(name), count, estimate, total, limit),
        flows(input, names_p, s, may),
        forall|g: Ground| #[trigger] (names_p.given)(g) ==> estimates_counts(g.env),
        can_group(fields),
        own_names(fields.push(name)),
        column_of(name) != count,
        column_of(name) != estimate,
        column_of(name) != total,
        count != estimate,
        count != total,
        estimate != total,
        aside(fields, count),
        aside(fields, estimate),
        aside(fields, total),
        t.cols == sets_in(gathered(), top_to(fields, name)),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, r: Record| #[trigger] (t.also)(g, r),
        forall|g: Ground, before: Events, after: Events| #[trigger]
            aggregates::top(rows_asked(g), before, fields, limit, weigh_count(), name, None, after)
                ==> (reading.gives)(rows_asked(g), before, after),
    ensures
        flows(j, names_p, t, behind(may, in_any_order(true, alone(reading)))),
{
    let after_may = behind(may, in_any_order(true, alone(reading)));
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names_p) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(out) && sits(ground(w), t, after_may, out)) by {
        let g = ground(w);
        reveal(top_node);
        let under = under_top(p);
        assert(says_plan(input, under));
        assert((names_p.given)(g));
        crate::told::plans::lemma_table_of(
            w,
            input,
            under,
            at_top(at),
            names_p,
            |g: Ground, rows: Table| sits(g, s, may, rows),
        );
        let rows = table(w, under, at_top(at))->Ok_0;
        assert(top_shaped(
            w,
            p,
            at,
            g,
            s,
            fields,
            column_of(name),
            count,
            estimate,
            total,
            limit,
            rows,
        ));
        assert forall|i: int| 0 <= i < rows.len() implies fit(g, s, (#[trigger] rows[i]).row) by {}
        lemma_read_texts(g, s, fields, rows);
        let (members, numbered, kept, shown) = lemma_top_plan(
            w,
            p,
            at,
            g,
            s,
            fields,
            rows,
            column_of(name),
            count,
            estimate,
            total,
            limit,
        );
        let out = table(w, p, at)->Ok_0;
        assert forall|r: Record| #[trigger] (t.also)(g, r) by {}
        lemma_top_sits(
            g,
            s,
            may,
            t,
            fields,
            name,
            rows,
            members,
            numbered,
            kept,
            shown,
            out,
            count,
            estimate,
            total,
            limit,
            reading,
        );
    }
    assert(flows(j, names_p, t, after_may)) by {
        reveal(table_of);
    }
}

} // verus!
