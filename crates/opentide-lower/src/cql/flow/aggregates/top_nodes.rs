//! What the nodes of `top()` give of their rows, one and together.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Site, Stop, Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::ListKey;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::seen::estimates_counts;
#[cfg(verus_keep_ghost)]
use crate::told::windows::{is_over, is_parted, lemma_window_on};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::taken;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::Events;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{top_exact, weigh_count};
#[cfg(verus_keep_ghost)]
use super::super::{Shape, events, fit};
#[cfg(verus_keep_ghost)]
use super::groups::{can_group, key_values};
#[cfg(verus_keep_ghost)]
use super::top::greatest;
#[cfg(verus_keep_ghost)]
use super::top_chain::{
    aside, count_read, counts_under, grouped_rows, lemma_grouped_rows, lemma_kept_shown,
    most_first, read_texts,
};
#[cfg(verus_keep_ghost)]
use super::top_present::dropping_keys;
#[cfg(verus_keep_ghost)]
use crate::told::applied::{lemma_keys, lemma_less_map, lemma_staying_dropped, less};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{is_grouped, is_row_given, keys_by, lemma_group_given};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{
    directions, is_sorted, lemma_filter_on, lemma_keep_sorted_on, lemma_map_on, set_on, within,
};
#[cfg(verus_keep_ghost)]
use crate::told::{first_in, gives, tells};
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::lemma_place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, holds, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{KeepTies, MissingKey, PastKeep};

verus! {

/// A `window` with no keys, no order and the whole frame, whose one aggregate is a count of
/// rows, gives each row of its input once, with the number of rows under the count's name.
pub proof fn lemma_window_count(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Window { partition, order, frame, before, after, aggs, .. } && {
            &&& partition.terms.len() == 0
            &&& partition.missing is None
            &&& taken(w.env, partition.list) is Whole
            &&& order is Set && order->Set_0.len() == 0
            &&& frame is All
            &&& before is None && after is None
            &&& aggs.len() == 1
            &&& aggs[0].agg is Count && aggs[0].of is None && aggs[0].condition is None
            &&& !aggs[0].each && aggs[0].order is None && aggs[0].estimate is None
        },
    ensures
        p matches means::Plan::Window { input, aggs, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|turn: Seq<int>| #[trigger]
                is_order(turn, rows.len()) && out == Seq::new(
                    rows.len(),
                    |i: int|
                        Tuple {
                            row: over(
                                rows[turn[i]].row,
                                seq![(aggs[0].name, Value::Int(rows.len() as int))],
                            ),
                            behind: rows[turn[i]].behind,
                        },
                ),
        },
{
    let none = |r: Record| Seq::<Value>::empty();
    let read = seq![None::<spec_fn(Record) -> Value>];
    let meets = seq![None::<spec_fn(Record) -> bool>];
    let span = |r: Record| Value::Missing;
    let good = |r: Record| true;
    lemma_window_on(w, p, at, none, none, read, meets, span, good);
    if let means::Plan::Window { input, order, frame, aggs, .. } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let ways = crate::told::rows::directions(w.env, order->Set_0);
            let (parts, outs) = choose|parts: Seq<Seq<int>>, outs: Seq<Table>|
                #![trigger parts.len(), outs.len()]
                {
                    &&& is_parted(rows, none, ways, none, parts)
                    &&& outs.len() == parts.len()
                    &&& forall|g: int|
                        0 <= g < parts.len() ==> (#[trigger] outs[g]).len() == parts[g].len()
                    &&& forall|g: int, i: int|
                        0 <= g < parts.len() && 0 <= i < parts[g].len() ==> is_over(
                            w.env,
                            rows,
                            aggs,
                            frame,
                            span,
                            read,
                            meets,
                            parts[g],
                            i,
                            #[trigger] outs[g][i],
                        )
                    &&& out == outs.flatten()
                };
            // With no key there is one part at most.
            assert(parts.len() <= 1) by {
                if parts.len() > 1 {
                    assert(parts[0].len() > 0 && parts[1].len() > 0);
                    let a = parts[0][0];
                    let b = parts[1][0];
                    assert(none(rows[a].row) == none(rows[b].row));
                }
            }
            if parts.len() == 0 {
                assert(rows.len() == 0) by {
                    if rows.len() > 0 {
                        assert(crate::told::windows::in_a_part(parts, 0));
                    }
                }
                let turn = Seq::<int>::empty();
                assert(outs =~= Seq::<Table>::empty());
                assert(is_order(turn, rows.len()));
                assert(out =~= Seq::<Tuple>::empty());
            } else {
                let part = parts[0];
                assert forall|r: int| 0 <= r < rows.len() implies part.contains(r) by {
                    assert(crate::told::windows::in_a_part(parts, r));
                }
                part.unique_seq_to_set();
                vstd::set_lib::lemma_int_range(0, rows.len() as int);
                assert(part.to_set() =~= vstd::set_lib::set_int_range(0, rows.len() as int)) by {
                    assert forall|r: int| #[trigger]
                        part.to_set().contains(r) <==> 0 <= r < rows.len() by {
                        if part.contains(r) {
                            let i = choose|i: int| 0 <= i < part.len() && part[i] == r;
                            assert(0 <= parts[0][i] < rows.len());
                        }
                    }
                }
                assert(is_order(part, rows.len()));
                assert(outs =~= seq![outs[0]]);
                outs.lemma_flatten_one_element();
                assert(out == outs[0]);
                assert forall|i: int| 0 <= i < rows.len() implies #[trigger] out[i] == (Tuple {
                    row: over(
                        rows[part[i]].row,
                        seq![(aggs[0].name, Value::Int(rows.len() as int))],
                    ),
                    behind: rows[part[i]].behind,
                }) by {
                    let t = outs[0][i];
                    assert(is_over(w.env, rows, aggs, frame, span, read, meets, parts[0], i, t));
                    let said = choose|said: Seq<Value>|
                        #![trigger said.len()]
                        said.len() == aggs.len() && (forall|k: int|
                            0 <= k < aggs.len() ==> crate::told::windows::is_said_at(
                                w.env,
                                aggs[k],
                                rows,
                                part,
                                i,
                                crate::told::windows::frame_rows(w.env, frame, rows, span, part, i),
                                read[k],
                                meets[k],
                                #[trigger] said[k],
                            )) && t.row == over(
                            rows[part[i]].row,
                            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
                        );
                    assert(crate::told::windows::is_said_at(
                        w.env,
                        aggs[0],
                        rows,
                        part,
                        i,
                        part,
                        read[0],
                        meets[0],
                        said[0],
                    ));
                    assert(said[0] == Value::Int(rows.len() as int));
                    assert(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])) =~= seq![
                        (aggs[0].name, Value::Int(rows.len() as int)),
                    ]);
                }
                assert(out =~= Seq::new(
                    rows.len(),
                    |i: int|
                        Tuple {
                            row: over(
                                rows[part[i]].row,
                                seq![(aggs[0].name, Value::Int(rows.len() as int))],
                            ),
                            behind: rows[part[i]].behind,
                        },
                ));
            }
        }
    }
}

/// A row of the window of `top()`: it has the counts and the number of the groups.
pub open spec fn counted_row(count: Text, estimate: Text, total: Text) -> spec_fn(Record) -> bool {
    |r: Record|
        {
            &&& holds(r, count)
            &&& holds(r, estimate)
            &&& holds(r, total)
            &&& value_at(r, count) is Int
            &&& value_at(
                r,
                total,
            ) is Int
            // What an engine estimates for a count is a number.
            &&& value_at(r, estimate) is Int || value_at(r, estimate) is Real
        }
}

/// The number that `top()` shows of a row of the window: the exact count where the groups
/// are no more than LogScale counts exactly, else the estimate.
pub open spec fn shown_count(count: Text, estimate: Text, total: Text) -> spec_fn(Record) -> Value {
    |r: Record|
        if value_at(r, total)->Int_0 <= top_exact() {
            value_at(r, count)
        } else {
            value_at(r, estimate)
        }
}

/// What a column of a row behind the two `map`s holds, where `of` is the row of the group.
pub open spec fn remade_column(
    of: Record,
    c: Text,
    column: Text,
    count: Text,
    estimate: Text,
    total: Text,
) -> Value {
    if c == count || c == estimate || c == total {
        Value::Missing
    } else if c == column {
        shown_count(count, estimate, total)(of)
    } else {
        value_at(of, c)
    }
}

/// A column that a `map` with no `keep` drops is gone, and any other holds what it held.
proof fn lemma_dropped_at(row: Record, drop: means::Naming, c: Text)
    requires
        drop.like.len() == 0,
    ensures
        value_at(opentide_semantics::nodes::staying(row, None, drop), c) == if drop.names.contains(
            c,
        ) {
            Value::Missing
        } else {
            value_at(row, c)
        },
{
    let gone = |name: Text| drop.names.contains(name);
    lemma_staying_dropped(row, drop);
    lemma_less_map(row, gone);
    lemma_keys(row, c);
    lemma_keys(less(row, gone), c);
    lemma_place(row, c);
    lemma_place(less(row, gone), c);
}

/// The `map` that sets the column and the `map` that drops the scratch columns.
proof fn lemma_remade_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    column: Text,
    count: Text,
    estimate: Text,
    total: Text,
)
    requires
        p matches means::Plan::Map { input, set, keep, drop } && *input matches means::Plan::Map {
            input: first,
            set: one,
            keep: kept_first,
            drop: none,
        } && {
            &&& set.len() == 0 && keep is None && drop.like.len() == 0
            &&& drop.names.len() == 3
            &&& forall|c: Text| #[trigger]
                drop.names.contains(c) <==> c == count || c == estimate || c == total
            &&& one.len() == 1 && one[0].0 == column && kept_first is None
            &&& none.names.len() == 0 && none.like.len() == 0
            &&& forall|here: Scope|
                within(here, at.part(0)) && counted_row(count, estimate, total)(here.row)
                    ==> #[trigger] gives(
                    w,
                    one[0].1,
                    here,
                    shown_count(count, estimate, total)(here.row),
                )
            &&& table(w, *first, at.part(0).part(0)) matches Ok(rows) && forall|i: int|
                0 <= i < rows.len() ==> counted_row(count, estimate, total)(#[trigger] rows[i].row)
        },
        column != count,
        column != estimate,
        column != total,
    ensures
        p matches means::Plan::Map { input, .. } && *input matches means::Plan::Map {
            input: first,
            ..
        } && table(w, *first, at.part(0).part(0)) matches Ok(rows) && table(w, p, at) matches Ok(
            out,
        ) && out.len() == rows.len() && forall|i: int, c: Text|
            0 <= i < rows.len() ==> #[trigger] value_at(out[i].row, c) == remade_column(
                rows[i].row,
                c,
                column,
                count,
                estimate,
                total,
            ),
{
    if let means::Plan::Map { input, set, keep, drop } = p {
        if let means::Plan::Map { input: first, set: one, keep: kept_first, drop: none } = *input {
            let good = counted_row(count, estimate, total);
            let said = shown_count(count, estimate, total);
            let values = |r: Record| seq![said(r)];
            let nothing = |r: Record| Seq::<Value>::empty();
            let any = |r: Record| true;
            let rows = table(w, *first, at.part(0).part(0))->Ok_0;
            assert forall|here: Scope, k: int|
                within(here, at.part(0)) && good(here.row) && 0 <= k
                    < one.len() implies #[trigger] gives(
                w,
                one[k].1,
                here,
                values(here.row)[k],
            ) by {
                assert(gives(w, one[0].1, here, said(here.row)));
            }
            lemma_map_on(w, *input, at.part(0), values, good);
            let mid = table(w, *input, at.part(0))->Ok_0;
            lemma_map_on(w, p, at, nothing, any);
            let out = table(w, p, at)->Ok_0;
            assert forall|i: int, c: Text| 0 <= i < rows.len() implies #[trigger] value_at(
                out[i].row,
                c,
            ) == remade_column(rows[i].row, c, column, count, estimate, total) by {
                let row = rows[i].row;
                let made = Seq::new(one.len(), |k: int| (one[k].0, values(row)[k]));
                let under = opentide_semantics::nodes::staying(row, kept_first, none);
                assert(mid[i].row == set_on(row, one, kept_first, none, values(row)));
                assert(made =~= seq![(column, said(row))]);
                lemma_dropped_at(row, none, c);
                lemma_over(under, made, c);
                assert(made.drop_last() =~= Seq::<(Text, Value)>::empty());
                reveal_with_fuel(opentide_semantics::value::place, 2);
                let empty = Seq::new(set.len(), |k: int| (set[k].0, nothing(mid[i].row)[k]));
                assert(empty =~= Seq::<(Text, Value)>::empty());
                let top = opentide_semantics::nodes::staying(mid[i].row, keep, drop);
                assert(out[i].row == over(top, empty));
                assert(over(top, empty) == top);
                lemma_dropped_at(mid[i].row, drop, c);
            }
        }
    }
}

/// The node is the `group` by the fields with the two counts, over `rows`.
#[verifier::opaque]
pub open spec fn groups_by(
    w: World,
    p: means::Plan,
    at: Scope,
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    count: Text,
    estimate: Text,
) -> bool {
    p matches means::Plan::Group { input, names, keys, aggs, max_groups, on_empty, .. } && {
        &&& names.len() == fields.len() && keys.terms.len() == fields.len()
        &&& forall|f: int| 0 <= f < fields.len() ==> #[trigger] names[f] == column_of(fields[f])
        &&& max_groups is None
        &&& taken(w.env, keys.list) is Whole
        &&& keys.missing matches Some(m) && taken(w.env, m) == MissingKey::Drop
        &&& aggs.len() == 2
        &&& aggs[0].name == count && aggs[1].name == estimate && aggs[0].estimate is None
        &&& forall|k: int|
            0 <= k < 2 ==> (#[trigger] aggs[k]).agg is Count && aggs[k].of is None
                && aggs[k].condition is None && !aggs[k].each && aggs[k].order is None
        &&& forall|here: Scope, k: int|
            within(here, at) && fit(g, s, here.row) && 0 <= k < keys.terms.len()
                ==> #[trigger] gives(w, keys.terms[k], here, key_values(g, s, fields, here.row)[k])
        &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(rows)
    }
}

/// The node is the `window` that numbers the groups under `total`.
#[verifier::opaque]
pub open spec fn numbers_groups(w: World, p: means::Plan, total: Text) -> bool {
    p matches means::Plan::Window { partition, order, frame, before, after, aggs, .. } && {
        &&& partition.terms.len() == 0 && partition.missing is None
        &&& taken(w.env, partition.list) is Whole
        &&& order is Set && order->Set_0.len() == 0
        &&& frame is All && before is None && after is None
        &&& aggs.len() == 1 && aggs[0].name == total
        &&& aggs[0].agg is Count && aggs[0].of is None && aggs[0].condition is None
        &&& !aggs[0].each && aggs[0].order is None && aggs[0].estimate is None
    }
}

/// The node is the `keep` of the first `limit` by their exact counts.
#[verifier::opaque]
pub open spec fn keeps_most(w: World, p: means::Plan, count: Text, limit: nat) -> bool {
    p matches means::Plan::Keep { per, n, order, ties, past, .. } && {
        &&& per.terms.len() == 0
        &&& taken(w.env, n) == limit
        &&& ties == means::Choice::Set(KeepTies::Pick)
        &&& past == means::Choice::Set(PastKeep::Cut)
        &&& order is Set && order->Set_0.len() == 1
        &&& directions(w.env, order->Set_0) == most_first()
        &&& forall|here: Scope|
            holds(here.row, count) && value_at(here.row, count) is Int ==> #[trigger] gives(
                w,
                order->Set_0[0].by,
                here,
                value_at(here.row, count),
            )
    }
}

/// The node is the filter, which passes every row where the groups are few.
#[verifier::opaque]
pub open spec fn passes_few(
    w: World,
    p: means::Plan,
    at: Scope,
    count: Text,
    estimate: Text,
    total: Text,
) -> bool {
    p matches means::Plan::Filter { condition, .. } && exists|passes: spec_fn(Record) -> bool|
     #[trigger]
        filter_passes(w, condition, at, count, estimate, total, passes)
}

/// The condition is true of the rows that `passes` holds of, which are all of them where the
/// groups are few.
pub open spec fn filter_passes(
    w: World,
    condition: means::Predicate,
    at: Scope,
    count: Text,
    estimate: Text,
    total: Text,
    passes: spec_fn(Record) -> bool,
) -> bool {
    &&& forall|here: Scope|
        within(here, at) && counted_row(count, estimate, total)(here.row) ==> #[trigger] tells(
            w,
            condition,
            here,
            passes(here.row),
        )
    &&& forall|r: Record|
        counted_row(count, estimate, total)(r) && value_at(r, total)->Int_0 <= top_exact()
            ==> #[trigger] passes(r)
}

/// The `group` and the `window`: the rows of the groups, each numbered.
proof fn lemma_top_numbered(
    w: World,
    p: means::Plan,
    at: Scope,
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    count: Text,
    estimate: Text,
    total: Text,
) -> (r: (Seq<Seq<int>>, Table))
    requires
        g.env == w.env,
        estimates_counts(w.env),
        can_group(fields),
        read_texts(g, s, fields, rows),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
        count != estimate,
        count != total,
        estimate != total,
        aside(fields, count),
        aside(fields, estimate),
        aside(fields, total),
        numbers_groups(w, p, total),
        groups_by(w, *p->Window_input, at.part(0), g, s, fields, rows, count, estimate),
    ensures
        ({
            let (members, numbered) = r;
            let present = aggregates::present_in(events(g, s, rows), fields);
            &&& table(w, p, at) == Ok::<Table, Stop>(numbered)
            &&& grouped_rows(present, fields, members, numbered, count, estimate, total)
            &&& members.len() == numbered.len()
            &&& forall|i: int|
                0 <= i < numbered.len() ==> counted_row(count, estimate, total)(
                    #[trigger] numbered[i].row,
                ) && value_at(numbered[i].row, total) == Value::Int(numbered.len() as int)
        }),
{
    reveal(numbers_groups);
    reveal(groups_by);
    let window = p;
    let group = *p->Window_input;
    let at4 = at;
    let at5 = at.part(0);
    let values = |r: Record| key_values(g, s, fields, r);
    let read = seq![None::<spec_fn(Record) -> Value>, None];
    let only = seq![None::<spec_fn(Record) -> bool>, None];
    let good = |r: Record| fit(g, s, r);
    let keys = group->Group_keys;
    let names = group->Group_names;
    let aggs = group->Group_aggs;
    assert forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len() by {}
    assert forall|here: Scope, k: int|
        within(here, at5) && good(here.row) && 0 <= k < keys.terms.len() implies #[trigger] gives(
        w,
        keys.terms[k],
        here,
        values(here.row)[k],
    ) by {
        assert(within(here, at5));
    }
    lemma_group_given(w, group, at5, values, read, only, good);
    let made_rows = table(w, group, at5)->Ok_0;
    let groups = choose|groups: Seq<opentide_semantics::keys::Group>|
        #![trigger groups.len()]
        {
            &&& made_rows.len() == groups.len()
            &&& is_grouped(rows, keys_by(w.env, keys, values), groups)
            &&& forall|n: int|
                0 <= n < groups.len() ==> is_row_given(
                    w.env,
                    rows,
                    names,
                    aggs,
                    read,
                    only,
                    groups[n],
                    #[trigger] made_rows[n],
                )
        };
    assert(keys_by(w.env, keys, values) =~= dropping_keys(g, s, fields));
    // The window.
    lemma_window_count(w, window, at4);
    let numbered = table(w, window, at4)->Ok_0;
    let turn = choose|turn: Seq<int>| #[trigger]
        is_order(turn, made_rows.len()) && numbered == Seq::new(
            made_rows.len(),
            |i: int|
                Tuple {
                    row: over(
                        made_rows[turn[i]].row,
                        seq![(total, Value::Int(made_rows.len() as int))],
                    ),
                    behind: made_rows[turn[i]].behind,
                },
        );
    let members = lemma_grouped_rows(
        g,
        s,
        fields,
        rows,
        groups,
        names,
        aggs,
        made_rows,
        turn,
        numbered,
        count,
        estimate,
        total,
    );
    let counted = counted_row(count, estimate, total);
    assert forall|i: int| 0 <= i < numbered.len() implies counted(#[trigger] numbered[i].row) by {
        let n = turn[i];
        assert(0 <= turn[i] < made_rows.len());
        assert(is_row_given(w.env, rows, names, aggs, read, only, groups[n], made_rows[n]));
        lemma_counted_row(
            w,
            rows,
            names,
            aggs,
            groups[n],
            made_rows[n],
            made_rows.len() as int,
            total,
        );
    }
    assert forall|i: int| 0 <= i < numbered.len() implies value_at(
        #[trigger] numbered[i].row,
        total,
    ) == Value::Int(numbered.len() as int) by {
        reveal(grouped_rows);
    }
    assert(members.len() == numbered.len()) by {
        reveal(grouped_rows);
    }
    (members, numbered)
}

/// The `keep` and the filter: the rows of some of the greatest groups.
proof fn lemma_top_passed(
    w: World,
    p: means::Plan,
    at: Scope,
    present: Events,
    fields: Seq<Text>,
    members: Seq<Seq<int>>,
    numbered: Table,
    count: Text,
    estimate: Text,
    total: Text,
    limit: nat,
) -> (r: (Seq<int>, Seq<int>))
    requires
        grouped_rows(present, fields, members, numbered, count, estimate, total),
        members.len() == numbered.len(),
        forall|i: int|
            0 <= i < numbered.len() ==> counted_row(count, estimate, total)(
                #[trigger] numbered[i].row,
            ) && value_at(numbered[i].row, total) == Value::Int(numbered.len() as int),
        passes_few(w, p, at, count, estimate, total),
        keeps_most(w, *p->Filter_input, count, limit),
        table(w, *p->Filter_input->Keep_input, at.part(0).part(0)) == Ok::<Table, Stop>(numbered),
    ensures
        ({
            let (kept, shown) = r;
            &&& greatest(present, members, weigh_count(), limit, kept)
            &&& shown.no_duplicates()
            &&& forall|i: int| 0 <= i < shown.len() ==> kept.contains(#[trigger] shown[i])
            &&& members.len() <= top_exact() ==> shown.len() == kept.len()
            &&& forall|i: int| 0 <= i < shown.len() ==> 0 <= #[trigger] shown[i] < numbered.len()
            &&& table(w, p, at) matches Ok(passed) && passed.len() == shown.len() && (forall|i: int|

                0 <= i < shown.len() ==> #[trigger] passed[i] == numbered[shown[i]]) && forall|
                i: int,
            |
                0 <= i < passed.len() ==> counted_row(count, estimate, total)(
                    #[trigger] passed[i].row,
                )
        }),
{
    reveal(passes_few);
    reveal(keeps_most);
    let filtered = p;
    let kept_node = *p->Filter_input;
    let at2 = at;
    let at3 = at.part(0);
    let counted = counted_row(count, estimate, total);
    let n_of = kept_node->Keep_n;
    let order = kept_node->Keep_order->Set_0;
    let by_count = count_read(count);
    let has = |r: Record| holds(r, count) && value_at(r, count) is Int;
    assert forall|here: Scope, k: int|
        within(here, at3) && has(here.row) && 0 <= k < order.len() implies #[trigger] gives(
        w,
        order[k].by,
        here,
        by_count(here.row)[k],
    ) by {
        assert(gives(w, order[0].by, here, value_at(here.row, count)));
    }
    assert forall|i: int| 0 <= i < numbered.len() implies has(#[trigger] numbered[i].row) by {
        assert(counted(numbered[i].row));
    }
    lemma_keep_sorted_on(w, kept_node, at3, by_count, has);
    let first = table(w, kept_node, at3)->Ok_0;
    let found = choose|found: Seq<int>| #[trigger]
        is_order(found, numbered.len()) && is_sorted(
            numbered,
            found,
            directions(w.env, order),
            by_count,
        ) && first == first_in(numbered, found, limit);
    // The filter.
    let condition = filtered->Filter_condition;
    let passes = choose|passes: spec_fn(Record) -> bool| #[trigger]
        filter_passes(w, condition, at2, count, estimate, total, passes);
    assert(filter_passes(w, condition, at2, count, estimate, total, passes));
    assert forall|i: int| 0 <= i < first.len() implies counted(#[trigger] first[i].row) by {
        assert(0 <= found[i] < numbered.len());
        assert(first[i] == numbered[found[i]]);
    }
    lemma_filter_on(w, filtered, at2, passes, counted);
    let passed = table(w, filtered, at2)->Ok_0;
    assert(passed == first.filter(|one: Tuple| passes(one.row))) by {
        reveal_with_fuel(crate::told::kept, 1);
    }
    assert(counts_under(members, numbered, count)) by {
        reveal(grouped_rows);
    }
    assert(members.len() <= top_exact() ==> forall|i: int|
        0 <= i < numbered.len() ==> passes(#[trigger] numbered[i].row)) by {
        if members.len() <= top_exact() {
            assert forall|i: int| 0 <= i < numbered.len() implies passes(
                #[trigger] numbered[i].row,
            ) by {
                assert(counted(numbered[i].row));
            }
        }
    }
    let (kept, shown) = lemma_kept_shown(
        present,
        members,
        numbered,
        count,
        limit,
        found,
        passes,
        top_exact(),
    );
    assert(passed.len() == shown.len());
    assert forall|i: int| 0 <= i < passed.len() implies counted(#[trigger] passed[i].row) by {
        assert(passed[i] == numbered[shown[i]]);
    }
    (kept, shown)
}

/// The six nodes of `top()` over the rows of its input: what comes out are rows of some of
/// the greatest groups, of all of them where the groups are no more than LogScale counts
/// exactly, each with its number under `column`.
pub proof fn lemma_top_plan(
    w: World,
    p: means::Plan,
    at: Scope,
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    column: Text,
    count: Text,
    estimate: Text,
    total: Text,
    limit: nat,
) -> (r: (Seq<Seq<int>>, Table, Seq<int>, Seq<int>))
    requires
        g.env == w.env,
        estimates_counts(w.env),
        can_group(fields),
        read_texts(g, s, fields, rows),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
        column != count,
        column != estimate,
        column != total,
        count != estimate,
        count != total,
        estimate != total,
        aside(fields, count),
        aside(fields, estimate),
        aside(fields, total),
        // The `map` that drops the scratch columns, over the `map` that sets the column.
        p matches means::Plan::Map { input, set, keep, drop } && {
            &&& set.len() == 0 && keep is None && drop.like.len() == 0 && drop.names.len() == 3
            &&& forall|c: Text| #[trigger]
                drop.names.contains(c) <==> c == count || c == estimate || c == total
        },
        *p->Map_input matches means::Plan::Map { input, set, keep, drop } && {
            &&& set.len() == 1 && set[0].0 == column && keep is None
            &&& drop.names.len() == 0 && drop.like.len() == 0
            &&& forall|here: Scope|
                within(here, at.part(0)) && counted_row(count, estimate, total)(here.row)
                    ==> #[trigger] gives(
                    w,
                    set[0].1,
                    here,
                    shown_count(count, estimate, total)(here.row),
                )
        },
        passes_few(w, *p->Map_input->Map_input, at.part(0).part(0), count, estimate, total),
        keeps_most(w, *p->Map_input->Map_input->Filter_input, count, limit),
        numbers_groups(w, *p->Map_input->Map_input->Filter_input->Keep_input, total),
        groups_by(
            w,
            *p->Map_input->Map_input->Filter_input->Keep_input->Window_input,
            at.part(0).part(0).part(0).part(0).part(0),
            g,
            s,
            fields,
            rows,
            count,
            estimate,
        ),
    ensures
        ({
            let (members, numbered, kept, shown) = r;
            let present = aggregates::present_in(events(g, s, rows), fields);
            &&& grouped_rows(present, fields, members, numbered, count, estimate, total)
            &&& greatest(present, members, weigh_count(), limit, kept)
            &&& shown.no_duplicates()
            &&& forall|i: int| 0 <= i < shown.len() ==> kept.contains(#[trigger] shown[i])
            &&& members.len() <= top_exact() ==> shown.len() == kept.len()
            &&& forall|i: int| 0 <= i < shown.len() ==> 0 <= #[trigger] shown[i] < numbered.len()
            &&& forall|i: int|
                0 <= i < numbered.len() ==> counted_row(count, estimate, total)(
                    #[trigger] numbered[i].row,
                )
            &&& table(w, p, at) matches Ok(out) && out.len() == shown.len() && forall|
                i: int,
                c: Text,
            |
                0 <= i < shown.len() ==> #[trigger] value_at(out[i].row, c) == remade_column(
                    numbered[shown[i]].row,
                    c,
                    column,
                    count,
                    estimate,
                    total,
                )
        }),
{
    let mapped = *p->Map_input;
    let filtered = *mapped->Map_input;
    let window = *filtered->Filter_input->Keep_input;
    let (at1, at2) = (at.part(0), at.part(0).part(0));
    let (members, numbered) = lemma_top_numbered(
        w,
        window,
        at2.part(0).part(0),
        g,
        s,
        fields,
        rows,
        count,
        estimate,
        total,
    );
    let present = aggregates::present_in(events(g, s, rows), fields);
    let (kept, shown) = lemma_top_passed(
        w,
        filtered,
        at2,
        present,
        fields,
        members,
        numbered,
        count,
        estimate,
        total,
        limit,
    );
    let passed = table(w, filtered, at2)->Ok_0;
    // The two `map`s.
    assert(at1.part(0) == at2);
    lemma_remade_rows(w, p, at, column, count, estimate, total);
    let out = table(w, p, at)->Ok_0;
    assert forall|i: int, c: Text| 0 <= i < shown.len() implies #[trigger] value_at(out[i].row, c)
        == remade_column(numbered[shown[i]].row, c, column, count, estimate, total) by {
        assert(passed[i] == numbered[shown[i]]);
    }
    (members, numbered, kept, shown)
}

/// The row of a group once the window has set the number of the groups in it has the two
/// counts and that number.
proof fn lemma_counted_row(
    w: World,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    group: opentide_semantics::keys::Group,
    t: Tuple,
    many: int,
    total: Text,
)
    requires
        estimates_counts(w.env),
        aggs.len() == 2,
        aggs[0].agg is Count && aggs[0].of is None && !aggs[0].each,
        aggs[0].estimate is None,
        aggs[1].agg is Count && aggs[1].of is None && !aggs[1].each,
        aggs[0].name != aggs[1].name,
        aggs[0].name != total,
        aggs[1].name != total,
        is_row_given(w.env, rows, names, aggs, seq![None, None], seq![None, None], group, t),
    ensures
        counted_row(aggs[0].name, aggs[1].name, total)(
            over(t.row, seq![(total, Value::Int(many))]),
        ),
{
    let read = seq![None::<spec_fn(Record) -> Value>, None];
    let only = seq![None::<spec_fn(Record) -> bool>, None];
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> crate::told::groups::is_given(
                w.env,
                aggs[k],
                rows,
                crate::told::groups::counted(rows, group.rows, only[k]),
                read[k],
                #[trigger] said[k],
            )) && t.row == over(
            over(
                Seq::empty(),
                Seq::new(
                    names.len(),
                    |c: int| (names[c], opentide_semantics::keys::with_ints(group.values[c])),
                ),
            ),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert(crate::told::groups::is_given(
        w.env,
        aggs[0],
        rows,
        crate::told::groups::counted(rows, group.rows, only[0]),
        read[0],
        said[0],
    ));
    assert(said[0] is Int);
    assert(crate::told::groups::is_given(
        w.env,
        aggs[1],
        rows,
        crate::told::groups::counted(rows, group.rows, only[1]),
        read[1],
        said[1],
    ));
    assert(said[1] is Int || said[1] is Real) by {
        reveal(estimates_counts);
    }
    let under = over(
        Seq::empty(),
        Seq::new(
            names.len(),
            |c: int| (names[c], opentide_semantics::keys::with_ints(group.values[c])),
        ),
    );
    let (a, b) = (aggs[0].name, aggs[1].name);
    let two = seq![(a, said[0]), (b, said[1])];
    let more = seq![(total, Value::Int(many))];
    assert(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])) =~= two);
    assert(two.drop_last() =~= seq![(a, said[0])]);
    assert(two.drop_last().drop_last() =~= Seq::<(Text, Value)>::empty());
    assert(more.drop_last() =~= Seq::<(Text, Value)>::empty());
    reveal_with_fuel(opentide_semantics::value::place, 3);
    assert forall|c: Text|
        #![trigger holds(over(t.row, more), c)]
        c == a || c == b || c == total implies {
        let row = over(t.row, more);
        &&& holds(row, c)
        &&& c == a ==> value_at(row, c) == said[0]
        &&& c == total ==> value_at(row, c) == Value::Int(many)
        &&& c == b ==> value_at(row, c) == said[1]
    } by {
        lemma_over(t.row, more, c);
        lemma_over(under, two, c);
    }
}

} // verus!
