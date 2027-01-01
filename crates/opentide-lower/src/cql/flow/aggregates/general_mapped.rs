//! A grouping whose columns a `map` sets from what the `group` gave, and whose scratch
//! columns another `map` drops.
//!
//! Some functions of `groupBy()` give a value that no aggregate of the node says as it is:
//! the `group` writes it under a column of its own, a term makes the column of the
//! function from it, and the scratch column is dropped. The row of a group behind the two
//! nodes is the row of a group still, with other columns, so the flow of the node is read
//! as the flow of a grouping is.
//!
//! Only ghost code: a normal build has none of it.
#![cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Table, as_map, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::{lemma_left, lemma_listed, lemma_over};
use opentide_semantics::keys::{Group, those};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::staying;
use opentide_semantics::value::{Record, Text, Value, holds, over, value_at};
use vstd::prelude::*;

use super::super::super::meaning::column_of;
use super::super::super::stages::Events;
use super::super::super::stages::aggregates;
use super::super::super::stages::read::aggregates::{Reading, alone, as_function};
use super::super::super::stages::read::columns::rows_asked;
use super::super::columns::lemma_columns_apart;
use super::super::folds::Said;
use super::super::folds_noughts::set_names;
use super::super::maps::{last_of, lemma_drops, lemma_sets, says_map};
use super::super::ways::by_keys;
use super::super::{May, Shape, arranged, behind, events, flows, sits, worth_there};
use super::general::{
    general_gave, general_node, general_row, got_says, key_part, lemma_general_node, of_group,
    said_part,
};
use super::general_meant::{answers, as_many, lemma_general_sits, lemma_general_stands};
use super::groups::{can_group, text_said};
use super::members::says_in;
use crate::form::Term;
use crate::form::Value as _;
use crate::made::nodes::is_node;
use crate::made::{each_pair, says_plan, says_term};
use crate::told::applied::{
    lemma_filter_in_order, lemma_keys, lemma_over_in_order, lemma_same_columns,
};
use crate::told::plans::{Ground, Names, ground, has_plans, table_of};
use crate::told::rows::{lemma_map_on, set_on, within};
use crate::told::worth;

verus! {

/// Whether a row of a group has a column: it is one of the fields of the key or one of the
/// aggregates.
pub(in crate::cql) proof fn lemma_general_holds(
    fields: Seq<Text>,
    values: Seq<Value>,
    names: Seq<Text>,
    got: Seq<Value>,
    c: Text,
)
    requires
        values.len() == fields.len(),
        got.len() == names.len(),
    ensures
        holds(general_row(fields, values, names, got), c) <==> (exists|f: int|
            0 <= f < fields.len() && c == column_of(#[trigger] fields[f])) || (exists|k: int|
            0 <= k < names.len() && c == column_of(#[trigger] names[k])),
        opentide_semantics::value::in_order(general_row(fields, values, names, got)),
{
    let keys = Seq::new(
        fields.len(),
        |f: int| (column_of(fields[f]), opentide_semantics::keys::with_ints(values[f])),
    );
    let said = said_part(names, got);
    let none = Seq::<(Text, Value)>::empty();
    lemma_over(over(none, keys), said, c);
    lemma_over(none, keys, c);
    lemma_listed(keys, c);
    lemma_listed(said, c);
    lemma_listed(none, c);
    assert(key_part(fields, values) == over(none, keys));
    assert(holds(keys, c) <==> exists|f: int|
        0 <= f < fields.len() && c == column_of(#[trigger] fields[f])) by {
        if holds(keys, c) {
            let f = choose|f: int| 0 <= f < keys.len() && (#[trigger] keys[f]).0 == c;
            assert(c == column_of(fields[f]));
        }
        if exists|f: int| 0 <= f < fields.len() && c == column_of(#[trigger] fields[f]) {
            let f = choose|f: int| 0 <= f < fields.len() && c == column_of(#[trigger] fields[f]);
            assert(keys[f].0 == c);
        }
    }
    assert(holds(said, c) <==> exists|k: int|
        0 <= k < names.len() && c == column_of(#[trigger] names[k])) by {
        if holds(said, c) {
            let k = choose|k: int| 0 <= k < said.len() && (#[trigger] said[k]).0 == c;
            assert(c == column_of(names[k]));
        }
        if exists|k: int| 0 <= k < names.len() && c == column_of(#[trigger] names[k]) {
            let k = choose|k: int| 0 <= k < names.len() && c == column_of(#[trigger] names[k]);
            assert(said[k].0 == c);
        }
    }
    lemma_over_in_order(none, keys);
    lemma_over_in_order(over(none, keys), said);
}

/// What the row of a group holds under a column of the key or of an aggregate.
pub(in crate::cql) proof fn lemma_general_at(
    fields: Seq<Text>,
    values: Seq<Value>,
    names: Seq<Text>,
    got: Seq<Value>,
)
    requires
        (fields + names).no_duplicates(),
        values.len() == fields.len(),
        got.len() == names.len(),
    ensures
        forall|f: int|
            0 <= f < fields.len() ==> value_at(
                general_row(fields, values, names, got),
                column_of(#[trigger] fields[f]),
            ) == opentide_semantics::keys::with_ints(values[f]),
        forall|k: int|
            0 <= k < names.len() ==> value_at(
                general_row(fields, values, names, got),
                column_of(#[trigger] names[k]),
            ) == got[k],
{
    lemma_general_stands(fields, values, names, got);
    let row = general_row(fields, values, names, got);
    let all = fields + names;
    let both = super::general_meant::written(values) + got;
    assert forall|f: int| 0 <= f < fields.len() implies value_at(
        row,
        column_of(#[trigger] fields[f]),
    ) == opentide_semantics::keys::with_ints(values[f]) by {
        assert(all[f] == fields[f]);
        assert(both[f] == opentide_semantics::keys::with_ints(values[f]));
    }
    assert forall|k: int| 0 <= k < names.len() implies value_at(row, column_of(#[trigger] names[k]))
        == got[k] by {
        assert(all[fields.len() + k] == names[k]);
        assert(both[fields.len() + k] == got[k]);
    }
}

/// How the two `map`s change the columns of a grouping: `names` are those of the `group`,
/// `finals` those behind the nodes, `set` what the first `map` sets and `drop` what the
/// second leaves out. `vals` is what the terms of the first give of a row, and `turned`
/// the values of the columns behind the nodes where the aggregates gave some.
#[verifier::opaque]
pub open spec fn remade(
    fields: Seq<Text>,
    names: Seq<Text>,
    finals: Seq<Text>,
    set: Seq<Text>,
    drop: Seq<Text>,
    vals: spec_fn(Env, Record) -> Seq<Value>,
    turned: spec_fn(Env, Seq<Value>) -> Seq<Value>,
) -> bool {
    &&& (fields + names).no_duplicates()
    &&& (fields + finals).no_duplicates()
    &&& forall|f: int|
        0 <= f < fields.len() ==> !drop.contains(column_of(#[trigger] fields[f])) && !set.contains(
            column_of(fields[f]),
        )
        // A column behind the nodes stays, and is a set one or one of the `group`.
    &&& forall|k: int|
        0 <= k < finals.len() ==> !drop.contains(column_of(#[trigger] finals[k])) && (set.contains(
            column_of(finals[k]),
        ) || names.contains(
            finals[k],
        ))
        // Every column of the `group` and every set one is there behind the nodes, or dropped.
    &&& forall|j: int|
        0 <= j < names.len() ==> drop.contains(column_of(#[trigger] names[j])) || finals.contains(
            names[j],
        )
    &&& forall|i: int|
        0 <= i < set.len() ==> exists|k: int|
            0 <= k < finals.len() && column_of(#[trigger] finals[k]) == #[trigger] set[i]
    &&& forall|e: Env, values: Seq<Value>, got: Seq<Value>, k: int|
        values.len() == fields.len() && got.len() == names.len() && 0 <= k < finals.len()
            ==> #[trigger] turned(e, got)[k] == {
            let row = #[trigger] general_row(fields, values, names, got);
            let c = column_of(finals[k]);
            if set.contains(c) {
                vals(e, row)[last_of(set, c)]
            } else {
                value_at(row, c)
            }
        }
    &&& forall|e: Env, got: Seq<Value>|
        got.len() == names.len() ==> (#[trigger] turned(e, got)).len() == finals.len()
}

/// The value that a name has among some set ones is that of the last that sets it.
proof fn lemma_last_value(sets: Record, of: Seq<Text>, values: Seq<Value>, c: Text)
    requires
        sets.len() == of.len() == values.len(),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] sets[i] == (of[i], values[i]),
        of.contains(c),
    ensures
        holds(sets, c),
        value_at(sets, c) == values[last_of(of, c)],
    decreases of.len(),
{
    let i = choose|i: int| 0 <= i < of.len() && of[i] == c;
    assert(sets[i].0 == c);
    lemma_listed(sets, c);
    let rest = sets.drop_last();
    if of.last() == c {
        assert(sets.last() == sets[sets.len() - 1]);
    } else {
        let less = of.drop_last();
        assert(i < less.len());
        assert(less[i] == c);
        lemma_last_value(rest, less, values.drop_last(), c);
        super::super::layouts::lemma_last(less, c);
        opentide_semantics::demand::lemma_place(rest, c);
        assert(sets.last() == sets[sets.len() - 1]);
        assert(sets.last().0 != c);
        assert(opentide_semantics::value::place(sets, c) == opentide_semantics::value::place(
            rest,
            c,
        ));
    }
}

/// A `map` that says no columns to keep leaves the columns that it does not drop by name.
proof fn lemma_staying(row: Record, drop: means::Naming, stays: spec_fn((Text, Value)) -> bool)
    requires
        drop.like.len() == 0,
        forall|c: (Text, Value)| #[trigger] stays(c) == !drop.names.contains(c.0),
    ensures
        staying(row, None, drop) == row.filter(stays),
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_staying(row.drop_last(), drop, stays);
        let last = row.last();
        assert(opentide_semantics::nodes::names_it(drop, last.0) == drop.names.contains(last.0));
        assert(stays(last) == !drop.names.contains(last.0));
    }
}

/// The row of a group behind both `map`s is the row of a group with the columns behind
/// them.
proof fn lemma_remade_row(
    e: Env,
    fields: Seq<Text>,
    values: Seq<Value>,
    names: Seq<Text>,
    got: Seq<Value>,
    finals: Seq<Text>,
    set: Seq<(Text, means::Term)>,
    of: Seq<Text>,
    drop: Seq<Text>,
    vals: spec_fn(Env, Record) -> Seq<Value>,
    turned: spec_fn(Env, Seq<Value>) -> Seq<Value>,
)
    requires
        remade(fields, names, finals, of, drop, vals, turned),
        values.len() == fields.len(),
        got.len() == names.len(),
        set.len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] set[i]).0 == of[i],
        vals(e, general_row(fields, values, names, got)).len() == of.len(),
    ensures
        ({
            let row = general_row(fields, values, names, got);
            let none = means::Naming { names: Seq::empty(), like: Seq::empty() };
            let go = means::Naming { names: drop, like: Seq::empty() };
            set_on(set_on(row, set, None, none, vals(e, row)), Seq::empty(), None, go, Seq::empty())
                == general_row(fields, values, finals, turned(e, got))
        }),
{
    reveal(remade);
    let row = general_row(fields, values, names, got);
    let none = means::Naming { names: Seq::empty(), like: Seq::empty() };
    let go = means::Naming { names: drop, like: Seq::empty() };
    let out = turned(e, got);
    let want = general_row(fields, values, finals, out);
    let sets = Seq::new(set.len(), |i: int| (set[i].0, vals(e, row)[i]));
    let first = over(row, sets);
    // The first `map` leaves nothing out.
    let all = |c: (Text, Value)| true;
    lemma_staying(row, none, all);
    assert(staying(row, None, none) == row) by {
        crate::told::lemma_all_stay(row, all);
    }
    assert(set_on(row, set, None, none, vals(e, row)) == first);
    let second = staying(first, None, go);
    assert(set_on(first, Seq::empty(), None, go, Seq::empty()) == second) by {
        assert(Seq::new(
            0,
            |k: int| (Seq::<(Text, means::Term)>::empty()[k].0, Seq::<Value>::empty()[k]),
        ) =~= Seq::<(Text, Value)>::empty());
    }
    lemma_general_holds(fields, values, names, got, Seq::empty());
    lemma_general_holds(fields, values, finals, out, Seq::empty());
    lemma_over_in_order(row, sets);
    let filter = |c: (Text, Value)| !drop.contains(c.0);
    lemma_staying(first, go, filter);
    lemma_filter_in_order(first, filter);
    lemma_general_at(fields, values, names, got);
    lemma_general_at(fields, values, finals, out);
    assert forall|c: Text|
        #![trigger holds(second, c)]
        holds(second, c) == holds(want, c) && (holds(second, c) ==> value_at(second, c) == value_at(
            want,
            c,
        )) by {
        lemma_left(first, filter, c);
        lemma_over(row, sets, c);
        lemma_listed(sets, c);
        lemma_general_holds(fields, values, names, got, c);
        lemma_general_holds(fields, values, finals, out, c);
        assert(holds(sets, c) <==> of.contains(c)) by {
            if holds(sets, c) {
                let i = choose|i: int| 0 <= i < sets.len() && (#[trigger] sets[i]).0 == c;
                assert(of[i] == c);
            }
            if of.contains(c) {
                let i = choose|i: int| 0 <= i < of.len() && of[i] == c;
                assert(set[i].0 == c);
                assert(sets[i].0 == c);
            }
        }
        if of.contains(c) {
            super::super::layouts::lemma_last(of, c);
            lemma_last_value(sets, of, vals(e, row), c);
        }
        if exists|f: int| 0 <= f < fields.len() && c == column_of(#[trigger] fields[f]) {
            let f = choose|f: int| 0 <= f < fields.len() && c == column_of(#[trigger] fields[f]);
            assert(!drop.contains(column_of(fields[f])));
            assert(!of.contains(column_of(fields[f])));
        } else if exists|k: int| 0 <= k < finals.len() && c == column_of(#[trigger] finals[k]) {
            let k = choose|k: int| 0 <= k < finals.len() && c == column_of(#[trigger] finals[k]);
            assert(!drop.contains(column_of(finals[k])));
            assert(out[k] == turned(e, got)[k]);
            assert(turned(e, got)[k] == if of.contains(c) {
                vals(e, row)[last_of(of, c)]
            } else {
                value_at(general_row(fields, values, names, got), c)
            });
            assert(value_at(want, c) == out[k]);
            if !of.contains(c) {
                assert(names.contains(finals[k]));
                let j = choose|j: int| 0 <= j < names.len() && names[j] == finals[k];
                assert(c == column_of(names[j]));
            }
        } else {
            if holds(second, c) {
                assert(!drop.contains(c));
                if of.contains(c) {
                    let i = choose|i: int| 0 <= i < of.len() && of[i] == c;
                    let k = choose|k: int|
                        0 <= k < finals.len() && column_of(#[trigger] finals[k])
                            == #[trigger] of[i];
                    assert(c == column_of(finals[k]));
                } else {
                    let j = choose|j: int|
                        0 <= j < names.len() && c == column_of(#[trigger] names[j]);
                    assert(finals.contains(names[j]));
                    let k = choose|k: int| 0 <= k < finals.len() && finals[k] == names[j];
                    assert(c == column_of(finals[k]));
                }
            }
        }
    }
    assert(as_map(second) =~= as_map(want)) by {
        assert forall|c: Text|
            #![trigger as_map(second).contains_key(c)]
            as_map(second).contains_key(c) == as_map(want).contains_key(c) by {
            lemma_keys(second, c);
            lemma_keys(want, c);
            assert(holds(second, c) == holds(want, c));
        }
        assert forall|c: Text| #[trigger] as_map(second).contains_key(c) implies as_map(second)[c]
            == as_map(want)[c] by {
            lemma_keys(second, c);
            lemma_keys(want, c);
            assert(holds(second, c) == holds(want, c));
        }
    }
    lemma_same_columns(second, want);
}

/// A grouping with two `map`s behind it: the first sets columns from what the `group` gave,
/// the second drops the scratch columns. Where the terms of the first give `vals`, and what
/// they make of the values of the aggregates is said by `final_said`, such a plan is a flow
/// of a grouping with the columns `finals`.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_general_mapped_flows(
    grouped: formal::Json,
    placed: formal::Json,
    mapped: formal::Json,
    again: formal::Json,
    dropped: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    names_p: Names,
    s: Shape,
    may: May,
    t: Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    names: Seq<Text>,
    said: Seq<Said>,
    finals: Seq<Text>,
    final_said: Seq<Said>,
    vals: spec_fn(Env, Record) -> Seq<Value>,
    turned: spec_fn(Env, Seq<Value>) -> Seq<Value>,
    limit: formal::Json,
    most: u32,
    inner: Reading,
    reading: Reading,
)
    requires
        general_node(grouped, input, each_pair(pairs), aggs, limit),
        forall|p: means::Plan| #[trigger] says_plan(placed, p) ==> says_plan(grouped, p),
        is_node(mapped, "map"@, seq![("input"@, placed), ("set"@, each_pair(set))]),
        forall|p: means::Plan| #[trigger] says_plan(again, p) ==> says_plan(mapped, p),
        is_node(
            dropped,
            "map"@,
            seq![
                ("input"@, again),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, crate::made::each(drop)),
            ],
        ),
        flows(input, names_p, s, may),
        can_group(fields),
        most >= 1,
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && worth_there(names_p, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        aggs.len() == names.len(),
        said.len() == names.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> says_in(
                names_p,
                s,
                #[trigger] aggs[k],
                column_of(names[k]),
                said[k],
            ),
        limit == most.formal() || exists|who: crate::form::From| #[trigger]
            crate::made::nodes::by_whom(most.formal(), who) == limit,
        remade(
            fields,
            names,
            finals,
            set_names(set),
            drop.map_values(|one: String| one@),
            vals,
            turned,
        ),
        final_said.len() == finals.len(),
        forall|e: Env, row: Record| (#[trigger] vals(e, row)).len() == set.len(),
        // Each term of the first `map` gives its value in the row of a group.
        forall|
            w: World,
            here: opentide_semantics::env::Scope,
            values: Seq<Value>,
            got: Seq<Value>,
            read: Events,
            i: int,
        |
            #![trigger set[i], worth(w, set[i].1, here, vals(w.env, here.row)[i]), said_all(said, w.env, read, got), general_row(fields, values, names, got)]
            values.len() == fields.len() && got.len() == names.len() && here.row == general_row(
                fields,
                values,
                names,
                got,
            ) && said_all(said, w.env, read, got) && 0 <= i < set.len() ==> worth(
                w,
                set[i].1,
                here,
                vals(w.env, here.row)[i],
            ),
        forall|e: Env, read: Events, got: Seq<Value>|
            got.len() == names.len() && #[trigger] said_all(said, e, read, got) ==> said_all(
                final_said,
                e,
                read,
                turned(e, got),
            ),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground| #[trigger]
            answers(g, t, fields, finals, final_said, as_function(rows_asked(g), inner)),
        forall|q: crate::cql::stages::Asked, before: Events, after: Events|
            aggregates::group_by(q, before, fields, as_function(q, inner), most as nat, after)
                && as_many(before, fields, most as nat, after.len()) ==> #[trigger] (reading.gives)(
                q,
                before,
                after,
            ),
    ensures
        flows(dropped, names_p, t, behind(may, alone(reading))),
{
    hide(general_gave);
    hide(general_node);
    hide(answers);
    let stage = alone(reading);
    let after_may = behind(may, stage);
    let last = |g: Ground, out: Table| sits(g, t, after_may, out);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    let gone = drop.map_values(|one: String| one@);
    let of = set_names(set);
    assert((fields + finals).no_duplicates()) by {
        reveal(remade);
    }
    assert forall|w: World, p: means::Plan, at: opentide_semantics::env::Scope|
        has_plans(w, names_p) && #[trigger] says_plan(dropped, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(out) && last(ground(w), out)) by {
        let g = ground(w);
        lemma_drops(dropped, again, drop, p);
        if let means::Plan::Map { input: q, set: none_set, keep: k1, drop: d1 } = p {
            let mid = *q;
            assert(says_plan(mapped, mid));
            lemma_sets(mapped, placed, set, mid);
            if let means::Plan::Map { input: r, set: made, keep: k2, drop: d2 } = mid {
                let inside = *r;
                assert(says_plan(grouped, inside));
                let deep = at.part(0).part(0);
                lemma_general_node(
                    w,
                    inside,
                    deep,
                    grouped,
                    input,
                    names_p,
                    s,
                    may,
                    fields,
                    pairs,
                    aggs,
                    names,
                    said,
                    limit,
                    most,
                );
                let out = table(w, inside, deep)->Ok_0;
                let under = *inside->Group_input;
                let rows = table(w, under, deep.part(0))->Ok_0;
                let (groups, pick, members, got) = choose|
                    groups: Seq<Group>,
                    pick: Seq<int>,
                    members: Seq<Seq<int>>,
                    got: Seq<Seq<Value>>,
                | #[trigger]
                    general_gave(
                        g,
                        s,
                        fields,
                        names,
                        said,
                        rows,
                        groups,
                        most as nat,
                        out,
                        pick,
                        members,
                        got,
                    );
                let value = |row: Record| vals(w.env, row);
                let good = |row: Record|
                    exists|values: Seq<Value>, mine: Seq<Value>, read: Events|
                        #![trigger general_row(fields, values, names, mine), said_all(said, w.env, read, mine)]
                        values.len() == fields.len() && mine.len() == names.len() && row
                            == general_row(fields, values, names, mine) && said_all(
                            said,
                            w.env,
                            read,
                            mine,
                        );
                assert forall|k: int| 0 <= k < out.len() implies {
                    &&& 0 <= #[trigger] pick[k] < groups.len()
                    &&& got[k].len() == names.len()
                    &&& groups[pick[k]].values.len() == fields.len()
                    &&& out[k].row == general_row(fields, groups[pick[k]].values, names, got[k])
                    &&& said_all(said, g.env, said_read(g, s, rows, members[k]), got[k])
                } by {
                    reveal(general_gave);
                    let group = groups[pick[k]];
                    assert(of_group(
                        g,
                        s,
                        fields,
                        names,
                        said,
                        rows,
                        group,
                        members[k],
                        got[k],
                        out[k].row,
                    ));
                    lemma_read_all(g, s, rows, members[k], said, got[k]);
                }
                assert forall|k: int| 0 <= k < out.len() implies good(#[trigger] out[k].row) by {
                    assert(0 <= pick[k] < groups.len());
                    let values = groups[pick[k]].values;
                    let read = said_read(g, s, rows, members[k]);
                    assert(said_all(said, w.env, read, got[k]));
                    assert(out[k].row == general_row(fields, values, names, got[k]));
                }
                assert forall|here: opentide_semantics::env::Scope, i: int|
                    within(here, at.part(0)) && good(here.row) && 0 <= i
                        < made.len() implies #[trigger] crate::told::gives(
                    w,
                    made[i].1,
                    here,
                    value(here.row)[i],
                ) by {
                    let (values, mine, read) = choose|
                        values: Seq<Value>,
                        mine: Seq<Value>,
                        read: Events,
                    |
                        #![trigger general_row(fields, values, names, mine), said_all(said, w.env, read, mine)]
                        values.len() == fields.len() && mine.len() == names.len() && here.row
                            == general_row(fields, values, names, mine) && said_all(
                            said,
                            w.env,
                            read,
                            mine,
                        );
                    assert(worth(w, set[i].1, here, vals(w.env, here.row)[i]));
                    assert(says_term(set[i].1.formal(), made[i].1));
                }
                lemma_map_on(w, mid, at.part(0), value, good);
                let half = table(w, mid, at.part(0))->Ok_0;
                lemma_map_on(w, p, at, |row: Record| Seq::<Value>::empty(), |row: Record| true);
                let end = table(w, p, at)->Ok_0;
                let mine = Seq::new(got.len(), |k: int| turned(g.env, got[k]));
                assert(end.len() == out.len());
                assert(got.len() == out.len()) by {
                    reveal(general_gave);
                }
                assert forall|k: int| 0 <= k < out.len() implies #[trigger] end[k].row
                    == general_row(fields, groups[pick[k]].values, finals, mine[k]) by {
                    assert(0 <= pick[k] < groups.len());
                    reveal(general_gave);
                    let values = groups[pick[k]].values;
                    assert(none_set =~= Seq::empty());
                    assert(set_names(set).len() == made.len());
                    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] made[i]).0
                        == of[i] by {
                        assert(made[i].0 == set[i].0@);
                    }
                    assert(k1 is None && k2 is None);
                    assert(d1 == means::Naming { names: gone, like: Seq::empty() });
                    assert(d2 == means::Naming { names: Seq::empty(), like: Seq::empty() });
                    assert(half[k].row == set_on(out[k].row, made, k2, d2, value(out[k].row)));
                    assert(end[k].row == set_on(half[k].row, none_set, k1, d1, Seq::empty()));
                    assert(value(out[k].row) == vals(g.env, out[k].row));
                    lemma_remade_row(
                        g.env,
                        fields,
                        values,
                        names,
                        got[k],
                        finals,
                        made,
                        of,
                        gone,
                        vals,
                        turned,
                    );
                }
                assert forall|e: Env, mine: Seq<Value>| mine.len() == names.len() implies (
                #[trigger] turned(e, mine)).len() == finals.len() by {
                    reveal(remade);
                }
                lemma_gave_remade(
                    g,
                    s,
                    fields,
                    names,
                    said,
                    finals,
                    final_said,
                    rows,
                    groups,
                    most as nat,
                    out,
                    end,
                    pick,
                    members,
                    got,
                    turned,
                );
                lemma_general_sits(
                    g,
                    s,
                    may,
                    t,
                    fields,
                    finals,
                    final_said,
                    rows,
                    groups,
                    most as nat,
                    end,
                    pick,
                    members,
                    mine,
                    inner,
                    reading,
                );
            }
        }
    }
    assert(flows(dropped, names_p, t, after_may)) by {
        reveal(table_of);
    }
}

/// Whether each of some values is what its column is said to hold of some events.
pub open spec fn said_all(said: Seq<Said>, e: Env, read: Events, got: Seq<Value>) -> bool {
    forall|j: int| 0 <= j < said.len() ==> (#[trigger] said[j])(e, read, got[j])
}

/// The rows of a group, as the events of the input in their order.
spec fn said_read(g: Ground, s: Shape, rows: Table, members: Seq<int>) -> Events {
    arranged(events(g, s, those(rows, members)), Seq::new(members.len(), |i: int| i))
}

proof fn lemma_read_all(
    g: Ground,
    s: Shape,
    rows: Table,
    members: Seq<int>,
    said: Seq<Said>,
    got: Seq<Value>,
)
    requires
        got.len() == said.len(),
        forall|j: int|
            0 <= j < said.len() ==> got_says(g, s, rows, members, #[trigger] said[j], got[j]),
    ensures
        said_all(said, g.env, said_read(g, s, rows, members), got),
{
    let order = Seq::new(members.len(), |i: int| i);
    assert(is_order(order, members.len()));
    assert forall|j: int| 0 <= j < said.len() implies (#[trigger] said[j])(
        g.env,
        said_read(g, s, rows, members),
        got[j],
    ) by {
        assert(got_says(g, s, rows, members, said[j], got[j]));
    }
}

/// What the node gave of the rows of a flow, it gave with the columns behind the two
/// `map`s too.
proof fn lemma_gave_remade(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    names: Seq<Text>,
    said: Seq<Said>,
    finals: Seq<Text>,
    final_said: Seq<Said>,
    rows: Table,
    groups: Seq<Group>,
    most: nat,
    out: Table,
    end: Table,
    pick: Seq<int>,
    members: Seq<Seq<int>>,
    got: Seq<Seq<Value>>,
    turned: spec_fn(Env, Seq<Value>) -> Seq<Value>,
)
    requires
        general_gave(g, s, fields, names, said, rows, groups, most, out, pick, members, got),
        said.len() == names.len(),
        final_said.len() == finals.len(),
        end.len() == out.len(),
        forall|k: int|
            0 <= k < out.len() ==> #[trigger] end[k].row == general_row(
                fields,
                groups[pick[k]].values,
                finals,
                turned(g.env, got[k]),
            ),
        forall|e: Env, mine: Seq<Value>|
            mine.len() == names.len() ==> (#[trigger] turned(e, mine)).len() == finals.len(),
        forall|e: Env, read: Events, mine: Seq<Value>|
            mine.len() == names.len() && #[trigger] said_all(said, e, read, mine) ==> said_all(
                final_said,
                e,
                read,
                turned(e, mine),
            ),
    ensures
        general_gave(
            g,
            s,
            fields,
            finals,
            final_said,
            rows,
            groups,
            most,
            end,
            pick,
            members,
            Seq::new(got.len(), |k: int| turned(g.env, got[k])),
        ),
{
    reveal(general_gave);
    let mine = Seq::new(got.len(), |k: int| turned(g.env, got[k]));
    assert forall|k: int| 0 <= k < end.len() implies 0 <= #[trigger] pick[k] < groups.len()
        && of_group(
        g,
        s,
        fields,
        finals,
        final_said,
        rows,
        groups[pick[k]],
        members[k],
        mine[k],
        end[k].row,
    ) by {
        let group = groups[pick[k]];
        assert(of_group(g, s, fields, names, said, rows, group, members[k], got[k], out[k].row));
        assert(mine[k].len() == finals.len());
        assert forall|j: int| 0 <= j < finals.len() implies got_says(
            g,
            s,
            rows,
            members[k],
            #[trigger] final_said[j],
            mine[k][j],
        ) by {
            assert forall|order: Seq<int>| #[trigger]
                is_order(order, members[k].len()) implies final_said[j](
                g.env,
                arranged(events(g, s, those(rows, members[k])), order),
                mine[k][j],
            ) by {
                let read = arranged(events(g, s, those(rows, members[k])), order);
                assert forall|i: int| 0 <= i < said.len() implies (#[trigger] said[i])(
                    g.env,
                    read,
                    got[k][i],
                ) by {
                    assert(got_says(g, s, rows, members[k], said[i], got[k][i]));
                }
                assert(said_all(said, g.env, read, got[k]));
                assert(said_all(final_said, g.env, read, turned(g.env, got[k])));
            }
        }
    }
}

} // verus!
