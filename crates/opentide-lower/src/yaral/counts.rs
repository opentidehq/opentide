//! `#name` of a group: the lowering counts the different ids, or values, that a column has in
//! the rows of the group, and the pages the different events or values that the variable has
//! there (`meaning::stages::conditions::count_of`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::aggregated;
#[cfg(verus_keep_ghost)]
use opentide_semantics::algebra::seqs::lemma_filter_has;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, key, one};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::lemma_map_size;

#[cfg(verus_keep_ghost)]
use super::exists::counted_input;
#[cfg(verus_keep_ghost)]
use super::fits::{has_own, placeholder_input, read_term};
#[cfg(verus_keep_ghost)]
use super::grouped::passes;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{looked, record, seen as seen_of};
#[cfg(verus_keep_ghost)]
use super::meaning::held;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::conditions::{count_of, rows_met, values_met};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Ctx, Member, Picks, asked_of, events_of, rows_of, seen};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads::{assigned_from, table_var, variables};
#[cfg(verus_keep_ghost)]
use super::totals::{keys_of, lemma_different_keys, lemma_turned, turned_to};
#[cfg(verus_keep_ghost)]
use super::{Ctx as Level, Lowering};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{counted, is_said};
#[cfg(verus_keep_ghost)]
use crate::told::second;

verus! {

/// What `#name` counts: the different rows of a variable, or the different values of a
/// placeholder.
pub ghost enum Met {
    /// A row, by its place in its source.
    Row(nat),
    /// A value.
    Held(Key),
}

/// The variable whose rows `#name` counts: an event's, or a data table's; none of a placeholder.
pub open spec fn counted_var(ctx: Ctx, name: Text) -> Option<Text> {
    let vars = variables(ctx.query);
    if vars.contains(table_var(name)) {
        Some(table_var(name))
    } else if vars.contains(name) {
        Some(name)
    } else {
        None
    }
}

/// Whether the pages count the value that a placeholder has in a row: each does where any
/// event's value counts (`absent_shared`), else only one with every event that shares it.
pub open spec fn is_held(ctx: Ctx, m: Member, name: Text) -> bool {
    m.held.values.contains_key(name) && (second(ctx.base.env, "yaral:absent_shared"@)
        || assigned_from(ctx.query, name).subset_of(m.picks.dom()))
}

/// What a row adds to `#name`, if it adds something.
pub open spec fn met_by(ctx: Ctx, m: Member, name: Text) -> Option<Met> {
    match counted_var(ctx, name) {
        Some(var) => if m.picks.contains_key(var) {
            Some(Met::Row(m.picks[var].row))
        } else {
            None
        },
        None => if is_held(ctx, m, name) {
            Some(Met::Held(key(m.held.values[name])))
        } else {
            None
        },
    }
}

/// Whether an aggregate reads a value of a row that it counts.
pub open spec fn is_there(
    row: Record,
    read: spec_fn(Record) -> Value,
    only: Option<spec_fn(Record) -> bool>,
) -> bool {
    passes(only, row) && !(one(read(row)) is Missing)
}

/// Whether what an aggregate reads tells apart what `#name` counts: it reads a value exactly
/// of the rows that add something, and of two of them one value exactly where they add the
/// same.
pub open spec fn tells_apart(
    ctx: Ctx,
    members: Seq<Member>,
    rows: Table,
    name: Text,
    read: spec_fn(Record) -> Value,
    only: Option<spec_fn(Record) -> bool>,
) -> bool {
    &&& forall|i: int|
        0 <= i < rows.len() ==> is_there((#[trigger] rows[i]).row, read, only) == (met_by(
            ctx,
            members[i],
            name,
        ) is Some)
    &&& forall|i: int, j: int|
        0 <= i < rows.len() && 0 <= j < rows.len() && is_there((#[trigger] rows[i]).row, read, only)
            && is_there((#[trigger] rows[j]).row, read, only) ==> (key(one(read(rows[i].row)))
            == key(one(read(rows[j].row))) <==> met_by(ctx, members[i], name) == met_by(
            ctx,
            members[j],
            name,
        ))
}

/// Things and keys that stand for each other one to one are as many.
proof fn lemma_as_many<A>(
    things: Set<A>,
    known: Set<Key>,
    at: Seq<int>,
    of: spec_fn(int) -> Option<A>,
    by: spec_fn(int) -> Key,
)
    requires
        forall|a: A| #[trigger]
            things.contains(a) <==> exists|i: int|
                0 <= i < at.len() && of(#[trigger] at[i]) == Some(a),
        forall|k: Key| #[trigger]
            known.contains(k) <==> exists|i: int|
                0 <= i < at.len() && of(#[trigger] at[i]) is Some && by(at[i]) == k,
        forall|i: int, j: int|
            0 <= i < at.len() && 0 <= j < at.len() && of(#[trigger] at[i]) is Some && of(
                #[trigger] at[j],
            ) is Some ==> (by(at[i]) == by(at[j]) <==> of(at[i]) == of(at[j])),
    ensures
        things.len() == known.len(),
{
    let to = |a: A| by(at[choose|i: int| 0 <= i < at.len() && of(#[trigger] at[i]) == Some(a)]);
    assert forall|a: A| #[trigger] things.contains(a) implies known.contains(to(a)) by {}
    assert(things.injective_on(to));
    assert forall|k: Key| #[trigger] known.contains(k) implies exists|a: A| #[trigger]
        things.contains(a) && to(a) == k by {
        let i = choose|i: int| 0 <= i < at.len() && of(#[trigger] at[i]) is Some && by(at[i]) == k;
        let a = of(at[i])->Some_0;
        assert(things.contains(a));
        assert(to(a) == k);
    }
    assert(things.map(to) =~= known);
    lemma_map_size(things, known, to);
}

/// The rows of a variable among some are those that one of them has.
proof fn lemma_rows_met(members: Seq<Member>, var: Text)
    ensures
        forall|r: nat| #[trigger]
            rows_met(members, var).contains(r) <==> exists|i: int|
                0 <= i < members.len() && (#[trigger] members[i]).picks.contains_key(var)
                    && members[i].picks[var].row == r,
    decreases members.len(),
{
    if members.len() > 0 {
        let rest = members.drop_last();
        lemma_rows_met(rest, var);
        assert forall|r: nat| #[trigger]
            rows_met(members, var).contains(r) <==> exists|i: int|
                0 <= i < members.len() && (#[trigger] members[i]).picks.contains_key(var)
                    && members[i].picks[var].row == r by {
            if rows_met(rest, var).contains(r) {
                let i = choose|i: int|
                    0 <= i < rest.len() && (#[trigger] rest[i]).picks.contains_key(var)
                        && rest[i].picks[var].row == r;
                assert(members[i] == rest[i]);
            }
            if exists|i: int|
                0 <= i < members.len() && (#[trigger] members[i]).picks.contains_key(var)
                    && members[i].picks[var].row == r {
                let i = choose|i: int|
                    0 <= i < members.len() && (#[trigger] members[i]).picks.contains_key(var)
                        && members[i].picks[var].row == r;
                if i < rest.len() {
                    assert(rest[i] == members[i]);
                }
            }
        }
    }
}

/// The values of a placeholder among some rows are those that one of them has.
proof fn lemma_values_met(members: Seq<Member>, x: Text, sharing: Set<Text>, any: bool)
    ensures
        forall|k: Key| #[trigger]
            values_met(members, x, sharing, any).contains(k) <==> exists|i: int|
                0 <= i < members.len() && (#[trigger] members[i]).held.values.contains_key(x) && (
                any || sharing.subset_of(members[i].picks.dom())) && key(members[i].held.values[x])
                    == k,
    decreases members.len(),
{
    if members.len() > 0 {
        let rest = members.drop_last();
        lemma_values_met(rest, x, sharing, any);
        let has = |m: Member, k: Key|
            m.held.values.contains_key(x) && (any || sharing.subset_of(m.picks.dom())) && key(
                m.held.values[x],
            ) == k;
        assert forall|k: Key| #[trigger]
            values_met(members, x, sharing, any).contains(k) <==> exists|i: int|
                0 <= i < members.len() && (#[trigger] members[i]).held.values.contains_key(x) && (
                any || sharing.subset_of(members[i].picks.dom())) && key(members[i].held.values[x])
                    == k by {
            if values_met(rest, x, sharing, any).contains(k) {
                let i = choose|i: int| 0 <= i < rest.len() && has(#[trigger] rest[i], k);
                assert(members[i] == rest[i]);
            }
            if exists|i: int| 0 <= i < members.len() && has(#[trigger] members[i], k) {
                let i = choose|i: int| 0 <= i < members.len() && has(#[trigger] members[i], k);
                if i < rest.len() {
                    assert(rest[i] == members[i]);
                }
            }
        }
    }
}

/// The keys of the values that a count reads are those of the rows that it reads one of.
proof fn lemma_known(
    rows: Table,
    at: Seq<int>,
    read: spec_fn(Record) -> Value,
    only: Option<spec_fn(Record) -> bool>,
    order: Seq<int>,
    ys: Seq<Value>,
)
    requires
        forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < rows.len(),
        is_order(order, counted(rows, at, only).len()),
        ys == present(order.map_values(|i: int| one(read(rows[counted(rows, at, only)[i]].row)))),
    ensures
        forall|k: Key| #[trigger]
            keys_of(ys).contains(k) <==> exists|i: int|
                0 <= i < at.len() && is_there(rows[#[trigger] at[i]].row, read, only) && key(
                    one(read(rows[at[i]].row)),
                ) == k,
{
    let kept = counted(rows, at, only);
    let every = order.map_values(|i: int| one(read(rows[kept[i]].row)));
    let some = |v: Value| !(v is Missing);
    let says = |i: int| passes(only, rows[i].row);
    assert(forall|i: int| #[trigger] kept.contains(i) <==> at.contains(i) && says(i)) by {
        if let Some(p) = only {
            let f = |i: int| p(rows[i].row);
            assert forall|i: int| #[trigger] kept.contains(i) <==> at.contains(i) && says(i) by {
                lemma_filter_has(at, f, i);
            }
        }
    }
    assert forall|k: Key| #[trigger]
        keys_of(ys).contains(k) <==> exists|i: int|
            0 <= i < at.len() && is_there(rows[#[trigger] at[i]].row, read, only) && key(
                one(read(rows[at[i]].row)),
            ) == k by {
        if keys_of(ys).contains(k) {
            let n = choose|n: int| 0 <= n < keys_of(ys).len() && keys_of(ys)[n] == k;
            let v = ys[n];
            assert(ys.contains(v));
            lemma_filter_has(every, some, v);
            let m = choose|m: int| 0 <= m < every.len() && every[m] == v;
            let i = kept[order[m]];
            assert(kept.contains(i));
            let j = choose|j: int| 0 <= j < at.len() && at[j] == i;
            assert(is_there(rows[at[j]].row, read, only) && key(one(read(rows[at[j]].row))) == k);
        }
        if exists|i: int|
            0 <= i < at.len() && is_there(rows[#[trigger] at[i]].row, read, only) && key(
                one(read(rows[at[i]].row)),
            ) == k {
            let i = choose|i: int|
                0 <= i < at.len() && is_there(rows[#[trigger] at[i]].row, read, only) && key(
                    one(read(rows[at[i]].row)),
                ) == k;
            assert(at.contains(at[i]));
            assert(kept.contains(at[i]));
            let n = choose|n: int| 0 <= n < kept.len() && kept[n] == at[i];
            let m = lemma_order_has(order, kept.len(), n);
            let v = one(read(rows[at[i]].row));
            assert(every[m] == v);
            assert(every.contains(v));
            lemma_filter_has(every, some, v);
            let q = choose|q: int| 0 <= q < ys.len() && ys[q] == v;
            assert(keys_of(ys)[q] == k);
        }
    }
}

/// Every number is somewhere in an order.
proof fn lemma_order_has(order: Seq<int>, n: nat, i: int) -> (m: int)
    requires
        is_order(order, n),
        0 <= i < n,
    ensures
        0 <= m < n,
        order[m] == i,
{
    let all = Seq::new(n, |k: int| Value::Int(k));
    lemma_turned(all, order);
    assert(all[i] == Value::Int(i));
    assert(all.contains(all[i]));
    assert(turned_to(all, order).contains(Value::Int(i)));
    choose|m: int| 0 <= m < n && turned_to(all, order)[m] == Value::Int(i)
}

/// A count of the different values of a column that tells apart what `#name` counts is the
/// number that the pages say of the group.
#[verifier::spinoff_prover]
pub proof fn lemma_count_told(
    ctx: Ctx,
    members: Seq<Member>,
    rows: Table,
    at: Seq<int>,
    name: Text,
    a: means::Aggregate,
    read: spec_fn(Record) -> Value,
    only: Option<spec_fn(Record) -> bool>,
    v: Value,
)
    requires
        members.len() == rows.len(),
        a.agg is Distinct,
        tells_apart(ctx, members, rows, name, read, only),
        forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < rows.len(),
        is_said(ctx.base.env, a, rows, counted(rows, at, only), Some(read), v),
    ensures
        v == Value::Int(count_of(ctx, at.map_values(|i: int| members[i]), name) as int),
{
    let kept = counted(rows, at, only);
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, kept.len()) && {
            let every = order.map_values(|i: int| one(read(rows[kept[i]].row)));
            v == aggregated(ctx.base.env, a, every, present(every))
        };
    let every = order.map_values(|i: int| one(read(rows[kept[i]].row)));
    let ys = present(every);
    assert(v == Value::Int(different(ys).len() as int));
    lemma_known(rows, at, read, only, order, ys);
    lemma_different_keys(ys);
    let known = keys_of(different(ys)).to_set();
    keys_of(different(ys)).unique_seq_to_set();
    let of = at.map_values(|i: int| members[i]);
    let by = |i: int| key(one(read(rows[i].row)));
    let there = |i: int| is_there(rows[i].row, read, only);
    assert forall|k: Key| #[trigger]
        known.contains(k) <==> exists|i: int|
            0 <= i < at.len() && there(#[trigger] at[i]) && by(at[i]) == k by {
        assert(keys_of(ys).contains(k) <==> exists|i: int|
            0 <= i < at.len() && is_there(rows[#[trigger] at[i]].row, read, only) && key(
                one(read(rows[at[i]].row)),
            ) == k);
    }
    match counted_var(ctx, name) {
        Some(var) => {
            let things = rows_met(of, var);
            lemma_rows_met(of, var);
            let met = |i: int|
                if members[i].picks.contains_key(var) {
                    Some(members[i].picks[var].row)
                } else {
                    None
                };
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] there(i) == (met(
                i,
            ) is Some) && met_by(ctx, members[i], name) == (match met(i) {
                Some(r) => Some(Met::Row(r)),
                None => None,
            }) by {}
            assert forall|r: nat| #[trigger]
                things.contains(r) <==> exists|i: int|
                    0 <= i < at.len() && met(#[trigger] at[i]) == Some(r) by {
                if things.contains(r) {
                    let i = choose|i: int|
                        0 <= i < of.len() && (#[trigger] of[i]).picks.contains_key(var)
                            && of[i].picks[var].row == r;
                    assert(met(at[i]) == Some(r));
                }
                if exists|i: int| 0 <= i < at.len() && met(#[trigger] at[i]) == Some(r) {
                    let i = choose|i: int| 0 <= i < at.len() && met(#[trigger] at[i]) == Some(r);
                    assert(of[i] == members[at[i]]);
                }
            }
            lemma_as_many(things, known, at, met, by);
        },
        None => {
            let sharing = assigned_from(ctx.query, name);
            let any = second(ctx.base.env, "yaral:absent_shared"@);
            let things = values_met(of, name, sharing, any);
            lemma_values_met(of, name, sharing, any);
            let met = |i: int|
                if is_held(ctx, members[i], name) {
                    Some(key(members[i].held.values[name]))
                } else {
                    None
                };
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] there(i) == (met(
                i,
            ) is Some) && met_by(ctx, members[i], name) == (match met(i) {
                Some(k) => Some(Met::Held(k)),
                None => None,
            }) by {}
            assert forall|k: Key| #[trigger]
                things.contains(k) <==> exists|i: int|
                    0 <= i < at.len() && met(#[trigger] at[i]) == Some(k) by {
                if things.contains(k) {
                    let i = choose|i: int|
                        0 <= i < of.len() && (#[trigger] of[i]).held.values.contains_key(name) && (
                        any || sharing.subset_of(of[i].picks.dom())) && key(of[i].held.values[name])
                            == k;
                    assert(met(at[i]) == Some(k));
                }
                if exists|i: int| 0 <= i < at.len() && met(#[trigger] at[i]) == Some(k) {
                    let i = choose|i: int| 0 <= i < at.len() && met(#[trigger] at[i]) == Some(k);
                    assert(of[i] == members[at[i]]);
                }
            }
            lemma_as_many(things, known, at, met, by);
        },
    }
}

// ---- What the lowering reads for `#name`
/// The term that the lowering counts the different values of: the id of an input whose rows
/// have one, or the column of a placeholder. None of a data table, whose rows it
/// numbers, and of the entity graph, of whose rows it counts whether there are any.
pub(super) open spec fn counts_term(l: Lowering, name: Text) -> Option<means::Term> {
    match counted_input(l, name) {
        Some(i) => if has_own(l.inputs@[i].source) {
            Some(read_term(l, i, "$id"@, Level::Above))
        } else {
            None
        },
        None => match l.placeholders.at(name) {
            Some(found) => Some(
                read_term(l, placeholder_input(found, Level::Above), "$ph."@ + name, Level::Above),
            ),
            None => None,
        },
    }
}

/// The id of a row of a variable's source.
pub open spec fn id_of(ctx: Ctx, var: Text, row: int) -> Value {
    one(looked(Value::Map(rows_of(ctx, var)[row].record), "$id"@))
}

/// Whether the rows of a variable's source have an id each, no two of them one: `$id` is what
/// the module's source names its rows by.
pub open spec fn are_named(ctx: Ctx, var: Text) -> bool {
    &&& forall|r: int|
        0 <= r < rows_of(ctx, var).len() ==> !(#[trigger] id_of(ctx, var, r) is Missing)
    &&& forall|r: int, s: int|
        0 <= r < rows_of(ctx, var).len() && 0 <= s < rows_of(ctx, var).len() && key(
            #[trigger] id_of(ctx, var, r),
        ) == key(#[trigger] id_of(ctx, var, s)) ==> r == s
}

/// Whether the row that a variable has is one of its source.
pub open spec fn picks_one(ctx: Ctx, m: Member, var: Text) -> bool {
    m.picks.contains_key(var) ==> m.picks[var].row < rows_of(ctx, var).len()
}

/// The event that a variable is asked of is the one it has.
pub(super) proof fn lemma_event_of(ctx: Ctx, vars: Seq<Text>, picks: Picks, var: Text)
    requires
        vars.contains(var),
    ensures
        events_of(ctx, vars, picks).contains_key(var),
        events_of(ctx, vars, picks)[var] == seen(ctx, var, picks),
    decreases vars.len(),
{
    if vars.last() != var {
        let i = choose|i: int| 0 <= i < vars.len() && vars[i] == var;
        assert(vars.drop_last()[i] == var);
        lemma_event_of(ctx, vars.drop_last(), picks, var);
    }
}

/// The id of the event of a variable, as the row of the module has it (`fits_own`), tells apart
/// the rows that the variable has.
pub proof fn lemma_ids_apart(
    ctx: Ctx,
    members: Seq<Member>,
    rows: Table,
    name: Text,
    var: Text,
    read: spec_fn(Record) -> Value,
)
    requires
        members.len() == rows.len(),
        counted_var(ctx, name) == Some(var),
        are_named(ctx, var),
        forall|i: int| 0 <= i < rows.len() ==> picks_one(ctx, #[trigger] members[i], var),
        forall|i: int|
            0 <= i < rows.len() ==> one(read((#[trigger] rows[i]).row)) == one(
                looked(record(seen_of(asked_of(ctx, members[i]), var)), "$id"@),
            ),
    ensures
        tells_apart(ctx, members, rows, name, read, None),
{
    lemma_ids_read(ctx, members, rows, var, read);
}

/// The id of the event of a variable is that of the row it has, or none where it has none.
pub proof fn lemma_ids_read(
    ctx: Ctx,
    members: Seq<Member>,
    rows: Table,
    var: Text,
    read: spec_fn(Record) -> Value,
)
    requires
        members.len() == rows.len(),
        variables(ctx.query).contains(var),
        forall|i: int| 0 <= i < rows.len() ==> picks_one(ctx, #[trigger] members[i], var),
        forall|i: int|
            0 <= i < rows.len() ==> one(read((#[trigger] rows[i]).row)) == one(
                looked(record(seen_of(asked_of(ctx, members[i]), var)), "$id"@),
            ),
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> one(read((#[trigger] rows[i]).row)) == (
            if members[i].picks.contains_key(var) {
                id_of(ctx, var, members[i].picks[var].row as int)
            } else {
                Value::Missing
            }),
{
    reveal_strlit("$id");
    assert forall|i: int| 0 <= i < rows.len() implies one(read((#[trigger] rows[i]).row)) == (
    if members[i].picks.contains_key(var) {
        id_of(ctx, var, members[i].picks[var].row as int)
    } else {
        Value::Missing
    }) by {
        let m = members[i];
        assert(picks_one(ctx, m, var));
        lemma_event_of(ctx, variables(ctx.query), m.picks, var);
        let of = seen_of(asked_of(ctx, m), var);
        assert(of.there == m.picks.contains_key(var));
        assert(of.event == seen(ctx, var, m.picks).event);
        assert("$id"@.len() == 3);
        let row = rows[i].row;
        assert(one(read(row)) == one(looked(record(of), "$id"@)));
        if m.picks.contains_key(var) {
            assert(record(of) == Value::Map(rows_of(ctx, var)[m.picks[var].row as int].record));
        } else {
            assert(record(of) is Missing);
            reveal(opentide_semantics::value::column);
            assert(looked(record(of), "$id"@) is Missing);
        }
    }
}

/// The value that the row of the module has for a placeholder (`fits_variables`) tells apart
/// the values that it has, where every row has the events that share it and a value of it that
/// is not missing.
pub proof fn lemma_values_apart(
    ctx: Ctx,
    members: Seq<Member>,
    rows: Table,
    name: Text,
    read: spec_fn(Record) -> Value,
)
    requires
        members.len() == rows.len(),
        counted_var(ctx, name) is None,
        forall|i: int|
            0 <= i < rows.len() ==> ((#[trigger] members[i]).held.values.contains_key(name) ==> (
            is_held(ctx, members[i], name) && !(members[i].held.values[name] is Missing) && one(
                members[i].held.values[name],
            ) == members[i].held.values[name])),
        forall|i: int|
            0 <= i < rows.len() ==> one(read((#[trigger] rows[i]).row)) == one(
                held(asked_of(ctx, members[i]), name),
            ),
    ensures
        tells_apart(ctx, members, rows, name, read, None),
{
    assert forall|i: int| 0 <= i < rows.len() implies one(read((#[trigger] rows[i]).row)) == (
    if members[i].held.values.contains_key(name) {
        members[i].held.values[name]
    } else {
        Value::Missing
    }) by {
        let m = members[i];
        assert(asked_of(ctx, m).held == m.held.values);
    }
}

} // verus!
