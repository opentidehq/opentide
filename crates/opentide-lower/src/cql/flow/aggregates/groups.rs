//! `groupBy()` by named fields with its default function: what the node gives, and that it
//! is what `meaning`'s `group_by` says.
//!
//! The node is a `group` with a key for each field, the field's value as a text
//! (`missing_key` `same`, so events that lack a field are together, as the meaning has
//! them), one count of rows, `max_groups` at the limit with `past` `partial`, and no
//! `on_empty`, which is for a node without keys. What `told::groups` says of it
//! (`lemma_group_on`, of the node without `max_groups`): a row for each different key, a row
//! of the input in the group of its key and in no other, and the count of a row is the number
//! of rows of its group. Past `max_groups` ([`lemma_some_groups`]) the engine keeps so many
//! of those groups, and each may count fewer of its rows, but one at least. That is what the
//! page says: "When groupBy() reaches its limit, each group may not have processed all
//! relevant events" (functions-groupby).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_mir::json as _;
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::AggregateOf;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Env, Fate, Scope, Stop, Table, Tuple, both, each, each_row, is_order, picked, shuffled,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::group_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    Group, Groups, KeyedBy, RowKey, as_keys, choices, different_keys, grouped_by, joined_by,
    keys_of, product, row_keys, those, with_ints, with_row,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, key, one, over, place, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind, ListKey, MissingKey, OnEmpty, PastGroups};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, Layout, column_of, field, last_open, list_of};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{self, Function, shows};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{Reading, alone};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events, in_any_order, same, text_of, there};
#[cfg(verus_keep_ghost)]
use super::super::columns::{
    lemma_columns_apart, lemma_field_settled, lemma_own_columns, lemma_reads,
};
#[cfg(verus_keep_ghost)]
use super::super::folds::{lemma_order_hits, lemma_read_of_arranged, row_event};
#[cfg(verus_keep_ghost)]
use super::super::folds_count::lemma_counting;
#[cfg(verus_keep_ghost)]
use super::super::{
    May, Says, Shape, alike, all_alike, arranged, asked, behind, event_of, events, fit, flat,
    flows, in_turn, own, sits, sound, worth_there,
};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, is_node, lemma_count, lemma_group_says, lemma_set, says_aggregate,
};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each_pair, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{
    has_key, in_a_group, is_grouped, is_row_where, keys_by, keys_in, lemma_group_on, rises,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_node, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_each, worth};

verus! {

/// The column that `count()` names unless it is told.
pub open spec fn tally() -> Text {
    column_of(aggregates::count_as())
}

/// What a key of a field holds: the text of the field.
pub open spec fn text_said(name: Text) -> Says {
    |q: Asked| cast(field(q, name), Kind::Str, None, Fraction::Cut)
}

/// The values of the keys of a row of the input.
pub open spec fn key_values(g: Ground, s: Shape, fields: Seq<Text>, row: Record) -> Seq<Value> {
    Seq::new(fields.len(), |f: int| text_said(fields[f])(asked(g, s.query, s.cols, row)))
}

/// What `count()` gives for the events of a group, as a function of events.
pub open spec fn counting(q: crate::cql::stages::Asked) -> Function {
    |events: Events, rows: Events|
        aggregates::count(q, events, None, false, aggregates::count_as(), rows)
}

/// Whether these are fields that a grouping can name: none is empty, none is twice, and
/// none is the field of the count, which would be there twice.
pub open spec fn can_group(fields: Seq<Text>) -> bool {
    &&& fields.len() > 0
    &&& fields.no_duplicates()
    &&& forall|f: int|
        0 <= f < fields.len() ==> (#[trigger] fields[f]).len() > 0 && fields[f]
            != aggregates::count_as()
}

/// What stands in the row of a group: the values of its key under the columns of the
/// fields, how many rows it counts, and nothing else.
pub open spec fn group_row(fields: Seq<Text>, values: Seq<Value>, count: int, row: Record) -> bool {
    &&& value_at(row, tally()) == Value::Int(count)
    &&& forall|f: int|
        0 <= f < fields.len() ==> value_at(row, column_of(#[trigger] fields[f])) == with_ints(
            values[f],
        )
    &&& forall|c: Text| #[trigger]
        value_at(row, c) is Missing || c == tally() || exists|f: int|
            0 <= f < fields.len() && c == column_of(#[trigger] fields[f])
}

// ---- Rows
/// A name that a record has once is where it stands.
pub(super) proof fn lemma_apart_at(r: Record, c: Text)
    requires
        forall|i: int, j: int| 0 <= i < j < r.len() ==> (#[trigger] r[i]).0 != (#[trigger] r[j]).0,
    ensures
        forall|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == c ==> place(r, c) == i,
        place(r, c) >= 0 ==> place(r, c) < r.len() && r[place(r, c)].0 == c,
    decreases r.len(),
{
    reveal_with_fuel(place, 2);
    if r.len() > 0 {
        let rest = r.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies (#[trigger] rest[i]).0 != (
        #[trigger] rest[j]).0 by {
            assert(rest[i] == r[i] && rest[j] == r[j]);
        }
        lemma_apart_at(rest, c);
        assert forall|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == c implies place(r, c)
            == i by {
            if i < r.len() - 1 {
                assert(r[i].0 != r[r.len() - 1].0);
                assert(rest[i] == r[i]);
            }
        }
    }
}

/// The row that the node makes of a key and a count holds what [`group_row`] says.
pub proof fn lemma_group_row(
    fields: Seq<Text>,
    names: Seq<Text>,
    values: Seq<Value>,
    count: int,
    row: Record,
)
    requires
        can_group(fields),
        names.len() == fields.len(),
        forall|f: int| 0 <= f < fields.len() ==> #[trigger] names[f] == column_of(fields[f]),
        row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(values[c])))),
            seq![(tally(), Value::Int(count))],
        ),
    ensures
        group_row(fields, values, count, row),
{
    let keyed = Seq::new(names.len(), |c: int| (names[c], with_ints(values[c])));
    let more = seq![(tally(), Value::Int(count))];
    assert forall|i: int, j: int| 0 <= i < j < keyed.len() implies (#[trigger] keyed[i]).0 != (
    #[trigger] keyed[j]).0 by {
        lemma_columns_apart(fields[i], fields[j]);
        assert(names[i] == column_of(fields[i]) && names[j] == column_of(fields[j]));
    }
    assert forall|c: Text|
        #![trigger value_at(row, c)]
        value_at(row, c) == if c == tally() {
            Value::Int(count)
        } else {
            value_at(keyed, c)
        } by {
        lemma_over(over(Seq::empty(), keyed), more, c);
        lemma_over(Seq::empty(), keyed, c);
        assert(more.drop_last() =~= Seq::<(Text, Value)>::empty());
        reveal_with_fuel(place, 3);
    }
    assert(value_at(row, tally()) == Value::Int(count));
    assert forall|f: int| 0 <= f < fields.len() implies value_at(
        row,
        column_of(#[trigger] fields[f]),
    ) == with_ints(values[f]) by {
        let c = column_of(fields[f]);
        lemma_columns_apart(fields[f], aggregates::count_as());
        assert(c != tally());
        lemma_apart_at(keyed, c);
        assert(names[f] == column_of(fields[f]));
        assert(keyed[f].0 == c);
    }
    assert forall|c: Text| #[trigger]
        value_at(row, c) is Missing || c == tally() || exists|f: int|
            0 <= f < fields.len() && c == column_of(#[trigger] fields[f]) by {
        if !(value_at(row, c) is Missing) && c != tally() {
            lemma_apart_at(keyed, c);
            let f = place(keyed, c);
            assert(keyed[f].0 == names[f]);
            assert(names[f] == column_of(fields[f]));
        }
    }
}

// ---- Keys
/// Whether every group has so many values.
spec fn wide(groups: Seq<Group>, width: nat) -> bool {
    forall|g: int| 0 <= g < groups.len() ==> (#[trigger] groups[g]).values.len() == width
}

proof fn lemma_wide_product(columns: Seq<Seq<Value>>)
    ensures
        forall|i: int|
            0 <= i < product(columns).len() ==> (#[trigger] product(columns)[i]).len()
                == columns.len(),
    decreases columns.len(),
{
    reveal_with_fuel(product, 2);
    if columns.len() > 0 {
        let fewer = product(columns.drop_last());
        lemma_wide_product(columns.drop_last());
        let last = columns.last();
        let grown = fewer.map_values(|front: Seq<Value>| last.map_values(|v: Value| front.push(v)));
        assert forall|k: int, j: int| 0 <= k < grown.len() && 0 <= j < grown[k].len() implies (
        #[trigger] grown[k][j]).len() == columns.len() by {
            assert(grown[k][j] == fewer[k].push(last[j]));
            assert(fewer[k].len() == columns.len() - 1);
        }
        lemma_wide_flat(grown, columns.len());
        assert(product(columns) == grown.flatten());
    }
}

proof fn lemma_wide_flat(of: Seq<Seq<Seq<Value>>>, width: nat)
    requires
        forall|k: int, j: int|
            0 <= k < of.len() && 0 <= j < of[k].len() ==> (#[trigger] of[k][j]).len() == width,
    ensures
        forall|i: int| 0 <= i < of.flatten().len() ==> (#[trigger] of.flatten()[i]).len() == width,
    decreases of.len(),
{
    reveal_with_fuel(Seq::flatten, 2);
    if of.len() > 0 {
        let rest = of.drop_first();
        assert forall|k: int, j: int| 0 <= k < rest.len() && 0 <= j < rest[k].len() implies (
        #[trigger] rest[k][j]).len() == width by {
            assert(rest[k] == of[k + 1]);
        }
        lemma_wide_flat(rest, width);
        assert(of.flatten() == of.first() + rest.flatten());
        assert forall|i: int| 0 <= i < of.flatten().len() implies (#[trigger] of.flatten()[i]).len()
            == width by {
            if i < of.first().len() {
                assert(of.flatten()[i] == of[0][i]);
            } else {
                assert(of.flatten()[i] == rest.flatten()[i - of.first().len()]);
            }
        }
    }
}

proof fn lemma_wide_different(all: Seq<Seq<Value>>, width: nat)
    requires
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).len() == width,
    ensures
        forall|i: int|
            0 <= i < different_keys(all).len() ==> (#[trigger] different_keys(all)[i]).len()
                == width,
    decreases all.len(),
{
    reveal_with_fuel(different_keys, 2);
    if all.len() > 0 {
        let fewer = all.drop_last();
        assert forall|i: int| 0 <= i < fewer.len() implies (#[trigger] fewer[i]).len() == width by {
            assert(fewer[i] == all[i]);
        }
        lemma_wide_different(fewer, width);
        assert(all[all.len() - 1].len() == width);
        let before = different_keys(fewer);
        let out = different_keys(all);
        assert(out == before || out == before.push(all.last()));
        assert forall|i: int| 0 <= i < out.len() implies (#[trigger] out[i]).len() == width by {
            if i < before.len() {
                assert(out[i] == before[i]);
            }
        }
    }
}

/// A row in the group of a key of so many values leaves every group with so many.
proof fn lemma_wide_joined(groups: Seq<Group>, values: Seq<Value>, row: int, width: nat)
    requires
        wide(groups, width),
        values.len() == width,
    ensures
        wide(joined_by(groups, values, row), width),
    decreases groups.len(),
{
    reveal_with_fuel(joined_by, 2);
    let out = joined_by(groups, values, row);
    if groups.len() == 0 {
    } else {
        let fewer = groups.drop_last();
        assert(wide(fewer, width)) by {
            assert forall|g: int| 0 <= g < fewer.len() implies (#[trigger] fewer[g]).values.len()
                == width by {
                assert(fewer[g] == groups[g]);
            }
        }
        assert(groups[groups.len() - 1].values.len() == width);
        if as_keys(groups.last().values) != as_keys(values) {
            lemma_wide_joined(fewer, values, row, width);
        }
        assert forall|g: int| 0 <= g < out.len() implies (#[trigger] out[g]).values.len()
            == width by {}
    }
}

proof fn lemma_wide_rows(g: Groups, keys: Seq<RowKey>, row: int, width: nat)
    requires
        g.alone.len() == 0,
        wide(g.groups, width),
        forall|k: int|
            0 <= k < keys.len() ==> (#[trigger] keys[k]) is Some && keys[k]->0.len() == width,
    ensures
        with_row(g, keys, row).alone.len() == 0,
        wide(with_row(g, keys, row).groups, width),
    decreases keys.len(),
{
    reveal_with_fuel(with_row, 2);
    if keys.len() > 0 {
        let fewer = keys.drop_last();
        assert forall|k: int| 0 <= k < fewer.len() implies (#[trigger] fewer[k]) is Some
            && fewer[k]->0.len() == width by {
            assert(fewer[k] == keys[k]);
        }
        lemma_wide_rows(g, fewer, row, width);
        assert(keys[keys.len() - 1] is Some);
        lemma_wide_joined(with_row(g, fewer, row).groups, keys.last()->0, row, width);
    }
}

/// Where a missing key is a key and a list is one value, no row stands alone and every
/// group has a value of each term.
proof fn lemma_together(by: KeyedBy, rows: Table, at: Scope, n: nat)
    requires
        by.missing == MissingKey::Same,
        by.list == ListKey::Whole,
    ensures
        grouped_by(by, rows, at, n) matches Ok(found) ==> found.alone.len() == 0 && wide(
            found.groups,
            by.terms.len(),
        ),
    decreases n,
{
    reveal_with_fuel(grouped_by, 2);
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_together(by, rows, at, i);
        if let Ok(before) = grouped_by(by, rows, at, i) {
            let here = at.on(i, rows[i as int].row);
            lemma_each(by.terms.len(), |t: int| (by.terms[t])(here.part(t as nat)));
            if let Ok(values) = opentide_semantics::keys::read_all(by.terms, here) {
                assert(values.len() == by.terms.len());
                let ways = product(values.map_values(|v: Value| choices(v, by.list)));
                lemma_wide_product(values.map_values(|v: Value| choices(v, by.list)));
                lemma_wide_different(ways, by.terms.len());
                let keys = keys_of(by, values);
                assert forall|k: int| 0 <= k < keys.len() implies (#[trigger] keys[k]) is Some
                    && keys[k]->0.len() == by.terms.len() by {
                    assert(keys[k] == Some(different_keys(ways)[k]));
                }
                lemma_wide_rows(before, keys, i as int, by.terms.len());
            }
        }
    }
}

/// Where each value is one, there is one way to take one of each.
pub(super) proof fn lemma_one_way(values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> one(#[trigger] values[i]) == values[i],
    ensures
        product(values.map_values(|v: Value| choices(v, ListKey::Whole))) == seq![values],
        different_keys(seq![values]) == seq![values],
    decreases values.len(),
{
    let columns = values.map_values(|v: Value| choices(v, ListKey::Whole));
    reveal_with_fuel(product, 2);
    assert(different_keys(seq![values]) =~= seq![values]) by {
        reveal_with_fuel(different_keys, 3);
        assert(seq![values].drop_last() =~= Seq::<Seq<Value>>::empty());
    }
    if values.len() == 0 {
        assert(product(columns) =~= seq![values]) by {
            assert(values =~= Seq::empty());
        }
    } else {
        let fewer = values.drop_last();
        assert forall|i: int| 0 <= i < fewer.len() implies one(#[trigger] fewer[i]) == fewer[i] by {
            assert(fewer[i] == values[i]);
        }
        lemma_one_way(fewer);
        assert(columns.drop_last() =~= fewer.map_values(|v: Value| choices(v, ListKey::Whole)));
        let x = values.last();
        assert(one(values[values.len() - 1]) == x);
        assert(columns.last() =~= seq![x]);
        let last = columns.last();
        let grown = product(columns.drop_last()).map_values(
            |front: Seq<Value>| last.map_values(|v: Value| front.push(v)),
        );
        assert(fewer.push(x) =~= values);
        assert(grown =~= seq![seq![values]]) by {
            assert(last.map_values(|v: Value| fewer.push(v)) =~= seq![values]);
        }
        assert(grown.flatten() =~= seq![values]) by {
            reveal_with_fuel(Seq::flatten, 3);
            assert(grown.drop_first() =~= Seq::<Seq<Seq<Value>>>::empty());
        }
    }
}

// ---- Past the limit
/// The rows that a node with a count and `max_groups` gives, of those that it gives without:
/// as many as there may be, each of another, with the same columns but for the count, which
/// may be smaller and is above none.
pub open spec fn some_of_them(full: Table, out: Table, pick: Seq<int>, most: nat) -> bool {
    &&& out.len() == if most < full.len() {
        most
    } else {
        full.len()
    }
    &&& pick.len() == out.len()
    &&& pick.no_duplicates()
    &&& forall|k: int|
        0 <= k < out.len() ==> 0 <= #[trigger] pick[k] < full.len() && fewer_in(
            full[pick[k]].row,
            out[k].row,
        )
    &&& most >= full.len() ==> out == full && forall|k: int|
        0 <= k < out.len() ==> #[trigger] pick[k] == k
}

/// The same row, or one with a smaller count that is above none.
pub open spec fn fewer_in(full: Record, out: Record) -> bool {
    &&& value_at(full, tally()) matches Value::Int(n) && value_at(out, tally()) matches Value::Int(
        m,
    ) && 0 < m <= n
    &&& forall|c: Text| c != tally() ==> #[trigger] value_at(out, c) == value_at(full, c)
}

/// Whether an aggregate of a node counts the rows, under the name of the count.
pub open spec fn counts_rows(a: AggregateOf) -> bool {
    &&& a.agg.name == tally()
    &&& a.agg.agg is Count
    &&& a.agg.estimate is None
    &&& a.of is None
    &&& a.condition is None
}

/// The row that the node makes of a key and a count.
#[verifier::opaque]
pub open spec fn counted_row(names: Seq<Text>, values: Seq<Value>, count: int) -> Record {
    over(
        over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(values[c])))),
        seq![(tally(), Value::Int(count))],
    )
}

/// The row and the events behind it that the node makes of a group, of which it read some rows.
pub open spec fn counted_tuple(
    names: Seq<Text>,
    rows: Table,
    group: Group,
    read: Seq<int>,
) -> Tuple {
    Tuple {
        row: counted_row(names, group.values, read.len() as int),
        behind: opentide_semantics::env::behind(those(rows, read)),
    }
}

/// The count of such a row, and that its other columns do not depend on it.
proof fn lemma_counted_row(names: Seq<Text>, values: Seq<Value>, n: int, m: int)
    ensures
        value_at(counted_row(names, values, n), tally()) == Value::Int(n),
        forall|c: Text|
            c != tally() ==> #[trigger] value_at(counted_row(names, values, n), c) == value_at(
                counted_row(names, values, m),
                c,
            ),
{
    reveal(counted_row);
    let keyed = Seq::new(names.len(), |c: int| (names[c], with_ints(values[c])));
    assert forall|k: int, c: Text|
        #![trigger value_at(counted_row(names, values, k), c)]
        value_at(counted_row(names, values, k), c) == if c == tally() {
            Value::Int(k)
        } else {
            value_at(over(Seq::empty(), keyed), c)
        } by {
        let more = seq![(tally(), Value::Int(k))];
        lemma_over(over(Seq::empty(), keyed), more, c);
        assert(more.drop_last() =~= Seq::<(Text, Value)>::empty());
        reveal_with_fuel(place, 3);
    }
    assert(value_at(counted_row(names, values, n), tally()) == Value::Int(n));
}

/// What the count of rows says of some rows.
proof fn lemma_counted_rows(
    e: Env,
    made: Seq<AggregateOf>,
    rows: Table,
    members: Seq<int>,
    turn: opentide_semantics::env::Site,
    own_at: Scope,
)
    requires
        made.len() == 1,
        counts_rows(made[0]),
    ensures
        nodes::aggregates(e, made, rows, members, turn, own_at) == Ok::<Record, Stop>(
            seq![(tally(), Value::Int(members.len() as int))],
        ),
{
    let f = |i: int|
        opentide_semantics::aggregate::aggregate(e, made[i], rows, members, turn, own_at);
    assert(f(0) == Ok::<Value, Stop>(Value::Int(members.len() as int)));
    lemma_each(1, f);
    let values = each(1, f)->Ok_0;
    assert(values[0] == Value::Int(members.len() as int));
    assert(Seq::new(made.len(), |i: int| (made[i].agg.name, values[i])) =~= seq![
        (tally(), Value::Int(members.len() as int)),
    ]);
}

/// The groups that stay past `max_groups`.
pub open spec fn kept_groups(e: Env, all: Seq<Group>, max_groups: Option<nat>, at: Scope) -> Seq<
    Group,
> {
    match max_groups {
        Some(most) if most < all.len() => shuffled(
            e,
            at.site.at(opentide_semantics::env::Crumb::Part(1)),
            all,
        ).take(most as int),
        _ => all,
    }
}

/// The rows of the `k`th of those that the node reads.
pub open spec fn read_rows(
    e: Env,
    all: Seq<Group>,
    max_groups: Option<nat>,
    past: Option<PastGroups>,
    at: Scope,
    k: int,
) -> Seq<int> {
    let group = kept_groups(e, all, max_groups, at)[k];
    if (max_groups matches Some(most) && most < all.len()) && past == Some(PastGroups::Partial) {
        nodes::some_of(e, at.part(2).part(k as nat).site, group.rows)
    } else {
        group.rows
    }
}

/// What the node makes, where every group has a value of each term.
pub open spec fn made_tuples(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    all: Seq<Group>,
    max_groups: Option<nat>,
    past: Option<PastGroups>,
    at: Scope,
) -> Table {
    Seq::new(
        kept_groups(e, all, max_groups, at).len(),
        |k: int|
            counted_tuple(
                names,
                rows,
                kept_groups(e, all, max_groups, at)[k],
                read_rows(e, all, max_groups, past, at, k),
            ),
    )
}

/// Two ways to give the rows one by one that give the same give the same rows.
pub(super) proof fn lemma_same_rows_given<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>, of: Seq<T>)
    requires
        of.len() == n,
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == Ok::<Seq<T>, Stop>(seq![of[k]]),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(of),
    decreases n,
{
    reveal_with_fuel(each_row, 2);
    if n > 0 {
        let fewer = of.drop_last();
        assert forall|k: int| 0 <= k < n - 1 implies #[trigger] f(k) == Ok::<Seq<T>, Stop>(
            seq![fewer[k]],
        ) by {
            assert(fewer[k] == of[k]);
        }
        lemma_same_rows_given((n - 1) as nat, f, fewer);
        assert(f(n - 1) == Ok::<Seq<T>, Stop>(seq![of[n - 1]]));
        assert(fewer + seq![of[n - 1]] =~= of);
    } else {
        assert(of =~= Seq::<T>::empty());
    }
}

/// One group as the node takes it.
pub open spec fn group_taken(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    made: Seq<AggregateOf>,
    at: Scope,
    kept: Seq<Group>,
    may_lack: bool,
) -> spec_fn(int) -> Fate<Table> {
    |k: int|
        {
            let g = kept[k];
            let here = at.part(2).part(k as nat);
            let read = if may_lack {
                nodes::some_of(e, here.site, g.rows)
            } else {
                g.rows
            };
            let values = if g.values.len() < names.len() && g.rows.len() == 1 {
                opentide_semantics::keys::read_all(
                    by.terms,
                    at.part(0).on(g.rows[0] as nat, rows[g.rows[0]].row),
                )
            } else {
                Ok(g.values)
            };
            let own_at = at.part(3).part(k as nat);
            match both(values, nodes::aggregates(e, made, rows, read, at.part(3).site, own_at)) {
                Err(stop) => Err(stop),
                Ok((values, more)) => Ok(
                    seq![
                        Tuple {
                            row: over(
                                over(
                                    Seq::empty(),
                                    Seq::new(
                                        names.len(),
                                        |c: int| (names[c], with_ints(values[c])),
                                    ),
                                ),
                                more,
                            ),
                            behind: opentide_semantics::env::behind(those(rows, read)),
                        },
                    ],
                ),
            }
        }
}

/// The node, taken one group after another.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_node_taken(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    made: Seq<AggregateOf>,
    max_groups: Option<nat>,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
    at: Scope,
    found: Groups,
)
    requires
        names.len() > 0,
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(found),
        found.alone == Seq::<int>::empty(),
    ensures
        nodes::group(e, rows, names, by, made, max_groups, past, on_empty, at) == each_row(
            kept_groups(e, found.groups, max_groups, at).len(),
            group_taken(
                e,
                rows,
                names,
                by,
                made,
                at,
                kept_groups(e, found.groups, max_groups, at),
                (max_groups matches Some(most) && most < found.groups.len()) && past == Some(
                    PastGroups::Partial,
                ),
            ),
        ),
{
    hide(grouped_by);
    hide(nodes::aggregates);
    reveal(nodes::group);
    assert(found.alone.map_values(|i: int| Group { values: Seq::empty(), rows: seq![i] }) =~= Seq::<
        Group,
    >::empty());
    assert(found.groups + Seq::<Group>::empty() =~= found.groups);
    broadcast use lemma_same_each_row;

}

broadcast proof fn lemma_same_each_row<T>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    g: spec_fn(int) -> Fate<Seq<T>>,
)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == g(k),
    ensures
        #[trigger] each_row(n, f) == #[trigger] each_row(n, g),
    decreases n,
{
    reveal_with_fuel(each_row, 2);
    if n > 0 {
        lemma_same_each_row((n - 1) as nat, f, g);
        assert(f(n - 1) == g(n - 1));
    }
}

/// The node gives [`made_tuples`].
#[verifier::spinoff_prover]
proof fn lemma_node_makes(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    made: Seq<AggregateOf>,
    max_groups: Option<nat>,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
    at: Scope,
    found: Groups,
)
    requires
        names.len() > 0,
        made.len() == 1,
        counts_rows(made[0]),
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(found),
        found.alone == Seq::<int>::empty(),
        wide(found.groups, names.len()),
    ensures
        nodes::group(e, rows, names, by, made, max_groups, past, on_empty, at) == Ok::<Table, Stop>(
            made_tuples(e, rows, names, found.groups, max_groups, past, at),
        ),
{
    let all = found.groups;
    let kept = kept_groups(e, all, max_groups, at);
    let may_lack = (max_groups matches Some(most) && most < all.len()) && past == Some(
        PastGroups::Partial,
    );
    let out = made_tuples(e, rows, names, all, max_groups, past, at);
    let step = group_taken(e, rows, names, by, made, at, kept, may_lack);
    lemma_node_taken(e, rows, names, by, made, max_groups, past, on_empty, at, found);
    assert(wide(kept, names.len())) by {
        assert forall|k: int| 0 <= k < kept.len() implies (#[trigger] kept[k]).values.len()
            == names.len() by {
            if let Some(most) = max_groups {
                if most < all.len() {
                    let order = picked(
                        e,
                        at.site.at(opentide_semantics::env::Crumb::Part(1)),
                        all.len(),
                    );
                    assert(is_order(order, all.len()));
                    assert(0 <= order[k] < all.len());
                    assert(kept[k] == all[order[k]]);
                }
            }
        }
    }
    assert forall|k: int| 0 <= k < kept.len() implies #[trigger] step(k) == Ok::<Table, Stop>(
        seq![out[k]],
    ) by {
        let g = kept[k];
        assert(g.values.len() == names.len());
        let read = read_rows(e, all, max_groups, past, at, k);
        lemma_counted_rows(e, made, rows, read, at.part(3).site, at.part(3).part(k as nat));
        assert(out[k] == counted_tuple(names, rows, g, read));
        assert(step(k)->Ok_0 =~= seq![out[k]]) by {
            reveal(counted_row);
        }
    }
    lemma_same_rows_given(kept.len(), step, out);
}

/// Past `max_groups` the engine keeps so many of the groups, and each may lack rows.
#[verifier::spinoff_prover]
proof fn lemma_some_groups(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    made: Seq<AggregateOf>,
    most: nat,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
    at: Scope,
)
    requires
        names.len() > 0,
        names.len() == by.terms.len(),
        by.missing == MissingKey::Same,
        by.list == ListKey::Whole,
        made.len() == 1,
        counts_rows(made[0]),
        nodes::group(e, rows, names, by, made, None, past, on_empty, at) matches Ok(full) && forall|
            k: int,
        |
            0 <= k < full.len() ==> (value_at((#[trigger] full[k]).row, tally()) matches Value::Int(
                n,
            ) && n > 0),
    ensures
        nodes::group(e, rows, names, by, made, Some(most), past, on_empty, at) is Ok,
        exists|pick: Seq<int>| #[trigger]
            some_of_them(
                nodes::group(e, rows, names, by, made, None, past, on_empty, at)->Ok_0,
                nodes::group(e, rows, names, by, made, Some(most), past, on_empty, at)->Ok_0,
                pick,
                most,
            ),
{
    hide(grouped_by);
    let full = nodes::group(e, rows, names, by, made, None, past, on_empty, at)->Ok_0;
    lemma_grouped_wide(by, rows, at.part(0), names, e, made, past, on_empty, at);
    let found = grouped_by(by, rows, at.part(0), rows.len())->Ok_0;
    let all = found.groups;
    lemma_node_makes(e, rows, names, by, made, None, past, on_empty, at, found);
    lemma_node_makes(e, rows, names, by, made, Some(most), past, on_empty, at, found);
    let out = made_tuples(e, rows, names, all, Some(most), past, at);
    assert(full == made_tuples(e, rows, names, all, None, past, at));
    assert(full.len() == all.len());
    if most < all.len() {
        let site = at.site.at(opentide_semantics::env::Crumb::Part(1));
        let order = picked(e, site, all.len());
        assert(is_order(order, all.len()));
        let kept = kept_groups(e, all, Some(most), at);
        let pick = order.take(most as int);
        assert(pick.no_duplicates());
        assert forall|k: int| 0 <= k < out.len() implies 0 <= #[trigger] pick[k] < full.len()
            && fewer_in(full[pick[k]].row, out[k].row) by {
            let j = order[k];
            assert(0 <= j < all.len());
            let g = all[j];
            assert(kept[k] == g);
            let read = read_rows(e, all, Some(most), past, at, k);
            assert(full[j] == counted_tuple(names, rows, g, g.rows));
            assert(out[k] == counted_tuple(names, rows, g, read));
            lemma_counted_row(names, g.values, g.rows.len() as int, read.len() as int);
            lemma_counted_row(names, g.values, read.len() as int, g.rows.len() as int);
            assert(g.rows.len() > 0);
            lemma_some_rows(e, at.part(2).part(k as nat).site, g.rows);
            assert(0 < read.len() <= g.rows.len());
        }
        assert(some_of_them(
            nodes::group(e, rows, names, by, made, None, past, on_empty, at)->Ok_0,
            nodes::group(e, rows, names, by, made, Some(most), past, on_empty, at)->Ok_0,
            pick,
            most,
        ));
    } else {
        let pick = Seq::new(all.len(), |k: int| k);
        assert(out =~= full);
        assert forall|k: int| 0 <= k < full.len() implies 0 <= #[trigger] pick[k] < full.len()
            && fewer_in(full[pick[k]].row, full[k].row) by {
            assert(value_at(full[k].row, tally()) is Int);
        }
        assert(some_of_them(
            nodes::group(e, rows, names, by, made, None, past, on_empty, at)->Ok_0,
            nodes::group(e, rows, names, by, made, Some(most), past, on_empty, at)->Ok_0,
            pick,
            most,
        ));
    }
}

/// Where the node gives rows, its rows were put together, none alone.
proof fn lemma_grouped_wide(
    by: KeyedBy,
    rows: Table,
    under: Scope,
    names: Seq<Text>,
    e: Env,
    made: Seq<AggregateOf>,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
    at: Scope,
)
    requires
        under == at.part(0),
        names.len() == by.terms.len(),
        by.missing == MissingKey::Same,
        by.list == ListKey::Whole,
        nodes::group(e, rows, names, by, made, None, past, on_empty, at) is Ok,
    ensures
        grouped_by(by, rows, under, rows.len()) matches Ok(found) && found.alone == Seq::<
            int,
        >::empty() && wide(found.groups, names.len()),
{
    hide(grouped_by);
    hide(nodes::aggregates);
    lemma_together(by, rows, under, rows.len());
    assert(grouped_by(by, rows, under, rows.len()) is Ok) by {
        reveal(nodes::group);
    }
    let found = grouped_by(by, rows, under, rows.len())->Ok_0;
    assert(found.alone =~= Seq::<int>::empty());
}

/// Some of the rows of a group are one at least.
pub(super) proof fn lemma_some_rows(e: Env, site: opentide_semantics::env::Site, rows: Seq<int>)
    requires
        rows.len() > 0,
    ensures
        0 < nodes::some_of(e, site, rows).len() <= rows.len(),
{
    let order = picked(e, site, rows.len() + 1);
    assert(is_order(order, (rows.len() + 1) as nat));
}

// ---- The meaning
/// Two values that are one string each have one key exactly when they are one value.
proof fn lemma_one_key(a: Value, b: Value)
    requires
        one_string(a),
        one_string(b),
    ensures
        (key(cast(a, Kind::Str, None, Fraction::Cut)) == key(
            cast(b, Kind::Str, None, Fraction::Cut),
        )) == same(a, b),
{
    assert(one(a) == a && one(b) == b);
}

/// The text of a key is one value with the field.
pub(super) proof fn lemma_text_same(a: Value)
    requires
        one_string(a),
    ensures
        same(with_ints(cast(a, Kind::Str, None, Fraction::Cut)), a),
{
    assert(one(a) == a);
}

/// Groups of the rows of a table by their keys, and what each row of an output counts of one.
pub open spec fn counted_by(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    pick: Seq<int>,
    most: nat,
    out: Seq<Record>,
    counts: Seq<int>,
) -> bool {
    &&& is_grouped(rows, text_keys(g, s, fields), groups)
    &&& forall|i: int| 0 <= i < groups.len() ==> (#[trigger] groups[i]).values.len() == fields.len()
    &&& pick.len() == out.len() && counts.len() == out.len()
    &&& pick.no_duplicates()
    &&& out.len() == if most < groups.len() {
        most
    } else {
        groups.len()
    }
    &&& forall|k: int|
        0 <= k < out.len() ==> 0 <= #[trigger] pick[k] < groups.len() && 0 < counts[k]
            <= groups[pick[k]].rows.len() && group_row(
            fields,
            groups[pick[k]].values,
            counts[k],
            out[k],
        )
    &&& most >= groups.len() ==> forall|k: int|
        0 <= k < out.len() ==> #[trigger] pick[k] == k && counts[k] == groups[k].rows.len()
}

/// No more groups than kinds of key that the events have.
pub(super) proof fn lemma_few_kinds(
    read: Events,
    fields: Seq<Text>,
    groups: Seq<Seq<int>>,
    kinds: Seq<Event>,
)
    requires
        forall|i: int|
            0 <= i < groups.len() ==> (#[trigger] groups[i]).len() > 0 && 0 <= groups[i][0]
                < read.len(),
        forall|i: int, j: int|
            0 <= i < j < groups.len() ==> !aggregates::same_keys(
                read[(#[trigger] groups[i])[0]],
                read[(#[trigger] groups[j])[0]],
                fields,
            ),
        aggregates::all_of_kinds(read, fields, kinds),
    ensures
        groups.len() <= kinds.len(),
{
    let kind_of = |i: int|
        choose|r: int|
            0 <= r < kinds.len() && aggregates::same_keys(
                read[groups[i][0]],
                #[trigger] kinds[r],
                fields,
            );
    let chosen = Seq::new(groups.len(), kind_of);
    assert forall|i: int| 0 <= i < groups.len() implies 0 <= #[trigger] chosen[i] < kinds.len()
        && aggregates::same_keys(read[groups[i][0]], kinds[chosen[i]], fields) by {
        assert(groups[i].len() > 0);
        assert(aggregates::of_a_kind(read[groups[i][0]], fields, kinds));
    }
    assert(chosen.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < chosen.len() && 0 <= j < chosen.len() && i != j implies chosen[i]
            != chosen[j] by {
            let (a, b) = if i < j {
                (i, j)
            } else {
                (j, i)
            };
            if chosen[a] == chosen[b] {
                let (x, y) = (read[groups[a][0]], read[groups[b][0]]);
                let kind = kinds[chosen[a]];
                assert(aggregates::same_keys(x, kind, fields));
                assert(aggregates::same_keys(y, kind, fields));
                assert(aggregates::same_keys(x, y, fields)) by {
                    assert forall|f: int| 0 <= f < fields.len() implies same(
                        x(#[trigger] fields[f]),
                        y(fields[f]),
                    ) by {
                        assert(same(x(fields[f]), kind(fields[f])));
                        assert(same(y(fields[f]), kind(fields[f])));
                    }
                }
            }
        }
    }
    chosen.unique_seq_to_set();
    let below = vstd::set_lib::set_int_range(0, kinds.len() as int);
    vstd::set_lib::lemma_int_range(0, kinds.len() as int);
    assert(chosen.to_set().subset_of(below)) by {
        assert forall|x: int| #[trigger] chosen.to_set().contains(x) implies below.contains(x) by {
            let i = choose|i: int| 0 <= i < chosen.len() && chosen[i] == x;
        }
    }
    vstd::set_lib::lemma_len_subset(chosen.to_set(), below);
}

/// Where each part is one event, the parts are the events.
pub(in crate::cql) proof fn lemma_parts(all: Events)
    ensures
        Seq::new(all.len(), |k: int| seq![all[k]]).flatten() == all,
    decreases all.len(),
{
    let parts = Seq::new(all.len(), |k: int| seq![all[k]]);
    if all.len() == 0 {
        assert(parts.flatten() =~= all) by {
            reveal_with_fuel(Seq::flatten, 1);
        }
    } else {
        let rest = all.drop_first();
        lemma_parts(rest);
        assert(parts.drop_first() =~= Seq::new(rest.len(), |k: int| seq![rest[k]]));
        assert(parts.flatten() =~= all) by {
            reveal_with_fuel(Seq::flatten, 2);
            assert(seq![all[0]] + rest =~= all);
        }
    }
}

/// The rows that each row of an output counts, as places in the input.
pub open spec fn taken_of(groups: Seq<Group>, pick: Seq<int>, counts: Seq<int>) -> Seq<Seq<int>> {
    Seq::new(pick.len(), |k: int| groups[pick[k]].rows.take(counts[k]))
}

/// The fields of the key of each row of an output.
pub open spec fn labels_of(fields: Seq<Text>, made: Events) -> Seq<Event> {
    Seq::new(
        made.len(),
        |k: int|
            |n: Text|
                if fields.contains(n) {
                    made[k](n)
                } else {
                    Value::Missing
                },
    )
}

/// The count of each row of an output, as the function gives it.
pub open spec fn tallies_of(made: Events) -> Seq<Event> {
    Seq::new(
        made.len(),
        |k: int|
            |n: Text|
                if n == aggregates::count_as() {
                    made[k](n)
                } else {
                    Value::Missing
                },
    )
}

/// The one key of a row: the texts of its fields.
pub open spec fn text_keys(g: Ground, s: Shape, fields: Seq<Text>) -> spec_fn(Record) -> Seq<
    Seq<Value>,
> {
    |r: Record| seq![key_values(g, s, fields, r)]
}

/// What the groups of the rows say of the events of those rows.
pub open spec fn keys_held(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
) -> bool {
    let read = events(g, s, rows);
    &&& read.len() == rows.len()
    &&& forall|i: int, f: int|
        0 <= i < rows.len() && 0 <= f < fields.len() ==> one_string(#[trigger] read[i](fields[f]))
            && key_values(g, s, fields, rows[i].row)[f] == cast(
            read[i](fields[f]),
            Kind::Str,
            None,
            Fraction::Cut,
        )
    &&& forall|i: int, j: int|
        0 <= i < rows.len() && 0 <= j < rows.len() ==> #[trigger] aggregates::same_keys(
            read[i],
            read[j],
            fields,
        ) == (as_keys(key_values(g, s, fields, rows[i].row)) == as_keys(
            key_values(g, s, fields, rows[j].row),
        ))
    &&& forall|i: int|
        0 <= i < groups.len() ==> {
            let first = (#[trigger] groups[i]).rows[0];
            &&& groups[i].rows.len() > 0
            &&& rises(groups[i].rows)
            &&& 0 <= first < rows.len()
            &&& groups[i].values == key_values(g, s, fields, rows[first].row)
        }
    &&& forall|i: int, m: int|
        0 <= i < groups.len() && 0 <= m < groups[i].rows.len() ==> {
            let at = #[trigger] groups[i].rows[m];
            &&& 0 <= at < rows.len()
            &&& as_keys(key_values(g, s, fields, rows[at].row)) == as_keys(groups[i].values)
        }
    &&& forall|i: int, j: int|
        0 <= i < groups.len() && 0 <= j < groups.len() && i != j ==> as_keys(
            (#[trigger] groups[i]).values,
        ) != as_keys((#[trigger] groups[j]).values)
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_keys_held(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
)
    requires
        can_group(fields),
        is_grouped(rows, text_keys(g, s, fields), groups),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
    ensures
        keys_held(g, s, fields, rows, groups),
{
    let read = events(g, s, rows);
    let keys = text_keys(g, s, fields);
    assert forall|i: int, f: int| 0 <= i < rows.len() && 0 <= f < fields.len() implies one_string(
        #[trigger] read[i](fields[f]),
    ) && key_values(g, s, fields, rows[i].row)[f] == cast(
        read[i](fields[f]),
        Kind::Str,
        None,
        Fraction::Cut,
    ) by {
        assert(fit(g, s, rows[i].row));
        assert(fields[f].len() > 0);
        lemma_field_settled(g, s.query, s.cols, rows[i].row, fields[f]);
    }
    assert forall|i: int, j: int|
        0 <= i < rows.len() && 0 <= j < rows.len() implies #[trigger] aggregates::same_keys(
        read[i],
        read[j],
        fields,
    ) == (as_keys(key_values(g, s, fields, rows[i].row)) == as_keys(
        key_values(g, s, fields, rows[j].row),
    )) by {
        let a = key_values(g, s, fields, rows[i].row);
        let b = key_values(g, s, fields, rows[j].row);
        assert forall|f: int| 0 <= f < fields.len() implies (#[trigger] as_keys(a)[f] == as_keys(
            b,
        )[f]) == same(read[i](fields[f]), read[j](fields[f])) by {
            assert(one_string(read[i](fields[f])) && one_string(read[j](fields[f])));
            lemma_one_key(read[i](fields[f]), read[j](fields[f]));
        }
        if aggregates::same_keys(read[i], read[j], fields) {
            assert(as_keys(a) =~= as_keys(b)) by {
                assert forall|f: int| 0 <= f < fields.len() implies #[trigger] as_keys(a)[f]
                    == as_keys(b)[f] by {
                    assert(same(read[i](fields[f]), read[j](fields[f])));
                }
            }
        }
        if as_keys(a) == as_keys(b) {
            assert forall|f: int| 0 <= f < fields.len() implies same(
                read[i](#[trigger] fields[f]),
                read[j](fields[f]),
            ) by {
                assert(as_keys(a)[f] == as_keys(b)[f]);
            }
        }
    }
    assert forall|i: int| 0 <= i < groups.len() implies {
        let first = (#[trigger] groups[i]).rows[0];
        &&& groups[i].rows.len() > 0
        &&& rises(groups[i].rows)
        &&& 0 <= first < rows.len()
        &&& groups[i].values == key_values(g, s, fields, rows[first].row)
    } by {
        let first = groups[i].rows[0];
        assert(groups[i].rows.len() > 0);
        assert(groups[i].rows.contains(first));
        assert(keys(rows[first].row).contains(groups[i].values));
    }
    assert forall|i: int, m: int| 0 <= i < groups.len() && 0 <= m < groups[i].rows.len() implies {
        let at = #[trigger] groups[i].rows[m];
        &&& 0 <= at < rows.len()
        &&& as_keys(key_values(g, s, fields, rows[at].row)) == as_keys(groups[i].values)
    } by {
        let at = groups[i].rows[m];
        assert(groups[i].rows.contains(at));
        assert(has_key(keys(rows[at].row), groups[i].values));
    }
    assert forall|i: int, j: int|
        0 <= i < groups.len() && 0 <= j < groups.len() && i != j implies as_keys(
        (#[trigger] groups[i]).values,
    ) != as_keys((#[trigger] groups[j]).values) by {
        if i < j {
        } else {
            assert(as_keys(groups[j].values) != as_keys(groups[i].values));
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_meant_grouping(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    pick: Seq<int>,
    counts: Seq<int>,
)
    requires
        keys_held(g, s, fields, rows, groups),
        pick.len() == counts.len(),
        pick.no_duplicates(),
        forall|k: int|
            0 <= k < pick.len() ==> 0 <= #[trigger] pick[k] < groups.len() && 0 < counts[k]
                <= groups[pick[k]].rows.len(),
    ensures
        aggregates::grouping(
            events(g, s, rows),
            aggregates::by_fields(fields),
            taken_of(groups, pick, counts),
        ),
{
    let read = events(g, s, rows);
    let taken = taken_of(groups, pick, counts);
    assert forall|k: int| 0 <= k < taken.len() implies (#[trigger] taken[k]).len() > 0
        && aggregates::places(taken[k], read.len()) by {
        let all = groups[pick[k]].rows;
        assert(0 <= pick[k] < groups.len());
        assert(rises(all));
        assert forall|m: int| 0 <= m < taken[k].len() implies 0 <= #[trigger] taken[k][m]
            < read.len() by {
            assert(taken[k][m] == all[m]);
        }
        assert forall|a: int, b: int| 0 <= a < b < taken[k].len() implies #[trigger] taken[k][a]
            < #[trigger] taken[k][b] by {
            assert(taken[k][a] == all[a] && taken[k][b] == all[b]);
        }
    }
    assert forall|k: int, m: int| 0 <= k < taken.len() && 0 <= m < taken[k].len() implies (
    aggregates::by_fields(fields))(read[#[trigger] taken[k][m]], read[taken[k][0]]) by {
        let j = pick[k];
        assert(0 <= pick[k] < groups.len());
        assert(taken[k][m] == groups[j].rows[m]);
        assert(taken[k][0] == groups[j].rows[0]);
        assert(aggregates::same_keys(read[taken[k][m]], read[taken[k][0]], fields));
    }
    assert forall|k: int, h: int| 0 <= k < h < taken.len() implies !(aggregates::by_fields(fields))(
        read[(#[trigger] taken[k])[0]],
        read[(#[trigger] taken[h])[0]],
    ) by {
        let (a, b) = (pick[k], pick[h]);
        assert(0 <= pick[k] < groups.len() && 0 <= pick[h] < groups.len());
        assert(a != b);
        assert(taken[k][0] == groups[a].rows[0]);
        assert(taken[h][0] == groups[b].rows[0]);
        assert(as_keys(groups[a].values) != as_keys(groups[b].values));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_meant_labels(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    pick: Seq<int>,
    counts: Seq<int>,
    out: Seq<Record>,
    made: Events,
)
    requires
        can_group(fields),
        keys_held(g, s, fields, rows, groups),
        pick.len() == out.len() && counts.len() == out.len() && made.len() == out.len(),
        forall|k: int|
            0 <= k < out.len() ==> 0 <= #[trigger] pick[k] < groups.len() && 0 < counts[k]
                <= groups[pick[k]].rows.len() && group_row(
                fields,
                groups[pick[k]].values,
                counts[k],
                out[k],
            ),
        forall|k: int, n: Text|
            #![trigger made[k](n)]
            0 <= k < out.len() && n.len() > 0 ==> made[k](n) == value_at(out[k], column_of(n)),
    ensures
        ({
            let taken = taken_of(groups, pick, counts);
            let labels = labels_of(fields, made);
            forall|k: int|
                0 <= k < taken.len() ==> aggregates::key_row(
                    #[trigger] labels[k],
                    events(g, s, rows)[taken[k][0]],
                    fields,
                )
        }),
{
    let read = events(g, s, rows);
    let taken = taken_of(groups, pick, counts);
    let labels = labels_of(fields, made);
    assert forall|k: int| 0 <= k < taken.len() implies aggregates::key_row(
        #[trigger] labels[k],
        read[taken[k][0]],
        fields,
    ) by {
        let j = pick[k];
        assert(0 <= pick[k] < groups.len());
        let first = groups[j].rows[0];
        assert(taken[k][0] == first);
        assert(group_row(fields, groups[j].values, counts[k], out[k]));
        assert forall|n: Text|
            if fields.contains(n) {
                same(#[trigger] labels[k](n), read[first](n))
            } else {
                !there(labels[k](n))
            } by {
            if fields.contains(n) {
                let f = fields.index_of(n);
                assert(fields[f] == n);
                assert(n.len() > 0);
                assert(made[k](n) == value_at(out[k], column_of(n)));
                assert(value_at(out[k], column_of(fields[f])) == with_ints(groups[j].values[f]));
                assert(one_string(read[first](fields[f])));
                lemma_text_same(read[first](n));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_meant_limit(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    pick: Seq<int>,
    counts: Seq<int>,
    most: nat,
)
    requires
        most >= 1,
        keys_held(g, s, fields, rows, groups),
        is_grouped(rows, text_keys(g, s, fields), groups),
        pick.len() == if most < groups.len() {
            most
        } else {
            groups.len()
        },
        counts.len() == pick.len(),
        most >= groups.len() ==> forall|k: int|
            0 <= k < pick.len() ==> #[trigger] pick[k] == k && counts[k] == groups[k].rows.len(),
    ensures
        if aggregates::fits(events(g, s, rows), fields, most) {
            aggregates::complete(events(g, s, rows), taken_of(groups, pick, counts))
        } else {
            0 < taken_of(groups, pick, counts).len() <= most
        },
{
    let read = events(g, s, rows);
    let taken = taken_of(groups, pick, counts);
    let keys = text_keys(g, s, fields);
    let firsts = Seq::new(groups.len(), |i: int| groups[i].rows);
    if aggregates::fits(read, fields, most) {
        let kinds = choose|kinds: Seq<Event>|
            kinds.len() <= most && #[trigger] aggregates::all_of_kinds(read, fields, kinds);
        assert forall|i: int| 0 <= i < firsts.len() implies (#[trigger] firsts[i]).len() > 0 && 0
            <= firsts[i][0] < read.len() by {
            assert(groups[i].rows.len() > 0);
        }
        assert forall|i: int, j: int| 0 <= i < j < firsts.len() implies !aggregates::same_keys(
            read[(#[trigger] firsts[i])[0]],
            read[(#[trigger] firsts[j])[0]],
            fields,
        ) by {
            assert(as_keys(groups[i].values) != as_keys(groups[j].values));
            assert(groups[i].rows.len() > 0 && groups[j].rows.len() > 0);
        }
        lemma_few_kinds(read, fields, firsts, kinds);
        assert(groups.len() <= most);
        assert forall|i: int| 0 <= i < read.len() implies #[trigger] aggregates::in_a_group(
            taken,
            i,
        ) by {
            let mine = key_values(g, s, fields, rows[i].row);
            assert(keys(rows[i].row)[0] == mine);
            assert(in_a_group(groups, keys(rows[i].row)[0]));
            let j = choose|j: int|
                0 <= j < groups.len() && as_keys((#[trigger] groups[j]).values) == as_keys(mine);
            assert(has_key(keys(rows[i].row), groups[j].values)) by {
                assert(as_keys(keys(rows[i].row)[0]) == as_keys(groups[j].values));
            }
            assert(groups[j].rows.contains(i));
            assert(pick[j] == j);
            assert(taken[j] =~= groups[j].rows);
        }
    } else {
        if read.len() == 0 {
            assert(aggregates::all_of_kinds(read, fields, Seq::empty()));
            assert(Seq::<Event>::empty().len() <= most);
        }
        assert(read.len() > 0);
        assert(keys(rows[0].row)[0] == key_values(g, s, fields, rows[0].row));
        assert(in_a_group(groups, keys(rows[0].row)[0]));
    }
}

/// The events of the rows of an output are what `groupBy()` with `count()` gives of the
/// events of the input.
#[verifier::spinoff_prover]
proof fn lemma_meant(
    g: Ground,
    s: Shape,
    t: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    pick: Seq<int>,
    most: nat,
    out: Seq<Record>,
    counts: Seq<int>,
)
    requires
        can_group(fields),
        most >= 1,
        counted_by(g, s, fields, rows, groups, pick, most, out, counts),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
        forall|k: int, n: Text|
            #![trigger row_event(g, t, out[k])(n)]
            0 <= k < out.len() && n.len() > 0 ==> row_event(g, t, out[k])(n) == value_at(
                out[k],
                column_of(n),
            ),
    ensures
        aggregates::group_by(
            rows_asked(g),
            events(g, s, rows),
            fields,
            counting(rows_asked(g)),
            most,
            out.map_values(|row: Record| row_event(g, t, row)),
        ),
{
    let q = rows_asked(g);
    let read = events(g, s, rows);
    let made = out.map_values(|row: Record| row_event(g, t, row));
    assert forall|k: int, n: Text|
        #![trigger made[k](n)]
        0 <= k < out.len() && n.len() > 0 implies made[k](n) == value_at(out[k], column_of(n)) by {
        assert(made[k](n) == row_event(g, t, out[k])(n));
    }
    lemma_keys_held(g, s, fields, rows, groups);
    lemma_meant_grouping(g, s, fields, rows, groups, pick, counts);
    lemma_meant_labels(g, s, fields, rows, groups, pick, counts, out, made);
    lemma_meant_limit(g, s, fields, rows, groups, pick, counts, most);
    let taken = taken_of(groups, pick, counts);
    let labels = labels_of(fields, made);
    assert(aggregates::grouped(read, fields, most, taken, labels));
    let inputs = taken.map_values(|some: Seq<int>| aggregates::at_places(read, some));
    let given = Seq::new(out.len(), |k: int| seq![tallies_of(made)[k]]);
    let parts = Seq::new(out.len(), |k: int| seq![made[k]]);
    assert(aggregates::group_rows(inputs, labels, counting(q), given, parts)) by {
        assert forall|k: int| 0 <= k < inputs.len() implies aggregates::gives(
            counting(q),
            inputs[k],
            #[trigger] given[k],
        ) && aggregates::labelled(labels[k], given[k], parts[k]) by {
            assert(0 <= pick[k] < groups.len());
            assert(inputs[k].len() == counts[k]);
            assert(made[k] == row_event(g, t, out[k]));
            assert(made[k](Seq::empty()) is Missing);
            lemma_meant_group(
                q,
                fields,
                groups[pick[k]].values,
                counts[k],
                out[k],
                made[k],
                inputs[k],
            );
            assert(labels[k] =~= (|n: Text|
                if fields.contains(n) {
                    made[k](n)
                } else {
                    Value::Missing
                }));
            assert(tallies_of(made)[k] =~= (|n: Text|
                if n == aggregates::count_as() {
                    made[k](n)
                } else {
                    Value::Missing
                }));
        }
    }
    assert(parts.flatten() == made) by {
        lemma_parts(made);
        assert(parts =~= Seq::new(made.len(), |k: int| seq![made[k]]));
    }
    assert(aggregates::per_group(inputs, labels, counting(q), made));
}

/// The row of one group is what the function gives for its events, under its key.
#[verifier::spinoff_prover]
proof fn lemma_meant_group(
    q: crate::cql::stages::Asked,
    fields: Seq<Text>,
    values: Seq<Value>,
    count: int,
    row: Record,
    made: Event,
    input: Events,
)
    requires
        can_group(fields),
        group_row(fields, values, count, row),
        input.len() == count,
        count > 0,
        made(Seq::empty()) is Missing,
        forall|n: Text| n.len() > 0 ==> #[trigger] made(n) == value_at(row, column_of(n)),
    ensures
        ({
            let label = |n: Text|
                if fields.contains(n) {
                    made(n)
                } else {
                    Value::Missing
                };
            let counted = |n: Text|
                if n == aggregates::count_as() {
                    made(n)
                } else {
                    Value::Missing
                };
            &&& counting(q)(input, seq![counted])
            &&& aggregates::labelled(label, seq![counted], seq![made])
        }),
{
    let label = |n: Text|
        if fields.contains(n) {
            made(n)
        } else {
            Value::Missing
        };
    let counted = |n: Text|
        if n == aggregates::count_as() {
            made(n)
        } else {
            Value::Missing
        };
    let name = aggregates::count_as();
    assert(name.len() > 0) by {
        reveal_strlit("_count");
    }
    let x = Value::Int(count);
    let given = seq![counted];
    assert(made(name) == x);
    assert(counted(name) == x);
    assert(aggregates::counted(q, input, None, false, x));
    assert(shows(counted, name, x));
    assert(given[0] == counted);
    assert(aggregates::gives_one(q, input, name, x, given));
    assert(aggregates::count(q, input, None, false, name, given));
    let two = seq![label, aggregates::filled(given)[0]];
    assert(two[0] == label && two[1] == counted);
    assert(aggregates::combined(two, made)) by {
        assert forall|n: Text| #[trigger] there(made(n)) implies exists|i: int|
            0 <= i < two.len() && made(n) == (#[trigger] two[i])(n) by {
            if n.len() == 0 {
                assert(n =~= Seq::<char>::empty());
            }
            assert(n.len() > 0);
            let c = column_of(n);
            lemma_columns_apart(n, name);
            if c == tally() {
                assert(two[1](n) == made(n));
            } else {
                assert(value_at(row, c) is Missing || exists|f: int|
                    0 <= f < fields.len() && c == column_of(#[trigger] fields[f]));
                let f = choose|f: int|
                    0 <= f < fields.len() && c == column_of(#[trigger] fields[f]);
                lemma_columns_apart(n, fields[f]);
                assert(fields.contains(n));
                assert(two[0](n) == made(n));
            }
        }
        assert forall|i: int, n: Text|
            0 <= i < two.len() && there(#[trigger] two[i](n)) implies same(made(n), two[i](n)) by {
            assert(two[i](n) == made(n));
        }
    }
}

// ---- The node
/// The node of a `group` with keys, one aggregate and a limit of groups, from the parts it
/// was made of.
pub open spec fn grouped_node(
    j: formal::Json,
    input: formal::Json,
    keys: formal::Json,
    counted: formal::Json,
    limit: formal::Json,
) -> bool {
    is_node(
        j,
        "group"@,
        seq![
            ("input"@, input),
            ("keys"@, keys),
            ("missing_key"@, MissingKey::Same.formal()),
            ("aggs"@, formal::Json::List(seq![counted])),
            ("max_groups"@, limit),
            ("past"@, PastGroups::Partial.formal()),
        ],
    )
}

/// The layout of the rows that the node gives.
pub open spec fn counted_layout(cols: Layout, fields: Seq<Text>) -> bool {
    &&& cols.elements == Map::<Text, Text>::empty()
    &&& cols.lists == Set::<Text>::empty()
    &&& cols.changed
    &&& cols.no_time
    &&& cols.numbers == Set::<Text>::empty().insert(tally())
    &&& forall|c: Text| #[trigger]
        cols.made.contains(c) <==> c == tally() || exists|f: int|
            0 <= f < fields.len() && c == column_of(#[trigger] fields[f])
}

/// A row of a group is one of the flow behind the node, and its event holds what stands in
/// the row.
proof fn lemma_fits(
    g: Ground,
    t: Shape,
    fields: Seq<Text>,
    values: Seq<Value>,
    count: int,
    row: Record,
)
    requires
        can_group(fields),
        counted_layout(t.cols, fields),
        group_row(fields, values, count, row),
        forall|f: int|
            0 <= f < fields.len() ==> #[trigger] values[f] is Str || values[f] is Missing,
    ensures
        sound(g, t.query, t.cols, row),
        forall|n: Text|
            n.len() > 0 ==> #[trigger] row_event(g, t, row)(n) == value_at(row, column_of(n)),
{
    let q = asked(g, t.query, t.cols, row);
    lemma_own_columns();
    let c = tally();
    lemma_columns_apart(aggregates::count_as(), aggregates::count_as());
    // Every column holds a text, a number or nothing.
    assert forall|name: Text|
        (#[trigger] value_at(row, name)) is Str || value_at(row, name) is Int || value_at(
            row,
            name,
        ) is Missing by {
        if !(value_at(row, name) is Missing) && name != c {
            let f = choose|f: int| 0 <= f < fields.len() && name == column_of(#[trigger] fields[f]);
            assert(values[f] is Str || values[f] is Missing);
        }
    }
    // No column is one of the module's own.
    assert forall|name: Text| own(name) implies #[trigger] value_at(row, name) is Missing by {
        if !(value_at(row, name) is Missing) && name != c {
            let f = choose|f: int| 0 <= f < fields.len() && name == column_of(#[trigger] fields[f]);
            lemma_columns_apart(fields[f], fields[f]);
        }
    }
    assert(own("$time"@) && own("$arrived"@));
    assert forall|name: Text| !own(name) implies flat(#[trigger] value_at(row, name)) by {}
    lemma_reads(g, t.query, t.cols, row, c);
    assert(crate::cql::held::laid_out(q)) by {
        assert forall|name: Text| #[trigger] q.cols.numbers.contains(name) implies (
        crate::cql::held::numeral(crate::cql::meaning::read(q, name)) || crate::cql::meaning::read(
            q,
            name,
        ) is Missing) && q.cols.made.contains(name) && !q.cols.lists.contains(name) by {
            assert(name == c);
        }
    }
    assert forall|name: Text| #[trigger] t.cols.numbers.contains(name) implies !own(name) by {
        assert(name == c);
    }
    assert forall|name: Text| !own(name) && !t.cols.lists.contains(name) implies one_string(
        #[trigger] value_at(row, name),
    ) by {}
    assert forall|n: Text| n.len() > 0 implies #[trigger] row_event(g, t, row)(n) == value_at(
        row,
        column_of(n),
    ) by {
        let d = column_of(n);
        lemma_columns_apart(n, n);
        assert forall|name: Text| !own(name) implies flat(#[trigger] value_at(row, name)) by {}
        lemma_reads(g, t.query, t.cols, row, d);
        assert(list_of(q, n) is None);
        assert(one(value_at(row, d)) == value_at(row, d));
        if !q.cols.made.contains(d) {
            assert(value_at(row, d) is Missing) by {
                if !(value_at(row, d) is Missing) {
                    assert(d == c || exists|f: int|
                        0 <= f < fields.len() && d == column_of(#[trigger] fields[f]));
                }
            }
        }
    }
}

/// A grouping by the texts of named fields that counts the rows is a flow of `groupBy()` with
/// its default function.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_grouped_flows(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    t: Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    counted: formal::Json,
    limit: formal::Json,
    most: u32,
    reading: Reading,
)
    requires
        grouped_node(j, input, each_pair(pairs), counted, limit),
        flows(input, names, s, may),
        can_group(fields),
        most >= 1,
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && worth_there(names, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        dressed(counted, aggregate_json(tally(), crate::form::Agg::Rows)),
        limit == most.formal() || exists|who: crate::form::From| #[trigger]
            crate::made::nodes::by_whom(most.formal(), who) == limit,
        t.query == s.query,
        counted_layout(t.cols, fields),
        t.by == super::super::ways::by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger]
            (t.also)(g, row) == !(value_at(row, tally()) is Missing),
        forall|q: crate::cql::stages::Asked, before: Events, after: Events|
            aggregates::group_by(q, before, fields, counting(q), most as nat, after)
                ==> #[trigger] (reading.gives)(q, before, after),
    ensures
        flows(j, names, t, behind(may, alone(reading))),
{
    let stage = alone(reading);
    let said = behind(may, stage);
    let last = |g: Ground, out: Table| sits(g, t, said, out);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(out) && last(ground(w), out)) by {
        let g = ground(w);
        lemma_node_gives(w, p, at, j, input, names, s, may, t, fields, pairs, counted, limit, most);
        let out = table(w, p, at)->Ok_0;
        let under = *p->Group_input;
        let rows = table(w, under, at.part(0))->Ok_0;
        let (chosen, pick, counts) = choose|chosen: Seq<Group>, pick: Seq<int>, counts: Seq<int>|
         #[trigger]
            node_gave(g, s, t, fields, rows, chosen, pick, most as nat, out, counts);
        lemma_sits(g, s, may, t, fields, rows, chosen, pick, most as nat, out, counts, reading);
    }
    assert(flows(j, names, t, said)) by {
        reveal(table_of);
    }
}

/// What the node gives of the rows of a flow: the groups of those rows, and rows that each
/// count one of them and are rows of the flow behind it.
pub open spec fn node_gave(
    g: Ground,
    s: Shape,
    t: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    pick: Seq<int>,
    most: nat,
    out: Table,
    counts: Seq<int>,
) -> bool {
    &&& counted_by(
        g,
        s,
        fields,
        rows,
        groups,
        pick,
        most,
        out.map_values(|one: Tuple| one.row),
        counts,
    )
    &&& forall|k: int|
        0 <= k < out.len() ==> fit(g, t, (#[trigger] out[k]).row) && forall|n: Text|
            n.len() > 0 ==> #[trigger] row_event(g, t, out[k].row)(n) == value_at(
                out[k].row,
                column_of(n),
            )
}

/// The row that the node writes for one group.
#[verifier::spinoff_prover]
proof fn lemma_group_facts(
    e: Env,
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    keyed: Seq<Text>,
    of: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    chosen: Seq<Group>,
    full: Table,
    i: int,
)
    requires
        can_group(fields),
        0 <= i < chosen.len(),
        keyed == Seq::new(fields.len(), |f: int| column_of(fields[f])),
        of.len() == 1,
        of[0].name == tally(),
        read.len() == 1,
        read[0] is None,
        only.len() == 1,
        only[0] is None,
        is_grouped(rows, text_keys(g, s, fields), chosen),
        is_row_where(e, rows, keyed, of, read, only, chosen[i], full[i]),
    ensures
        chosen[i].values.len() == fields.len(),
        group_row(fields, chosen[i].values, chosen[i].rows.len() as int, full[i].row),
        chosen[i].rows.len() > 0,
{
    reveal(is_row_where);
    let group = chosen[i];
    let ours = text_keys(g, s, fields);
    assert(group.rows.len() > 0);
    let at_first = group.rows[0];
    assert(group.rows.contains(at_first));
    assert(ours(rows[at_first].row).contains(group.values));
    assert(group.values == key_values(g, s, fields, rows[at_first].row));
    let answered = choose|answered: Seq<Value>|
        #![trigger answered.len()]
        answered.len() == of.len() && (forall|k: int|
            0 <= k < of.len() ==> crate::told::groups::is_said(
                e,
                of[k],
                rows,
                crate::told::groups::counted(rows, group.rows, only[k]),
                read[k],
                #[trigger] answered[k],
            )) && full[i].row == over(
            over(
                Seq::empty(),
                Seq::new(keyed.len(), |c: int| (keyed[c], with_ints(group.values[c]))),
            ),
            Seq::new(of.len(), |k: int| (of[k].name, answered[k])),
        );
    assert(crate::told::groups::is_said(
        e,
        of[0],
        rows,
        crate::told::groups::counted(rows, group.rows, only[0]),
        read[0],
        answered[0],
    ));
    assert(answered[0] == Value::Int(group.rows.len() as int));
    assert(Seq::new(of.len(), |k: int| (of[k].name, answered[k])) =~= seq![
        (tally(), Value::Int(group.rows.len() as int)),
    ]);
    lemma_group_row(fields, keyed, group.values, group.rows.len() as int, full[i].row);
}

/// The node reads the text of each field as its key.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_reads_keys(
    w: World,
    at: Scope,
    names: Names,
    s: Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    keyed: Seq<Text>,
    terms: Seq<means::Term>,
    rows: Table,
)
    requires
        has_plans(w, names),
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && worth_there(names, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        keyed.len() == pairs.len(),
        terms.len() == pairs.len(),
        forall|k: int|
            0 <= k < pairs.len() ==> #[trigger] keyed[k] == pairs[k].0@ && says_term(
                pairs[k].1.formal(),
                terms[k],
            ),
        forall|i: int| 0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row),
    ensures
        forall|here: Scope, k: int|
            crate::told::rows::within(here, at) && fit(ground(w), s, here.row) && 0 <= k
                < terms.len() ==> #[trigger] gives(
                w,
                terms[k],
                here,
                key_values(ground(w), s, fields, here.row)[k],
            ),
{
    assert forall|here: Scope, k: int|
        crate::told::rows::within(here, at) && fit(ground(w), s, here.row) && 0 <= k
            < terms.len() implies #[trigger] gives(
        w,
        terms[k],
        here,
        key_values(ground(w), s, fields, here.row)[k],
    ) by {
        assert(pairs[k].0@ == column_of(fields[k]));
        assert(keyed[k] == pairs[k].0@);
        assert(sound(ground(w), s.query, s.cols, here.row));
        assert(worth(
            w,
            pairs[k].1,
            here,
            text_said(fields[k])(asked(ground(w), s.query, s.cols, here.row)),
        ));
        assert(says_term(pairs[k].1.formal(), terms[k]));
    }
}

/// What the node makes without its limit of groups: a row for each group of the texts.
pub open spec fn whole_chosen(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    full: Table,
) -> bool {
    &&& full.len() == groups.len()
    &&& is_grouped(rows, text_keys(g, s, fields), groups)
    &&& forall|i: int|
        #![trigger groups[i]]
        0 <= i < groups.len() ==> groups[i].values.len() == fields.len() && group_row(
            fields,
            groups[i].values,
            groups[i].rows.len() as int,
            full[i].row,
        ) && groups[i].rows.len() > 0
}

/// The rows that the node writes, one for each group.
#[verifier::spinoff_prover]
proof fn lemma_every_group(
    e: Env,
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    keyed: Seq<Text>,
    of: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    chosen: Seq<Group>,
    full: Table,
)
    requires
        can_group(fields),
        keyed == Seq::new(fields.len(), |f: int| column_of(fields[f])),
        of.len() == 1,
        of[0].name == tally(),
        read.len() == 1,
        read[0] is None,
        only.len() == 1,
        only[0] is None,
        full.len() == chosen.len(),
        is_grouped(rows, text_keys(g, s, fields), chosen),
        forall|i: int|
            0 <= i < chosen.len() ==> is_row_where(
                e,
                rows,
                keyed,
                of,
                read,
                only,
                chosen[i],
                #[trigger] full[i],
            ),
    ensures
        whole_chosen(g, s, fields, rows, chosen, full),
{
    hide(group_row);
    hide(is_row_where);
    assert forall|i: int| #![trigger chosen[i]] 0 <= i < chosen.len() implies chosen[i].values.len()
        == fields.len() && group_row(
        fields,
        chosen[i].values,
        chosen[i].rows.len() as int,
        full[i].row,
    ) && chosen[i].rows.len() > 0 by {
        assert(is_row_where(e, rows, keyed, of, read, only, chosen[i], full[i]));
        lemma_group_facts(e, g, s, fields, rows, keyed, of, read, only, chosen, full, i);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_whole_chosen(
    w: World,
    whole: means::Plan,
    at: Scope,
    names: Names,
    s: Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    counted: formal::Json,
    rows: Table,
)
    requires
        has_plans(w, names),
        can_group(fields),
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && worth_there(names, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        dressed(counted, aggregate_json(tally(), crate::form::Agg::Rows)),
        whole matches means::Plan::Group {
            input: under,
            names: keyed,
            keys,
            aggs: of,
            max_groups,
            past,
            on_empty,
        } && table(w, *under, at.part(0)) == Ok::<Table, Stop>(rows) && keyed.len() == pairs.len()
            && keys.terms.len() == pairs.len() && (forall|k: int|
            0 <= k < pairs.len() ==> #[trigger] keyed[k] == pairs[k].0@ && says_term(
                pairs[k].1.formal(),
                keys.terms[k],
            )) && keys.missing == Some(means::Choice::Set(MissingKey::Same)) && keys.list
            == means::Choice::Set(ListKey::Whole) && of.len() == 1 && says_aggregate(counted, of[0])
            && max_groups is None,
        forall|i: int| 0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row),
    ensures
        table(w, whole, at) is Ok,
        exists|groups: Seq<Group>| #[trigger]
            whole_chosen(ground(w), s, fields, rows, groups, table(w, whole, at)->Ok_0),
{
    hide(group_row);
    hide(fit);
    hide(worth_there);
    hide(is_row_where);
    hide(key_values);
    let g = ground(w);
    if let means::Plan::Group {
        input: under,
        names: keyed,
        keys,
        aggs: of,
        max_groups,
        past,
        on_empty,
    } = whole {
        let values = |row: Record| key_values(g, s, fields, row);
        let read = Seq::new(1, |k: int| None::<spec_fn(Record) -> Value>);
        let only = Seq::new(1, |k: int| None::<spec_fn(Record) -> bool>);
        let good = |row: Record| fit(g, s, row);
        assert(keyed =~= Seq::new(fields.len(), |f: int| column_of(fields[f]))) by {
            assert forall|f: int| 0 <= f < fields.len() implies #[trigger] keyed[f] == column_of(
                fields[f],
            ) by {
                assert(pairs[f].0@ == column_of(fields[f]));
            }
        }
        lemma_reads_keys(w, at, names, s, fields, pairs, keyed, keys.terms, rows);
        let a = of[0];
        lemma_counting(counted, tally(), None, a);
        assert forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len() by {
            reveal(key_values);
        }
        assert(crate::told::groups::read_on(w, of, at, read, only, good));
        assert(forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row));
        lemma_group_on(w, whole, at, values, read, only, good);
        group_is(w, whole, at);
        let full = table(w, whole, at)->Ok_0;
        let chosen = choose|groups: Seq<Group>|
            #![trigger groups.len()]
            {
                &&& full.len() == groups.len()
                &&& is_grouped(rows, keys_by(w.env, keys, values), groups)
                &&& forall|i: int|
                    0 <= i < groups.len() ==> is_row_where(
                        w.env,
                        rows,
                        keyed,
                        of,
                        read,
                        only,
                        groups[i],
                        #[trigger] full[i],
                    )
            };
        // The keys of a row are one: the texts of its fields.
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] keys_by(w.env, keys, values)(
            rows[i].row,
        ) == seq![values(rows[i].row)] by {
            reveal(key_values);
            let mine = values(rows[i].row);
            assert forall|f: int| 0 <= f < mine.len() implies one(#[trigger] mine[f])
                == mine[f] by {}
            lemma_one_way(mine);
            assert(keys_in(MissingKey::Same, ListKey::Whole, mine) == seq![mine]);
        }
        let ours = |r: Record| seq![values(r)];
        assert(is_grouped(rows, ours, chosen)) by {
            lemma_same_keys(rows, keys_by(w.env, keys, values), ours, chosen);
        }
        assert(is_grouped(rows, text_keys(g, s, fields), chosen)) by {
            lemma_same_keys(rows, ours, text_keys(g, s, fields), chosen);
        }
        lemma_every_group(w.env, g, s, fields, rows, keyed, of, read, only, chosen, full);
        assert(whole_chosen(g, s, fields, rows, chosen, full));
    }
}

/// The limit of groups leaves some of those rows, with counts that may be lower.
#[verifier::spinoff_prover]
proof fn lemma_past_limit(
    w: World,
    p: means::Plan,
    whole: means::Plan,
    at: Scope,
    counted: formal::Json,
    rows: Table,
    most: nat,
)
    requires
        dressed(counted, aggregate_json(tally(), crate::form::Agg::Rows)),
        p matches means::Plan::Group {
            input: under,
            names: keyed,
            keys,
            aggs: of,
            max_groups,
            past,
            on_empty,
        } && whole == (means::Plan::Group {
            input: under,
            names: keyed,
            keys,
            aggs: of,
            max_groups: None,
            past,
            on_empty,
        }) && table(w, *under, at.part(0)) == Ok::<Table, Stop>(rows) && keyed.len() > 0
            && keyed.len() == keys.terms.len() && keys.missing == Some(
            means::Choice::Set(MissingKey::Same),
        ) && keys.list == means::Choice::Set(ListKey::Whole) && of.len() == 1 && says_aggregate(
            counted,
            of[0],
        ) && max_groups is Some && opentide_semantics::env::taken_if(w.env, max_groups) == Some(
            most,
        ) && past == Some(means::Choice::Set(PastGroups::Partial)),
        table(w, whole, at) matches Ok(full) && forall|i: int|
            0 <= i < full.len() ==> (value_at((#[trigger] full[i]).row, tally()) matches Value::Int(
                n,
            ) && n > 0),
    ensures
        table(w, p, at) is Ok,
        exists|pick: Seq<int>| #[trigger]
            some_of_them(table(w, whole, at)->Ok_0, table(w, p, at)->Ok_0, pick, most),
{
    if let means::Plan::Group {
        input: under,
        names: keyed,
        keys,
        aggs: of,
        max_groups,
        past,
        on_empty,
    } = p {
        group_is(w, p, at);
        group_is(w, whole, at);
        let full = table(w, whole, at)->Ok_0;
        let a = of[0];
        lemma_counting(counted, tally(), None, a);
        let by = opentide_semantics::meaning::keyed(w, keys);
        let made = opentide_semantics::meaning::aggs(w, of);
        assert(by.terms.len() == keys.terms.len() && by.missing == MissingKey::Same && by.list
            == ListKey::Whole) by {
            reveal(opentide_semantics::meaning::keyed);
            reveal(opentide_semantics::meaning::reads);
            reveal(opentide_semantics::meaning::missing_key);
        }
        assert(made.len() == 1 && counts_rows(made[0])) by {
            reveal(opentide_semantics::meaning::aggs);
            reveal(opentide_semantics::meaning::agg);
            reveal(opentide_semantics::meaning::says);
            assert(made[0] == opentide_semantics::meaning::agg(w, a));
        }
        assert(opentide_semantics::env::taken_if(w.env, past) == Some(PastGroups::Partial));
        let node_at = at.part(9);
        let nobody = opentide_semantics::env::taken_if(w.env, on_empty);
        assert(full == nodes::group(
            w.env,
            rows,
            keyed,
            by,
            made,
            None,
            Some(PastGroups::Partial),
            nobody,
            node_at,
        )->Ok_0);
        lemma_some_groups(
            w.env,
            rows,
            keyed,
            by,
            made,
            most,
            Some(PastGroups::Partial),
            nobody,
            node_at,
        );
        let out = table(w, p, at)->Ok_0;
    }
}

/// What the node gives of the rows of a flow, before it is said of the output: a row for each
/// group, and, past the limit, some of those rows with counts that may be lower.
pub open spec fn whole_gave(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    full: Table,
    pick: Seq<int>,
    most: nat,
    out: Table,
) -> bool {
    &&& full.len() == groups.len()
    &&& is_grouped(rows, text_keys(g, s, fields), groups)
    &&& forall|i: int|
        #![trigger groups[i]]
        0 <= i < groups.len() ==> groups[i].values.len() == fields.len() && group_row(
            fields,
            groups[i].values,
            groups[i].rows.len() as int,
            full[i].row,
        ) && groups[i].rows.len() > 0
    &&& some_of_them(full, out, pick, most)
}

#[verifier::spinoff_prover]
proof fn lemma_whole_node(
    w: World,
    p: means::Plan,
    at: Scope,
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    counted: formal::Json,
    limit: formal::Json,
    most: u32,
)
    requires
        has_plans(w, names),
        says_plan(j, p),
        grouped_node(j, input, each_pair(pairs), counted, limit),
        flows(input, names, s, may),
        can_group(fields),
        most >= 1,
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && worth_there(names, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        dressed(counted, aggregate_json(tally(), crate::form::Agg::Rows)),
        limit == most.formal() || exists|who: crate::form::From| #[trigger]
            crate::made::nodes::by_whom(most.formal(), who) == limit,
    ensures
        p is Group,
        table(w, *p->Group_input, at.part(0)) matches Ok(rows) && sits(ground(w), s, may, rows),
        table(w, p, at) matches Ok(out) && exists|groups: Seq<Group>, full: Table, pick: Seq<int>|
         #[trigger]
            whole_gave(
                ground(w),
                s,
                fields,
                table(w, *p->Group_input, at.part(0))->Ok_0,
                groups,
                full,
                pick,
                most as nat,
                out,
            ),
{
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    let g = ground(w);
    lemma_read_node(j, input, pairs, counted, limit, p);
    if let means::Plan::Group {
        input: under,
        names: keyed,
        keys,
        aggs: of,
        max_groups,
        past,
        on_empty,
    } = p {
        lemma_table_of(w, input, *under, at.part(0), names, first);
        let rows = table(w, *under, at.part(0))->Ok_0;
        assert(sits(g, s, may, rows));
        assert forall|i: int| 0 <= i < rows.len() implies fit(g, s, (#[trigger] rows[i]).row) by {}
        // The node without its limit of groups.
        let whole = means::Plan::Group {
            input: under,
            names: keyed,
            keys,
            aggs: of,
            max_groups: None,
            past,
            on_empty,
        };
        lemma_whole_chosen(w, whole, at, names, s, fields, pairs, counted, rows);
        let full = table(w, whole, at)->Ok_0;
        let chosen = choose|groups: Seq<Group>| #[trigger]
            whole_chosen(g, s, fields, rows, groups, full);
        lemma_count(most, max_groups->Some_0);
        if limit != most.formal() {
            let who = choose|who: crate::form::From| #[trigger]
                crate::made::nodes::by_whom(most.formal(), who) == limit;
            assert(crate::made::nodes::by_whom(most.formal(), who) == limit);
        }
        assert(opentide_semantics::form::count(limit) == max_groups);
        assert(max_groups == Some(means::Choice::Set(most as nat)));
        assert(opentide_semantics::env::taken_if(w.env, max_groups) == Some(most as nat));
        assert forall|i: int| 0 <= i < full.len() implies (value_at(
            (#[trigger] full[i]).row,
            tally(),
        ) matches Value::Int(n) && n > 0) by {
            assert(chosen[i].rows.len() > 0);
        }
        lemma_past_limit(w, p, whole, at, counted, rows, most as nat);
        let out = table(w, p, at)->Ok_0;
        let pick = choose|pick: Seq<int>| #[trigger] some_of_them(full, out, pick, most as nat);
        assert(whole_gave(g, s, fields, rows, chosen, full, pick, most as nat, out));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_node_gives(
    w: World,
    p: means::Plan,
    at: Scope,
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    t: Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    counted: formal::Json,
    limit: formal::Json,
    most: u32,
)
    requires
        has_plans(w, names),
        says_plan(j, p),
        grouped_node(j, input, each_pair(pairs), counted, limit),
        flows(input, names, s, may),
        can_group(fields),
        most >= 1,
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && worth_there(names, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        dressed(counted, aggregate_json(tally(), crate::form::Agg::Rows)),
        limit == most.formal() || exists|who: crate::form::From| #[trigger]
            crate::made::nodes::by_whom(most.formal(), who) == limit,
        t.query == s.query,
        counted_layout(t.cols, fields),
        forall|g: Ground, row: Record| #[trigger]
            (t.also)(g, row) == !(value_at(row, tally()) is Missing),
    ensures
        p is Group,
        table(w, *p->Group_input, at.part(0)) matches Ok(rows) && sits(ground(w), s, may, rows),
        table(w, p, at) matches Ok(out) && exists|
            groups: Seq<Group>,
            pick: Seq<int>,
            counts: Seq<int>,
        | #[trigger]
            node_gave(
                ground(w),
                s,
                t,
                fields,
                table(w, *p->Group_input, at.part(0))->Ok_0,
                groups,
                pick,
                most as nat,
                out,
                counts,
            ),
{
    lemma_whole_node(w, p, at, j, input, names, s, may, fields, pairs, counted, limit, most);
    let g = ground(w);
    let out = table(w, p, at)->Ok_0;
    let rows = table(w, *p->Group_input, at.part(0))->Ok_0;
    let (chosen, full, pick) = choose|chosen: Seq<Group>, full: Table, pick: Seq<int>| #[trigger]
        whole_gave(g, s, fields, rows, chosen, full, pick, most as nat, out);
    let counts = Seq::new(out.len(), |k: int| value_at(out[k].row, tally())->Int_0);
    let written = out.map_values(|one: opentide_semantics::env::Tuple| one.row);
    assert forall|k: int| 0 <= k < out.len() implies 0 <= #[trigger] pick[k] < chosen.len() && 0
        < counts[k] <= chosen[pick[k]].rows.len() && group_row(
        fields,
        chosen[pick[k]].values,
        counts[k],
        out[k].row,
    ) by {
        let i = pick[k];
        let group = chosen[i];
        assert(fewer_in(full[i].row, out[k].row));
        assert(group_row(fields, group.values, group.rows.len() as int, full[i].row));
        assert(group_row(fields, group.values, counts[k], out[k].row)) by {
            assert forall|f: int| 0 <= f < fields.len() implies value_at(
                out[k].row,
                column_of(#[trigger] fields[f]),
            ) == with_ints(group.values[f]) by {
                lemma_columns_apart(fields[f], aggregates::count_as());
                assert(column_of(fields[f]) != tally());
            }
            assert forall|c: Text| #[trigger]
                value_at(out[k].row, c) is Missing || c == tally() || exists|f: int|
                    0 <= f < fields.len() && c == column_of(#[trigger] fields[f]) by {
                if c != tally() {
                    assert(value_at(out[k].row, c) == value_at(full[i].row, c));
                }
            }
        }
    }
    assert forall|k: int| 0 <= k < out.len() implies fit(g, t, (#[trigger] out[k]).row) && forall|
        n: Text,
    |
        n.len() > 0 ==> #[trigger] row_event(g, t, out[k].row)(n) == value_at(
            out[k].row,
            column_of(n),
        ) by {
        let i = pick[k];
        assert(0 <= pick[k] < chosen.len());
        lemma_fits(g, t, fields, chosen[i].values, counts[k], out[k].row);
        assert((t.also)(g, out[k].row));
    }
    assert(counted_by(g, s, fields, rows, chosen, pick, most as nat, written, counts)) by {
        assert forall|k: int| 0 <= k < written.len() implies 0 <= #[trigger] pick[k] < chosen.len()
            && 0 < counts[k] <= chosen[pick[k]].rows.len() && group_row(
            fields,
            chosen[pick[k]].values,
            counts[k],
            written[k],
        ) by {
            assert(written[k] == out[k].row);
        }
        if most as nat >= chosen.len() {
            assert forall|k: int| 0 <= k < written.len() implies #[trigger] pick[k] == k
                && counts[k] == chosen[k].rows.len() by {
                assert(out == full);
                assert(group_row(
                    fields,
                    chosen[k].values,
                    chosen[k].rows.len() as int,
                    full[k].row,
                ));
            }
        }
    }
    assert(node_gave(g, s, t, fields, rows, chosen, pick, most as nat, out, counts));
}

/// The rows that the node gives, in any order they may stand in, are what the stage gives.
#[verifier::spinoff_prover]
proof fn lemma_sits(
    g: Ground,
    s: Shape,
    may: May,
    t: Shape,
    fields: Seq<Text>,
    rows: Table,
    chosen: Seq<Group>,
    pick: Seq<int>,
    most: nat,
    out: Table,
    counts: Seq<int>,
    reading: Reading,
)
    requires
        can_group(fields),
        most >= 1,
        sits(g, s, may, rows),
        node_gave(g, s, t, fields, rows, chosen, pick, most, out, counts),
        t.by == super::super::ways::by_keys(Seq::empty(), false),
        forall|q: crate::cql::stages::Asked, before: Events, after: Events|
            aggregates::group_by(q, before, fields, counting(q), most, after) ==> #[trigger] (
            reading.gives)(q, before, after),
    ensures
        sits(g, t, behind(may, alone(reading)), out),
{
    let stage = alone(reading);
    let said = behind(may, stage);
    let written = out.map_values(|one: Tuple| one.row);
    assert forall|i: int| 0 <= i < rows.len() implies fit(g, s, (#[trigger] rows[i]).row) by {}
    // What the stages so far gave, in an order the rows may stand in.
    let order = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
    let before = arranged(events(g, s, rows), order);
    assert(may(g, before));
    let all = events(g, s, rows);
    assert(in_any_order(all, all)) by {
        let same_order = Seq::new(all.len(), |i: int| i);
        assert(is_order(same_order, all.len()));
        assert(all =~= same_order.map_values(|i: int| all[i]));
    }
    lemma_read_of_arranged(all, order, all);
    assert forall|o: Seq<int>| #[trigger] in_turn(g, t.by, out, o) implies said(
        g,
        arranged(events(g, t, out), o),
    ) by {
        let turned = o.map_values(|k: int| written[k]);
        let turned_pick = o.map_values(|k: int| pick[k]);
        let turned_counts = o.map_values(|k: int| counts[k]);
        assert(is_order(o, out.len()));
        if most >= chosen.len() {
            lemma_turned_whole(g, s, t, fields, rows, chosen, pick, most, written, counts, o);
        } else {
            assert(counted_by(g, s, fields, rows, chosen, turned_pick, most, turned, turned_counts))
                by {
                assert(turned_pick.no_duplicates()) by {
                    assert forall|x: int, y: int|
                        0 <= x < turned_pick.len() && 0 <= y < turned_pick.len() && x
                            != y implies turned_pick[x] != turned_pick[y] by {
                        assert(o[x] != o[y]);
                    }
                }
                assert forall|k: int| 0 <= k < turned.len() implies 0 <= #[trigger] turned_pick[k]
                    < chosen.len() && 0 < turned_counts[k] <= chosen[turned_pick[k]].rows.len()
                    && group_row(
                    fields,
                    chosen[turned_pick[k]].values,
                    turned_counts[k],
                    turned[k],
                ) by {
                    assert(0 <= o[k] < out.len());
                    assert(written[o[k]] == out[o[k]].row);
                }
            }
            assert forall|k: int, n: Text|
                #![trigger row_event(g, t, turned[k])(n)]
                0 <= k < turned.len() && n.len() > 0 implies row_event(g, t, turned[k])(n)
                == value_at(turned[k], column_of(n)) by {
                assert(0 <= o[k] < out.len());
                assert(turned[k] == out[o[k]].row);
            }
            lemma_meant(g, s, t, fields, rows, chosen, turned_pick, most, turned, turned_counts);
        }
        let gave = turned.map_values(|row: Record| row_event(g, t, row));
        assert(aggregates::group_by(
            rows_asked(g),
            all,
            fields,
            counting(rows_asked(g)),
            most,
            gave,
        ));
        assert((reading.gives)(rows_asked(g), all, gave));
        assert(in_any_order(before, all));
        assert(stage(g, before, gave));
        let after = arranged(events(g, t, out), o);
        assert(all_alike(gave, after)) by {
            assert forall|k: int| 0 <= k < gave.len() implies alike(
                #[trigger] gave[k],
                #[trigger] after[k],
            ) by {
                assert(0 <= o[k] < out.len());
                assert(turned[k] == out[o[k]].row);
                assert(after[k] == events(g, t, out)[o[k]]);
            }
        }
        assert(may(g, before) && stage(g, before, gave));
    }
    assert(sits(g, t, said, out)) by {
        let same_order = Seq::new(out.len(), |i: int| i);
        assert(in_turn(g, t.by, out, same_order));
        assert forall|i: int| 0 <= i < out.len() implies fit(g, t, (#[trigger] out[i]).row) by {}
    }
}

/// Where every group is kept, the rows in another order are the groups in that order.
proof fn lemma_turned_whole(
    g: Ground,
    s: Shape,
    t: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    pick: Seq<int>,
    most: nat,
    out: Seq<Record>,
    counts: Seq<int>,
    o: Seq<int>,
)
    requires
        can_group(fields),
        most >= 1,
        counted_by(g, s, fields, rows, groups, pick, most, out, counts),
        most >= groups.len(),
        is_order(o, out.len()),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
        forall|k: int, n: Text|
            #![trigger row_event(g, t, out[k])(n)]
            0 <= k < out.len() && n.len() > 0 ==> row_event(g, t, out[k])(n) == value_at(
                out[k],
                column_of(n),
            ),
    ensures
        aggregates::group_by(
            rows_asked(g),
            events(g, s, rows),
            fields,
            counting(rows_asked(g)),
            most,
            o.map_values(|k: int| out[k]).map_values(|row: Record| row_event(g, t, row)),
        ),
{
    let turned = o.map_values(|k: int| out[k]);
    let turned_counts = o.map_values(|k: int| counts[k]);
    let keys = text_keys(g, s, fields);
    let regrouped = o.map_values(|k: int| groups[k]);
    let same_places = Seq::new(out.len(), |k: int| k);
    assert(out.len() == groups.len());
    assert forall|k: int| 0 <= k < o.len() implies 0 <= #[trigger] o[k] < groups.len() && pick[o[k]]
        == o[k] by {
        assert(pick[o[k]] == o[k]);
    }
    assert(is_grouped(rows, keys, regrouped)) by {
        lemma_regrouped(rows, keys, groups, o);
    }
    assert(counted_by(g, s, fields, rows, regrouped, same_places, most, turned, turned_counts)) by {
        assert forall|i: int| 0 <= i < regrouped.len() implies (
        #[trigger] regrouped[i]).values.len() == fields.len() by {
            assert(0 <= o[i] < groups.len());
        }
        assert forall|k: int| 0 <= k < turned.len() implies 0 <= #[trigger] same_places[k]
            < regrouped.len() && 0 < turned_counts[k] <= regrouped[same_places[k]].rows.len()
            && group_row(fields, regrouped[same_places[k]].values, turned_counts[k], turned[k]) by {
            assert(0 <= o[k] < groups.len());
            assert(pick[o[k]] == o[k]);
        }
        assert forall|k: int| 0 <= k < turned.len() implies #[trigger] same_places[k] == k
            && turned_counts[k] == regrouped[k].rows.len() by {
            assert(0 <= o[k] < groups.len());
            assert(pick[o[k]] == o[k]);
        }
    }
    assert forall|k: int, n: Text|
        #![trigger row_event(g, t, turned[k])(n)]
        0 <= k < turned.len() && n.len() > 0 implies row_event(g, t, turned[k])(n) == value_at(
        turned[k],
        column_of(n),
    ) by {
        assert(0 <= o[k] < out.len());
        assert(turned[k] == out[o[k]]);
    }
    lemma_meant(g, s, t, fields, rows, regrouped, same_places, most, turned, turned_counts);
}

/// Groups in another order are the groups still.
pub(super) proof fn lemma_regrouped(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    o: Seq<int>,
)
    requires
        is_grouped(rows, keys, groups),
        is_order(o, groups.len()),
    ensures
        is_grouped(rows, keys, o.map_values(|k: int| groups[k])),
{
    let turned = o.map_values(|k: int| groups[k]);
    assert forall|a: int| 0 <= a < turned.len() implies (#[trigger] turned[a]).rows.len() > 0
        && rises(turned[a].rows) by {
        assert(turned[a] == groups[o[a]]);
    }
    assert forall|a: int, b: int| 0 <= a < b < turned.len() implies as_keys(
        (#[trigger] turned[a]).values,
    ) != as_keys((#[trigger] turned[b]).values) by {
        assert(o[a] != o[b]);
        let (x, y) = (o[a], o[b]);
        assert(turned[a] == groups[x] && turned[b] == groups[y]);
        if x < y {
        } else {
            assert(as_keys(groups[y].values) != as_keys(groups[x].values));
        }
    }
    assert forall|a: int, i: int| 0 <= a < turned.len() implies (#[trigger] turned[a].rows.contains(
        i,
    ) <==> 0 <= i < rows.len() && has_key(keys(rows[i].row), turned[a].values)) by {
        assert(turned[a] == groups[o[a]]);
        assert(groups[o[a]].rows.contains(i) <==> 0 <= i < rows.len() && has_key(
            keys(rows[i].row),
            groups[o[a]].values,
        ));
    }
    assert forall|i: int, k: int|
        0 <= i < rows.len() && 0 <= k < keys(rows[i].row).len() implies in_a_group(
        turned,
        #[trigger] keys(rows[i].row)[k],
    ) by {
        let mine = keys(rows[i].row)[k];
        assert(in_a_group(groups, mine));
        let j = choose|j: int|
            0 <= j < groups.len() && as_keys((#[trigger] groups[j]).values) == as_keys(mine);
        lemma_order_hits(o, groups.len());
        assert(o.contains(j));
        let a = choose|a: int| 0 <= a < o.len() && o[a] == j;
        assert(turned[a] == groups[j]);
    }
    assert forall|a: int| 0 <= a < turned.len() implies keys(
        rows[(#[trigger] turned[a]).rows[0]].row,
    ).contains(turned[a].values) by {
        assert(turned[a] == groups[o[a]]);
    }
}

/// Keys that are the same on every row of a table group it the same way.
pub(super) proof fn lemma_same_keys(
    rows: Table,
    a: spec_fn(Record) -> Seq<Seq<Value>>,
    b: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
)
    requires
        is_grouped(rows, a, groups),
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] a(rows[i].row) == b(rows[i].row),
    ensures
        is_grouped(rows, b, groups),
{
    assert forall|g: int, i: int| 0 <= g < groups.len() implies (#[trigger] groups[g].rows.contains(
        i,
    ) <==> 0 <= i < rows.len() && has_key(b(rows[i].row), groups[g].values)) by {
        if 0 <= i < rows.len() {
            assert(a(rows[i].row) == b(rows[i].row));
        }
    }
    assert forall|i: int, k: int|
        0 <= i < rows.len() && 0 <= k < b(rows[i].row).len() implies in_a_group(
        groups,
        #[trigger] b(rows[i].row)[k],
    ) by {
        assert(a(rows[i].row) == b(rows[i].row));
        assert(in_a_group(groups, a(rows[i].row)[k]));
    }
    assert forall|g: int| 0 <= g < groups.len() implies b(
        rows[(#[trigger] groups[g]).rows[0]].row,
    ).contains(groups[g].values) by {
        let first = groups[g].rows[0];
        assert(groups[g].rows.len() > 0);
        assert(groups[g].rows.contains(first));
        assert(a(rows[first].row) == b(rows[first].row));
    }
}

/// What the node is read as.
proof fn lemma_read_node(
    j: formal::Json,
    input: formal::Json,
    pairs: Seq<(String, Term)>,
    counted: formal::Json,
    limit: formal::Json,
    p: means::Plan,
)
    requires
        grouped_node(j, input, each_pair(pairs), counted, limit),
        says_plan(j, p),
    ensures
        p matches means::Plan::Group {
            input: under,
            names,
            keys,
            aggs: of,
            max_groups,
            past,
            on_empty,
        } && says_plan(input, *under) && names.len() == pairs.len() && keys.terms.len()
            == pairs.len() && (forall|k: int|
            0 <= k < pairs.len() ==> #[trigger] names[k] == pairs[k].0@ && says_term(
                pairs[k].1.formal(),
                keys.terms[k],
            )) && keys.missing == Some(means::Choice::Set(MissingKey::Same)) && keys.list
            == means::Choice::Set(ListKey::Whole) && of.len() == 1 && says_aggregate(counted, of[0])
            && (forall|c: means::Choice<nat>| #[trigger]
            opentide_semantics::form::count(limit) == Some(c) ==> max_groups == Some(c)) && (
        max_groups is Some ==> opentide_semantics::form::count(limit) == max_groups)
            && max_groups is Some && past == Some(means::Choice::Set(PastGroups::Partial)),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("aggs");
    reveal_strlit("max_groups");
    reveal_strlit("past");
    reveal_strlit("on_empty");
    let members = seq![
        ("input"@, input),
        ("keys"@, each_pair(pairs)),
        ("missing_key"@, MissingKey::Same.formal()),
        ("aggs"@, formal::Json::List(seq![counted])),
        ("max_groups"@, limit),
        ("past"@, PastGroups::Partial.formal()),
    ];
    lemma_node(j, "group"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "keys"@ && members[2].0 == "missing_key"@
        && members[3].0 == "aggs"@ && members[4].0 == "max_groups"@ && members[5].0 == "past"@);
    assert(get(j, "input"@) == Some(input));
    assert(get(j, "keys"@) == Some(each_pair(pairs)));
    assert(get(j, "missing_key"@) == Some(MissingKey::Same.formal()));
    assert(get(j, "aggs"@) == Some(formal::Json::List(seq![counted])));
    assert(get(j, "max_groups"@) == Some(limit));
    assert(get(j, "past"@) == Some(PastGroups::Partial.formal()));
    assert(get(j, "list_key"@) is None);
    lemma_group_says(j, p);
    if let means::Plan::Group { names, keys, aggs: of, past, .. } = p {
        let zipped = names.zip_with(keys.terms);
        let written = each_pair(pairs)->List_0;
        assert(written.len() == pairs.len());
        assert(zipped.len() == pairs.len());
        assert forall|k: int| 0 <= k < pairs.len() implies #[trigger] names[k] == pairs[k].0@
            && says_term(pairs[k].1.formal(), keys.terms[k]) by {
            assert(written[k] == crate::made::pair(pairs[k]));
            assert(zipped[k] == (names[k], keys.terms[k]));
        }
        assert(says_aggregate(seq![counted][0], of[0]));
        if let Some(c) = keys.missing {
            lemma_set(MissingKey::Same, c);
        }
        if let Some(c) = past {
            lemma_set(PastGroups::Partial, c);
        }
    }
}

} // verus!
