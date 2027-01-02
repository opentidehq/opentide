//! What a `group` gives: a row for each different key among its input's rows, and
//! what its aggregates say of the rows that have it.
//!
//! What is proved: a row is in the group of each of its keys and in no other, every
//! group has a row, and no two have one key; the row of a group has its key and its
//! aggregates; a `keep` with a `per` gives the first rows of each group.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{AggregateOf, aggregate, aggregated, items_of, own_scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Site, Table, behind, both, each, is_order, picked, shuffled, taken_if,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{group_is, keep_is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{present, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, Group, Groups, KeyedBy, Placed, RowKey, Says, as_keys, as_ordered, choices, different_keys,
    grouped_by, in_picked_order, joined_by, lacks, ordered, passing, place_of, places, product,
    read_all, row_keys, those, times_in, with_ints, with_row,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{keyed, ordering};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, one, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{ListKey, MissingKey, OnEmpty, PastGroups};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::rows::within;
#[cfg(verus_keep_ghost)]
use super::*;

pub mod each;
#[cfg(verus_keep_ghost)]
pub mod ended;
pub mod one;

verus! {

// ---- Keys
/// The keys of a row whose key terms have these values, each once: one of each
/// list's elements where `list` says so, and none that lacks a value where
/// `missing` says that such a row goes.
pub open spec fn keys_in(missing: MissingKey, list: ListKey, values: Seq<Value>) -> Seq<
    Seq<Value>,
> {
    let found = different_keys(product(values.map_values(|v: Value| choices(v, list))));
    if missing is Drop {
        found.filter(|k: Seq<Value>| !lacks(k))
    } else {
        found
    }
}

/// Whether one of some keys is this one.
pub open spec fn has_key(of: Seq<Seq<Value>>, key: Seq<Value>) -> bool {
    exists|k: int| 0 <= k < of.len() && as_keys(#[trigger] of[k]) == as_keys(key)
}

/// Whether these numbers go up.
pub open spec fn rises(of: Seq<int>) -> bool {
    forall|i: int, j: int| 0 <= i < j < of.len() ==> #[trigger] of[i] < #[trigger] of[j]
}

/// Whether these are the rows of a table by key: a row is in the group of each of
/// its keys and in no other, every group has a row, and no two have one key. The
/// values of a group's key are those of its first row.
pub open spec fn is_grouped(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
) -> bool {
    &&& forall|g: int|
        0 <= g < groups.len() ==> (#[trigger] groups[g]).rows.len() > 0 && rises(groups[g].rows)
    &&& forall|g: int, h: int|
        0 <= g < h < groups.len() ==> as_keys((#[trigger] groups[g]).values) != as_keys(
            (#[trigger] groups[h]).values,
        )
    &&& forall|g: int, i: int|
        0 <= g < groups.len() ==> (#[trigger] groups[g].rows.contains(i) <==> 0 <= i < rows.len()
            && has_key(keys(rows[i].row), groups[g].values))
    &&& forall|i: int, k: int|
        0 <= i < rows.len() && 0 <= k < keys(rows[i].row).len() ==> in_a_group(
            groups,
            #[trigger] keys(rows[i].row)[k],
        )
    &&& forall|g: int|
        0 <= g < groups.len() ==> keys(rows[(#[trigger] groups[g]).rows[0]].row).contains(
            groups[g].values,
        )
}

/// Whether a group has this key.
pub open spec fn in_a_group(groups: Seq<Group>, key: Seq<Value>) -> bool {
    exists|g: int| 0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(key)
}

// ---- Aggregates
/// Whether an aggregate reads each row once and as it is: with no condition, no
/// order, no estimate, and a list as one value.
pub open spec fn is_simple(a: means::Aggregate) -> bool {
    a.condition is None && !a.each && a.order is None && a.estimate is None
}

/// Whether this is what an aggregate says of some rows, which it reads in an order
/// that the engine picks: `value` is what it reads of a row, where it reads one. With
/// nothing to read it is a count of the rows.
pub open spec fn is_said(
    e: Env,
    a: means::Aggregate,
    rows: Table,
    members: Seq<int>,
    value: Option<spec_fn(Record) -> Value>,
    v: Value,
) -> bool {
    match value {
        None => v == Value::Int(members.len() as int),
        Some(value) => exists|order: Seq<int>| #[trigger]
            is_order(order, members.len()) && {
                let every = order.map_values(|i: int| one(value(rows[members[i]].row)));
                v == aggregated(e, a, every, present(every))
            },
    }
}

/// Whether an aggregate gives this of some rows: what it says of them, or what the engine
/// estimates of that where the aggregate is an estimate.
pub open spec fn is_given(
    e: Env,
    a: means::Aggregate,
    rows: Table,
    members: Seq<int>,
    value: Option<spec_fn(Record) -> Value>,
    v: Value,
) -> bool {
    exists|exact: Value| #[trigger]
        is_said(e, a, rows, members, value, exact) && (v == exact || (a.estimate is Some && exists|
            site: Site,
        | #[trigger]
            (e.estimates)(site, exact) == v))
}

/// What the aggregates of a `group` read of a row: the `k`th, where it reads a term.
pub open spec fn read_by(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    values: Seq<Option<spec_fn(Record) -> Value>>,
) -> bool {
    &&& values.len() == aggs.len()
    &&& forall|k: int| 0 <= k < aggs.len() ==> is_simple(#[trigger] aggs[k])
    &&& forall|k: int|
        0 <= k < aggs.len() ==> ((#[trigger] aggs[k]).of is None <==> values[k] is None)
    &&& forall|k: int|
        0 <= k < aggs.len() && (#[trigger] aggs[k]).of is None ==> aggs[k].agg is Count
    &&& forall|here: Scope, k: int|
        #![trigger within(here, at), aggs[k]]
        within(here, at) && 0 <= k < aggs.len() ==> (aggs[k].of matches Some(x) ==> gives(
            w,
            x,
            here,
            (values[k]->Some_0)(here.row),
        ))
}

/// Whether this is the row of a group: its key under these names, as a group
/// shows it, and what the
/// aggregates say of its rows under theirs.
pub open spec fn is_row_of(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    of: Group,
    t: Tuple,
) -> bool {
    &&& t.behind == behind(those(rows, of.rows))
    &&& exists|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_said(
                e,
                aggs[k],
                rows,
                of.rows,
                values[k],
                #[trigger] said[k],
            )) && t.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        )
}

/// Whether an aggregate reads each row once and as it is, but that it may have a
/// condition of its own: no order, no estimate, and a list as one value.
pub open spec fn is_plain(a: means::Aggregate) -> bool {
    !a.each && a.order is None && a.estimate is None
}

/// [`read_by`] on rows of which `good` holds, for aggregates that may have a
/// condition: `only` says of a row whether the `k`th reads it, where it has one.
pub open spec fn read_on(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
) -> bool {
    &&& values.len() == aggs.len()
    &&& only.len() == aggs.len()
    &&& forall|k: int| 0 <= k < aggs.len() ==> is_plain(#[trigger] aggs[k])
    &&& forall|k: int|
        0 <= k < aggs.len() ==> ((#[trigger] aggs[k]).of is None <==> values[k] is None)
    &&& forall|k: int|
        0 <= k < aggs.len() ==> ((#[trigger] aggs[k]).condition is None <==> only[k] is None)
    &&& forall|k: int|
        0 <= k < aggs.len() && (#[trigger] aggs[k]).of is None ==> aggs[k].agg is Count
    &&& forall|here: Scope, k: int|
        #![trigger within(here, at), aggs[k]]
        within(here, at) && good(here.row) && 0 <= k < aggs.len() ==> (aggs[k].of matches Some(x)
            ==> gives(w, x, here, (values[k]->Some_0)(here.row)))
    &&& forall|here: Scope, k: int|
        #![trigger within(here, at), aggs[k]]
        within(here, at) && good(here.row) && 0 <= k < aggs.len() ==> (
        aggs[k].condition matches Some(c) ==> tells(w, c, here, (only[k]->Some_0)(here.row)))
}

/// The rows of a group that an aggregate reads: all of them, or those that its
/// condition holds of.
pub open spec fn counted(
    rows: Table,
    members: Seq<int>,
    only: Option<spec_fn(Record) -> bool>,
) -> Seq<int> {
    match only {
        None => members,
        Some(says) => members.filter(|i: int| says(rows[i].row)),
    }
}

/// [`is_row_of`] where each aggregate says what it does of the rows that it reads.
pub open spec fn is_row_where(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    of: Group,
    t: Tuple,
) -> bool {
    &&& t.behind == behind(those(rows, of.rows))
    &&& exists|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_said(
                e,
                aggs[k],
                rows,
                counted(rows, of.rows, only[k]),
                values[k],
                #[trigger] said[k],
            )) && t.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        )
}

// ---- The same of estimates
/// [`is_plain`], or an estimate that is so.
pub open spec fn is_bare(a: means::Aggregate) -> bool {
    !a.each && a.order is None
}

/// [`read_on`] where an aggregate may be an estimate.
pub open spec fn read_given(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
) -> bool {
    &&& values.len() == aggs.len()
    &&& only.len() == aggs.len()
    &&& forall|k: int| 0 <= k < aggs.len() ==> is_bare(#[trigger] aggs[k])
    &&& forall|k: int|
        0 <= k < aggs.len() ==> ((#[trigger] aggs[k]).of is None <==> values[k] is None)
    &&& forall|k: int|
        0 <= k < aggs.len() ==> ((#[trigger] aggs[k]).condition is None <==> only[k] is None)
    &&& forall|k: int|
        0 <= k < aggs.len() && (#[trigger] aggs[k]).of is None ==> aggs[k].agg is Count
    &&& forall|here: Scope, k: int|
        #![trigger within(here, at), aggs[k]]
        within(here, at) && good(here.row) && 0 <= k < aggs.len() ==> (aggs[k].of matches Some(x)
            ==> gives(w, x, here, (values[k]->Some_0)(here.row)))
    &&& forall|here: Scope, k: int|
        #![trigger within(here, at), aggs[k]]
        within(here, at) && good(here.row) && 0 <= k < aggs.len() ==> (
        aggs[k].condition matches Some(c) ==> tells(w, c, here, (only[k]->Some_0)(here.row)))
}

/// [`is_row_where`] where an aggregate may be an estimate.
pub open spec fn is_row_given(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    of: Group,
    t: Tuple,
) -> bool {
    &&& t.behind == behind(those(rows, of.rows))
    &&& exists|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_given(
                e,
                aggs[k],
                rows,
                counted(rows, of.rows, only[k]),
                values[k],
                #[trigger] said[k],
            )) && t.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        )
}

// ---- Each key of a row once
/// Whether no two of some keys are one.
pub(crate) open spec fn distinct_keys(of: Seq<Seq<Value>>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < of.len() ==> as_keys(#[trigger] of[i]) != as_keys(#[trigger] of[j])
}

/// Whether each of some keys has so many values.
pub(crate) open spec fn all_wide(of: Seq<Seq<Value>>, width: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).len() == width
}

/// The keys once each are distinct, and of the given ones.
pub(crate) proof fn lemma_different(all: Seq<Seq<Value>>)
    ensures
        distinct_keys(different_keys(all)),
        forall|i: int|
            0 <= i < different_keys(all).len() ==> all.contains(#[trigger] different_keys(all)[i]),
    decreases all.len(),
{
    if all.len() > 0 {
        let rest = all.drop_last();
        lemma_different(rest);
        let before = different_keys(rest);
        let now = different_keys(all);
        assert forall|i: int| 0 <= i < now.len() implies all.contains(#[trigger] now[i]) by {
            if i < before.len() {
                assert(now[i] == before[i]);
                assert(rest.contains(before[i]));
                let k = choose|k: int| 0 <= k < rest.len() && rest[k] == before[i];
                assert(all[k] == now[i]);
            } else {
                assert(all[all.len() - 1] == now[i]);
            }
        }
    }
}

/// What a filter leaves of distinct keys is distinct, and of them.
proof fn lemma_filtered(of: Seq<Seq<Value>>, stays: spec_fn(Seq<Value>) -> bool)
    requires
        distinct_keys(of),
    ensures
        distinct_keys(of.filter(stays)),
        forall|i: int|
            0 <= i < of.filter(stays).len() ==> of.contains(#[trigger] of.filter(stays)[i]),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies as_keys(#[trigger] rest[i])
            != as_keys(#[trigger] rest[j]) by {
            assert(rest[i] == of[i] && rest[j] == of[j]);
        }
        lemma_filtered(rest, stays);
        let before = rest.filter(stays);
        let now = of.filter(stays);
        assert forall|i: int| 0 <= i < before.len() implies of.contains(#[trigger] before[i])
            && as_keys(before[i]) != as_keys(of.last()) by {
            assert(rest.contains(before[i]));
            let k = choose|k: int| 0 <= k < rest.len() && rest[k] == before[i];
            assert(of[k] == before[i]);
            assert(as_keys(of[k]) != as_keys(of[of.len() - 1]));
        }
        if stays(of.last()) {
            assert(now =~= before.push(of.last()));
            assert(of[of.len() - 1] == of.last());
        } else {
            assert(now =~= before);
        }
    }
}

/// Each part of a flattened list has a width that all parts of all lists have.
proof fn lemma_flat_wide(of: Seq<Seq<Seq<Value>>>, width: nat)
    requires
        forall|i: int| 0 <= i < of.len() ==> all_wide(#[trigger] of[i], width),
    ensures
        all_wide(of.flatten(), width),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies all_wide(#[trigger] rest[i], width) by {
            assert(rest[i] == of[i + 1]);
        }
        lemma_flat_wide(rest, width);
        assert(all_wide(of[0], width));
        let flat = of.flatten();
        assert(flat == of.first() + rest.flatten());
        assert forall|i: int| 0 <= i < flat.len() implies (#[trigger] flat[i]).len() == width by {
            if i < of[0].len() {
                assert(flat[i] == of[0][i]);
            } else {
                assert(flat[i] == rest.flatten()[i - of[0].len()]);
            }
        }
    }
}

/// Each way to take one value of every column has a value of each.
proof fn lemma_product_wide(columns: Seq<Seq<Value>>)
    ensures
        all_wide(product(columns), columns.len()),
    decreases columns.len(),
{
    if columns.len() > 0 {
        let fronts = product(columns.drop_last());
        lemma_product_wide(columns.drop_last());
        let last = columns.last();
        let longer = |front: Seq<Value>| last.map_values(|v: Value| front.push(v));
        let lists = fronts.map_values(longer);
        assert forall|i: int| 0 <= i < lists.len() implies all_wide(
            #[trigger] lists[i],
            columns.len(),
        ) by {
            assert(fronts[i].len() == columns.len() - 1);
            assert(lists[i] == longer(fronts[i]));
        }
        lemma_flat_wide(lists, columns.len());
    }
}

/// The keys of a row are distinct, and each has a value of each term.
proof fn lemma_keys_in(missing: MissingKey, list: ListKey, values: Seq<Value>)
    ensures
        distinct_keys(keys_in(missing, list, values)),
        all_wide(keys_in(missing, list, values), values.len()),
{
    let columns = values.map_values(|v: Value| choices(v, list));
    let ways = product(columns);
    lemma_product_wide(columns);
    lemma_different(ways);
    let found = different_keys(ways);
    assert forall|i: int| 0 <= i < found.len() implies (#[trigger] found[i]).len()
        == values.len() by {
        assert(ways.contains(found[i]));
    }
    if missing is Drop {
        let stays = |k: Seq<Value>| !lacks(k);
        lemma_filtered(found, stays);
        let left = found.filter(stays);
        assert forall|i: int| 0 <= i < left.len() implies (#[trigger] left[i]).len()
            == values.len() by {
            assert(found.contains(left[i]));
        }
        assert(keys_in(missing, list, values) =~= left);
    }
}

/// The keys of each row of a table, which none of them stops at.
pub(crate) proof fn lemma_rows_keys(
    w: World,
    by: means::Keyed,
    at: Scope,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        !(taken(w.env, by.list) is Every),
        by.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone),
        forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < by.terms.len() ==> #[trigger] gives(
                w,
                by.terms[k],
                here,
                values(here.row)[k],
            ),
        forall|row: Record| (#[trigger] values(row)).len() == by.terms.len(),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        forall|i: int|
            #![trigger rows[i]]
            0 <= i < rows.len() ==> row_keys(keyed(w, by), at.on(i as nat, rows[i].row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(keys_by(w.env, by, values)(rows[i].row).map_values(|k: Seq<Value>| Some(k))),
{
    assert forall|i: int| #![trigger rows[i]] 0 <= i < rows.len() implies row_keys(
        keyed(w, by),
        at.on(i as nat, rows[i].row),
    ) == Ok::<Seq<RowKey>, Stop>(
        keys_by(w.env, by, values)(rows[i].row).map_values(|k: Seq<Value>| Some(k)),
    ) by {
        assert(good(rows[i].row));
        lemma_row_keys(w, by, at, at.on(i as nat, rows[i].row), values, good);
    }
}

/// The keys of one row: its terms give their values, and no row stands alone.
proof fn lemma_row_keys(
    w: World,
    by: means::Keyed,
    at: Scope,
    here: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        within(here, at),
        good(here.row),
        !(taken(w.env, by.list) is Every),
        by.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone),
        forall|there: Scope, k: int|
            within(there, at) && good(there.row) && 0 <= k < by.terms.len() ==> #[trigger] gives(
                w,
                by.terms[k],
                there,
                values(there.row)[k],
            ),
        values(here.row).len() == by.terms.len(),
    ensures
        row_keys(keyed(w, by), here) == Ok::<Seq<RowKey>, Stop>(
            keys_by(w.env, by, values)(here.row).map_values(|k: Seq<Value>| Some(k)),
        ),
{
    reveal(keyed);
    reveal(opentide_semantics::meaning::reads);
    reveal(opentide_semantics::meaning::missing_key);
    reveal(gives);
    let made = keyed(w, by);
    let n = by.terms.len();
    let f = |i: int| (made.terms[i])(here.part(i as nat));
    assert(made.terms.len() == n);
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) == Ok::<Value, Stop>(
        values(here.row)[k],
    ) by {
        assert(gives(w, by.terms[k], here, values(here.row)[k]));
        assert(alike(here.part(k as nat), here));
    }
    lemma_each(n, f);
    assert(read_all(made.terms, here) == each(n, f));
    let got = each(n, f)->Ok_0;
    assert forall|k: int| 0 <= k < n implies got[k] == values(here.row)[k] by {
        assert(f(k) == Ok::<Value, Stop>(got[k]));
    }
    assert(got =~= values(here.row));
    let missing = match by.missing {
        Some(missing) => taken(w.env, missing),
        None => MissingKey::Same,
    };
    assert(made.missing == missing);
    assert(!(missing is Alone));
    assert(opentide_semantics::keys::keys_of(made, got) =~= keys_by(w.env, by, values)(
        here.row,
    ).map_values(|k: Seq<Value>| Some(k)));
}

// ---- The groups, row by row
/// [`is_grouped`] for the keys of the first `n` numbers, whatever gives them.
spec fn held(of: spec_fn(int) -> Seq<Seq<Value>>, n: int, groups: Seq<Group>) -> bool {
    &&& forall|g: int|
        0 <= g < groups.len() ==> (#[trigger] groups[g]).rows.len() > 0 && rises(groups[g].rows)
    &&& forall|g: int, h: int|
        0 <= g < h < groups.len() ==> as_keys((#[trigger] groups[g]).values) != as_keys(
            (#[trigger] groups[h]).values,
        )
    &&& forall|g: int, i: int|
        0 <= g < groups.len() ==> (#[trigger] groups[g].rows.contains(i) <==> 0 <= i < n && has_key(
            of(i),
            groups[g].values,
        ))
    &&& forall|i: int, k: int|
        0 <= i < n && 0 <= k < of(i).len() ==> in_a_group(groups, #[trigger] of(i)[k])
    &&& forall|g: int|
        0 <= g < groups.len() ==> of((#[trigger] groups[g]).rows[0]).contains(groups[g].values)
}

/// What [`joined_by`] does where no two groups have one key: a row joins the group
/// of its key, or starts one.
pub(super) proof fn lemma_joined(groups: Seq<Group>, values: Seq<Value>, row: int)
    ensures
        (forall|g: int|
            0 <= g < groups.len() ==> as_keys((#[trigger] groups[g]).values) != as_keys(values))
            ==> joined_by(groups, values, row) == seq![Group { values, rows: seq![row] }] + groups,
        forall|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(values) && (
            forall|h: int|
                0 <= h < groups.len() && h != g ==> as_keys((#[trigger] groups[h]).values)
                    != as_keys(values)) ==> joined_by(groups, values, row) == groups.update(
                g,
                Group { rows: groups[g].rows.push(row), ..groups[g] },
            ),
    decreases groups.len(),
{
    let new = Group { values, rows: seq![row] };
    if groups.len() == 0 {
        assert(seq![new] + groups =~= seq![new]);
    } else {
        let rest = groups.drop_last();
        let last = groups.last();
        let end = groups.len() - 1;
        lemma_joined(rest, values, row);
        assert forall|h: int| 0 <= h < rest.len() implies #[trigger] rest[h] == groups[h] by {}
        if forall|g: int|
            0 <= g < groups.len() ==> as_keys((#[trigger] groups[g]).values) != as_keys(values) {
            assert(as_keys(groups[end].values) != as_keys(values));
            assert forall|h: int| 0 <= h < rest.len() implies as_keys((#[trigger] rest[h]).values)
                != as_keys(values) by {
                assert(rest[h] == groups[h]);
            }
            assert((seq![new] + rest).push(last) =~= seq![new] + groups);
        }
        assert forall|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(values) && (
            forall|h: int|
                0 <= h < groups.len() && h != g ==> as_keys((#[trigger] groups[h]).values)
                    != as_keys(values)) implies joined_by(groups, values, row) == groups.update(
            g,
            Group { rows: groups[g].rows.push(row), ..groups[g] },
        ) by {
            let more = Group { rows: groups[g].rows.push(row), ..groups[g] };
            if g == end {
                assert(rest.push(more) =~= groups.update(g, more));
            } else {
                assert(as_keys(groups[end].values) != as_keys(values));
                assert(rest[g] == groups[g]);
                assert forall|h: int| 0 <= h < rest.len() && h != g implies as_keys(
                    (#[trigger] rest[h]).values,
                ) != as_keys(values) by {
                    assert(rest[h] == groups[h]);
                }
                assert(rest.update(g, more).push(last) =~= groups.update(g, more));
            }
        }
    }
}

/// With one more key, a row has what it had and that one.
proof fn lemma_has_more(of: Seq<Seq<Value>>, key: Seq<Value>, asked: Seq<Value>)
    ensures
        has_key(of.push(key), asked) <==> has_key(of, asked) || as_keys(key) == as_keys(asked),
{
    let more = of.push(key);
    if has_key(of, asked) {
        let k = choose|k: int| 0 <= k < of.len() && as_keys(#[trigger] of[k]) == as_keys(asked);
        assert(more[k] == of[k]);
    }
    if as_keys(key) == as_keys(asked) {
        assert(more[of.len() as int] == key);
    }
    if has_key(more, asked) {
        let k = choose|k: int| 0 <= k < more.len() && as_keys(#[trigger] more[k]) == as_keys(asked);
        if k < of.len() {
            assert(more[k] == of[k]);
        }
    }
}

/// The keys so far of row `n`, and those of each row before it.
spec fn keys_at(of: spec_fn(int) -> Seq<Seq<Value>>, n: int, done: Seq<Seq<Value>>) -> spec_fn(
    int,
) -> Seq<Seq<Value>> {
    |i: int|
        if i == n {
            done
        } else {
            of(i)
        }
}

/// A row that has a key that none had before starts a group.
proof fn lemma_new_group(
    of: spec_fn(int) -> Seq<Seq<Value>>,
    n: int,
    done: Seq<Seq<Value>>,
    key: Seq<Value>,
    groups: Seq<Group>,
)
    requires
        0 <= n,
        held(keys_at(of, n, done), n + 1, groups),
        forall|g: int|
            0 <= g < groups.len() ==> as_keys((#[trigger] groups[g]).values) != as_keys(key),
    ensures
        held(
            keys_at(of, n, done.push(key)),
            n + 1,
            seq![Group { values: key, rows: seq![n] }] + groups,
        ),
{
    let before = keys_at(of, n, done);
    let after = keys_at(of, n, done.push(key));
    let new = Group { values: key, rows: seq![n] };
    let got = seq![new] + groups;
    assert forall|g: int| 0 < g < got.len() implies #[trigger] got[g] == groups[g - 1] by {}
    assert(got[0] == new);
    assert forall|g: int| 0 <= g < got.len() implies (#[trigger] got[g]).rows.len() > 0 && rises(
        got[g].rows,
    ) by {
        if g > 0 {
            assert(got[g] == groups[g - 1]);
        }
    }
    assert forall|g: int, h: int| 0 <= g < h < got.len() implies as_keys((#[trigger] got[g]).values)
        != as_keys((#[trigger] got[h]).values) by {
        assert(got[h] == groups[h - 1]);
        if g > 0 {
            assert(got[g] == groups[g - 1]);
        }
    }
    assert forall|g: int, i: int| 0 <= g < got.len() implies (#[trigger] got[g].rows.contains(i)
        <==> 0 <= i < n + 1 && has_key(after(i), got[g].values)) by {
        lemma_has_more(done, key, got[g].values);
        if g == 0 {
            assert(seq![n][0] == n);
            if 0 <= i < n && has_key(after(i), key) {
                let k = choose|k: int|
                    0 <= k < of(i).len() && as_keys(#[trigger] of(i)[k]) == as_keys(key);
                assert(before(i)[k] == of(i)[k]);
                assert(in_a_group(groups, before(i)[k]));
            }
            if i == n {
                assert(has_key(done.push(key), key));
            }
        } else {
            assert(got[g] == groups[g - 1]);
            assert(groups[g - 1].rows.contains(i) <==> 0 <= i < n + 1 && has_key(
                before(i),
                groups[g - 1].values,
            ));
        }
    }
    assert forall|i: int, k: int| 0 <= i < n + 1 && 0 <= k < after(i).len() implies in_a_group(
        got,
        #[trigger] after(i)[k],
    ) by {
        if i == n && k == done.len() {
            assert(as_keys(got[0].values) == as_keys(after(i)[k]));
        } else {
            assert(before(i)[k] == after(i)[k]);
            assert(in_a_group(groups, before(i)[k]));
            let g = choose|g: int|
                0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(
                    before(i)[k],
                );
            assert(got[g + 1] == groups[g]);
        }
    }
    assert forall|g: int| 0 <= g < got.len() implies after((#[trigger] got[g]).rows[0]).contains(
        got[g].values,
    ) by {
        if g == 0 {
            assert(done.push(key)[done.len() as int] == key);
        } else {
            assert(got[g] == groups[g - 1]);
            let first = groups[g - 1].rows[0];
            assert(before(first).contains(groups[g - 1].values));
            if first == n {
                let k = choose|k: int| 0 <= k < done.len() && done[k] == groups[g - 1].values;
                assert(done.push(key)[k] == done[k]);
            }
        }
    }
}

/// A row that has the key of a group joins it.
proof fn lemma_joins_group(
    of: spec_fn(int) -> Seq<Seq<Value>>,
    n: int,
    done: Seq<Seq<Value>>,
    key: Seq<Value>,
    groups: Seq<Group>,
    at: int,
)
    requires
        0 <= n,
        held(keys_at(of, n, done), n + 1, groups),
        !has_key(done, key),
        0 <= at < groups.len(),
        as_keys(groups[at].values) == as_keys(key),
    ensures
        held(
            keys_at(of, n, done.push(key)),
            n + 1,
            groups.update(at, Group { rows: groups[at].rows.push(n), ..groups[at] }),
        ),
{
    let before = keys_at(of, n, done);
    let after = keys_at(of, n, done.push(key));
    let old = groups[at];
    let more = Group { rows: old.rows.push(n), ..old };
    let got = groups.update(at, more);
    // The row is not in the group yet: it had no such key.
    assert(!old.rows.contains(n)) by {
        assert(groups[at].rows.contains(n) <==> has_key(before(n), old.values));
        assert(before(n) == done);
        if has_key(done, old.values) {
            let k = choose|k: int|
                0 <= k < done.len() && as_keys(#[trigger] done[k]) == as_keys(old.values);
            assert(as_keys(done[k]) == as_keys(key));
        }
    }
    assert forall|g: int| 0 <= g < got.len() implies (#[trigger] got[g]).rows.len() > 0 && rises(
        got[g].rows,
    ) by {
        assert(groups[g].rows.len() > 0 && rises(groups[g].rows));
        if g == at {
            assert forall|i: int, j: int|
                0 <= i < j < more.rows.len() implies #[trigger] more.rows[i]
                < #[trigger] more.rows[j] by {
                assert(more.rows[i] == old.rows[i]);
                assert(old.rows.contains(old.rows[i]));
                assert(groups[at].rows.contains(old.rows[i]));
                if j < old.rows.len() {
                    assert(more.rows[j] == old.rows[j]);
                }
            }
        }
    }
    assert forall|g: int, h: int| 0 <= g < h < got.len() implies as_keys((#[trigger] got[g]).values)
        != as_keys((#[trigger] got[h]).values) by {
        assert(got[g].values == groups[g].values);
        assert(got[h].values == groups[h].values);
    }
    assert forall|g: int, i: int| 0 <= g < got.len() implies (#[trigger] got[g].rows.contains(i)
        <==> 0 <= i < n + 1 && has_key(after(i), got[g].values)) by {
        assert(got[g].values == groups[g].values);
        lemma_has_more(done, key, got[g].values);
        assert(groups[g].rows.contains(i) <==> 0 <= i < n + 1 && has_key(
            before(i),
            groups[g].values,
        ));
        if g == at {
            lemma_push_holds(old.rows, n, i);
        } else if g < at {
            assert(as_keys(groups[g].values) != as_keys(groups[at].values));
        } else {
            assert(as_keys(groups[at].values) != as_keys(groups[g].values));
        }
    }
    assert forall|i: int, k: int| 0 <= i < n + 1 && 0 <= k < after(i).len() implies in_a_group(
        got,
        #[trigger] after(i)[k],
    ) by {
        if i == n && k == done.len() {
            assert(as_keys(got[at].values) == as_keys(after(i)[k]));
        } else {
            assert(before(i)[k] == after(i)[k]);
            assert(in_a_group(groups, before(i)[k]));
            let g = choose|g: int|
                0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(
                    before(i)[k],
                );
            assert(got[g].values == groups[g].values);
        }
    }
    assert forall|g: int| 0 <= g < got.len() implies after((#[trigger] got[g]).rows[0]).contains(
        got[g].values,
    ) by {
        assert(groups[g].rows.len() > 0);
        assert(got[g].values == groups[g].values);
        let first = groups[g].rows[0];
        assert(got[g].rows[0] == first);
        assert(before(first).contains(groups[g].values));
        if first == n {
            let k = choose|k: int| 0 <= k < done.len() && done[k] == groups[g].values;
            assert(done.push(key)[k] == done[k]);
        }
    }
}

/// What a list holds with one more.
proof fn lemma_push_holds(of: Seq<int>, x: int, asked: int)
    ensures
        of.push(x).contains(asked) <==> of.contains(asked) || asked == x,
{
    let more = of.push(x);
    if of.contains(asked) {
        let k = choose|k: int| 0 <= k < of.len() && of[k] == asked;
        assert(more[k] == asked);
    }
    if asked == x {
        assert(more[of.len() as int] == asked);
    }
    if more.contains(asked) && asked != x {
        let k = choose|k: int| 0 <= k < more.len() && more[k] == asked;
        assert(of[k] == asked);
    }
}

/// One key more of a row, in the group of that key.
proof fn lemma_one_key(
    of: spec_fn(int) -> Seq<Seq<Value>>,
    n: int,
    done: Seq<Seq<Value>>,
    key: Seq<Value>,
    groups: Seq<Group>,
)
    requires
        0 <= n,
        held(keys_at(of, n, done), n + 1, groups),
        !has_key(done, key),
    ensures
        held(keys_at(of, n, done.push(key)), n + 1, joined_by(groups, key, n)),
{
    lemma_joined(groups, key, n);
    if exists|g: int|
        0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(key) {
        let at = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(key);
        assert forall|h: int| 0 <= h < groups.len() && h != at implies as_keys(
            (#[trigger] groups[h]).values,
        ) != as_keys(key) by {
            if h < at {
                assert(as_keys(groups[h].values) != as_keys(groups[at].values));
            } else {
                assert(as_keys(groups[at].values) != as_keys(groups[h].values));
            }
        }
        lemma_joins_group(of, n, done, key, groups, at);
    } else {
        lemma_new_group(of, n, done, key, groups);
    }
}

/// The first `m` keys of row `n`, after the rows before it.
proof fn lemma_with_keys(of: spec_fn(int) -> Seq<Seq<Value>>, n: int, before: Groups, m: int)
    requires
        0 <= n,
        held(of, n, before.groups),
        distinct_keys(of(n)),
        0 <= m <= of(n).len(),
    ensures
        ({
            let after = with_row(before, of(n).take(m).map_values(|k: Seq<Value>| Some(k)), n);
            &&& after.alone == before.alone
            &&& held(keys_at(of, n, of(n).take(m)), n + 1, after.groups)
        }),
    decreases m,
{
    let keys = of(n).take(m).map_values(|k: Seq<Value>| Some(k));
    if m == 0 {
        assert(of(n).take(0) =~= Seq::<Seq<Value>>::empty());
        lemma_no_key_yet(of, n, before.groups);
    } else {
        let done = of(n).take(m - 1);
        let key = of(n)[m - 1];
        lemma_with_keys(of, n, before, m - 1);
        assert(keys.drop_last() =~= done.map_values(|k: Seq<Value>| Some(k)));
        assert(keys.last() == Some(key));
        assert(done.push(key) =~= of(n).take(m));
        assert(!has_key(done, key)) by {
            if has_key(done, key) {
                let k = choose|k: int|
                    0 <= k < done.len() && as_keys(#[trigger] done[k]) == as_keys(key);
                assert(done[k] == of(n)[k]);
                assert(as_keys(of(n)[k]) != as_keys(of(n)[m - 1]));
            }
        }
        let mid = with_row(before, done.map_values(|k: Seq<Value>| Some(k)), n);
        lemma_one_key(of, n, done, key, mid.groups);
    }
}

/// Before its first key a row is in no group.
proof fn lemma_no_key_yet(of: spec_fn(int) -> Seq<Seq<Value>>, n: int, groups: Seq<Group>)
    requires
        0 <= n,
        held(of, n, groups),
    ensures
        held(keys_at(of, n, Seq::empty()), n + 1, groups),
{
    let now = keys_at(of, n, Seq::empty());
    assert forall|g: int, i: int| 0 <= g < groups.len() implies (#[trigger] groups[g].rows.contains(
        i,
    ) <==> 0 <= i < n + 1 && has_key(now(i), groups[g].values)) by {
        assert(groups[g].rows.contains(i) <==> 0 <= i < n && has_key(of(i), groups[g].values));
    }
    assert forall|i: int, k: int| 0 <= i < n + 1 && 0 <= k < now(i).len() implies in_a_group(
        groups,
        #[trigger] now(i)[k],
    ) by {
        assert(now(i)[k] == of(i)[k]);
    }
    assert forall|g: int| 0 <= g < groups.len() implies now(
        (#[trigger] groups[g]).rows[0],
    ).contains(groups[g].values) by {
        let first = groups[g].rows[0];
        assert(groups[g].rows.len() > 0);
        assert(groups[g].rows.contains(first));
    }
}

/// The keys of each row of a table, by its number.
spec fn keys_of_rows(rows: Table, keys: spec_fn(Record) -> Seq<Seq<Value>>) -> spec_fn(int) -> Seq<
    Seq<Value>,
> {
    |i: int| keys(rows[i].row)
}

/// The first `n` rows by key.
proof fn lemma_grouped_by(
    by: KeyedBy,
    rows: Table,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    n: nat,
)
    requires
        n <= rows.len(),
        forall|i: int|
            #![trigger rows[i]]
            0 <= i < rows.len() ==> row_keys(by, at.on(i as nat, rows[i].row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(keys(rows[i].row).map_values(|k: Seq<Value>| Some(k))),
        forall|row: Record| distinct_keys(#[trigger] keys(row)),
    ensures
        grouped_by(by, rows, at, n) matches Ok(found) && found.alone == Seq::<int>::empty() && held(
            keys_of_rows(rows, keys),
            n as int,
            found.groups,
        ),
    decreases n,
{
    let of = keys_of_rows(rows, keys);
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_grouped_by(by, rows, at, keys, i);
        let before = grouped_by(by, rows, at, i)->Ok_0;
        let now = keys(rows[i as int].row);
        assert(of(i as int) == now);
        lemma_with_keys(of, i as int, before, now.len() as int);
        assert(now.take(now.len() as int) =~= now);
        lemma_whole_row(
            of,
            i as int,
            with_row(before, now.map_values(|k: Seq<Value>| Some(k)), i as int).groups,
        );
    }
}

/// With all its keys, a row is one of those before the next.
proof fn lemma_whole_row(of: spec_fn(int) -> Seq<Seq<Value>>, n: int, groups: Seq<Group>)
    requires
        held(keys_at(of, n, of(n)), n + 1, groups),
    ensures
        held(of, n + 1, groups),
{
    let same = keys_at(of, n, of(n));
    assert forall|i: int| #[trigger] same(i) == of(i) by {}
    assert(same =~= of);
}

/// All rows by key, as [`is_grouped`] says it.
pub(crate) proof fn lemma_all_grouped(
    by: KeyedBy,
    rows: Table,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
)
    requires
        forall|i: int|
            #![trigger rows[i]]
            0 <= i < rows.len() ==> row_keys(by, at.on(i as nat, rows[i].row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(keys(rows[i].row).map_values(|k: Seq<Value>| Some(k))),
        forall|row: Record| distinct_keys(#[trigger] keys(row)),
    ensures
        grouped_by(by, rows, at, rows.len()) matches Ok(found) && found.alone == Seq::<int>::empty()
            && is_grouped(rows, keys, found.groups),
{
    lemma_grouped_by(by, rows, at, keys, rows.len());
    let groups = grouped_by(by, rows, at, rows.len())->Ok_0.groups;
    let of = keys_of_rows(rows, keys);
    let n = rows.len() as int;
    assert forall|g: int, i: int| 0 <= g < groups.len() implies (#[trigger] groups[g].rows.contains(
        i,
    ) <==> 0 <= i < rows.len() && has_key(keys(rows[i].row), groups[g].values)) by {
        assert(groups[g].rows.contains(i) <==> 0 <= i < n && has_key(of(i), groups[g].values));
    }
    assert forall|i: int, k: int|
        0 <= i < rows.len() && 0 <= k < keys(rows[i].row).len() implies in_a_group(
        groups,
        #[trigger] keys(rows[i].row)[k],
    ) by {
        assert(of(i)[k] == keys(rows[i].row)[k]);
    }
    assert forall|g: int| 0 <= g < groups.len() implies keys(
        rows[(#[trigger] groups[g]).rows[0]].row,
    ).contains(groups[g].values) by {
        assert(of(groups[g].rows[0]).contains(groups[g].values));
    }
}

/// The rows of a group are rows of the table, each once.
pub(crate) proof fn lemma_members(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    g: int,
)
    requires
        is_grouped(rows, keys, groups),
        0 <= g < groups.len(),
    ensures
        are_rows(groups[g].rows, rows.len()),
{
    let members = groups[g].rows;
    assert(rises(members));
    assert forall|i: int| 0 <= i < members.len() implies 0 <= #[trigger] members[i]
        < rows.len() by {
        assert(members.contains(members[i]));
        assert(groups[g].rows.contains(members[i]));
    }
}

// ---- Some rows in the picked order
/// Whether these are numbers of rows of a table of this length, each once.
pub open spec fn are_rows(members: Seq<int>, len: nat) -> bool {
    &&& members.no_duplicates()
    &&& forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < len
}

/// An order of all rows has each of them.
pub(crate) proof fn lemma_order_has(order: Seq<int>, len: nat, x: int)
    requires
        is_order(order, len),
        0 <= x < len,
    ensures
        order.contains(x),
{
    assert(order.no_duplicates());
    order.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, len as int);
    vstd::set_lib::lemma_int_range(0, len as int);
    assert forall|y: int| order.to_set().contains(y) implies #[trigger] all.contains(y) by {
        let k = choose|k: int| 0 <= k < order.len() && order[k] == y;
        assert(0 <= order[k] < len);
    }
    vstd::set_lib::lemma_subset_equality(order.to_set(), all);
    assert(order.to_set().contains(x));
}

/// A number stands once among some that are each once, or not at all.
proof fn lemma_times(members: Seq<int>, x: int)
    requires
        members.no_duplicates(),
    ensures
        times_in(members, x) == if members.contains(x) {
            1nat
        } else {
            0nat
        },
    decreases members.len(),
{
    if members.len() > 0 {
        let rest = members.drop_last();
        assert(rest.no_duplicates());
        lemma_times(rest, x);
        assert(rest.push(members.last()) =~= members);
        lemma_push_holds(rest, members.last(), x);
        if members.last() == x && rest.contains(x) {
            let k = choose|k: int| 0 <= k < rest.len() && rest[k] == x;
            assert(members[k] == members[members.len() - 1]);
        }
    }
}

/// The members in the order of some numbers are those of both, each once.
proof fn lemma_in_order_of(order: Seq<int>, members: Seq<int>)
    requires
        order.no_duplicates(),
        members.no_duplicates(),
    ensures
        as_ordered(order, members).no_duplicates(),
        forall|x: int| #[trigger]
            as_ordered(order, members).contains(x) <==> order.contains(x) && members.contains(x),
    decreases order.len(),
{
    if order.len() > 0 {
        let rest = order.drop_last();
        let last = order.last();
        assert(rest.no_duplicates());
        lemma_in_order_of(rest, members);
        lemma_times(members, last);
        let before = as_ordered(rest, members);
        let got = as_ordered(order, members);
        assert(rest.push(last) =~= order);
        assert(!rest.contains(last)) by {
            if rest.contains(last) {
                let k = choose|k: int| 0 <= k < rest.len() && rest[k] == last;
                assert(order[k] == order[order.len() - 1]);
            }
        }
        if members.contains(last) {
            assert(got =~= before.push(last));
            assert(!before.contains(last));
            assert forall|i: int, j: int|
                0 <= i < got.len() && 0 <= j < got.len() && i != j implies got[i] != got[j] by {
                if i < before.len() {
                    assert(before.contains(before[i]));
                }
                if j < before.len() {
                    assert(before.contains(before[j]));
                }
            }
        } else {
            assert(got =~= before);
        }
        assert forall|x: int| #[trigger]
            got.contains(x) <==> order.contains(x) && members.contains(x) by {
            lemma_push_holds(rest, last, x);
            lemma_push_holds(before, last, x);
        }
    }
}

/// Some rows in the order the engine picks are those rows, each once.
pub(super) proof fn lemma_picked_rows(e: Env, table: Table, members: Seq<int>, at: Scope)
    requires
        are_rows(members, table.len()),
    ensures
        ({
            let got = in_picked_order(e, table, members, at);
            &&& got.len() == members.len()
            &&& got.no_duplicates()
            &&& forall|i: int| 0 <= i < got.len() ==> members.contains(#[trigger] got[i])
            &&& forall|x: int| #[trigger] got.contains(x) <==> members.contains(x)
        }),
{
    let len = table.len();
    let order = picked(e, at.site, len);
    assert(is_order(order, len)) by {
        assert(is_order(Seq::new(len, |i: int| i), len));
    }
    super::lemma_is_order(order, len);
    lemma_in_order_of(order, members);
    let got = in_picked_order(e, table, members, at);
    assert forall|i: int| 0 <= i < got.len() implies members.contains(#[trigger] got[i]) by {
        assert(got.contains(got[i]));
    }
    assert forall|x: int| #[trigger] got.contains(x) <==> members.contains(x) by {
        assert(got.contains(x) <==> order.contains(x) && members.contains(x));
        if members.contains(x) {
            let k = choose|k: int| 0 <= k < members.len() && members[k] == x;
            assert(0 <= members[k] < len);
            assert(order.contains(x));
        }
    }
    assert(got.to_set() =~= members.to_set());
    got.unique_seq_to_set();
    members.unique_seq_to_set();
}

// ---- Aggregates of a group
/// What an aggregate reads of some rows: the value of each, in turn.
pub(super) proof fn lemma_items(
    w: World,
    a: means::Aggregate,
    table: Table,
    turn: Seq<int>,
    here: Scope,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        !a.each,
        a.order is None,
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        forall|k: int| 0 <= k < turn.len() ==> good(table[#[trigger] turn[k]].row),
    ensures
        items_of(opentide_semantics::meaning::agg(w, a), table, turn, here) matches Ok(items)
            && items.map_values(|i: opentide_semantics::aggregate::Item| i.value)
            == turn.map_values(|i: int| one(value(table[i].row))),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::says);
    reveal(gives);
    reveal_with_fuel(each_row, 2);
    let made = opentide_semantics::meaning::agg(w, a);
    let x = a.of->Some_0;
    let n = turn.len();
    let item = |k: int|
        opentide_semantics::aggregate::Item {
            value: one(value(table[turn[k]].row)),
            row: turn[k],
            place: Seq::empty(),
        };
    let all = Seq::new(n, item);
    let f = |k: int|
        {
            let there = here.on(turn[k] as nat, table[turn[k]].row);
            match made.of {
                None => Ok(Seq::empty()),
                Some(of) => match of(there.part(0)) {
                    Err(stop) => Err(stop),
                    Ok(v) => {
                        let values = if made.agg.each {
                            opentide_semantics::value::listed(v).map_values(|v: Value| one(v))
                        } else {
                            seq![one(v)]
                        };
                        each_row(
                            values.len(),
                            |j: int|
                                match made.order {
                                    None => Ok(
                                        seq![
                                            opentide_semantics::aggregate::Item {
                                                value: values[j],
                                                row: turn[k],
                                                place: Seq::empty(),
                                            },
                                        ],
                                    ),
                                    Some(order) => match place_of(
                                        order,
                                        there.element(j as nat, "value"@, values[j]),
                                    ) {
                                        Err(stop) => Err(stop),
                                        Ok(place) => Ok(
                                            seq![
                                                opentide_semantics::aggregate::Item {
                                                    value: values[j],
                                                    row: turn[k],
                                                    place,
                                                },
                                            ],
                                        ),
                                    },
                                },
                        )
                    },
                },
            }
        };
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) == Ok::<
        Seq<opentide_semantics::aggregate::Item>,
        Stop,
    >(seq![all[k]]) by {
        let there = here.on(turn[k] as nat, table[turn[k]].row);
        assert(within(there, here));
        assert(good(table[turn[k]].row));
        assert(gives(w, x, there, value(there.row)));
        assert(alike(there.part(0), there));
        assert(seq![one(value(there.row))][0] == one(value(there.row)));
        assert(f(k)->Ok_0 =~= seq![all[k]]);
    }
    super::lemma_each_one(n, f, all);
    assert(all.take(n as int) =~= all);
    assert(items_of(made, table, turn, here) =~= each_row(n, f));
    assert(all.map_values(|i: opentide_semantics::aggregate::Item| i.value) =~= turn.map_values(
        |i: int| one(value(table[i].row)),
    ));
}

/// What a filter leaves of rows of a table is rows of it, each once.
proof fn lemma_some_rows(members: Seq<int>, stays: spec_fn(int) -> bool, len: nat)
    requires
        are_rows(members, len),
    ensures
        are_rows(members.filter(stays), len),
        forall|i: int|
            0 <= i < members.filter(stays).len() ==> members.contains(
                #[trigger] members.filter(stays)[i],
            ),
    decreases members.len(),
{
    reveal(Seq::filter);
    if members.len() > 0 {
        let rest = members.drop_last();
        let last = members.last();
        assert(rest.no_duplicates());
        assert forall|i: int| 0 <= i < rest.len() implies 0 <= #[trigger] rest[i] < len by {
            assert(rest[i] == members[i]);
        }
        lemma_some_rows(rest, stays, len);
        let before = rest.filter(stays);
        let now = members.filter(stays);
        assert(last == members[members.len() - 1]);
        assert forall|i: int| 0 <= i < before.len() implies members.contains(#[trigger] before[i])
            && before[i] != last by {
            assert(rest.contains(before[i]));
            let k = choose|k: int| 0 <= k < rest.len() && rest[k] == before[i];
            assert(members[k] == before[i]);
        }
        if stays(last) {
            assert(now =~= before.push(last));
        } else {
            assert(now =~= before);
        }
    }
}

/// The rows of a group that a condition holds of, taken one by one.
pub(super) proof fn lemma_passed(
    f: spec_fn(int) -> Fate<Seq<int>>,
    members: Seq<int>,
    stays: spec_fn(int) -> bool,
    n: nat,
)
    requires
        n <= members.len(),
        forall|k: int|
            0 <= k < members.len() ==> #[trigger] f(k) == Ok::<Seq<int>, Stop>(
                if stays(members[k]) {
                    seq![members[k]]
                } else {
                    Seq::empty()
                },
            ),
    ensures
        each_row(n, f) == Ok::<Seq<int>, Stop>(members.take(n as int).filter(stays)),
    decreases n,
{
    reveal(Seq::filter);
    if n == 0 {
        assert(members.take(0) =~= Seq::<int>::empty());
    } else {
        let k = n - 1;
        lemma_passed(f, members, stays, k as nat);
        assert(members.take(n as int).drop_last() =~= members.take(k));
        assert(members.take(n as int).last() == members[k]);
        assert(f(k) is Ok);
        let before = members.take(k).filter(stays);
        if stays(members[k]) {
            assert(before + seq![members[k]] =~= before.push(members[k]));
        } else {
            assert(before + Seq::<int>::empty() =~= before);
        }
    }
}

/// A condition of an aggregate passes the rows that it says are so.
proof fn lemma_only(
    says: Says,
    table: Table,
    members: Seq<int>,
    here: Scope,
    holds: spec_fn(Record) -> bool,
    good: spec_fn(Record) -> bool,
)
    requires
        are_rows(members, table.len()),
        forall|i: int| 0 <= i < table.len() ==> good(#[trigger] table[i].row),
        forall|there: Scope|
            #![trigger says(there)]
            within(there, here) && good(there.row) ==> (says(there) matches Ok(t) && (t is True
                <==> holds(there.row))),
    ensures
        passing(says, table, members, here) == Ok::<Seq<int>, Stop>(
            counted(table, members, Some(holds)),
        ),
{
    let stays = |i: int| holds(table[i].row);
    let f = |k: int|
        match says(here.on(members[k] as nat, table[members[k]].row)) {
            Ok(Truth::True) => Ok(seq![members[k]]),
            Ok(_) => Ok(Seq::empty()),
            Err(stop) => Err(stop),
        };
    assert forall|k: int| 0 <= k < members.len() implies #[trigger] f(k) == Ok::<Seq<int>, Stop>(
        if stays(members[k]) {
            seq![members[k]]
        } else {
            Seq::empty()
        },
    ) by {
        let there = here.on(members[k] as nat, table[members[k]].row);
        assert(good(table[members[k]].row));
        assert(within(there, here));
        assert(says(there) is Ok);
    }
    lemma_passed(f, members, stays, members.len());
    assert(members.take(members.len() as int) =~= members);
    assert(passing(says, table, members, here) =~= each_row(members.len(), f));
    assert(counted(table, members, Some(holds)) =~= members.filter(stays));
}

/// A plain aggregate over some rows says what [`is_said`] asks of those that it
/// reads.
pub(crate) proof fn lemma_aggregate(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    value: Option<spec_fn(Record) -> Value>,
    only: Option<spec_fn(Record) -> bool>,
    good: spec_fn(Record) -> bool,
)
    requires
        is_bare(a),
        a.of is None <==> value is None,
        a.condition is None <==> only is None,
        a.of is None ==> a.agg is Count,
        are_rows(members, table.len()),
        forall|i: int| 0 <= i < table.len() ==> good(#[trigger] table[i].row),
        a.of matches Some(x) ==> forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(
                w,
                x,
                there,
                (value->Some_0)(there.row),
            ),
        a.condition matches Some(c) ==> forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> tells(
                w,
                c,
                there,
                (only->Some_0)(there.row),
            ),
    ensures
        aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && is_given(w.env, a, table, counted(table, members, only), value, v),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::says);
    let made = opentide_semantics::meaning::agg(w, a);
    assert(made.agg == a);
    assert(made.order is None);
    assert(made.of is None <==> a.of is None);
    let own = own_scope(a, here);
    let read_rows = counted(table, members, only);
    if a.condition is Some {
        let c = a.condition->Some_0;
        let says = made.condition->Some_0;
        let holds = only->Some_0;
        assert forall|there: Scope|
            #![trigger says(there)]
            within(there, own.part(1)) && good(there.row) implies (says(there) matches Ok(t) && (
        t is True <==> holds(there.row))) by {
            assert(within(there, here));
            assert(tells(w, c, there, holds(there.row)));
            reveal(tells);
            assert(alike(there, there));
        }
        lemma_only(says, table, members, own.part(1), holds, good);
        lemma_some_rows(members, |i: int| holds(table[i].row), table.len());
        assert(read_rows =~= members.filter(|i: int| holds(table[i].row)));
    } else {
        assert(made.condition is None);
    }
    assert(are_rows(read_rows, table.len()));
    if a.of is Some {
        let read = value->Some_0;
        let x = a.of->Some_0;
        assert forall|there: Scope|
            #![trigger within(there, own)]
            within(there, own) && good(there.row) implies gives(w, x, there, read(there.row)) by {
            assert(within(there, here));
        }
        if opentide_semantics::aggregate::by_row(a) {
            let there = Scope { site: turn, ..here };
            let rows = in_picked_order(w.env, table, read_rows, there);
            assert(as_ordered(picked(w.env, turn, table.len()), read_rows) == rows);
            lemma_picked_rows(w.env, table, read_rows, there);
            assert forall|k: int| 0 <= k < rows.len() implies good(
                table[#[trigger] rows[k]].row,
            ) by {
                assert(read_rows.contains(rows[k]));
                let j = choose|j: int| 0 <= j < read_rows.len() && read_rows[j] == rows[k];
                assert(0 <= read_rows[j] < table.len());
            }
            lemma_items(w, a, table, rows, own, read, good);
            let order = Seq::new(rows.len(), |j: int| read_rows.index_of(rows[j]));
            assert forall|j: int| 0 <= j < rows.len() implies 0 <= #[trigger] order[j]
                < read_rows.len() && read_rows[order[j]] == rows[j] by {
                assert(read_rows.contains(rows[j]));
            }
            assert(is_order(order, read_rows.len())) by {
                assert forall|i: int, j: int|
                    0 <= i < j < read_rows.len() implies #[trigger] order[i]
                    != #[trigger] order[j] by {
                    assert(read_rows[order[i]] == rows[i]);
                    assert(read_rows[order[j]] == rows[j]);
                    assert(rows[i] != rows[j]);
                }
            }
            let every = order.map_values(|i: int| one(read(table[read_rows[i]].row)));
            assert(every =~= rows.map_values(|i: int| one(read(table[i].row))));
        } else {
            assert forall|k: int| 0 <= k < read_rows.len() implies good(
                table[#[trigger] read_rows[k]].row,
            ) by {
                assert(0 <= read_rows[k] < table.len());
            }
            lemma_items(w, a, table, read_rows, own, read, good);
            let items = items_of(made, table, read_rows, own)->Ok_0;
            let values = items.map_values(|i: opentide_semantics::aggregate::Item| i.value);
            let order = picked(w.env, own.site, items.len());
            assert(values.len() == read_rows.len());
            assert(is_order(order, read_rows.len())) by {
                assert(is_order(Seq::new(items.len(), |i: int| i), items.len()));
            }
            let every = order.map_values(|i: int| one(read(table[read_rows[i]].row)));
            assert forall|k: int| 0 <= k < order.len() implies #[trigger] every[k]
                == items[order[k]].value by {
                assert(values[order[k]] == items[order[k]].value);
                assert(read_rows.map_values(|i: int| one(read(table[i].row)))[order[k]] == one(
                    read(table[read_rows[order[k]]].row),
                ));
            }
            assert(every =~= shuffled(w.env, own.site, items).map_values(
                |i: opentide_semantics::aggregate::Item| i.value,
            ));
        }
    }
    let got = opentide_semantics::aggregate::exact(w.env, made, table, members, turn, own);
    assert(got is Ok);
    let exact = got->Ok_0.0;
    assert(is_said(w.env, a, table, read_rows, value, exact));
    if a.estimate is Some {
        let v = aggregate(w.env, made, table, members, turn, here)->Ok_0;
        if v != exact {
            assert((w.env.estimates)(own.site, exact) == v);
        }
    }
}

/// What each aggregate of a `group` says of some of its rows.
proof fn lemma_aggregates(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    table: Table,
    members: Seq<int>,
    turn: Site,
    here: Scope,
)
    requires
        read_given(w, aggs, at, read, only, good),
        within(here, at),
        are_rows(members, table.len()),
        forall|i: int| 0 <= i < table.len() ==> good(#[trigger] table[i].row),
    ensures
        nodes::aggregates(
            w.env,
            opentide_semantics::meaning::aggs(w, aggs),
            table,
            members,
            turn,
            here,
        ) matches Ok(more) && exists|said: Seq<Value>|
            #![trigger said.len()]
            said.len() == aggs.len() && (forall|k: int|
                0 <= k < aggs.len() ==> is_given(
                    w.env,
                    aggs[k],
                    table,
                    counted(table, members, only[k]),
                    read[k],
                    #[trigger] said[k],
                )) && more == Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
{
    reveal(opentide_semantics::meaning::aggs);
    reveal(opentide_semantics::meaning::agg);
    let made = opentide_semantics::meaning::aggs(w, aggs);
    let n = aggs.len();
    let f = |i: int| aggregate(w.env, made[i], table, members, turn, here);
    assert(made.len() == n);
    assert forall|k: int| 0 <= k < n implies (#[trigger] f(k)) is Ok && is_given(
        w.env,
        aggs[k],
        table,
        counted(table, members, only[k]),
        read[k],
        f(k)->Ok_0,
    ) by {
        let a = aggs[k];
        assert(is_bare(a));
        assert(made[k] == opentide_semantics::meaning::agg(w, a));
        if a.of is Some {
            let x = a.of->Some_0;
            assert forall|there: Scope|
                #![trigger within(there, here)]
                within(there, here) && good(there.row) implies gives(
                w,
                x,
                there,
                (read[k]->Some_0)(there.row),
            ) by {
                assert(within(there, at));
                assert(within(there, at) && aggs[k] == a);
            }
        }
        if a.condition is Some {
            let c = a.condition->Some_0;
            assert forall|there: Scope|
                #![trigger within(there, here)]
                within(there, here) && good(there.row) implies tells(
                w,
                c,
                there,
                (only[k]->Some_0)(there.row),
            ) by {
                assert(within(there, at));
                assert(within(there, at) && aggs[k] == a);
            }
        }
        assert(a.of is None <==> read[k] is None);
        assert(a.condition is None <==> only[k] is None);
        lemma_aggregate(w, a, table, members, turn, here, read[k], only[k], good);
    }
    lemma_each(n, f);
    let said = each(n, f)->Ok_0;
    assert forall|k: int| 0 <= k < n implies is_given(
        w.env,
        aggs[k],
        table,
        counted(table, members, only[k]),
        read[k],
        #[trigger] said[k],
    ) by {
        assert(f(k) == Ok::<Value, Stop>(said[k]));
        assert(f(k) is Ok);
    }
    let more = nodes::aggregates(w.env, made, table, members, turn, here);
    assert forall|k: int| 0 <= k < n implies (#[trigger] made[k]).agg.name == aggs[k].name by {
        assert(made[k] == opentide_semantics::meaning::agg(w, aggs[k]));
    }
    assert(more->Ok_0 =~= Seq::new(n, |k: int| (aggs[k].name, said[k])));
    assert(said.len() == n);
}

// ---- A `group` as a whole
/// Two that agree on each number give the same rows. A node's own step has no
/// name, so this is how one that has a name takes its place.
pub(super) broadcast proof fn lemma_same_rows<T>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    g: spec_fn(int) -> Fate<Seq<T>>,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures
        #[trigger] each_row(n, f) == #[trigger] each_row(n, g),
    decreases n,
{
    if n > 0 {
        lemma_same_rows((n - 1) as nat, f, g);
        assert(f(n - 1) == g(n - 1));
    }
}

/// The table of the node: one row for each of these groups, which are the rows by
/// key, or the one empty group.
proof fn lemma_group_node(
    w: World,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
    top: Scope,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
)
    requires
        read_given(w, aggs, top, read, only, good),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        within(at, top),
        forall|i: int|
            #![trigger rows[i]]
            0 <= i < rows.len() ==> row_keys(by, at.part(0).on(i as nat, rows[i].row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(keys(rows[i].row).map_values(|k: Seq<Value>| Some(k))),
        forall|row: Record| distinct_keys(#[trigger] keys(row)),
        forall|row: Record| all_wide(#[trigger] keys(row), names.len()),
        rows.len() > 0 && names.len() == 0 ==> keys(rows[0].row).len() > 0,
    ensures
        nodes::group(
            w.env,
            rows,
            names,
            by,
            opentide_semantics::meaning::aggs(w, aggs),
            None,
            past,
            on_empty,
            at,
        ) matches Ok(out) && exists|groups: Seq<Group>|
            #![trigger groups.len()]
            {
                &&& out.len() == groups.len()
                &&& if rows.len() == 0 && names.len() == 0 && on_empty == Some(OnEmpty::Row) {
                    groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
                } else {
                    is_grouped(rows, keys, groups)
                }
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_row_given(
                        w.env,
                        rows,
                        names,
                        aggs,
                        read,
                        only,
                        groups[g],
                        #[trigger] out[g],
                    )
            },
{
    lemma_all_grouped(by, rows, at.part(0), keys);
    let found = grouped_by(by, rows, at.part(0), rows.len())->Ok_0;
    let empty = seq![Group { values: Seq::empty(), rows: Seq::empty() }];
    let whole = rows.len() == 0 && names.len() == 0 && on_empty == Some(OnEmpty::Row);
    if rows.len() == 0 {
        assert(found.groups.len() == 0) by {
            if found.groups.len() > 0 {
                lemma_members(rows, keys, found.groups, 0);
                assert(found.groups[0].rows.len() > 0);
                assert(0 <= found.groups[0].rows[0] < rows.len());
            }
        }
    } else if names.len() == 0 {
        assert(keys(rows[0].row).len() > 0);
        assert(in_a_group(found.groups, keys(rows[0].row)[0]));
    }
    let groups = if whole {
        empty
    } else {
        found.groups
    };
    assert forall|g: int| 0 <= g < groups.len() implies are_rows(
        (#[trigger] groups[g]).rows,
        rows.len(),
    ) && groups[g].values.len() == names.len() by {
        if !whole {
            lemma_members(rows, keys, groups, g);
            let first = groups[g].rows[0];
            assert(keys(rows[first].row).contains(groups[g].values));
            assert(all_wide(keys(rows[first].row), names.len()));
        }
    }
    let made = opentide_semantics::meaning::aggs(w, aggs);
    lemma_group_steps(w.env, rows, names, by, made, past, on_empty, at, found, groups);
    lemma_group_rows(w, rows, names, by, aggs, read, only, good, top, at, groups);
}

/// What a `group` makes of its `k`th group, when none may lack rows.
pub(super) open spec fn group_step(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    made: Seq<AggregateOf>,
    at: Scope,
    groups: Seq<Group>,
) -> spec_fn(int) -> Fate<Table> {
    |k: int|
        {
            let g = groups[k];
            let values = if g.values.len() < names.len() && g.rows.len() == 1 {
                read_all(by.terms, at.part(0).on(g.rows[0] as nat, rows[g.rows[0]].row))
            } else {
                Ok(g.values)
            };
            let own = at.part(3).part(k as nat);
            match both(values, nodes::aggregates(e, made, rows, g.rows, at.part(3).site, own)) {
                Err(stop) => Err(stop),
                Ok((values, more)) => Ok(
                    seq![
                        Tuple {
                            row: over(over(Seq::empty(), key_columns(names, values)), more),
                            behind: behind(those(rows, g.rows)),
                        },
                    ],
                ),
            }
        }
}

/// The values of a key under their names.
pub open spec fn key_columns(names: Seq<Text>, values: Seq<Value>) -> Record {
    Seq::new(names.len(), |c: int| (names[c], with_ints(values[c])))
}

/// The node takes its groups one by one.
pub(super) proof fn lemma_group_steps(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    made: Seq<AggregateOf>,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
    at: Scope,
    found: Groups,
    groups: Seq<Group>,
)
    requires
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(found),
        found.alone == Seq::<int>::empty(),
        groups == if found.groups.len() == 0 && names.len() == 0 && on_empty == Some(OnEmpty::Row) {
            seq![Group { values: Seq::empty(), rows: Seq::empty() }]
        } else {
            found.groups
        },
    ensures
        nodes::group(e, rows, names, by, made, None, past, on_empty, at) == each_row(
            groups.len(),
            group_step(e, rows, names, by, made, at, groups),
        ),
{
    hide(grouped_by);
    hide(nodes::aggregates);
    reveal(nodes::group);
    assert(found.alone.map_values(|i: int| Group { values: Seq::empty(), rows: seq![i] }) =~= Seq::<
        Group,
    >::empty());
    assert(found.groups + Seq::<Group>::empty() =~= found.groups);
    broadcast use lemma_same_rows;

}

/// The row that a group gives is its row.
proof fn lemma_group_row(
    w: World,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    top: Scope,
    turn: Site,
    here: Scope,
    g: Group,
)
    requires
        read_given(w, aggs, top, read, only, good),
        within(here, top),
        are_rows(g.rows, rows.len()),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        nodes::aggregates(
            w.env,
            opentide_semantics::meaning::aggs(w, aggs),
            rows,
            g.rows,
            turn,
            here,
        ) matches Ok(more) && is_row_given(
            w.env,
            rows,
            names,
            aggs,
            read,
            only,
            g,
            Tuple {
                row: over(over(Seq::empty(), key_columns(names, g.values)), more),
                behind: behind(those(rows, g.rows)),
            },
        ),
{
    lemma_aggregates(w, aggs, top, read, only, good, rows, g.rows, turn, here);
    assert(key_columns(names, g.values) =~= Seq::new(
        names.len(),
        |c: int| (names[c], with_ints(g.values[c])),
    ));
}

/// The row of each group, where the node's groups are these.
proof fn lemma_group_rows(
    w: World,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    top: Scope,
    at: Scope,
    groups: Seq<Group>,
)
    requires
        read_given(w, aggs, top, read, only, good),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        within(at, top),
        forall|g: int|
            0 <= g < groups.len() ==> are_rows((#[trigger] groups[g]).rows, rows.len())
                && groups[g].values.len() == names.len(),
    ensures
        each_row(
            groups.len(),
            group_step(
                w.env,
                rows,
                names,
                by,
                opentide_semantics::meaning::aggs(w, aggs),
                at,
                groups,
            ),
        ) matches Ok(out) && out.len() == groups.len() && forall|g: int|
            0 <= g < groups.len() ==> is_row_given(
                w.env,
                rows,
                names,
                aggs,
                read,
                only,
                groups[g],
                #[trigger] out[g],
            ),
{
    let made = opentide_semantics::meaning::aggs(w, aggs);
    let n = groups.len();
    let f = group_step(w.env, rows, names, by, made, at, groups);
    let out = Seq::new(n, |k: int| f(k)->Ok_0[0]);
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) == Ok::<Table, Stop>(seq![out[k]])
        && is_row_given(w.env, rows, names, aggs, read, only, groups[k], out[k]) by {
        let g = groups[k];
        assert(are_rows(g.rows, rows.len()) && g.values.len() == names.len());
        assert(within(at.part(3), top));
        let own = at.part(3).part(k as nat);
        lemma_group_row(w, rows, names, aggs, read, only, good, top, at.part(3).site, own, g);
        assert(f(k)->Ok_0 =~= seq![out[k]]);
    }
    super::lemma_each_one(n, f, out);
    assert(out.take(n as int) =~= out);
}

/// "One row per combination of keys: the keys and the aggregates." `values` says
/// what each of its key terms gives on a row, `read` what each aggregate reads of
/// it. With no keys all rows are one group, and `on_empty` says whether there is one
/// when there are no rows.
pub proof fn lemma_group_tells(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
)
    requires
        p matches means::Plan::Group { names, keys, aggs, max_groups, past, on_empty, .. } && {
            &&& names.len() == keys.terms.len()
            &&& max_groups is None
            &&& !(taken(w.env, keys.list) is Every)
            &&& keys.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && 0 <= k < keys.terms.len() ==> #[trigger] gives(
                    w,
                    keys.terms[k],
                    here,
                    values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len()
            &&& read_by(w, aggs, at, read)
        },
    ensures
        p matches means::Plan::Group { input, names, keys, aggs, on_empty, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|groups: Seq<Group>|
                #![trigger groups.len()]
                {
                    &&& out.len() == groups.len()
                    &&& if rows.len() == 0 && names.len() == 0 && on_empty is Some && taken(
                        w.env,
                        on_empty->Some_0,
                    ) is Row {
                        groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
                    } else {
                        is_grouped(rows, keys_by(w.env, keys, values), groups)
                    }
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_row_of(
                            w.env,
                            rows,
                            names,
                            aggs,
                            read,
                            groups[g],
                            #[trigger] out[g],
                        )
                },
        },
{
    let aggs = p->Group_aggs;
    let only = Seq::new(aggs.len(), |k: int| None::<spec_fn(Record) -> bool>);
    let good = |row: Record| true;
    assert(read_on(w, aggs, at, read, only, good)) by {
        assert forall|k: int| 0 <= k < aggs.len() implies is_plain(#[trigger] aggs[k])
            && aggs[k].condition is None by {
            assert(is_simple(aggs[k]));
        }
    }
    lemma_group_on(w, p, at, values, read, only, good);
    if let means::Plan::Group { input, names, keys, aggs, on_empty, .. } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let groups = choose|groups: Seq<Group>|
                #![trigger groups.len()]
                {
                    &&& out.len() == groups.len()
                    &&& if rows.len() == 0 && names.len() == 0 && on_empty is Some && taken(
                        w.env,
                        on_empty->Some_0,
                    ) is Row {
                        groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
                    } else {
                        is_grouped(rows, keys_by(w.env, keys, values), groups)
                    }
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_row_where(
                            w.env,
                            rows,
                            names,
                            aggs,
                            read,
                            only,
                            groups[g],
                            #[trigger] out[g],
                        )
                };
            assert forall|g: int| 0 <= g < groups.len() implies is_row_of(
                w.env,
                rows,
                names,
                aggs,
                read,
                groups[g],
                #[trigger] out[g],
            ) by {
                lemma_row_where_all(w.env, rows, names, aggs, read, only, groups[g], out[g]);
            }
            assert(groups.len() == out.len());
        }
    }
}

/// With no condition, each aggregate reads all the rows of its group.
proof fn lemma_row_where_all(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    of: Group,
    t: Tuple,
)
    requires
        only.len() == aggs.len(),
        forall|k: int| 0 <= k < aggs.len() ==> (#[trigger] only[k]) is None,
        is_row_where(e, rows, names, aggs, values, only, of, t),
    ensures
        is_row_of(e, rows, names, aggs, values, of, t),
{
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_said(
                e,
                aggs[k],
                rows,
                counted(rows, of.rows, only[k]),
                values[k],
                #[trigger] said[k],
            )) && t.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert forall|k: int| 0 <= k < aggs.len() implies is_said(
        e,
        aggs[k],
        rows,
        of.rows,
        values[k],
        #[trigger] said[k],
    ) by {
        assert(only[k] is None);
    }
    assert(said.len() == aggs.len());
}

/// With no key every row is in one group.
pub proof fn lemma_one_of_all(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
)
    requires
        rows.len() > 0,
        forall|row: Record| #[trigger] keys(row) == seq![Seq::<Value>::empty()],
        is_grouped(rows, keys, groups),
    ensures
        groups.len() == 1,
        forall|i: int| #[trigger] groups[0].rows.contains(i) <==> 0 <= i < rows.len(),
        groups[0].rows.no_duplicates(),
{
    let none = Seq::<Value>::empty();
    assert(keys(rows[0].row)[0] == none);
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] groups[g]).values == none by {
        let first = groups[g].rows[0];
        assert(keys(rows[first].row).contains(groups[g].values));
    }
    if groups.len() > 1 {
        assert(groups[0].values == none && groups[1].values == none);
    }
    assert(in_a_group(groups, keys(rows[0].row)[0]));
    assert(keys(rows[0].row).contains(none));
    assert forall|i: int| #[trigger] groups[0].rows.contains(i) <==> 0 <= i < rows.len() by {
        assert(groups[0].values == none);
        if 0 <= i < rows.len() {
            assert(keys(rows[i].row)[0] == none);
            assert(keys(rows[i].row).contains(none));
        }
    }
    let of = groups[0].rows;
    assert forall|i: int, j: int| 0 <= i < of.len() && 0 <= j < of.len() && i != j implies of[i]
        != of[j] by {
        assert(rises(of));
        if i < j {
            assert(of[i] < of[j]);
        } else {
            assert(of[j] < of[i]);
        }
    }
}

/// With no key a row has the one key of no values.
pub proof fn lemma_no_key(row: Record, values: spec_fn(Record) -> Seq<Value>)
    requires
        values(row) == Seq::<Value>::empty(),
    ensures
        keys_in(MissingKey::Same, ListKey::Whole, values(row)) == seq![Seq::<Value>::empty()],
{
    let none = Seq::<Value>::empty();
    let columns = none.map_values(|v: Value| choices(v, ListKey::Whole));
    assert(columns =~= Seq::<Seq<Value>>::empty());
    let ways = product(columns);
    assert(ways =~= seq![none]);
    assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
    reveal_with_fuel(different_keys, 2);
    assert(different_keys(ways) =~= seq![none]);
}

/// [`lemma_group_tells`] where the terms have their values only on rows of which
/// `good` holds, as it does of each row that the `group` reads. An aggregate may
/// have a condition: `only` says of a row whether it reads it.
pub proof fn lemma_group_on(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Group { names, keys, aggs, max_groups, past, on_empty, .. } && {
            &&& names.len() == keys.terms.len()
            &&& max_groups is None
            &&& !(taken(w.env, keys.list) is Every)
            &&& keys.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < keys.terms.len()
                    ==> #[trigger] gives(w, keys.terms[k], here, values(here.row)[k])
            &&& forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len()
            &&& read_on(w, aggs, at, read, only, good)
        },
        table(w, *p->Group_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Group { input, names, keys, aggs, on_empty, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|groups: Seq<Group>|
                #![trigger groups.len()]
                {
                    &&& out.len() == groups.len()
                    &&& if rows.len() == 0 && names.len() == 0 && on_empty is Some && taken(
                        w.env,
                        on_empty->Some_0,
                    ) is Row {
                        groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
                    } else {
                        is_grouped(rows, keys_by(w.env, keys, values), groups)
                    }
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_row_where(
                            w.env,
                            rows,
                            names,
                            aggs,
                            read,
                            only,
                            groups[g],
                            #[trigger] out[g],
                        )
                },
        },
{
    lemma_group_given(w, p, at, values, read, only, good);
    if let means::Plan::Group { input, names, keys, aggs, on_empty, .. } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let groups = choose|groups: Seq<Group>|
                #![trigger groups.len()]
                {
                    &&& out.len() == groups.len()
                    &&& if rows.len() == 0 && names.len() == 0 && on_empty is Some && taken(
                        w.env,
                        on_empty->Some_0,
                    ) is Row {
                        groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
                    } else {
                        is_grouped(rows, keys_by(w.env, keys, values), groups)
                    }
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_row_given(
                            w.env,
                            rows,
                            names,
                            aggs,
                            read,
                            only,
                            groups[g],
                            #[trigger] out[g],
                        )
                };
            assert forall|g: int| 0 <= g < groups.len() implies is_row_where(
                w.env,
                rows,
                names,
                aggs,
                read,
                only,
                groups[g],
                #[trigger] out[g],
            ) by {
                lemma_row_exact(w.env, rows, names, aggs, read, only, groups[g], out[g]);
            }
            assert(groups.len() == out.len());
        }
    }
}

/// Aggregates that are no estimates give what they say.
proof fn lemma_row_exact(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    of: Group,
    t: Tuple,
)
    requires
        forall|k: int| 0 <= k < aggs.len() ==> is_plain(#[trigger] aggs[k]),
        is_row_given(e, rows, names, aggs, values, only, of, t),
    ensures
        is_row_where(e, rows, names, aggs, values, only, of, t),
{
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_given(
                e,
                aggs[k],
                rows,
                counted(rows, of.rows, only[k]),
                values[k],
                #[trigger] said[k],
            )) && t.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert forall|k: int| 0 <= k < aggs.len() implies is_said(
        e,
        aggs[k],
        rows,
        counted(rows, of.rows, only[k]),
        values[k],
        #[trigger] said[k],
    ) by {
        assert(is_plain(aggs[k]));
    }
    assert(said.len() == aggs.len());
}

/// [`lemma_group_on`] where an aggregate may be an estimate.
pub proof fn lemma_group_given(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Group { names, keys, aggs, max_groups, past, on_empty, .. } && {
            &&& names.len() == keys.terms.len()
            &&& max_groups is None
            &&& !(taken(w.env, keys.list) is Every)
            &&& keys.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < keys.terms.len()
                    ==> #[trigger] gives(w, keys.terms[k], here, values(here.row)[k])
            &&& forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len()
            &&& read_given(w, aggs, at, read, only, good)
        },
        table(w, *p->Group_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Group { input, names, keys, aggs, on_empty, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|groups: Seq<Group>|
                #![trigger groups.len()]
                {
                    &&& out.len() == groups.len()
                    &&& if rows.len() == 0 && names.len() == 0 && on_empty is Some && taken(
                        w.env,
                        on_empty->Some_0,
                    ) is Row {
                        groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
                    } else {
                        is_grouped(rows, keys_by(w.env, keys, values), groups)
                    }
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_row_given(
                            w.env,
                            rows,
                            names,
                            aggs,
                            read,
                            only,
                            groups[g],
                            #[trigger] out[g],
                        )
                },
        },
{
    group_is(w, p, at);
    if let means::Plan::Group { input, names, keys, aggs, max_groups, past, on_empty } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let top = at.part(9);
            let by = keyed(w, keys);
            let of = keys_by(w.env, keys, values);
            assert(within(top, at));
            assert(within(top.part(0), at));
            lemma_rows_keys(w, keys, top.part(0), rows, values, good);
            lemma_wide_keys(w.env, keys, values);
            assert(by.terms.len() == keys.terms.len()) by {
                reveal(opentide_semantics::meaning::keyed);
                reveal(opentide_semantics::meaning::reads);
            }
            if rows.len() > 0 && names.len() == 0 {
                let here = top.part(0).on(0, rows[0].row);
                super::lemma_no_keys(by, here);
                assert(of(rows[0].row).map_values(|k: Seq<Value>| Some(k)).len() == 1);
            }
            lemma_group_node(
                w,
                rows,
                names,
                by,
                aggs,
                read,
                only,
                good,
                taken_if(w.env, past),
                taken_if(w.env, on_empty),
                at,
                top,
                of,
            );
        }
    }
}

/// The keys by some key options are distinct, and each has a value of each term.
pub(super) proof fn lemma_wide_keys(e: Env, of: means::Keyed, values: spec_fn(Record) -> Seq<Value>)
    requires
        forall|row: Record| (#[trigger] values(row)).len() == of.terms.len(),
    ensures
        forall|row: Record| distinct_keys(#[trigger] keys_by(e, of, values)(row)),
        forall|row: Record| all_wide(#[trigger] keys_by(e, of, values)(row), of.terms.len()),
{
    let missing = match of.missing {
        Some(missing) => taken(e, missing),
        None => MissingKey::Same,
    };
    assert forall|row: Record|
        distinct_keys(#[trigger] keys_by(e, of, values)(row)) && all_wide(
            keys_by(e, of, values)(row),
            of.terms.len(),
        ) by {
        lemma_keys_in(missing, taken(e, of.list), values(row));
    }
}

/// The keys of a row by these key options, where its terms give these values.
pub open spec fn keys_by(
    e: Env,
    of: means::Keyed,
    values: spec_fn(Record) -> Seq<Value>,
) -> spec_fn(Record) -> Seq<Seq<Value>> {
    let missing = match of.missing {
        Some(missing) => taken(e, missing),
        None => MissingKey::Same,
    };
    |row: Record| keys_in(missing, taken(e, of.list), values(row))
}

// ---- The first of each group
/// Whether these are at most `n` of some rows, each once: all of them when there are
/// no more.
pub open spec fn is_some_of(picked: Seq<int>, of: Seq<int>, n: nat) -> bool {
    &&& picked.len() == if n < of.len() {
        n
    } else {
        of.len()
    }
    &&& forall|i: int| 0 <= i < picked.len() ==> of.contains(#[trigger] picked[i])
    &&& forall|i: int, j: int|
        0 <= i < j < picked.len() ==> #[trigger] picked[i] != #[trigger] picked[j]
}

/// How many rows a `keep` with no order takes of a group: with no order all are tied, so one that
/// keeps what is tied with the last takes each.
pub open spec fn as_many(ties: KeepTies, n: nat, len: nat) -> nat {
    if ties is All && n > 0 {
        len
    } else {
        n
    }
}

/// "`n` rows of each group" where nothing orders them: as many as `n` of the rows of
/// each key, which the engine picks, one key after the other.
pub proof fn lemma_keep_each_tells(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        p matches means::Plan::Keep { per, order, ties, past, .. } && {
            &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& !(taken(w.env, per.list) is Every)
            &&& per.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && 0 <= k < per.terms.len() ==> #[trigger] gives(
                    w,
                    per.terms[k],
                    here,
                    values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] values(row)).len() == per.terms.len()
        },
    ensures
        p matches means::Plan::Keep { input, n, per, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|
                groups: Seq<Group>,
                picked: Seq<Seq<int>>,
            |
                #![trigger groups.len(), picked.len()]
                {
                    &&& is_grouped(rows, keys_by(w.env, per, values), groups)
                    &&& picked.len() == groups.len()
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_some_of(
                            #[trigger] picked[g],
                            groups[g].rows,
                            taken(w.env, n),
                        )
                    &&& out == those(rows, picked.flatten())
                },
        },
{
    lemma_keep_ties_tells(w, p, at, values);
}

/// [`lemma_keep_each_tells`] where the terms of `per` have their values only on rows
/// of which `good` holds, as it does of each row that the `keep` reads.
pub proof fn lemma_keep_each_on(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Keep { per, order, ties, past, .. } && {
            &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& !(taken(w.env, per.list) is Every)
            &&& per.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < per.terms.len() ==> #[trigger] gives(
                    w,
                    per.terms[k],
                    here,
                    values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] values(row)).len() == per.terms.len()
        },
        table(w, *p->Keep_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Keep { input, n, per, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|
                groups: Seq<Group>,
                picked: Seq<Seq<int>>,
            |
                #![trigger groups.len(), picked.len()]
                {
                    &&& is_grouped(rows, keys_by(w.env, per, values), groups)
                    &&& picked.len() == groups.len()
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_some_of(
                            #[trigger] picked[g],
                            groups[g].rows,
                            taken(w.env, n),
                        )
                    &&& out == those(rows, picked.flatten())
                },
        },
{
    lemma_keep_ties_on(w, p, at, values, good);
}

/// The same whatever it does with what is tied, which without an order is every row of a key.
pub proof fn lemma_keep_ties_tells(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        p matches means::Plan::Keep { per, order, ties, past, .. } && {
            &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& !(taken(w.env, per.list) is Every)
            &&& per.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && 0 <= k < per.terms.len() ==> #[trigger] gives(
                    w,
                    per.terms[k],
                    here,
                    values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] values(row)).len() == per.terms.len()
        },
    ensures
        p matches means::Plan::Keep { input, n, per, ties, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|
                groups: Seq<Group>,
                picked: Seq<Seq<int>>,
            |
                #![trigger groups.len(), picked.len()]
                {
                    &&& is_grouped(rows, keys_by(w.env, per, values), groups)
                    &&& picked.len() == groups.len()
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_some_of(
                            #[trigger] picked[g],
                            groups[g].rows,
                            as_many(taken(w.env, ties), taken(w.env, n), rows.len()),
                        )
                    &&& out == those(rows, picked.flatten())
                },
        },
{
    lemma_keep_ties_on(w, p, at, values, |row: Record| true);
}

/// [`lemma_keep_ties_tells`] where the terms of `per` have their values only on rows of which
/// `good` holds, as it does of each row that the `keep` reads.
pub proof fn lemma_keep_ties_on(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Keep { per, order, ties, past, .. } && {
            &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& !(taken(w.env, per.list) is Every)
            &&& per.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < per.terms.len() ==> #[trigger] gives(
                    w,
                    per.terms[k],
                    here,
                    values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] values(row)).len() == per.terms.len()
        },
        table(w, *p->Keep_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Keep { input, n, per, ties, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|
                groups: Seq<Group>,
                picked: Seq<Seq<int>>,
            |
                #![trigger groups.len(), picked.len()]
                {
                    &&& is_grouped(rows, keys_by(w.env, per, values), groups)
                    &&& picked.len() == groups.len()
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_some_of(
                            #[trigger] picked[g],
                            groups[g].rows,
                            as_many(taken(w.env, ties), taken(w.env, n), rows.len()),
                        )
                    &&& out == those(rows, picked.flatten())
                },
        },
{
    keep_is(w, p, at);
    if let means::Plan::Keep { input, n, per, order, ties, past } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let top = at.part(9);
            let by = keyed(w, per);
            let none = ordering(w, order);
            assert(none =~= Seq::<By>::empty()) by {
                reveal(opentide_semantics::meaning::ordering);
                reveal(opentide_semantics::meaning::by);
            }
            assert(within(top.part(0), at));
            lemma_rows_keys(w, per, top.part(0), rows, values, good);
            lemma_wide_keys(w.env, per, values);
            let keys = keys_by(w.env, per, values);
            let most = as_many(taken(w.env, ties), taken(w.env, n), rows.len());
            lemma_keep_node(w.env, rows, most, by, top, keys);
            if taken(w.env, ties) is All {
                lemma_keep_tied(w.env, rows, taken(w.env, n), by, top, keys);
            }
        }
    }
}

// ---- A `keep` as a whole
/// Some rows in an order of no keys stand as the engine picks them.
pub(super) proof fn lemma_unordered(e: Env, table: Table, members: Seq<int>, at: Scope)
    ensures
        ordered(e, Seq::empty(), table, members, at) == Ok::<Seq<Placed>, Stop>(
            in_picked_order(e, table, members, at).map_values(
                |r: int| Placed { row: r, place: Seq::empty() },
            ),
        ),
{
    let turn = in_picked_order(e, table, members, at);
    let len = turn.len();
    let by = Seq::<By>::empty();
    let place = |k: int|
        match place_of(by, at.on(turn[k] as nat, table[turn[k]].row)) {
            Ok(place) => Ok(seq![Placed { row: turn[k], place }]),
            Err(stop) => Err(stop),
        };
    let found = turn.map_values(|r: int| Placed { row: r, place: Seq::empty() });
    assert forall|k: int| 0 <= k < len implies #[trigger] place(k) == Ok::<Seq<Placed>, Stop>(
        seq![found[k]],
    ) by {
        let here = at.on(turn[k] as nat, table[turn[k]].row);
        assert(by.map_values(|b: By| b.term) =~= Seq::empty());
        assert(as_keys(Seq::<Value>::empty()) =~= Seq::empty());
        assert(place_of(by, here) == Ok::<Seq<Key>, Stop>(Seq::empty()));
    }
    super::lemma_each_one(len, place, found);
    let tied = |a: Placed, b: Placed| places(by, a.place, b.place, by.len());
    assert forall|a: Placed, b: Placed| !(#[trigger] tied(a, b) is After) by {
        reveal_with_fuel(places, 1);
    }
    super::lemma_sorted_tied(found, tied);
    assert(found.take(len as int) =~= found);
    assert(each_row(len, place) == Ok::<Seq<Placed>, Stop>(found));
    assert(sorted(found, tied) == found);
}

/// The first `n` of the rows of a group, in the order the engine picks.
spec fn first_of(e: Env, table: Table, members: Seq<int>, at: Scope, n: nat) -> Seq<int> {
    let turn = in_picked_order(e, table, members, at);
    if turn.len() <= n {
        turn
    } else {
        turn.take(n as int)
    }
}

/// They are as many as `n` of the group's rows, each once.
proof fn lemma_first_of(e: Env, table: Table, members: Seq<int>, at: Scope, n: nat)
    requires
        are_rows(members, table.len()),
    ensures
        is_some_of(first_of(e, table, members, at, n), members, n),
{
    lemma_picked_rows(e, table, members, at);
    let turn = in_picked_order(e, table, members, at);
    let got = first_of(e, table, members, at, n);
    assert forall|i: int| 0 <= i < got.len() implies members.contains(#[trigger] got[i]) by {
        assert(got[i] == turn[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < got.len() implies #[trigger] got[i]
        != #[trigger] got[j] by {
        assert(got[i] == turn[i] && got[j] == turn[j]);
    }
}

/// Rows with no place, one group after the other.
proof fn lemma_each_group(f: spec_fn(int) -> Fate<Seq<Placed>>, picked: Seq<Seq<int>>, k: nat)
    requires
        k <= picked.len(),
        forall|g: int|
            0 <= g < picked.len() ==> #[trigger] f(g) == Ok::<Seq<Placed>, Stop>(
                picked[g].map_values(|r: int| Placed { row: r, place: Seq::empty() }),
            ),
    ensures
        each_row(k, f) matches Ok(of) && of.map_values(|p: Placed| p.row) == picked.take(
            k as int,
        ).flatten(),
    decreases k,
{
    if k == 0 {
        assert(picked.take(0) =~= Seq::<Seq<int>>::empty());
        assert(Seq::<Placed>::empty().map_values(|p: Placed| p.row) =~= Seq::<int>::empty());
    } else {
        let g = k - 1;
        lemma_each_group(f, picked, g as nat);
        let before = each_row(g as nat, f)->Ok_0;
        let more = picked[g].map_values(|r: int| Placed { row: r, place: Seq::empty() });
        assert(f(g) == Ok::<Seq<Placed>, Stop>(more));
        picked.take(g).lemma_flatten_push(picked[g]);
        assert(picked.take(k as int) =~= picked.take(g).push(picked[g]));
        assert((before + more).map_values(|p: Placed| p.row) =~= before.map_values(
            |p: Placed| p.row,
        ) + picked[g]);
    }
}

/// What a `keep` with no order takes of its `g`th group.
spec fn keep_step(e: Env, rows: Table, n: nat, at: Scope, groups: Seq<Group>) -> spec_fn(
    int,
) -> Fate<Seq<Placed>> {
    |g: int|
        match ordered(e, Seq::empty(), rows, groups[g].rows, at.part(1)) {
            Err(stop) => Err(stop),
            Ok(turn) => if turn.len() <= n {
                Ok(turn)
            } else {
                Ok(turn.take(n as int))
            },
        }
}

/// The rows that the engine picks of each group.
spec fn chosen_of(e: Env, rows: Table, n: nat, at: Scope, groups: Seq<Group>) -> Seq<Seq<int>> {
    Seq::new(groups.len(), |g: int| first_of(e, rows, groups[g].rows, at.part(1), n))
}

/// The step of each group takes the rows that are chosen of it.
proof fn lemma_keep_chosen(
    e: Env,
    rows: Table,
    n: nat,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
)
    requires
        is_grouped(rows, keys, groups),
    ensures
        forall|g: int|
            0 <= g < groups.len() ==> #[trigger] keep_step(e, rows, n, at, groups)(g) == Ok::<
                Seq<Placed>,
                Stop,
            >(
                chosen_of(e, rows, n, at, groups)[g].map_values(
                    |r: int| Placed { row: r, place: Seq::empty() },
                ),
            ),
        forall|g: int|
            0 <= g < groups.len() ==> is_some_of(
                #[trigger] chosen_of(e, rows, n, at, groups)[g],
                groups[g].rows,
                n,
            ),
{
    let chosen = chosen_of(e, rows, n, at, groups);
    let f = keep_step(e, rows, n, at, groups);
    assert forall|g: int| 0 <= g < groups.len() implies #[trigger] f(g) == Ok::<Seq<Placed>, Stop>(
        chosen[g].map_values(|r: int| Placed { row: r, place: Seq::empty() }),
    ) by {
        let members = groups[g].rows;
        lemma_members(rows, keys, groups, g);
        lemma_unordered(e, rows, members, at.part(1));
        assert(f(g)->Ok_0 =~= chosen[g].map_values(
            |r: int| Placed { row: r, place: Seq::empty() },
        ));
    }
    assert forall|g: int| 0 <= g < groups.len() implies is_some_of(
        #[trigger] chosen[g],
        groups[g].rows,
        n,
    ) by {
        lemma_members(rows, keys, groups, g);
        lemma_first_of(e, rows, groups[g].rows, at.part(1), n);
    }
}

/// The table of a `keep` with no order: of each group, rows that the engine picks.
proof fn lemma_keep_node(
    e: Env,
    rows: Table,
    n: nat,
    by: KeyedBy,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
)
    requires
        forall|i: int|
            #![trigger rows[i]]
            0 <= i < rows.len() ==> row_keys(by, at.part(0).on(i as nat, rows[i].row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(keys(rows[i].row).map_values(|k: Seq<Value>| Some(k))),
        forall|row: Record| distinct_keys(#[trigger] keys(row)),
    ensures
        nodes::keep(e, rows, n, by, Seq::empty(), KeepTies::Pick, PastKeep::Cut, at) matches Ok(out)
            && exists|groups: Seq<Group>, picked: Seq<Seq<int>>|
            #![trigger groups.len(), picked.len()]
            {
                &&& is_grouped(rows, keys, groups)
                &&& picked.len() == groups.len()
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_some_of(#[trigger] picked[g], groups[g].rows, n)
                &&& out == those(rows, picked.flatten())
            },
{
    reveal(nodes::keep);
    lemma_all_grouped(by, rows, at.part(0), keys);
    let found = grouped_by(by, rows, at.part(0), rows.len())->Ok_0;
    let groups = found.groups;
    let chosen = chosen_of(e, rows, n, at, groups);
    let f = keep_step(e, rows, n, at, groups);
    lemma_keep_chosen(e, rows, n, at, keys, groups);
    lemma_each_group(f, chosen, groups.len());
    assert(chosen.take(groups.len() as int) =~= chosen);
    let kept = each_row(groups.len(), f)->Ok_0;
    lemma_keep_groups(e, rows, n, by, at, found, f);
    assert(those(rows, found.alone) =~= Seq::<Tuple>::empty());
    let out = those(rows, chosen.flatten());
    assert(Seq::<Tuple>::empty() + out =~= out);
    assert(groups.len() == chosen.len());
}

/// The node takes its groups one by one.
proof fn lemma_keep_groups(
    e: Env,
    rows: Table,
    n: nat,
    by: KeyedBy,
    at: Scope,
    found: Groups,
    f: spec_fn(int) -> Fate<Seq<Placed>>,
)
    requires
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(found),
        forall|g: int|
            0 <= g < found.groups.len() ==> #[trigger] f(g) == (match ordered(
                e,
                Seq::empty(),
                rows,
                found.groups[g].rows,
                at.part(1),
            ) {
                Err(stop) => Err(stop),
                Ok(turn) => if turn.len() <= n {
                    Ok(turn)
                } else {
                    Ok(turn.take(n as int))
                },
            }),
        each_row(found.groups.len(), f) is Ok,
    ensures
        nodes::keep(e, rows, n, by, Seq::empty(), KeepTies::Pick, PastKeep::Cut, at) == Ok::<
            Table,
            Stop,
        >(
            those(rows, found.alone) + those(
                rows,
                each_row(found.groups.len(), f)->Ok_0.map_values(|p: Placed| p.row),
            ),
        ),
{
    hide(grouped_by);
    hide(ordered);
    reveal(nodes::keep);
    broadcast use lemma_same_rows;

}

/// Some different numbers of rows are no more than the rows.
pub proof fn lemma_no_more(members: Seq<int>, len: nat)
    requires
        are_rows(members, len),
    ensures
        members.len() <= len,
{
    let all = vstd::set_lib::set_int_range(0, len as int);
    vstd::set_lib::lemma_int_range(0, len as int);
    members.unique_seq_to_set();
    assert(members.to_set().subset_of(all));
    vstd::set_lib::lemma_len_subset(members.to_set(), all);
}

/// With no order all rows of a group are tied: a `keep` that keeps what is tied with the last is
/// one of all rows.
proof fn lemma_keep_tied(
    e: Env,
    rows: Table,
    n: nat,
    by: KeyedBy,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
)
    requires
        forall|i: int|
            #![trigger rows[i]]
            0 <= i < rows.len() ==> row_keys(by, at.part(0).on(i as nat, rows[i].row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(keys(rows[i].row).map_values(|k: Seq<Value>| Some(k))),
        forall|row: Record| distinct_keys(#[trigger] keys(row)),
    ensures
        nodes::keep(e, rows, n, by, Seq::empty(), KeepTies::All, PastKeep::Cut, at) == nodes::keep(
            e,
            rows,
            as_many(KeepTies::All, n, rows.len()),
            by,
            Seq::empty(),
            KeepTies::Pick,
            PastKeep::Cut,
            at,
        ),
{
    lemma_all_grouped(by, rows, at.part(0), keys);
    let found = grouped_by(by, rows, at.part(0), rows.len())->Ok_0;
    assert forall|g: int| 0 <= g < found.groups.len() implies is_turn(
        #[trigger] ordered(e, Seq::empty(), rows, found.groups[g].rows, at.part(1)),
        rows.len(),
    ) by {
        let members = found.groups[g].rows;
        lemma_members(rows, keys, found.groups, g);
        lemma_no_more(members, rows.len());
        lemma_unordered(e, rows, members, at.part(1));
        lemma_picked_rows(e, rows, members, at.part(1));
    }
    lemma_tied_node(e, rows, n, by, at, found);
}

/// Whether some rows are put in an order, and are no more than `most`.
spec fn is_turn(turn: Fate<Seq<Placed>>, most: nat) -> bool {
    turn matches Ok(of) && of.len() <= most
}

/// The two nodes take the same of each group.
proof fn lemma_tied_node(e: Env, rows: Table, n: nat, by: KeyedBy, at: Scope, found: Groups)
    requires
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(found),
        forall|g: int|
            0 <= g < found.groups.len() ==> is_turn(
                #[trigger] ordered(e, Seq::empty(), rows, found.groups[g].rows, at.part(1)),
                rows.len(),
            ),
    ensures
        nodes::keep(e, rows, n, by, Seq::empty(), KeepTies::All, PastKeep::Cut, at) == nodes::keep(
            e,
            rows,
            as_many(KeepTies::All, n, rows.len()),
            by,
            Seq::empty(),
            KeepTies::Pick,
            PastKeep::Cut,
            at,
        ),
{
    hide(grouped_by);
    hide(ordered);
    reveal(nodes::keep);
    reveal_with_fuel(places, 1);
    broadcast use {lemma_same_rows, super::windowed::lemma_filter_all};

}

/// With `missing_key` of `same` and each list a value, a row has one key: its values.
pub proof fn lemma_one_key_in(values: Seq<Value>)
    ensures
        keys_in(MissingKey::Same, ListKey::Whole, values) == seq![super::windowed::ones(values)],
{
    super::windowed::lemma_whole_ways(ListKey::Whole, values);
    super::windowed::lemma_one_key(super::windowed::ones(values));
}

} // verus!
