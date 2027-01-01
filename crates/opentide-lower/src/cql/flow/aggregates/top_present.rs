//! The `group` of `top()`, which drops a row that lacks a field: its groups are those of the
//! events that have every field.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{as_keys, different_keys, lacks, product};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind, ListKey, MissingKey};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates;
#[cfg(verus_keep_ghost)]
use super::super::{Shape, events, fit};
#[cfg(verus_keep_ghost)]
use super::groups::{can_group, key_values, lemma_one_way, text_keys};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{is_grouped, keys_in};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// Whether a row has a text for each field.
pub open spec fn has_texts(g: Ground, s: Shape, fields: Seq<Text>) -> spec_fn(Tuple) -> bool {
    |t: Tuple| !lacks(key_values(g, s, fields, t.row))
}

/// The keys of a row of a grouping that drops a row without one.
pub open spec fn dropping_keys(g: Ground, s: Shape, fields: Seq<Text>) -> spec_fn(Record) -> Seq<
    Seq<Value>,
> {
    |r: Record| keys_in(MissingKey::Drop, ListKey::Whole, key_values(g, s, fields, r))
}

/// Where the rows that a filter keeps stand: a filter of a table and of what is made of each
/// row keeps the same places, in their order.
pub(super) proof fn lemma_kept_at<B>(
    rows: Table,
    has: spec_fn(Tuple) -> bool,
    of: spec_fn(Tuple) -> B,
    stays: spec_fn(B) -> bool,
) -> (at: Seq<int>)
    requires
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] has(rows[i]) == stays(of(rows[i])),
    ensures
        at.len() == rows.filter(has).len(),
        rows.map_values(of).filter(stays).len() == at.len(),
        forall|k: int|
            0 <= k < at.len() ==> 0 <= #[trigger] at[k] < rows.len() && has(rows[at[k]])
                && rows.filter(has)[k] == rows[at[k]] && rows.map_values(of).filter(stays)[k] == of(
                rows[at[k]],
            ),
        forall|k: int, h: int| 0 <= k < h < at.len() ==> #[trigger] at[k] < #[trigger] at[h],
        forall|i: int| 0 <= i < rows.len() && has(#[trigger] rows[i]) ==> at.contains(i),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() == 0 {
        assert(rows.map_values(of) =~= Seq::<B>::empty());
        Seq::<int>::empty()
    } else {
        let rest = rows.drop_last();
        let last = rows.len() - 1;
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] has(rest[i]) == stays(
            of(rest[i]),
        ) by {
            assert(rest[i] == rows[i]);
        }
        let before = lemma_kept_at(rest, has, of, stays);
        assert(rows.map_values(of).drop_last() =~= rest.map_values(of));
        assert(rows.map_values(of).last() == of(rows[last]));
        assert(has(rows[last]) == stays(of(rows[last])));
        let at = if has(rows[last]) {
            before.push(last)
        } else {
            before
        };
        assert forall|k: int| 0 <= k < at.len() implies 0 <= #[trigger] at[k] < rows.len() && has(
            rows[at[k]],
        ) && rows.filter(has)[k] == rows[at[k]] && rows.map_values(of).filter(stays)[k] == of(
            rows[at[k]],
        ) by {
            if k < before.len() {
                assert(at[k] == before[k]);
                assert(rest[before[k]] == rows[before[k]]);
            }
        }
        assert forall|i: int| 0 <= i < rows.len() && has(#[trigger] rows[i]) implies at.contains(
            i,
        ) by {
            if i < last {
                assert(rest[i] == rows[i]);
                let k = choose|k: int| 0 <= k < before.len() && before[k] == i;
                assert(at[k] == i);
            } else {
                assert(at[at.len() - 1] == i);
            }
        }
        at
    }
}

/// A row that has the texts has the one key of them, and any other row has none.
proof fn lemma_one_dropping(g: Ground, s: Shape, fields: Seq<Text>, row: Record)
    requires
        forall|f: int|
            0 <= f < fields.len() ==> one(#[trigger] key_values(g, s, fields, row)[f])
                == key_values(g, s, fields, row)[f],
    ensures
        dropping_keys(g, s, fields)(row) == if lacks(key_values(g, s, fields, row)) {
            Seq::<Seq<Value>>::empty()
        } else {
            text_keys(g, s, fields)(row)
        },
{
    reveal_with_fuel(Seq::filter, 2);
    let values = key_values(g, s, fields, row);
    lemma_one_way(values);
    assert(seq![values].drop_last() =~= Seq::<Seq<Value>>::empty());
}

/// Where the rows that stay stand among all the rows, and what keys each row has.
spec fn stands(
    rows: Table,
    has: spec_fn(Tuple) -> bool,
    under: spec_fn(Record) -> Seq<Seq<Value>>,
    over: spec_fn(Record) -> Seq<Seq<Value>>,
    at: Seq<int>,
    groups: Seq<opentide_semantics::keys::Group>,
) -> bool {
    &&& is_grouped(rows, under, groups)
    &&& at.len() == rows.filter(has).len()
    &&& forall|k: int|
        0 <= k < at.len() ==> 0 <= #[trigger] at[k] < rows.len() && has(rows[at[k]]) && rows.filter(
            has,
        )[k] == rows[at[k]]
    &&& forall|k: int, h: int| 0 <= k < h < at.len() ==> #[trigger] at[k] < #[trigger] at[h]
    &&& forall|i: int| 0 <= i < rows.len() && has(#[trigger] rows[i]) ==> at.contains(i)
    &&& forall|i: int|
        0 <= i < rows.len() ==> #[trigger] under(rows[i].row) == if has(rows[i]) {
            over(rows[i].row)
        } else {
            Seq::<Seq<Value>>::empty()
        }
}

/// The place of a row among those that stay.
spec fn place_in(at: Seq<int>, i: int) -> int {
    choose|k: int| 0 <= k < at.len() && at[k] == i
}

/// The same groups, each member at its place among the rows that stay.
spec fn placed_groups(groups: Seq<opentide_semantics::keys::Group>, at: Seq<int>) -> Seq<
    opentide_semantics::keys::Group,
> {
    Seq::new(
        groups.len(),
        |n: int|
            opentide_semantics::keys::Group {
                values: groups[n].values,
                rows: groups[n].rows.map_values(|i: int| place_in(at, i)),
            },
    )
}

/// Each member of a group is a row that stays, at its place.
proof fn lemma_member(
    rows: Table,
    has: spec_fn(Tuple) -> bool,
    under: spec_fn(Record) -> Seq<Seq<Value>>,
    over: spec_fn(Record) -> Seq<Seq<Value>>,
    at: Seq<int>,
    groups: Seq<opentide_semantics::keys::Group>,
    n: int,
    m: int,
)
    requires
        stands(rows, has, under, over, at, groups),
        0 <= n < groups.len(),
        0 <= m < groups[n].rows.len(),
    ensures
        ({
            let i = groups[n].rows[m];
            &&& 0 <= i < rows.len()
            &&& has(rows[i])
            &&& 0 <= place_in(at, i) < at.len()
            &&& at[place_in(at, i)] == i
            &&& placed_groups(groups, at)[n].rows[m] == place_in(at, i)
        }),
{
    let i = groups[n].rows[m];
    assert(groups[n].rows.contains(i));
    assert(0 <= i < rows.len());
    let keys = under(rows[i].row);
    assert(crate::told::groups::has_key(keys, groups[n].values));
    assert(keys.len() > 0);
    assert(has(rows[i]));
    assert(at.contains(i));
}

proof fn lemma_placed_rise(
    rows: Table,
    has: spec_fn(Tuple) -> bool,
    under: spec_fn(Record) -> Seq<Seq<Value>>,
    over: spec_fn(Record) -> Seq<Seq<Value>>,
    at: Seq<int>,
    groups: Seq<opentide_semantics::keys::Group>,
)
    requires
        stands(rows, has, under, over, at, groups),
    ensures
        forall|n: int|
            0 <= n < groups.len() ==> (#[trigger] placed_groups(groups, at)[n]).rows.len() > 0
                && crate::told::groups::rises(placed_groups(groups, at)[n].rows),
{
    let made = placed_groups(groups, at);
    assert forall|n: int| 0 <= n < groups.len() implies (#[trigger] made[n]).rows.len() > 0
        && crate::told::groups::rises(made[n].rows) by {
        assert(groups[n].rows.len() > 0);
        assert(crate::told::groups::rises(groups[n].rows));
        assert forall|a: int, b: int|
            0 <= a < b < made[n].rows.len() implies #[trigger] made[n].rows[a]
            < #[trigger] made[n].rows[b] by {
            lemma_member(rows, has, under, over, at, groups, n, a);
            lemma_member(rows, has, under, over, at, groups, n, b);
            let x = groups[n].rows[a];
            let y = groups[n].rows[b];
            assert(x < y);
            let (px, py) = (place_in(at, x), place_in(at, y));
            if px > py {
                assert(at[py] < at[px]);
            }
        }
    }
}

proof fn lemma_placed_members(
    rows: Table,
    has: spec_fn(Tuple) -> bool,
    under: spec_fn(Record) -> Seq<Seq<Value>>,
    over: spec_fn(Record) -> Seq<Seq<Value>>,
    at: Seq<int>,
    groups: Seq<opentide_semantics::keys::Group>,
    n: int,
    k: int,
)
    requires
        stands(rows, has, under, over, at, groups),
        0 <= n < groups.len(),
    ensures
        placed_groups(groups, at)[n].rows.contains(k) <==> 0 <= k < rows.filter(has).len()
            && crate::told::groups::has_key(over(rows.filter(has)[k].row), groups[n].values),
{
    let made = placed_groups(groups, at);
    let kept = rows.filter(has);
    if made[n].rows.contains(k) {
        let m = choose|m: int| 0 <= m < made[n].rows.len() && made[n].rows[m] == k;
        lemma_member(rows, has, under, over, at, groups, n, m);
        let i = groups[n].rows[m];
        assert(groups[n].rows.contains(i));
        assert(under(rows[i].row) == over(rows[i].row));
        assert(kept[k] == rows[i]);
    }
    if 0 <= k < kept.len() && crate::told::groups::has_key(over(kept[k].row), groups[n].values) {
        let i = at[k];
        assert(kept[k] == rows[i]);
        assert(under(rows[i].row) == over(rows[i].row));
        assert(groups[n].rows.contains(i));
        let m = choose|m: int| 0 <= m < groups[n].rows.len() && groups[n].rows[m] == i;
        lemma_member(rows, has, under, over, at, groups, n, m);
        let p = place_in(at, i);
        if p < k {
            assert(at[p] < at[k]);
        }
        if p > k {
            assert(at[k] < at[p]);
        }
        assert(made[n].rows[m] == k);
    }
}

/// The same groups over the rows that stay: a row has the keys that it had where it stays,
/// and had none where it goes.
proof fn lemma_regrouped_places(
    rows: Table,
    has: spec_fn(Tuple) -> bool,
    under: spec_fn(Record) -> Seq<Seq<Value>>,
    over: spec_fn(Record) -> Seq<Seq<Value>>,
    at: Seq<int>,
    groups: Seq<opentide_semantics::keys::Group>,
) -> (made: Seq<opentide_semantics::keys::Group>)
    requires
        stands(rows, has, under, over, at, groups),
    ensures
        is_grouped(rows.filter(has), over, made),
        made.len() == groups.len(),
        forall|k: int|
            0 <= k < made.len() ==> (#[trigger] made[k]).values == groups[k].values
                && made[k].rows.len() == groups[k].rows.len(),
{
    let made = placed_groups(groups, at);
    let kept = rows.filter(has);
    lemma_placed_rise(rows, has, under, over, at, groups);
    assert forall|a: int, b: int| 0 <= a < b < made.len() implies as_keys(
        (#[trigger] made[a]).values,
    ) != as_keys((#[trigger] made[b]).values) by {
        assert(as_keys(groups[a].values) != as_keys(groups[b].values));
    }
    assert forall|n: int, k: int| 0 <= n < made.len() implies (#[trigger] made[n].rows.contains(k)
        <==> 0 <= k < kept.len() && crate::told::groups::has_key(
        over(kept[k].row),
        made[n].values,
    )) by {
        lemma_placed_members(rows, has, under, over, at, groups, n, k);
    }
    assert forall|i: int, j: int|
        0 <= i < kept.len() && 0 <= j < over(
            kept[i].row,
        ).len() implies crate::told::groups::in_a_group(made, #[trigger] over(kept[i].row)[j]) by {
        let r = at[i];
        assert(kept[i] == rows[r]);
        assert(under(rows[r].row) == over(rows[r].row));
        assert(crate::told::groups::in_a_group(groups, under(rows[r].row)[j]));
        let n = choose|n: int|
            0 <= n < groups.len() && as_keys((#[trigger] groups[n]).values) == as_keys(
                under(rows[r].row)[j],
            );
        assert(made[n].values == groups[n].values);
    }
    assert forall|n: int| 0 <= n < made.len() implies over(
        kept[(#[trigger] made[n]).rows[0]].row,
    ).contains(made[n].values) by {
        assert(groups[n].rows.len() > 0);
        lemma_member(rows, has, under, over, at, groups, n, 0);
        let i = groups[n].rows[0];
        assert(kept[place_in(at, i)] == rows[i]);
        assert(under(rows[i].row) == over(rows[i].row));
        assert(under(rows[i].row).contains(groups[n].values));
    }
    made
}

/// The groups of a grouping that drops rows are the groups of the rows that have the texts,
/// at their places among those: and the events of those rows are the events that `top()`
/// counts.
pub proof fn lemma_top_present(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<opentide_semantics::keys::Group>,
) -> (made: Seq<opentide_semantics::keys::Group>)
    requires
        can_group(fields),
        is_grouped(rows, dropping_keys(g, s, fields), groups),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
        forall|i: int, f: int|
            0 <= i < rows.len() && 0 <= f < fields.len() ==> {
                let read = #[trigger] events(g, s, rows)[i](fields[f]);
                &&& one_string(read)
                &&& key_values(g, s, fields, rows[i].row)[f] == cast(
                    read,
                    Kind::Str,
                    None,
                    Fraction::Cut,
                )
                &&& (key_values(g, s, fields, rows[i].row)[f] is Missing) == (read is Missing)
                &&& one(key_values(g, s, fields, rows[i].row)[f]) == key_values(
                    g,
                    s,
                    fields,
                    rows[i].row,
                )[f]
            },
    ensures
        ({
            let kept = rows.filter(has_texts(g, s, fields));
            &&& is_grouped(kept, text_keys(g, s, fields), made)
            &&& forall|i: int| 0 <= i < kept.len() ==> fit(g, s, (#[trigger] kept[i]).row)
            &&& events(g, s, kept) == aggregates::present_in(events(g, s, rows), fields)
        }),
        made.len() == groups.len(),
        forall|k: int|
            0 <= k < made.len() ==> (#[trigger] made[k]).values == groups[k].values
                && made[k].rows.len() == groups[k].rows.len(),
{
    let has = has_texts(g, s, fields);
    let of = |t: Tuple| crate::cql::flow::event_of(g, s.query, s.cols, t.row);
    let stays = |e: crate::cql::stages::Event| aggregates::has_all(e, fields);
    assert(events(g, s, rows) =~= rows.map_values(of));
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] has(rows[i]) == stays(
        of(rows[i]),
    ) by {
        let values = key_values(g, s, fields, rows[i].row);
        let read = events(g, s, rows)[i];
        assert(read == of(rows[i]));
        if has(rows[i]) {
            assert forall|f: int| 0 <= f < fields.len() implies crate::cql::stages::there(
                read(#[trigger] fields[f]),
            ) by {
                assert(!(values[f] is Missing));
            }
        }
        if stays(of(rows[i])) {
            if lacks(values) {
                let f = choose|f: int| 0 <= f < values.len() && (#[trigger] values[f]) is Missing;
                assert(crate::cql::stages::there(read(fields[f])));
            }
        }
    }
    let at = lemma_kept_at(rows, has, of, stays);
    let kept = rows.filter(has);
    assert(events(g, s, kept) =~= rows.map_values(of).filter(stays)) by {
        assert forall|k: int| 0 <= k < kept.len() implies #[trigger] events(g, s, kept)[k]
            == rows.map_values(of).filter(stays)[k] by {
            assert(kept[k] == rows[at[k]]);
            assert(events(g, s, kept)[k] == of(kept[k]));
        }
    }
    assert forall|i: int| 0 <= i < kept.len() implies fit(g, s, (#[trigger] kept[i]).row) by {
        assert(kept[i] == rows[at[i]]);
    }
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] dropping_keys(g, s, fields)(
        rows[i].row,
    ) == if has(rows[i]) {
        text_keys(g, s, fields)(rows[i].row)
    } else {
        Seq::<Seq<Value>>::empty()
    } by {
        assert forall|f: int| 0 <= f < fields.len() implies one(
            #[trigger] key_values(g, s, fields, rows[i].row)[f],
        ) == key_values(g, s, fields, rows[i].row)[f] by {
            let read = events(g, s, rows)[i](fields[f]);
        }
        lemma_one_dropping(g, s, fields, rows[i].row);
    }
    let under = dropping_keys(g, s, fields);
    let over = text_keys(g, s, fields);
    let made = lemma_regrouped_places(rows, has, under, over, at, groups);
    made
}

} // verus!
