//! What an aggregate says of some of the rows of a table, as each group of a `group` with
//! keys reads it: what it says of those rows alone, in some order of them. A proof of an
//! aggregate function for all rows then serves for the rows of a group too.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{aggregated, items_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Site, Stop, Table, is_order, picked, shuffled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Groups, grouped_by, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::keyed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::groups::{
    is_grouped, keys_by, lemma_all_grouped, lemma_items, lemma_members, lemma_rows_keys,
    lemma_wide_keys,
};
#[cfg(verus_keep_ghost)]
use super::super::rows::within;
#[cfg(verus_keep_ghost)]
use super::super::*;
#[cfg(verus_keep_ghost)]
use super::read_in;

verus! {

/// A counting aggregate of all rows of a group says how many they are.
pub proof fn lemma_rows_of_members(
    w: World,
    a: means::Aggregate,
    rows: Table,
    members: Seq<int>,
    turn: Site,
    own: Scope,
)
    requires
        !a.each,
        a.order is None,
        a.condition is None,
        a.of is None,
        a.agg is Count,
    ensures
        opentide_semantics::aggregate::exact(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            rows,
            members,
            turn,
            own,
        ) matches Ok((v, many)) && v == Value::Int(members.len() as int),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::says);
    let made = opentide_semantics::meaning::agg(w, a);
    assert(made.agg == a && made.order is None && made.condition is None && made.of is None);
}

/// An aggregate that reads a value of each row of a group, with no condition and no order,
/// says what the aggregate says of the values of those rows in some order of them.
pub proof fn lemma_values_of_members(
    w: World,
    a: means::Aggregate,
    rows: Table,
    members: Seq<int>,
    turn: Site,
    own: Scope,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        !a.each,
        a.order is None,
        a.condition is None,
        a.of is Some,
        !(a.agg is First) && !(a.agg is Last),
        forall|k: int| 0 <= k < members.len() ==> good(#[trigger] rows[members[k]].row),
        a.of matches Some(x) ==> forall|there: Scope|
            #![trigger within(there, own)]
            within(there, own) && good(there.row) ==> gives(w, x, there, value(there.row)),
    ensures
        opentide_semantics::aggregate::exact(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            rows,
            members,
            turn,
            own,
        ) matches Ok((v, many)) && exists|order: Seq<int>|
            #![trigger read_in(those(rows, members), value, order)]
            is_order(order, members.len()) && v == aggregated(
                w.env,
                a,
                read_in(those(rows, members), value, order),
                present(read_in(those(rows, members), value, order)),
            ),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::says);
    let made = opentide_semantics::meaning::agg(w, a);
    assert(made.agg == a && made.order is None && made.condition is None);
    assert(made.of is None <==> a.of is None);
    lemma_items(w, a, rows, members, own, value, good);
    let sub = those(rows, members);
    let n = members.len();
    let base = Seq::new(n, |i: int| one(value(sub[i].row)));
    let items = items_of(made, rows, members, own)->Ok_0;
    assert(items.map_values(|i: opentide_semantics::aggregate::Item| i.value) =~= base);
    let order = picked(w.env, own.site, n);
    assert(is_order(order, n)) by {
        assert(is_order(Seq::new(n, |i: int| i), n));
    }
    assert(shuffled(w.env, own.site, items).map_values(
        |i: opentide_semantics::aggregate::Item| i.value,
    ) =~= order.map_values(|i: int| base[i]));
    assert(order.map_values(|i: int| base[i]) =~= read_in(sub, value, order));
}

/// The groups of a `group` whose keys give these values: the rows by key, none alone, each
/// key as wide as the node has terms.
pub proof fn lemma_keyed_groups(
    w: World,
    keys: means::Keyed,
    at: Scope,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        !(taken(w.env, keys.list) is Every),
        keys.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone),
        forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < keys.terms.len() ==> #[trigger] gives(
                w,
                keys.terms[k],
                here,
                values(here.row)[k],
            ),
        forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len(),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        grouped_by(keyed(w, keys), rows, at, rows.len()) matches Ok(found) && found.alone
            == Seq::<int>::empty() && is_grouped(
            rows,
            keys_by(w.env, keys, values),
            found.groups,
        ) && forall|g: int|
            0 <= g < found.groups.len() ==> (#[trigger] found.groups[g]).values.len()
                == keys.terms.len(),
{
    let by = keyed(w, keys);
    let of = keys_by(w.env, keys, values);
    lemma_rows_keys(w, keys, at, rows, values, good);
    lemma_wide_keys(w.env, keys, values);
    lemma_all_grouped(by, rows, at, of);
    let found = grouped_by(by, rows, at, rows.len())->Ok_0;
    assert forall|g: int| 0 <= g < found.groups.len() implies (#[trigger] found.groups[g]).values.len()
        == keys.terms.len() by {
        lemma_members(rows, of, found.groups, g);
        let first = found.groups[g].rows[0];
        assert(found.groups[g].rows.len() > 0);
        assert(of(rows[first].row).contains(found.groups[g].values));
        assert(super::super::groups::all_wide(of(rows[first].row), keys.terms.len()));
    }
}

} // verus!
