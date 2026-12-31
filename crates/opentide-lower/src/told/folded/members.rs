//! What an aggregate says of some of the rows of a table, as each group of a `group` with
//! keys reads it: what it says of those rows alone, in some order of them. A proof of an
//! aggregate function for all rows then serves for the rows of a group too.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{aggregated, items_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Site, Table, is_order, picked, shuffled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::those;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::groups::lemma_items;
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

} // verus!
