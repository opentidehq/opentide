//! What a node makes of two tables that are the same in the columns its terms
//! ask for: the same groups, the same order, the same aggregates.

use vstd::prelude::*;

use crate::aggregate::{AggregateOf, Item};
#[cfg(verus_keep_ghost)]
use crate::aggregate::{aggregate, exact, items_of};
use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::*;
#[cfg(verus_keep_ghost)]
use crate::each::{all, all_as_ordered, below, lemma_one};
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::keys::*;
use crate::keys::{By, KeyedBy, Placed, Reads, Says};
#[cfg(verus_keep_ghost)]
use crate::lineage::{each_same, tables_near};
#[cfg(verus_keep_ghost)]
use crate::reading::each_row_same;
use crate::truth::Truth;
use crate::value::*;

verus! {

/// Whether what is read of a row depends on these columns of it alone.
#[verifier::opaque]
pub open spec fn heeds<T>(f: spec_fn(Scope) -> Fate<T>, columns: Columns) -> bool {
    forall|a: Scope, row: Record|
        near(a.row, row, columns) ==> #[trigger] f(Scope { row, ..a }) == f(a)
}

/// It reads the same of two rows that are near.
pub proof fn lemma_heeds<T>(
    f: spec_fn(Scope) -> Fate<T>,
    columns: Columns,
    at: Scope,
    a: Record,
    b: Record,
)
    requires
        heeds(f, columns),
        near(a, b, columns),
    ensures
        f(Scope { row: a, ..at }) == f(Scope { row: b, ..at }),
{
    reveal(heeds);
    let one = Scope { row: a, ..at };
    assert(Scope { row: b, ..one } == Scope { row: b, ..at });
}

/// Whether each of some terms does.
pub open spec fn all_heed(of: Seq<Reads>, columns: Columns) -> bool {
    forall|i: int| 0 <= i < of.len() ==> heeds(#[trigger] of[i], columns)
}

/// Whether the parts of an order do.
pub open spec fn order_heeds(of: Seq<By>, columns: Columns) -> bool {
    all_heed(of.map_values(|b: By| b.term), columns)
}

/// Whether an aggregate does.
pub open spec fn aggregate_heeds(a: AggregateOf, columns: Columns) -> bool {
    &&& a.of matches Some(of) ==> heeds(of, columns)
    &&& a.condition matches Some(says) ==> heeds(says, columns)
    &&& a.order matches Some(order) ==> order_heeds(order, columns)
}

/// Some terms, of a row.
pub proof fn read_all_near(of: Seq<Reads>, columns: Columns, at: Scope, a: Record, b: Record)
    requires
        all_heed(of, columns),
        near(a, b, columns),
    ensures
        read_all(of, Scope { row: a, ..at }) == read_all(of, Scope { row: b, ..at }),
{
    hide(near);
    let (x, y) = (Scope { row: a, ..at }, Scope { row: b, ..at });
    let f = |i: int| (of[i])(x.part(i as nat));
    let g = |i: int| (of[i])(y.part(i as nat));
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] f(i) == g(i) by {
        lemma_heeds(of[i], columns, x.part(i as nat), a, b);
        assert(Scope { row: b, ..x.part(i as nat) } == y.part(i as nat));
        assert(Scope { row: a, ..x.part(i as nat) } == x.part(i as nat));
    }
    each_same(of.len(), f, g);
}

/// The groups of a table.
pub proof fn grouped_near(by: KeyedBy, columns: Columns, a: Table, b: Table, at: Scope, n: nat)
    requires
        all_heed(by.terms, columns),
        tables_near(a, b, columns),
        n <= a.len(),
    ensures
        grouped_by(by, a, at, n) == grouped_by(by, b, at, n),
    decreases n,
{
    hide(near);
    hide(with_row);
    hide(keys_of);
    hide(read_all);
    if n > 0 {
        let i = (n - 1) as nat;
        grouped_near(by, columns, a, b, at, i);
        assert(near(a[i as int].row, b[i as int].row, columns));
        read_all_near(
            by.terms,
            columns,
            at.on(i, a[i as int].row),
            a[i as int].row,
            b[i as int].row,
        );
        assert(at.on(i, b[i as int].row) == Scope {
            row: b[i as int].row,
            ..at.on(i, a[i as int].row)
        });
    }
}

/// The place of a row.
pub proof fn place_near(order: Seq<By>, columns: Columns, at: Scope, a: Record, b: Record)
    requires
        order_heeds(order, columns),
        near(a, b, columns),
    ensures
        place_of(order, Scope { row: a, ..at }) == place_of(order, Scope { row: b, ..at }),
{
    read_all_near(order.map_values(|b: By| b.term), columns, at, a, b);
}

/// Some rows in order.
pub proof fn ordered_near(
    e: Env,
    order: Seq<By>,
    columns: Columns,
    a: Table,
    b: Table,
    rows: Seq<int>,
    at: Scope,
)
    requires
        order_heeds(order, columns),
        tables_near(a, b, columns),
        all(rows, below(a.len())),
    ensures
        ordered(e, order, a, rows, at) == ordered(e, order, b, rows, at),
{
    hide(near);
    hide(place_of);
    hide(order_heeds);
    let of = in_picked_order(e, a, rows, at);
    in_picked_near(e, a, b, rows, at);
    assert forall|k: int| 0 <= k < of.len() implies place_of(
        order,
        at.on(of[k] as nat, a[#[trigger] of[k]].row),
    ) == place_of(order, at.on(of[k] as nat, b[of[k]].row)) by {
        let i = of[k];
        assert(near(a[i].row, b[i].row, columns));
        place_near(order, columns, at.on(i as nat, a[i].row), a[i].row, b[i].row);
        assert(at.on(i as nat, b[i].row) == Scope { row: b[i].row, ..at.on(i as nat, a[i].row) });
    }
    broadcast use each_row_same;

}

/// The order the engine picks is one of the rows there are.
proof fn in_picked_near(e: Env, a: Table, b: Table, rows: Seq<int>, at: Scope)
    requires
        a.len() == b.len(),
    ensures
        in_picked_order(e, a, rows, at) == in_picked_order(e, b, rows, at),
        forall|k: int|
            0 <= k < in_picked_order(e, a, rows, at).len() ==> 0 <= #[trigger] in_picked_order(
                e,
                a,
                rows,
                at,
            )[k] < a.len(),
{
    let n = a.len();
    let of = picked(e, at.site, n);
    assert(is_order(Seq::new(n, |i: int| i), n));
    assert(is_order(of, n));
    let kept = as_ordered(of, rows);
    assert(all(of, below(n))) by {
        reveal(all);
    }
    all_as_ordered(of, rows, below(n));
    assert forall|k: int| 0 <= k < kept.len() implies 0 <= #[trigger] kept[k] < n by {
        lemma_one(kept, below(n), k);
    }
}

/// The rows a predicate is true of.
pub proof fn passing_near(
    says: Says,
    columns: Columns,
    a: Table,
    b: Table,
    rows: Seq<int>,
    at: Scope,
)
    requires
        heeds(says, columns),
        tables_near(a, b, columns),
        forall|k: int| 0 <= k < rows.len() ==> 0 <= #[trigger] rows[k] < a.len(),
    ensures
        passing(says, a, rows, at) == passing(says, b, rows, at),
{
    hide(near);
    assert forall|k: int| 0 <= k < rows.len() implies says(
        at.on(rows[k] as nat, a[#[trigger] rows[k]].row),
    ) == says(at.on(rows[k] as nat, b[rows[k]].row)) by {
        let i = rows[k];
        assert(near(a[i].row, b[i].row, columns));
        lemma_heeds(says, columns, at.on(i as nat, a[i].row), a[i].row, b[i].row);
        assert(at.on(i as nat, b[i].row) == Scope { row: b[i].row, ..at.on(i as nat, a[i].row) });
    }
    broadcast use each_row_same;

}

/// What an aggregate takes in of a row.
spec fn items_in(a: AggregateOf, row: int, here: Scope) -> Fate<Seq<Item>> {
    match a.of {
        None => Ok(Seq::empty()),
        Some(of) => match of(here.part(0)) {
            Err(stop) => Err(stop),
            Ok(v) => {
                let values = if a.agg.each {
                    listed(one(v)).map_values(|v: Value| one(v))
                } else {
                    seq![one(v)]
                };
                each_row(
                    values.len(),
                    |j: int|
                        match a.order {
                            None => Ok(seq![Item { value: values[j], row, place: Seq::empty() }]),
                            Some(order) => match place_of(
                                order,
                                here.element(j as nat, "value"@, values[j]),
                            ) {
                                Err(stop) => Err(stop),
                                Ok(place) => Ok(seq![Item { value: values[j], row, place }]),
                            },
                        },
                )
            },
        },
    }
}

/// It takes in the same of two rows that are near.
proof fn items_in_near(
    a: AggregateOf,
    columns: Columns,
    row: int,
    here: Scope,
    s: Record,
    t: Record,
)
    requires
        aggregate_heeds(a, columns),
        near(s, t, columns),
    ensures
        items_in(a, row, Scope { row: s, ..here }) == items_in(a, row, Scope { row: t, ..here }),
{
    hide(near);
    hide(place_of);
    hide(order_heeds);
    let (x, y) = (Scope { row: s, ..here }, Scope { row: t, ..here });
    if let Some(of) = a.of {
        lemma_heeds(of, columns, x.part(0), s, t);
        assert(Scope { row: t, ..x.part(0) } == y.part(0));
        assert(Scope { row: s, ..x.part(0) } == x.part(0));
        if let Some(order) = a.order {
            assert forall|j: nat, v: Value|
                place_of(order, #[trigger] x.element(j, "value"@, v)) == place_of(
                    order,
                    y.element(j, "value"@, v),
                ) by {
                let one = x.element(j, "value"@, v);
                place_near(order, columns, one, s, t);
                assert(Scope { row: t, ..one } == y.element(j, "value"@, v));
                assert(Scope { row: s, ..one } == one);
            }
        }
        broadcast use each_row_same;

    }
}

/// What an aggregate takes in.
proof fn items_near(a: AggregateOf, columns: Columns, s: Table, t: Table, rows: Seq<int>, at: Scope)
    requires
        aggregate_heeds(a, columns),
        tables_near(s, t, columns),
        forall|k: int| 0 <= k < rows.len() ==> 0 <= #[trigger] rows[k] < s.len(),
    ensures
        items_of(a, s, rows, at) == items_of(a, t, rows, at),
{
    hide(near);
    hide(items_in);
    hide(aggregate_heeds);
    let f = |k: int| items_in(a, rows[k], at.on(rows[k] as nat, s[rows[k]].row));
    let g = |k: int| items_in(a, rows[k], at.on(rows[k] as nat, t[rows[k]].row));
    assert(items_of(a, s, rows, at) == each_row(rows.len(), f)) by {
        items_by_row(a, s, rows, at);
    }
    assert(items_of(a, t, rows, at) == each_row(rows.len(), g)) by {
        items_by_row(a, t, rows, at);
    }
    assert forall|k: int| 0 <= k < rows.len() implies #[trigger] f(k) == g(k) by {
        let i = rows[k];
        assert(near(s[i].row, t[i].row, columns));
        let here = at.on(i as nat, s[i].row);
        items_in_near(a, columns, i, here, s[i].row, t[i].row);
        assert(Scope { row: t[i].row, ..here } == at.on(i as nat, t[i].row));
        assert(Scope { row: s[i].row, ..here } == here);
    }
    each_row_same(rows.len(), f, g);
}

/// It takes them in row by row.
proof fn items_by_row(a: AggregateOf, table: Table, rows: Seq<int>, at: Scope)
    ensures
        items_of(a, table, rows, at) == each_row(
            rows.len(),
            |k: int| items_in(a, rows[k], at.on(rows[k] as nat, table[rows[k]].row)),
        ),
{
    hide(place_of);
    broadcast use each_row_same;

}

/// An aggregate.
pub proof fn aggregate_near(
    e: Env,
    a: AggregateOf,
    columns: Columns,
    s: Table,
    t: Table,
    rows: Seq<int>,
    at: Scope,
)
    requires
        aggregate_heeds(a, columns),
        tables_near(s, t, columns),
        all(rows, below(s.len())),
    ensures
        aggregate(e, a, s, rows, at) == aggregate(e, a, t, rows, at),
{
    hide(near);
    hide(items_of);
    hide(passing);
    hide(in_picked_order);
    assert forall|k: int| 0 <= k < rows.len() implies 0 <= #[trigger] rows[k] < s.len() by {
        lemma_one(rows, below(s.len()), k);
    }
    if let Some(says) = a.condition {
        passing_near(says, columns, s, t, rows, at.part(1));
        crate::nodes_near::passing_below(says, s, rows, at.part(1));
    }
    assert forall|some: Seq<int>|
        items_of(a, s, #[trigger] in_picked_order(e, s, some, at), at) == items_of(
            a,
            t,
            in_picked_order(e, t, some, at),
            at,
        ) by {
        in_picked_near(e, s, t, some, at);
        items_near(a, columns, s, t, in_picked_order(e, s, some, at), at);
    }
    assert forall|some: Seq<int>| all(some, below(s.len())) implies #[trigger] items_of(
        a,
        s,
        some,
        at,
    ) == items_of(a, t, some, at) by {
        assert forall|k: int| 0 <= k < some.len() implies 0 <= #[trigger] some[k] < s.len() by {
            lemma_one(some, below(s.len()), k);
        }
        items_near(a, columns, s, t, some, at);
    }
    assert(exact(e, a, s, rows, at) == exact(e, a, t, rows, at));
}

} // verus!
