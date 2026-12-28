//! `window` over two tables that are the same in the columns it asks for.

use vstd::prelude::*;

use crate::aggregate::AggregateOf;
#[cfg(verus_keep_ghost)]
use crate::aggregate::{aggregate, own_scope};
#[cfg(verus_keep_ghost)]
use crate::backed::lemma_parts;
use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::*;
#[cfg(verus_keep_ghost)]
use crate::each::{
    all, all_take, below, hold_below, lemma_grouped, lemma_one, lemma_ordered, stand_below,
};
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::groups_near::*;
#[cfg(verus_keep_ghost)]
use crate::heeds::*;
#[cfg(verus_keep_ghost)]
use crate::kept_columns::*;
#[cfg(verus_keep_ghost)]
use crate::keys::*;
use crate::keys::{By, KeyedBy, Placed, Reads, Says};
#[cfg(verus_keep_ghost)]
use crate::lineage::{each_same, fates_near, tables_near};
use crate::nodes::FrameOf;
#[cfg(verus_keep_ghost)]
use crate::nodes::{framed, holds_on, parts, window, windowed};
#[cfg(verus_keep_ghost)]
use crate::nodes_near::*;
#[cfg(verus_keep_ghost)]
use crate::reading::each_row_same;
use crate::value::*;

verus! {

/// Whether a predicate that may be there reads these columns alone.
pub open spec fn maybe_heeds(says: Option<Says>, columns: Columns) -> bool {
    says matches Some(says) ==> heeds(says, columns)
}

/// Whether a frame does.
pub open spec fn frame_heeds(frame: FrameOf, columns: Columns) -> bool {
    frame.span matches Some(span) ==> heeds(span.0, columns)
}

/// What is read of a row of a table.
proof fn read_row<T>(
    f: spec_fn(Scope) -> Fate<T>,
    own: Columns,
    a: Table,
    b: Table,
    i: int,
    at: Scope,
)
    requires
        heeds(f, own),
        tables_near(a, b, own),
        0 <= i < a.len(),
    ensures
        f(at.on(i as nat, a[i].row)) == f(at.on(i as nat, b[i].row)),
{
    hide(near);
    assert(near(a[i].row, b[i].row, own));
    let here = at.on(i as nat, a[i].row);
    lemma_heeds(f, own, here, a[i].row, b[i].row);
    assert(Scope { row: a[i].row, ..here } == here);
    assert(Scope { row: b[i].row, ..here } == at.on(i as nat, b[i].row));
}

/// The parts of a partition.
proof fn parts_near(
    own: Columns,
    a: Table,
    b: Table,
    rows: Seq<Placed>,
    before: Option<Says>,
    after: Option<Says>,
    at: Scope,
)
    requires
        maybe_heeds(before, own),
        maybe_heeds(after, own),
        tables_near(a, b, own),
        all(rows, stand_below(a.len())),
    ensures
        parts(a, rows, before, after, at) == parts(b, rows, before, after, at),
    decreases rows.len(),
{
    hide(tables_near);
    if rows.len() > 0 {
        assert(rows.take(rows.len() - 1) =~= rows.drop_last());
        all_take(rows, rows.len() - 1, stand_below(a.len()));
        lemma_one(rows, stand_below(a.len()), rows.len() - 1);
        parts_near(own, a, b, rows.drop_last(), before, after, at);
        let i = rows.last().row;
        if let Some(says) = before {
            read_row(says, own, a, b, i, at.part(0));
        }
        if let Some(says) = after {
            read_row(says, own, a, b, i, at.part(1));
        }
    }
}

/// The rows of a frame.
#[verifier::spinoff_prover]
proof fn framed_near(
    own: Columns,
    frame: FrameOf,
    a: Table,
    b: Table,
    part: Seq<Placed>,
    i: int,
    at: Scope,
)
    requires
        frame_heeds(frame, own),
        tables_near(a, b, own),
        all(part, stand_below(a.len())),
        0 <= i < part.len(),
    ensures
        framed(frame, a, part, i, at) == framed(frame, b, part, i, at),
        framed(frame, a, part, i, at) matches Ok(rows) ==> all(rows, below(a.len())),
{
    hide(tables_near);
    assert forall|k: int| 0 <= k < part.len() implies 0 <= (#[trigger] part[k]).row < a.len() by {
        lemma_one(part, stand_below(a.len()), k);
    }
    if let Some(span) = frame.span {
        assert forall|j: int| 0 <= j < a.len() implies (span.0)(
            at.on(j as nat, (#[trigger] a[j]).row),
        ) == (span.0)(at.on(j as nat, b[j].row)) by {
            read_row(span.0, own, a, b, j, at);
        }
    }
    framed_below(frame, a, part, i, at);
    broadcast use each_row_same;

}

/// They are rows of the partition.
#[verifier::spinoff_prover]
proof fn framed_below(frame: FrameOf, a: Table, part: Seq<Placed>, i: int, at: Scope)
    requires
        forall|k: int| 0 <= k < part.len() ==> 0 <= (#[trigger] part[k]).row < a.len(),
    ensures
        framed(frame, a, part, i, at) matches Ok(rows) ==> all(rows, below(a.len())),
{
    reveal(all);
    broadcast use all_rows_of;

}

/// `each_row` of what gives such rows gives such rows.
broadcast proof fn all_rows_of(n: nat, f: spec_fn(int) -> Fate<Seq<int>>, most: nat)
    requires
        forall|i: int| 0 <= i < n ==> crate::each::all_of(#[trigger] f(i), below(most)),
    ensures
        #![trigger each_row(n, f), below(most)]
        each_row(n, f) matches Ok(rows) ==> all(rows, below(most)),
{
    crate::each::all_each_row(n, f, below(most));
}

/// One value of a window.
#[verifier::spinoff_prover]
proof fn windowed_near(
    e: Env,
    own: Columns,
    agg: AggregateOf,
    frame: FrameOf,
    order: Seq<By>,
    a: Table,
    b: Table,
    part: Seq<Placed>,
    i: int,
    turn: Site,
    at: Scope,
)
    requires
        aggregate_heeds(agg, own),
        frame_heeds(frame, own),
        tables_near(a, b, own),
        all(part, stand_below(a.len())),
        0 <= i < part.len(),
    ensures
        windowed(e, agg, frame, order, a, part, i, turn, at) == windowed(
            e,
            agg,
            frame,
            order,
            b,
            part,
            i,
            turn,
            at,
        ),
{
    hide(tables_near);
    hide(framed);
    hide(aggregate);
    framed_near(own, frame, a, b, part, i, at.part(0));
    if let Ok(rows) = framed(frame, a, part, i, at.part(0)) {
        aggregate_near(e, agg, own, a, b, rows, turn, at.part(1));
    }
    if let Some(of) = agg.of {
        let here = own_scope(agg.agg, at.part(1));
        assert forall|j: int| 0 <= j < part.len() implies of(
            here.on(part[j].row as nat, a[(#[trigger] part[j]).row].row),
        ) == of(here.on(part[j].row as nat, b[part[j].row].row)) by {
            lemma_one(part, stand_below(a.len()), j);
            read_row(of, own, a, b, part[j].row, here);
        }
    }
}

/// The row a window makes of one.
spec fn window_row(
    e: Env,
    aggs: Seq<AggregateOf>,
    frame: FrameOf,
    order: Seq<By>,
    table: Table,
    part: Seq<Placed>,
    i: int,
    at: Scope,
) -> Fate<Table> {
    match each(
        aggs.len(),
        |a: int|
            windowed(
                e,
                aggs[a],
                frame,
                order,
                table,
                part,
                i,
                at.part(1).site,
                at.part(3).part(part[i].row as nat),
            ),
    ) {
        Err(stop) => Err(stop),
        Ok(values) => {
            let t = table[part[i].row];
            Ok(
                seq![
                    Tuple {
                        row: over(
                            t.row,
                            Seq::new(aggs.len(), |a: int| (aggs[a].agg.name, values[a])),
                        ),
                        ..t
                    },
                ],
            )
        },
    }
}

/// Those of a group.
spec fn window_group(
    e: Env,
    aggs: Seq<AggregateOf>,
    frame: FrameOf,
    order: Seq<By>,
    before: Option<Says>,
    after: Option<Says>,
    table: Table,
    rows: Seq<int>,
    at: Scope,
) -> Fate<Table> {
    match ordered(e, order, table, rows, at.part(1)) {
        Err(stop) => Err(stop),
        Ok(rows) => match parts(table, rows, before, after, at.part(2)) {
            Err(stop) => Err(stop),
            Ok(parts) => each_row(
                parts.len(),
                |p: int|
                    each_row(
                        parts[p].len(),
                        |i: int| window_row(e, aggs, frame, order, table, parts[p], i, at),
                    ),
            ),
        },
    }
}

/// The rows whose key leaves them alone.
spec fn window_alone(aggs: Seq<AggregateOf>, table: Table, alone: Seq<int>) -> Table {
    alone.map_values(
        |i: int|
            Tuple {
                row: over(
                    table[i].row,
                    aggs.map_values(|a: AggregateOf| (a.agg.name, Value::Missing)),
                ),
                ..table[i]
            },
    )
}

/// A `window` is those.
#[verifier::spinoff_prover]
proof fn window_is_those(
    e: Env,
    table: Table,
    by: KeyedBy,
    order: Seq<By>,
    frame: FrameOf,
    before: Option<Says>,
    after: Option<Says>,
    aggs: Seq<AggregateOf>,
    at: Scope,
)
    ensures
        window(e, table, by, order, frame, before, after, aggs, at) == match grouped_by(
            by,
            table,
            at.part(0),
            table.len(),
        ) {
            Err(stop) => Err(stop),
            Ok(found) => match each_row(
                found.groups.len(),
                |g: int|
                    window_group(
                        e,
                        aggs,
                        frame,
                        order,
                        before,
                        after,
                        table,
                        found.groups[g].rows,
                        at,
                    ),
            ) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(window_alone(aggs, table, found.alone) + rows),
            },
        },
{
    hide(windowed);
    hide(grouped_by);
    hide(ordered);
    hide(parts);
    reveal(window);
    broadcast use each_row_same;

}

/// The row a window makes of one, near.
#[verifier::spinoff_prover]
proof fn window_row_near(
    e: Env,
    aggs: Seq<AggregateOf>,
    frame: FrameOf,
    order: Seq<By>,
    a: Table,
    b: Table,
    part: Seq<Placed>,
    i: int,
    columns: Columns,
    own: Columns,
    at: Scope,
)
    requires
        aggs_heed(aggs, own),
        frame_heeds(frame, own),
        tables_near(a, b, columns.but(agg_names(aggs)).and(own)),
        all(part, stand_below(a.len())),
        0 <= i < part.len(),
    ensures
        fates_near(
            window_row(e, aggs, frame, order, a, part, i, at),
            window_row(e, aggs, frame, order, b, part, i, at),
            columns,
        ),
{
    hide(near);
    hide(windowed);
    hide(aggregate_heeds);
    hide(frame_heeds);
    let some = columns.but(agg_names(aggs));
    fewer_near(a, b, some.and(own), own);
    let turn = at.part(1).site;
    let here = at.part(3).part(part[i].row as nat);
    let f = |k: int| windowed(e, aggs[k], frame, order, a, part, i, turn, here);
    let g = |k: int| windowed(e, aggs[k], frame, order, b, part, i, turn, here);
    assert forall|k: int| 0 <= k < aggs.len() implies #[trigger] f(k) == g(k) by {
        windowed_near(e, own, aggs[k], frame, order, a, b, part, i, turn, here);
    }
    each_same(aggs.len(), f, g);
    lemma_one(part, stand_below(a.len()), i);
    let (s, t) = (a[part[i].row], b[part[i].row]);
    assert(near(s.row, t.row, some.and(own)));
    if let Ok(values) = each(aggs.len(), f) {
        let new = Seq::new(aggs.len(), |k: int| (aggs[k].agg.name, values[k]));
        named_near(s.row, t.row, aggs, new, columns, own);
    }
}

/// A row with the values of some aggregates.
proof fn named_near(
    s: Record,
    t: Record,
    aggs: Seq<AggregateOf>,
    new: Record,
    columns: Columns,
    own: Columns,
)
    requires
        near(s, t, columns.but(agg_names(aggs)).and(own)),
        new.len() == aggs.len(),
        forall|k: int| 0 <= k < new.len() ==> (#[trigger] new[k]).0 == aggs[k].agg.name,
    ensures
        near(over(s, new), over(t, new), columns),
{
    hide(near);
    let left = columns.but(names_in(new));
    assert(left.within(columns.but(agg_names(aggs)).and(own))) by {
        assert forall|c: Text| #[trigger] left.names.contains(c) implies columns.but(
            agg_names(aggs),
        ).names.contains(c) by {
            lemma_listed(new, c);
            if agg_names(aggs).contains(c) {
                let k = choose|k: int| 0 <= k < aggs.len() && (#[trigger] aggs[k]).agg.name == c;
                assert(new[k].0 == c);
            }
        }
    }
    lemma_fewer(s, t, columns.but(agg_names(aggs)).and(own), left);
    over_near(s, t, new, columns);
}

/// Those of a group, near.
#[verifier::spinoff_prover]
proof fn window_group_near(
    e: Env,
    aggs: Seq<AggregateOf>,
    frame: FrameOf,
    order: Seq<By>,
    before: Option<Says>,
    after: Option<Says>,
    a: Table,
    b: Table,
    rows: Seq<int>,
    columns: Columns,
    own: Columns,
    at: Scope,
)
    requires
        order_heeds(order, own),
        maybe_heeds(before, own),
        maybe_heeds(after, own),
        aggs_heed(aggs, own),
        frame_heeds(frame, own),
        tables_near(a, b, columns.but(agg_names(aggs)).and(own)),
        all(rows, below(a.len())),
    ensures
        fates_near(
            window_group(e, aggs, frame, order, before, after, a, rows, at),
            window_group(e, aggs, frame, order, before, after, b, rows, at),
            columns,
        ),
{
    hide(tables_near);
    hide(window_row);
    hide(parts);
    hide(ordered);
    hide(order_heeds);
    hide(maybe_heeds);
    hide(aggs_heed);
    hide(frame_heeds);
    let n = a.len();
    fewer_near(a, b, columns.but(agg_names(aggs)).and(own), own);
    ordered_near(e, order, own, a, b, rows, at.part(1));
    lemma_ordered(e, order, a, rows, at.part(1), n);
    if let Ok(placed) = ordered(e, order, a, rows, at.part(1)) {
        parts_near(own, a, b, placed, before, after, at.part(2));
        lemma_parts(a, placed, before, after, at.part(2), n);
        if let Ok(done) = parts(a, placed, before, after, at.part(2)) {
            let f = |p: int|
                each_row(
                    done[p].len(),
                    |i: int| window_row(e, aggs, frame, order, a, done[p], i, at),
                );
            let g = |p: int|
                each_row(
                    done[p].len(),
                    |i: int| window_row(e, aggs, frame, order, b, done[p], i, at),
                );
            assert forall|p: int| 0 <= p < done.len() implies fates_near(
                #[trigger] f(p),
                g(p),
                columns,
            ) by {
                let one = |i: int| window_row(e, aggs, frame, order, a, done[p], i, at);
                let two = |i: int| window_row(e, aggs, frame, order, b, done[p], i, at);
                assert(all(done[p], stand_below(n)));
                assert forall|i: int| 0 <= i < done[p].len() implies fates_near(
                    #[trigger] one(i),
                    two(i),
                    columns,
                ) by {
                    window_row_near(e, aggs, frame, order, a, b, done[p], i, columns, own, at);
                }
                each_row_near(done[p].len(), one, two, columns);
            }
            each_row_near(done.len(), f, g, columns);
        }
    }
}

/// Those left alone, near.
proof fn window_alone_near(
    aggs: Seq<AggregateOf>,
    a: Table,
    b: Table,
    alone: Seq<int>,
    columns: Columns,
    own: Columns,
)
    requires
        tables_near(a, b, columns.but(agg_names(aggs)).and(own)),
        all(alone, below(a.len())),
    ensures
        tables_near(window_alone(aggs, a, alone), window_alone(aggs, b, alone), columns),
{
    hide(near);
    let new = aggs.map_values(|a: AggregateOf| (a.agg.name, Value::Missing));
    let (s, t) = (window_alone(aggs, a, alone), window_alone(aggs, b, alone));
    assert forall|k: int| 0 <= k < s.len() implies near((#[trigger] s[k]).row, t[k].row, columns)
        && s[k].behind == t[k].behind by {
        lemma_one(alone, below(a.len()), k);
        let i = alone[k];
        assert(near(a[i].row, b[i].row, columns.but(agg_names(aggs)).and(own)));
        named_near(a[i].row, b[i].row, aggs, new, columns, own);
    }
}

/// `window`: a row keeps its columns and has its own aggregates.
#[verifier::spinoff_prover]
pub proof fn window_rows(
    e: Env,
    a: Table,
    b: Table,
    by: KeyedBy,
    order: Seq<By>,
    frame: FrameOf,
    before: Option<Says>,
    after: Option<Says>,
    aggs: Seq<AggregateOf>,
    columns: Columns,
    own: Columns,
    at: Scope,
)
    requires
        all_heed(by.terms, own),
        order_heeds(order, own),
        maybe_heeds(before, own),
        maybe_heeds(after, own),
        aggs_heed(aggs, own),
        frame_heeds(frame, own),
        tables_near(a, b, columns.but(agg_names(aggs)).and(own)),
    ensures
        fates_near(
            window(e, a, by, order, frame, before, after, aggs, at),
            window(e, b, by, order, frame, before, after, aggs, at),
            columns,
        ),
{
    hide(tables_near);
    hide(window_group);
    hide(window_alone);
    hide(grouped_by);
    hide(all_heed);
    hide(order_heeds);
    hide(maybe_heeds);
    hide(aggs_heed);
    hide(frame_heeds);
    window_is_those(e, a, by, order, frame, before, after, aggs, at);
    window_is_those(e, b, by, order, frame, before, after, aggs, at);
    let n = a.len();
    assert(b.len() == n) by {
        reveal(tables_near);
    }
    fewer_near(a, b, columns.but(agg_names(aggs)).and(own), own);
    grouped_near(by, own, a, b, at.part(0), n);
    lemma_grouped(by, a, at.part(0), n);
    if let Ok(found) = grouped_by(by, a, at.part(0), n) {
        let f = |g: int|
            window_group(e, aggs, frame, order, before, after, a, found.groups[g].rows, at);
        let h = |g: int|
            window_group(e, aggs, frame, order, before, after, b, found.groups[g].rows, at);
        assert forall|g: int| 0 <= g < found.groups.len() implies fates_near(
            #[trigger] f(g),
            h(g),
            columns,
        ) by {
            lemma_one(found.groups, hold_below(n), g);
            window_group_near(
                e,
                aggs,
                frame,
                order,
                before,
                after,
                a,
                b,
                found.groups[g].rows,
                columns,
                own,
                at,
            );
        }
        each_row_near(found.groups.len(), f, h, columns);
        window_alone_near(aggs, a, b, found.alone, columns, own);
        if let (Ok(x), Ok(y)) = (each_row(found.groups.len(), f), each_row(found.groups.len(), h)) {
            after_near(
                window_alone(aggs, a, found.alone),
                window_alone(aggs, b, found.alone),
                x,
                y,
                columns,
            );
        }
    }
}

} // verus!
