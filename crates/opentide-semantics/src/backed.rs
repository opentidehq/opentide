//! Which events stand behind the rows a node gives: only those behind the
//! rows it takes (specs/mir.md, "Three readings").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::aggregate::*;
#[cfg(verus_keep_ghost)]
use crate::each::below;
use crate::each::*;
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::function::sorted;
use crate::keys::*;
#[cfg(verus_keep_ghost)]
use crate::nodes::{self, *};
#[cfg(verus_keep_ghost)]
use crate::spent::there;
use crate::truth::Truth;
use crate::value::*;
use crate::words::*;

verus! {

/// Whether only some events stand behind a row.
#[verifier::opaque]
pub open spec fn within(t: Tuple, ids: ISet<Text>) -> bool {
    forall|id: Text| #[trigger] t.behind.contains(id) ==> ids.contains(id)
}

/// The same, to say of each row of a table.
pub open spec fn from_those(ids: ISet<Text>) -> spec_fn(Tuple) -> bool {
    |t: Tuple| within(t, ids)
}

/// Whether only some events stand behind the rows of a table.
pub open spec fn backed(rows: Table, ids: ISet<Text>) -> bool {
    all(rows, from_those(ids))
}

/// The same, where there is a table.
pub open spec fn backed_if(rows: Fate<Table>, ids: ISet<Text>) -> bool {
    all_of(rows, from_those(ids))
}

/// Of a row, by its place.
pub proof fn lemma_row(rows: Table, ids: ISet<Text>, i: int)
    requires
        backed(rows, ids),
        0 <= i < rows.len(),
    ensures
        within(rows[i], ids),
{
    lemma_one(rows, from_those(ids), i);
}

/// More events may stand behind them.
pub proof fn lemma_wider(rows: Table, ids: ISet<Text>, more: ISet<Text>)
    requires
        backed(rows, ids),
        ids.subset_of(more),
    ensures
        backed(rows, more),
{
    reveal(all);
    reveal(within);
}

/// The rows with some numbers.
pub proof fn lemma_those(table: Table, rows: Seq<int>, ids: ISet<Text>)
    requires
        backed(table, ids),
        all(rows, below(table.len())),
    ensures
        backed(those(table, rows), ids),
{
    reveal(all);
}

/// The union of those behind some rows.
pub proof fn lemma_behind(rows: Table, ids: ISet<Text>)
    requires
        backed(rows, ids),
    ensures
        forall|row: Record| #[trigger] within(Tuple { row, behind: behind(rows) }, ids),
    decreases rows.len(),
{
    reveal(within);
    if rows.len() > 0 {
        assert(rows.take(rows.len() - 1) =~= rows.drop_last());
        all_take(rows, rows.len() - 1, from_those(ids));
        lemma_behind(rows.drop_last(), ids);
        lemma_row(rows, ids, rows.len() - 1);
        let row: Record = Seq::empty();
        assert(within(Tuple { row, behind: behind(rows.drop_last()) }, ids));
        assert forall|id: Text| #[trigger] behind(rows).contains(id) implies ids.contains(id) by {
            if !behind(rows.drop_last()).contains(id) {
                assert(rows.last().behind.contains(id));
            } else {
                assert((Tuple { row, behind: behind(rows.drop_last()) }).behind.contains(id));
            }
        }
    }
}

/// `filter`.
pub broadcast proof fn filter_backed(table: Table, says: Says, at: Scope, ids: ISet<Text>)
    requires
        backed(table, ids),
    ensures
        #![trigger filter(table, says, at), from_those(ids)]
        backed_if(filter(table, says, at), ids),
{
    reveal(filter);
    broadcast use all_there;

    let rows = all_rows(table);
    let f = |k: int|
        match says(at.on(rows[k] as nat, table[rows[k]].row)) {
            Ok(Truth::True) => Ok(seq![rows[k]]),
            Ok(_) => Ok(Seq::empty()),
            Err(stop) => Err(stop),
        };
    assert forall|k: int| 0 <= k < rows.len() implies all_of(
        #[trigger] f(k),
        below(table.len()),
    ) by {
        reveal(all);
    }
    all_each_row(rows.len(), f, below(table.len()));
    if let Ok(rows) = passing(says, table, rows, at) {
        lemma_those(table, rows, ids);
    }
}

/// `map`.
#[verifier::spinoff_prover]
pub broadcast proof fn map_backed(
    table: Table,
    sets: Sets,
    keep: Option<crate::module::Naming>,
    drop: crate::module::Naming,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(table, ids),
    ensures
        #![trigger nodes::map(table, sets, keep, drop, at), from_those(ids)]
        backed_if(nodes::map(table, sets, keep, drop, at), ids),
{
    reveal(nodes::map);
    reveal(all);
    reveal(within);
    broadcast use each_row_backed;

}

/// What each number gives, from the rows of a table.
pub broadcast proof fn each_row_backed(n: nat, f: spec_fn(int) -> Fate<Table>, ids: ISet<Text>)
    requires
        forall|i: int| 0 <= i < n ==> backed_if(#[trigger] f(i), ids),
    ensures
        #![trigger each_row(n, f), from_those(ids)]
        all_of(each_row(n, f), from_those(ids)),
{
    all_each_row(n, f, from_those(ids));
}

/// `expand`, of one row.
pub proof fn expanded_backed(
    t: Tuple,
    columns: Seq<(Text, Text)>,
    index: Option<Text>,
    missing: DropKeep,
    empty: DropKeep,
    maps: Maps,
    ids: ISet<Text>,
)
    requires
        within(t, ids),
    ensures
        backed(expanded(t, columns, index, missing, empty, maps), ids),
{
    reveal(all);
    reveal(within);
}

/// `hop`.
#[verifier::spinoff_prover]
pub broadcast proof fn hop_backed(
    table: Table,
    time: Reads,
    size: int,
    step: int,
    origin: int,
    partial: DropKeep,
    run: Run,
    names: (Text, Text),
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(table, ids),
    ensures
        #![trigger hop(table, time, size, step, origin, partial, run, names, at), from_those(ids)]
        backed_if(hop(table, time, size, step, origin, partial, run, names, at), ids),
{
    reveal(hop);
    reveal(all);
    reveal(within);
    broadcast use each_row_backed;

}

/// `union`.
pub proof fn union_backed(tables: Seq<Table>, tag: Option<Text>, ids: ISet<Text>)
    requires
        forall|i: int| 0 <= i < tables.len() ==> backed(#[trigger] tables[i], ids),
    ensures
        backed(union(tables, tag), ids),
{
    reveal(union);
    let each = Seq::new(
        tables.len(),
        |i: int|
            tables[i].map_values(
                |t: Tuple|
                    match tag {
                        Some(name) => Tuple { row: with(t.row, name, Value::Int(i)), ..t },
                        None => t,
                    },
            ),
    );
    assert forall|i: int| 0 <= i < each.len() implies all(#[trigger] each[i], from_those(ids)) by {
        assert(backed(tables[i], ids));
        reveal(all);
        reveal(within);
    }
    all_flat(each, from_those(ids));
    assert(union(tables, tag) == each.flatten());
}

/// `fill`: "no event stands behind an added row".
#[verifier::spinoff_prover]
pub broadcast proof fn fill_backed(
    table: Table,
    names: Seq<Text>,
    axis: Text,
    from: Value,
    to: Value,
    step: Value,
    sets: Sets,
    on_empty: Option<OnEmpty>,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(table, ids),
    ensures
        #![trigger fill(table, names, axis, from, to, step, sets, on_empty, at), from_those(ids)]
        backed_if(fill(table, names, axis, from, to, step, sets, on_empty, at), ids),
{
    reveal(fill);
    reveal(within);
    broadcast use {each_row_backed, all_both, all_single, all_none};

}

/// The rows of a group, a frame or a path: those behind any of them.
#[verifier::spinoff_prover]
pub broadcast proof fn group_backed(
    e: Env,
    table: Table,
    names: Seq<Text>,
    by: KeyedBy,
    aggs: Seq<AggregateOf>,
    max_groups: Option<nat>,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(table, ids),
    ensures
        #![trigger group(e, table, names, by, aggs, max_groups, past, on_empty, at), from_those(ids)]
        backed_if(group(e, table, names, by, aggs, max_groups, past, on_empty, at), ids),
{
    hide(aggregates);
    hide(grouped_by);
    reveal(group);
    let n = table.len();
    lemma_grouped(by, table, at.part(0), n);
    if let Ok(found) = grouped_by(by, table, at.part(0), n) {
        let alone = found.alone.map_values(|i: int| Group { values: Seq::empty(), rows: seq![i] });
        assert(all(alone, hold_below(n))) by {
            reveal(all);
        }
        let all_groups = found.groups + alone;
        all_both(found.groups, alone, hold_below(n));
        let whole = seq![Group { values: Seq::empty(), rows: Seq::<int>::empty() }];
        assert(all(whole, hold_below(n))) by {
            reveal(all);
        }
        assert forall|rows: Seq<int>, row: Record| all(rows, below(n)) implies #[trigger] within(
            Tuple { row, behind: behind(those(table, rows)) },
            ids,
        ) by {
            lemma_those(table, rows, ids);
            lemma_behind(those(table, rows), ids);
        }
        assert forall|site: Site, rows: Seq<int>| all(rows, below(n)) implies #[trigger] all(
            some_of(e, site, rows),
            below(n),
        ) by {
            lemma_some_of(e, site, rows, n);
        }
        broadcast use {each_row_backed, all_single, all_shuffled, all_take, in_a_group};

    }
}

/// The rows of a group that is one of some.
pub broadcast proof fn in_a_group(of: Seq<Group>, i: int, n: nat)
    requires
        all(of, hold_below(n)),
        0 <= i < of.len(),
    ensures
        #[trigger] all(of[i].rows, below(n)),
{
    lemma_one(of, hold_below(n), i);
}

/// Some of the rows of a group.
pub proof fn lemma_some_of(e: Env, site: Site, rows: Seq<int>, n: nat)
    requires
        all(rows, below(n)),
    ensures
        all(some_of(e, site, rows), below(n)),
{
    let order = picked(e, site, rows.len() + 1);
    let end = order.index_of(rows.len() as int);
    if 0 < end <= rows.len() {
        reveal(all);
        assert forall|i: int| 0 <= i < end implies 0 <= #[trigger] order[i] < rows.len() by {
            assert(is_order(order, rows.len() + 1));
            if order[i] == rows.len() {
                order.index_of_first_ensures(rows.len() as int);
            }
        }
    }
}

/// The parts of a partition are of its rows.
pub proof fn lemma_parts(
    table: Table,
    rows: Seq<Placed>,
    before: Option<Says>,
    after: Option<Says>,
    at: Scope,
    n: nat,
)
    requires
        all(rows, stand_below(n)),
    ensures
        nodes::parts(table, rows, before, after, at) matches Ok(done) ==> done.len() > 0 && forall|
            i: int,
        |
            0 <= i < done.len() ==> all(#[trigger] done[i], stand_below(n)),
    decreases rows.len(),
{
    broadcast use {all_none, all_push, all_single};

    if rows.len() > 0 {
        assert(rows.take(rows.len() - 1) =~= rows.drop_last());
        all_take(rows, rows.len() - 1, stand_below(n));
        lemma_one(rows, stand_below(n), rows.len() - 1);
        lemma_parts(table, rows.drop_last(), before, after, at, n);
    }
}

/// `window`: "has its own".
#[verifier::spinoff_prover]
pub broadcast proof fn window_backed(
    e: Env,
    table: Table,
    by: KeyedBy,
    order: Seq<By>,
    frame: FrameOf,
    before: Option<Says>,
    after: Option<Says>,
    aggs: Seq<AggregateOf>,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(table, ids),
    ensures
        #![trigger window(e, table, by, order, frame, before, after, aggs, at), from_those(ids)]
        backed_if(window(e, table, by, order, frame, before, after, aggs, at), ids),
{
    hide(windowed);
    hide(grouped_by);
    hide(ordered);
    hide(nodes::parts);
    reveal(window);
    let n = table.len();
    lemma_grouped(by, table, at.part(0), n);
    if let Ok(found) = grouped_by(by, table, at.part(0), n) {
        assert forall|t: Tuple, row: Record| within(t, ids) implies #[trigger] within(
            Tuple { row, ..t },
            ids,
        ) by {
            reveal(within);
        }
        assert forall|i: int| 0 <= i < found.alone.len() implies within(
            table[#[trigger] found.alone[i]],
            ids,
        ) by {
            lemma_one(found.alone, below(n), i);
            lemma_row(table, ids, found.alone[i]);
        }
        let alone = found.alone.map_values(
            |i: int|
                Tuple {
                    row: over(
                        table[i].row,
                        aggs.map_values(|a: AggregateOf| (a.agg.name, Value::Missing)),
                    ),
                    ..table[i]
                },
        );
        assert(all(alone, from_those(ids))) by {
            reveal(all);
        }
        assert forall|g: int| 0 <= g < found.groups.len() implies all_of(
            #[trigger] ordered(e, order, table, found.groups[g].rows, at.part(1)),
            stand_below(n),
        ) by {
            lemma_one(found.groups, hold_below(n), g);
            lemma_ordered(e, order, table, found.groups[g].rows, at.part(1), n);
        }
        assert forall|rows: Seq<Placed>, p: int, i: int|
            all(rows, stand_below(n)) && (#[trigger] nodes::parts(
                table,
                rows,
                before,
                after,
                at.part(2),
            )) is Ok && 0 <= p < nodes::parts(table, rows, before, after, at.part(2))->Ok_0.len()
                && 0 <= i < nodes::parts(
                table,
                rows,
                before,
                after,
                at.part(2),
            )->Ok_0[p].len() implies within(
            #[trigger] table[nodes::parts(table, rows, before, after, at.part(2))->Ok_0[p][i].row],
            ids,
        ) by {
            lemma_parts(table, rows, before, after, at.part(2), n);
            let part = nodes::parts(table, rows, before, after, at.part(2))->Ok_0[p];
            lemma_one(part, stand_below(n), i);
            lemma_row(table, ids, part[i].row);
        }
        broadcast use {each_row_backed, all_both, all_single};

    }
}

/// The rows of sessions are those they are counted in.
proof fn lemma_sessions(s: Sessions, table: Table, rows: Seq<Placed>, start: nat, at: Scope, n: nat)
    requires
        all(rows, stand_below(n)),
    ensures
        sessions(s, table, rows, start, at) matches Ok((_, done)) ==> all(
            done,
            |r: (int, nat, Value)| 0 <= r.0 < n,
        ),
    decreases rows.len(),
{
    broadcast use {all_none, all_push};

    if rows.len() > 0 {
        assert(rows.take(rows.len() - 1) =~= rows.drop_last());
        all_take(rows, rows.len() - 1, stand_below(n));
        lemma_one(rows, stand_below(n), rows.len() - 1);
        lemma_sessions(s, table, rows.drop_last(), start, at, n);
        reveal(all);
    } else {
        reveal(all);
    }
}

/// Of all partitions.
proof fn lemma_all_sessions(
    e: Env,
    s: Sessions,
    table: Table,
    of: Seq<Seq<int>>,
    order: Seq<By>,
    at: Scope,
    n: nat,
)
    requires
        n <= of.len(),
        forall|i: int| 0 <= i < of.len() ==> all(#[trigger] of[i], below(table.len())),
    ensures
        all_sessions(e, s, table, of, order, at, n) matches Ok((_, done)) ==> all(
            done,
            |r: (int, nat, Value)| 0 <= r.0 < table.len(),
        ),
    decreases n,
{
    if n > 0 {
        lemma_all_sessions(e, s, table, of, order, at, (n - 1) as nat);
        lemma_ordered(e, order, table, of[n - 1], at.part(0), table.len());
        if let (Ok((many, done)), Ok(rows)) = (
            all_sessions(e, s, table, of, order, at, (n - 1) as nat),
            ordered(e, order, table, of[n - 1], at.part(0)),
        ) {
            lemma_sessions(s, table, rows, many, at.part(1), table.len());
        }
        reveal(all);
    } else {
        reveal(all);
    }
}

/// The partitions of a table hold rows of it.
proof fn lemma_partitions(found: Groups, n: nat)
    requires
        all(found.groups, hold_below(n)),
        all(found.alone, below(n)),
    ensures
        all(partitions(found), |rows: Seq<int>| all(rows, below(n))),
{
    reveal(all);
}

/// `session`.
#[verifier::spinoff_prover]
pub broadcast proof fn session_backed(
    e: Env,
    table: Table,
    by: KeyedBy,
    order: Seq<By>,
    s: Sessions,
    name: Text,
    first: Option<Text>,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(table, ids),
    ensures
        #![trigger session(e, table, by, order, s, name, first, at), from_those(ids)]
        backed_if(session(e, table, by, order, s, name, first, at), ids),
{
    hide(grouped_by);
    hide(all_sessions);
    reveal(session);
    let n = table.len();
    lemma_grouped(by, table, at.part(0), n);
    if let Ok(found) = grouped_by(by, table, at.part(0), n) {
        let hold = |rows: Seq<int>| all(rows, below(n));
        lemma_partitions(found, n);
        all_shuffled(e, at.site.at(Crumb::Part(1)), partitions(found), hold);
        let of = shuffled(e, at.site.at(Crumb::Part(1)), partitions(found));
        assert forall|i: int| 0 <= i < of.len() implies all(#[trigger] of[i], below(n)) by {
            lemma_one(of, hold, i);
        }
        lemma_all_sessions(e, s, table, of, order, at.part(2), of.len());
        reveal(all);
        reveal(within);
    }
}

/// The rows a scan puts out, and the events its state comes from.
proof fn lemma_scanned(
    table: Table,
    rows: Seq<Placed>,
    state: Record,
    steps: Seq<(Says, Sets)>,
    emit: Says,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(table, ids),
        all(rows, stand_below(table.len())),
    ensures
        scanned(table, rows, state, steps, emit, at) matches Ok((_, from, out)) ==> backed(out, ids)
            && forall|id: Text| #[trigger] from.contains(id) ==> ids.contains(id),
    decreases rows.len(),
{
    hide(first_step);
    hide(set);
    broadcast use {all_none, all_push};

    if rows.len() > 0 {
        assert(rows.take(rows.len() - 1) =~= rows.drop_last());
        all_take(rows, rows.len() - 1, stand_below(table.len()));
        lemma_one(rows, stand_below(table.len()), rows.len() - 1);
        lemma_row(table, ids, rows.last().row);
        lemma_scanned(table, rows.drop_last(), state, steps, emit, at, ids);
        reveal(within);
    }
}

/// `scan`: "its own and those of the rows that set its state".
#[verifier::spinoff_prover]
pub broadcast proof fn scan_backed(
    e: Env,
    table: Table,
    by: KeyedBy,
    order: Seq<By>,
    state: Sets,
    steps: Seq<(Says, Sets)>,
    emit: Says,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(table, ids),
    ensures
        #![trigger scan(e, table, by, order, state, steps, emit, at), from_those(ids)]
        backed_if(scan(e, table, by, order, state, steps, emit, at), ids),
{
    hide(grouped_by);
    hide(ordered);
    hide(scanned);
    reveal(scan);
    let n = table.len();
    lemma_grouped(by, table, at.part(0), n);
    if let (Ok(found), Ok(first)) = (
        grouped_by(by, table, at.part(0), n),
        set(Seq::empty(), state, at.part(1)),
    ) {
        lemma_partitions(found, n);
        let of = partitions(found);
        let f = |p: int|
            match ordered(e, order, table, of[p], at.part(2)) {
                Err(stop) => Err(stop),
                Ok(rows) => match scanned(table, rows, first, steps, emit, at.part(3)) {
                    Err(stop) => Err(stop),
                    Ok((_, _, out)) => Ok(out),
                },
            };
        assert forall|p: int| 0 <= p < of.len() implies backed_if(#[trigger] f(p), ids) by {
            lemma_one(of, |rows: Seq<int>| all(rows, below(n)), p);
            lemma_ordered(e, order, table, of[p], at.part(2), n);
            if let Ok(rows) = ordered(e, order, table, of[p], at.part(2)) {
                lemma_scanned(table, rows, first, steps, emit, at.part(3), ids);
            }
        }
        all_each_row(of.len(), f, from_those(ids));
    }
}

/// `keep`.
#[verifier::spinoff_prover]
pub broadcast proof fn keep_backed(
    e: Env,
    table: Table,
    k: nat,
    per: KeyedBy,
    order: Seq<By>,
    ties: KeepTies,
    past: PastKeep,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(table, ids),
    ensures
        #![trigger keep(e, table, k, per, order, ties, past, at), from_those(ids)]
        backed_if(keep(e, table, k, per, order, ties, past, at), ids),
{
    hide(grouped_by);
    hide(ordered);
    reveal(keep);
    let n = table.len();
    lemma_grouped(per, table, at.part(0), n);
    if let Ok(found) = grouped_by(per, table, at.part(0), n) {
        let of_group = |g: int|
            match ordered(e, order, table, found.groups[g].rows, at.part(1)) {
                Err(stop) => Err(stop),
                Ok(rows) => if rows.len() <= k {
                    Ok(rows)
                } else {
                    match past {
                        PastKeep::Fail => Err(Stop::Run),
                        PastKeep::Off => Err(Stop::Off),
                        PastKeep::Cut => if ties is All && k > 0 {
                            Ok(
                                rows.filter(
                                    |p: Placed|
                                        !(places(
                                            order,
                                            p.place,
                                            rows[k - 1].place,
                                            order.len(),
                                        ) is After),
                                ),
                            )
                        } else {
                            Ok(rows.take(k as int))
                        },
                    }
                },
            };
        assert forall|g: int| 0 <= g < found.groups.len() implies all_of(
            #[trigger] of_group(g),
            stand_below(n),
        ) by {
            broadcast use {all_kept, all_take};

            lemma_one(found.groups, hold_below(n), g);
            lemma_ordered(e, order, table, found.groups[g].rows, at.part(1), n);
        }
        all_each_row(found.groups.len(), of_group, stand_below(n));
        if let Ok(rows) = each_row(found.groups.len(), of_group) {
            let nth = rows.map_values(|p: Placed| p.row);
            assert(all(nth, below(n))) by {
                reveal(all);
            }
            lemma_those(table, found.alone, ids);
            lemma_those(table, nth, ids);
            all_both(those(table, found.alone), those(table, nth), from_those(ids));
        }
    }
}

/// `join`: "those of the rows it combines", and for `semi` and `anti` "only
/// its left row's".
#[verifier::spinoff_prover]
pub broadcast proof fn join_backed(
    kind: JoinKind,
    left: Table,
    right: Table,
    left_by: KeyedBy,
    right_by: KeyedBy,
    condition: Option<Says>,
    names: Map<Text, Text>,
    clash: Clash,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(left, ids),
        kind is Semi || kind is Anti || backed(right, ids),
    ensures
        #![trigger join(kind, left, right, left_by, right_by, condition, names, clash, at), from_those(ids)]
        backed_if(join(kind, left, right, left_by, right_by, condition, names, clash, at), ids),
{
    hide(side_keys);
    reveal(join);
    broadcast use {crate::spent::each_is_there, all_there, all_kept, all_both};

    if let (Ok(left_keys), Ok(right_keys)) = (
        side_keys(left_by, left, at.part(0)),
        side_keys(right_by, right, at.part(1)),
    ) {
        let of_left = |i: int|
            each_row(
                right.len(),
                |j: int|
                    if !share(left_keys[i], right_keys[j]) {
                        Ok(Seq::empty())
                    } else {
                        match condition {
                            None => Ok(seq![j]),
                            Some(says) => match says(
                                at.part(2).part(i as nat).on(j as nat, Seq::empty()).beside(
                                    "left"@,
                                    left[i].row,
                                ).beside("right"@, right[j].row),
                            ) {
                                Ok(Truth::True) => Ok(seq![j]),
                                Ok(_) => Ok(Seq::empty()),
                                Err(stop) => Err(stop),
                            },
                        }
                    },
            );
        assert forall|i: int| all_of(#[trigger] of_left(i), below(right.len())) by {
            assert forall|one: Seq<int>|
                one.len() == 1 && 0 <= one[0] < right.len() implies #[trigger] all(
                one,
                below(right.len()),
            ) by {
                reveal(all);
            }
            all_none(below(right.len()));
            broadcast use numbers_each_row;

        }
        if let Ok(matches) = each(left.len(), of_left) {
            assert forall|i: int| 0 <= i < left.len() implies all(
                #[trigger] matches[i],
                below(right.len()),
            ) by {
                assert(of_left(i) == Ok::<_, Stop>(matches[i]));
            }
            let other = |j: int| renamed(right[j].row, names);
            let of = Seq::new(
                left.len(),
                |i: int|
                    matches[i].map_values(
                        |j: int|
                            Tuple {
                                row: paired(left[i].row, other(j), clash),
                                behind: left[i].behind.union(right[j].behind),
                            },
                    ),
            );
            if !(kind is Semi || kind is Anti) {
                assert forall|i: int| 0 <= i < of.len() implies all(
                    #[trigger] of[i],
                    from_those(ids),
                ) by {
                    assert(all(matches[i], below(right.len())));
                    lemma_row(left, ids, i);
                    reveal(all);
                    reveal(within);
                }
                all_flat(of, from_those(ids));
                let alone = all_rows(right).filter(
                    |j: int|
                        right_keys[j].len() > 0 && !exists|i: int|
                            0 <= i < left.len() && (#[trigger] matches[i]).contains(j),
                );
                assert(all(alone, below(right.len())));
                assert(backed(alone.map_values(|j: int| Tuple { row: other(j), ..right[j] }), ids))
                    by {
                    reveal(all);
                    reveal(within);
                }
            }
            let with_match = all_rows(left).filter(|i: int| matches[i].len() > 0);
            let without = all_rows(left).filter(
                |i: int| matches[i].len() == 0 && left_keys[i].len() > 0,
            );
            lemma_those(left, with_match, ids);
            lemma_those(left, without, ids);
        }
    }
}

/// What each number gives, as numbers.
pub broadcast proof fn numbers_each_row(n: nat, f: spec_fn(int) -> Fate<Seq<int>>, most: nat)
    requires
        forall|i: int| 0 <= i < n ==> all_of(#[trigger] f(i), below(most)),
    ensures
        #[trigger] all_of(each_row(n, f), below(most)),
{
    all_each_row(n, f, below(most));
}

/// A chain is of rows of the table.
proof fn lemma_chains(links: Seq<Link>, chain: Seq<int>, max: Option<nat>, most: nat)
    requires
        all(chain, below(links.len())),
    ensures
        all(chains(links, chain, max, most), |c: Seq<int>| all(c, below(links.len()))),
    decreases most, 1nat, 0nat,
{
    broadcast use {all_single, all_both};

    if !(most == 0 || max == Some(chain.len())) {
        lemma_longer(links, chain, max, most, links.len());
    }
}

/// And those that go on from it.
proof fn lemma_longer(links: Seq<Link>, chain: Seq<int>, max: Option<nat>, most: nat, n: nat)
    requires
        all(chain, below(links.len())),
        n <= links.len(),
    ensures
        all(longer(links, chain, max, most, n), |c: Seq<int>| all(c, below(links.len()))),
    decreases most, 0nat, n,
{
    broadcast use {all_none, all_both, all_push};

    if n > 0 && most > 0 {
        let j = n - 1;
        lemma_longer(links, chain, max, most, j as nat);
        lemma_chains(links, chain.push(j), max, (most - 1) as nat);
    }
}

/// `path`.
#[verifier::spinoff_prover]
pub broadcast proof fn path_backed(
    table: Table,
    from: Reads,
    to: Reads,
    min: nat,
    max: Option<nat>,
    time: Option<Reads>,
    start: Option<Says>,
    end: Option<Says>,
    names: (Text, Text, Text),
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(table, ids),
    ensures
        #![trigger path(table, from, to, min, max, time, start, end, names, at), from_those(ids)]
        backed_if(path(table, from, to, min, max, time, start, end, names, at), ids),
{
    hide(holds_on);
    hide(chains);
    reveal(path);
    let n = table.len();
    let link = |i: int|
        {
            let here = |n: nat| at.part(n).on(i as nat, table[i].row);
            match both(
                both(from(here(0)), to(here(1))),
                both(
                    match time {
                        Some(time) => time(here(2)),
                        None => Ok(Value::Missing),
                    },
                    both(
                        holds_on(start, table, i, at.part(3)),
                        holds_on(end, table, i, at.part(4)),
                    ),
                ),
            ) {
                Err(stop) => Err(stop),
                Ok(((f, t), (when, (starts, ends)))) => Ok(
                    seq![
                        Link {
                            row: i,
                            from: key(f),
                            to: key(t),
                            time: match time {
                                Some(_) => Some(key(when)),
                                None => None,
                            },
                            starts: starts || start is None,
                            ends: ends || end is None,
                        },
                    ],
                ),
            }
        };
    let of_table = |l: Link| 0 <= l.row < n;
    assert forall|i: int| 0 <= i < n implies all_of(#[trigger] link(i), of_table) by {
        reveal(all);
    }
    all_each_row(n, link, of_table);
    if let Ok(links) = each_row(n, link) {
        let many = links.len();
        let hold = |c: Seq<int>| all(c, below(many));
        let numbers = Seq::new(many, |i: int| i);
        let opens = |i: int| links[i].starts && max != Some(0nat);
        let first = numbers.filter(opens);
        let of = first.map_values(|i: int| chains(links, seq![i], max, many));
        assert(all(numbers, below(many))) by {
            reveal(all);
        }
        all_kept(numbers, opens, below(many));
        assert forall|i: int| 0 <= i < of.len() implies all(#[trigger] of[i], hold) by {
            lemma_one(first, below(many), i);
            all_single(first[i], below(many));
            lemma_chains(links, seq![first[i]], max, many);
        }
        all_flat(of, hold);
        let ends = |c: Seq<int>| min <= c.len() && links[c.last()].ends;
        let kept = of.flatten().filter(ends);
        all_kept(of.flatten(), ends, hold);
        let row = |c: Seq<int>|
            with(
                over(
                    prefixed(names.0, table[links[c[0]].row].row),
                    prefixed(names.1, table[links[c.last()].row].row),
                ),
                names.2,
                Value::Int(c.len() as int),
            );
        let read = |c: Seq<int>| c.map_values(|i: int| links[i].row);
        let rows = kept.map_values(
            |c: Seq<int>| Tuple { row: row(c), behind: behind(those(table, read(c))) },
        );
        assert forall|i: int| 0 <= i < rows.len() implies within(#[trigger] rows[i], ids) by {
            lemma_one(kept, hold, i);
            assert(all(read(kept[i]), below(n))) by {
                reveal(all);
            }
            lemma_those(table, read(kept[i]), ids);
            lemma_behind(those(table, read(kept[i])), ids);
        }
        assert(backed(rows, ids)) by {
            reveal(all);
        }
        assert(path(table, from, to, min, max, time, start, end, names, at)->Ok_0 =~= rows);
    }
}

/// The rows an `apply` makes of one.
proof fn lemma_joined_rows(t: Tuple, found: Table, ids: ISet<Text>)
    requires
        within(t, ids),
        backed(found, ids),
    ensures
        backed(
            found.map_values(
                |r: Tuple| Tuple { row: merged(t.row, r.row), behind: t.behind.union(r.behind) },
            ),
            ids,
        ),
{
    reveal(all);
    reveal(within);
}

/// `apply`.
#[verifier::spinoff_prover]
pub broadcast proof fn apply_backed(
    e: Env,
    table: Table,
    params: Sets,
    inner: spec_fn(Scope) -> Fate<Table>,
    left: bool,
    max: Option<nat>,
    past: Option<PastApply>,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        backed(table, ids),
        forall|at: Scope| #[trigger] there(at) ==> backed_if(inner(at), ids),
    ensures
        #[trigger] all_of(apply(e, table, params, inner, left, max, past, at), from_those(ids)),
{
    reveal(apply);
    let n = table.len();
    let over_it = max matches Some(most) && most < n;
    let rows = if over_it {
        shuffled(e, at.site.at(Crumb::Part(0)), all_rows(table)).take(max->0 as int)
    } else {
        all_rows(table)
    };
    assert(all(rows, below(n))) by {
        broadcast use {all_there, all_shuffled, all_take};

    }
    assert forall|k: int| 0 <= k < rows.len() implies within(table[#[trigger] rows[k]], ids) by {
        lemma_one(rows, below(n), k);
        lemma_row(table, ids, rows[k]);
    }
    assert forall|at: Scope| #[trigger] backed_if(inner(at), ids) by {
        crate::spent::is_there(at);
    }
    let f = |k: int|
        {
            let t = table[rows[k]];
            let here = at.on(rows[k] as nat, t.row);
            match set(Seq::empty(), params, here.part(0)) {
                Err(stop) => Err(stop),
                Ok(given) => match inner(Scope { row: Seq::empty(), ..here.part(1).given(given) }) {
                    Err(stop) => Err(stop),
                    Ok(found) => Ok(
                        if found.len() == 0 && left {
                            seq![t]
                        } else {
                            found.map_values(
                                |r: Tuple|
                                    Tuple {
                                        row: merged(t.row, r.row),
                                        behind: t.behind.union(r.behind),
                                    },
                            )
                        },
                    ),
                },
            }
        };
    assert forall|k: int| 0 <= k < rows.len() implies backed_if(#[trigger] f(k), ids) by {
        let t = table[rows[k]];
        let here = at.on(rows[k] as nat, t.row);
        all_single(t, from_those(ids));
        if let Ok(given) = set(Seq::empty(), params, here.part(0)) {
            let there = Scope { row: Seq::empty(), ..here.part(1).given(given) };
            assert(backed_if(inner(there), ids));
            if let Ok(found) = inner(there) {
                lemma_joined_rows(t, found, ids);
            }
        }
    }
    all_each_row(rows.len(), f, from_those(ids));
}

} // verus!
