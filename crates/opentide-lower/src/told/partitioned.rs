//! A `window` over each whole group (#5243): frame `all`, no order, a missing part of a key being
//! like any other. Each row comes out once, with what each aggregate gives of the rows of its group.
//!
//! The groups are those that a `group` and a `keep` by the same keys read ([`is_grouped`]). The
//! rows come out group by group, in an order that the engine picks: `which` says of each row of
//! the output which row of the input it is.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{aggregate, aggregated};
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Scope, Site, Stop, Table, Tuple, each, is_order, taken};
use opentide_semantics::equation::window_is;
use opentide_semantics::form::{self, readers};
use opentide_semantics::function::present;
use opentide_semantics::json as formal;
use opentide_semantics::keys::{By, Group, Placed, as_keys, grouped_by, in_picked_order};
use opentide_semantics::lineage::each_same;
use opentide_semantics::meaning::{World, agg, aggs, frame, keyed, ordering, says, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{FrameOf, framed, windowed};
use opentide_semantics::reading::each_row_same;
use opentide_semantics::value::{Record, Value, one, over};
use opentide_semantics::words::{ListKey, MissingKey};
use vstd::prelude::*;

use super::groups::{
    are_rows, counted, has_key, in_a_group, is_bare, is_given, is_grouped, is_said, keys_by,
    keys_in, lemma_aggregate, lemma_all_grouped, lemma_members, lemma_one_key_in,
    lemma_picked_rows, lemma_rows_keys, lemma_unordered, lemma_wide_keys, read_given,
};
use super::plans::lemma_node;
use super::rows::within;
use super::sequences::lemma_each_row_is;
use super::windowed::{
    Windowed, frame_reads, gathered, group_order, lemma_each_row_ones, lemma_each_row_single,
    lemma_filter_all, lemma_filter_once, lemma_frame_says, lemma_framed, lemma_gathered_once,
    lemma_gathered_pairs, lemma_one_part, lemma_window_is, near_rows, unplaced, window_alone,
    window_group, window_row,
};
use super::{gives, lemma_each, tells};
use crate::form::{Frame, Order, Term, Value as _};
use crate::made::nodes::{
    is_node, lemma_order, lemma_set, lemma_window_says, says_aggregate, says_frame,
};
use crate::made::{each as listed_as, says_plan, says_term};

verus! {

/// Whether an aggregate reads the rows of its frame: not one that says where a row stands.
pub open spec fn reads_frame(a: means::Aggregate) -> bool {
    !(a.agg is RowNumber || a.agg is Rank || a.agg is Lag || a.agg is Lead)
}

/// Whether this is the row `i` with what each aggregate gives of the rows `members`, under its
/// column.
pub open spec fn is_beside(
    e: Env,
    rows: Table,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    members: Seq<int>,
    i: int,
    t: Tuple,
) -> bool {
    exists|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_given(
                e,
                aggs[k],
                rows,
                counted(rows, members, only[k]),
                read[k],
                #[trigger] said[k],
            )) && t == (Tuple {
            row: over(rows[i].row, Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]))),
            ..rows[i]
        })
}

/// Whether one of the groups has the row `i`, and this row is it with what is said of that group.
pub open spec fn is_beside_of_group(
    e: Env,
    rows: Table,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    groups: Seq<Group>,
    i: int,
    t: Tuple,
) -> bool {
    exists|g: int|
        0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(i) && is_beside(
            e,
            rows,
            aggs,
            read,
            only,
            groups[g].rows,
            i,
            t,
        )
}

/// Whether some rows are each row of a table once, with what is said of its group.
pub open spec fn is_beside_of_each(
    e: Env,
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    groups: Seq<Group>,
    which: Seq<int>,
    out: Table,
) -> bool {
    &&& is_grouped(rows, keys, groups)
    &&& which.len() == rows.len()
    &&& out.len() == rows.len()
    &&& which.no_duplicates()
    &&& forall|i: int| 0 <= i < rows.len() ==> #[trigger] which.contains(i)
    &&& forall|k: int|
        #![trigger which[k]]
        #![trigger out[k]]
        0 <= k < out.len() ==> 0 <= which[k] < rows.len() && is_beside_of_group(
            e,
            rows,
            aggs,
            read,
            only,
            groups,
            which[k],
            out[k],
        )
}

/// What is said of some rows is said of the same rows in any other turn.
proof fn lemma_given_turned(
    e: Env,
    a: means::Aggregate,
    rows: Table,
    one_turn: Seq<int>,
    other: Seq<int>,
    value: Option<spec_fn(Record) -> Value>,
    v: Value,
)
    requires
        one_turn.no_duplicates(),
        other.no_duplicates(),
        forall|x: int| #[trigger] one_turn.contains(x) <==> other.contains(x),
        is_given(e, a, rows, one_turn, value, v),
    ensures
        is_given(e, a, rows, other, value, v),
{
    assert(one_turn.to_set() =~= other.to_set());
    one_turn.unique_seq_to_set();
    other.unique_seq_to_set();
    let exact = choose|exact: Value| #[trigger]
        is_said(e, a, rows, one_turn, value, exact) && (v == exact || (a.estimate is Some && exists|
            site: Site,
        | #[trigger]
            (e.estimates)(site, exact) == v));
    if let Some(read) = value {
        let order = choose|order: Seq<int>| #[trigger]
            is_order(order, one_turn.len()) && {
                let every = order.map_values(|i: int| one(read(rows[one_turn[i]].row)));
                exact == aggregated(e, a, every, present(every))
            };
        let turned = Seq::new(order.len(), |j: int| other.index_of(one_turn[order[j]]));
        assert forall|j: int| 0 <= j < order.len() implies 0 <= #[trigger] turned[j] < other.len()
            && other[turned[j]] == one_turn[order[j]] by {
            assert(one_turn.contains(one_turn[order[j]]));
            assert(other.contains(one_turn[order[j]]));
        }
        assert(is_order(turned, other.len())) by {
            assert forall|i: int, j: int| 0 <= i < j < other.len() implies #[trigger] turned[i]
                != #[trigger] turned[j] by {
                assert(other[turned[i]] == one_turn[order[i]]);
                assert(other[turned[j]] == one_turn[order[j]]);
                assert(order[i] != order[j]);
            }
        }
        assert(turned.map_values(|i: int| one(read(rows[other[i]].row))) =~= order.map_values(
            |i: int| one(read(rows[one_turn[i]].row)),
        ));
    }
    assert(is_said(e, a, rows, other, value, exact));
}

/// The same of the rows of them that an aggregate reads.
proof fn lemma_beside_turned(
    e: Env,
    rows: Table,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    one_turn: Seq<int>,
    other: Seq<int>,
    i: int,
    t: Tuple,
)
    requires
        one_turn.no_duplicates(),
        other.no_duplicates(),
        forall|x: int| #[trigger] one_turn.contains(x) <==> other.contains(x),
        only.len() == aggs.len(),
        is_beside(e, rows, aggs, read, only, one_turn, i, t),
    ensures
        is_beside(e, rows, aggs, read, only, other, i, t),
{
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_given(
                e,
                aggs[k],
                rows,
                counted(rows, one_turn, only[k]),
                read[k],
                #[trigger] said[k],
            )) && t == (Tuple {
            row: over(rows[i].row, Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]))),
            ..rows[i]
        });
    assert forall|k: int| 0 <= k < aggs.len() implies is_given(
        e,
        aggs[k],
        rows,
        counted(rows, other, only[k]),
        read[k],
        #[trigger] said[k],
    ) by {
        let a = counted(rows, one_turn, only[k]);
        let b = counted(rows, other, only[k]);
        if let Some(holds) = only[k] {
            let stays = |j: int| holds(rows[j].row);
            lemma_filter_once(one_turn, stays);
            lemma_filter_once(other, stays);
            assert(a == one_turn.filter(stays));
            assert(b == other.filter(stays));
        }
        lemma_given_turned(e, aggs[k], rows, a, b, read[k], said[k]);
    }
    assert(said.len() == aggs.len());
}

/// The frame of a row of a whole group is the group.
proof fn lemma_whole_frame(w: World, f: FrameOf, table: Table, part: Seq<int>, i: int, at: Scope)
    requires
        frame_reads(f, whole_group()),
        0 <= i < part.len(),
    ensures
        framed(f, table, unplaced(part), i, at) == Ok::<Seq<int>, Stop>(part),
{
    let placed = unplaced(part);
    assert(placed.map_values(|p: Placed| p.row) =~= part);
    lemma_framed(f, whole_group(), table, placed, i, at);
    broadcast use lemma_filter_all;

    assert(near_rows(whole_group(), table, part, part[i]) =~= part);
}

/// A window with no frame.
spec fn whole_group() -> Windowed {
    Windowed { by: Seq::empty(), missing: MissingKey::Same, frame: None }
}

/// What one aggregate gives for a row of a group.
#[verifier::spinoff_prover]
proof fn lemma_beside_agg(
    w: World,
    a: means::Aggregate,
    at: Scope,
    read: Option<spec_fn(Record) -> Value>,
    only: Option<spec_fn(Record) -> bool>,
    good: spec_fn(Record) -> bool,
    table: Table,
    frame_by: FrameOf,
    part: Seq<int>,
    i: int,
    turn: Site,
    here: Scope,
)
    requires
        reads_frame(a),
        is_bare(a),
        a.of is None <==> read is None,
        a.condition is None <==> only is None,
        a.of is None ==> a.agg is Count,
        forall|there: Scope|
            #![trigger within(there, at)]
            within(there, at) && good(there.row) ==> (a.of matches Some(x) ==> gives(
                w,
                x,
                there,
                (read->Some_0)(there.row),
            )),
        forall|there: Scope|
            #![trigger within(there, at)]
            within(there, at) && good(there.row) ==> (a.condition matches Some(c) ==> tells(
                w,
                c,
                there,
                (only->Some_0)(there.row),
            )),
        within(here, at),
        frame_reads(frame_by, whole_group()),
        are_rows(part, table.len()),
        forall|j: int| 0 <= j < table.len() ==> good(#[trigger] table[j].row),
        0 <= i < part.len(),
    ensures
        windowed(
            w.env,
            agg(w, a),
            frame_by,
            Seq::<By>::empty(),
            table,
            unplaced(part),
            i,
            turn,
            here,
        ) matches Ok(v) && is_given(w.env, a, table, counted(table, part, only), read, v),
        agg(w, a).agg == a,
{
    hide(framed);
    hide(aggregate);
    hide(is_given);
    assert(agg(w, a).agg == a) by {
        reveal(agg);
    }
    lemma_whole_frame(w, frame_by, table, part, i, here.part(0));
    let there_at = here.part(1);
    if a.of is Some {
        let x = a.of->Some_0;
        assert forall|there: Scope|
            #![trigger within(there, there_at)]
            within(there, there_at) && good(there.row) implies gives(
            w,
            x,
            there,
            (read->Some_0)(there.row),
        ) by {
            assert(within(there, at));
        }
    }
    if a.condition is Some {
        let c = a.condition->Some_0;
        assert forall|there: Scope|
            #![trigger within(there, there_at)]
            within(there, there_at) && good(there.row) implies tells(
            w,
            c,
            there,
            (only->Some_0)(there.row),
        ) by {
            assert(within(there, at));
        }
    }
    lemma_aggregate(w, a, table, part, turn, there_at, read, only, good);
}

/// One row of a group.
#[verifier::spinoff_prover]
proof fn lemma_beside_row(
    w: World,
    list: Seq<means::Aggregate>,
    at: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    table: Table,
    frame_by: FrameOf,
    part: Seq<int>,
    i: int,
    run: Scope,
)
    requires
        read_given(w, list, at, read, only, good),
        forall|k: int| 0 <= k < list.len() ==> reads_frame(#[trigger] list[k]),
        within(run, at),
        frame_reads(frame_by, whole_group()),
        are_rows(part, table.len()),
        forall|j: int| 0 <= j < table.len() ==> good(#[trigger] table[j].row),
        0 <= i < part.len(),
    ensures
        window_row(w, aggs(w, list), frame_by, table, unplaced(part), i, run) matches Ok(o)
            && o.len() == 1 && is_beside(w.env, table, list, read, only, part, part[i], o[0]),
{
    hide(windowed);
    hide(is_given);
    hide(counted);
    hide(is_bare);
    hide(frame_reads);
    let by = aggs(w, list);
    let placed = unplaced(part);
    let here = run.part(3).part(part[i] as nat);
    let turn = run.part(1).site;
    assert(by.len() == list.len()) by {
        reveal(aggs);
    }
    assert(placed[i].row == part[i]);
    let f = |k: int|
        windowed(w.env, by[k], frame_by, Seq::<By>::empty(), table, placed, i, turn, here);
    assert forall|k: int| 0 <= k < by.len() implies (#[trigger] f(k)) is Ok && is_given(
        w.env,
        list[k],
        table,
        counted(table, part, only[k]),
        read[k],
        f(k)->Ok_0,
    ) && by[k].agg.name == list[k].name by {
        let a = list[k];
        assert(by[k] == agg(w, a)) by {
            reveal(aggs);
        }
        assert(reads_frame(a));
        assert(is_bare(a)) by {
            reveal(is_bare);
        }
        assert(a.of is None <==> read[k] is None);
        assert(a.condition is None <==> only[k] is None);
        assert forall|there: Scope|
            #![trigger within(there, at)]
            within(there, at) && good(there.row) implies (a.of matches Some(x) ==> gives(
            w,
            x,
            there,
            (read[k]->Some_0)(there.row),
        )) by {
            assert(within(there, at) && list[k] == a);
        }
        assert forall|there: Scope|
            #![trigger within(there, at)]
            within(there, at) && good(there.row) implies (a.condition matches Some(c) ==> tells(
            w,
            c,
            there,
            (only[k]->Some_0)(there.row),
        )) by {
            assert(within(there, at) && list[k] == a);
        }
        lemma_beside_agg(w, a, at, read[k], only[k], good, table, frame_by, part, i, turn, here);
    }
    lemma_each(by.len(), f);
    let said = each(by.len(), f)->Ok_0;
    assert forall|k: int| 0 <= k < list.len() implies is_given(
        w.env,
        list[k],
        table,
        counted(table, part, only[k]),
        read[k],
        #[trigger] said[k],
    ) by {
        assert(f(k) == Ok::<Value, Stop>(said[k]));
        assert(f(k) is Ok);
    }
    broadcast use each_same;

    let o = window_row(w, by, frame_by, table, placed, i, run);
    assert(o is Ok);
    assert forall|k: int| 0 <= k < by.len() implies (#[trigger] by[k]).agg.name == list[k].name by {
        assert(f(k) is Ok);
    }
    assert(Seq::new(by.len(), |k: int| (by[k].agg.name, said[k])) =~= Seq::new(
        list.len(),
        |k: int| (list[k].name, said[k]),
    ));
    assert(said.len() == list.len());
}

/// The rows of one group.
#[verifier::spinoff_prover]
proof fn lemma_beside_group(
    w: World,
    list: Seq<means::Aggregate>,
    at: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    table: Table,
    frame_by: FrameOf,
    members: Seq<int>,
    run: Scope,
)
    requires
        read_given(w, list, at, read, only, good),
        forall|k: int| 0 <= k < list.len() ==> reads_frame(#[trigger] list[k]),
        within(run, at),
        frame_reads(frame_by, whole_group()),
        are_rows(members, table.len()),
        forall|j: int| 0 <= j < table.len() ==> good(#[trigger] table[j].row),
    ensures
        ({
            let turn = group_order(w, table, members, run);
            &&& turn.no_duplicates()
            &&& forall|x: int| #[trigger] turn.contains(x) <==> members.contains(x)
            &&& window_group(
                w,
                aggs(w, list),
                frame_by,
                None,
                None,
                table,
                members,
                run,
            ) matches Ok(out) && out.len() == turn.len() && forall|k: int|
                0 <= k < out.len() ==> is_beside(
                    w.env,
                    table,
                    list,
                    read,
                    only,
                    members,
                    turn[k],
                    #[trigger] out[k],
                )
        }),
{
    hide(window_row);
    hide(is_beside);
    hide(read_given);
    hide(frame_reads);
    let by = aggs(w, list);
    let part = group_order(w, table, members, run);
    let placed = unplaced(part);
    lemma_picked_rows(w.env, table, members, run.part(1));
    assert(are_rows(part, table.len())) by {
        assert forall|k: int| 0 <= k < part.len() implies 0 <= #[trigger] part[k] < table.len() by {
            assert(members.contains(part[k]));
            let j = choose|j: int| 0 <= j < members.len() && members[j] == part[k];
            assert(0 <= members[j] < table.len());
        }
    }
    assert(members.no_duplicates());
    lemma_unordered(w.env, table, members, run.part(1));
    assert(in_picked_order(w.env, table, members, run.part(1)).map_values(
        |r: int| Placed { row: r, place: Seq::empty() },
    ) =~= placed);
    lemma_one_part(table, placed, run.part(2));
    let f = |i: int| window_row(w, by, frame_by, table, placed, i, run);
    let made = |i: int| f(i)->Ok_0[0];
    assert(only.len() == list.len()) by {
        reveal(read_given);
    }
    assert forall|i: int| 0 <= i < part.len() implies #[trigger] f(i) == Ok::<Table, Stop>(
        seq![made(i)],
    ) && is_beside(w.env, table, list, read, only, members, part[i], made(i)) by {
        lemma_beside_row(w, list, at, read, only, good, table, frame_by, part, i, run);
        assert(f(i)->Ok_0 =~= seq![made(i)]);
        lemma_beside_turned(w.env, table, list, read, only, part, members, part[i], made(i));
    }
    lemma_each_row_ones(placed.len(), f, made);
    let out = Seq::new(placed.len(), made);
    broadcast use {each_row_same, lemma_each_row_single};

    assert(window_group(w, by, frame_by, None, None, table, members, run) == Ok::<Table, Stop>(
        out,
    ));
    assert forall|k: int| 0 <= k < out.len() implies is_beside(
        w.env,
        table,
        list,
        read,
        only,
        members,
        part[k],
        #[trigger] out[k],
    ) by {
        assert(f(k) is Ok);
    }
}

/// What the groups give, one after the other, is each row of the table once.
#[verifier::spinoff_prover]
proof fn lemma_beside_gathered(
    e: Env,
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    list: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    groups: Seq<Group>,
    outs: spec_fn(int) -> Table,
    whichs: spec_fn(int) -> Seq<int>,
)
    requires
        is_grouped(rows, keys, groups),
        forall|row: Record| (#[trigger] keys(row)).len() == 1,
        forall|g: int|
            0 <= g < groups.len() ==> (#[trigger] whichs(g)).no_duplicates() && whichs(g).len()
                == outs(g).len(),
        forall|g: int, x: int|
            0 <= g < groups.len() ==> (#[trigger] whichs(g).contains(x)
                <==> groups[g].rows.contains(x)),
        forall|g: int, k: int|
            #![trigger outs(g)[k]]
            0 <= g < groups.len() && 0 <= k < outs(g).len() ==> is_beside(
                e,
                rows,
                list,
                read,
                only,
                groups[g].rows,
                whichs(g)[k],
                outs(g)[k],
            ),
    ensures
        is_beside_of_each(
            e,
            rows,
            keys,
            list,
            read,
            only,
            groups,
            gathered(groups.len(), whichs),
            gathered(groups.len(), outs),
        ),
{
    hide(is_beside);
    let n = groups.len();
    let which = gathered(n, whichs);
    let out = gathered(n, outs);
    assert forall|g: int, h: int, x: int|
        0 <= g < n && 0 <= h < n && #[trigger] whichs(g).contains(x) && #[trigger] whichs(
            h,
        ).contains(x) implies g == h by {
        assert(groups[g].rows.contains(x));
        assert(groups[h].rows.contains(x));
        assert(has_key(keys(rows[x].row), groups[g].values));
        assert(has_key(keys(rows[x].row), groups[h].values));
        assert(keys(rows[x].row).len() == 1);
        assert(as_keys(groups[g].values) == as_keys(groups[h].values));
    }
    lemma_gathered_once(n, whichs);
    let pair = |i: int, t: Tuple|
        0 <= i < rows.len() && is_beside_of_group(e, rows, list, read, only, groups, i, t);
    assert forall|g: int, k: int| 0 <= g < n && 0 <= k < whichs(g).len() implies pair(
        #[trigger] whichs(g)[k],
        #[trigger] outs(g)[k],
    ) by {
        let i = whichs(g)[k];
        assert(whichs(g).contains(i));
        assert(groups[g].rows.contains(i));
        assert(is_beside(e, rows, list, read, only, groups[g].rows, i, outs(g)[k]));
    }
    lemma_gathered_pairs(n, whichs, outs, pair);
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] which.contains(i) by {
        let key = keys(rows[i].row)[0];
        assert(keys(rows[i].row).len() == 1);
        assert(in_a_group(groups, keys(rows[i].row)[0]));
        let g = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(key);
        assert(has_key(keys(rows[i].row), groups[g].values));
        assert(groups[g].rows.contains(i));
        assert(whichs(g).contains(i));
    }
    assert forall|i: int| which.contains(i) implies 0 <= i < rows.len() by {
        let g = choose|g: int| 0 <= g < n && #[trigger] whichs(g).contains(i);
        assert(groups[g].rows.contains(i));
    }
    let all = Seq::new(rows.len(), |i: int| i);
    assert(all.no_duplicates());
    assert forall|i: int| which.to_set().contains(i) <==> all.to_set().contains(i) by {
        if 0 <= i < rows.len() {
            assert(all[i] == i);
        }
    }
    assert(which.to_set() =~= all.to_set());
    which.unique_seq_to_set();
    all.unique_seq_to_set();
    assert forall|k: int| #![trigger which[k]] #![trigger out[k]] 0 <= k < out.len() implies 0
        <= which[k] < rows.len() && is_beside_of_group(
        e,
        rows,
        list,
        read,
        only,
        groups,
        which[k],
        out[k],
    ) by {
        assert(pair(which[k], out[k]));
    }
}

/// The rows of a `window` over each whole group. It stops only where its input does.
pub proof fn lemma_beside_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Window { partition, order, frame, before, after, aggs, .. } && {
            &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
            &&& frame is All
            &&& before is None
            &&& after is None
            &&& partition.missing == Some(means::Choice::Set(MissingKey::Same))
            &&& partition.list == means::Choice::Set(ListKey::Whole)
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < partition.terms.len()
                    ==> #[trigger] gives(w, partition.terms[k], here, values(here.row)[k])
            &&& forall|row: Record| (#[trigger] values(row)).len() == partition.terms.len()
            &&& read_given(w, aggs, at, read, only, good)
            &&& forall|k: int| 0 <= k < aggs.len() ==> reads_frame(#[trigger] aggs[k])
        },
        table(w, *p->Window_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Window { input, partition, aggs, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|
                groups: Seq<Group>,
                which: Seq<int>,
            | #[trigger]
                is_beside_of_each(
                    w.env,
                    rows,
                    keys_by(w.env, partition, values),
                    aggs,
                    read,
                    only,
                    groups,
                    which,
                    out,
                ),
        },
{
    hide(is_beside);
    hide(window_group);
    hide(grouped_by);
    window_is(w, p, at);
    if let means::Plan::Window {
        input,
        partition,
        order,
        frame: rows_of,
        before,
        after,
        aggs: list,
    } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let by = keyed(w, partition);
            let frame_by = frame(w, rows_of);
            let run = at.part(9);
            let keys = keys_by(w.env, partition, values);
            assert(ordering(w, order) =~= Seq::<By>::empty()) by {
                reveal(ordering);
                reveal(opentide_semantics::meaning::by);
            }
            assert(says(w, before) is None && says(w, after) is None) by {
                reveal(opentide_semantics::meaning::says);
            }
            lemma_frame_says(w, rows_of, whole_group());
            assert(within(run, at));
            assert(within(run.part(0), at));
            assert(!(taken(w.env, partition.list) is Every));
            lemma_rows_keys(w, partition, run.part(0), rows, values, good);
            lemma_wide_keys(w.env, partition, values);
            lemma_all_grouped(by, rows, run.part(0), keys);
            let found = grouped_by(by, rows, run.part(0), rows.len())->Ok_0;
            let groups = found.groups;
            let n = groups.len();
            let whichs = |g: int| group_order(w, rows, groups[g].rows, run);
            let f = |g: int|
                window_group(w, aggs(w, list), frame_by, None, None, rows, groups[g].rows, run);
            let outs = |g: int| f(g)->Ok_0;
            assert forall|g: int| 0 <= g < n implies {
                &&& (#[trigger] whichs(g)).no_duplicates()
                &&& f(g) == Ok::<Table, Stop>(outs(g))
                &&& whichs(g).len() == outs(g).len()
                &&& forall|x: int| #[trigger] whichs(g).contains(x) <==> groups[g].rows.contains(x)
                &&& forall|k: int|
                    0 <= k < outs(g).len() ==> is_beside(
                        w.env,
                        rows,
                        list,
                        read,
                        only,
                        groups[g].rows,
                        whichs(g)[k],
                        #[trigger] outs(g)[k],
                    )
            } by {
                lemma_members(rows, keys, groups, g);
                lemma_beside_group(
                    w,
                    list,
                    at,
                    read,
                    only,
                    good,
                    rows,
                    frame_by,
                    groups[g].rows,
                    run,
                );
            }
            assert forall|row: Record| (#[trigger] keys(row)).len() == 1 by {
                lemma_one_key_in(values(row));
                assert(keys(row) == keys_in(MissingKey::Same, ListKey::Whole, values(row)));
            }
            lemma_beside_gathered(w.env, rows, keys, list, read, only, groups, outs, whichs);
            lemma_window_is(w, rows, by, frame_by, aggs(w, list), run);
            assert forall|g: int| 0 <= g < n implies #[trigger] f(g) == Ok::<Table, Stop>(
                outs(g),
            ) by {
                assert(whichs(g).no_duplicates());
            }
            lemma_each_row_is(n, f, outs);
            let out = gathered(n, outs);
            assert(window_alone(aggs(w, list), rows, found.alone) =~= Seq::empty());
            assert(Seq::<Tuple>::empty() + out =~= out);
            broadcast use each_row_same;

            assert(table(w, p, at) == Ok::<Table, Stop>(out));
            assert(is_beside_of_each(
                w.env,
                rows,
                keys,
                list,
                read,
                only,
                groups,
                gathered(n, whichs),
                out,
            ));
        }
    }
}

/// A `window` over each whole group, a missing part of a key being like any other, is read as that.
pub proof fn lemma_beside_node(
    j: formal::Json,
    input: formal::Json,
    per: Seq<Term>,
    order: Order,
    aggs: Seq<formal::Json>,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "window"@,
            seq![
                ("input"@, input),
                ("partition"@, listed_as(per)),
                ("missing_key"@, MissingKey::Same.formal()),
                ("order"@, order.formal()),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(aggs)),
            ],
        ),
        order.0@.len() == 0,
        says_plan(j, p),
    ensures
        p matches means::Plan::Window {
            input: q,
            partition,
            order: by,
            frame,
            before,
            after,
            aggs: of,
        } && {
            &&& says_plan(input, *q)
            &&& partition.terms.len() == per.len()
            &&& forall|k: int|
                0 <= k < per.len() ==> says_term(per[k].formal(), #[trigger] partition.terms[k])
            &&& partition.missing == Some(means::Choice::Set(MissingKey::Same))
            &&& partition.list == means::Choice::Set(ListKey::Whole)
            &&& by == means::Choice::Set(Seq::<means::OrderKey>::empty())
            &&& frame is All
            &&& before is None
            &&& after is None
            &&& of.len() == aggs.len()
            &&& forall|k: int| 0 <= k < aggs.len() ==> says_aggregate(aggs[k], #[trigger] of[k])
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("partition");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("order");
    reveal_strlit("frame");
    reveal_strlit("aggs");
    reveal_strlit("reset");
    reveal_strlit("window");
    reveal_strlit("all");
    let members = seq![
        ("input"@, input),
        ("partition"@, listed_as(per)),
        ("missing_key"@, MissingKey::Same.formal()),
        ("order"@, order.formal()),
        ("frame"@, Frame::All.formal()),
        ("aggs"@, formal::Json::List(aggs)),
    ];
    lemma_node(j, "window"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "partition"@ && members[2].0
        == "missing_key"@ && members[3].0 == "order"@ && members[4].0 == "frame"@ && members[5].0
        == "aggs"@);
    assert(get(j, "reset"@) is None);
    assert(get(j, "list_key"@) is None);
    lemma_window_says(j, p);
    if let means::Plan::Window { partition, order: by, frame, aggs: of, .. } = p {
        lemma_set::<MissingKey>(MissingKey::Same, partition.missing->0);
        lemma_order(order, by);
        assert(by->Set_0 =~= Seq::<means::OrderKey>::empty());
        assert(frame is All) by {
            reveal(says_frame);
            let deep = choose|deep: nat| #[trigger]
                form::frame(readers(deep), Frame::All.formal()) == Some(frame);
            reveal(form::frame);
        }
        assert forall|k: int| 0 <= k < per.len() implies says_term(
            per[k].formal(),
            #[trigger] partition.terms[k],
        ) by {
            assert(listed_as(per)->List_0[k] == per[k].formal());
        }
        assert forall|k: int| 0 <= k < aggs.len() implies says_aggregate(
            aggs[k],
            #[trigger] of[k],
        ) by {}
    }
}

} // verus!
