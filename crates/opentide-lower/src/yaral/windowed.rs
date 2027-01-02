//! The rows that one input gives the joins in one window of `match`.
//!
//! What is proved ([`lemma_paned_rows`]): of the rows of an input of events under a window of
//! blocks or hops, those whose `$ws` is the start of a window of the meaning are the events and
//! copies of the variable that the window keeps (`stages::groups::keeps`), of which the lines
//! about it alone hold, as often. An input that is a data table has all its rows in each window.
//! That the plan which `Lowering::joined` takes of an input is this one is [`lemma_plan_paned`].
//!
//! Ghost only.

use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::text::fits;
use opentide_semantics::value::{Record, Text, Value, column, one, value_at};
use opentide_yaral::reading::Window as Matched;
use vstd::prelude::*;

use super::Lowering;
use super::carried::{
    above, carried_row, carries, has_as, is_carried, lemma_carried_rows, only_carried,
};
use super::chosen::{lemma_filter_same, lemma_spread_from, spread};
use super::fed::{Fed, fed_right, own_hold};
use super::fits::has_own;
use super::joins::{
    columns_of, detections_at, events_at, in_blocks, in_windows, input_over, names_of_bound,
    open_name, plan_of, reads_as_told, same_columns, same_tests,
};
use super::linked::plain_inputs;
use super::matched::{along, lemma_along_filter, matched};
use super::meaning::asked::From;
use super::meaning::stages::copies::{Copy, copies_of, unnested};
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Bound, Ctx, excluded, options, rows_of, source_of};
use super::meaning::stages::groups::{
    Span, all_intervals, keeps, meets, nanos, spans_of, step_name,
};
use super::meaning::stages::reads::variables;
use super::query::{Events, Window};
use super::read_rows::{Reads, all_bounds, lemma_options, lemma_read_rows, reads_over, row_is};
use super::sifted::lemma_kept_twice;
use super::spans::{
    Lie, lemma_blocks_spread, lemma_event_time, lemma_hops_spread, lemma_kept_rows, lies,
    own_starts, stamped, starts_at, window_rows,
};
use super::windows::{
    block_start, hops_over, lemma_hopped_rows, lemma_tumbled_rows, timed, tumbles,
};
use crate::form::{Predicate, Term};
use crate::made::says_plan;
use crate::told::rows::within;

verus! {

/// A row of an input with the columns of its window, where it has a time.
pub(super) open spec fn under_window(lie: Option<Lie>, start: int, low: Tuple) -> Tuple {
    match lie {
        Some(l) => stamped(l, low, start),
        None => low,
    }
}

/// Whether a window that a row of an input is in is one of those that hold its time.
pub(super) open spec fn of_its_time(lie: Option<Lie>, start: int, low: Tuple) -> bool {
    lie matches Some(l) ==> own_starts(l, time_of()(low.row)).contains(start)
}

/// Whether a row that a join takes of an input is that of an event and copy in the window that
/// starts at a time, which holds the event's.
pub(super) open spec fn paned_row(
    f: Fed,
    lie: Option<Lie>,
    start: int,
    u: Tuple,
    b: Bound,
) -> bool {
    exists|low: Tuple| #[trigger]
        row_is(f.reads, low, b) && of_its_time(lie, start, low) && u.behind == low.behind
            && carried_row(f.reads.input, f.names, under_window(lie, start, low).row, u.row)
            && only_carried(f.reads.input, f.names, u.row)
}

/// Whether a value is the start of a window of the meaning.
pub(super) open spec fn starts_some(ctx: Ctx, asked: Matched, v: Value) -> bool {
    exists|sp: Span| #[trigger] spans_of(ctx, asked).contains(sp) && v == Value::Time(sp.start)
}

/// The window of a row that a join takes of events is one of the meaning.
pub(super) proof fn lemma_pane_known(
    ctx: Ctx,
    asked: Matched,
    var: Text,
    f: Fed,
    l: Lie,
    start: int,
    u: Tuple,
    b: Bound,
)
    requires
        clocked(ctx, var, f, Some(l)),
        variables(ctx.query).contains(var),
        lies(ctx.base.env, asked, l),
        rows_of(ctx, var).len() == f.reads.events.len(),
        paned_row(f, Some(l), start, u, b),
    ensures
        starts_some(ctx, asked, Value::Time(start)),
{
    let low = choose|low: Tuple| #[trigger]
        row_is(f.reads, low, b) && of_its_time(Some(l), start, low) && u.behind == low.behind
            && carried_row(f.reads.input, f.names, under_window(Some(l), start, low).row, u.row)
            && only_carried(f.reads.input, f.names, u.row);
    assert(b.row < f.reads.events.len());
    let t = rows_of(ctx, var)[b.row as int].time->0;
    assert(timed(low.row, "$time"@, t));
    assert(time_of()(low.row) == t);
    lemma_event_time(ctx, var, b.row as int, t);
    let sp = super::spans::span_at(l, start);
    super::spans::lemma_own_spans(ctx, asked, l, t, sp);
    assert(spans_of(ctx, asked).contains(sp));
}

/// Whether it is that in some window.
pub(super) open spec fn paned_in_some(f: Fed, lie: Option<Lie>, u: Tuple, b: Bound) -> bool {
    exists|start: int| #[trigger] paned_row(f, lie, start, u, b)
}

/// Whether it is that of some event and copy.
pub(super) open spec fn of_some_pane(f: Fed, lie: Option<Lie>, u: Tuple) -> bool {
    exists|b: Bound| #[trigger] paned_in_some(f, lie, u, b)
}

/// Whether a row that has a window is in the one that starts at a time.
pub(super) open spec fn in_pane(f: Fed, lie: Option<Lie>, start: int, u: Tuple) -> bool {
    lie is Some ==> value_at(u.row, above(f.reads.input, "$ws"@)) == Value::Time(start)
}

/// Whether a plan is that of the rows of an input with the windows of `match` on them.
pub(super) open spec fn feeds_paned(
    f: Fed,
    lie: Option<Lie>,
    seconds: int,
    j: formal::Json,
) -> bool {
    exists|m: formal::Json, k: formal::Json|
        #![trigger carries(f.reads.input, j, m, f.mark, f.names), reads_over(f.reads.input, k, f.base, f.reads.bound, f.tests)]
        carries(f.reads.input, j, m, f.mark, f.names) && reads_over(
            f.reads.input,
            k,
            f.base,
            f.reads.bound,
            f.tests,
        ) && match lie {
            Some(l) => if l.hop {
                hops_over(m, k, "$time"@, seconds, (step_name(seconds), "yaral:hop_origin"@))
            } else {
                tumbles(m, k, "$time"@, seconds, "yaral:tumbling_origin"@)
            },
            None => m == k,
        }
}

/// Every row of the source of every variable.
pub(super) open spec fn any_row() -> spec_fn(Text, Source) -> bool {
    |v: Text, row: Source| true
}

/// Whether an input is events with a time that its rows have in `$time`, whose windows start at
/// a time that a time can say, or else rows with no time, those of a data table.
pub(super) open spec fn clocked(ctx: Ctx, var: Text, f: Fed, lie: Option<Lie>) -> bool {
    match lie {
        Some(l) => source_of(ctx, var) is Events && f.reads.input.source is Events && forall|
            low: Tuple,
            b: Bound,
        | #[trigger]
            row_is(f.reads, low, b) && b.row < rows_of(ctx, var).len() ==> (rows_of(
                ctx,
                var,
            )[b.row as int].time matches Some(t) && timed(low.row, "$time"@, t) && fits(
                block_start(t, l.size, l.origin),
            )),
        None => source_of(ctx, var) is Table,
    }
}

/// The time of a row.
pub(super) open spec fn time_of() -> spec_fn(Record) -> int {
    |row: Record| column(Value::Map(row), "$time"@)->Time_0
}

/// The options of a variable that a window keeps are those of all its rows that it keeps.
pub(super) proof fn lemma_options_kept(ctx: Ctx, var: Text, keep: spec_fn(Text, Source) -> bool)
    ensures
        options(ctx, var, keep) == options(ctx, var, any_row()).filter(
            |b: Bound| keep(var, rows_of(ctx, var)[b.row as int]),
        ),
{
    let rows = rows_of(ctx, var);
    let kept = |b: Bound| keep(var, rows[b.row as int]);
    let of = |i: int|
        copies_of(source_of(ctx, var), rows[i].record, unnested(ctx.query, var)).filter(
            |c: Copy| !excluded(ctx, var, rows[i].record, c),
        ).map_values(|c: Copy| Bound { row: i as nat, copy: c });
    let some = Seq::new(
        rows.len(),
        |i: int|
            if keep(var, rows[i]) {
                of(i)
            } else {
                Seq::empty()
            },
    );
    let every = Seq::new(
        rows.len(),
        |i: int|
            if any_row()(var, rows[i]) {
                of(i)
            } else {
                Seq::empty()
            },
    );
    assert(options(ctx, var, keep) == some.flatten()) by {
        assert(some =~= Seq::new(
            rows.len(),
            |i: int|
                if keep(var, rows[i]) {
                    copies_of(source_of(ctx, var), rows[i].record, unnested(ctx.query, var)).filter(
                        |c: Copy| !excluded(ctx, var, rows[i].record, c),
                    ).map_values(|c: Copy| Bound { row: i as nat, copy: c })
                } else {
                    Seq::empty()
                },
        ));
    }
    assert(options(ctx, var, any_row()) == every.flatten()) by {
        assert(every =~= Seq::new(
            rows.len(),
            |i: int|
                if any_row()(var, rows[i]) {
                    copies_of(source_of(ctx, var), rows[i].record, unnested(ctx.query, var)).filter(
                        |c: Copy| !excluded(ctx, var, rows[i].record, c),
                    ).map_values(|c: Copy| Bound { row: i as nat, copy: c })
                } else {
                    Seq::empty()
                },
        ));
    }
    opentide_semantics::algebra::seqs::lemma_filter_flatten(every, kept);
    let left = every.map_values(|s: Seq<Bound>| s.filter(kept));
    assert forall|i: int| 0 <= i < rows.len() implies left[i] == some[i] by {
        assert(every[i] == of(i));
        assert forall|k: int| 0 <= k < of(i).len() implies kept(#[trigger] of(i)[k]) == keep(
            var,
            rows[i],
        ) by {}
        if keep(var, rows[i]) {
            opentide_semantics::algebra::seqs::lemma_filter_all(of(i), kept);
        } else {
            opentide_semantics::algebra::seqs::lemma_filter_none(of(i), kept);
        }
    }
    assert(left =~= some);
}

/// The rows of an input before a join takes them, with its windows, are those of its events
/// and copies, one for each window that holds the event.
pub(super) proof fn lemma_paned_below(
    ctx: Ctx,
    window: Matched,
    var: Text,
    f: Fed,
    l: Lie,
    seconds: int,
    m: formal::Json,
    k: formal::Json,
    p: means::Plan,
    at: Scope,
) -> (below: (Table, Seq<Bound>))
    requires
        reads_over(f.reads.input, k, f.base, f.reads.bound, f.tests),
        if l.hop {
            hops_over(m, k, "$time"@, seconds, (step_name(seconds), "yaral:hop_origin"@))
        } else {
            tumbles(m, k, "$time"@, seconds, "yaral:tumbling_origin"@)
        },
        fed_right(ctx, any_row(), var, f),
        clocked(ctx, var, f, Some(l)),
        f.reads.world.env == ctx.base.env,
        lies(ctx.base.env, window, l),
        window.seconds == Some(seconds as i64),
        0 < seconds <= i64::MAX,
        nanos(seconds) <= i64::MAX,
        says_plan(m, p),
        within(at, f.reads.at),
    ensures
        table(f.reads.world, p, at) matches Ok(rows) ==> {
            &&& rows == spread(below.0, window_rows(l, time_of()))
            &&& along(below.0, below.1, |low: Tuple, b: Bound| row_is(f.reads, low, b))
            &&& below.1.to_multiset() == options(ctx, var, any_row()).filter(
                own_hold(f),
            ).to_multiset()
        },
{
    let (r, w) = (f.reads, f.reads.world);
    let read = unnested(ctx.query, var);
    let times = time_of();
    let size = nanos(seconds);
    assert(l.size == size);
    let is = |low: Tuple, b: Bound| row_is(r, low, b);
    let (pb, atb) = if l.hop {
        super::windows::lemma_hop_reads(
            m,
            k,
            "$time"@,
            seconds,
            (step_name(seconds), "yaral:hop_origin"@),
            p,
        );
        (*p->Hop_input, at.part(0))
    } else {
        lemma_tumbled_rows(
            w,
            m,
            k,
            "$time"@,
            seconds,
            "yaral:tumbling_origin"@,
            l.origin,
            p,
            at,
            r.at,
            times,
        )
    };
    let low = lemma_read_rows(r, read, f.tests, f.hold, f.base, k, pb, atb);
    lemma_options(ctx, var, r.events, any_row());
    if let Ok(rows) = table(w, pb, atb) {
        assert(table(w, low.0, low.1) == Ok::<_, opentide_semantics::env::Stop>(r.events));
        let want = options(ctx, var, any_row()).filter(own_hold(f));
        assert(matched(rows, want, is));
        let bs = choose|bs: Seq<Bound>| #[trigger]
            along(rows, bs, is) && bs.to_multiset() == want.to_multiset();
        assert forall|i: int| 0 <= i < rows.len() implies timed(
            (#[trigger] rows[i]).row,
            "$time"@,
            times(rows[i].row),
        ) && fits(block_start(times(rows[i].row), size, l.origin)) by {
            assert(is(rows[i], bs[i]));
            assert(row_is(r, rows[i], bs[i]));
        }
        if l.hop {
            lemma_hopped_rows(
                w,
                m,
                k,
                "$time"@,
                seconds,
                (step_name(seconds), "yaral:hop_origin"@),
                l.step,
                l.origin,
                p,
                at,
                times,
            );
            lemma_hops_spread(l, rows, times);
        } else {
            lemma_blocks_spread(l, rows, times);
        }
        (rows, bs)
    } else {
        if l.hop {
            lemma_hopped_rows(
                w,
                m,
                k,
                "$time"@,
                seconds,
                (step_name(seconds), "yaral:hop_origin"@),
                l.step,
                l.origin,
                p,
                at,
                times,
            );
        }
        (Seq::empty(), Seq::empty())
    }
}

/// The rows that a join takes of an input with no time: all of them are in each window.
#[verifier::spinoff_prover]
proof fn lemma_unpaned(
    ctx: Ctx,
    sp: Span,
    var: Text,
    f: Fed,
    k: formal::Json,
    p: means::Plan,
    at: Scope,
    over: Table,
    rows: Table,
)
    requires
        reads_over(f.reads.input, k, f.base, f.reads.bound, f.tests),
        fed_right(ctx, any_row(), var, f),
        clocked(ctx, var, f, None),
        f.reads.world.env == ctx.base.env,
        says_plan(k, p),
        within(at, f.reads.at),
        table(f.reads.world, p, at) == Ok::<Table, opentide_semantics::env::Stop>(over),
        rows.len() == over.len(),
        forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] rows[i]).behind == over[i].behind && carried_row(
                f.reads.input,
                f.names,
                over[i].row,
                rows[i].row,
            ) && only_carried(f.reads.input, f.names, rows[i].row),
    ensures
        forall|i: int| 0 <= i < rows.len() ==> of_some_pane(f, None, #[trigger] rows[i]),
        matched(
            rows.filter(|u: Tuple| in_pane(f, None, sp.start, u)),
            options(ctx, var, any_row()).filter(own_hold(f)).filter(
                |b: Bound| keeps(ctx, Some(sp))(var, rows_of(ctx, var)[b.row as int]),
            ),
            |u: Tuple, b: Bound| paned_row(f, None, sp.start, u, b),
        ),
{
    let (r, w) = (f.reads, f.reads.world);
    let read = unnested(ctx.query, var);
    let own = |u: Tuple, b: Bound| paned_row(f, None, sp.start, u, b);
    let inside = |u: Tuple| in_pane(f, None, sp.start, u);
    let kept = |b: Bound| keeps(ctx, Some(sp))(var, rows_of(ctx, var)[b.row as int]);
    let low = lemma_read_rows(r, read, f.tests, f.hold, f.base, k, p, at);
    lemma_options(ctx, var, r.events, any_row());
    assert(table(w, low.0, low.1) == Ok::<_, opentide_semantics::env::Stop>(r.events));
    let is = |t: Tuple, b: Bound| row_is(r, t, b);
    let want = options(ctx, var, any_row()).filter(own_hold(f));
    assert(matched(over, want, is));
    let bs = choose|bs: Seq<Bound>| #[trigger]
        along(over, bs, is) && bs.to_multiset() == want.to_multiset();
    assert forall|i: int| 0 <= i < rows.len() implies own(#[trigger] rows[i], bs[i])
        && of_some_pane(f, None, rows[i]) by {
        assert(is(over[i], bs[i]));
        assert(row_is(r, over[i], bs[i]));
        assert(under_window(None, sp.start, over[i]) == over[i]);
        assert(paned_row(f, None, sp.start, rows[i], bs[i]));
        assert(paned_in_some(f, None, rows[i], bs[i]));
    }
    opentide_semantics::algebra::seqs::lemma_filter_all(rows, inside);
    opentide_semantics::algebra::seqs::lemma_filter_all(want, kept);
    assert(along(rows.filter(inside), bs, own));
}

/// The rows that a join takes of an input, and those of them that are in one window: the events
/// and copies of the variable that the window keeps and of which its own lines hold.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_paned_rows(
    ctx: Ctx,
    window: Matched,
    sp: Span,
    var: Text,
    f: Fed,
    lie: Option<Lie>,
    seconds: int,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        feeds_paned(f, lie, seconds, j),
        fed_right(ctx, any_row(), var, f),
        clocked(ctx, var, f, lie),
        variables(ctx.query).contains(var),
        f.reads.world.env == ctx.base.env,
        lie matches Some(l) ==> lies(ctx.base.env, window, l),
        spans_of(ctx, window).contains(sp),
        window.seconds == Some(seconds as i64),
        0 < seconds <= i64::MAX,
        nanos(seconds) <= i64::MAX,
        says_plan(j, p),
        within(at, f.reads.at),
    ensures
        table(f.reads.world, p, at) matches Ok(rows) ==> (forall|i: int|
            0 <= i < rows.len() ==> of_some_pane(f, lie, #[trigger] rows[i])) && matched(
            rows.filter(|u: Tuple| in_pane(f, lie, sp.start, u)),
            options(ctx, var, keeps(ctx, Some(sp))).filter(own_hold(f)),
            |u: Tuple, b: Bound| paned_row(f, lie, sp.start, u, b),
        ),
{
    let (r, w) = (f.reads, f.reads.world);
    let (m, k) = choose|m: formal::Json, k: formal::Json|
        #![trigger carries(f.reads.input, j, m, f.mark, f.names), reads_over(f.reads.input, k, f.base, f.reads.bound, f.tests)]
        carries(f.reads.input, j, m, f.mark, f.names) && reads_over(
            f.reads.input,
            k,
            f.base,
            f.reads.bound,
            f.tests,
        ) && match lie {
            Some(l) => if l.hop {
                hops_over(m, k, "$time"@, seconds, (step_name(seconds), "yaral:hop_origin"@))
            } else {
                tumbles(m, k, "$time"@, seconds, "yaral:tumbling_origin"@)
            },
            None => m == k,
        };
    let mid = lemma_carried_rows(w, r.input, f.mark, f.names, m, j, p, at);
    let keep = keeps(ctx, Some(sp));
    let kept = |b: Bound| keep(var, rows_of(ctx, var)[b.row as int]);
    let every = options(ctx, var, any_row());
    let hold = own_hold(f);
    let own = |u: Tuple, b: Bound| paned_row(f, lie, sp.start, u, b);
    let inside = |u: Tuple| in_pane(f, lie, sp.start, u);
    lemma_options_kept(ctx, var, keep);
    let both = |b: Bound| hold(b) && kept(b);
    lemma_kept_twice(every, hold, kept, both);
    lemma_kept_twice(every, kept, hold, both);
    assert(options(ctx, var, keep).filter(hold) == every.filter(hold).filter(kept));
    if let Ok(rows) = table(w, p, at) {
        let over = table(w, mid.0, mid.1)->Ok_0;
        assert(table(w, mid.0, mid.1) == Ok::<_, opentide_semantics::env::Stop>(over));
        match lie {
            Some(l) => {
                let (low, bs) = lemma_paned_below(
                    ctx,
                    window,
                    var,
                    f,
                    l,
                    seconds,
                    m,
                    k,
                    mid.0,
                    mid.1,
                );
                lemma_paned_window(ctx, window, sp, var, f, l, over, rows, low, bs);
                opentide_semantics::algebra::seqs::lemma_filter_permuted(
                    bs,
                    every.filter(hold),
                    kept,
                );
                assert(along(rows.filter(inside), bs.filter(kept), own));
            },
            None => {
                lemma_unpaned(ctx, sp, var, f, k, mid.0, mid.1, over, rows);
            },
        }
    }
}

/// The rows with windows among which those of one window are found by their start.
#[verifier::spinoff_prover]
proof fn lemma_paned_window(
    ctx: Ctx,
    window: Matched,
    sp: Span,
    var: Text,
    f: Fed,
    l: Lie,
    over: Table,
    rows: Table,
    low: Table,
    bs: Seq<Bound>,
)
    requires
        clocked(ctx, var, f, Some(l)),
        variables(ctx.query).contains(var),
        lies(ctx.base.env, window, l),
        spans_of(ctx, window).contains(sp),
        rows_of(ctx, var).len() == f.reads.events.len(),
        over == spread(low, window_rows(l, time_of())),
        along(low, bs, |t: Tuple, b: Bound| row_is(f.reads, t, b)),
        rows.len() == over.len(),
        forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] rows[i]).behind == over[i].behind && carried_row(
                f.reads.input,
                f.names,
                over[i].row,
                rows[i].row,
            ) && only_carried(f.reads.input, f.names, rows[i].row),
    ensures
        forall|i: int| 0 <= i < rows.len() ==> of_some_pane(f, Some(l), #[trigger] rows[i]),
        along(
            rows.filter(|u: Tuple| in_pane(f, Some(l), sp.start, u)),
            bs.filter(|b: Bound| keeps(ctx, Some(sp))(var, rows_of(ctx, var)[b.row as int])),
            |u: Tuple, b: Bound| paned_row(f, Some(l), sp.start, u, b),
        ),
{
    let r = f.reads;
    let times = time_of();
    let each = window_rows(l, times);
    let is = |t: Tuple, b: Bound| row_is(r, t, b);
    let inside = |u: Tuple| in_pane(f, Some(l), sp.start, u);
    let kept = |b: Bound| keeps(ctx, Some(sp))(var, rows_of(ctx, var)[b.row as int]);
    let near = |t: Tuple| meets(sp, times(t.row), times(t.row));
    assert forall|i: int| 0 <= i < low.len() implies all_intervals(ctx).contains(
        (times((#[trigger] low[i]).row), times(low[i].row)),
    ) && near(low[i]) == kept(bs[i]) && row_is(r, low[i], bs[i]) by {
        assert(is(low[i], bs[i]));
        assert(row_is(r, low[i], bs[i]));
        assert(bs[i].row < r.events.len());
        let t = rows_of(ctx, var)[bs[i].row as int].time->0;
        assert(timed(low[i].row, "$time"@, t));
        assert(times(low[i].row) == t);
        lemma_event_time(ctx, var, bs[i].row as int, t);
    }
    // Each row is a row below with its window.
    assert forall|i: int| 0 <= i < rows.len() implies of_some_pane(f, Some(l), #[trigger] rows[i])
        && inside(rows[i]) == starts_at(sp.start)(over[i]) by {
        let (n, k) = lemma_spread_from(low, each, i);
        let start = own_starts(l, times(low[n].row))[k];
        assert(over[i] == stamped(l, low[n], start));
        assert(row_is(r, low[n], bs[n]));
        assert(under_window(Some(l), start, low[n]) == over[i]);
        assert(own_starts(l, times(low[n].row)).contains(start));
        assert(of_its_time(Some(l), start, low[n]));
        super::spans::lemma_stamped(l, low[n], start);
        assert(rows[i].behind == low[n].behind);
        assert(paned_row(f, Some(l), start, rows[i], bs[n]));
        assert(paned_in_some(f, Some(l), rows[i], bs[n]));
        assert(is_carried(r.input, "$ws"@));
        reveal_strlit("$ph.");
        reveal_strlit("$ws");
        assert(!"$ph."@.is_prefix_of("$ws"@));
        assert(has_as(rows[i].row, above(r.input, "$ws"@), over[i].row, "$ws"@));
        assert(value_at(over[i].row, "$ws"@) == Value::Time(start));
        super::linked::lemma_column_at(over[i].row, "$ws"@);
    }
    let same = |u: Tuple, t: Tuple|
        u.behind == t.behind && carried_row(r.input, f.names, t.row, u.row) && only_carried(
            r.input,
            f.names,
            u.row,
        );
    lemma_along_filter(rows, over, same, inside, starts_at(sp.start));
    lemma_kept_rows(ctx, window, l, sp, low, times);
    lemma_along_filter(low, bs, is, near, kept);
    let own = |u: Tuple, b: Bound| paned_row(f, Some(l), sp.start, u, b);
    let (some, few) = (rows.filter(inside), low.filter(near));
    lemma_filter_same(low, near, |t: Tuple| meets(sp, times(t.row), times(t.row)));
    assert forall|i: int| 0 <= i < some.len() implies own(
        #[trigger] some[i],
        bs.filter(kept)[i],
    ) by {
        let t = over.filter(starts_at(sp.start))[i];
        assert(same(some[i], t));
        assert(t == stamped(l, few[i], sp.start));
        assert(is(few[i], bs.filter(kept)[i]));
        assert(row_is(r, few[i], bs.filter(kept)[i]));
        super::spans::lemma_stamped(l, few[i], sp.start);
        assert(of_its_time(Some(l), sp.start, few[i])) by {
            assert(low.filter(near).contains(few[i]));
            low.lemma_filter_contains_rev(near, few[i]);
            let m = choose|m: int| 0 <= m < low.len() && low[m] == few[i];
            assert(all_intervals(ctx).contains((times(low[m].row), times(low[m].row))));
            super::spans::lemma_own_spans(ctx, window, l, times(low[m].row), sp);
        }
    }
}

/// The plan that a join takes of an input is that of its rows with what the lines about it alone
/// give and the windows of `match` on them, where it is events.
pub(super) proof fn lemma_plan_paned(
    l: Lowering,
    events: Events,
    window: Window,
    input: int,
    j: formal::Json,
    like: Fed,
    lie: Lie,
) -> (f: Fed)
    requires
        plan_of(l, events, Some(window), input, j),
        plain_inputs(l),
        l.profile.says().language == "yaral"@,
        0 <= input < l.inputs@.len(),
        in_blocks(window),
        !detections_at(l, input),
        lie.hop == (window.kind is Hop),
    ensures
        feeds_paned(
            f,
            if events_at(l, input) {
                Some(lie)
            } else {
                None
            },
            window.seconds as int,
            j,
        ),
        f.reads == (Reads { input: l.inputs@[input], bound: f.reads.bound, ..like.reads }),
        f.hold == like.hold,
        same_columns(f.reads.bound, columns_of(events.bound@[input]@)),
        same_tests(f.tests, events.filters@[input]@),
        names_of_bound(f.names, events.bound@[input]@),
        has_own(l.inputs@[input].source) ==> f.mark is None,
{
    let of = l.inputs@[input];
    let (mid, base, tag, names) = choose|
        mid: formal::Json,
        base: formal::Json,
        tag: Option<(String, Term)>,
        names: Seq<String>,
    |
        #![trigger carries(of, j, mid, tag, names), input_over(l, events, Some(window), input, mid, base)]
        carries(of, j, mid, tag, names) && input_over(l, events, Some(window), input, mid, base)
            && names_of_bound(names, events.bound@[input]@) && (has_own(of.source) ==> tag is None);
    let below = choose|below: formal::Json| #[trigger]
        reads_as_told(l, events, input, below, base) && in_windows(l, input, window, mid, below);
    assert(events_at(l, input) || l.inputs@[input].source is Table);
    let (c, t) = choose|c: Seq<(String, Term)>, t: Seq<Predicate>| #[trigger]
        reads_over(of, below, base, c, t) && same_columns(c, columns_of(events.bound@[input]@))
            && same_tests(t, events.filters@[input]@);
    let f = Fed {
        reads: Reads { input: of, bound: c, ..like.reads },
        tests: t,
        mark: tag,
        names,
        base,
        ..like
    };
    reveal_strlit("yaral");
    reveal_strlit("hop_step");
    reveal_strlit("hop_origin");
    reveal_strlit("tumbling_origin");
    reveal_strlit("yaral:hop_step:");
    reveal_strlit("yaral:hop_origin");
    reveal_strlit("yaral:tumbling_origin");
    assert(super::joins::open_step(l, window.seconds as int) =~= step_name(window.seconds as int));
    assert(open_name(l, "hop_origin"@) =~= "yaral:hop_origin"@);
    assert(open_name(l, "tumbling_origin"@) =~= "yaral:tumbling_origin"@);
    assert(carries(f.reads.input, j, mid, f.mark, f.names) && reads_over(
        f.reads.input,
        below,
        f.base,
        f.reads.bound,
        f.tests,
    ));
    f
}

} // verus!
