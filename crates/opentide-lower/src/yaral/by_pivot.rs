//! The joins of a query with a window before or after a pivot event, one pivot's time at a time.
//!
//! The lowering joins each event with a pivot whose window it is in, so all pivots stand in one
//! table. What is proved ([`lemma_pivot_rows`]): of the rows of the joins, those whose pivot is at
//! a time are the members of the window of that time (`stages::groups::keeps`) whose own pivot is
//! at it, as often. The window of the meaning has more members: a row of another pivot whose
//! events are all in it too, which no page leaves out (`stages::groups::has_pivot`) and which the
//! lowering has under the other pivot alone.
//!
//! Ghost only.

use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value, value_at};
use opentide_semantics::words::Clash;
use vstd::prelude::*;

use super::Lowering;
use super::by_window::{
    all_inside, inputs_inside, lemma_beside_columns, lemma_links_inside, lemma_reached_joint,
    lemma_spine_inside, lemma_told_shape, reached,
};
use super::carried::above;
use super::chosen::{all_picks, lemma_filter_same, lemma_picks_named, narrowed, passes_upto};
use super::fed::{Fed, fed_right, feeds, held_by, lemma_inputs_told, own_of_feds};
use super::joins::{events_at, in_blocks, joined_as, open_name, pivot_of};
use super::linked::{
    Chained, Said, agreed, all_told, in_window, input_at, inputs_at, lemma_left, lemma_links_read,
    lemma_links_told, lemma_passes_agreed, lemma_told_less, link_read, may_join, shows,
    starts_told, tests_hold,
};
use super::matched::{along, lemma_along_filter, matched};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::events::{
    Bound, Ctx as MeansCtx, Member, Picks, joined, options, rows_of, source_of,
};
use super::meaning::stages::groups::{Span, anchored_at, keeps, meets, nanos};
use super::meaning::stages::reads::variables;
use super::members::{
    each_holds, lemma_members_only, member_of, options_of, row_of_member, sifted_of, stands,
};
use super::paired::{Link, inputs_told, joint, link_told, links_told, pass, spine, vars_of};
use super::query::{Events, Window, WindowKind};
use super::read_rows::row_is;
use super::sifted::lemma_kept_twice;
use super::sliding::{in_reach, lemma_reach};
use super::windowed::{any_row, lemma_options_kept};
use crate::made::says_plan;
use crate::told::met::as_one;
use crate::told::rows::within;

verus! {

/// The window of the meaning for a pivot at a time.
pub(super) open spec fn span_at(ctx: MeansCtx, window: Window, time: int) -> Span {
    anchored_at(ctx.base.env, time, nanos(window.seconds as int), !(window.kind is After))
}

/// Whether a row of the `i`-th input is in the window of a pivot at a time: the pivot itself is at
/// it, and another event in the window. A data table's row has no time.
pub(super) open spec fn in_span(l: Lowering, chain: Chained, span: Span, time: int) -> spec_fn(
    int,
    Tuple,
) -> bool {
    |i: int, u: Tuple|
        events_at(l, chain[i].0 as int) ==> {
            let at = value_at(u.row, above(input_at(l, chain, i), "$time"@));
            if i == 0 {
                at == Value::Time(time)
            } else {
                at matches Value::Time(v) && meets(span, v, v)
            }
        }
}

/// Whether the rows of the first `n` inputs are.
pub(super) open spec fn all_span(l: Lowering, chain: Chained, span: Span, time: int) -> spec_fn(
    int,
    Tuple,
) -> bool {
    |n: int, t: Tuple| forall|k: int| 0 <= k < n ==> #[trigger] in_span(l, chain, span, time)(k, t)
}

/// The rows of the inputs that are.
pub(super) open spec fn own_there(
    l: Lowering,
    chain: Chained,
    feds: Seq<Fed>,
    span: Span,
    time: int,
) -> spec_fn(int, Tuple, Bound) -> bool {
    |i: int, u: Tuple, b: Bound| own_of_feds(feds)(i, u, b) && in_span(l, chain, span, time)(i, u)
}

/// Whether the pivot of some picks is at a time.
pub(super) open spec fn pivots_at(ctx: MeansCtx, pivot: Text, time: int) -> spec_fn(Picks) -> bool {
    |p: Picks| rows_of(ctx, pivot)[p[pivot].row as int].time == Some(time)
}

/// Whether the event of a variable holds what its lines ask, and is at the time if it is the
/// pivot.
pub(super) open spec fn holds_there(
    ctx: MeansCtx,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    time: int,
) -> spec_fn(Text, Bound) -> bool {
    |v: Text, b: Bound|
        held_by(vars, feds)(v, b) && (v == vars[0] ==> rows_of(ctx, v)[b.row as int].time == Some(
            time,
        ))
}

/// Whether each input is events whose times are those that `x` says, or a data table.
pub(super) open spec fn times_right(
    l: Lowering,
    ctx: MeansCtx,
    chain: Chained,
    vars: Seq<Text>,
    x: Said,
) -> bool {
    forall|i: int|
        0 <= i < chain.len() ==> if events_at(l, (#[trigger] chain[i]).0 as int) {
            source_of(ctx, vars[i]) is Events && forall|b: Bound|
                b.row < rows_of(ctx, vars[i]).len() ==> rows_of(ctx, vars[i])[b.row as int].time
                    == Some(#[trigger] (x.time)(i, b))
        } else {
            source_of(ctx, vars[i]) is Table
        }
}

/// What is asked of the window: it is of a pivot, and has the ends that the lowering gives it.
pub(super) open spec fn pivot_right(l: Lowering, ctx: MeansCtx, window: Window, w: World) -> bool {
    &&& pivot_of(window.kind) is Some
    &&& 0 < window.seconds
    &&& w.env == ctx.base.env
    &&& window.kind is After || !crate::told::second(w.env, "yaral:window_edges"@)
    &&& open_name(l, "window_edges"@) == "yaral:window_edges"@
}

/// What is asked of the inputs.
pub(super) open spec fn feds_right(
    ctx: MeansCtx,
    w: World,
    s: Scope,
    links: Seq<Link>,
    feds: Seq<Fed>,
) -> bool {
    &&& feds.len() == links.len()
    &&& forall|i: int|
        0 <= i < links.len() ==> feeds(#[trigger] feds[i], links[i].plan) && fed_right(
            ctx,
            any_row(),
            links[i].var,
            feds[i],
        ) && feds[i].reads.world == w && feds[i].reads.at == s
}

/// The row of an input that a join takes is of a row that its source has.
proof fn lemma_own_row(ctx: MeansCtx, var: Text, feds: Seq<Fed>, i: int, u: Tuple, b: Bound)
    requires
        0 <= i < feds.len(),
        fed_right(ctx, any_row(), var, feds[i]),
        own_of_feds(feds)(i, u, b),
    ensures
        b.row < rows_of(ctx, var).len(),
{
    let reads = feds.map_values(|f: Fed| f.reads);
    assert(reads[i] == feds[i].reads);
    let low = choose|low: Tuple| #[trigger] row_is(reads[i], low, b);
    assert(row_is(feds[i].reads, low, b));
}

/// The time of a row says whether its event is in the window.
proof fn lemma_time_there(
    l: Lowering,
    ctx: MeansCtx,
    window: Window,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    x: Said,
    time: int,
    i: int,
    u: Tuple,
    b: Bound,
)
    requires
        0 <= i < chain.len(),
        feds.len() == chain.len(),
        vars.len() == chain.len(),
        fed_right(ctx, any_row(), vars[i], feds[i]),
        variables(ctx.query).contains(vars[i]),
        times_right(l, ctx, chain, vars, x),
        super::linked::times_told(l, Some(window), chain, own_of_feds(feds), x),
        pivot_of(window.kind) is Some,
        0 < window.seconds,
        own_of_feds(feds)(i, u, b),
    ensures
        ({
            let sp = span_at(ctx, window, time);
            in_span(l, chain, sp, time)(i, u) == (keeps(ctx, Some(sp))(
                vars[i],
                rows_of(ctx, vars[i])[b.row as int],
            ) && (i == 0 && events_at(l, chain[0].0 as int) ==> rows_of(
                ctx,
                vars[i],
            )[b.row as int].time == Some(time)))
        }),
{
    let sp = span_at(ctx, window, time);
    lemma_own_row(ctx, vars[i], feds, i, u, b);
    let _ = chain[i];
    if events_at(l, chain[i].0 as int) {
        let at = (x.time)(i, b);
        assert(rows_of(ctx, vars[i])[b.row as int].time == Some(at));
        super::spans::lemma_event_time(ctx, vars[i], b.row as int, at);
        assert(value_at(u.row, above(input_at(l, chain, i), "$time"@)) == Value::Time(at));
        assert(keeps(ctx, Some(sp))(vars[i], rows_of(ctx, vars[i])[b.row as int]) == meets(
            sp,
            at,
            at,
        ));
        assert(meets(sp, time, time));
    } else {
        assert(super::meaning::stages::groups::during(
            ctx,
            vars[i],
            rows_of(ctx, vars[i])[b.row as int],
        ) is None);
    }
}

/// The rows of each input that are in the window are those of the events that it keeps.
#[verifier::spinoff_prover]
proof fn lemma_inputs_there(
    l: Lowering,
    ctx: MeansCtx,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    links: Seq<Link>,
    feds: Seq<Fed>,
    time: int,
)
    requires
        links.len() == chain.len(),
        vars_of(links).no_duplicates(),
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        feds_right(ctx, w, s, links, feds),
        times_right(l, ctx, chain, vars_of(links), x),
        super::linked::times_told(l, Some(window), chain, own_of_feds(feds), x),
        pivot_of(window.kind) is Some,
        0 < window.seconds,
        events_at(l, chain[0].0 as int),
    ensures
        ({
            let sp = span_at(ctx, window, time);
            inputs_inside(
                w,
                links,
                s,
                sifted_of(
                    options_of(ctx, keeps(ctx, Some(sp))),
                    holds_there(ctx, vars_of(links), feds, time),
                ),
                own_of_feds(feds),
                own_there(l, chain, feds, sp, time),
                in_span(l, chain, sp, time),
            )
        }),
{
    let vars = vars_of(links);
    let sp = span_at(ctx, window, time);
    let keep = keeps(ctx, Some(sp));
    let (hold, more) = (held_by(vars, feds), holds_there(ctx, vars, feds, time));
    let of = sifted_of(options_of(ctx, keep), more);
    let first = sifted_of(options_of(ctx, any_row()), hold);
    let (all, own) = (own_of_feds(feds), own_there(l, chain, feds, sp, time));
    let inside = in_span(l, chain, sp, time);
    lemma_inputs_told(ctx, any_row(), w, links, s, feds);
    assert(inputs_told(w, links, s, first, all));
    assert forall|i: int, p: means::Plan, at: Scope|
        #![trigger links[i], table(w, p, at)]
        0 <= i < links.len() && says_plan(links[i].plan, p) && within(at, s) implies (table(
        w,
        p,
        at,
    ) matches Ok(rows) ==> super::by_window::each_is(
        rows,
        |u: Tuple| exists|b: Bound| #[trigger] all(i, u, b),
    ) && matched(
        rows.filter(|u: Tuple| inside(i, u)),
        of(links[i].var),
        |u: Tuple, b: Bound| own(i, u, b),
    )) by {
        if let Ok(rows) = table(w, p, at) {
            let var = links[i].var;
            assert(vars[i] == var);
            assert(vars.to_set().contains(var));
            assert(variables(ctx.query).to_set().contains(var));
            let mine = |u: Tuple, b: Bound| all(i, u, b);
            let theirs = |u: Tuple, b: Bound| own(i, u, b);
            assert(matched(rows, first(var), mine));
            let bs = choose|bs: Seq<Bound>| #[trigger]
                along(rows, bs, mine) && bs.to_multiset() == first(var).to_multiset();
            let f = |u: Tuple| inside(i, u);
            let kept = |b: Bound| keep(var, rows_of(ctx, var)[b.row as int]);
            let g = |b: Bound|
                kept(b) && (i == 0 ==> rows_of(ctx, var)[b.row as int].time == Some(time));
            let some = |u: Tuple| exists|b: Bound| #[trigger] all(i, u, b);
            assert forall|k: int| 0 <= k < rows.len() implies f(#[trigger] rows[k]) == g(bs[k])
                && some(rows[k]) by {
                assert(mine(rows[k], bs[k]));
                assert(all(i, rows[k], bs[k]));
                lemma_time_there(l, ctx, window, chain, vars, feds, x, time, i, rows[k], bs[k]);
            }
            lemma_along_filter(rows, bs, mine, f, g);
            let (few, some_bs) = (rows.filter(f), bs.filter(g));
            assert forall|k: int| 0 <= k < few.len() implies theirs(
                #[trigger] few[k],
                some_bs[k],
            ) by {
                assert(mine(few[k], some_bs[k]));
                opentide_semantics::algebra::seqs::lemma_filter_has(rows, f, few[k]);
                assert(few.contains(few[k]));
            }
            assert(along(few, some_bs, theirs));
            opentide_semantics::algebra::seqs::lemma_filter_permuted(bs, first(var), g);
            // The same events, counted by what the window keeps first.
            let every = options(ctx, var, any_row());
            let held = |b: Bound| hold(var, b);
            let last = |b: Bound| more(var, b);
            let both = |b: Bound| held(b) && g(b);
            assert(first(var) == every.filter(held));
            lemma_kept_twice(every, held, g, both);
            lemma_options_kept(ctx, var, keep);
            assert(i != 0 ==> var != vars[0]);
            lemma_kept_twice(every, kept, last, both);
            assert(of(var) == options(ctx, var, keep).filter(last));
            assert(of(var) == first(var).filter(g));
        }
    }
}

/// A row of the joins is in the window where the row of each input is.
#[verifier::spinoff_prover]
proof fn lemma_whole_there(
    l: Lowering,
    chain: Chained,
    links: Seq<Link>,
    all: spec_fn(int, Tuple, Bound) -> bool,
    span: Span,
    time: int,
)
    requires
        links.len() == chain.len(),
        vars_of(links).no_duplicates(),
        super::joint::named_apart(inputs_at(l, chain)),
        super::joint::rows_apart(inputs_at(l, chain), all),
    ensures
        all_inside(links, all, in_span(l, chain, span, time), all_span(l, chain, span, time)),
{
    let vars = vars_of(links);
    let inputs = inputs_at(l, chain);
    let inside = in_span(l, chain, span, time);
    let whole = all_span(l, chain, span, time);
    assert forall|t: Tuple, b: Bound| #[trigger] all(0, t, b) implies whole(1, t) == inside(
        0,
        t,
    ) by {
        if whole(1, t) {
            assert(inside(0, t));
        }
    }
    assert forall|n: int, t: Tuple, p: Picks, u: Tuple, b: Bound|
        #![trigger joint(vars_of(links), all, n)(t, p), all(n, u, b)]
        1 <= n < links.len() && joint(vars_of(links), all, n)(t, p) && all(n, u, b) implies whole(
        n + 1,
        as_one(t, u, Clash::Left),
    ) == (whole(n, t) && inside(n, u)) by {
        let r = as_one(t, u, Clash::Left);
        assert forall|k: int| 0 <= k <= n implies #[trigger] inside(k, r) == if k < n {
            inside(k, t)
        } else {
            inside(k, u)
        } by {
            assert(inputs[k] == input_at(l, chain, k));
            lemma_beside_columns(inputs, vars, all, n, t, p, u, b, k, "$time"@);
        }
        if whole(n + 1, r) {
            assert(inside(n, r));
            assert forall|k: int| 0 <= k < n implies #[trigger] inside(k, t) by {
                assert(inside(k, r));
            }
        }
        if whole(n, t) && inside(n, u) {
            assert forall|k: int| 0 <= k < n + 1 implies #[trigger] inside(k, r) by {
                if k < n {
                    assert(inside(k, t));
                }
            }
        }
    }
}

/// In a row of the joins whose pivot is at a time, each event is in the window of that time:
/// the test of the join that added it says so.
#[verifier::spinoff_prover]
proof fn lemma_near_pivot(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: MeansCtx,
    links: Seq<Link>,
    all: spec_fn(int, Tuple, Bound) -> bool,
    time: int,
    n: int,
    t: Tuple,
)
    requires
        links.len() == chain.len(),
        pivot_right(l, ctx, window, w),
        all_told(l, events, Some(window), chain, vars_of(links), w, s, all, x),
        links_told(
            w,
            links,
            s,
            all,
            may_join(l, events, Some(window), chain, vars_of(links), w, x),
        ),
        1 <= n <= links.len(),
        reached(w, links, s, all, n, t),
        value_at(t.row, above(input_at(l, chain, 0), "$time"@)) == Value::Time(time),
    ensures
        all_span(l, chain, span_at(ctx, window, time), time)(n, t),
    decreases n,
{
    let vars = vars_of(links);
    let inputs = inputs_at(l, chain);
    let sp = span_at(ctx, window, time);
    let inside = in_span(l, chain, sp, time);
    if n == 1 {
        assert forall|k: int| 0 <= k < 1 implies #[trigger] inside(k, t) by {}
    } else {
        let i = n - 1;
        let (a, u, b) = choose|a: Tuple, u: Tuple, b: Bound|
            t == #[trigger] as_one(a, u, Clash::Left) && reached(w, links, s, all, n - 1, a)
                && #[trigger] all(n - 1, u, b) && pass(
                w,
                links[n - 1].keys,
                links[n - 1].tests,
                s,
                a.row,
                u.row,
            );
        let p = lemma_reached_joint(w, links, s, all, i, a);
        assert forall|k: int| 0 <= k <= i implies #[trigger] inside(k, t) == if k < i {
            inside(k, a)
        } else {
            inside(k, u)
        } by {
            assert(inputs[k] == input_at(l, chain, k));
            lemma_beside_columns(inputs, vars, all, i, a, p, u, b, k, "$time"@);
        }
        assert(inputs[0] == input_at(l, chain, 0));
        lemma_beside_columns(inputs, vars, all, i, a, p, u, b, 0, "$time"@);
        lemma_near_pivot(l, events, window, chain, w, s, x, ctx, links, all, time, i, a);
        assert(inside(i, u)) by {
            if events_at(l, chain[i].0 as int) {
                let meets_all = may_join(l, events, Some(window), chain, vars, w, x);
                let q = p.insert(vars[i], b);
                let is_right = |u: Tuple, b: Bound| all(i, u, b);
                let last = |q: Picks| meets_all(i, q);
                let link = links[i];
                assert(link_told(
                    w,
                    links[i].keys,
                    link.tests,
                    s,
                    joint(vars, all, i),
                    is_right,
                    link.var,
                    last,
                ));
                assert(is_right(u, b));
                assert(last(p.insert(link.var, b)));
                assert(tests_hold(l, Some(window), chain, vars, w, x, i, q));
                assert(in_window(l, Some(window), chain, vars, w, x, 0, i, q));
                let rows = lemma_left(l, events, Some(window), chain, vars, w, s, all, x, i, a, p);
                assert(all(0, rows[0], p[vars[0]]) && shows(
                    input_at(l, chain, 0),
                    a.row,
                    rows[0].row,
                ));
                assert(vars[0] != vars[i]);
                assert(q[vars[0]] == p[vars[0]] && q[vars[i]] == b);
                assert((x.time)(0, p[vars[0]]) == time) by {
                    assert(value_at(rows[0].row, above(input_at(l, chain, 0), "$time"@))
                        == Value::Time((x.time)(0, p[vars[0]])));
                }
                let v = (x.time)(i, b);
                lemma_reach(w.env, time, v, nanos(window.seconds as int), window.kind is After);
                assert(value_at(u.row, above(input_at(l, chain, i), "$time"@)) == Value::Time(v));
            }
        }
        assert forall|k: int| 0 <= k < n implies #[trigger] inside(k, t) by {
            if k < i {
                assert(inside(k, a));
            }
        }
    }
}

/// Of picks that the window keeps, with a pivot at its time, the joins ask no more of the times.
#[verifier::spinoff_prover]
proof fn lemma_agreed_there(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    x: Said,
    ctx: MeansCtx,
    time: int,
    q: Picks,
)
    requires
        pivot_right(l, ctx, window, w),
        super::linked::pivot_first(l, Some(window), chain),
        chain.len() > 0,
        vars.len() == chain.len(),
        vars.to_set() == variables(ctx.query).to_set(),
        times_right(l, ctx, chain, vars, x),
        forall|a: int, b: int|
            0 <= a < chain.len() && 0 <= b < chain.len() && a != b ==> (#[trigger] chain[a]).0 != (
            #[trigger] chain[b]).0,
        all_picks(vars, options_of(ctx, keeps(ctx, Some(span_at(ctx, window, time))))).contains(q),
        pivots_at(ctx, vars[0], time)(q),
    ensures
        agreed(l, events, Some(window), chain, vars, w, x, q) == agreed(
            l,
            events,
            None,
            chain,
            vars,
            w,
            x,
            q,
        ),
{
    let sp = span_at(ctx, window, time);
    let of = options_of(ctx, keeps(ctx, Some(sp)));
    let n = choose|n: int| 0 <= n < all_picks(vars, of).len() && all_picks(vars, of)[n] == q;
    lemma_picks_named(vars, of, n);
    let len = chain.len() as int;
    assert forall|i: int|
        0 <= i < len && events_at(l, (#[trigger] chain[i]).0 as int) implies rows_of(
        ctx,
        vars[i],
    )[q[vars[i]].row as int].time == Some((x.time)(i, q[vars[i]])) && meets(
        sp,
        (x.time)(i, q[vars[i]]),
        (x.time)(i, q[vars[i]]),
    ) by {
        let (v, b) = (vars[i], q[vars[i]]);
        assert(vars.contains(v));
        assert(vars.to_set().contains(v));
        assert(variables(ctx.query).to_set().contains(v));
        assert(of(v).contains(b));
        lemma_option_row(ctx, v, keeps(ctx, Some(sp)), b);
        super::spans::lemma_event_time(ctx, v, b.row as int, (x.time)(i, b));
    }
    assert forall|k: int, i: int|
        0 <= k < len && 0 <= i < len && k != i implies #[trigger] in_window(
        l,
        Some(window),
        chain,
        vars,
        w,
        x,
        k,
        i,
        q,
    ) by {
        if pivot_of(window.kind) == Some(chain[k].0) && events_at(l, chain[i].0 as int) {
            assert(k == 0) by {
                let _ = chain[0];
            }
            let _ = chain[0];
            assert(rows_of(ctx, vars[0])[q[vars[0]].row as int].time == Some(
                (x.time)(0, q[vars[0]]),
            ));
            lemma_reach(
                w.env,
                time,
                (x.time)(i, q[vars[i]]),
                nanos(window.seconds as int),
                window.kind is After,
            );
        }
    }
    assert forall|k: int, i: int|
        0 <= k < len && 0 <= i < len && k != i implies #[trigger] in_window(
        l,
        None,
        chain,
        vars,
        w,
        x,
        k,
        i,
        q,
    ) by {}
}

/// A row and copy that a variable has among those that are kept.
proof fn lemma_option_row(
    ctx: MeansCtx,
    var: Text,
    keep: spec_fn(Text, super::meaning::stages::data::Source) -> bool,
    b: Bound,
)
    requires
        options(ctx, var, keep).contains(b),
    ensures
        b.row < rows_of(ctx, var).len(),
        keep(var, rows_of(ctx, var)[b.row as int]),
{
    let rows = rows_of(ctx, var);
    let each = Seq::new(
        rows.len(),
        |i: int|
            if keep(var, rows[i]) {
                super::meaning::stages::copies::copies_of(
                    source_of(ctx, var),
                    rows[i].record,
                    super::meaning::stages::copies::unnested(ctx.query, var),
                ).filter(
                    |c: super::meaning::stages::copies::Copy|
                        !super::meaning::stages::events::excluded(ctx, var, rows[i].record, c),
                ).map_values(
                    |c: super::meaning::stages::copies::Copy| Bound { row: i as nat, copy: c },
                )
            } else {
                Seq::empty()
            },
    );
    assert(options(ctx, var, keep) == each.flatten());
    let k = choose|k: int| 0 <= k < each.flatten().len() && each.flatten()[k] == b;
    let ident = |s: Seq<Bound>| s;
    assert(each.map_values(ident) =~= each);
    let (i, m) = super::chosen::lemma_spread_from(each, ident, k);
    assert(each[i][m] == b);
}

/// The rows of the joins of a query with a window before or after a pivot event, whose pivot is
/// at a time, are the members of the window of that time whose own pivot is at it: as often, one
/// for each choice of an event of the window for each variable that meets the section.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pivot_rows(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: MeansCtx,
    links: Seq<Link>,
    feds: Seq<Fed>,
    time: int,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        feds_right(ctx, w, s, links, feds),
        times_right(l, ctx, chain, vars_of(links), x),
        pivot_right(l, ctx, window, w),
        joined_as(l, events, Some(window), chain, links),
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
        all_told(l, events, Some(window), chain, vars_of(links), w, s, own_of_feds(feds), x),
        forall|q: Picks| #[trigger]
            all_picks(
                vars_of(links),
                options_of(ctx, keeps(ctx, Some(span_at(ctx, window, time)))),
            ).contains(q) ==> (each_holds(vars_of(links), held_by(vars_of(links), feds))(q)
                && agreed(l, events, None, chain, vars_of(links), w, x, q)) == stands(
                ctx,
                member_of(ctx, q),
            ),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows.filter(
                |t: Tuple|
                    value_at(t.row, above(input_at(l, chain, 0), "$time"@)) == Value::Time(time),
            ),
            joined(ctx, keeps(ctx, Some(span_at(ctx, window, time)))).filter(
                |m: Member| pivots_at(ctx, vars_of(links)[0], time)(m.picks),
            ),
            row_of_member(
                ctx,
                vars_of(links),
                own_there(l, chain, feds, span_at(ctx, window, time), time),
            ),
        ),
{
    let vars = vars_of(links);
    let n = links.len() as int;
    let some = Some(window);
    let sp = span_at(ctx, window, time);
    let keep = keeps(ctx, Some(sp));
    let (all, own) = (own_of_feds(feds), own_there(l, chain, feds, sp, time));
    let (inside, whole) = (in_span(l, chain, sp, time), all_span(l, chain, sp, time));
    let (hold, only) = (holds_there(ctx, vars, feds, time), pivots_at(ctx, vars[0], time));
    let of = sifted_of(options_of(ctx, keep), hold);
    let meets_all = may_join(l, events, some, chain, vars, w, x);
    lemma_told_shape(l, events, window, chain, w, s, x, links, all);
    lemma_links_read(j, p, links, n);
    lemma_told_less(l, events, some, chain, vars, w, s, all, own, x);
    lemma_links_told(l, events, some, chain, vars, w, s, all, x, Value::Missing, links);
    lemma_links_told(l, events, some, chain, vars, w, s, own, x, Value::Missing, links);
    lemma_links_inside(l, events, window, chain, w, s, x, links, all, own);
    lemma_whole_there(l, chain, links, all, sp, time);
    lemma_inputs_there(l, ctx, window, chain, w, s, x, links, feds, time);
    lemma_spine_inside(w, links, n, j, p, at, s, of, all, own, inside, whole, meets_all);
    if let Ok(rows) = table(w, p, at) {
        assert forall|q: Picks| #[trigger]
            all_picks(vars, options_of(ctx, keep)).contains(q) implies (each_holds(vars, hold)(q)
            && passes_upto(vars, meets_all, n)(q)) == (stands(ctx, member_of(ctx, q)) && only(
            q,
        )) by {
            let k = choose|k: int|
                0 <= k < all_picks(vars, options_of(ctx, keep)).len() && all_picks(
                    vars,
                    options_of(ctx, keep),
                )[k] == q;
            lemma_picks_named(vars, options_of(ctx, keep), k);
            lemma_passes_agreed(l, events, some, chain, vars, w, s, own, x, q);
            lemma_each_there(ctx, vars, feds, time, q);
            if only(q) {
                lemma_agreed_there(l, events, window, chain, vars, w, x, ctx, time, q);
            }
        }
        let few = rows.filter(|t: Tuple| whole(n, t));
        lemma_members_only(ctx, keep, vars, few, own, hold, meets_all, only);
        let there = |t: Tuple|
            value_at(t.row, above(input_at(l, chain, 0), "$time"@)) == Value::Time(time);
        let reach = |t: Tuple| reached(w, links, s, all, n, t);
        assert forall|i: int| 0 <= i < rows.len() implies whole(n, #[trigger] rows[i]) == there(
            rows[i],
        ) by {
            assert(reach(rows[i]));
            if whole(n, rows[i]) {
                assert(inside(0, rows[i]));
            }
            if there(rows[i]) {
                lemma_near_pivot(
                    l,
                    events,
                    window,
                    chain,
                    w,
                    s,
                    x,
                    ctx,
                    links,
                    all,
                    time,
                    n,
                    rows[i],
                );
            }
        }
        lemma_filter_same(rows, |t: Tuple| whole(n, t), there);
    }
}

/// What the lines of each variable ask, and that the pivot is at the time.
proof fn lemma_each_there(ctx: MeansCtx, vars: Seq<Text>, feds: Seq<Fed>, time: int, q: Picks)
    requires
        vars.len() > 0,
        vars.no_duplicates(),
    ensures
        each_holds(vars, holds_there(ctx, vars, feds, time))(q) == (each_holds(
            vars,
            held_by(vars, feds),
        )(q) && pivots_at(ctx, vars[0], time)(q)),
{
    let (hold, more) = (held_by(vars, feds), holds_there(ctx, vars, feds, time));
    if each_holds(vars, more)(q) {
        assert(more(vars[0], q[vars[0]]));
        assert forall|k: int| 0 <= k < vars.len() implies hold(#[trigger] vars[k], q[vars[k]]) by {
            assert(more(vars[k], q[vars[k]]));
        }
    }
    if each_holds(vars, hold)(q) && pivots_at(ctx, vars[0], time)(q) {
        assert forall|k: int| 0 <= k < vars.len() implies more(#[trigger] vars[k], q[vars[k]]) by {
            assert(hold(vars[k], q[vars[k]]));
        }
    }
}

} // verus!
