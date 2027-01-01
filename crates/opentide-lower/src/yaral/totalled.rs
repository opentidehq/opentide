//! What the aggregates of a rule read of its joined rows.
//!
//! What is proved ([`lemma_aims_read`]): each line of `outcome` that is an aggregate alone makes one
//! of the `group` that reads, on a joined row, the value that the pages have for its argument of
//! the events of that row, and that leaves out no row. So what `found_groups::are_aims` asks of the
//! reading of the aggregates is had of the lowering, where each joined row fits what is asked of its
//! events ([`rows_fitted`]) and the arguments are ready there ([`arguments_ready`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value};
use opentide_yaral::reading::{Call, Kind, Line, Part, Path, Query};
use vstd::prelude::*;

use super::aggs_read::{is_total_but, leaves_none, lemma_total_asked, reads_one};
use super::depths::shallow;
use super::ended::is_end_name;
use super::entire::rows_of_members;
use super::expr::ready;
use super::fits::{
    fits, fits_groups, fits_own, fits_paths, fits_stages, fits_tables, fits_variables, has_own,
    lemma_fits_fewer, located, path_fits, placeholder_column, placeholder_input, plain, proved_in,
    read_term, stage_fits, stands_here, widens,
};
use super::found_groups::reads_placed;
use super::group_row::{in_turn, lemma_steps_before};
use super::grouped::{Aim, is_read, reads_aim, value_read};
use super::lines::{Steps, are_lines, assigned, is_bare, steps_through, totals_somewhere};
use super::meaning::fields::{looked, record, seen};
use super::meaning::held;
use super::meaning::stages::events::{Ctx as Pages, Member, asked_of};
use super::meaning::stages::groups::{Span, spans};
use super::meaning::stages::outcomes::argument;
use super::needs::reads_every;
use super::row_keys::{is_of, is_of_some};
use super::shown::name_in;
use super::{Ctx, Lowering};
use crate::form::{Aggregate, Value as _};
use crate::made::nodes::says_aggregate;
use crate::told::groups::ended::all_any;
use crate::told::groups::read_on;
use crate::told::rows::within;
use crate::told::{alike, gives};

verus! {

/// The call that a line of `outcome` is.
pub(super) open spec fn call_in(lines: Seq<Line>, k: int) -> Call {
    match (assigned(lines[k])->0).1.is {
        Kind::Call(call) => call,
        _ => arbitrary(),
    }
}

/// What the first `m` lines total.
pub(super) open spec fn aims_of(lines: Seq<Line>, m: int) -> Seq<Aim> {
    Seq::new(m as nat, |k: int| Aim::Total(call_in(lines, k)))
}

/// Whether each joined row fits what is asked of its events, read by this lowering.
pub(super) open spec fn rows_fitted(
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> bool {
    forall|here: Scope, span: Option<Span>, mem: Member|
        within(here, at) && #[trigger] is_of(ctx, own, here.row, span, mem) ==> fits(
            l,
            Ctx::Above,
            asked_of(ctx, mem),
            w,
            here,
        )
}

/// Whether the argument of each aggregate can be asked of the events of each joined row, which
/// it counts.
pub(super) open spec fn arguments_ready(
    steps: Steps,
    ctx: Pages,
    m: int,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> bool {
    forall|row: Record, span: Option<Span>, mem: Member, k: int|
        #![trigger is_of(ctx, own, row, span, mem), steps.at[k]]
        is_of(ctx, own, row, span, mem) && 0 <= k < m ==> {
            let call = call_in(ctx.query.outcome@, k);
            &&& ready(steps.at[k], Ctx::Above, asked_of(ctx, mem), argument(call, 0)->0, 1)
            &&& is_read(ctx, mem, call)
        }
}

/// What an aggregate reads on a row: the value for the events of one of those that the row is of.
spec fn read_there(
    ctx: Pages,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    call: Call,
) -> spec_fn(Record) -> Value {
    |row: Record|
        {
            let (span, mem) = choose|span: Option<Span>, mem: Member| #[trigger]
                is_of(ctx, own, row, span, mem);
            value_read(ctx, mem, call)
        }
}

/// Whether each line of `outcome` is an aggregate alone, whose argument does not stand too deep, or
/// calls none.
pub(super) open spec fn totals_alone(query: Query) -> bool {
    forall|k: int|
        0 <= k < query.outcome@.len() ==> (assigned(#[trigger] query.outcome@[k]) matches Some(
            (_, of),
        ) && if is_bare(of) {
            of.is matches Kind::Call(call) && (argument(call, 0) matches Some(arg) ==> shallow(
                arg,
                1,
            ))
        } else {
            !totals_somewhere(of)
        })
}

/// Such lines are in no order here: the aggregates stand first where `in_turn` says so, and are all
/// that the `group` has.
pub(super) proof fn lemma_no_more(steps: Steps, query: Query, m: int, n: int)
    requires
        steps_through(steps, query.outcome@, true, true),
        in_turn(query.outcome@, m),
        totals_alone(query),
        m <= n <= query.outcome@.len(),
    ensures
        steps.made[n].aggregates.len() == m,
    decreases n,
{
    let lines = query.outcome@;
    if n == m {
        lemma_first_ones(steps, lines, m, n);
    } else {
        lemma_no_more(steps, query, m, n - 1);
        assert(!is_bare((assigned(lines[n - 1])->0).1));
        assert(super::lines::line_makes(
            steps.at[n - 1],
            steps.mid[n - 1],
            steps.at[n],
            steps.made[n - 1],
            steps.made[n],
            lines[n - 1],
            true,
            true,
        ));
    }
}

/// The aggregates of a query that is proved are, where each event has to be there.
pub(super) proof fn lemma_are_proved(steps: Steps, query: Query, m: int)
    requires
        steps_through(steps, query.outcome@, true, true),
        in_turn(query.outcome@, m),
        totals_alone(query),
        are_lines(steps.at[0], query.outcome@, true),
        leaves_none(steps.at[0]),
    ensures
        are_proved(steps, query.outcome@, m),
{
    let lines = query.outcome@;
    assert forall|k: int| 0 <= k < m implies {
        let call = call_in(lines, k);
        &&& reads_one(call, 1)
        &&& shallow(argument(call, 0)->0, 1)
        &&& reads_every(#[trigger] steps.at[k], argument(call, 0)->0)
    } by {
        assert(assigned(lines[k]) is Some);
        lemma_steps_before(steps, lines, true, true, 0, k);
        assert(steps.at[k].optional == steps.at[0].optional);
    }
}

/// The aggregate of a line that is one alone is still the `k`th when all lines are read.
proof fn lemma_still_kth(steps: Steps, lines: Seq<Line>, m: int, k: int, n: int)
    requires
        steps_through(steps, lines, true, true),
        in_turn(lines, m),
        0 <= k < m,
        k < n <= lines.len(),
    ensures
        steps.made[k].aggregates.len() == k,
        steps.made[n].aggregates.len() >= k + 1,
        steps.made[n].aggregates[k] == steps.made[k + 1].aggregates[k],
    decreases n,
{
    lemma_first_ones(steps, lines, m, k);
    if n == k + 1 {
        assert(super::lines::line_makes(
            steps.at[k],
            steps.mid[k],
            steps.at[k + 1],
            steps.made[k],
            steps.made[k + 1],
            lines[k],
            true,
            true,
        ));
    } else {
        lemma_still_kth(steps, lines, m, k, n - 1);
        assert(super::lines::line_makes(
            steps.at[n - 1],
            steps.mid[n - 1],
            steps.at[n],
            steps.made[n - 1],
            steps.made[n],
            lines[n - 1],
            true,
            true,
        ));
        let (had, now) = (steps.made[n - 1].aggregates, steps.made[n].aggregates);
        assert(now.take(had.len() as int)[k] == now[k]);
    }
}

/// As many aggregates as lines are made of the first ones.
proof fn lemma_first_ones(steps: Steps, lines: Seq<Line>, m: int, n: int)
    requires
        steps_through(steps, lines, true, true),
        in_turn(lines, m),
        0 <= n <= m,
    ensures
        steps.made[n].aggregates.len() == n,
    decreases n,
{
    if n > 0 {
        lemma_first_ones(steps, lines, m, n - 1);
        assert(super::lines::line_makes(
            steps.at[n - 1],
            steps.mid[n - 1],
            steps.at[n],
            steps.made[n - 1],
            steps.made[n],
            lines[n - 1],
            true,
            true,
        ));
    }
}

/// Whether the first lines are aggregates that are proved, of the whole of their rows.
pub(super) open spec fn are_proved(steps: Steps, lines: Seq<Line>, m: int) -> bool {
    forall|k: int|
        0 <= k < m ==> {
            let call = call_in(lines, k);
            &&& reads_one(call, 1)
            &&& shallow(argument(call, 0)->0, 1)
            &&& reads_every(#[trigger] steps.at[k], argument(call, 0)->0)
        }
}

/// The aggregate of a line that is one alone is that function of its argument, under the name of
/// the line.
#[verifier::spinoff_prover]
proof fn lemma_kth_made(steps: Steps, lines: Seq<Line>, m: int, k: int)
    requires
        steps_through(steps, lines, true, true),
        in_turn(lines, m),
        are_proved(steps, lines, m),
        0 <= k < m,
    ensures
        ({
            let call = call_in(lines, k);
            let made = steps.made[lines.len() as int].aggregates;
            &&& k < made.len()
            &&& is_total_but(
                steps.at[k],
                steps.mid[k],
                made[k],
                call.name@,
                (assigned(lines[k])->0).0,
                argument(call, 0)->0,
                1,
                true,
            )
        }),
{
    lemma_still_kth(steps, lines, m, k, lines.len() as int);
    assert(super::lines::line_makes(
        steps.at[k],
        steps.mid[k],
        steps.at[k + 1],
        steps.made[k],
        steps.made[k + 1],
        lines[k],
        true,
        true,
    ));
    let call = call_in(lines, k);
    assert(assigned(lines[k]) is Some);
    assert(reads_every(steps.at[k], argument(call, 0)->0));
    assert(super::parts::values_of(call.args@) =~= seq![argument(call, 0)->0]) by {
        reveal_with_fuel(super::parts::values_of, 2);
    }
}

/// The aggregate of a line reads, on each joined row, the value of its argument for the events of
/// that row.
#[verifier::spinoff_prover]
proof fn lemma_kth_reads(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    k: int,
    a: means::Aggregate,
)
    requires
        steps_through(steps, ctx.query.outcome@, true, true),
        in_turn(ctx.query.outcome@, m),
        are_proved(steps, ctx.query.outcome@, m),
        proved_in(steps.at[0]),
        0 <= k < m,
        widens(steps.mid[k], Lowering { defined: steps.mid[k].defined, ..l }),
        !l.rows,
        !l.search,
        rows_fitted(l, ctx, w, at, own),
        arguments_ready(steps, ctx, m, own),
        says_aggregate(
            steps.made[ctx.query.outcome@.len() as int].aggregates[k].formal(),
            a,
        ),
    ensures
        a.condition is None,
        !a.each && a.order is None && a.estimate is None,
        a.name == (assigned(ctx.query.outcome@[k])->0).0,
        super::totals::is_agg_of(ctx.base.env, l.search, call_in(ctx.query.outcome@, k).name@, a),
        a.of matches Some(x) && forall|here: Scope, span: Option<Span>, mem: Member|
            within(here, at) && #[trigger] is_of(ctx, own, here.row, span, mem) ==> gives(
                w,
                x,
                here,
                value_read(ctx, mem, call_in(ctx.query.outcome@, k)),
            ),
{
    hide(fits);
    hide(ready);
    hide(is_of);
    hide(reads_one);
    let lines = ctx.query.outcome@;
    let call = call_in(lines, k);
    let of = argument(call, 0)->0;
    let (was, mid) = (steps.at[k], steps.mid[k]);
    let made = steps.made[lines.len() as int].aggregates[k];
    lemma_kth_made(steps, lines, m, k);
    lemma_steps_before(steps, lines, true, true, 0, k);
    assert(super::aggs_read::is_proved(call.name@)) by {
        reveal(reads_one);
    }
    lemma_total_asked(was, mid, made, call.name@, (assigned(lines[k])->0).0, of, 1, a);
    let x = a.of->Some_0;
    assert forall|here: Scope, span: Option<Span>, mem: Member|
        within(here, at) && #[trigger] is_of(ctx, own, here.row, span, mem) implies gives(
        w,
        x,
        here,
        value_read(ctx, mem, call),
    ) by {
        let q = asked_of(ctx, mem);
        assert(fits(l, Ctx::Above, q, w, here));
        lemma_fits_named(l, mid.defined, q, w, here);
        lemma_fits_fewer(
            mid,
            Lowering { defined: mid.defined, ..l },
            Ctx::Above,
            q,
            w,
            here,
        );
        assert(ready(steps.at[k], Ctx::Above, q, of, 1));
        assert(value_read(ctx, mem, call) == super::meaning::value(q, of, 0));
    }
}

/// What fits a lowering above the joins does not hang on the names that lines of `outcome` gave by
/// then, where the query groups.
proof fn lemma_fits_named(
    l: Lowering,
    names: super::named::Named<super::kinds::Typed>,
    q: super::meaning::asked::Asked,
    w: World,
    at: Scope,
)
    requires
        fits(l, Ctx::Above, q, w, at),
        !l.rows,
        !l.search,
    ensures
        fits(Lowering { defined: names, ..l }, Ctx::Above, q, w, at),
{
    let a = Lowering { defined: names, ..l };
    let c = Ctx::Above;
    assert(fits_paths(a, c, q, w, at)) by {
        assert forall|path: Path, all: bool| #[trigger] path_fits(a, c, q, w, at, path, all) by {
            assert(path_fits(l, c, q, w, at, path, all));
            assert(located(a, path) == located(l, path));
            assert(plain(a, path) == plain(l, path));
        }
    }
    assert(fits_stages(a, c, q, w, at)) by {
        assert forall|path: Path| #[trigger] stage_fits(a, c, q, w, at, path) by {
            assert(stage_fits(l, c, q, w, at, path));
            assert(located(a, path) == located(l, path));
            assert(plain(a, path) == plain(l, path));
        }
    }
    // Only a search has the columns of a `group`.
    assert(fits_groups(a, c, q, w, at));
    assert(fits_variables(a, c, q, w, at)) by {
        assert forall|name: Text| #[trigger] placeholder_column(a, name, c) implies gives(
            w,
            read_term(a, placeholder_input(a.placeholders.at(name)->0, c), "$ph."@ + name, c),
            at,
            held(q, name),
        ) by {
            assert(placeholder_column(l, name, c));
        }
    }
    assert(fits_tables(a, c, q, w, at)) by {
        assert(fits_tables(l, c, q, w, at));
    }
    assert(fits_own(a, c, q, w, at)) by {
        assert forall|i: int, name: Text|
            #![trigger read_term(a, i, name, c)]
            0 <= i < a.inputs@.len() && stands_here(a, c, q, i) && has_own(a.inputs@[i].source) && (
            name == "$id"@ || name == "$time"@) implies gives(
            w,
            read_term(a, i, name, c),
            at,
            looked(record(seen(q, a.inputs@[i].var@)), name),
        ) by {
            assert(read_term(a, i, name, c) == read_term(l, i, name, c));
        }
    }
}

/// What a term gives on a row is one value.
proof fn lemma_gives_one(w: World, x: means::Term, at: Scope, a: Value, b: Value)
    requires
        gives(w, x, at, a),
        gives(w, x, at, b),
    ensures
        a == b,
{
    reveal(gives);
    assert(alike(at, at));
}

/// Such a call has one argument, and is not one that reads in an order.
proof fn lemma_kth_named(steps: Steps, lines: Seq<Line>, m: int, k: int)
    requires
        are_proved(steps, lines, m),
        0 <= k < m,
    ensures
        reads_one(call_in(lines, k), 1),
        !is_end_name(call_in(lines, k).name@),
        argument(call_in(lines, k), 0) is Some,
{
    let call = call_in(lines, k);
    assert(reads_every(steps.at[k], argument(call, 0)->0));
    assert(reads_one(call, 1));
    reveal_strlit("window.first");
    reveal_strlit("window.last");
    reveal_strlit("window.avg");
    reveal_strlit("window.variance");
    reveal_strlit("window.stddev");
    reveal_strlit("count");
    reveal_strlit("count_distinct");
    reveal_strlit("sum");
    reveal_strlit("avg");
    reveal_strlit("min");
    reveal_strlit("max");
    reveal_strlit("array");
    reveal_strlit("array_distinct");
    assert("window.first"@[7] == 'f' && "window.last"@[7] == 'l');
    assert("window.avg"@[7] == 'a' && "window.variance"@[7] == 'v' && "window.stddev"@[7] == 's');
}

/// A row of some events is of them, and it can be asked of them what the `k`th aggregate reads.
proof fn lemma_kth_asked(
    steps: Steps,
    ctx: Pages,
    m: int,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    k: int,
    i: int,
)
    requires
        arguments_ready(steps, ctx, m, own),
        rows_of_members(ctx, own, windows, members, rows),
        0 <= k < m,
        0 <= i < rows.len(),
    ensures
        is_of(ctx, own, rows[i].row, windows[i], members[i]),
        is_read(ctx, members[i], call_in(ctx.query.outcome@, k)),
{
    assert(spans(ctx).contains(windows[i]));
    assert(own(windows[i])(rows[i], members[i]));
    assert(is_of(ctx, own, rows[i].row, windows[i], members[i]));
    assert(ready(
        steps.at[k],
        Ctx::Above,
        asked_of(ctx, members[i]),
        argument(call_in(ctx.query.outcome@, k), 0)->0,
        1,
    ));
}

/// The order of an aggregate that reads in none.
spec fn in_no_order() -> spec_fn(Record) -> Seq<Value> {
    |row: Record| Seq::<Value>::empty()
}

/// The aggregate of one line reads what the pages read, on each joined row.
#[verifier::spinoff_prover]
proof fn lemma_kth_aim(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    k: int,
    a: means::Aggregate,
)
    requires
        steps_through(steps, ctx.query.outcome@, true, true),
        in_turn(ctx.query.outcome@, m),
        are_proved(steps, ctx.query.outcome@, m),
        proved_in(steps.at[0]),
        0 <= k < m,
        widens(steps.mid[k], Lowering { defined: steps.mid[k].defined, ..l }),
        !l.rows,
        !l.search,
        !ctx.base.search,
        rows_fitted(l, ctx, w, at, own),
        arguments_ready(steps, ctx, m, own),
        rows_of_members(ctx, own, windows, members, rows),
        says_aggregate(
            steps.made[ctx.query.outcome@.len() as int].aggregates[k].formal(),
            a,
        ),
    ensures
        a.condition is None && !a.each && a.order is None && a.estimate is None,
        a.name == name_in(ctx.query.outcome@[k]),
        a.of matches Some(x) && forall|here: Scope|
            #![trigger within(here, at)]
            within(here, at) && is_of_some(ctx, own)(here.row) ==> gives(
                w,
                x,
                here,
                read_there(ctx, own, call_in(ctx.query.outcome@, k))(here.row),
            ),
        reads_aim(
            ctx,
            members,
            rows,
            w,
            Aim::Total(call_in(ctx.query.outcome@, k)),
            a,
            Some(read_there(ctx, own, call_in(ctx.query.outcome@, k))),
            in_no_order(),
            None,
        ),
{
    hide(rows_fitted);
    hide(arguments_ready);
    hide(rows_of_members);
    hide(are_proved);
    hide(reads_one);
    hide(steps_through);
    hide(is_of);
    hide(value_read);
    hide(is_read);
    hide(ready);
    let lines = ctx.query.outcome@;
    let call = call_in(lines, k);
    let read = read_there(ctx, own, call);
    lemma_kth_reads(steps, l, ctx, m, w, at, own, k, a);
    let x = a.of->Some_0;
    assert forall|here: Scope|
        #![trigger within(here, at)]
        within(here, at) && is_of_some(ctx, own)(here.row) implies gives(
        w,
        x,
        here,
        read(here.row),
    ) by {
        let (span, mem) = choose|span: Option<Span>, mem: Member| #[trigger]
            is_of(ctx, own, here.row, span, mem);
        assert(is_of(ctx, own, here.row, span, mem));
    }
    lemma_kth_named(steps, lines, m, k);
    assert forall|i: int| 0 <= i < rows.len() implies read((#[trigger] rows[i]).row) == value_read(
        ctx,
        members[i],
        call,
    ) && is_read(ctx, members[i], call) by {
        let row = rows[i].row;
        lemma_kth_asked(steps, ctx, m, own, windows, members, rows, k, i);
        let here = Scope { row, ..at };
        assert(within(here, at));
        assert(is_of_some(ctx, own)(here.row));
        lemma_gives_one(w, x, here, read(row), value_read(ctx, members[i], call));
    }
}

/// The `group` of a rule whose aggregates each are the whole of a line of `outcome` reads, on the
/// joined rows, what the pages read of their events: what `found_groups::are_aims` asks of its
/// reading.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_aims_read(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    aggs: Seq<means::Aggregate>,
) -> (r: (
    Seq<Option<spec_fn(Record) -> Value>>,
    Seq<spec_fn(Record) -> Seq<Value>>,
    Seq<Option<spec_fn(Record) -> bool>>,
))
    requires
        steps_through(steps, ctx.query.outcome@, true, true),
        in_turn(ctx.query.outcome@, m),
        are_proved(steps, ctx.query.outcome@, m),
        proved_in(steps.at[0]),
        forall|k: int|
            0 <= k < m ==> widens(
                #[trigger] steps.mid[k],
                Lowering { defined: steps.mid[k].defined, ..l },
            ),
        !l.rows,
        !l.search,
        !ctx.base.search,
        rows_fitted(l, ctx, w, at, own),
        arguments_ready(steps, ctx, m, own),
        rows_of_members(ctx, own, windows, members, rows),
        aggs.len() == m,
        steps.made[ctx.query.outcome@.len() as int].aggregates.len() == m,
        forall|k: int|
            0 <= k < m ==> says_aggregate(
                steps.made[ctx.query.outcome@.len() as int].aggregates[k].formal(),
                #[trigger] aggs[k],
            ),
    ensures
        forall|k: int|
            0 <= k < m ==> (#[trigger] aggs[k]).name == name_in(ctx.query.outcome@[k]),
        reads_placed(w, aggs, at, r.0, r.1, r.2, is_of_some(ctx, own)),
        forall|k: int|
            0 <= k < m ==> reads_aim(
                ctx,
                members,
                rows,
                w,
                aims_of(ctx.query.outcome@, m)[k],
                #[trigger] aggs[k],
                r.0[k],
                r.1[k],
                r.2[k],
            ),
{
    hide(rows_fitted);
    hide(arguments_ready);
    hide(are_proved);
    hide(steps_through);
    hide(reads_aim);
    hide(in_turn);
    hide(rows_of_members);
    let lines = ctx.query.outcome@;
    let good = is_of_some(ctx, own);
    let read = Seq::new(m as nat, |k: int| Some(read_there(ctx, own, call_in(lines, k))));
    let placed = Seq::new(m as nat, |k: int| in_no_order());
    let only = Seq::new(m as nat, |k: int| None::<spec_fn(Record) -> bool>);
    assert forall|k: int| 0 <= k < m implies {
        let a = #[trigger] aggs[k];
        &&& a.condition is None && !a.each && a.order is None && a.estimate is None
        &&& a.name == name_in(lines[k])
        &&& a.of matches Some(x) && forall|here: Scope|
            #![trigger within(here, at)]
            within(here, at) && good(here.row) ==> gives(w, x, here, (read[k]->Some_0)(here.row))
        &&& reads_aim(
            ctx,
            members,
            rows,
            w,
            aims_of(lines, m)[k],
            a,
            read[k],
            placed[k],
            only[k],
        )
    } by {
        lemma_kth_aim(steps, l, ctx, m, w, at, own, windows, members, rows, k, aggs[k]);
    }
    assert(all_any(aggs) =~= aggs);
    (read, placed, only)
}

} // verus!
