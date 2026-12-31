//! The rows of a query that does not group, down from its joined rows: those of the events for
//! which `condition` is met, each with what `outcome` gives its variables.
//!
//! What is proved ([`lemma_events_found`]): where each joined row fits an event of the pages, or
//! events that meet together, the rows of the columns of `outcome` and the filters of
//! `condition` above them are, in their order, those of the events for which the pages meet the
//! condition; and each row fits what `dedup`, `order`, `limit` and `select` are asked of
//! (`page::rows_fit`). Without `match` each joined row whose events are in no other is a group of
//! the pages alone, and they have no more ([`lemma_alone`]).
//!
//! A rule of several inputs, or one that makes copies of its events, keeps one row of each
//! choice of events after that (`keep` in `plans::materialize`), of which nothing is said here.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Scope, Stop, Table};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Value};
use opentide_yaral::reading::Part;
use vstd::prelude::*;

use super::conditions::{are_conditions, lines_ready};
use super::event_row::{defining, leaves_room, lemma_event_lines, lines_leave_room};
use super::expr::ready;
use super::fits::{fits, grows, proved_in};
use super::found::{
    are_found, ask_by, is_found, lemma_found_rows, rows_left, sets_of, stands_over, values_by,
};
use super::found_groups::{found_by, lemma_left_fits};
use super::group_row::{comes_before, in_turn, lines_asked, told_apart, told_from};
use super::grouped::{has_group, lemma_new_group};
use super::lines::{Steps, asked_at, steps_through};
use super::meaning::stages::after::{Found, found_of, group_asked};
use super::meaning::stages::conditions::condition_met;
use super::meaning::stages::events::{Ctx as Pages, Member};
use super::meaning::stages::groups::{Group, Span, grouped, key_of};
use super::page::rows_fit;
use super::sifted::turned_told;
use super::{Ctx, Lowering};
use crate::form::{Predicate, Term, Value as _};
use crate::made::says_plan;
use crate::told::rows::within;

verus! {

// ---- One row
/// Whether a joined row is that of a group of the pages, and what stands above it can be asked
/// of that: the row fits its events, each expression of `outcome` and each line of `condition`
/// reads what is there, and the variables have columns that leave room for those of the row.
/// Of a second expression, that its term has its value before the columns that it does not read.
pub(super) open spec fn event_asks(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    g: Group,
    row: Record,
) -> bool {
    let lines = ctx.query.outcome@;
    let n = lines.len() as int;
    let q = group_asked(ctx, g, Map::empty());
    &&& forall|here: Scope|
        within(here, at) && #[trigger] here.row == row ==> fits(
            defining(l, steps.at[0]),
            Ctx::Above,
            q,
            w,
            here,
        )
    &&& lines_asked(steps, lines, 0, Ctx::Above, q)
    &&& lines_ready(steps.at[n], Ctx::Above, asked_at(q, lines, n), ctx.query.condition@)
    &&& forall|here: Scope|
        within(here, at) && #[trigger] here.row == row ==> told_apart(
            w,
            sets_of(steps.made[n].rows),
            here,
            row,
            values_by(q, told_from(lines, 0)),
        )
}

/// Whether each joined row is that of its group.
pub(super) open spec fn events_ask(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    rows: Table,
    groups: Seq<Group>,
) -> bool {
    &&& groups.len() == rows.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> event_asks(steps, l, ctx, w, at, #[trigger] groups[i], rows[i].row)
}

/// The rows of the pages for some groups of a query without an aggregate.
pub(super) open spec fn events_found(ctx: Pages, groups: Seq<Group>) -> Seq<Found> {
    found_by(ctx, groups, Seq::new(groups.len(), |i: int| Map::empty()))
}

/// One joined row is one that the columns and the filters above it can be asked of.
#[verifier::spinoff_prover]
proof fn lemma_one_event(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    grouped: bool,
    w: World,
    at: Scope,
    g: Group,
    row: Record,
)
    requires
        steps_through(steps, ctx.query.outcome@, grouped, false),
        proved_in(steps.at[0]),
        in_turn(ctx.query.outcome@, 0),
        comes_before(steps.at[ctx.query.outcome@.len() as int], l),
        l.defined == steps.at[ctx.query.outcome@.len() as int].defined,
        lines_leave_room(steps, ctx.query.outcome@, l),
        event_asks(steps, l, ctx, w, at, g, row),
    ensures
        ({
            let lines = ctx.query.outcome@;
            let n = lines.len() as int;
            let q = group_asked(ctx, g, Map::empty());
            let told = told_from(lines, 0);
            &&& is_found(
                steps.at[n],
                l,
                Ctx::Above,
                w,
                at,
                sets_of(steps.made[n].rows),
                told,
                ctx.query.condition@,
                row,
                q,
            )
            &&& ask_by(q, told, told.len() as int) == found_of(ctx, g, Map::empty()).asked
        }),
{
    hide(ready);
    hide(fits);
    hide(lines_ready);
    hide(lines_asked);
    hide(told_apart);
    hide(comes_before);
    hide(turned_told);
    hide(steps_through);
    hide(lines_leave_room);
    let lines = ctx.query.outcome@;
    let n = lines.len() as int;
    let q = group_asked(ctx, g, Map::empty());
    let set = sets_of(steps.made[n].rows);
    let told = told_from(lines, 0);
    let first = Scope { row, ..at };
    assert(within(first, at) && first.row == row);
    assert(lines.take(n) =~= lines);
    assert(defining(l, steps.at[n]) == l);
    lemma_event_lines(steps, lines, grouped, l, q, w, first);
    let values = values_by(q, told);
    assert(turned_told(w, set, at, row, values)) by {
        reveal(turned_told);
    }
    assert forall|here: Scope|
        within(here, at) && #[trigger] here.row == over_row(row, set, values) implies fits(
        l,
        Ctx::Above,
        asked_at(q, lines, n),
        w,
        here,
    ) by {
        let there = Scope { row, ..here };
        assert(within(there, at) && there.row == row);
        lemma_event_lines(steps, lines, grouped, l, q, w, there);
        assert(Scope { row: here.row, ..there } == here);
    }
}

/// A row with columns of these values.
spec fn over_row(row: Record, set: Seq<(String, Term)>, values: Seq<Value>) -> Record {
    opentide_semantics::value::over(row, super::sifted::pairs_with(set, values))
}

// ---- The rows
/// The rows of a query that does not group are those of the events that the condition keeps.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_events_found(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    grouped: bool,
    w: World,
    j: formal::Json,
    from: formal::Json,
    columns: Seq<(String, Term, ByteSpan)>,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    p: means::Plan,
    at: Scope,
) -> (source: (means::Plan, Scope))
    requires
// What the lowering makes of the lines of `outcome` and `condition` (`clauses`).

        steps_through(steps, ctx.query.outcome@, grouped, false),
        proved_in(steps.at[0]),
        in_turn(ctx.query.outcome@, 0),
        columns == steps.made[ctx.query.outcome@.len() as int].rows,
        comes_before(steps.at[ctx.query.outcome@.len() as int], l),
        l.defined == steps.at[ctx.query.outcome@.len() as int].defined,
        lines_leave_room(steps, ctx.query.outcome@, l),
        are_conditions(
            steps.at[ctx.query.outcome@.len() as int],
            l,
            Ctx::Above,
            filters,
            of,
            ctx.query.condition@,
        ),
        // What stands over the joined rows (`Lowering::over_rows`).
        stands_over(j, from, columns, filters),
        says_plan(j, p),
    ensures
        says_plan(from, source.0),
        within(source.1, at),
        table(w, source.0, source.1) matches Err(stop) ==> table(w, p, at) == Err::<Table, Stop>(
            stop,
        ),
        table(w, source.0, source.1) matches Ok(rows) ==> forall|groups: Seq<Group>| #[trigger]
            events_ask(steps, l, ctx, w, at, rows, groups) ==> (table(w, p, at) matches Ok(out)
                && rows_fit(
                l,
                Ctx::Above,
                w,
                at,
                out,
                events_found(ctx, groups).filter(
                    |f: Found| condition_met(f.asked, ctx.query.condition@),
                ),
            )),
{
    hide(steps_through);
    hide(are_conditions);
    hide(stands_over);
    hide(comes_before);
    hide(event_asks);
    hide(lines_leave_room);
    hide(is_found);
    let lines = ctx.query.outcome@;
    let n = lines.len() as int;
    let first = steps.at[n];
    let told = told_from(lines, 0);
    let condition = ctx.query.condition@;
    let source = lemma_found_rows(
        first,
        l,
        Ctx::Above,
        w,
        j,
        from,
        columns,
        told,
        filters,
        of,
        condition,
        p,
        at,
    );
    if let Ok(rows) = table(w, source.0, source.1) {
        assert forall|groups: Seq<Group>| #[trigger]
            events_ask(steps, l, ctx, w, at, rows, groups) implies (table(w, p, at) matches Ok(out)
            && rows_fit(
            l,
            Ctx::Above,
            w,
            at,
            out,
            events_found(ctx, groups).filter(
                |f: Found| condition_met(f.asked, ctx.query.condition@),
            ),
        )) by {
            let asks = Seq::new(rows.len(), |i: int| group_asked(ctx, groups[i], Map::empty()));
            let found = events_found(ctx, groups);
            let set = sets_of(columns);
            assert forall|i: int| 0 <= i < rows.len() implies is_found(
                first,
                l,
                Ctx::Above,
                w,
                at,
                set,
                told,
                condition,
                (#[trigger] rows[i]).row,
                asks[i],
            ) && ask_by(asks[i], told, told.len() as int) == found[i].asked by {
                lemma_one_event(steps, l, ctx, grouped, w, at, groups[i], rows[i].row);
            }
            assert(are_found(first, l, Ctx::Above, w, at, set, told, condition, rows, asks));
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] ask_by(
                asks[i],
                told,
                told.len() as int,
            ) == found[i].asked by {
                assert(rows[i] == rows[i]);
            }
            lemma_left_fits(first, l, Ctx::Above, ctx, w, at, set, told, rows, asks, found);
            assert(table(w, p, at) == Ok::<Table, Stop>(
                rows_left(set, told, condition, rows, asks),
            ));
        }
    }
    source
}

// ---- Which groups
/// The group that a joined row is alone.
pub(super) open spec fn alone(ctx: Pages, span: Option<Span>, m: Member) -> Group {
    let (key, values) = key_of(ctx, span, m)->0;
    Group { key, values, members: seq![m] }
}

/// Where no two joined rows have one key, the pages have a group for each, of it alone, and no
/// other: without `match`, where no two have the same events.
pub(super) proof fn lemma_alone(ctx: Pages, span: Option<Span>, members: Seq<Member>)
    requires
        forall|i: int| 0 <= i < members.len() ==> key_of(ctx, span, #[trigger] members[i]) is Some,
        forall|i: int, k: int|
            0 <= i < k < members.len() ==> alone(ctx, span, #[trigger] members[i]).key != alone(
                ctx,
                span,
                #[trigger] members[k],
            ).key,
    ensures
        grouped(ctx, span, members).len() == members.len(),
        forall|i: int|
            0 <= i < members.len() ==> #[trigger] grouped(ctx, span, members)[members.len() - 1 - i]
                == alone(ctx, span, members[i]),
    decreases members.len(),
{
    hide(key_of);
    if members.len() > 0 {
        let rest = members.drop_last();
        let n = rest.len() as int;
        let m = members[n];
        assert forall|i: int| 0 <= i < rest.len() implies key_of(
            ctx,
            span,
            #[trigger] rest[i],
        ) is Some by {
            assert(rest[i] == members[i]);
        }
        assert forall|i: int, k: int| 0 <= i < k < rest.len() implies alone(
            ctx,
            span,
            #[trigger] rest[i],
        ).key != alone(ctx, span, #[trigger] rest[k]).key by {
            assert(rest[i] == members[i] && rest[k] == members[k]);
        }
        lemma_alone(ctx, span, rest);
        let before = grouped(ctx, span, rest);
        let (key, values) = key_of(ctx, span, m)->0;
        assert(!has_group(before, key)) by {
            if has_group(before, key) {
                let h = choose|h: int| 0 <= h < before.len() && (#[trigger] before[h]).key == key;
                let i = n - 1 - h;
                assert(before[n - 1 - i] == alone(ctx, span, rest[i]));
                assert(rest[i] == members[i]);
                assert(alone(ctx, span, members[i]).key != alone(ctx, span, members[n]).key);
            }
        }
        lemma_new_group(before, key, values, m);
        let all = grouped(ctx, span, members);
        assert(all == seq![alone(ctx, span, m)] + before);
        assert forall|i: int| 0 <= i < members.len() implies #[trigger] all[members.len() - 1 - i]
            == alone(ctx, span, members[i]) by {
            if i < n {
                assert(all[n - i] == before[n - 1 - i]);
                assert(rest[i] == members[i]);
            }
        }
    }
}

} // verus!
