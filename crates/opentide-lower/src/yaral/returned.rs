//! What the plan that `query::assemble` returns gives, with nothing asked of what it was made of.
//!
//! `assemble` says that there are a lowering and lines of which the plan is made. A premise about
//! those could be false of the ones that there are, and the theorem would say nothing of the plan.
//! So [`lemma_returned`] asks only of the query ([`is_ordinary_rule`]), of the lowering before, a new
//! one, of the lowering that `assemble` leaves ([`leaves_right`]), which is no choice of anyone, and
//! of the plan ([`drops_last`]). Each of those of the lowering that it leaves is what the code is
//! not proved to do.
//!
//! One premise is left that speaks of what the plan was made of, by name: [`source_feeds`]. It is
//! asked of whatever `assemble` may say that the plan was made of, so no choice makes it false. It is
//! not proved of any source. What is missing for it is that the table of each input holds the
//! events of its variable, each under the columns that the lowering reads, with the types and the
//! zero values of the fields, and that the keys of the `group` are read of those.
//!
//! The rows are said of a plan that has a table: a join or a test may be too large or fail, and then
//! it has none. They are read by a lowering that reads the columns as the one that is left does
//! ([`reads_as`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Kind, Query, Window as Matched};
use vstd::prelude::*;

use super::Lowering;
use super::allowed::{aggregates_alone, first_is_free, plain_rule, rows_allowed};
use super::clauses::timed_unsplit;
use super::conditions::lines_covered;
use super::exists::denies_none;
use super::fits::{input_grows, widens};
use super::group_row::{lemma_before_on, lemma_steps_before};
use super::joins::events_at;
use super::lines::are_lines;
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::events::Ctx as Pages;
use super::meaning::stages::groups::{spans_of, window_of};
use super::meaning::stages::reads::match_by;
use super::ordinary::ordinary_lines;
use super::plans::are_behind;
use super::query::{Read, assembled, assembled_by, is_read, read_by};
use super::ruled::{is_asked, is_fed_so, lemma_asked_groups, lemma_rule_gives};
use super::started::{
    asks_each, is_new, joins_some, lemma_groups, lemma_starts, names_plain, starts_plainly,
};
use super::steps::{is_over, is_step, map_members, texts_of};
use super::stood::plain_query;
use super::tail::After;
use super::tied::lemma_query_made;
use super::whole::{Made, Whole, asks_a_value, is_whole, says_values};
use super::zero::zeros_listed;
use crate::made::says_plan;

verus! {

/// What is asked of the query and of the pages it is read by: a rule with a tumbling or hopping
/// window over some placeholder, whose lines are of the kinds that are proved and whose `condition`
/// asks for an event of each variable. Nothing here is of the lowering but what its profile has,
/// by `are_lines`.
pub(super) open spec fn is_ordinary_rule(ctx: Pages, asked: Matched) -> bool {
    &&& plain_rule(ctx)
    &&& plain_query(ctx)
    &&& first_is_free(ctx)
    &&& aggregates_alone(ctx.query)
    &&& may_lack(ctx.query) == Set::<Text>::empty()
    &&& asks_each(ctx.query)
    &&& groups_read(ctx.query).len() == 0
    &&& ordinary_lines(ctx.query)
    &&& starts_plainly(ctx.query)
    &&& joins_some(ctx.query)
    &&& names_plain(ctx.query)
    &&& lines_covered(ctx.query.condition@)
    &&& window_of(ctx.query) == Some(asked)
    &&& asked.kind is Tumbling || asked.kind is Hop
    &&& asked.seconds matches Some(n) && n > 0
    &&& asked.kind is Tumbling ==> denies_none(ctx.query)
    &&& match_by(ctx.query).len() > 0
    &&& match_by(ctx.query)[0].is is Variable
    &&& spans_of(ctx, asked).len() > 0
}

/// What is asked of the lowering that `assemble` leaves, where the code is not proved: its inputs
/// have a time and none is a stage's rows, no thing of `match` is one for which the joined rows are
/// tested, and none has an entity's type (opentide#6023).
pub(super) open spec fn leaves_right(end: Lowering, query: Query) -> bool {
    &&& timed_unsplit(end)
    &&& !says_values(end, query)
    &&& zeros_listed(end, query)
}

/// Whether one lowering reads the columns of a row as another, but for what its inputs and the
/// counts have read more: it has the same variables, outcomes, things of `match` and inputs.
pub(super) open spec fn reads_as(l: Lowering, end: Lowering) -> bool {
    widens(l, Lowering { session: l.session, counts: l.counts, ..end })
}

/// Whether the last that a plan does is to take columns away, as it does with those of the counts
/// (`#e`) that `condition` asks for.
pub(super) open spec fn drops_last(j: formal::Json) -> bool {
    exists|from: formal::Json, names: Seq<Text>|
        is_step(j, "map"@, #[trigger] map_members(from, Seq::empty(), "drop"@, names))
}

/// The one premise of the source: whatever `assemble` may say that the plan was made of, the events
/// give its joins their rows and its `group` what the pages read (`ruled::is_fed_so`).
pub(super) open spec fn source_feeds<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
) -> bool {
    forall|of: Whole<'a, 's>, made: Made<'a, 's>, read: Read<'p>| #[trigger]
        assembled_by(before, end, of, made, j, ctx.query, read) ==> is_fed_so(
            of,
            made,
            ctx,
            asked,
            w,
            at,
        )
}

/// What is asked of the lowering that is left is so of those that the plan was made by.
#[verifier::spinoff_prover]
proof fn lemma_left<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    read: Read<'p>,
)
    requires
        assembled_by(before, end, of, made, j, ctx.query, read),
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        leaves_right(end, ctx.query),
    ensures
        are_lines(made.first, ctx.query.outcome@, true),
        timed_unsplit(made.first),
        !says_values(of.l, ctx.query),
        zeros_listed(made.last, ctx.query),
        reads_as(made.last, end),
{
    let query = ctx.query;
    let n = query.outcome@.len() as int;
    assert(end == (Lowering { session: end.session, ..of.l }));
    assert(!says_values(of.l, query)) by {
        if says_values(of.l, query) {
            let name = choose|name: Text| #[trigger] asks_a_value(of.l, query, name);
            assert(asks_a_value(end, query, name));
        }
    }
    let (first, then) = choose|first: Lowering, then: Lowering| #[trigger]
        read_by(before, first, then, query, made.first, read);
    lemma_starts(before, first, then, query, made.first, read);
    assert(is_read(before, query, made.first, read));
    lemma_groups(before, query, made.first, read);
    let (steps, parts, lines, join) = lemma_query_made(before, of, made, j, query, read);
    lemma_steps_before(steps, query.outcome@, made.by, made.grouped, 0, n);
    lemma_before_on(made.first, steps.at[n], made.last);
    assert(widens(made.last, join.l));
    assert(end.inputs == join.l.inputs && end.placeholders == join.l.placeholders);
    assert(reads_as(made.last, end)) by {
        let less = Lowering { session: made.last.session, counts: made.last.counts, ..end };
        assert forall|i: int| 0 <= i < made.last.inputs@.len() implies input_grows(
            made.last.inputs@[i],
            #[trigger] less.inputs@[i],
        ) by {
            assert(input_grows(made.last.inputs@[i], join.l.inputs@[i]));
        }
    }
    let i = choose|i: int| #[trigger] events_at(end, i);
    assert forall|i: int| 0 <= i < end.inputs@.len() implies (#[trigger] end.inputs@[i]).source
        == made.first.inputs@[i].source by {
        assert(input_grows(made.last.inputs@[i], join.l.inputs@[i]));
        let last = Lowering { defined: made.first.defined, ..made.last };
        assert(input_grows(made.first.inputs@[i], last.inputs@[i]));
    }
    assert(events_at(made.first, i));
    assert(timed_unsplit(made.first)) by {
        assert forall|i: int| 0 <= i < made.first.inputs@.len() implies !((
        #[trigger] made.first.inputs@[i]).source is Stage) by {
            assert(end.inputs@[i].source == made.first.inputs@[i].source);
        }
    }
}

/// A plan that takes no column away at its end is of a `condition` that counts nothing.
proof fn lemma_counts_none(of: Whole, made: Made, j: formal::Json)
    requires
        is_whole(of, j, Some(made.keys), made.window, made.outcomes, made.filters),
        of.tail.len() == 0,
        !drops_last(j),
    ensures
        of.counted.len() == 0,
{
    if of.counted.len() > 0 {
        let (kept, dropped) = choose|kept: Seq<(After, ByteSpan)>, dropped: Seq<(After, ByteSpan)>|
            of.steps == #[trigger] (kept + of.tail + dropped) && kept.len() == 0 && dropped.len()
                == 1 && (dropped[0].0 matches After::Unselect(names) && names@ == of.counted);
        assert(of.steps.last() == dropped[0]);
        let m = choose|m: formal::Json| #[trigger]
            is_over(j, of.steps.last().0, m) && are_behind(m, of.mid, of.steps.drop_last());
        if let After::Unselect(names) = of.steps.last().0 {
            let members = map_members(m, Seq::empty(), "drop"@, texts_of(names@));
            assert(is_step(j, "map"@, members));
        }
    }
}

/// The plan that `assemble` returns for an ordinary rule with a window, where it is no box, gives
/// rows that the meaning allows (`allowed::rows_allowed`), if it has a table.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_returned<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    p: means::Plan,
)
    requires
// What `assemble` ensures.

        assembled(before, end, j, ctx.query),
        // The query, the lowering before, and the one that is left.
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        leaves_right(end, ctx.query),
        // The plan.
        !drops_last(j),
        says_plan(j, p),
        // The world.
        w.env == ctx.base.env,
        source_feeds(before, end, j, ctx, asked, w, at),
    ensures
        table(w, p, at) matches Ok(out) ==> exists|l: Lowering<'a, 's>| #[trigger]
            reads_as(l, end) && rows_allowed(l, ctx, w, at, out),
{
    let (of, made, read) = choose|of: Whole<'a, 's>, made: Made<'a, 's>, read: Read<'p>| #[trigger]
        assembled_by(before, end, of, made, j, ctx.query, read);
    lemma_left(before, end, of, made, j, ctx, asked, read);
    assert(is_fed_so(of, made, ctx, asked, w, at));
    assert(is_asked(before, of, made, j, ctx, read, asked, w, at));
    lemma_asked_groups(before, of, made, j, ctx, read, asked, w, at);
    lemma_counts_none(of, made, j);
    let (q, s) = lemma_rule_gives(before, of, made, j, ctx, read, asked, w, at, p);
    if let Ok(out) = table(w, p, at) {
        assert(table(w, q, s) is Ok);
        assert(reads_as(made.last, end));
        assert(rows_allowed(made.last, ctx, w, at, out));
    }
}

} // verus!
