//! What `assemble` gives of an ordinary query is what the theorems of `yaral::entire` ask of it.
//!
//! What is proved ([`lemma_query_made`]): where no event may be absent and the query is such that
//! its joins are plain (`started::lemma_joins_plainly`), one lowering reads `outcome` and `condition` and gathers what the joins
//! give. The lines that the joins are made of are those of `events` (`ordinary::made_right`), with
//! the filters of the zero values behind them; each input is joined once, by its keys alone; the
//! joins stand below the `group` or the columns; the columns and the filters of `condition` are
//! those of the lines of the query; and nothing stands behind them but what the query says.
//! [`lemma_feds_made`]: what the joins are given of an input is what the lowering wrote for it,
//! where the rest of it is as `placed` says.
//!
//! It asks that the lowering starts as a new one (`started::is_new`), from which
//! `started::lemma_starts` gives what `events` is read with ([`starts_right`]), and that no test asks for a value of the things of `match` (`whole::says_values`).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::json as formal;
use opentide_yaral::reading::{Part, Query};
use vstd::prelude::*;
use vstd::std_specs::btree::btree_set_inv;

use super::conditions::{are_conditions, ctx_above, lines_covered};
use super::fed::Fed;
use super::fits::{fits, grows, input_grows, lemma_fits_fewer, proved_in, widens};
use super::group_row::{comes_before, lemma_before_on, lemma_steps_before};
use super::handing::own_value;
use super::lines::{Steps, are_lines, columns_of, steps_through};
use super::linked::placed;
use super::meaning::asked::Asked;
use super::meaning::holds;
use super::meaning::stages::events::{Bound, Ctx as Pages};
use super::ordinary::{
    Made as Lines, cols_of, fed_of, filter_line, finds_inputs, joins_all, lemma_events_made,
    made_right, ordinary_lines, own_ask, var_of,
};
use super::paired::{spine, vars_of};
use super::plans::zeros_put;
use super::query::{Read, are_sorted, has_joins, read_by};
use super::read_rows::Reads;
use super::sourced::{inputs_sourced, sources_plain};
use super::started::{
    are_found, asks_each, groups_first, is_new, joins_some, keys_said, lemma_joins_plainly,
    lemma_names_read, lemma_none_absent, lemma_starts, nothing_later, outcomes_said,
    starts_plainly,
};
use super::stood::{is_joined, line_at, one_each, plain_lines};
use super::whole::{
    Joining, Made, Whole, is_joined_up, is_made, is_plan_of, joins_plainly, linked_as, says_values,
};
use super::zeroed::zero_hold;
use super::{Ctx, Lowering};
use crate::told::true_when;
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;

verus! {

/// What is asked of the lowering that `events` is read with, for the query's names: its inputs are
/// found, and no name of the query is taken; and that what reads `match` leaves
/// the placeholders, and the inputs but for the paths that they are read by, as
/// `match: $e1.target.ip over 5m` reads one more.
pub(super) open spec fn starts_right(
    first: Lowering,
    then: Lowering,
    after: Lowering,
    query: Query,
) -> bool {
    &&& proved_in(first)
    &&& first.inputs@.len() > 0
    &&& first.placeholders.entries().len() == 0
    &&& one_each(first, query)
    &&& finds_inputs(first, query)
    &&& after.inputs@.len() == then.inputs@.len()
    &&& forall|i: int|
        0 <= i < then.inputs@.len() ==> input_grows(then.inputs@[i], #[trigger] after.inputs@[i])
    &&& after.placeholders == then.placeholders
    &&& proved_in(after)
}

/// Whether the joins are of the inputs of the lines, each once and by its keys alone.
pub(super) open spec fn are_chained(lines: Lines, join: Joining) -> bool {
    &&& join.l.placeholders == lines.mid.placeholders
    &&& join.links.len() == join.chain.len()
    &&& 0 < join.links.len()
    &&& join.links.len() == join.l.inputs@.len()
    &&& forall|k: usize| k < lines.was.inputs@.len() ==> #[trigger] is_joined(join.chain, k)
    &&& forall|a: int|
        0 <= a < join.chain.len() ==> (#[trigger] join.chain[a]).0 < lines.was.inputs@.len()
            && join.chain[a].1@.len() == 0 && vars_of(join.links)[a] == var_of(
            lines,
            join.chain[a].0 as int,
        )
}

/// Whether the inputs of the joins are those that the query reads, by their names.
pub(super) open spec fn are_named(lines: Lines, join: Joining, query: Query) -> bool {
    &&& are_found(lines.was.inputs@, query)
    &&& join.l.inputs@.len() == lines.was.inputs@.len()
    &&& lines.was.inputs@.len() <= usize::MAX
    &&& join.chain.len() == lines.was.inputs@.len()
    &&& forall|i: int|
        0 <= i < lines.was.inputs@.len() ==> (#[trigger] join.l.inputs@[i]).var
            == lines.was.inputs@[i].var && join.l.inputs@[i].shown == lines.was.inputs@[i].shown
            && join.l.inputs@[i].source == lines.was.inputs@[i].source
}

/// What a query is made of: the theorems' premises that are about the lowering alone. `steps` are
/// of `outcome`, `parts` of `condition`, `lines` of `events` and `join` of the joins.
pub(super) open spec fn are_tied(
    of: Whole,
    made: Made,
    query: Query,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
) -> bool {
    let n = query.outcome@.len() as int;
    &&& steps_through(steps, query.outcome@, made.by, made.grouped)
    &&& made.by == (made.keys.len() > 0)
    &&& made.grouped == !made.first.rows
    &&& made.first.optional@.len() == 0
    &&& btree_set_inv(&made.first.optional)
    &&& made.first.defined.entries().len() == 0
    &&& steps.at[0] == made.first
    &&& proved_in(steps.at[0])
    &&& columns_of(made.outcomes) == steps.made[n]
    &&& comes_before(steps.at[n], made.last)
    &&& made.last.defined == steps.at[n].defined
    &&& are_conditions(
        steps.at[n],
        made.last,
        ctx_above(made.grouped),
        made.filters,
        parts,
        query.condition@,
    )
    &&& made_right(lines, query)
    &&& finds_inputs(lines.was, query)
    &&& lines.last == join.last
    &&& zeros_put(
        made.last,
        query,
        lines.now,
        lines.last,
    )
    // Nothing is counted that no line may ask for.
    &&& of.counted.len() > 0 ==> super::exists::may_count(join.l, query)
    &&& keys_said(made.last, query)
    &&& outcomes_said(made.last, query)
    &&& sources_plain(query) ==> inputs_sourced(query, join.l.inputs@)
    &&& !made.last.search
    &&& made.last.profile == lines.l.profile
    &&& join.l.placeholders == lines.mid.placeholders
    &&& linked_as(join.l, lines.last, made.window, join.chain, join.links)
    &&& spine(of.from, join.links, join.links.len() as int)
    &&& are_chained(lines, join)
    &&& are_named(lines, join, query)
    &&& of.tail.len() == 0
    &&& of.counts.len() == join.l.counts@.len()
    &&& made.grouped ==> of.counted.len() == of.counts.len()
    &&& grows(made.last, join.l)
    &&& super::columns::spares_names(join.l.inputs@)
    &&& super::relaid::laid_anew(join.l, query)
    &&& of.l == (Lowering { counts: of.l.counts, ..join.l })
    &&& of.then.session.source() == of.l.session.source()
    &&& of.then.session.large()
        == of.l.session.large()
    // The lowering that the lines were read by is one that `match` was read after.
    &&& !lines.l.rows
    &&& grows(lines.l, Lowering { rows: false, ..made.first })
}

/// How the lowerings that such a query is made of grow: from the one before `outcome` to the one
/// behind `condition`, and from that to the one of the joins, which the plan is made by.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_tied_grown(
    of: Whole,
    made: Made,
    query: Query,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
)
    requires
        are_tied(of, made, query, steps, parts, lines, join),
    ensures
        comes_before(made.first, made.last),
        widens(made.last, join.l),
        of.l == (Lowering { counts: of.l.counts, ..join.l }),
{
    let n = query.outcome@.len() as int;
    lemma_steps_before(steps, query.outcome@, made.by, made.grouped, 0, n);
    lemma_before_on(made.first, steps.at[n], made.last);
}

/// No variable of `outcome` has a value before the first line of `outcome` is read.
#[verifier::spinoff_prover]
proof fn lemma_none_defined(
    before: Lowering,
    first: Lowering,
    then: Lowering,
    query: Query,
    after: Lowering,
    read: Read,
)
    requires
        read_by(before, first, then, query, after, read),
        is_new(before),
        starts_plainly(query),
        plain_lines(query),
        ordinary_lines(query),
        starts_right(first, then, after, query),
        grows(then, Lowering { rows: false, ..after }),
    ensures
        after.defined.entries().len() == 0,
{
    hide(are_sorted);
    hide(groups_first);
    hide(ordinary_lines);
    assert(nothing_later(query) && query.setup@.len() == 0);
    assert(first.defined == before.defined);
    lemma_events_made(first, then, query, read.events, read.events);
    let m = choose|m: Lines| #[trigger]
        made_right(m, query) && m.l == then && m.was.defined == first.defined;
    lemma_same_inputs(m, query);
}

/// A query whose joins are plain is made of its lines.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_query_made<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    query: Query,
    read: Read<'p>,
) -> (r: (Steps<'a, 's>, Seq<Part>, Lines<'a, 's, 'p>, Joining<'a, 's, 'p>))
    requires
        is_plan_of(of, made, j, query),
        has_joins(before, of, made, query, read),
        joins_some(query),
        asks_each(query),
        is_new(before),
        starts_plainly(query),
        made.grouped ==> !says_values(of.l, query),
        plain_lines(query),
        ordinary_lines(query),
        are_lines(made.first, query.outcome@, made.grouped),
        lines_covered(query.condition@),
    ensures
        are_tied(of, made, query, r.0, r.1, r.2, r.3),
        joins_plainly(made.last, read.events, query, made.window),
{
    let n = query.outcome@.len() as int;
    let (first, then) = choose|first: Lowering, then: Lowering| #[trigger]
        read_by(before, first, then, query, made.first, read);
    lemma_starts(before, first, then, query, made.first, read);
    lemma_names_read(before, first, then, query, made.first, read);
    lemma_none_absent(before, first, then, query, made.first, read);
    assert(proved_in(made.first));
    lemma_none_defined(before, first, then, query, made.first, read);
    let steps = choose|steps: Steps| #[trigger] is_made(made, steps, query);
    assert(steps.at[0] == made.first);
    lemma_steps_before(steps, query.outcome@, made.by, made.grouped, 0, n);
    assert(steps.at[n].optional == made.first.optional);
    assert(made.last.optional == steps.at[n].optional);
    lemma_before_on(made.first, steps.at[n], made.last);
    assert(grows(steps.at[n], made.last));
    assert(proved_in(made.last)) by {
        assert(proved_in(steps.at[n]));
    }
    lemma_joins_plainly(before, first, then, query, made.first, made.last, read);
    assert(keys_said(made.last, query)) by {
        assert(made.last.keys == made.first.keys);
    }
    assert(outcomes_said(made.last, query)) by {
        assert(made.last.outcomes == made.first.outcomes);
    }
    let parts = choose|parts: Seq<Part>| #[trigger]
        are_conditions(
            steps.at[n],
            made.last,
            ctx_above(made.grouped),
            made.filters,
            parts,
            query.condition@,
        );
    let join = choose|join: Joining| #[trigger]
        is_joined_up(of, join, made.last, read.events, query, made.window, made.grouped);
    lemma_events_made(first, then, query, read.events, join.last);
    let lines = choose|m: Lines| #[trigger]
        made_right(m, query) && m.l == then && m.now == read.events && m.last == join.last
            && m.was.inputs == first.inputs && m.was.profile == first.profile && finds_inputs(
            m.was,
            query,
        );
    assert(grows(lines.mid, lines.is));
    assert(grows(lines.is, lines.l));
    assert(made.last.profile == lines.l.profile && !made.last.search);
    lemma_same_inputs(lines, query);
    assert(widens(made.last, join.l));
    assert forall|a: int| 0 <= a < join.chain.len() implies (#[trigger] join.chain[a]).0
        < lines.was.inputs@.len() && join.chain[a].1@.len() == 0 && vars_of(join.links)[a]
        == var_of(lines, join.chain[a].0 as int) by {
        let i = join.chain[a].0 as int;
        let link = join.links[a];
        assert(link.var == join.l.inputs@[i].var@);
        assert(join.l.inputs@[i].var == made.last.inputs@[i].var);
        assert(made.last.inputs@[i].var == made.first.inputs@[i].var);
        assert(input_grows(then.inputs@[i], made.first.inputs@[i]));
    }
    assert(sources_plain(query) ==> inputs_sourced(query, join.l.inputs@)) by {
        if sources_plain(query) {
            assert(inputs_sourced(query, first.inputs@));
            assert forall|i: int| 0 <= i < join.l.inputs@.len() implies super::fits::comes_from(
                (#[trigger] join.l.inputs@[i]).source,
                super::meaning::stages::reads::from_of(query, Set::empty(), join.l.inputs@[i].var@),
            ) by {
                assert(input_grows(made.last.inputs@[i], join.l.inputs@[i]));
                assert(made.last.inputs@[i].var == made.first.inputs@[i].var);
                assert(made.last.inputs@[i].source == made.first.inputs@[i].source);
                assert(input_grows(then.inputs@[i], made.first.inputs@[i]));
                assert(then.inputs@[i].source == first.inputs@[i].source);
                assert(then.inputs@[i].var == first.inputs@[i].var);
            }
        }
    }
    assert(are_named(lines, join, query)) by {
        assert(nothing_later(query) && query.setup@.len() == 0);
        assert(lines.was.inputs@.len() == lines.was.inputs.len());
        assert forall|i: int| 0 <= i < lines.was.inputs@.len() implies (
        #[trigger] join.l.inputs@[i]).var == lines.was.inputs@[i].var && join.l.inputs@[i].shown
            == lines.was.inputs@[i].shown && join.l.inputs@[i].source
            == lines.was.inputs@[i].source by {
            assert(input_grows(made.last.inputs@[i], join.l.inputs@[i]));
            assert(made.last.inputs@[i].shown == made.first.inputs@[i].shown);
            assert(input_grows(then.inputs@[i], made.first.inputs@[i]));
        }
    }
    (steps, parts, lines, join)
}

/// The lowering that is left when the rows are joined has the placeholders that the lines of `events`
/// gave, and the keys of `match`, whether or not a thing of `match` is tested.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_query_grown<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    query: Query,
    read: Read<'p>,
) -> (r: (Lowering<'a, 's>, Lowering<'a, 's>))
    requires
        is_plan_of(of, made, j, query),
        has_joins(before, of, made, query, read),
        joins_some(query),
        asks_each(query),
        is_new(before),
        starts_plainly(query),
        plain_lines(query),
        ordinary_lines(query),
        are_lines(made.first, query.outcome@, made.grouped),
        lines_covered(query.condition@),
    ensures
        read_by(before, r.0, r.1, query, made.first, read),
        of.l.placeholders == r.1.placeholders,
        of.l.keys == made.first.keys,
{
    let n = query.outcome@.len() as int;
    let (first, then) = choose|first: Lowering, then: Lowering| #[trigger]
        read_by(before, first, then, query, made.first, read);
    lemma_starts(before, first, then, query, made.first, read);
    lemma_none_absent(before, first, then, query, made.first, read);
    assert(proved_in(made.first));
    let steps = choose|steps: Steps| #[trigger] is_made(made, steps, query);
    lemma_steps_before(steps, query.outcome@, made.by, made.grouped, 0, n);
    assert(made.last.optional == steps.at[n].optional);
    lemma_before_on(made.first, steps.at[n], made.last);
    assert(proved_in(made.last)) by {
        assert(proved_in(steps.at[n]));
    }
    lemma_joins_plainly(before, first, then, query, made.first, made.last, read);
    let join = choose|join: Joining| #[trigger]
        is_joined_up(of, join, made.last, read.events, query, made.window, made.grouped);
    assert(widens(made.last, join.l));
    (first, then)
}

/// Sorting the lines leaves the inputs' variables, the placeholders that were made and the
/// variables that have a value.
pub(super) proof fn lemma_same_inputs(m: Lines, query: Query)
    requires
        made_right(m, query),
    ensures
        m.l.placeholders == m.mid.placeholders,
        m.l.defined == m.was.defined,
        m.l.inputs@.len() == m.was.inputs@.len(),
        forall|i: int|
            0 <= i < m.was.inputs@.len() ==> (#[trigger] m.l.inputs@[i]).var == m.was.inputs@[i].var
                && m.l.inputs@[i].shown == m.was.inputs@[i].shown,
{
    assert(m.mid.inputs == m.was.inputs);
}

/// What the joins are given of an input, with what the lowering wrote for it: the input is its own
/// (`l` is the lowering that joins them), and so are the columns, their names and the filters.
pub(super) open spec fn fed_with(m: Lines, l: Lowering, ctx: Pages, i: int, f: Fed) -> Fed {
    let (cols, v) = (cols_of(m, i), var_of(m, i));
    let bound = m.now.bound@[i]@;
    let own = m.now.filters@[i]@.len() as int;
    Fed {
        names: Seq::new(bound.len(), |k: int| bound[k].0),
        reads: Reads {
            input: l.inputs@[i],
            bound: Seq::new(bound.len(), |k: int| (bound[k].0, bound[k].1)),
            values: |b: Bound| cols.map_values(|e: int| own_value(ctx, v, b, e)),
            ..f.reads
        },
        tests: m.last.filters@[i]@,
        hold: |g: int, b: Bound|
            if g < own {
                holds(
                    own_ask(ctx, v, b, cols, cols.len() as int),
                    line_at(ctx.query, filter_line(m, i, g)),
                    0,
                )
            } else {
                zero_hold(m, ctx, i, v, g, b)
            },
        ..f
    }
}

/// So it is what the lowering wrote for that input.
pub(super) proof fn lemma_fed_with(m: Lines, l: Lowering, ctx: Pages, i: int, f: Fed)
    ensures
        fed_of(m, ctx, i, fed_with(m, l, ctx, i, f)),
{
}

/// The same of each of the joins.
pub(super) open spec fn feds_made(lines: Lines, ctx: Pages, join: Joining, given: Seq<Fed>) -> Seq<
    Fed,
> {
    given.map(|a: int, f: Fed| fed_with(lines, join.l, ctx, join.chain[a].0 as int, f))
}

/// The joins are of the inputs, each once, with what the lowering wrote for it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_feds_made(ctx: Pages, lines: Lines, join: Joining, given: Seq<Fed>)
    requires
        are_chained(lines, join),
        given.len() == join.chain.len(),
        forall|a: int|
            0 <= a < given.len() ==> placed(
                join.l,
                join.chain,
                a,
                #[trigger] feds_made(lines, ctx, join, given)[a],
            ),
    ensures
        joins_all(
            lines,
            ctx,
            join.l,
            join.chain,
            vars_of(join.links),
            feds_made(lines, ctx, join, given),
        ),
{
    let r = feds_made(lines, ctx, join, given);
    assert(r.len() == given.len());
    assert(vars_of(join.links).len() == join.chain.len());
    assert forall|a: int| 0 <= a < join.chain.len() implies fed_of(
        lines,
        ctx,
        (#[trigger] join.chain[a]).0 as int,
        r[a],
    ) && placed(join.l, join.chain, a, r[a]) by {
        lemma_fed_with(lines, join.l, ctx, join.chain[a].0 as int, given[a]);
        assert(r[a] == fed_with(lines, join.l, ctx, join.chain[a].0 as int, given[a]));
    }
}

/// In a query that does not group, and counts nothing in its `condition`, the rows are read by
/// the lowering that gathers them as by the one that read `condition`.
pub(super) proof fn lemma_rows_read(
    of: Whole,
    made: Made,
    query: Query,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
)
    requires
        are_tied(of, made, query, steps, parts, lines, join),
        !made.grouped,
        made.last.counts@.len() == 0,
    ensures
        comes_before(steps.at[query.outcome@.len() as int], of.l),
        of.l.defined == steps.at[query.outcome@.len() as int].defined,
        are_conditions(
            steps.at[query.outcome@.len() as int],
            of.l,
            Ctx::Above,
            made.filters,
            parts,
            query.condition@,
        ),
{
    let n = query.outcome@.len() as int;
    assert(widens(made.last, of.l));
    lemma_before_on(steps.at[n], made.last, of.l);
    assert forall|k: int, q: Asked, w: World, s: Scope|
        #![trigger true_when(w, made.filters[k].0, s, holds(q, parts[k], 0))]
        0 <= k < parts.len() && fits(of.l, Ctx::Above, q, w, s) && super::conditions::lines_ready(
            steps.at[n],
            Ctx::Above,
            q,
            query.condition@,
        ) implies true_when(w, made.filters[k].0, s, holds(q, parts[k], 0)) by {
        lemma_fits_fewer(made.last, of.l, Ctx::Above, q, w, s);
    }
}

} // verus!
