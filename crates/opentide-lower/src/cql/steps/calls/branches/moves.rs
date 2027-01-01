//! Branches of filters and then assignments, one event at a time, whatever the assignments
//! read.
//!
//! The usual form (the module above) asks every value of the event as it came to the
//! statement. Here each value is asked of the event as the assignments before it left it
//! ([`chained`]), so that it may read a field that the branch has set, and a field may be
//! assigned twice. Which row of an event a value is asked of is left to the proof that
//! uses this: an assignment's stage takes any.
//!
//! What the stages of such a branch may make of one event is then the end of its chain, or
//! nothing where a filter refuses the event ([`lemma_kept`], [`lemma_refused`]). The
//! statement gives each event what the first branch whose filters hold makes of it
//! ([`gets`], [`lemma_through`]), in its place ([`lemma_statement`]).
//!
//! [`lemma_moved_flows`] is the end of such a proof: from the flow behind the filter and
//! what the chain of `map`s makes of each of its rows.
//!
//! For the rows in between, [`moving`] says what a row of the flow behind the filter has
//! become: [`lemma_moving_start`] is the `map` of `$case`, [`lemma_moving_step`] the `map` of
//! one assignment, and [`lemma_moving_done`] gives what [`lemma_moved_flows`] asks.
//!
//! `chosen.rs` is the verified step that uses these. What is left of the general form, for
//! the lowering itself (`branch.rs`):
//!
//! 1. A branch with no filter whose first value is neither a literal nor a field
//!    ([`fields_only`] does not hold of a box, which is given every column).
//! 2. Named groups, which `one_reading` writes as one `map` before the assignments.
//! 3. Branches where a filter follows an assignment: the second way of `branch.rs`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::changes;
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::sets::or_else;
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::sort_nodes::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::turns::{Turns, lemma_turns_flows, turns_from};
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::{assigns, behind, each_by, is_row};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// What a branch assigns, in the order it does.
pub(super) type Sets = Seq<(Text, flow::Says)>;

/// A branch of filters and then assignments: the stages of its filters, its guard (that of
/// `match`; every event meets that of `case`), what the filters ask of an event, and what it
/// then assigns.
pub(super) ghost struct Moves {
    pub tests: Seq<Stage>,
    pub guard: Test,
    pub test: Test,
    pub to: Sets,
}

/// One assignment from an event to the next: a row of these columns holds what the event
/// does, and the next is the event of that row with the field set to what the value says of
/// it. An event and one alike differ in no field, so a stage behind another takes either.
#[verifier::opaque]
pub(super) open spec fn linked(
    g: Ground,
    query: Text,
    one: (Text, flow::Says),
    lay: Layout,
    x: Event,
    y: Event,
) -> bool {
    exists|z: Event|
        {
            &&& #[trigger] genuine(g, query, lay, z)
            &&& alike(x, z)
            &&& alike(rows::assigned(z, one.0, (one.1)(of_event(g, query, lay, z))), y)
        }
}

/// The events behind some assignments, one after another, each value asked of the event as
/// the assignments before it left it.
pub(super) open spec fn chained(
    g: Ground,
    query: Text,
    to: Sets,
    events: Seq<Event>,
    lays: Seq<Layout>,
) -> bool {
    &&& events.len() == to.len() + 1
    &&& lays.len() == to.len()
    &&& forall|i: int|
        #![trigger to[i]]
        0 <= i < to.len() ==> linked(g, query, to[i], lays[i], events[i], events[i + 1])
}

/// One more assignment on a chain.
pub(super) proof fn lemma_chained_more(
    g: Ground,
    query: Text,
    to: Sets,
    events: Seq<Event>,
    lays: Seq<Layout>,
    one: (Text, flow::Says),
    lay: Layout,
    next: Event,
)
    requires
        chained(g, query, to, events, lays),
        linked(g, query, one, lay, events.last(), next),
    ensures
        chained(g, query, to.push(one), events.push(next), lays.push(lay)),
{
    let (more, then, under) = (to.push(one), events.push(next), lays.push(lay));
    assert forall|i: int| #![trigger more[i]] 0 <= i < more.len() implies linked(
        g,
        query,
        more[i],
        under[i],
        then[i],
        then[i + 1],
    ) by {
        if i < to.len() {
            assert(more[i] == to[i]);
            assert(under[i] == lays[i]);
            assert(then[i] == events[i] && then[i + 1] == events[i + 1]);
        } else {
            assert(more[i] == one && under[i] == lay);
            assert(then[i] == events.last() && then[i + 1] == next);
        }
    }
}

/// A chain without its last assignment is one.
proof fn lemma_chained_fewer(
    g: Ground,
    query: Text,
    to: Sets,
    events: Seq<Event>,
    lays: Seq<Layout>,
)
    requires
        to.len() > 0,
        chained(g, query, to, events, lays),
    ensures
        chained(g, query, to.drop_last(), events.drop_last(), lays.drop_last()),
{
    let (less, fewer, under) = (to.drop_last(), events.drop_last(), lays.drop_last());
    assert forall|i: int| #![trigger less[i]] 0 <= i < less.len() implies linked(
        g,
        query,
        less[i],
        under[i],
        fewer[i],
        fewer[i + 1],
    ) by {
        assert(less[i] == to[i]);
        assert(under[i] == lays[i]);
        assert(fewer[i] == events[i] && fewer[i + 1] == events[i + 1]);
    }
}

/// A `map` that sets only columns of the module's own, as `$case`, leaves the event of a
/// row as it was.
pub(super) proof fn lemma_set_own(g: Ground, query: Text, lay: Layout, row: Record, new: Record)
    requires
        sound(g, query, lay, row),
        sets(row, new, Seq::empty(), Seq::empty()),
    ensures
        sound(g, query, lay, new),
        alike(event_of(g, query, lay, row), event_of(g, query, lay, new)),
{
    let none = Seq::<(Text, bool)>::empty();
    let values = Seq::<Value>::empty();
    lemma_fields_set(g, query, lay, row, new, none, values);
    assert(sets_in(lay, none) == lay);
    let x = event_of(g, query, lay, row);
    let y = event_of(g, query, lay, new);
    assert forall|n: Text| n.len() > 0 implies #[trigger] x(n) == y(n) by {
        assert(columns_of(none) =~= Seq::<Text>::empty());
        lemma_last(columns_of(none), column_of(n));
        assert(y(n) == with_all(x, none, values)(n));
    }
}

/// One `map` of one field on one row. Where the row's branch is the one that assigns, the
/// column holds the value of the row, or what the field held where there is none
/// (`coalesce`), and the event behind it is a link of the branch's chain. Elsewhere it
/// holds what the field held, and the event is as it was.
pub(super) proof fn lemma_set_row(
    g: Ground,
    query: Text,
    lay: Layout,
    name: Text,
    number: bool,
    says: flow::Says,
    row: Record,
    new: Record,
    held: Value,
    taken: bool,
)
    requires
        sound(g, query, lay, row),
        can_set(lay, name),
        sets(row, new, seq![(name, number)], seq![held]),
        settled(held),
        one_string(held),
        number ==> numeral(held) || held is Missing,
        ({
            let x = event_of(g, query, lay, row);
            held == if taken {
                or_else(says(of_event(g, query, lay, x)), x(name))
            } else {
                x(name)
            }
        }),
    ensures
        sound(g, query, sets_in(lay, seq![(name, number)]), new),
        ({
            let x = event_of(g, query, lay, row);
            let y = event_of(g, query, sets_in(lay, seq![(name, number)]), new);
            &&& taken ==> linked(g, query, (name, says), lay, x, y)
            &&& !taken ==> alike(x, y)
        }),
{
    reveal(linked);
    let one = seq![(name, number)];
    let values = seq![held];
    assert forall|i: int| 0 <= i < one.len() implies can_set(lay, (#[trigger] one[i]).0) && settled(
        values[i],
    ) && one_string(values[i]) && (one[i].1 ==> numeral(values[i]) || values[i] is Missing) by {}
    lemma_genuine(g, query, lay, row);
    lemma_fields_set(g, query, lay, row, new, one, values);
    let x = event_of(g, query, lay, row);
    let y = event_of(g, query, sets_in(lay, one), new);
    assert(columns_of(one) =~= seq![column_of(name)]);
    assert forall|n: Text| n.len() > 0 implies #[trigger] y(n) == if n == name {
        held
    } else {
        x(n)
    } by {
        assert(y(n) == with_all(x, one, values)(n));
        lemma_last(columns_of(one), column_of(n));
        lemma_columns_apart(n, name);
    }
    if taken {
        let v = says(of_event(g, query, lay, x));
        let z = rows::assigned(x, name, v);
        assert(alike(z, y)) by {
            assert forall|n: Text| n.len() > 0 implies #[trigger] z(n) == y(n) by {
                assert(y(n) == if n == name {
                    held
                } else {
                    x(n)
                });
            }
        }
    } else {
        assert(alike(x, y)) by {
            assert forall|n: Text| n.len() > 0 implies #[trigger] x(n) == y(n) by {
                assert(y(n) == if n == name {
                    held
                } else {
                    x(n)
                });
            }
        }
    }
}

/// Whether a branch takes an event: its guard is met and its filters keep it.
pub(super) open spec fn entered(one: Moves) -> Test {
    |q: Asked| (one.guard)(q) && (one.test)(q)
}

/// Whether a value is the same of any two rows whose events are alike, as that of a literal is
/// and that of a field.
pub(super) open spec fn fields_only(says: flow::Says) -> bool {
    forall|g: Ground, a: Asked, b: Asked, x: Event, y: Event|
        #![trigger is_row(g, a, x), is_row(g, b, y)]
        is_row(g, a, x) && is_row(g, b, y) && alike(x, y) ==> says(a) == says(b)
}

/// A branch with no stage of a filter reads its first value of exactly the event of the
/// statement: such a value has to be one of the event's fields alone.
pub(super) open spec fn opens(one: Moves) -> bool {
    one.tests.len() == 0 && one.to.len() > 0 ==> fields_only(one.to[0].1)
}

/// The statement: each event goes through the first branch that takes it.
pub(super) open spec fn statement_of(query: Text, cols: Layout, of: Seq<Moves>) -> Stage {
    branched(
        query,
        cols,
        of.map_values(|one: Moves| guarding(query, cols, one.guard)),
        of.map_values(|one: Moves| read_as(one)),
        true,
    )
}

/// The first assignment of a branch, on the event itself.
proof fn lemma_first_more(
    g: Ground,
    query: Text,
    cols: Layout,
    one: (Text, flow::Says),
    lay: Layout,
    e: Event,
    next: Event,
)
    requires
        genuine(g, query, cols, e),
        linked(g, query, one, lay, e, next),
        fields_only(one.1),
    ensures
        behind(starts(g, seq![e]), each_by(assigns(one.0, one.1)))(g, seq![next]),
{
    reveal(linked);
    let (name, value) = one;
    let stage = each_by(assigns(name, value));
    let z = choose|z: Event|
        {
            &&& #[trigger] genuine(g, query, lay, z)
            &&& alike(e, z)
            &&& alike(rows::assigned(z, name, value(of_event(g, query, lay, z))), next)
        };
    let here = of_event(g, query, cols, e);
    let there = of_event(g, query, lay, z);
    assert(is_row(g, here, e));
    assert(is_row(g, there, z));
    assert(value(here) == value(there));
    let made = rows::assigned(e, name, value(here));
    let (given, out) = (seq![e], seq![made]);
    assert(stage(g, given, out)) by {
        assert forall|i: int| 0 <= i < given.len() implies assigns(name, value)(
            g,
            #[trigger] given[i],
            out[i],
        ) by {
            assert(is_row(g, here, e));
        }
    }
    assert(all_alike(out, seq![next])) by {
        assert forall|i: int| 0 <= i < out.len() implies alike(
            #[trigger] out[i],
            seq![next][i],
        ) by {
            let other = rows::assigned(z, name, value(there));
            assert forall|n: Text| n.len() > 0 implies #[trigger] made(n) == next(n) by {
                assert(e(n) == z(n));
                assert(made(n) == other(n));
                assert(other(n) == next(n));
            }
        }
    }
    assert(starts(g, seq![e])(g, given) && stage(g, given, out) && all_alike(out, seq![next]));
}

/// The stages that assignments are.
pub(super) open spec fn set_stages(to: Sets) -> Seq<Stage> {
    to.map_values(|one: (Text, flow::Says)| each_by(assigns(one.0, one.1)))
}

/// The stages of a branch, one after another.
pub(super) open spec fn read_as(one: Moves) -> Stage {
    piped(one.tests + set_stages(one.to))
}

/// What the stages before the last assignment are.
proof fn lemma_last_stage(one: Moves)
    requires
        one.to.len() > 0,
    ensures
        (one.tests + set_stages(one.to)).len() > 0,
        (one.tests + set_stages(one.to)).drop_last() == one.tests + set_stages(one.to.drop_last()),
        (one.tests + set_stages(one.to)).last() == each_by(
            assigns(one.to.last().0, one.to.last().1),
        ),
{
    assert((one.tests + set_stages(one.to)).drop_last() =~= one.tests + set_stages(
        one.to.drop_last(),
    ));
}

/// One more assignment after stages that may give the event before it.
proof fn lemma_one_more(
    g: Ground,
    query: Text,
    one: (Text, flow::Says),
    lay: Layout,
    x: Event,
    z: Event,
    was: May,
)
    requires
        linked(g, query, one, lay, x, z),
        was(g, seq![x]),
        closed(was),
    ensures
        behind(was, each_by(assigns(one.0, one.1)))(g, seq![z]),
{
    reveal(linked);
    let (name, value) = one;
    let stage = each_by(assigns(name, value));
    let row = choose|row: Event|
        {
            &&& #[trigger] genuine(g, query, lay, row)
            &&& alike(x, row)
            &&& alike(rows::assigned(row, name, value(of_event(g, query, lay, row))), z)
        };
    let asked_here = of_event(g, query, lay, row);
    let y = rows::assigned(row, name, value(asked_here));
    let (given, made) = (seq![row], seq![y]);
    assert(was(g, given)) by {
        assert(all_alike(seq![x], given)) by {
            assert forall|i: int| 0 <= i < 1 implies alike(#[trigger] seq![x][i], given[i]) by {}
        }
    }
    assert(stage(g, given, made)) by {
        assert forall|i: int| 0 <= i < given.len() implies assigns(name, value)(
            g,
            #[trigger] given[i],
            made[i],
        ) by {
            assert(is_row(g, asked_here, row));
        }
    }
    assert(all_alike(made, seq![z])) by {
        assert forall|i: int| 0 <= i < made.len() implies alike(
            #[trigger] made[i],
            seq![z][i],
        ) by {}
    }
    assert(was(g, given) && stage(g, given, made) && all_alike(made, seq![z]));
}

/// One more assignment after stages that may give nothing.
proof fn lemma_none_more(g: Ground, name: Text, value: flow::Says, was: May)
    requires
        was(g, Seq::<Event>::empty()),
    ensures
        behind(was, each_by(assigns(name, value)))(g, Seq::<Event>::empty()),
{
    let none = Seq::<Event>::empty();
    let stage = each_by(assigns(name, value));
    assert(stage(g, none, none));
    assert(all_alike(none, none));
    assert(was(g, none) && stage(g, none, none) && all_alike(none, none));
}

/// An event that the filters of a branch keep may become the end of the branch's chain.
pub(super) proof fn lemma_kept(
    g: Ground,
    query: Text,
    cols: Layout,
    one: Moves,
    good: spec_fn(Ground) -> bool,
    events: Seq<Event>,
    lays: Seq<Layout>,
)
    requires
        gives_for(query, cols, one.tests, one.test, unchanged(), good),
        opens(one),
        chained(g, query, one.to, events, lays),
        genuine(g, query, cols, events[0]),
        good(g),
        (one.test)(of_event(g, query, cols, events[0])),
    ensures
        read_as(one)(g, seq![events[0]], seq![events.last()]),
    decreases one.to.len(),
{
    let e = events[0];
    let to = one.to;
    let stages = one.tests + set_stages(to);
    if to.len() == 0 {
        assert(stages =~= one.tests);
        assert(unchanged()(of_event(g, query, cols, e), e) == e);
        assert(events.last() == e);
    } else {
        let n = to.len() - 1;
        let less = Moves { to: to.drop_last(), ..one };
        let (fewer, under) = (events.drop_last(), lays.drop_last());
        lemma_chained_fewer(g, query, to, events, lays);
        assert(fewer[0] == e);
        lemma_kept(g, query, cols, less, good, fewer, under);
        lemma_last_stage(one);
        assert(to[n] == to.last());
        let before = one.tests + set_stages(less.to);
        let was = one_after_another(starts(g, seq![e]), before);
        assert(fewer.last() == events[n]);
        assert(events.last() == events[n + 1]);
        if before.len() == 0 {
            assert(n == 0 && one.tests.len() == 0);
            assert(events[0] == e);
            assert(to[0] == to[n]);
            lemma_first_more(g, query, cols, to[0], lays[0], e, events.last());
            assert(stages.drop_last() =~= Seq::<Stage>::empty());
            reveal_with_fuel(one_after_another, 2);
            assert(was == starts(g, seq![e]));
        } else {
            lemma_behind_closed(
                one_after_another(starts(g, seq![e]), before.drop_last()),
                before.last(),
            );
            lemma_one_more(g, query, to[n], lays[n], events[n], events.last(), was);
        }
    }
}

/// An event that the filters of a branch refuse may give nothing.
pub(super) proof fn lemma_refused(
    g: Ground,
    query: Text,
    cols: Layout,
    one: Moves,
    good: spec_fn(Ground) -> bool,
    e: Event,
)
    requires
        gives_for(query, cols, one.tests, one.test, unchanged(), good),
        genuine(g, query, cols, e),
        good(g),
        !(one.test)(of_event(g, query, cols, e)),
    ensures
        read_as(one)(g, seq![e], Seq::<Event>::empty()),
    decreases one.to.len(),
{
    let to = one.to;
    if to.len() == 0 {
        assert(one.tests + set_stages(to) =~= one.tests);
    } else {
        let less = Moves { to: to.drop_last(), ..one };
        lemma_refused(g, query, cols, less, good, e);
        lemma_last_stage(one);
        let (name, value) = to.last();
        let was = one_after_another(starts(g, seq![e]), one.tests + set_stages(less.to));
        lemma_none_more(g, name, value, was);
    }
}

/// The first branch that takes the event, from `k` on; the number of branches where none
/// does.
pub(super) open spec fn first_move(of: Seq<Moves>, q: Asked, k: int) -> int
    decreases of.len() - k,
{
    if 0 <= k < of.len() {
        if entered(of[k])(q) {
            k
        } else {
            first_move(of, q, k + 1)
        }
    } else {
        of.len() as int
    }
}

/// The first branch whose filters hold is one, and none before it holds.
pub(super) proof fn lemma_first_move(of: Seq<Moves>, q: Asked, k: int)
    requires
        0 <= k <= of.len(),
    ensures
        k <= first_move(of, q, k) <= of.len(),
        first_move(of, q, k) < of.len() ==> entered(of[first_move(of, q, k)])(q),
        forall|j: int| k <= j < first_move(of, q, k) ==> !entered(#[trigger] of[j])(q),
    decreases of.len() - k,
{
    if k < of.len() && !entered(of[k])(q) {
        lemma_first_move(of, q, k + 1);
    }
}

/// Whether these are what the statement gives for one event: the end of the chain of the
/// first branch whose filters hold, or nothing where none does.
pub(super) open spec fn gets(
    g: Ground,
    query: Text,
    cols: Layout,
    of: Seq<Moves>,
    e: Event,
    out: Events,
) -> bool {
    let k = first_move(of, of_event(g, query, cols, e), 0);
    if k < of.len() {
        exists|events: Seq<Event>, lays: Seq<Layout>|
            {
                &&& #[trigger] chained(g, query, of[k].to, events, lays)
                &&& events[0] == e
                &&& out == seq![events.last()]
            }
    } else {
        out.len() == 0
    }
}

/// An event goes through the branches as [`gets`] says.
pub(super) proof fn lemma_through(
    g: Ground,
    query: Text,
    cols: Layout,
    of: Seq<Moves>,
    good: spec_fn(Ground) -> bool,
    e: Event,
    out: Events,
)
    requires
        forall|k: int|
            0 <= k < of.len() ==> gives_for(
                query,
                cols,
                (#[trigger] of[k]).tests,
                of[k].test,
                unchanged(),
                good,
            ),
        forall|k: int| 0 <= k < of.len() ==> opens(#[trigger] of[k]),
        genuine(g, query, cols, e),
        good(g),
        gets(g, query, cols, of, e, out),
    ensures
        through(
            g,
            of.map_values(|one: Moves| guarding(query, cols, one.guard)),
            of.map_values(|one: Moves| read_as(one)),
            true,
            e,
            out,
        ),
{
    let q = of_event(g, query, cols, e);
    let guards = of.map_values(|one: Moves| guarding(query, cols, one.guard));
    let read = of.map_values(|one: Moves| read_as(one));
    let k = first_move(of, q, 0);
    lemma_first_move(of, q, 0);
    assert forall|j: int| 0 <= j < k implies crate::cql::stages::read::branches::passes_by(
        g,
        guards[j],
        #[trigger] read[j],
        true,
        e,
    ) by {
        assert(!entered(of[j])(q));
        assert(guards[j](g, e) == (of[j].guard)(q));
        if (of[j].guard)(q) {
            lemma_refused(g, query, cols, of[j], good, e);
        }
    }
    if k < of.len() {
        let (events, lays) = choose|events: Seq<Event>, lays: Seq<Layout>|
            {
                &&& #[trigger] chained(g, query, of[k].to, events, lays)
                &&& events[0] == e
                &&& out == seq![events.last()]
            };
        assert(opens(of[k]));
        lemma_kept(g, query, cols, of[k], good, events, lays);
        assert(guards[k](g, e));
        assert(crate::cql::stages::read::branches::takes_branch(g, guards, read, true, e, k, out));
    }
}

/// Events, each given what [`gets`] says and left in its place, are what the statement may
/// make of them.
pub(super) proof fn lemma_statement(
    g: Ground,
    query: Text,
    cols: Layout,
    of: Seq<Moves>,
    good: spec_fn(Ground) -> bool,
    was: May,
    before: Events,
    outs: Seq<Events>,
    after: Events,
)
    requires
        forall|k: int|
            0 <= k < of.len() ==> gives_for(
                query,
                cols,
                (#[trigger] of[k]).tests,
                of[k].test,
                unchanged(),
                good,
            ),
        forall|k: int| 0 <= k < of.len() ==> opens(#[trigger] of[k]),
        was(g, before),
        good(g),
        outs.len() == before.len(),
        forall|i: int|
            0 <= i < before.len() ==> genuine(g, query, cols, #[trigger] before[i]) && gets(
                g,
                query,
                cols,
                of,
                before[i],
                outs[i],
            ),
        all_alike(outs.flatten(), after),
    ensures
        behind(was, statement_of(query, cols, of))(g, after),
{
    let guards = of.map_values(|one: Moves| guarding(query, cols, one.guard));
    let read = of.map_values(|one: Moves| read_as(one));
    let statement = statement_of(query, cols, of);
    let made = outs.flatten();
    assert forall|i: int| 0 <= i < before.len() implies through(
        g,
        guards,
        read,
        true,
        before[i],
        #[trigger] outs[i],
    ) by {
        assert(genuine(g, query, cols, before[i]));
        lemma_through(g, query, cols, of, good, before[i], outs[i]);
    }
    assert(statement(g, before, made));
    assert(was(g, before) && statement(g, before, made) && all_alike(made, after));
}

/// What the chain of `map`s makes of one event that the filter kept: the end of the chain
/// of its branch.
pub(super) open spec fn moved_to(query: Text, cols: Layout, of: Seq<Moves>) -> spec_fn(
    Ground,
    Event,
    Event,
) -> bool {
    |g: Ground, x: Event, y: Event|
        genuine(g, query, cols, x) && exists|z: Event| #[trigger]
            gets(g, query, cols, of, x, seq![z]) && alike(z, y)
}

/// An event that no branch takes is given nothing.
proof fn lemma_left(g: Ground, query: Text, cols: Layout, of: Seq<Moves>, some: Test, e: Event)
    requires
        forall|q: Asked| #[trigger] some(q) == (first_move(of, q, 0) < of.len()),
        !some(asked(g, query, cols, row_of(e))),
    ensures
        gets(g, query, cols, of, e, Seq::<Event>::empty()),
{
    let q = of_event(g, query, cols, e);
    assert(q == asked(g, query, cols, row_of(e)));
    lemma_first_move(of, q, 0);
}

/// The events that the filter keeps, each moved to the end of its branch's chain, are what
/// the statement may make of the events before the filter.
#[verifier::spinoff_prover]
proof fn lemma_moved_taken(
    g: Ground,
    query: Text,
    cols: Layout,
    of: Seq<Moves>,
    some: Test,
    was: May,
    b1: Events,
    m1: Events,
    after: Events,
)
    requires
        forall|k: int|
            0 <= k < of.len() ==> gives_for(
                query,
                cols,
                (#[trigger] of[k]).tests,
                of[k].test,
                unchanged(),
                |g: Ground| true,
            ),
        forall|k: int| 0 <= k < of.len() ==> opens(#[trigger] of[k]),
        forall|q: Asked| #[trigger] some(q) == (first_move(of, q, 0) < of.len()),
        closed(was),
        behind(was, passing(query, cols, some))(g, b1),
        m1.len() == b1.len(),
        forall|j: int| 0 <= j < b1.len() ==> moved_to(query, cols, of)(g, #[trigger] b1[j], m1[j]),
        all_alike(m1, after),
    ensures
        behind(was, statement_of(query, cols, of))(g, after),
{
    hide(gets);
    hide(genuine);
    hide(first_move);
    hide(read_as);
    hide(gives_for);
    let good = |g: Ground| true;
    let filter = passing(query, cols, some);
    let (b0, kept_of) = choose|b0: Events, made: Events| #[trigger]
        was(g, b0) && #[trigger] filter(g, b0, made) && all_alike(made, b1);
    let keep = |e: Event| some(asked(g, query, cols, row_of(e)));
    assert(kept_of == b0.filter(keep));
    let ends = Seq::new(
        b1.len(),
        |j: int|
            choose|z: Event| #[trigger] gets(g, query, cols, of, b1[j], seq![z]) && alike(z, m1[j]),
    );
    assert forall|j: int| 0 <= j < b1.len() implies gets(
        g,
        query,
        cols,
        of,
        #[trigger] b1[j],
        seq![ends[j]],
    ) && alike(ends[j], m1[j]) && genuine(g, query, cols, b1[j]) by {
        assert(moved_to(query, cols, of)(g, b1[j], m1[j]));
    }
    let (before, outs) = lemma_weave(b0, b1, ends, keep);
    assert(was(g, before));
    assert forall|i: int| 0 <= i < before.len() implies genuine(
        g,
        query,
        cols,
        #[trigger] before[i],
    ) && gets(g, query, cols, of, before[i], outs[i]) by {
        if keep(b0[i]) {
            let j = choose|j: int|
                0 <= j < b1.len() && before[i] == #[trigger] b1[j] && outs[i] == seq![ends[j]];
            assert(gets(g, query, cols, of, b1[j], seq![ends[j]]));
        } else {
            assert(genuine(g, query, cols, b0[i]));
            lemma_left(g, query, cols, of, some, b0[i]);
        }
    }
    assert(all_alike(outs.flatten(), after)) by {
        assert forall|i: int| 0 <= i < ends.len() implies alike(#[trigger] ends[i], after[i]) by {
            let e = b1[i];
            assert(alike(ends[i], m1[i]) && alike(m1[i], after[i]));
            assert forall|n: Text| n.len() > 0 implies #[trigger] ends[i](n) == after[i](n) by {
                assert(ends[i](n) == m1[i](n));
                assert(m1[i](n) == after[i](n));
            }
        }
    }
    lemma_statement(g, query, cols, of, good, was, before, outs, after);
}

/// The end of the proof of such a statement. A flow of the rows that some branch takes,
/// behind a chain of `map`s that turns each into the end of its branch's chain and leaves
/// them in their order, is the statement.
pub(super) proof fn lemma_moved_flows(
    j: formal::Json,
    start: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    was: May,
    of: Seq<Moves>,
    some: Test,
    turns: Turns,
)
    requires
        flows(start, names, s, behind(was, passing(s.query, s.cols, some))),
        turns_from(j, start, names, turns),
        closed(was),
        forall|k: int|
            0 <= k < of.len() ==> gives_for(
                s.query,
                s.cols,
                (#[trigger] of[k]).tests,
                of[k].test,
                unchanged(),
                |g: Ground| true,
            ),
        forall|k: int| 0 <= k < of.len() ==> opens(#[trigger] of[k]),
        forall|q: Asked| #[trigger] some(q) == (first_move(of, q, 0) < of.len()),
        forall|g: Ground, a: Record, b: Record|
            #![trigger turns(g, a, b)]
            fit(g, s, a) && turns(g, a, b) ==> fit(g, t, b) && changes(
                g,
                moved_to(s.query, s.cols, of),
                event_of(g, s.query, s.cols, a),
                event_of(g, t.query, t.cols, b),
            ),
        forall|g: Ground, a: Record, b: Record, x: Record, y: Record|
            #![trigger turns(g, a, x), turns(g, b, y)]
            fit(g, s, a) && fit(g, s, b) && turns(g, a, x) && turns(g, b, y) ==> (t.by)(g, x, y)
                == (s.by)(g, a, b),
    ensures
        flows(j, names, t, behind(was, statement_of(s.query, s.cols, of))),
{
    let (query, cols) = (s.query, s.cols);
    let may = behind(was, passing(query, cols, some));
    let does = moved_to(query, cols, of);
    lemma_turns_flows(j, start, names, s, t, may, turns, does);
    let chain = behind(may, each_by(does));
    let last = behind(was, statement_of(query, cols, of));
    assert forall|g: Ground, after: Events| #[trigger] chain(g, after) implies last(g, after) by {
        let stage = each_by(does);
        let (b1, m1) = choose|b1: Events, m1: Events| #[trigger]
            may(g, b1) && #[trigger] stage(g, b1, m1) && all_alike(m1, after);
        assert forall|i: int| 0 <= i < b1.len() implies does(g, #[trigger] b1[i], m1[i]) by {}
        lemma_moved_taken(g, query, cols, of, some, was, b1, m1, after);
    }
    lemma_weaker(j, names, t, t.also, chain, last);
    assert(Shape { also: t.also, ..t } == t);
}

// ---- The rows of the chain of `map`s
/// What a row of the flow behind the filter has become after some of the `map`s: `$case`
/// holds the number of its branch, and it is a row of the columns `lay` whose event is the
/// end of a chain of the assignments of that branch that are `done`.
pub(super) open spec fn moving(
    query: Text,
    cols: Layout,
    of: Seq<Moves>,
    lay: Layout,
    done: Seq<Sets>,
) -> Turns {
    |g: Ground, a: Record, b: Record|
        {
            let x = event_of(g, query, cols, a);
            let k = first_move(of, asked(g, query, cols, a), 0);
            &&& 0 <= k < of.len()
            &&& sound(g, query, cols, a)
            &&& value_at(b, "$case"@) == Value::Int(k)
            &&& sound(g, query, lay, b)
            &&& exists|events: Seq<Event>, lays: Seq<Layout>|
                {
                    &&& #[trigger] chained(g, query, done[k], events, lays)
                    &&& events[0] == x
                    &&& alike(events.last(), event_of(g, query, lay, b))
                }
        }
}

/// `$case` is the module's own, and no column of the event.
pub(super) proof fn lemma_case_column()
    ensures
        own("$case"@),
        !of_the_event("$case"@),
{
    reveal_strlit("$case");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    assert("$case"@[1] == 'c');
    assert("$time"@[1] == 't');
    assert("$arrived"@[1] == 'a');
    assert("$id"@[1] == 'i');
}

/// The `map` of `$case` begins the chain of each row that some branch takes.
pub(super) proof fn lemma_moving_start(
    g: Ground,
    query: Text,
    cols: Layout,
    of: Seq<Moves>,
    a: Record,
    new: Record,
)
    requires
        sound(g, query, cols, a),
        first_move(of, asked(g, query, cols, a), 0) < of.len(),
        forall|c: Text| #[trigger]
            value_at(new, c) == if c == "$case"@ {
                Value::Int(first_move(of, asked(g, query, cols, a), 0))
            } else {
                value_at(a, c)
            },
    ensures
        moving(query, cols, of, cols, Seq::new(of.len(), |k: int| Seq::empty()))(g, a, new),
{
    let q = asked(g, query, cols, a);
    let k = first_move(of, q, 0);
    lemma_first_move(of, q, 0);
    lemma_case_column();
    assert(sets(a, new, Seq::empty(), Seq::empty())) by {
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c) == {
            let i = last_of(columns_of(Seq::<(Text, bool)>::empty()), c);
            if i >= 0 {
                Seq::<Value>::empty()[i]
            } else {
                value_at(a, c)
            }
        } by {
            assert(columns_of(Seq::<(Text, bool)>::empty()) =~= Seq::<Text>::empty());
            lemma_last(columns_of(Seq::<(Text, bool)>::empty()), c);
        }
    }
    lemma_set_own(g, query, cols, a, new);
    let x = event_of(g, query, cols, a);
    let events = seq![x];
    let lays = Seq::<Layout>::empty();
    let done = Seq::new(of.len(), |k: int| Sets::empty());
    assert(chained(g, query, done[k], events, lays));
    assert(events.last() == x);
}

/// The `map` of one assignment of branch `j` takes each row's chain on: a link for a row of
/// that branch, and no change to the event of any other.
pub(super) proof fn lemma_moving_step(
    g: Ground,
    query: Text,
    cols: Layout,
    of: Seq<Moves>,
    lay: Layout,
    done: Seq<Sets>,
    j: int,
    name: Text,
    number: bool,
    says: flow::Says,
    a: Record,
    b: Record,
    new: Record,
    held: Value,
)
    requires
        moving(query, cols, of, lay, done)(g, a, b),
        done.len() == of.len(),
        0 <= j < of.len(),
        can_set(lay, name),
        forall|c: Text| #[trigger]
            value_at(new, c) == if c == column_of(name) {
                held
            } else {
                value_at(b, c)
            },
        ({
            let x = event_of(g, query, lay, b);
            held == if value_at(b, "$case"@) == Value::Int(j) {
                or_else(says(of_event(g, query, lay, x)), x(name))
            } else {
                x(name)
            }
        }),
        settled(held),
        one_string(held),
        number ==> numeral(held) || held is Missing,
    ensures
        moving(
            query,
            cols,
            of,
            sets_in(lay, seq![(name, number)]),
            done.update(j, done[j].push((name, says))),
        )(g, a, new),
{
    let k = first_move(of, asked(g, query, cols, a), 0);
    let x = event_of(g, query, cols, a);
    let was = event_of(g, query, lay, b);
    let one = seq![(name, number)];
    let after = sets_in(lay, one);
    let taken = k == j;
    lemma_case_column();
    lemma_columns_apart(name, name);
    assert(column_of(name) != "$case"@);
    assert(sets(b, new, one, seq![held])) by {
        assert(columns_of(one) =~= seq![column_of(name)]);
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c) == {
            let i = last_of(columns_of(one), c);
            if i >= 0 {
                seq![held][i]
            } else {
                value_at(b, c)
            }
        } by {
            lemma_last(columns_of(one), c);
        }
    }
    lemma_set_row(g, query, lay, name, number, says, b, new, held, taken);
    let now = event_of(g, query, after, new);
    let (events, lays) = choose|events: Seq<Event>, lays: Seq<Layout>|
        {
            &&& #[trigger] chained(g, query, done[k], events, lays)
            &&& events[0] == x
            &&& alike(events.last(), was)
        };
    let more = done.update(j, done[j].push((name, says)));
    if taken {
        lemma_link_alike(g, query, (name, says), lay, was, events.last(), now);
        lemma_chained_more(g, query, done[k], events, lays, (name, says), lay, now);
        let (then, under) = (events.push(now), lays.push(lay));
        assert(chained(g, query, more[k], then, under));
        assert(then[0] == x);
        assert(then.last() == now);
    } else {
        assert(more[k] == done[k]);
        assert(alike(events.last(), now)) by {
            assert forall|n: Text| n.len() > 0 implies #[trigger] events.last()(n) == now(n) by {
                assert(events.last()(n) == was(n));
                assert(was(n) == now(n));
            }
        }
        assert(chained(g, query, more[k], events, lays));
    }
}

/// A link from an event is one from each event alike.
proof fn lemma_link_alike(
    g: Ground,
    query: Text,
    one: (Text, flow::Says),
    lay: Layout,
    x: Event,
    other: Event,
    y: Event,
)
    requires
        linked(g, query, one, lay, x, y),
        alike(other, x),
    ensures
        linked(g, query, one, lay, other, y),
{
    reveal(linked);
    let z = choose|z: Event|
        {
            &&& #[trigger] genuine(g, query, lay, z)
            &&& alike(x, z)
            &&& alike(rows::assigned(z, one.0, (one.1)(of_event(g, query, lay, z))), y)
        };
    assert(alike(other, z)) by {
        assert forall|n: Text| n.len() > 0 implies #[trigger] other(n) == z(n) by {
            assert(other(n) == x(n));
            assert(x(n) == z(n));
        }
    }
}

/// A row whose chain has all the assignments of its branch is what [`moved_to`] makes of the
/// event it came from: what [`lemma_moved_flows`] asks of the rows.
pub(super) proof fn lemma_moving_done(
    g: Ground,
    query: Text,
    cols: Layout,
    of: Seq<Moves>,
    lay: Layout,
    a: Record,
    b: Record,
)
    requires
        moving(query, cols, of, lay, of.map_values(|one: Moves| one.to))(g, a, b),
    ensures
        changes(
            g,
            moved_to(query, cols, of),
            event_of(g, query, cols, a),
            event_of(g, query, lay, b),
        ),
{
    let x = event_of(g, query, cols, a);
    let y = event_of(g, query, lay, b);
    let k = first_move(of, asked(g, query, cols, a), 0);
    let done = of.map_values(|one: Moves| one.to);
    let (events, lays) = choose|events: Seq<Event>, lays: Seq<Layout>|
        {
            &&& #[trigger] chained(g, query, done[k], events, lays)
            &&& events[0] == x
            &&& alike(events.last(), y)
        };
    lemma_genuine(g, query, cols, a);
    let made = events.last();
    assert(of_event(g, query, cols, x) == asked(g, query, cols, a));
    assert(chained(g, query, of[k].to, events, lays));
    assert(gets(g, query, cols, of, x, seq![made]));
    assert(moved_to(query, cols, of)(g, x, made));
}

} // verus!
