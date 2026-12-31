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
//! What is left of the general form, for the lowering itself:
//!
//! 1. The plan. `branch.rs` writes `$case` into a shared plan, reads that plan once for
//!    each branch and unites what the branches give. A proof of this needs that each
//!    reading gives the same rows, the rows of the union
//!    (`told::windowed::lemma_union_rows`), and that each order the union's rows may be
//!    read in is one of the events'. Another plan needs none of these, but is a change of
//!    the lowering that is not made: one filter keeps the events that some branch takes,
//!    one `map` sets `$case`, and then each assignment of each branch is a `map` of its
//!    own, `name := coalesce(value, name)` where `$case` is the branch and `name`
//!    elsewhere. `flow/turns.rs` turns rows through such a chain of `map`s.
//! 2. That the rows of the plan are [`gets`] of the events. For each row,
//!    [`lemma_set_own`] says that the `map` of `$case` leaves its event, [`lemma_set_row`]
//!    what each `map` of an assignment makes of it, and [`lemma_chained_more`] puts the
//!    link on the chain. What is missing is the relation between a row and the event it
//!    came from after `n` of those `map`s (its `$case`, and a chain of the assignments of
//!    that branch among the first `n`), and the induction over them.
//! 3. Branches where a filter follows an assignment: the second way of `branch.rs`, with
//!    `$row<depth>` and an anti join.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::sets::or_else;
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::{assigns, behind, each_by, is_row};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// What a branch assigns, in the order it does.
pub(super) type Sets = Seq<(Text, flow::Says)>;

/// A branch of filters and then assignments: the stages of its filters, what they ask of an
/// event, and what it then assigns.
pub(super) ghost struct Moves {
    pub tests: Seq<Stage>,
    pub test: Test,
    pub to: Sets,
}

/// One assignment from an event to the next: the event is a row of these columns, and the
/// next is the event with the field set to what the value says of that row.
#[verifier::opaque]
pub(super) open spec fn linked(
    g: Ground,
    query: Text,
    one: (Text, flow::Says),
    lay: Layout,
    x: Event,
    y: Event,
) -> bool {
    genuine(g, query, lay, x) && alike(
        rows::assigned(x, one.0, (one.1)(of_event(g, query, lay, x))),
        y,
    )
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
    ensures
        behind(was, each_by(assigns(one.0, one.1)))(g, seq![z]),
{
    reveal(linked);
    let (name, value) = one;
    let stage = each_by(assigns(name, value));
    let asked_here = of_event(g, query, lay, x);
    let y = rows::assigned(x, name, value(asked_here));
    let (given, made) = (seq![x], seq![y]);
    assert(stage(g, given, made)) by {
        assert forall|i: int| 0 <= i < given.len() implies assigns(name, value)(
            g,
            #[trigger] given[i],
            made[i],
        ) by {
            assert(is_row(g, asked_here, x));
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
        let less = Moves { tests: one.tests, test: one.test, to: to.drop_last() };
        let (fewer, under) = (events.drop_last(), lays.drop_last());
        lemma_chained_fewer(g, query, to, events, lays);
        assert(fewer[0] == e);
        lemma_kept(g, query, cols, less, good, fewer, under);
        lemma_last_stage(one);
        assert(to[n] == to.last());
        let was = one_after_another(starts(g, seq![e]), one.tests + set_stages(less.to));
        assert(fewer.last() == events[n]);
        assert(events.last() == events[n + 1]);
        lemma_one_more(g, query, to[n], lays[n], events[n], events.last(), was);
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
        let less = Moves { tests: one.tests, test: one.test, to: to.drop_last() };
        lemma_refused(g, query, cols, less, good, e);
        lemma_last_stage(one);
        let (name, value) = to.last();
        let was = one_after_another(starts(g, seq![e]), one.tests + set_stages(less.to));
        lemma_none_more(g, name, value, was);
    }
}

/// The first branch whose filters hold, from `k` on; the number of branches where none
/// does.
pub(super) open spec fn first_move(of: Seq<Moves>, q: Asked, k: int) -> int
    decreases of.len() - k,
{
    if 0 <= k < of.len() {
        if (of[k].test)(q) {
            k
        } else {
            first_move(of, q, k + 1)
        }
    } else {
        of.len() as int
    }
}

/// The first branch whose filters hold is one, and none before it holds.
proof fn lemma_first_move(of: Seq<Moves>, q: Asked, k: int)
    requires
        0 <= k <= of.len(),
    ensures
        k <= first_move(of, q, k) <= of.len(),
        first_move(of, q, k) < of.len() ==> (of[first_move(of, q, k)].test)(q),
        forall|j: int| k <= j < first_move(of, q, k) ==> !((#[trigger] of[j]).test)(q),
    decreases of.len() - k,
{
    if k < of.len() && !(of[k].test)(q) {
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
        genuine(g, query, cols, e),
        good(g),
        gets(g, query, cols, of, e, out),
    ensures
        through(
            g,
            Seq::new(of.len(), |k: int| always()),
            of.map_values(|one: Moves| read_as(one)),
            true,
            e,
            out,
        ),
{
    let q = of_event(g, query, cols, e);
    let guards = Seq::new(of.len(), |k: int| always());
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
        assert(!(of[j].test)(q));
        lemma_refused(g, query, cols, of[j], good, e);
    }
    if k < of.len() {
        let (events, lays) = choose|events: Seq<Event>, lays: Seq<Layout>|
            {
                &&& #[trigger] chained(g, query, of[k].to, events, lays)
                &&& events[0] == e
                &&& out == seq![events.last()]
            };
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
        behind(
            was,
            branched(
                query,
                cols,
                Seq::new(of.len(), |k: int| always()),
                of.map_values(|one: Moves| read_as(one)),
                true,
            ),
        )(g, after),
{
    let guards = Seq::new(of.len(), |k: int| always());
    let read = of.map_values(|one: Moves| read_as(one));
    let statement = branched(query, cols, guards, read, true);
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

} // verus!
