//! Branches of filters and then assignments, one event at a time, whatever the assignments
//! read.
//!
//! The usual form (the module above) asks every value of the event as it came to the
//! statement. Here each value is asked of the event as the assignments before it left it
//! ([`set_all`]), so that it may read a field that the branch has set, and a field may be
//! assigned twice. What the stages of such a branch may make of one event is then that
//! event, or none where a filter refuses it ([`lemma_moves`]); and the statement gives each
//! event what the first branch whose filters hold makes of it ([`lemma_through`]), in its
//! place ([`lemma_statement`]).
//!
//! What is left of the general form, for the lowering itself:
//!
//! 1. The plan. One filter keeps the events that some branch takes, one `map` sets `$case`
//!    to the number of the first branch whose filters hold, and then each assignment of each
//!    branch is a `map` of its own, `name := coalesce(value, name)` where `$case` is the
//!    branch and `name` elsewhere. Such a chain reads its input once, so it needs no union.
//!    A union of one plan for each branch would read it once for each, and two readings of
//!    a plan that may choose among its rows (the first of equal keys) need not choose the
//!    same.
//! 2. That the rows of that chain are those of [`set_all`] for the branch in `$case`
//!    (`flow/turns.rs` turns rows through `map`s).
//! 3. Branches where a filter follows an assignment: the second way of `branch.rs`, with
//!    `$row<depth>` and an anti join.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::{assigns, behind, each_by, is_row};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// What a branch assigns, in the order it does.
pub(super) type Sets = Seq<(Text, flow::Says)>;

/// A branch of filters and then assignments: what its filters ask of an event, and what it
/// then assigns.
pub(super) ghost struct Moves {
    pub test: Test,
    pub to: Sets,
}

/// The event behind some assignments, each value asked of the event as the ones before it
/// left it, and the columns that the event is a row of.
pub(super) open spec fn set_all(g: Ground, query: Text, cols: Layout, e: Event, to: Sets) -> (
    Layout,
    Event,
)
    decreases to.len(),
{
    if to.len() == 0 {
        (cols, e)
    } else {
        let (had, x) = set_all(g, query, cols, e, to.drop_last());
        set_next(g, query, had, x, to.last().0, (to.last().1)(of_event(g, query, had, x)))
    }
}

/// The same of one assignment: "f is unchanged" where the value is none.
pub(super) open spec fn set_next(
    g: Ground,
    query: Text,
    had: Layout,
    x: Event,
    name: Text,
    v: Value,
) -> (Layout, Event) {
    if v is Missing {
        (had, x)
    } else {
        let after = sets_in(had, seq![(name, false)]);
        (after, event_of(g, query, after, with(row_of(x), column_of(name), v)))
    }
}

/// Whether every value of some assignments is none or one that a field may hold.
pub(super) open spec fn fits_all(g: Ground, query: Text, cols: Layout, e: Event, to: Sets) -> bool
    decreases to.len(),
{
    to.len() > 0 ==> {
        let (had, x) = set_all(g, query, cols, e, to.drop_last());
        let v = (to.last().1)(of_event(g, query, had, x));
        &&& fits_all(g, query, cols, e, to.drop_last())
        &&& (v is Missing || (settled(v) && one_string(v)))
    }
}

/// Fewer assignments of values that fit fit too.
proof fn lemma_fewer_fit(g: Ground, query: Text, cols: Layout, e: Event, to: Sets, n: int)
    requires
        fits_all(g, query, cols, e, to),
        0 <= n <= to.len(),
    ensures
        fits_all(g, query, cols, e, to.take(n)),
    decreases to.len(),
{
    if n == to.len() {
        assert(to.take(n) =~= to);
    } else {
        assert(to.drop_last().take(n) =~= to.take(n));
        lemma_fewer_fit(g, query, cols, e, to.drop_last(), n);
    }
}

/// The event behind assignments is that of a row, under the columns they leave.
proof fn lemma_set_genuine(g: Ground, query: Text, cols: Layout, e: Event, to: Sets)
    requires
        genuine(g, query, cols, e),
        forall|i: int| 0 <= i < to.len() ==> can_set(cols, (#[trigger] to[i]).0),
        fits_all(g, query, cols, e, to),
    ensures
        genuine(g, query, set_all(g, query, cols, e, to).0, set_all(g, query, cols, e, to).1),
        set_all(g, query, cols, e, to).0.lists == cols.lists,
    decreases to.len(),
{
    if to.len() > 0 {
        let less = to.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies can_set(cols, (#[trigger] less[i]).0) by {
            assert(less[i] == to[i]);
        }
        lemma_set_genuine(g, query, cols, e, less);
        let (had, x) = set_all(g, query, cols, e, less);
        let name = to.last().0;
        let v = (to.last().1)(of_event(g, query, had, x));
        assert(to[to.len() - 1] == to.last());
        if !(v is Missing) {
            assert(can_set(had, name));
            let (after, made) = lemma_row_one(g, query, had, x, name, v);
            assert((after, made) == set_next(g, query, had, x, name, v));
        }
    }
}

/// The stages that assignments are.
pub(super) open spec fn set_stages(to: Sets) -> Seq<Stage> {
    to.map_values(|one: (Text, flow::Says)| each_by(assigns(one.0, one.1)))
}

/// One more assignment after stages that may give the event of the ones before it.
proof fn lemma_one_more(g: Ground, query: Text, cols: Layout, e: Event, to: Sets, was: May)
    requires
        to.len() > 0,
        genuine(g, query, cols, e),
        forall|i: int| 0 <= i < to.len() ==> can_set(cols, (#[trigger] to[i]).0),
        fits_all(g, query, cols, e, to),
        was(g, seq![set_all(g, query, cols, e, to.drop_last()).1]),
    ensures
        behind(was, each_by(assigns(to.last().0, to.last().1)))(
            g,
            seq![set_all(g, query, cols, e, to).1],
        ),
{
    let less = to.drop_last();
    let (name, value) = to.last();
    let stage = each_by(assigns(name, value));
    assert(to[to.len() - 1] == to.last());
    assert forall|i: int| 0 <= i < less.len() implies can_set(cols, (#[trigger] less[i]).0) by {
        assert(less[i] == to[i]);
    }
    lemma_fewer_fit(g, query, cols, e, to, to.len() - 1);
    assert(to.take(to.len() - 1) =~= less);
    lemma_set_genuine(g, query, cols, e, less);
    let (had, x) = set_all(g, query, cols, e, less);
    let asked_here = of_event(g, query, had, x);
    let v = value(asked_here);
    let y = rows::assigned(x, name, v);
    let z = set_all(g, query, cols, e, to).1;
    assert(alike(y, z)) by {
        if !(v is Missing) {
            assert(can_set(had, name));
            let (after, made) = lemma_row_one(g, query, had, x, name, v);
            assert(made == z);
            assert forall|n: Text| n.len() > 0 implies #[trigger] y(n) == z(n) by {
                assert(made(n) == if n == name {
                    v
                } else {
                    x(n)
                });
            }
        }
    }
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

/// What filters and then assignments may make of one event: the event behind the
/// assignments, or none where a filter refuses it.
pub(super) proof fn lemma_moves(
    g: Ground,
    query: Text,
    cols: Layout,
    tests: Seq<Stage>,
    one: Moves,
    good: spec_fn(Ground) -> bool,
    e: Event,
)
    requires
        gives_for(query, cols, tests, one.test, unchanged(), good),
        genuine(g, query, cols, e),
        good(g),
        forall|i: int| 0 <= i < one.to.len() ==> can_set(cols, (#[trigger] one.to[i]).0),
        fits_all(g, query, cols, e, one.to),
    ensures
        ({
            let may = one_after_another(starts(g, seq![e]), tests + set_stages(one.to));
            let q = of_event(g, query, cols, e);
            &&& (one.test)(q) ==> may(g, seq![set_all(g, query, cols, e, one.to).1])
            &&& !(one.test)(q) ==> may(g, Seq::<Event>::empty())
        }),
    decreases one.to.len(),
{
    let q = of_event(g, query, cols, e);
    let to = one.to;
    let stages = tests + set_stages(to);
    if to.len() == 0 {
        assert(stages =~= tests);
        assert(unchanged()(q, e) == e);
    } else {
        let less = to.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies can_set(cols, (#[trigger] less[i]).0) by {
            assert(less[i] == to[i]);
        }
        lemma_fewer_fit(g, query, cols, e, to, to.len() - 1);
        assert(to.take(to.len() - 1) =~= less);
        lemma_moves(g, query, cols, tests, Moves { test: one.test, to: less }, good, e);
        let (name, value) = to.last();
        let was_stages = tests + set_stages(less);
        assert(stages.drop_last() =~= was_stages);
        assert(stages.last() == each_by(assigns(name, value)));
        let was = one_after_another(starts(g, seq![e]), was_stages);
        assert(one_after_another(starts(g, seq![e]), stages) == behind(was, stages.last()));
        if (one.test)(q) {
            lemma_one_more(g, query, cols, e, to, was);
        } else {
            lemma_none_more(g, name, value, was);
        }
    }
}

/// The stages of such a branch, read one after another, are read as its filters and its
/// assignments say: what [`lemma_through`] asks of each branch.
pub(super) proof fn lemma_read(
    g: Ground,
    query: Text,
    cols: Layout,
    tests: Seq<Stage>,
    one: Moves,
    good: spec_fn(Ground) -> bool,
    e: Event,
)
    requires
        gives_for(query, cols, tests, one.test, unchanged(), good),
        genuine(g, query, cols, e),
        good(g),
        forall|i: int| 0 <= i < one.to.len() ==> can_set(cols, (#[trigger] one.to[i]).0),
        fits_all(g, query, cols, e, one.to),
    ensures
        moves_as(g, query, cols, piped(tests + set_stages(one.to)), one, e),
{
    lemma_moves(g, query, cols, tests, one, good, e);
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

/// What the statement gives for one event: what the first branch whose filters hold makes
/// of it, or nothing.
pub(super) open spec fn case_gives(
    g: Ground,
    query: Text,
    cols: Layout,
    of: Seq<Moves>,
    e: Event,
) -> Events {
    let k = first_move(of, of_event(g, query, cols, e), 0);
    if k < of.len() {
        seq![set_all(g, query, cols, e, of[k].to).1]
    } else {
        Seq::empty()
    }
}

/// What a proof needs of each branch: its stages may give for an event what its filters and
/// its assignments say.
pub(super) open spec fn moves_as(
    g: Ground,
    query: Text,
    cols: Layout,
    read: Stage,
    one: Moves,
    e: Event,
) -> bool {
    let q = of_event(g, query, cols, e);
    &&& (one.test)(q) ==> read(g, seq![e], seq![set_all(g, query, cols, e, one.to).1])
    &&& !(one.test)(q) ==> read(g, seq![e], Seq::<Event>::empty())
}

/// An event goes through the branches as [`case_gives`] says.
pub(super) proof fn lemma_through(
    g: Ground,
    query: Text,
    cols: Layout,
    read: Seq<Stage>,
    of: Seq<Moves>,
    e: Event,
)
    requires
        read.len() == of.len(),
        forall|k: int| 0 <= k < of.len() ==> moves_as(g, query, cols, #[trigger] read[k], of[k], e),
    ensures
        through(
            g,
            Seq::new(read.len(), |k: int| always()),
            read,
            true,
            e,
            case_gives(g, query, cols, of, e),
        ),
{
    let q = of_event(g, query, cols, e);
    let guards = Seq::new(read.len(), |k: int| always());
    let out = case_gives(g, query, cols, of, e);
    let k = first_move(of, q, 0);
    lemma_first_move(of, q, 0);
    assert forall|j: int| 0 <= j < k implies crate::cql::stages::read::branches::passes_by(
        g,
        guards[j],
        #[trigger] read[j],
        true,
        e,
    ) by {
        assert(moves_as(g, query, cols, read[j], of[j], e));
        assert(!(of[j].test)(q));
    }
    if k < of.len() {
        assert(moves_as(g, query, cols, read[k], of[k], e));
        assert(guards[k](g, e));
        assert(crate::cql::stages::read::branches::takes_branch(g, guards, read, true, e, k, out));
    }
}

/// Events, each given what [`case_gives`] says and left in its place, are what the
/// statement may make of them.
pub(super) proof fn lemma_statement(
    g: Ground,
    query: Text,
    cols: Layout,
    read: Seq<Stage>,
    of: Seq<Moves>,
    was: May,
    before: Events,
    after: Events,
)
    requires
        read.len() == of.len(),
        was(g, before),
        forall|i: int| 0 <= i < before.len() ==> genuine(g, query, cols, #[trigger] before[i]),
        forall|i: int, k: int|
            0 <= i < before.len() && 0 <= k < of.len() ==> moves_as(
                g,
                query,
                cols,
                #[trigger] read[k],
                of[k],
                #[trigger] before[i],
            ),
        all_alike(before.map_values(|e: Event| case_gives(g, query, cols, of, e)).flatten(), after),
    ensures
        behind(was, branched(query, cols, Seq::new(read.len(), |k: int| always()), read, true))(
            g,
            after,
        ),
{
    let outs = before.map_values(|e: Event| case_gives(g, query, cols, of, e));
    let statement = branched(query, cols, Seq::new(read.len(), |k: int| always()), read, true);
    let made = outs.flatten();
    assert forall|i: int| 0 <= i < before.len() implies through(
        g,
        Seq::new(read.len(), |k: int| always()),
        read,
        true,
        before[i],
        #[trigger] outs[i],
    ) by {
        assert forall|k: int| 0 <= k < of.len() implies moves_as(
            g,
            query,
            cols,
            #[trigger] read[k],
            of[k],
            before[i],
        ) by {}
        lemma_through(g, query, cols, read, of, before[i]);
    }
    assert(statement(g, before, made));
    assert(was(g, before) && statement(g, before, made) && all_alike(made, after));
}

} // verus!
