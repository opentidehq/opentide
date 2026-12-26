//! What a plan gives that is the events of some indices with filters over them, one
//! after the other: those that pass each, in their order.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::source_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, reached, table, time_or_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::source;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Clock;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Plan, Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::kuery::reads_all;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed, lemma_dressed_plan, says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::{kept, lemma_filter_tells, lemma_kept_all, lemma_kept_twice, tells};

verus! {

/// What is asked of a row in a world.
pub(super) type Asks = spec_fn(World, Record) -> bool;

/// The events of some indices that a run sees, in their order.
pub(super) open(super) spec fn events_of(w: World, names: Seq<Text>) -> Table {
    source(
        w.run.events,
        names,
        Clock::Time,
        time_or_missing(w.run.start),
        time_or_missing(w.run.end),
        w.run.edges,
    )
}

/// Whether a plan gives the events of some indices that are so, in every run, in their
/// order, and stops in none.
pub(super) open(super) spec fn finds(p: means::Plan, names: Seq<Text>, holds: Asks) -> bool {
    forall|w: World, at: Scope|
        admits(w.module, w.env) ==> #[trigger] table(w, p, at) == Ok::<Table, Stop>(
            kept(events_of(w, names), |row: Record| holds(w, row)),
        )
}

/// The same of a plan of a draft.
pub(super) open(super) spec fn drafts(of: Plan, names: Seq<Text>, holds: Asks) -> bool {
    forall|p: means::Plan| #[trigger] says_plan(of.formal(), p) ==> finds(p, names, holds)
}

/// Whether a predicate of a draft is true of a row exactly when it is so.
pub(super) open(super) spec fn passes(of: Predicate, holds: Asks) -> bool {
    forall|p: means::Predicate, w: World, at: Scope|
        #![trigger says(of.formal(), p), tells(w, p, at, holds(w, at.row))]
        says(of.formal(), p) && admits(w.module, w.env) ==> tells(w, p, at, holds(w, at.row))
}

/// What asks for nothing.
pub(super) open(super) spec fn every() -> Asks {
    |w: World, row: Record| true
}

/// To be so in both ways.
pub(super) open(super) spec fn both(a: Asks, b: Asks) -> Asks {
    |w: World, row: Record| a(w, row) && b(w, row)
}

/// A source gives them all.
pub(super) proof fn lemma_source(of: Plan, names: Seq<Text>)
    requires
        forall|p: means::Plan| #[trigger] says_plan(of.formal(), p) ==> reads_all(p, names),
    ensures
        drafts(of, names, every()),
{
    assert forall|p: means::Plan| #[trigger] says_plan(of.formal(), p) implies finds(
        p,
        names,
        every(),
    ) by {
        assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] table(
            w,
            p,
            at,
        ) == Ok::<Table, Stop>(kept(events_of(w, names), |row: Record| every()(w, row))) by {
            source_is(w, p, at);
            reveal(reached);
            lemma_kept_all(events_of(w, names), |row: Record| every()(w, row));
        }
    }
}

/// A filter gives those of its input that pass it.
pub(super) proof fn lemma_filter(r: Plan, of: Plan, meets: Predicate, names: Seq<Text>, a: Asks, b: Asks)
    requires
        drafts(of, names, a),
        passes(meets, b),
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(of.formal(), *input) && says(meets.formal(), condition)),
    ensures
        drafts(r, names, both(a, b)),
{
    assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies finds(
        p,
        names,
        both(a, b),
    ) by {
        let input = *p->Filter_input;
        let condition = p->Filter_condition;
        assert(finds(input, names, a));
        assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] table(
            w,
            p,
            at,
        ) == Ok::<Table, Stop>(kept(events_of(w, names), |row: Record| both(a, b)(w, row))) by {
            let (first, then) = (|row: Record| a(w, row), |row: Record| b(w, row));
            assert forall|here: Scope| #[trigger] tells(w, condition, here, then(here.row)) by {
                assert(says(meets.formal(), condition));
                assert(tells(w, condition, here, b(w, here.row)));
            }
            lemma_filter_tells(w, p, at, then);
            assert(table(w, input, at.part(0)) == Ok::<Table, Stop>(
                kept(events_of(w, names), first),
            ));
            lemma_kept_twice(events_of(w, names), first, then);
            assert(kept(events_of(w, names), |row: Record| first(row) && then(row)) =~= kept(
                events_of(w, names),
                |row: Record| both(a, b)(w, row),
            )) by {
                lemma_alike(
                    events_of(w, names),
                    |row: Record| first(row) && then(row),
                    |row: Record| both(a, b)(w, row),
                );
            }
        }
    }
}

/// What is so in one way exactly when it is in another keeps the same rows.
pub(super) proof fn lemma_alike(rows: Table, a: spec_fn(Record) -> bool, b: spec_fn(Record) -> bool)
    requires
        forall|row: Record| #[trigger] a(row) == b(row),
    ensures
        kept(rows, a) == kept(rows, b),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_alike(rows.drop_last(), a, b);
        assert(a(rows.last().row) == b(rows.last().row));
    }
}

/// The same said otherwise.
pub(super) proof fn lemma_same(of: Plan, names: Seq<Text>, a: Asks, b: Asks)
    requires
        drafts(of, names, a),
        forall|w: World, row: Record| admits(w.module, w.env) ==> #[trigger] a(w, row) == b(w, row),
    ensures
        drafts(of, names, b),
{
    assert forall|p: means::Plan| #[trigger] says_plan(of.formal(), p) implies finds(
        p,
        names,
        b,
    ) by {
        assert(finds(p, names, a));
        assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] table(
            w,
            p,
            at,
        ) == Ok::<Table, Stop>(kept(events_of(w, names), |row: Record| b(w, row))) by {
            lemma_alike(
                events_of(w, names),
                |row: Record| a(w, row),
                |row: Record| b(w, row),
            );
        }
    }
}

/// A place changes nothing of what a plan gives.
pub(super) proof fn lemma_placed(r: formal::Json, of: Plan, names: Seq<Text>, holds: Asks)
    requires
        drafts(of, names, holds),
        dressed(r, of.formal()),
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r, p) ==> finds(p, names, holds),
{
    assert forall|p: means::Plan| #[trigger] says_plan(r, p) implies finds(p, names, holds) by {
        lemma_dressed_plan(r, of.formal(), p);
    }
}

/// Nor of what a predicate is true of.
pub(super) proof fn lemma_placed_test(r: Predicate, of: Predicate, holds: Asks)
    requires
        passes(of, holds),
        dressed(r.formal(), of.formal()),
    ensures
        passes(r, holds),
{
    assert forall|p: means::Predicate, w: World, at: Scope|
        #![trigger says(r.formal(), p), tells(w, p, at, holds(w, at.row))]
        says(r.formal(), p) && admits(w.module, w.env) implies tells(
        w,
        p,
        at,
        holds(w, at.row),
    ) by {
        lemma_dressed(r.formal(), of.formal(), p);
    }
}

} // verus!
