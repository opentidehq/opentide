//! A filter that is made into two keeps the same rows: those of which every test is
//! true, whichever of the two asks it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, preds, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{Plan, Predicate};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Part, parts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::quiet::{
    comes_apart, lemma_quiet_parts, quiet, reads_alike, theorem_quiet,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, kept, lemma_all_tells, lemma_filter_tells, lemma_kept_twice, tells,
};

verus! {

/// Whether a predicate asks all of these: the one there is, or `all` of them.
pub open spec fn asks(p: Predicate, all: Seq<Predicate>) -> bool {
    (all.len() == 1 && p == all[0]) || p == Predicate::All(all)
}

/// Whether two predicates share out the tests of a third, so that each is in one of
/// them.
pub open spec fn shares(whole: Predicate, one: Predicate, other: Predicate) -> bool {
    exists|all: Seq<Predicate>, a: Seq<Predicate>, b: Seq<Predicate>|
        {
            &&& whole == Predicate::All(all)
            &&& #[trigger] asks(one, a)
            &&& #[trigger] asks(other, b)
            &&& #[trigger] same_tests(all, a, b)
        }
}

/// Whether the tests of the first are those of the other two.
pub open spec fn same_tests(all: Seq<Predicate>, a: Seq<Predicate>, b: Seq<Predicate>) -> bool {
    forall|p: Predicate| #[trigger] all.contains(p) <==> a.contains(p) || b.contains(p)
}

/// Whether a plan is another one of which some filters are made into two.
pub open spec fn parted(p: Plan, q: Plan) -> bool
    decreases p,
{
    match p {
        Plan::Filter { input, condition } => q matches Plan::Filter { input: j, condition: d } && {
            ||| d == condition && parted(*input, *j)
            ||| *j matches Plan::Filter { input: k, condition: e } && parted(*input, *k) && shares(
                condition,
                e,
                d,
            )
        },
        _ => q == p,
    }
}

/// Whether a predicate is true of a row.
spec fn is_true(w: World, p: Predicate, at: Scope) -> spec_fn(Record) -> bool {
    |row: Record| pred(w, p, Scope { row, ..at }) == Ok::<Truth, Stop>(Truth::True)
}

/// A quiet predicate tells whether it is true, wherever it stands.
proof fn lemma_quiet_tells(w: World, p: Predicate, at: Scope)
    requires
        admits(w.module, w.env),
        quiet(Part::Predicate(p)),
    ensures
        tells(w, p, at, pred(w, p, at) == Ok::<Truth, Stop>(Truth::True)),
{
    reveal(tells);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(t)
        && (t is True <==> pred(w, p, at) == Ok::<Truth, Stop>(Truth::True))) by {
        theorem_quiet(w, p, here, at);
    }
}

} // verus!
