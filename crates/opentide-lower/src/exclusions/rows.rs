//! A filter that is made into two, in a plan that comes apart, keeps the same rows: those
//! of which every test is true, whichever of the two asks it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, reached, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{Plan, Predicate};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Part, parts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::quiet::{comes_apart, lemma_quiet_parts, quiet, theorem_quiet};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_filter_within, within};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, kept, lemma_all_tells, lemma_kept_twice, tells};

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
proof fn lemma_quiet_tells(w: World, p: Predicate, here: Scope, at: Scope)
    requires
        admits(w.module, w.env),
        quiet(Part::Predicate(p)),
        within(here, at),
    ensures
        tells(w, p, here, is_true(w, p, at)(here.row)),
{
    reveal(tells);
    let there = Scope { row: here.row, ..at };
    assert forall|one: Scope| #[trigger] alike(one, here) implies (pred(w, p, one) matches Ok(t)
        && (t is True <==> is_true(w, p, at)(here.row))) by {
        theorem_quiet(w, p, one, there);
    }
}

/// Whether every one of some predicates is true of a row.
spec fn all_true(w: World, all: Seq<Predicate>, at: Scope) -> spec_fn(Record) -> bool {
    |row: Record| forall|p: Predicate| #[trigger] all.contains(p) ==> is_true(w, p, at)(row)
}

/// What asks all of some quiet predicates tells whether all are true.
proof fn lemma_asks_tells(w: World, p: Predicate, all: Seq<Predicate>, here: Scope, at: Scope)
    requires
        admits(w.module, w.env),
        asks(p, all),
        forall|one: Predicate| #[trigger] all.contains(one) ==> quiet(Part::Predicate(one)),
        within(here, at),
    ensures
        tells(w, p, here, all_true(w, all, at)(here.row)),
{
    let hold = all.map_values(|one: Predicate| is_true(w, one, at)(here.row));
    assert forall|i: int| 0 <= i < all.len() implies tells(w, #[trigger] all[i], here, hold[i]) by {
        assert(all.contains(all[i]));
        lemma_quiet_tells(w, all[i], here, at);
    }
    lemma_all_tells(w, all, here, hold);
    let every = forall|i: int| 0 <= i < hold.len() ==> hold[i];
    assert(every == all_true(w, all, at)(here.row)) by {
        if every {
            assert forall|one: Predicate| #[trigger] all.contains(one) implies is_true(w, one, at)(
                here.row,
            ) by {
                let i = choose|i: int| 0 <= i < all.len() && all[i] == one;
                assert(hold[i]);
            }
        } else {
            let i = choose|i: int| 0 <= i < hold.len() && !hold[i];
            assert(all.contains(all[i]));
        }
    }
    if p != Predicate::All(all) {
        assert(all.contains(all[0]));
        assert(hold[0] == every) by {
            if hold[0] {
                assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {}
            }
        }
    }
}

/// A filter that asks all of some quiet predicates keeps the rows they are all true
/// of.
proof fn lemma_asks_filter(w: World, q: Plan, all: Seq<Predicate>, here: Scope, at: Scope)
    requires
        admits(w.module, w.env),
        q matches Plan::Filter { condition, .. } && asks(condition, all),
        forall|one: Predicate| #[trigger] all.contains(one) ==> quiet(Part::Predicate(one)),
        within(here, at),
    ensures
        q matches Plan::Filter { input, .. } && table(w, q, here) == match table(
            w,
            *input,
            here.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(kept(rows, all_true(w, all, at))),
        },
{
    if let Plan::Filter { condition, .. } = q {
        assert forall|one: Scope| within(one, here) implies #[trigger] tells(
            w,
            condition,
            one,
            all_true(w, all, at)(one.row),
        ) by {
            lemma_asks_tells(w, condition, all, one, at);
        }
        lemma_filter_within(w, q, here, all_true(w, all, at));
    }
}

/// The tests of a quiet `all` are quiet.
proof fn lemma_quiet_all(all: Seq<Predicate>)
    requires
        quiet(Part::Predicate(Predicate::All(all))),
    ensures
        forall|one: Predicate| #[trigger] all.contains(one) ==> quiet(Part::Predicate(one)),
{
    let of = Part::Predicate(Predicate::All(all));
    lemma_quiet_parts(of);
    assert forall|one: Predicate| #[trigger] all.contains(one) implies quiet(
        Part::Predicate(one),
    ) by {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == one;
        assert(parts(of)[i].0 == Part::Predicate(one));
    }
}

/// A filter that is made into two keeps the rows it kept.
proof fn lemma_two_filters(w: World, p: Plan, q: Plan, input: Plan, other: Plan, a: Scope, b: Scope)
    requires
        admits(w.module, w.env),
        within(a, b),
        p matches Plan::Filter { input: i, condition } && *i == input && quiet(
            Part::Predicate(condition),
        ) && (q matches Plan::Filter { input: j, condition: d } && (*j matches Plan::Filter {
            input: k,
            condition: e,
        } && *k == other && shares(condition, e, d))),
        table(w, input, a.part(0)) == table(w, other, b.part(0).part(0)),
    ensures
        table(w, p, a) == table(w, q, b),
{
    let (one, two, then) = (p->Filter_condition, q->Filter_condition, *q->Filter_input);
    let kept_first = then->Filter_condition;
    let (all, x, y) = choose|all: Seq<Predicate>, x: Seq<Predicate>, y: Seq<Predicate>|
        {
            &&& one == Predicate::All(all)
            &&& #[trigger] asks(kept_first, x)
            &&& #[trigger] asks(two, y)
            &&& #[trigger] same_tests(all, x, y)
        };
    lemma_quiet_all(all);
    assert(forall|t: Predicate| #[trigger] x.contains(t) ==> all.contains(t));
    assert(forall|t: Predicate| #[trigger] y.contains(t) ==> all.contains(t));
    lemma_asks_filter(w, p, all, a, b);
    lemma_asks_filter(w, then, x, b.part(0), b);
    lemma_asks_filter(w, q, y, b, b);
    if let Ok(rows) = table(w, input, a.part(0)) {
        let (first, second) = (all_true(w, x, b), all_true(w, y, b));
        lemma_kept_twice(rows, first, second);
        assert((|row: Record| first(row) && second(row)) =~= all_true(w, all, b)) by {
            assert forall|row: Record|
                (first(row) && second(row)) == #[trigger] all_true(w, all, b)(row) by {
                if first(row) && second(row) {
                    assert forall|t: Predicate| #[trigger] all.contains(t) implies is_true(w, t, b)(
                        row,
                    ) by {
                        assert(x.contains(t) || y.contains(t));
                    }
                }
                if all_true(w, all, b)(row) {
                    assert forall|t: Predicate| #[trigger] x.contains(t) implies is_true(w, t, b)(
                        row,
                    ) by {
                        assert(all.contains(t));
                    }
                    assert forall|t: Predicate| #[trigger] y.contains(t) implies is_true(w, t, b)(
                        row,
                    ) by {
                        assert(all.contains(t));
                    }
                }
            }
        }
    }
}

/// **A plan of which some filters are made into two gives the rows it gave**, in every
/// admitted world, when its filters can be taken apart.
pub proof fn theorem_parted(w: World, p: Plan, q: Plan, a: Scope, b: Scope)
    requires
        admits(w.module, w.env),
        comes_apart(p),
        parted(p, q),
        within(a, b),
    ensures
        table(w, p, a) == table(w, q, b),
    decreases p,
{
    match p {
        Plan::Filter { input, condition } => {
            if let Plan::Filter { input: j, condition: d } = q {
                if d == condition && parted(*input, *j) {
                    theorem_parted(w, *input, *j, a.part(0), b.part(0));
                    assert(asks(condition, seq![condition]));
                    assert forall|one: Predicate| #[trigger]
                        seq![condition].contains(one) implies quiet(Part::Predicate(one)) by {}
                    lemma_asks_filter(w, p, seq![condition], a, b);
                    lemma_asks_filter(w, q, seq![condition], b, b);
                } else if let Plan::Filter { input: k, .. } = *j {
                    theorem_parted(w, *input, *k, a.part(0), b.part(0).part(0));
                    lemma_two_filters(w, p, q, *input, *k, a, b);
                }
            }
        },
        Plan::Source { names, clock, window } => {
            reveal(table);
            reveal(reached);
            assert(q == p);
            assert(reached(w, names, clock, window, a.part(9)) == reached(
                w,
                names,
                clock,
                window,
                b.part(9),
            ));
        },
        Plan::Reference { .. } => {
            reveal(table);
            assert(table(w, p, a) == table(w, p, b));
        },
        _ => {},
    }
}

} // verus!
