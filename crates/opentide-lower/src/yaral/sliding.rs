//! The window of a pivot event: the test that holds the time of another event to it.
//!
//! What is proved ([`slides`]): the test is true of the times that `in_reach` has, from the
//! pivot's time for `after` and up to it for `before`, with the far end by what is open
//! (`window_edges`). For `after` those are the times that `stages::groups::anchored_at` has in
//! the window of the pivot, and for `before` they are where the first of the two is taken
//! ([`lemma_reach`]). Where the second is, the lowering has the start of a window `before` and
//! not its end, and the meaning the end, which is the pivot's time, and not the start
//! ([`lemma_reach_differs`]).
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Sign;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::compare::{lemma_compared_tells, made_as};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{anchored_at, meets, nanos};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Op, Predicate, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, lemma_dressed, lemma_dressed_term, opens, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_all_tells, lemma_constant_worth, lemma_known, lemma_moved_gives, lemma_open_tells,
    mover, moves, second, tells, true_when, worth,
};
use crate::words::Truth;

/// Whether the time of an event is on one side of a bound.
#[verus_spec(r =>
    with
        Ghost(sign): Ghost<Sign>,
    requires
        op == super::compare::op_of(sign, None),
        sign is Ge || sign is Le || sign is Lt,
    ensures
        forall|w: World, s: Scope, t: int, b: int|
            #![trigger worth(w, *time, s, Value::Time(t)), worth(w, *bound, s, Value::Time(b))]
            worth(w, *time, s, Value::Time(t)) && worth(w, *bound, s, Value::Time(b)) ==> true_when(
                w,
                r,
                s,
                beside(sign, t, b),
            ),
)]
fn on_side(time: &Term, op: Op, bound: &Term, at: ByteSpan) -> Predicate {
    let values = vec![bound.again()];
    proof_decl! { let ghost of = values@; }
    let bare = Predicate::test(time.again(), op, values, Truth::False);
    proof_decl! { let ghost first = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! {
        let made = seq![first, first, first];
        assert(each(of)->List_0 =~= each(seq![*bound])->List_0);
        assert(made_as(made, *time, *bound, sign, None, false));
        assert forall|w: World, s: Scope, t: int, b: int|
            #![trigger worth(w, *time, s, Value::Time(t)), worth(w, *bound, s, Value::Time(b))]
            worth(w, *time, s, Value::Time(t)) && worth(w, *bound, s, Value::Time(b)) implies true_when(
            w,
            r,
            s,
            beside(sign, t, b),
        ) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                s,
                beside(sign, t, b),
            ) by {
                lemma_dressed(r.formal(), first, p);
                lemma_compared_tells(
                    w,
                    made,
                    *time,
                    *bound,
                    sign,
                    None,
                    false,
                    p,
                    s,
                    Value::Time(t),
                    Value::Time(b),
                );
            }
        }
    }
    r
}

/// Whether a time is between two others, the first of which it may be.
#[verus_spec(r =>
    ensures
        between(r, *time, *low, *high, inclusive),
)]
fn bounds(time: &Term, low: &Term, high: &Term, inclusive: bool, at: ByteSpan) -> Predicate {
    proof_with!(Ghost(Sign::Ge));
    let from = on_side(time, Op::Ge, low, at);
    let to = if inclusive {
        proof_with!(Ghost(Sign::Le));
        on_side(time, Op::Le, high, at)
    } else {
        proof_with!(Ghost(Sign::Lt));
        on_side(time, Op::Lt, high, at)
    };
    let both = vec![from, to];
    proof_decl! { let ghost of = both@; }
    let bare = Predicate::all(both);
    proof_decl! { let ghost first = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! {
        assert(of =~= seq![from, to]);
        assert forall|w: World, s: Scope, t: int, a: int, b: int|
            #![trigger worth(w, *time, s, Value::Time(t)), worth(w, *low, s, Value::Time(a)), worth(w, *high, s, Value::Time(b))]
            worth(w, *time, s, Value::Time(t)) && worth(w, *low, s, Value::Time(a)) && worth(w, *high, s, Value::Time(b))
            implies true_when(w, r, s, a <= t && (t < b || (inclusive && t == b))) by {
            let hold = seq![a <= t, t < b || (inclusive && t == b)];
            assert(true_when(w, of[0], s, hold[0]));
            assert(true_when(w, of[1], s, hold[1]));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                s,
                a <= t && (t < b || (inclusive && t == b)),
            ) by {
                lemma_dressed(r.formal(), first, p);
                let ps = p->All_0;
                assert(says(of[0].formal(), ps[0]) && says(of[1].formal(), ps[1]));
                lemma_all_tells(w, ps, s, hold);
                assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (hold[0] && hold[1]));
            }
        }
    }
    r
}

/// A time so long after or before that of a term.
#[verus_spec(r =>
    ensures
        moved(r, *from, after, by.0 as int),
)]
pub(super) fn far_end(from: &Term, after: bool, by: Duration, at: ByteSpan) -> Term {
    let constant = Term::constant(Constant::Duration(by));
    proof_decl! { let ghost first = constant.formal(); }
    let width = constant.at(at, &[]);
    let args = vec![from.again(), width];
    proof_decl! { let ghost of = args@; }
    let bare = if after {
        Term::call("add", args)
    } else {
        Term::call("subtract", args)
    };
    proof_decl! { let ghost second = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! {
        assert forall|w: World, s: Scope, t: int| #[trigger] worth(w, *from, s, Value::Time(t))
            && fits(far(t, by.0 as int, after)) implies worth(
            w,
            r,
            s,
            Value::Time(far(t, by.0 as int, after)),
        ) by {
            assert forall|x: means::Term| #[trigger] says_term(width.formal(), x) implies says_term(first, x) by {
                lemma_dressed_term(width.formal(), first, x);
            }
            lemma_constant_worth(w, Constant::Duration(by), width, s);
            let v = Value::Time(far(t, by.0 as int, after));
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
                lemma_dressed_term(r.formal(), second, x);
                let (f, xs) = (x->Call_0, x->Call_1);
                lemma_known(if after { "add"@ } else { "subtract"@ }, each(of), f);
                reveal_strlit("add");
                reveal_strlit("subtract");
                reveal_strlit("type_of");
                assert(f == mover(after));
                assert(says_term(each(of)->List_0[0], xs[0]) && says_term(each(of)->List_0[1], xs[1]));
                assert(of[0].formal() == from.formal() && of[1] == width);
                lemma_moved_gives(w, after, xs, s, Value::Time(t), Value::Duration(by.0 as int));
                lemma_far(t, by.0 as int, after);
                assert(x == means::Term::Call(mover(after), xs, false));
            }
        }
    }
    r
}

/// Whether the time of an event is in the window before or after that of the pivot.
#[verus_spec(r =>
    ensures
        slid(r, *pivot, *time, seconds as int, after, why.name()),
)]
pub(super) fn slides(
    pivot: &Term,
    time: &Term,
    seconds: i64,
    after: bool,
    why: &Unknown,
    at: ByteSpan,
) -> Predicate {
    let end = far_end(pivot, after, Duration::seconds(seconds), at);
    let (low, high) = if after {
        (pivot.again(), end)
    } else {
        (end, pivot.again())
    };
    let one = bounds(time, &low, &high, true, at);
    let other = bounds(time, &low, &high, false, at);
    proof_decl! { let ghost (a, b) = (one, other); }
    let bare = Predicate::open(why, one, other);
    proof_decl! { let ghost first = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! {
        let size = nanos(seconds as int);
        assert forall|w: World, s: Scope, t: int, p: int|
            #![trigger worth(w, *time, s, Value::Time(t)), worth(w, *pivot, s, Value::Time(p))]
            0 < seconds && size <= i64::MAX && worth(w, *time, s, Value::Time(t))
                && worth(w, *pivot, s, Value::Time(p)) && fits(far(p, size, after)) implies true_when(
            w,
            r,
            s,
            in_reach(w.env, p, t, size, after, why.name()),
        ) by {
            let (from, to) = if after { (p, p + size) } else { (p - size, p) };
            assert(worth(w, end, s, Value::Time(far(p, size, after))));
            assert(worth(w, low, s, Value::Time(from)) && worth(w, high, s, Value::Time(to)));
            assert(true_when(w, a, s, from <= t && (t < to || t == to)));
            assert(true_when(w, b, s, from <= t && t < to));
            assert forall|q: means::Predicate| #[trigger] says(r.formal(), q) implies tells(
                w,
                q,
                s,
                in_reach(w.env, p, t, size, after, why.name()),
            ) by {
                lemma_dressed(r.formal(), first, q);
                lemma_open_tells(w, q->Open_0, s, from <= t && (t < to || t == to), from <= t && t < to);
            }
        }
    }
    r
}

verus! {

/// Whether a time is on that side of another.
spec fn beside(sign: Sign, t: int, b: int) -> bool {
    match sign {
        Sign::Ge => b <= t,
        Sign::Le => t <= b,
        _ => t < b,
    }
}

/// Whether a test is true of a time between two, by whether it may be the second.
spec fn between(r: Predicate, time: Term, low: Term, high: Term, inclusive: bool) -> bool {
    forall|w: World, s: Scope, t: int, a: int, b: int|
        #![trigger worth(w, time, s, Value::Time(t)), worth(w, low, s, Value::Time(a)), worth(w, high, s, Value::Time(b))]
        worth(w, time, s, Value::Time(t)) && worth(w, low, s, Value::Time(a)) && worth(
            w,
            high,
            s,
            Value::Time(b),
        ) ==> true_when(w, r, s, a <= t && (t < b || (inclusive && t == b)))
}

/// The time so long after another, or before it.
pub(super) open spec fn far(t: int, by: int, after: bool) -> int {
    if after {
        t + by
    } else {
        t - by
    }
}

/// A time and a length of time give that time.
proof fn lemma_far(t: int, by: int, after: bool)
    requires
        fits(far(t, by, after)),
    ensures
        moves(after, Value::Time(t), Value::Duration(by)) == Value::Time(far(t, by, after)),
{
    assert(1 * by == by && -1 * by == -by);
}

/// Whether a term is worth the time so long after that of another, or before it.
pub(super) open spec fn moved(r: Term, from: Term, after: bool, by: int) -> bool {
    forall|w: World, s: Scope, t: int| #[trigger]
        worth(w, from, s, Value::Time(t)) && fits(far(t, by, after)) ==> worth(
            w,
            r,
            s,
            Value::Time(far(t, by, after)),
        )
}

/// The times that the lowering holds to the window of a pivot's: with the end that is later
/// where the first of what is open is taken, and without it where the second is.
pub(super) open spec fn in_reach(
    e: Env,
    pivot: int,
    t: int,
    size: int,
    after: bool,
    id: Text,
) -> bool {
    let (low, high) = if after {
        (pivot, pivot + size)
    } else {
        (pivot - size, pivot)
    };
    low <= t && (t < high || (!second(e, id) && t == high))
}

/// Whether a test is true where the time of an event is in reach of a pivot's.
pub(super) open spec fn slid(
    r: Predicate,
    pivot: Term,
    time: Term,
    seconds: int,
    after: bool,
    id: Text,
) -> bool {
    forall|w: World, s: Scope, t: int, p: int|
        #![trigger worth(w, time, s, Value::Time(t)), worth(w, pivot, s, Value::Time(p))]
        0 < seconds && nanos(seconds) <= i64::MAX && worth(w, time, s, Value::Time(t)) && worth(
            w,
            pivot,
            s,
            Value::Time(p),
        ) && fits(far(p, nanos(seconds), after)) ==> true_when(
            w,
            r,
            s,
            in_reach(w.env, p, t, nanos(seconds), after, id),
        )
}

/// The times in reach are those that the window of the pivot has, but for `before` where the
/// second of what is open is taken.
pub(super) proof fn lemma_reach(e: Env, pivot: int, t: int, size: int, after: bool)
    requires
        0 < size,
        after || !second(e, "yaral:window_edges"@),
    ensures
        in_reach(e, pivot, t, size, after, "yaral:window_edges"@) == meets(
            anchored_at(e, pivot, size, !after),
            t,
            t,
        ),
{
}

/// There the two differ at the ends of the window, and nowhere else.
pub(super) proof fn lemma_reach_differs(e: Env, pivot: int, t: int, size: int)
    requires
        0 < size,
        second(e, "yaral:window_edges"@),
    ensures
        in_reach(e, pivot, t, size, false, "yaral:window_edges"@) != meets(
            anchored_at(e, pivot, size, true),
            t,
            t,
        ) <==> t == pivot || t == pivot - size,
{
}

} // verus!
