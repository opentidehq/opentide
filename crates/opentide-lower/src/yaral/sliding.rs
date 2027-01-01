//! The window of a pivot event: the test that holds the time of another event to it.
//!
//! What is proved ([`slides`]): the test is true of the times that `in_reach` has, from the
//! pivot's time for `after` and up to it for `before`, both with the pivot's time itself, and with
//! the far end by what is open (`window_edges`). Those are the times that
//! `stages::groups::anchored_at` has in the window of the pivot ([`lemma_reach`]).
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
        sign is Ge || sign is Gt || sign is Le || sign is Lt,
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
pub(super) fn on_side(time: &Term, op: Op, bound: &Term, at: ByteSpan) -> Predicate {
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

/// Whether a time is between two others, each of which it may be or not.
#[verus_spec(r =>
    ensures
        between(r, *time, *low, *high, ends),
)]
fn bounds(time: &Term, low: &Term, high: &Term, ends: (bool, bool), at: ByteSpan) -> Predicate {
    let from = if ends.0 {
        proof_with!(Ghost(Sign::Ge));
        on_side(time, Op::Ge, low, at)
    } else {
        proof_with!(Ghost(Sign::Gt));
        on_side(time, Op::Gt, low, at)
    };
    let to = if ends.1 {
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
            implies true_when(w, r, s, is_between(t, a, b, ends)) by {
            let hold = seq![a < t || (ends.0 && t == a), t < b || (ends.1 && t == b)];
            assert(true_when(w, of[0], s, hold[0]));
            assert(true_when(w, of[1], s, hold[1]));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                s,
                is_between(t, a, b, ends),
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
    let one = bounds(time, &low, &high, (true, true), at);
    let other = bounds(time, &low, &high, (after, !after), at);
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
            assert(true_when(w, a, s, is_between(t, from, to, (true, true))));
            assert(true_when(w, b, s, is_between(t, from, to, (after, !after))));
            assert forall|q: means::Predicate| #[trigger] says(r.formal(), q) implies tells(
                w,
                q,
                s,
                in_reach(w.env, p, t, size, after, why.name()),
            ) by {
                lemma_dressed(r.formal(), first, q);
                lemma_open_tells(w, q->Open_0, s, is_between(t, from, to, (true, true)), is_between(t, from, to, (after, !after)));
            }
        }
    }
    r
}

verus! {

/// Whether a time is on that side of another.
pub(super) open spec fn beside(sign: Sign, t: int, b: int) -> bool {
    match sign {
        Sign::Ge => b <= t,
        Sign::Gt => b < t,
        Sign::Le => t <= b,
        _ => t < b,
    }
}

/// Whether a time is between two others, by whether it may be the first and the second.
pub(super) open spec fn is_between(t: int, a: int, b: int, ends: (bool, bool)) -> bool {
    (a < t || (ends.0 && t == a)) && (t < b || (ends.1 && t == b))
}

/// Whether a test is true of a time between two, by whether it may be the first and the second.
spec fn between(r: Predicate, time: Term, low: Term, high: Term, ends: (bool, bool)) -> bool {
    forall|w: World, s: Scope, t: int, a: int, b: int|
        #![trigger worth(w, time, s, Value::Time(t)), worth(w, low, s, Value::Time(a)), worth(w, high, s, Value::Time(b))]
        worth(w, time, s, Value::Time(t)) && worth(w, low, s, Value::Time(a)) && worth(
            w,
            high,
            s,
            Value::Time(b),
        ) ==> true_when(w, r, s, is_between(t, a, b, ends))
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

/// The times that the lowering holds to the window of a pivot's: with the pivot's time, and with
/// the end far from it where the first of what is open is taken.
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
    let far = !second(e, id);
    is_between(t, low, high, (after || far, !after || far))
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

/// The times in reach are those that the window of the pivot has.
pub(super) proof fn lemma_reach(e: Env, pivot: int, t: int, size: int, after: bool)
    requires
        0 < size,
    ensures
        in_reach(e, pivot, t, size, after, "yaral:window_edges"@) == meets(
            anchored_at(e, pivot, size, !after),
            t,
            t,
        ),
{
}

} // verus!
