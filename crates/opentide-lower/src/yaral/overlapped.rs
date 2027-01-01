//! The windows of `match` on detections. A detection lasts from the start of its own time window
//! to its end, and is in each hop window that this overlaps; whether that holds of the other
//! windows too, or it is there at its time, is open (`detection_windows`), and so is whether the
//! ends of its window are in it (`detection_edges`). One without a time window is at its time.
//!
//! What is proved: [`instant_of`] reads a time, its text, or its seconds and nanoseconds; and
//! [`beside_pivot`] is true where the detection's first to last instant meets the window of the
//! pivot as `stages::groups::anchored_at` draws it. The windows that [`overlapped`] makes are not.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{duration, time};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Sign;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::expr::lemma_placed_worth;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::data::time_in;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{anchored_at, meets, nanos};
use super::query::{Window, WindowKind};
#[cfg(verus_keep_ghost)]
use super::sliding::_VERUS_VERIFIED_on_side;
#[cfg(verus_keep_ghost)]
use super::sliding::{beside, far};
use super::sliding::{far_end, on_side};
use super::windows::epoch;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::cast::{as_a, moment};
use crate::form::Value as _;
use crate::form::{Constant, Duration, Fill, Limit, Op, Plan, Predicate, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed, lemma_dressed_term, plainly, says, says_term};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_all_tells, lemma_constant_worth, lemma_open_tells, second, tells, true_when, worth,
};
use crate::words::{Kind, OnEmpty, Truth};
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
use crate::worked::{Work, first_there, work};

/// The first instant of a detection, on its row.
const FROM: &str = "$from";
/// Its last instant.
const TO: &str = "$to";

/// A row for each window that a detection is in, with the window's start in `$ws` and, for a hop,
/// its end in `$we`. For a window of a pivot the row stays one, and has the detection's own first
/// and last instant there, for [`beside_pivot`].
// unproved(pending #5246): it claims nothing
#[verus_verify(external_body)]
pub(super) fn overlapped(plan: Plan, window: &Window, profile: &Profile, at: ByteSpan) -> Plan {
    let field = |name: &str| Term::field(name, None).at(at, &[]);
    let (start, end) = (
        instant("time_window.start_time", at),
        instant("time_window.end_time", at),
    );
    let both = Predicate::all(vec![
        Predicate::present(start.again()).at(at, &[]),
        Predicate::present(end.again()).at(at, &[]),
    ])
    .at(at, &[]);
    let lasts = if matches!(window.kind, WindowKind::Hop) {
        both
    } else {
        let no = Predicate::literal(Truth::False).at(at, &[]);
        Predicate::open(&profile.unknown("detection_windows"), both, no).at(at, &[])
    };
    let edges = profile.unknown("detection_edges");
    let nano = Duration(1);
    let first = Term::open(&edges, start.again(), far_end(&start, true, nano, at)).at(at, &[]);
    let last = Term::open(&edges, end.again(), far_end(&end, false, nano, at)).at(at, &[]);
    let or_time =
        |of: Term| Term::choose(vec![(lasts.again(), of)], Some(field("$time"))).at(at, &[]);
    let (first, last) = (or_time(first), or_time(last));
    let size = Duration::seconds(window.seconds);
    let origin = match window.kind {
        WindowKind::After(_) | WindowKind::Before(_) => {
            return plan
                .map(vec![("$ws".to_owned(), first), ("$we".to_owned(), last)])
                .at(at, &[]);
        }
        WindowKind::Tumbling if window.seconds > 0 && 86_400 % window.seconds == 0 => {
            Term::constant(Constant::Time(0)).at(at, &[])
        }
        WindowKind::Tumbling => epoch(&profile.unknown("tumbling_origin"), at),
        WindowKind::Hop => epoch(&profile.unknown("hop_origin"), at),
    };
    let step = || match window.kind {
        WindowKind::Hop => {
            let shown = Duration::seconds((window.seconds / 10).max(1));
            Limit::any(&profile.unknown("hop_step"), Some(shown))
        }
        _ => Limit::stated(size),
    };
    // Every start on the grid from the last before all windows that the detection meets, of which
    // those stay whose window it does.
    let param = |name: &str| Term::param(name).at(at, &[]);
    let before = far_end(&param("from"), false, size, at);
    let grid = Fill {
        keys: Vec::new(),
        axis: "$ws".to_owned(),
        from: Term::call("bin", vec![before])
            .with("width", step())
            .with("origin", origin)
            .at(at, &[]),
        to: far_end(&param("to"), true, Duration::seconds(1), at),
        step: step().json(),
        set: Vec::new(),
        on_empty: OnEmpty::Row,
    };
    let test = |one: Term, op: Op, other: Term| {
        Predicate::test(one, op, vec![other], Truth::False).at(at, &[])
    };
    let end = far_end(&field("$ws"), true, size, at);
    let meets = Predicate::all(vec![
        test(param("from"), Op::Le, param("to")),
        test(field("$ws"), Op::Le, param("to")),
        test(end.again(), Op::Gt, param("from")),
    ])
    .at(at, &[]);
    let mut starts = Plan::values(Vec::new(), Vec::new())
        .at(at, &[])
        .fill(grid)
        .at(at, &[])
        .filter(meets)
        .at(at, &[]);
    if matches!(window.kind, WindowKind::Hop) {
        starts = starts.map(vec![("$we".to_owned(), end)]).at(at, &[]);
    }
    let params = vec![
        ("from".to_owned(), field(FROM)),
        ("to".to_owned(), field(TO)),
    ];
    plan.map(vec![(FROM.to_owned(), first), (TO.to_owned(), last)])
        .at(at, &[])
        .apply(params, starts, false)
        .at(at, &[])
}

/// Whether a detection, whose first and last instant [`overlapped`] gave it, meets the window
/// before or after that of the pivot.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, p: int, a: int, b: int|
            #![trigger pivot_times(w, s, *pivot, p, *first, a, *last, b)]
            pivot_times(w, s, *pivot, p, *first, a, *last, b) && 0 < window.seconds
                && nanos(window.seconds as int) <= i64::MAX && why.name() == "yaral:window_edges"@
                && fits(far(p, nanos(window.seconds as int), window.kind is After)) ==> true_when(
                w,
                r,
                s,
                meets(
                    anchored_at(w.env, p, nanos(window.seconds as int), !(window.kind is After)),
                    a,
                    b,
                ),
            ),
)]
pub(super) fn beside_pivot(
    pivot: &Term,
    (first, last): (&Term, &Term),
    window: &Window,
    why: &Unknown,
    at: ByteSpan,
) -> Predicate {
    let after = matches!(window.kind, WindowKind::After(_));
    let end = far_end(pivot, after, Duration::seconds(window.seconds), at);
    let (low, high) = if after {
        (pivot.again(), end)
    } else {
        (end, pivot.again())
    };
    proof_with!(Ghost(Sign::Le));
    let ordered = on_side(first, Op::Le, last, at);
    // The pivot's own time is in its window; whether the other end is, is open.
    let (near, one, other) = if after {
        proof_with!(Ghost(Sign::Ge));
        let near = on_side(last, Op::Ge, &low, at);
        proof_with!(Ghost(Sign::Le));
        let one = on_side(first, Op::Le, &high, at);
        proof_with!(Ghost(Sign::Lt));
        let other = on_side(first, Op::Lt, &high, at);
        (near, one, other)
    } else {
        proof_with!(Ghost(Sign::Le));
        let near = on_side(first, Op::Le, &high, at);
        proof_with!(Ghost(Sign::Ge));
        let one = on_side(last, Op::Ge, &low, at);
        proof_with!(Ghost(Sign::Gt));
        let other = on_side(last, Op::Gt, &low, at);
        (near, one, other)
    };
    proof_decl! { let ghost (x, y) = (one, other); }
    let open = Predicate::open(why, one, other);
    proof_decl! { let ghost bare_open = open.formal(); }
    let far_side = open.at(at, &[]);
    let all = vec![ordered, near, far_side];
    proof_decl! { let ghost of = all@; }
    let bare = Predicate::all(all);
    proof_decl! { let ghost whole = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! {
        assert(of =~= seq![ordered, near, far_side]);
        let size = nanos(window.seconds as int);
        assert forall|w: World, s: Scope, p: int, a: int, b: int|
            #![trigger pivot_times(w, s, *pivot, p, *first, a, *last, b)]
            pivot_times(w, s, *pivot, p, *first, a, *last, b) && 0 < window.seconds
                && size <= i64::MAX && why.name() == "yaral:window_edges"@
                && fits(far(p, size, after)) implies true_when(
            w,
            r,
            s,
            meets(anchored_at(w.env, p, size, !after), a, b),
        ) by {
            let taken = !second(w.env, why.name());
            let (from, to) = if after { (p, p + size) } else { (p - size, p) };
            assert(worth(w, end, s, Value::Time(far(p, size, after))));
            assert(worth(w, low, s, Value::Time(from)) && worth(w, high, s, Value::Time(to)));
            let first_open = if after { a <= to } else { b >= from };
            let second_open = if after { a < to } else { b > from };
            assert(true_when(w, x, s, first_open));
            assert(true_when(w, y, s, second_open));
            assert forall|q: means::Predicate| #[trigger] says(far_side.formal(), q) implies tells(
                w,
                q,
                s,
                if taken { first_open } else { second_open },
            ) by {
                lemma_dressed(far_side.formal(), bare_open, q);
                lemma_open_tells(w, q->Open_0, s, first_open, second_open);
            }
            let hold = seq![a <= b, if after { b >= from } else { a <= to }, if taken { first_open } else { second_open }];
            assert(true_when(w, of[0], s, hold[0]));
            assert(true_when(w, of[1], s, hold[1]));
            assert(true_when(w, of[2], s, hold[2]));
            assert forall|q: means::Predicate| #[trigger] says(r.formal(), q) implies tells(
                w,
                q,
                s,
                meets(anchored_at(w.env, p, size, !after), a, b),
            ) by {
                lemma_dressed(r.formal(), whole, q);
                let ps = q->All_0;
                assert(says(of[0].formal(), ps[0]) && says(of[1].formal(), ps[1]) && says(of[2].formal(), ps[2]));
                lemma_all_tells(w, ps, s, hold);
                assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (hold[0] && hold[1] && hold[2]));
            }
        }
    }
    r
}

verus! {

/// What the time of a pivot and the first and last instant of a detection are worth.
pub(super) open spec fn pivot_times(
    w: World,
    s: Scope,
    pivot: Term,
    p: int,
    first: Term,
    a: int,
    last: Term,
    b: int,
) -> bool {
    worth(w, pivot, s, Value::Time(p)) && worth(w, first, s, Value::Time(a)) && worth(
        w,
        last,
        s,
        Value::Time(b),
    )
}

/// The instant that the three terms of a time have say: a time or the text of one as it is,
/// and else the seconds with the nanoseconds, if any; `None` where this says nothing.
pub(super) open spec fn said(v: Value, s: Value, n: Value) -> Option<int> {
    match time_in(v) {
        Some(t) => if time(t) == Value::Time(t) {
            Some(t)
        } else {
            None
        },
        None => if v is Missing || v is Map {
            match (s, n) {
                (Value::Int(sec), Value::Int(ns)) => if time(nanos(sec)) == Value::Time(nanos(sec))
                    && duration(ns) == Value::Duration(ns) && time(nanos(sec) + ns) == Value::Time(
                    nanos(sec) + ns,
                ) {
                    Some(nanos(sec) + ns)
                } else {
                    None
                },
                (Value::Int(sec), Value::Missing) => if time(nanos(sec)) == Value::Time(
                    nanos(sec),
                ) {
                    Some(nanos(sec))
                } else {
                    None
                },
                _ => None,
            }
        } else {
            None
        },
    }
}

/// What the three are worth.
pub(super) open spec fn three_worth(
    w: World,
    at: Scope,
    whole: Term,
    v: Value,
    seconds: Term,
    s: Value,
    nanos: Term,
    n: Value,
) -> bool {
    worth(w, whole, at, v) && worth(w, seconds, at, s) && worth(w, nanos, at, n)
}

} // verus!

/// A time of a detection's record: one value, or its seconds and nanoseconds.
// unproved(pending #5246): it claims nothing
#[verus_verify(external_body)]
fn instant(name: &str, at: ByteSpan) -> Term {
    let field = |name: &str| Term::field(name, None).at(at, &[]);
    let (seconds, nanos) = (format!("{name}.seconds"), format!("{name}.nanos"));
    instant_of(field(name), field(&seconds), field(&nanos), at)
}

/// A time that is one value, or else its seconds and nanoseconds. Nothing where it is neither.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value, s: Value, n: Value|
            #![trigger three_worth(w, at, whole, v, seconds, s, nanos, n)]
            three_worth(w, at, whole, v, seconds, s, nanos, n) && said(v, s, n) is Some ==> worth(
                w,
                r,
                at,
                Value::Time(said(v, s, n)->0),
            ),
        forall|w: World, at: Scope, v: Value, s: Value, n: Value|
            #![trigger three_worth(w, at, whole, v, seconds, s, nanos, n)]
            three_worth(w, at, whole, v, seconds, s, nanos, n) && (v is Missing || v is Map)
                && s is Missing ==> worth(w, r, at, Value::Missing),
)]
pub(super) fn instant_of(whole: Term, seconds: Term, nanos: Term, at: ByteSpan) -> Term {
    let bare_whole = as_a(whole, Kind::Time, None);
    proof_decl! { let ghost whole_of = bare_whole; }
    let read = bare_whole.at(at, &[]);
    let bare_nanos = as_a(nanos, Kind::Duration, Some(Duration(1)));
    proof_decl! { let ghost nanos_of = bare_nanos; }
    let read_nanos = bare_nanos.at(at, &[]);
    let zero = Term::constant(Constant::Duration(Duration(0)));
    proof_decl! { let ghost zero_of = zero.formal(); }
    let none = zero.at(at, &[]);
    let bare_counted = first_there(read_nanos, none);
    proof_decl! { let ghost counted_of = bare_counted; }
    let counted = bare_counted.at(at, &[]);
    let bare_moment = moment(seconds);
    proof_decl! { let ghost moment_of = bare_moment; }
    let since = bare_moment.at(at, &[]);
    let bare_parts = work(Work::Add, since, counted);
    proof_decl! { let ghost parts_made = bare_parts; }
    let parts = bare_parts.at(at, &[]);
    let bare = first_there(read, parts);
    proof_decl! { let ghost all_of = bare; }
    let r = bare.at(at, &[]);
    proof! {
        assert forall|w: World, sc: Scope, v: Value, s: Value, n: Value|
            #![trigger three_worth(w, sc, whole, v, seconds, s, nanos, n)]
            three_worth(w, sc, whole, v, seconds, s, nanos, n) implies {
                &&& said(v, s, n) is Some ==> worth(w, r, sc, Value::Time(said(v, s, n)->0))
                &&& (v is Missing || v is Map) && s is Missing ==> worth(w, r, sc, Value::Missing)
            } by {
            let a = as_kind(v, Kind::Time, None);
            let d = as_kind(n, Kind::Duration, Some(1int));
            let m = as_kind(s, Kind::Time, Some(1_000_000_000int));
            let z = Value::Duration(0);
            assert(worth(w, whole_of, sc, a));
            lemma_placed_worth(w, read, whole_of, sc, a);
            assert(worth(w, nanos_of, sc, d));
            lemma_placed_worth(w, read_nanos, nanos_of, sc, d);
            assert forall|x: means::Term| #[trigger] says_term(none.formal(), x) implies says_term(zero_of, x) by {
                lemma_dressed_term(none.formal(), zero_of, x);
            }
            lemma_constant_worth(w, Constant::Duration(Duration(0)), none, sc);
            assert(worth(w, none, sc, z));
            let c = if d is Missing { z } else { d };
            assert(two_worth(w, read_nanos, none, sc, d, z));
            lemma_placed_worth(w, counted, counted_of, sc, c);
            assert(worth(w, moment_of, sc, m));
            lemma_placed_worth(w, since, moment_of, sc, m);
            let sum = Work::Add.gives(m, c);
            assert(two_worth(w, since, counted, sc, m, c));
            lemma_placed_worth(w, parts, parts_made, sc, sum);
            let got = if a is Missing { sum } else { a };
            assert(two_worth(w, read, parts, sc, a, sum));
            lemma_placed_worth(w, r, all_of, sc, got);
            if said(v, s, n) is Some {
                assert(got == Value::Time(said(v, s, n)->0));
            }
            if (v is Missing || v is Map) && s is Missing {
                assert(got is Missing);
            }
        }
    }
    r
}
