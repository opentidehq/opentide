//! The windows of `match` on detections. A detection lasts from the start of its own time window
//! to its end, and is in each hop window that this overlaps; whether that holds of the other
//! windows too, or it is there at its time, is open (`detection_windows`), and so is whether the
//! ends of its window are in it (`detection_edges`). One without a time window is at its time.
//!
//! What is proved: [`instant_of`] reads a time, its text, or its seconds and nanoseconds;
//! [`overlapped`] gives a detection the first and last instant of the meaning ([`are_ends`]) and
//! keeps of a grid's windows those that they meet ([`applies_starts`]); and [`beside_pivot`] is
//! true where they meet the window of the pivot as `stages::groups::anchored_at` draws it. Which
//! starts the grid goes through is not proved.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{duration, time};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, value_at};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Sign;
use vstd::prelude::*;

use super::carried::column_term;
#[cfg(verus_keep_ghost)]
use super::columns::reads;
#[cfg(verus_keep_ghost)]
use super::expr::lemma_placed_worth;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::data::time_in;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{Span, instant_of as instant_meant};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{anchored_at, meets, nanos};
use super::query::{Window, WindowKind};
#[cfg(verus_keep_ghost)]
use super::sliding::_VERUS_VERIFIED_on_side;
#[cfg(verus_keep_ghost)]
use super::sliding::moved;
#[cfg(verus_keep_ghost)]
use super::sliding::{beside, far};
use super::sliding::{far_end, on_side};
#[cfg(verus_keep_ghost)]
use super::steps::{is_step, set_members};
use super::windows::epoch;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::cast::{as_a, moment};
use crate::form::Value as _;
use crate::form::{Constant, Duration, Fill, Limit, Op, Plan, Predicate, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{
    dressed, each_pair, lemma_dressed, lemma_dressed_term, plainly, says, says_term,
};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_all_tells, lemma_constant_worth, lemma_literal_tells, lemma_open_tells, second,
    tells, there, true_when, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::JoinKind;
use crate::words::{Kind, OnEmpty, Truth};
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
use crate::worked::{Work, first_there, work};

/// The first instant of a detection, on its row.
#[verus_verify]
const FROM: &str = "$from";
/// Its last instant.
#[verus_verify]
const TO: &str = "$to";

/// The first and the last instant of a detection ([`are_ends`]).
#[verus_spec(r =>
    ensures
        are_ends(*profile, window.kind is Hop, r.0, r.1),
)]
fn ends(window: &Window, profile: &Profile, at: ByteSpan) -> (Term, Term) {
    let (start, end) = (
        instant("time_window.start_time", at),
        instant("time_window.end_time", at),
    );
    let lasts = lasts(
        &start,
        &end,
        matches!(window.kind, WindowKind::Hop),
        profile,
        at,
    );
    let edges = profile.unknown("detection_edges");
    let nano = Duration(1);
    let late = far_end(&start, true, nano, at);
    let early = far_end(&end, false, nano, at);
    let first = or_time(&lasts, &edges, &start, &late, at);
    let last = or_time(&lasts, &edges, &end, &early, at);
    proof! {
        let hop = window.kind is Hop;
        let windows = profile.says().language + seq![':'] + "detection_windows"@;
        let rim = profile.says().language + seq![':'] + "detection_edges"@;
        assert(edges.name() =~= rim);
        assert forall|w: World, s: Scope, t: int, a: Value, b: Value|
            #![trigger detection_row(w, s, t, a, b)]
            detection_row(w, s, t, a, b) implies {
            let of = detected(w.env, hop, windows, rim, t, a, b);
            worth(w, first, s, Value::Time(of.0)) && worth(w, last, s, Value::Time(of.1))
        } by {
            reveal_strlit("time_window.start_time");
            reveal_strlit("time_window.end_time");
            let lasting = !(!hop && second(w.env, windows)) && instant_meant(a) is Some && instant_meant(b) is Some;
            assert(worth(w, start, s, said_of(a)));
            assert(worth(w, end, s, said_of(b)));
            assert(lasts_row(w, s, said_of(a), said_of(b), start, end));
            assert(true_when(w, lasts, s, lasting));
            if lasting {
                let x = instant_meant(a)->0;
                let y = instant_meant(b)->0;
                assert(far(x, 1, true) == x + 1);
                assert(far(y, 1, false) == y - 1);
                assert(worth(w, late, s, Value::Time(x + 1)));
                assert(worth(w, early, s, Value::Time(y - 1)));
            }
            let of = detected(w.env, hop, windows, rim, t, a, b);
            let x = if lasting { instant_meant(a)->0 } else { t };
            let y = if lasting { instant_meant(b)->0 } else { t };
            assert(ends_row(w, s, lasting, x, x + 1, t));
            assert(ends_row(w, s, lasting, y, y - 1, t));
        }
    }
    (first, last)
}

/// Whether both ends of a detection's time window are there, which for another window than a hop
/// one counts only where that is what is taken.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, a: Value, b: Value|
            #![trigger lasts_row(w, s, a, b, *start, *end)]
            lasts_row(w, s, a, b, *start, *end) ==> true_when(
                w,
                r,
                s,
                !(!hop && second(w.env, profile.says().language + seq![':'] + "detection_windows"@))
                    && there(a) && there(b),
            ),
)]
fn lasts(start: &Term, end: &Term, hop: bool, profile: &Profile, at: ByteSpan) -> Predicate {
    let from = Predicate::present(start.again());
    proof_decl! { let ghost from_bare = from.formal(); }
    let from = from.at(at, &[]);
    let to = Predicate::present(end.again());
    proof_decl! { let ghost to_bare = to.formal(); }
    let to = to.at(at, &[]);
    let of = vec![from, to];
    proof_decl! { let ghost parts = of@; }
    let all = Predicate::all(of);
    proof_decl! { let ghost all_bare = all.formal(); }
    let both = all.at(at, &[]);
    proof! {
        assert(parts =~= seq![from, to]);
        assert forall|w: World, s: Scope, a: Value, b: Value|
            #![trigger lasts_row(w, s, a, b, *start, *end)]
            lasts_row(w, s, a, b, *start, *end) implies true_when(w, both, s, there(a) && there(b)) by {
            assert forall|p: means::Predicate| #[trigger] says(from.formal(), p) implies tells(w, p, s, there(a)) by {
                lemma_dressed(from.formal(), from_bare, p);
                let x = p->Present_0;
                assert(gives(w, x, s, a));
                crate::told::lemma_present_tells(w, x, s, a);
            }
            assert forall|p: means::Predicate| #[trigger] says(to.formal(), p) implies tells(w, p, s, there(b)) by {
                lemma_dressed(to.formal(), to_bare, p);
                let x = p->Present_0;
                assert(gives(w, x, s, b));
                crate::told::lemma_present_tells(w, x, s, b);
            }
            let hold = seq![there(a), there(b)];
            assert forall|p: means::Predicate| #[trigger] says(both.formal(), p) implies tells(w, p, s, there(a) && there(b)) by {
                lemma_dressed(both.formal(), all_bare, p);
                let ps = p->All_0;
                assert(says(parts[0].formal(), ps[0]) && says(parts[1].formal(), ps[1]));
                lemma_all_tells(w, ps, s, hold);
                assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (hold[0] && hold[1]));
            }
        }
    }
    if hop {
        return both;
    }
    let no = Predicate::literal(Truth::False);
    proof_decl! { let ghost no_bare = no.formal(); }
    let no = no.at(at, &[]);
    let why = profile.unknown("detection_windows");
    proof_decl! { let ghost (yes, other) = (both, no); }
    let open = Predicate::open(&why, both, no);
    proof_decl! { let ghost node = open.formal(); }
    let r = open.at(at, &[]);
    proof! {
        assert(why.name() =~= profile.says().language + seq![':'] + "detection_windows"@);
        assert forall|w: World, s: Scope, a: Value, b: Value|
            #![trigger lasts_row(w, s, a, b, *start, *end)]
            lasts_row(w, s, a, b, *start, *end) implies true_when(
            w,
            r,
            s,
            !second(w.env, why.name()) && there(a) && there(b),
        ) by {
            let x = there(a) && there(b);
            assert(true_when(w, yes, s, x));
            assert forall|p: means::Predicate| #[trigger] says(other.formal(), p) implies tells(w, p, s, false) by {
                lemma_dressed(other.formal(), no_bare, p);
                lemma_literal_tells(w, Truth::False, s);
            }
            assert forall|q: means::Predicate| #[trigger] says(r.formal(), q) implies tells(
                w,
                q,
                s,
                !second(w.env, why.name()) && x,
            ) by {
                lemma_dressed(r.formal(), node, q);
                lemma_open_tells(w, q->Open_0, s, x, false);
            }
        }
    }
    r
}

/// One end of a detection: where it lasts, its time window's, `inside` where the second of what
/// is open is taken; else its time.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, lasting: bool, x: int, y: int, t: int|
            #![trigger ends_row(w, s, lasting, x, y, t)]
            ends_row(w, s, lasting, x, y, t) && true_when(w, *lasts, s, lasting) && gives(
                w,
                means::Term::Field("$time"@, None),
                s,
                Value::Time(t),
            ) && (lasting ==> worth(w, *end, s, Value::Time(x)) && worth(w, *inside, s, Value::Time(y)))
                ==> worth(
                w,
                r,
                s,
                Value::Time(
                    if !lasting {
                        t
                    } else if second(w.env, edges.name()) {
                        y
                    } else {
                        x
                    },
                ),
            ),
)]
fn or_time(lasts: &Predicate, edges: &Unknown, end: &Term, inside: &Term, at: ByteSpan) -> Term {
    let open = Term::open(edges, end.again(), inside.again());
    proof_decl! { let ghost open_bare = open; }
    let open = open.at(at, &[]);
    let time = column_term("$time", at);
    let held = lasts.again();
    proof_decl! { let ghost (when, given, other) = (held, open, time); }
    let cases = vec![(held, open)];
    proof_decl! { let ghost all = cases@; }
    let chosen = Term::choose(cases, Some(time));
    proof_decl! { let ghost bare = chosen; }
    let r = chosen.at(at, &[]);
    proof! {
        assert(all =~= seq![(when, given)]);
        assert forall|w: World, s: Scope, lasting: bool, x: int, y: int, t: int|
            #![trigger ends_row(w, s, lasting, x, y, t)]
            ends_row(w, s, lasting, x, y, t) && true_when(w, *lasts, s, lasting) && gives(
                w,
                means::Term::Field("$time"@, None),
                s,
                Value::Time(t),
            ) && (lasting ==> worth(w, *end, s, Value::Time(x)) && worth(w, *inside, s, Value::Time(y)))
            implies worth(
            w,
            r,
            s,
            Value::Time(if !lasting { t } else if second(w.env, edges.name()) { y } else { x }),
        ) by {
            let v = Value::Time(if !lasting { t } else if second(w.env, edges.name()) { y } else { x });
            assert forall|q: means::Term| #[trigger] says_term(r.formal(), q) implies gives(w, q, s, v) by {
                lemma_dressed_term(r.formal(), bare.formal(), q);
                let ps = q->Choose_0;
                let rest = q->Choose_1;
                assert(says(all[0].0.formal(), ps[0].0) && says_term(all[0].1.formal(), ps[0].1));
                assert(when.formal() == lasts.formal());
                assert(tells(w, ps[0].0, s, lasting));
                if lasting {
                    lemma_dressed_term(given.formal(), open_bare.formal(), ps[0].1);
                    let of = ps[0].1->Open_0;
                    let pick = if second(w.env, edges.name()) { 1int } else { 0int };
                    let both = of.candidates->0;
                    assert(gives(w, both[pick], s, v));
                    lemma_open_term_taken(w, of, s, v);
                } else {
                    assert(says_term(other.formal(), *rest->0));
                }
                let holds = seq![lasting];
                assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i].0, s, holds[i]) by {}
                lemma_choose_gives(w, ps, rest, s, if lasting { 0int } else { 1int }, holds, v);
            }
        }
    }
    r
}

/// A row for each window that a detection is in, with the window's start in `$ws` and, for a hop,
/// its end in `$we`. For a window of a pivot the row stays one, and has the detection's own first
/// and last instant there, for [`beside_pivot`].
///
/// The first and last instant are [`are_ends`]'s; the windows of a grid are read as
/// [`applies_starts`] says. Which starts the grid goes through is not proved.
#[verus_spec(r =>
    ensures
        exists|first: Term, last: Term|
            {
                &&& #[trigger] are_ends(*profile, window.kind is Hop, first, last)
                &&& if window.kind is After || window.kind is Before {
                    sets_two(r.formal(), plan.formal(), "$ws"@, first, "$we"@, last)
                } else {
                    applies_starts(
                        r.formal(),
                        plan.formal(),
                        first,
                        last,
                        window.kind is Hop,
                        nanos(window.seconds as int),
                    )
                }
            },
)]
pub(super) fn overlapped(plan: Plan, window: &Window, profile: &Profile, at: ByteSpan) -> Plan {
    proof_decl! { let ghost from = plan.formal(); }
    let (first, last) = ends(window, profile, at);
    proof_decl! { let ghost (low, high) = (first, last); }
    let size = Duration::seconds(window.seconds);
    let origin = match window.kind {
        WindowKind::After(_) | WindowKind::Before(_) => {
            let r = set_two(plan, "$ws", first, "$we", last, at);
            proof! { assert(are_ends(*profile, window.kind is Hop, low, high)); }
            return r;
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
            Limit::any(
                &super::windows::step_of(profile, window.seconds),
                Some(shown),
            )
        }
        _ => Limit::stated(size),
    };
    let starts = grid_starts(
        window.seconds,
        matches!(window.kind, WindowKind::Hop),
        origin,
        (step(), step()),
        at,
    );
    proof_decl! { let ghost inner = starts.formal(); }
    let params = vec![
        ("from".to_owned(), column_term(FROM, at)),
        ("to".to_owned(), column_term(TO, at)),
    ];
    proof_decl! { let ghost passed = params@; }
    let set = set_two(plan, FROM, first, TO, last, at);
    proof_decl! { let ghost below = set.formal(); }
    let applied = set.apply(params, starts, false);
    proof_decl! { let ghost bare = applied.formal(); }
    let r = applied.at(at, &[]);
    proof! {
        reveal_strlit("$from");
        reveal_strlit("$to");
        assert(is_node(bare, "apply"@, seq![
            ("input"@, below),
            ("params"@, each_pair(passed)),
            ("plan"@, inner),
            ("kind"@, JoinKind::Inner.formal()),
        ]));
        assert(dressed(r.formal(), bare));
        assert(is_applied(r.formal(), below, passed, inner));
        assert(applies_starts(r.formal(), from, low, high, window.kind is Hop, nanos(window.seconds as int)));
        assert(are_ends(*profile, window.kind is Hop, low, high));
    }
    r
}

/// A plan with two columns set.
#[verus_spec(r =>
    ensures
        sets_two(r.formal(), plan.formal(), one@, first, other@, last),
)]
fn set_two(plan: Plan, one: &str, first: Term, other: &str, last: Term, at: ByteSpan) -> Plan {
    proof_decl! { let ghost from = plan.formal(); }
    let set = vec![(one.to_owned(), first), (other.to_owned(), last)];
    proof_decl! { let ghost all = set@; }
    let made = plan.map(set);
    proof_decl! { let ghost bare = made.formal(); }
    let r = made.at(at, &[]);
    proof! {
        assert(is_node(bare, "map"@, set_members(from, all)));
        assert(dressed(r.formal(), bare));
        assert(all[0].0@ == one@ && all[0].1 == first && all[1].0@ == other@ && all[1].1 == last);
        assert(is_step(r.formal(), "map"@, set_members(from, all)));
    }
    r
}

/// The starts of the windows that meet what is passed in ([`are_starts`]): every start on the
/// grid from the last before all windows that the detection meets, of which those stay whose
/// window it does.
#[verus_spec(r =>
    ensures
        are_starts(r.formal(), hop, nanos(seconds as int)),
)]
fn grid_starts(
    seconds: i64,
    hop: bool,
    origin: Term,
    (width, step): (Limit<Duration>, Limit<Duration>),
    at: ByteSpan,
) -> Plan {
    let size = Duration::seconds(seconds);
    let before = far_end(&param("from", at), false, size, at);
    let grid = Fill {
        keys: Vec::new(),
        axis: "$ws".to_owned(),
        from: Term::call("bin", vec![before])
            .with("width", width)
            .with("origin", origin)
            .at(at, &[]),
        to: far_end(&param("to", at), true, Duration::seconds(1), at),
        step: step.json(),
        set: Vec::new(),
        on_empty: OnEmpty::Row,
    };
    let start = column_term("$ws", at);
    let end = far_end(&start, true, size, at);
    proof! {
        assert(0 < nanos(seconds as int) <= i64::MAX ==> size.0 == nanos(seconds as int));
    }
    proof_with!(Ghost(seconds as int));
    let meets = meeting(&param("from", at), &param("to", at), &start, &end, at);
    proof_decl! { let ghost (begin, finish) = (start, end); }
    proof_decl! { let ghost test = meets; }
    let filled = Plan::values(Vec::new(), Vec::new())
        .at(at, &[])
        .fill(grid)
        .at(at, &[]);
    proof_decl! { let ghost under = filled.formal(); }
    let filtered = filled.filter(meets);
    proof_decl! { let ghost bare = filtered.formal(); }
    let met = filtered.at(at, &[]);
    proof_decl! { let ghost kept = met.formal(); }
    proof! {
        assert(is_node(bare, "filter"@, seq![("input"@, under), ("where"@, test.formal())]));
        assert(dressed(kept, bare));
        assert(kept_by(kept, under, test));
        assert(says_meets(test, nanos(seconds as int)));
        assert(!hop ==> are_starts(kept, hop, nanos(seconds as int)));
    }
    if !hop {
        return met;
    }
    let set = vec![("$we".to_owned(), end)];
    proof_decl! { let ghost all = set@; }
    let mapped = met.map(set);
    proof_decl! { let ghost node = mapped.formal(); }
    let r = mapped.at(at, &[]);
    proof! {
        assert(is_node(node, "map"@, set_members(kept, all)));
        assert(dressed(r.formal(), node));
        let size = nanos(seconds as int);
        assert forall|w: World, s: Scope, g: int| #[trigger]
            gives(w, means::Term::Field("$ws"@, None), s, Value::Time(g)) && 0 < size <= i64::MAX && fits(g + size) implies worth(
                w,
                all[0].1,
                s,
                Value::Time(g + size),
            ) by {
            assert(worth(w, begin, s, Value::Time(g)));
            assert(far(g, size, true) == g + size);
        }
        assert(moved_by(all[0].1, size));
        assert(all.len() == 1 && all[0].0@ == "$we"@);
        assert(is_step(r.formal(), "map"@, set_members(kept, all)));
        assert(kept_by(kept, under, test));
        assert(says_meets(test, size));
    }
    r
}

/// A value that `apply` passes in.
#[verus_spec(r =>
    ensures
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Param(name@),
)]
fn param(name: &str, at: ByteSpan) -> Term {
    let bare = Term::param(name);
    proof_decl! { let ghost given = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x == means::Term::Param(name@) by {
            lemma_dressed_term(r.formal(), given, x);
        }
    }
    r
}

/// Whether a window from `start` to before `end` meets what is from `from` to `to`.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(seconds): Ghost<int>,
    requires
        reads(*start, means::Term::Field("$ws"@, None)),
        forall|x: means::Term| #[trigger] says_term(from.formal(), x) ==> x == means::Term::Param("from"@),
        forall|x: means::Term| #[trigger] says_term(to.formal(), x) ==> x == means::Term::Param("to"@),
        0 < nanos(seconds) <= i64::MAX ==> moved(*end, *start, true, nanos(seconds)),
    ensures
        says_meets(r, nanos(seconds)),
)]
fn meeting(from: &Term, to: &Term, start: &Term, end: &Term, at: ByteSpan) -> Predicate {
    proof_with!(Ghost(Sign::Le));
    let ordered = on_side(from, Op::Le, to, at);
    proof_with!(Ghost(Sign::Le));
    let begun = on_side(start, Op::Le, to, at);
    proof_with!(Ghost(Sign::Gt));
    let open = on_side(end, Op::Gt, from, at);
    let all = vec![ordered, begun, open];
    proof_decl! { let ghost of = all@; }
    let bare = Predicate::all(all);
    proof_decl! { let ghost whole = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! {
        assert(of =~= seq![ordered, begun, open]);
        let size = nanos(seconds);
        assert forall|w: World, s: Scope, g: int, a: int, b: int|
            #![trigger start_row(w, s, g, a, b)]
            start_row(w, s, g, a, b) && 0 < size <= i64::MAX && fits(g + size) implies true_when(
            w,
            r,
            s,
            meets(Span { start: g, end: g + size, with_start: true, with_end: false }, a, b),
        ) by {
            assert(worth(w, *from, s, Value::Time(a)));
            assert(worth(w, *to, s, Value::Time(b)));
            assert(worth(w, *start, s, Value::Time(g)));
            assert(far(g, size, true) == g + size);
            assert(worth(w, *end, s, Value::Time(g + size)));
            let hold = seq![a <= b, g <= b, a < g + size];
            assert(true_when(w, of[0], s, hold[0]));
            assert(true_when(w, of[1], s, hold[1]));
            assert(true_when(w, of[2], s, hold[2]));
            assert forall|q: means::Predicate| #[trigger] says(r.formal(), q) implies tells(
                w,
                q,
                s,
                meets(Span { start: g, end: g + size, with_start: true, with_end: false }, a, b),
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

/// Whether the two ends of a detection's time window have these values.
pub(super) open spec fn lasts_row(
    w: World,
    s: Scope,
    a: Value,
    b: Value,
    start: Term,
    end: Term,
) -> bool {
    worth(w, start, s, a) && worth(w, end, s, b)
}

/// What one end of a detection is chosen from: a name for the trigger.
pub(super) open spec fn ends_row(
    w: World,
    s: Scope,
    lasting: bool,
    x: int,
    y: int,
    t: int,
) -> bool {
    true
}

} // verus!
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

/// The seconds or the nanoseconds of a time that is a message.
pub(super) open spec fn part_of_time(v: Value, name: Text) -> Value {
    match v {
        Value::Map(entries) => value_at(entries, name),
        _ => Value::Missing,
    }
}

/// What `instant_of` gives of a time of a record: the instant, or nothing.
pub(super) open spec fn said_of(v: Value) -> Value {
    match instant_meant(v) {
        Some(t) => Value::Time(t),
        None => Value::Missing,
    }
}

/// Whether a value of a time field is one that the terms of it read as the meaning does: a time,
/// its text, or its seconds and nanoseconds, each within what a time holds, or nothing.
pub(super) open spec fn is_time_value(v: Value) -> bool {
    match instant_meant(v) {
        Some(t) => said(v, part_of_time(v, "seconds"@), part_of_time(v, "nanos"@)) == Some(t),
        None => (v is Missing || v is Map) && part_of_time(v, "seconds"@) is Missing,
    }
}

/// Whether the columns of one time field of a row hold what the record holds.
pub(super) open spec fn time_columns(w: World, s: Scope, name: Text, v: Value) -> bool {
    &&& is_time_value(v)
    &&& gives(w, means::Term::Field(name, None), s, v)
    &&& gives(w, means::Term::Field(name + ".seconds"@, None), s, part_of_time(v, "seconds"@))
    &&& gives(w, means::Term::Field(name + ".nanos"@, None), s, part_of_time(v, "nanos"@))
}

/// Whether a row is of a detection at `t` whose time window goes from what `a` says to what `b`
/// says, and whose ends, one nanosecond in, are times that there are.
pub(super) open spec fn detection_row(w: World, s: Scope, t: int, a: Value, b: Value) -> bool {
    &&& gives(w, means::Term::Field("$time"@, None), s, Value::Time(t))
    &&& time_columns(w, s, "time_window.start_time"@, a)
    &&& time_columns(w, s, "time_window.end_time"@, b)
    &&& instant_meant(a) matches Some(x) ==> fits(x + 1)
    &&& instant_meant(b) matches Some(y) ==> fits(y - 1)
}

/// The first and the last instant of such a detection, as `stages::groups::during` has them: its
/// time window, without its ends where the second of `edges` is taken; its time where it has none,
/// and where the window of `match` is no hop one and the second of `windows` is taken.
pub(super) open spec fn detected(
    e: Env,
    hop: bool,
    windows: Text,
    edges: Text,
    t: int,
    a: Value,
    b: Value,
) -> (int, int) {
    if !hop && second(e, windows) {
        (t, t)
    } else {
        match (instant_meant(a), instant_meant(b)) {
            (Some(x), Some(y)) => if second(e, edges) {
                (x + 1, y - 1)
            } else {
                (x, y)
            },
            _ => (t, t),
        }
    }
}

/// Whether two terms are worth the first and last instant of a detection ([`detected`]), under
/// the names that the profile gives what is open.
pub(super) open spec fn are_ends(profile: Profile, hop: bool, first: Term, last: Term) -> bool {
    forall|w: World, s: Scope, t: int, a: Value, b: Value|
        #![trigger detection_row(w, s, t, a, b)]
        detection_row(w, s, t, a, b) ==> {
            let of = detected(
                w.env,
                hop,
                profile.says().language + seq![':'] + "detection_windows"@,
                profile.says().language + seq![':'] + "detection_edges"@,
                t,
                a,
                b,
            );
            worth(w, first, s, Value::Time(of.0)) && worth(w, last, s, Value::Time(of.1))
        }
}

/// Whether a plan is another with two columns set in one step, each with its term.
pub(super) open spec fn sets_two(
    j: formal::Json,
    from: formal::Json,
    one: Text,
    first: Term,
    other: Text,
    last: Term,
) -> bool {
    exists|set: Seq<(String, Term)>|
        {
            &&& set.len() == 2 && set[0].0@ == one && set[0].1 == first && set[1].0@ == other
                && set[1].1 == last
            &&& #[trigger] is_step(j, "map"@, set_members(from, set))
        }
}

/// Whether a test of a start `$ws` of a window of this size, and of the `from` and `to` that are
/// passed in, says that the two meet.
pub(super) open spec fn says_meets(r: Predicate, size: int) -> bool {
    forall|w: World, s: Scope, g: int, a: int, b: int|
        #![trigger start_row(w, s, g, a, b)]
        start_row(w, s, g, a, b) && 0 < size <= i64::MAX && fits(g + size) ==> true_when(
            w,
            r,
            s,
            meets(Span { start: g, end: g + size, with_start: true, with_end: false }, a, b),
        )
}

/// Whether the start of a window and what is passed in are these times.
pub(super) open spec fn start_row(w: World, s: Scope, g: int, a: int, b: int) -> bool {
    &&& gives(w, means::Term::Field("$ws"@, None), s, Value::Time(g))
    &&& gives(w, means::Term::Param("from"@), s, Value::Time(a))
    &&& gives(w, means::Term::Param("to"@), s, Value::Time(b))
}

/// Whether some rows are those of another that meet a test.
pub(super) open spec fn kept_by(j: formal::Json, from: formal::Json, test: Predicate) -> bool {
    is_step(j, "filter"@, seq![("input"@, from), ("where"@, test.formal())])
}

/// Whether a plan has the starts of the windows that meet what is passed in: a filter by
/// [`says_meets`] over a `fill` of a grid, and for a hop the end beside each in `$we`. Which
/// starts the grid has is not said.
pub(super) open spec fn are_starts(j: formal::Json, hop: bool, size: int) -> bool {
    exists|grid: formal::Json, test: Predicate, met: formal::Json|
        {
            &&& says_meets(test, size)
            &&& #[trigger] kept_by(met, grid, test)
            &&& if hop {
                exists|set: Seq<(String, Term)>|
                    set.len() == 1 && set[0].0@ == "$we"@ && moved_by(set[0].1, size)
                        && #[trigger] is_step(j, "map"@, set_members(met, set))
            } else {
                j == met
            }
        }
}

/// Whether a term is `$ws` and so long after it.
pub(super) open spec fn moved_by(r: Term, size: int) -> bool {
    forall|w: World, s: Scope, g: int| #[trigger]
        gives(w, means::Term::Field("$ws"@, None), s, Value::Time(g)) && 0 < size <= i64::MAX
            && fits(g + size) ==> worth(w, r, s, Value::Time(g + size))
}

/// Whether a plan has for each row of another the rows of a third, which reads these columns of it.
pub(super) open spec fn is_applied(
    j: formal::Json,
    from: formal::Json,
    params: Seq<(String, Term)>,
    inner: formal::Json,
) -> bool {
    is_step(
        j,
        "apply"@,
        seq![
            ("input"@, from),
            ("params"@, each_pair(params)),
            ("plan"@, inner),
            ("kind"@, JoinKind::Inner.formal()),
        ],
    )
}

/// Whether a plan has, beside each row of another, the windows of the grid that the detection
/// meets: `$from` and `$to` set to its first and last instant, and for each row the starts of
/// [`are_starts`] between them.
pub(super) open spec fn applies_starts(
    j: formal::Json,
    from: formal::Json,
    first: Term,
    last: Term,
    hop: bool,
    size: int,
) -> bool {
    exists|set: formal::Json, params: Seq<(String, Term)>, starts: formal::Json|
        {
            &&& sets_two(set, from, "$from"@, first, "$to"@, last)
            &&& params.len() == 2 && params[0].0@ == "from"@ && reads(
                params[0].1,
                means::Term::Field("$from"@, None),
            ) && params[1].0@ == "to"@ && reads(params[1].1, means::Term::Field("$to"@, None))
            &&& are_starts(starts, hop, size)
            &&& #[trigger] is_applied(j, set, params, starts)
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
/// A time of a detection's record: one value, or its seconds and nanoseconds, as
/// `stages::groups::instant_of` reads it.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, v: Value|
            #![trigger time_columns(w, s, name@, v)]
            time_columns(w, s, name@, v) ==> worth(w, r, s, said_of(v)),
)]
fn instant(name: &str, at: ByteSpan) -> Term {
    let mut seconds = name.to_owned();
    seconds.push_str(".seconds");
    let mut nanos = name.to_owned();
    nanos.push_str(".nanos");
    let whole = column_term(name, at);
    let since = column_term(seconds.as_str(), at);
    let more = column_term(nanos.as_str(), at);
    proof_decl! { let ghost (a, b, c) = (whole, since, more); }
    let r = instant_of(whole, since, more, at);
    proof! {
        assert(seconds@ =~= name@ + ".seconds"@);
        assert(nanos@ =~= name@ + ".nanos"@);
        assert forall|w: World, s: Scope, v: Value|
            #![trigger time_columns(w, s, name@, v)]
            time_columns(w, s, name@, v) implies worth(w, r, s, said_of(v)) by {
            let sec = part_of_time(v, "seconds"@);
            let ns = part_of_time(v, "nanos"@);
            assert(worth(w, a, s, v));
            assert(worth(w, b, s, sec));
            assert(worth(w, c, s, ns));
            assert(three_worth(w, s, a, v, b, sec, c, ns));
        }
    }
    r
}

verus! {

/// The one value, or else the sum of the seconds and the nanoseconds, is the time
/// that the three say, and no value where there is none of the two.
proof fn lemma_instant_said(v: Value, s: Value, n: Value)
    ensures
        ({
            let a = as_kind(v, Kind::Time, None);
            let d = as_kind(n, Kind::Duration, Some(1int));
            let m = as_kind(s, Kind::Time, Some(1_000_000_000int));
            let c = if d is Missing {
                Value::Duration(0)
            } else {
                d
            };
            let got = if a is Missing {
                Work::Add.gives(m, c)
            } else {
                a
            };
            &&& said(v, s, n) is Some ==> got == Value::Time(said(v, s, n)->0)
            &&& (v is Missing || v is Map) && s is Missing ==> got is Missing
        }),
{
}

} // verus!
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
            let c = if d is Missing { Value::Duration(0) } else { d };
            assert(worth(w, whole_of, sc, a));
            assert(worth(w, nanos_of, sc, d));
            assert(worth(w, moment_of, sc, m));
            lemma_placed_worth(w, read, whole_of, sc, a);
            lemma_placed_worth(w, read_nanos, nanos_of, sc, d);
            assert forall|x: means::Term| #[trigger] says_term(none.formal(), x) implies says_term(zero_of, x) by {
                lemma_dressed_term(none.formal(), zero_of, x);
            }
            lemma_constant_worth(w, Constant::Duration(Duration(0)), none, sc);
            assert(two_worth(w, read_nanos, none, sc, d, Value::Duration(0)));
            lemma_placed_worth(w, counted, counted_of, sc, c);
            lemma_placed_worth(w, since, moment_of, sc, m);
            let sum = Work::Add.gives(m, c);
            assert(two_worth(w, since, counted, sc, m, c));
            lemma_placed_worth(w, parts, parts_made, sc, sum);
            assert(two_worth(w, read, parts, sc, a, sum));
            lemma_instant_said(v, s, n);
            lemma_placed_worth(w, r, all_of, sc, if a is Missing { sum } else { a });
        }
    }
    r
}
