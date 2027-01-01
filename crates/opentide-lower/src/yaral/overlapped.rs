//! The windows of `match` on detections. A detection lasts from the start of its own time window
//! to its end, and is in each hop window that this overlaps; whether that holds of the other
//! windows too, or it is there at its time, is open (`detection_windows`), and so is whether the
//! ends of its window are in it (`detection_edges`). One without a time window is at its time.
//!
//! Nothing of this is proved: the theorems of the windows are of events, and the cases of
//! `tests/cases/yaral.json` hold it.
use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::query::{Window, WindowKind};
use super::sliding::far_end;
use super::windows::epoch;
use crate::cast::{as_a, moment};
use crate::form::{
    Constant, Duration, Fill, Limit, Op, Plan, Predicate, Term, Unknown, Value as _,
};
use crate::profile::Profile;
use crate::words::{Kind, OnEmpty, Truth};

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
// unproved(pending #5246): it claims nothing
#[verus_verify(external_body)]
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
    let test = |one: &Term, op: Op, other: &Term| {
        Predicate::test(one.again(), op, vec![other.again()], Truth::False).at(at, &[])
    };
    // The pivot's own time is in its window; whether the other end is, is open.
    let (near, far) = if after {
        let far = Predicate::open(why, test(first, Op::Le, &high), test(first, Op::Lt, &high));
        (test(last, Op::Ge, &low), far)
    } else {
        let far = Predicate::open(why, test(last, Op::Ge, &low), test(last, Op::Gt, &low));
        (test(first, Op::Le, &high), far)
    };
    Predicate::all(vec![test(first, Op::Le, last), near, far.at(at, &[])]).at(at, &[])
}

/// A time of a detection's record: one value, or its seconds and nanoseconds.
// unproved(pending #5246): it claims nothing
#[verus_verify(external_body)]
fn instant(name: &str, at: ByteSpan) -> Term {
    let field = |name: &str| Term::field(name, None).at(at, &[]);
    let (seconds, nanos) = (format!("{name}.seconds"), format!("{name}.nanos"));
    instant_of(field(name), field(&seconds), field(&nanos), at)
}

/// A time that is one value, or else its seconds and nanoseconds. Nothing where it is neither.
// unproved(pending #5246): it claims nothing
#[verus_verify(external_body)]
pub(super) fn instant_of(whole: Term, seconds: Term, nanos: Term, at: ByteSpan) -> Term {
    let whole = as_a(whole, Kind::Time, None).at(at, &[]);
    let nanos = as_a(nanos, Kind::Duration, Some(Duration(1))).at(at, &[]);
    let none = Term::constant(Constant::Duration(Duration(0))).at(at, &[]);
    let nanos = Term::call("coalesce", vec![nanos, none]).at(at, &[]);
    let seconds = moment(seconds).at(at, &[]);
    let parts = Term::call("add", vec![seconds, nanos]).at(at, &[]);
    Term::call("coalesce", vec![whole, parts]).at(at, &[])
}
