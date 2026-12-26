//! How far two values are from each other, and how that stands to a limit
//! (specs/mir.md, "Keys, order and frames"): exact, as fractions.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{self as formal, first_in, last_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::far as formal_far;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Value as Means, numbers};
use opentide_semantics::words::{Edge, Edges};

use crate::big::Big;
#[cfg(verus_keep_ghost)]
use crate::double::ordering;
use crate::keyed::one;
use crate::ratio::{Ratio, Signed, fraction};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;

verus! {

/// A distance that may not be there, to the definition.
pub open(crate) spec fn away_of(of: Option<Ratio>) -> Option<(int, int)> {
    match of {
        Some(of) => Some(ratio_of(of)),
        None => None,
    }
}

/// A limit that may not be there, to the definition.
pub open(crate) spec fn end_of(of: Option<Value>) -> Option<Means> {
    match of {
        Some(of) => Some(value_of(of)),
        None => None,
    }
}

/// Whether a distance is between two limits.
pub open(crate) spec fn is_between(
    away: (int, int),
    low: Option<Means>,
    high: Option<Means>,
    edges: Edges,
) -> bool {
    (match low {
        None => true,
        Some(low) => match formal::against(away, low) {
            Order::Before => false,
            Order::Tied => first_in(edges),
            Order::After => true,
        },
    }) && match high {
        None => true,
        Some(high) => match formal::against(away, high) {
            Order::Before => true,
            Order::Tied => last_in(edges),
            Order::After => false,
        },
    }
}

} // verus!

/// How two whole numbers stand.
#[verus_spec(r =>
    ensures
        r == ordering(numbers(signed_of(*a), signed_of(*b))),
)]
fn stand(a: &Signed, b: &Signed) -> Ordering {
    match (a.is_below(), b.is_below()) {
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (true, true) => b.size.cmp(&a.size),
        (false, false) => a.size.cmp(&b.size),
    }
}

/// How far the second value is from the first.
#[verus_spec(r =>
    ensures
        away_of(r) == formal::distance(value_of(*a), value_of(*b)),
        r matches Some(r) ==> r.under.is() > 0,
)]
pub(crate) fn distance(a: &Value, b: &Value) -> Option<Ratio> {
    let (a, b) = (one(a), one(b));
    let (x, y) = (fraction(a), fraction(b));
    proof! {
        let (d, e) = (x.under.is() as int, y.under.is() as int);
        assert(d * e > 0) by (nonlinear_arith) requires d > 0, e > 0;
    }
    match (a, b) {
        (Value::Time(_), Value::Time(_)) | (Value::Duration(_), Value::Duration(_)) => {
            Some(Ratio {
                top: y.top.plus(&x.top.turned()),
                under: Big::of(1),
            })
        }
        (Value::Int(_) | Value::Real(_), Value::Int(_) | Value::Real(_)) => Some(Ratio {
            top: y.top.by(&x.under).plus(&x.top.by(&y.under).turned()),
            under: x.under.times(&y.under),
        }),
        _ => None,
    }
}

/// Whether a limit is of the kind that the distance from this value has.
#[verus_spec(r =>
    ensures
        r == formal::measures(value_of(*limit), value_of(*a)),
)]
pub(crate) fn measures(limit: &Value, a: &Value) -> bool {
    match one(a) {
        Value::Time(_) | Value::Duration(_) => matches!(one(limit), Value::Duration(_)),
        Value::Int(_) | Value::Real(_) => matches!(one(limit), Value::Int(_) | Value::Real(_)),
        _ => false,
    }
}

/// How far the second value is from the first, for a limit to be held against:
/// one of the other kind measures nothing.
#[verus_spec(r =>
    ensures
        away_of(r) == formal::measured(value_of(*a), value_of(*b), value_of(*limit)),
        r matches Some(r) ==> r.under.is() > 0,
)]
pub(crate) fn measured(a: &Value, b: &Value, limit: &Value) -> Option<Ratio> {
    if measures(limit, a) {
        distance(a, b)
    } else {
        None
    }
}

/// How a distance stands to a limit.
#[verus_spec(r =>
    ensures
        r == ordering(formal::against(ratio_of(*away), value_of(*limit))),
)]
pub(crate) fn against(away: &Ratio, limit: &Value) -> Ordering {
    let end = fraction(one(limit));
    stand(&away.top.by(&end.under), &end.top.by(&away.under))
}

/// Whether a distance is between two limits.
#[verus_spec(r =>
    ensures
        r == is_between(ratio_of(*away), end_of(*low), end_of(*high), edges),
)]
pub(crate) fn between(
    away: &Ratio,
    low: &Option<Value>,
    high: &Option<Value>,
    edges: Edges,
) -> bool {
    let after = match low {
        None => true,
        Some(low) => match against(away, low) {
            Ordering::Less => false,
            Ordering::Equal => matches!(edges, Edges::Closed | Edges::RightOpen),
            Ordering::Greater => true,
        },
    };
    let early = match high {
        None => true,
        Some(high) => match against(away, high) {
            Ordering::Less => true,
            Ordering::Equal => matches!(edges, Edges::Closed | Edges::LeftOpen),
            Ordering::Greater => false,
        },
    };
    after && early
}

/// Whether a distance is past a limit, whichever way it goes.
#[verus_spec(r =>
    ensures
        r == formal::past(ratio_of(away), value_of(*limit), edge),
)]
fn past(away: Ratio, limit: &Value, edge: Option<Edge>) -> bool {
    let away = Ratio {
        top: if away.top.is_below() {
            away.top.turned()
        } else {
            away.top
        },
        under: away.under,
    };
    match against(&away, limit) {
        Ordering::Less => false,
        Ordering::Equal => matches!(edge, Some(Edge::Splits)),
        Ordering::Greater => true,
    }
}

/// Whether two times or two durations are further apart than a limit that is
/// a whole number: what [`distance`] and [`past`] say of them, without numbers
/// of any size, so a `sequence` can ask it of every pair of rows.
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> (formal::distance(value_of(*from), value_of(*to)) matches Some(away)
            && r == formal::past(away, value_of(*limit), edge)),
)]
fn past_whole(from: &Value, to: &Value, limit: &Value, edge: Option<Edge>) -> Option<bool> {
    let (x, y) = match (one(from), one(to)) {
        (Value::Time(x), Value::Time(y)) | (Value::Duration(x), Value::Duration(y)) => (*x, *y),
        _ => return None,
    };
    let end = match one(limit) {
        Value::Int(n) | Value::Time(n) | Value::Duration(n) => i128::from(*n),
        _ => return None,
    };
    let way = i128::from(y) - i128::from(x);
    let apart = if way < 0 { -way } else { way };
    proof! {
        let limit = value_of(*limit);
        assert(opentide_semantics::number::fraction(opentide_semantics::value::one(limit)) == (end as int, 1int));
        assert(formal::distance(value_of(*from), value_of(*to)) == Some((way as int, 1int)));
        assert(formal::size((way as int, 1int)) == (apart as int, 1int));
        assert(apart as int * 1 == apart as int && end as int * 1 == end as int);
    }
    Some(apart > end || (apart == end && matches!(edge, Some(Edge::Splits))))
}

/// Whether a value is further from another than a limit that is there and of
/// its kind.
#[verus_spec(r =>
    ensures
        r == formal_far(value_of(*from), value_of(*to), end_of(*limit), edge),
)]
pub(crate) fn far(from: &Value, to: &Value, limit: &Option<Value>, edge: Option<Edge>) -> bool {
    let Some(limit) = limit else {
        return false;
    };
    if !measures(limit, from) {
        return false;
    }
    if let Some(past) = past_whole(from, to, limit, edge) {
        return past;
    }
    match distance(from, to) {
        Some(away) => past(away, limit, edge),
        None => false,
    }
}

/// Whether a value is within a limit of another, where there is a limit: then
/// they must have a distance.
#[verus_spec(r =>
    ensures
        r == match (end_of(*limit), formal::distance(value_of(*from), value_of(*to))) {
            (None, _) => true,
            (Some(limit), Some(away)) => !formal::past(away, limit, edge),
            (Some(_), None) => false,
        },
)]
pub(crate) fn within(from: &Value, to: &Value, limit: &Option<Value>, edge: Option<Edge>) -> bool {
    let Some(limit) = limit else {
        return true;
    };
    if let Some(past) = past_whole(from, to, limit, edge) {
        return !past;
    }
    match distance(from, to) {
        Some(away) => !past(away, limit, edge),
        None => false,
    }
}
