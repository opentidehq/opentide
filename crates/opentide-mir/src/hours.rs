//! The hours in which a rule alerts: `active` (specs/mir.md, "The alert
//! level").
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{self as formal, second_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{hours_well, is_time_of_day};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, month_days};

use crate::as_text::date_of;
use crate::dates::{digits, on_clock};
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{Environment, lacking};
use crate::module::{Days, Hours, MonthDay};
use crate::read::characters;
#[cfg(verus_keep_ghost)]
use crate::view::{counts_of, date_of as nth_of, dates_of, days_of, hours_list_of, hours_of};
use crate::zone::clock_of;

/// The second of the day that a text names. `None` for one that is no `HH:MM`.
#[verus_spec(r =>
    ensures
        r is Some <==> is_time_of_day(s@),
        r matches Some(n) ==> n == second_of(s@) && 0 <= n <= 1_000_000,
)]
fn minute(s: &str) -> Option<i64> {
    let c = characters(s);
    if c.len() != 5 {
        return None;
    }
    let (Some(hours), Some(minutes)) = (digits(c[0], c[1]), digits(c[3], c[4])) else {
        return None;
    };
    if c[2] != ':' || hours >= 24 || minutes >= 60 {
        return None;
    }
    proof! {
        reveal_with_fuel(digits_value, 3);
        let (a, b) = (s@.take(2), s@.skip(3));
        assert(a.drop_last().drop_last() =~= Seq::empty());
        assert(b.drop_last().drop_last() =~= Seq::empty());
        assert(a.last() == s@[1] && a.drop_last().last() == s@[0]);
        assert(b.last() == s@[4] && b.drop_last().last() == s@[3]);
    }
    Some(hours * 3600 + minutes * 60)
}

/// Whether some numbers have this one.
#[verus_spec(r =>
    ensures
        r == counts_of(*of).contains(n as nat),
)]
fn has_number(of: &Vec<u64>, n: u64) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] of@[k] != n,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i] == n {
            proof! { assert(counts_of(*of)[i as int] == n as nat); }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < counts_of(*of).len() implies counts_of(*of)[k] != n as nat by {
            assert(of@[k] != n);
        }
    }
    false
}

/// How many days a month has.
#[verus_spec(r =>
    ensures
        r == month_days(year as int, month as int),
)]
pub(crate) fn days_in(year: u64, month: u64) -> u64 {
    if month == 2 {
        if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) {
            29
        } else {
            28
        }
    } else if month == 4 || month == 6 || month == 9 || month == 11 {
        30
    } else {
        31
    }
}

/// Whether some days of a month have the one with this number.
#[verus_spec(r =>
    ensures
        r == (dates_of(*of).contains(means::MonthDay::Nth(nth as nat)) || dates_of(*of).contains(
            means::MonthDay::Last) && is_last),
)]
fn has_date(of: &Vec<MonthDay>, nth: u64, is_last: bool) -> bool {
    let mut i: usize = 0;
    proof_decl! { let ghost all = dates_of(*of); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == dates_of(*of),
            forall|k: int| 0 <= k < i ==> #[trigger] all[k] != means::MonthDay::Nth(nth as nat)
                && !(all[k] is Last && is_last),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let is = match &of[i] {
            MonthDay::Nth(n) => *n == nth,
            MonthDay::Last => is_last,
        };
        proof! { assert(all[i as int] == nth_of(of@[i as int])); }
        if is {
            proof! { assert(all.contains(all[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether hours start on a day of the epoch.
#[verus_spec(r =>
    requires
        -200_000 <= day <= 200_000,
    ensures
        r == formal::starts_on(days_of(*days), day as int),
)]
#[expect(clippy::cast_sign_loss, reason = "a day of the week is never negative")]
fn starts_on(days: &Days, day: i64) -> bool {
    match days {
        // A whole number of weeks more keeps the day of the week.
        Days::OfWeek(of) => has_number(of, ((day + 3 + 700_000) % 7 + 1) as u64),
        Days::OfMonth(of) => {
            let (year, month, nth) = date_of(day);
            has_date(of, nth, nth == days_in(year, month))
        }
    }
}

verus! {

/// Whether these hours have a time in them.
pub open(crate) spec fn in_hours(of: means::Hours, now: int) -> bool {
    let c = opentide_semantics::text::civil(of.zone, now);
    let today = opentide_semantics::text::day_number(c.year, c.month, c.day);
    let (from, to) = (second_of(of.from), second_of(of.to));
    if from < to {
        formal::starts_on(of.days, today) && from <= c.second < to
    } else {
        ||| formal::starts_on(of.days, today) && from <= c.second
        ||| formal::starts_on(of.days, today - 1) && c.second < to
    }
}

} // verus!
/// Whether hours start and end at times of day.
#[verus_spec(r =>
    ensures
        r == hours_well(hours_list_of(*of)),
)]
pub(crate) fn are_times(of: &Vec<Hours>) -> bool {
    proof! { reveal(hours_well); }
    proof_decl! { let ghost all = hours_list_of(*of); }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == hours_list_of(*of),
            forall|k: int| 0 <= k < i ==> is_time_of_day((#[trigger] all[k]).from)
                && is_time_of_day(all[k].to),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(all[i as int] == hours_of(of@[i as int])); }
        if minute(of[i].from.as_str()).is_none() || minute(of[i].to.as_str()).is_none() {
            proof! {
                reveal(hours_well);
                assert(!is_time_of_day(all[i as int].from) || !is_time_of_day(all[i as int].to));
            }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether these hours have a time in them.
#[verus_spec(r =>
    requires
        is_time_of_day(of.from@),
        is_time_of_day(of.to@),
    ensures
        match r {
            Ok(r) => r == in_hours(hours_of(*of), now as int),
            Err(Ended::Lacks(what)) => forall|g: Environment| #[trigger] lacking(g, what),
            Err(_) => false,
        },
)]
fn has_time(of: &Hours, now: i64) -> Result<bool, Ended> {
    let (Some(from), Some(to)) = (minute(of.from.as_str()), minute(of.to.as_str())) else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let Some(clock) = clock_of(of.zone.as_str()) else {
        return Err(Ended::Lacks(Lacks::Zone(of.zone.clone())));
    };
    let (today, second) = on_clock(now, &clock);
    if !(-190_000 < today && today < 190_000) {
        // No time in 64 bits is so far away, so this never happens.
        return Err(Ended::Lacks(Lacks::Range));
    }
    proof! { assert(crate::zone::is_clock(of.zone@, clock)); }
    Ok(if from < to {
        from <= second && second < to && starts_on(&of.days, today)
    } else {
        (from <= second && starts_on(&of.days, today))
            || (second < to && starts_on(&of.days, today - 1))
    })
}

/// Whether a run at this time may alert.
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
    requires
        rule.active == match *hours {
            Some(of) => Some(hours_list_of(of)),
            None => None,
        },
        rule.active matches Some(of) ==> hours_well(of),
    ensures
        match r {
            Ok(r) => r == formal::is_active(rule, now as int),
            Err(Ended::Lacks(what)) => forall|g: Environment| #[trigger] lacking(g, what),
            Err(_) => false,
        },
)]
pub(crate) fn is_active(hours: &Option<Vec<Hours>>, now: i64) -> Result<bool, Ended> {
    let Some(hours) = hours else {
        return Ok(true);
    };
    let mut i: usize = 0;
    proof_decl! { let ghost all = hours_list_of(*hours); }
    proof! { reveal(hours_well); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= hours@.len(),
            all == hours_list_of(*hours),
            rule.active == Some(all),
            forall|k: int| 0 <= k < all.len() ==> is_time_of_day((#[trigger] all[k]).from)
                && is_time_of_day(all[k].to),
            forall|k: int| 0 <= k < i ==> !in_hours(#[trigger] all[k], now as int),
        decreases hours@.len() - i,
    ))]
    while i < hours.len() {
        proof! { assert(all[i as int] == hours_of(hours@[i as int])); }
        if has_time(&hours[i], now)? {
            return Ok(true);
        }
        i += 1;
    }
    Ok(false)
}
