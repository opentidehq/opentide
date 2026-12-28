//! What a backtest replays of a rule, against what the rule's module says.
//!
//! `shows_runs` and `shows_alerts` say what the view of a level has, from the
//! level. `replays_runs` and `replays_alerts` say it from the module's alert
//! level, in the words of `opentide-semantics`, and the theorems at the end that the
//! one gives the other: whatever the module sets, the replay goes by the same.
//!
//! What is open in a module has no value there. `shows_runs` and `shows_alerts` say
//! what the view has for it: what the vendor shows, and else 0 or nothing.
//!
//! Not said of a module, and so not claimed:
//! - `begins`, `ends` and the start of a recurrence are what `jiff` reads in the
//!   rule's texts. A run at the very instant of `ends` is not replayed, and with a
//!   calendar or a stream neither is.
//! - Only a window with both ends (`[]`) of a rule with a period is read with its
//!   end. Any other is read from its start to before its end.
//! - A calendar does not say which of the two cron grammars its text is in.
//! - The view has no place for `snap`, `reruns`, `active`, the `lookback` of a
//!   stream, the `for` of a deduplication, the columns an open alert is open for,
//!   `consumes`, what a suppression does with a key that is missing, and every
//!   guardrail but the first.
//!
//! A platform's file changes the view afterwards where its rules need it, and says so
//! there. These say nothing of that.

#[cfg(verus_keep_ghost)]
use opentide_lower::alert::meaning::{are_columns, at_most, is_alert, is_schedule, is_time, shown};
#[cfg(verus_keep_ghost)]
use opentide_lower::alert::{
    Alert, Cap as Most, Count, Dedup as Same, Grammar, Guardrail as Limit, Setting,
    Suppression as Quiet, Unit as Of, When,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Edges, Grammar as Written, PastCap, TriggerOp, Unit as Counted};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::nanos;
#[cfg(verus_keep_ghost)]
use std::time::Duration;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::alert_model::{
    AlertModel, Cap, Comparator, Dedup, Guardrail, Past, Suppression, Trigger, Unit,
};
#[cfg(verus_keep_ghost)]
use super::super::schedule::Schedule;
#[cfg(verus_keep_ghost)]
use super::Level;

verus! {

/// The instant that `jiff` reads in a text, if any.
pub uninterp spec fn instant(of: Seq<char>) -> Option<jiff::Timestamp>;

/// The time on a clock that `jiff` reads in a text, if any.
pub uninterp spec fn on_a_clock(of: Seq<char>) -> Option<jiff::civil::DateTime>;

/// What a reference is to.
pub open spec fn own<T>(of: Option<&T>) -> Option<T> {
    match of {
        Some(of) => Some(*of),
        None => None,
    }
}

/// The names in their order.
pub open spec fn texts(of: Seq<String>) -> Seq<Seq<char>> {
    of.map_values(|one: String| one@)
}

/// A setting's length of time, or what the vendor shows of an open one; none is 0.
pub open spec fn lasts(of: Option<Setting<Duration>>, r: Duration) -> bool {
    match of {
        Some(of) => match shown(of) {
            Some(long) => r == long,
            None => nanos(r) == 0,
        },
        None => nanos(r) == 0,
    }
}

/// The instant that a rule's text names.
pub open spec fn at_instant(of: Option<String>, r: Option<jiff::Timestamp>) -> bool {
    r == match of {
        Some(of) => instant(of@),
        None => None,
    }
}

/// Which runs a backtest gives a rule.
pub open spec fn shows_runs(of: Level, r: Schedule) -> bool {
    let rule = of.alert.schedule;
    match rule.when {
        When::Every(long) => r matches Schedule::Interval {
            every,
            lookback,
            delay,
            clock,
            active,
            mask,
            end_inclusive,
        } && {
            &&& lasts(Some(long), every)
            &&& lasts(rule.lookback, lookback)
            &&& lasts(rule.delay, delay)
            &&& clock == of.clock
            &&& mask is None
            &&& end_inclusive == (rule.edges == Some(Edges::Closed))
            &&& match active {
                Some(span) => at_instant(rule.begins, span.from) && at_instant(rule.ends, span.to),
                None => at_instant(rule.begins, None) && at_instant(rule.ends, None),
            }
        },
        When::Times(calendar) => {
            let zoned = match calendar.zone {
                Ok(zone) => zone@,
                Err((_, zone)) => zone@,
            };
            match r {
                Schedule::Cron { expression, zone, lookback, delay, clock } => {
                    &&& !(calendar.grammar is Rrule)
                    &&& expression@ == calendar.text@
                    &&& zone@ == zoned
                    &&& lasts(rule.lookback, lookback)
                    &&& lasts(rule.delay, delay)
                    &&& clock == of.clock
                },
                Schedule::Recurrence { rrule, zone, start, lookback, delay, clock } => {
                    &&& calendar.grammar is Rrule
                    &&& rrule@ == calendar.text@
                    &&& zone@ == zoned
                    &&& start == match calendar.start {
                        Some(start) => on_a_clock(start@),
                        None => None,
                    }
                    &&& lasts(rule.lookback, lookback)
                    &&& lasts(rule.delay, delay)
                    &&& clock == of.clock
                },
                _ => false,
            }
        },
        When::Stream => r matches Schedule::Streaming { delay, clock } && lasts(rule.delay, delay)
            && clock == of.clock,
    }
}

/// Whether two names are of one comparison.
pub open spec fn compares(op: TriggerOp, r: Comparator) -> bool {
    match op {
        TriggerOp::Gt => r is Gt,
        TriggerOp::Ge => r is Ge,
        TriggerOp::Lt => r is Lt,
        TriggerOp::Le => r is Le,
        TriggerOp::Eq => r is Eq,
        TriggerOp::Ne => r is Ne,
    }
}

/// What happens to the alerts past the most. Where one more stands for them, it is
/// the last.
pub open spec fn is_past(past: PastCap, r: Past) -> bool {
    match past {
        PastCap::Drop => r is Drop,
        PastCap::Fold => r is Fold,
        PastCap::Rest | PastCap::All => r is Summary,
    }
}

/// The most alerts of a run. One that stands for the rest is not counted in a
/// module's `n`, and is in the model's.
pub open spec fn is_most(n: int, past: PastCap, r: Cap) -> bool {
    &&& is_past(past, r.past)
    &&& r.n == if (past is Rest || past is All) && n < u32::MAX {
        n + 1
    } else {
        n
    }
}

/// What one alert is of, and the columns that tell its groups apart.
pub open spec fn shows_unit(of: Of, unit: Unit, by: Seq<String>) -> bool {
    match of {
        Of::Run => unit is PerRun && by.len() == 0,
        Of::Row => unit is PerResult && by.len() == 0,
        Of::Event => unit is PerEvent && by.len() == 0,
        Of::Group(columns) => unit is PerGroup && texts(by) == texts(columns@),
    }
}

/// What the number of rows has to be. A number that is open, with none that the
/// vendor shows, is not there.
pub open spec fn shows_trigger(
    of: Option<(TriggerOp, Setting<Count>)>,
    r: Option<Trigger>,
) -> bool {
    match (of, r) {
        (Some((op, count)), Some(it)) => compares(op, it.comparator) && shown(count) == Some(
            Count(it.threshold),
        ),
        (Some((_, count)), None) => shown(count) is None,
        (None, r) => r is None,
    }
}

/// The most alerts of a run, if a number is there.
pub open spec fn shows_cap(of: Option<Most>, r: Option<Cap>) -> bool {
    match (of, r) {
        (Some(cap), Some(it)) => shown(cap.n) matches Some(n) && is_most(n as int, cap.past, it),
        (Some(cap), None) => shown(cap.n) is None,
        (None, r) => r is None,
    }
}

/// What happens to an alert like an earlier one.
pub open spec fn shows_dedup(of: Option<Same>, r: Dedup) -> bool {
    match of {
        None => r is None,
        Some(Same::Events) => r is ByDocument,
        Some(Same::Columns(by, _)) => r matches Dedup::ByColumns(all) && texts(all@) == texts(by@),
        Some(Same::Open { open_for, at_most, .. }) => r matches Dedup::OpenSignal {
            keep_alive,
            max_duration,
        } && lasts(Some(open_for), keep_alive) && lasts(Some(at_most), max_duration),
    }
}

/// How long no other alert follows, and for which, if a number is there. One that
/// holds back notifications alone holds back no alert.
pub open spec fn shows_suppression(of: Option<Quiet>, r: Option<Suppression>) -> bool {
    match (of, r) {
        (Some(it), Some(got)) => {
            &&& it.stops is Alert
            &&& shown(it.lasts) == Some(got.duration)
            &&& texts(got.group_by@) == texts(it.by@)
        },
        (Some(it), None) => it.stops is Notification || shown(it.lasts) is None,
        (None, r) => r is None,
    }
}

/// The first number that turns the rule off, if it is there. It is verified when
/// nothing of it is open.
pub open spec fn shows_guardrail(of: Seq<Limit>, r: Option<Guardrail>) -> bool {
    if of.len() == 0 {
        r is None
    } else {
        match r {
            Some(it) => {
                &&& shown(of[0].n) == Some(it.outcomes)
                &&& shown(of[0].per) == Some(it.per)
                &&& it.verified == (of[0].n is Is && of[0].per is Is)
            },
            None => shown(of[0].n) is None || shown(of[0].per) is None,
        }
    }
}

/// How a backtest turns the rows of a rule's runs into alerts.
pub open spec fn shows_alerts(of: Alert, r: AlertModel) -> bool {
    &&& shows_unit(of.unit, r.unit, r.group_by@)
    &&& shows_trigger(of.trigger, r.trigger)
    &&& shows_cap(of.cap, r.cap)
    &&& shows_dedup(of.dedup, r.dedup)
    &&& shows_suppression(of.suppression, r.suppression)
    &&& shows_guardrail(of.guardrails@, r.guardrail)
    &&& r.correlation is None
}

/// What a module sets for a length of time is this one.
pub open spec fn as_set(m: means::Choice<int>, r: Duration) -> bool {
    m matches means::Choice::Set(n) ==> n == at_most(nanos(r) as int)
}

/// Whether these are the columns of some terms.
pub open spec fn columns_of(m: Seq<means::Term>, r: Seq<String>) -> bool {
    &&& r.len() == m.len()
    &&& forall|i: int| 0 <= i < r.len() ==> #[trigger] m[i] == means::Term::Field(r[i]@, None)
}

/// Whether a backtest runs a rule when its module says, and reads what it says.
pub open spec fn replays_runs(m: means::Schedule, r: Schedule) -> bool {
    match m.timing {
        means::Timing::Every(long) => r matches Schedule::Interval {
            every,
            lookback,
            delay,
            end_inclusive,
            ..
        } && {
            &&& as_set(long, every)
            &&& m.lookback matches Some(back) ==> as_set(back, lookback)
            &&& as_set(m.delay, delay)
            &&& end_inclusive == (m.edges == means::Choice::Set(Edges::Closed))
        },
        means::Timing::Times(all) => all.len() == 1 && match r {
            Schedule::Cron { expression, zone, lookback, delay, .. } => {
                &&& all[0].grammar is Cron || all[0].grammar is Quartz
                &&& expression@ == all[0].text
                &&& all[0].zone matches means::Choice::Set(name) ==> zone@ == name
                &&& m.lookback matches Some(back) ==> as_set(back, lookback)
                &&& as_set(m.delay, delay)
            },
            Schedule::Recurrence { rrule, zone, lookback, delay, .. } => {
                &&& all[0].grammar is Rrule
                &&& rrule@ == all[0].text
                &&& all[0].zone matches means::Choice::Set(name) ==> zone@ == name
                &&& m.lookback matches Some(back) ==> as_set(back, lookback)
                &&& as_set(m.delay, delay)
            },
            _ => false,
        },
        means::Timing::Stream => r matches Schedule::Streaming { delay, .. } && as_set(
            m.delay,
            delay,
        ),
    }
}

/// Whether a backtest raises of a run's rows what the module says.
pub open spec fn replays_alerts(m: means::Alert, r: AlertModel) -> bool {
    &&& match m.unit {
        Counted::Run => r.unit is PerRun,
        Counted::Row => r.unit is PerResult,
        Counted::Event => r.unit is PerEvent,
        Counted::Group => r.unit is PerGroup,
    }
    &&& columns_of(m.group_by, r.group_by@)
    &&& match r.trigger {
        // More rows than none, or a number that nobody states.
        None => m.trigger == (TriggerOp::Gt, means::Choice::Set(0nat)) || m.trigger.1 is Open,
        Some(it) => compares(m.trigger.0, it.comparator) && (m.trigger.1 matches means::Choice::Set(
            n,
        ) ==> n == at_most(it.threshold as int)),
    }
    &&& match (m.cap, r.cap) {
        (None, None) => true,
        (Some(cap), None) => cap.n is Open,
        (Some(cap), Some(it)) => cap.past matches means::Choice::Set(past) && {
            &&& is_past(past, it.past)
            &&& cap.n matches means::Choice::Set(n) ==> is_most(n as int, past, it)
        },
        _ => false,
    }
    &&& match m.dedup {
        None => r.dedup is None,
        Some(means::Dedup::SameEvents(_)) => r.dedup is ByDocument,
        Some(means::Dedup::SameValues(by, _)) => r.dedup matches Dedup::ByColumns(all)
            && columns_of(by, all@),
        Some(means::Dedup::Joins(silent, whole, _)) => r.dedup matches Dedup::OpenSignal {
            keep_alive,
            max_duration,
        } && as_set(silent, keep_alive) && (whole matches Some(whole) ==> as_set(
            whole,
            max_duration,
        )),
    }
    &&& match (m.suppression, r.suppression) {
        (None, None) => true,
        (Some(it), None) => it.2 || it.0 is Open,
        (Some(it), Some(got)) => {
            &&& !it.2
            &&& as_set(it.0, got.duration)
            &&& columns_of(it.1.terms, got.group_by@)
        },
        _ => false,
    }
    &&& match r.guardrail {
        None => m.guardrails.len() == 0 || m.guardrails[0].0 is Open || m.guardrails[0].1 is Open,
        Some(it) => {
            &&& m.guardrails.len() > 0
            &&& m.guardrails[0].0 matches means::Choice::Set(n) ==> it.outcomes == n
            &&& as_set(m.guardrails[0].1, it.per)
            &&& it.verified == (m.guardrails[0].0 is Set && m.guardrails[0].1 is Set)
        },
    }
}

proof fn lemma_lasts(of: Setting<Duration>, m: means::Choice<int>, r: Duration)
    requires
        is_time(of, m),
        lasts(Some(of), r),
    ensures
        as_set(m, r),
{
}

proof fn lemma_columns(of: Seq<String>, m: Seq<means::Term>, r: Seq<String>)
    requires
        are_columns(of, m),
        texts(r) == texts(of),
    ensures
        columns_of(m, r),
{
    assert(r.len() == texts(r).len() && of.len() == texts(of).len());
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] m[i] == means::Term::Field(
        r[i]@,
        None,
    ) by {
        assert(texts(r)[i] == r[i]@ && texts(of)[i] == of[i]@);
    }
}

/// A backtest runs a rule at the times its module says, and each run reads what the
/// module says.
pub proof fn theorem_runs(of: Level, m: means::Schedule, r: Schedule)
    requires
        is_schedule(of.alert.schedule, m),
        shows_runs(of, r),
    ensures
        replays_runs(m, r),
{
}

/// A backtest raises of a run's rows what the module says.
pub proof fn theorem_alerts(of: Alert, m: means::Alert, r: AlertModel)
    requires
        is_alert(of, m),
        shows_alerts(of, r),
    ensures
        replays_alerts(m, r),
{
    if let Of::Group(by) = of.unit {
        lemma_columns(by@, m.group_by, r.group_by@);
    }
    if let (
        Some(Same::Columns(by, _)),
        Some(means::Dedup::SameValues(terms, _)),
        Dedup::ByColumns(all),
    ) = (of.dedup, m.dedup, r.dedup) {
        lemma_columns(by@, terms, all@);
    }
    if let (Some(it), Some(keys), Some(got)) = (of.suppression, m.suppression, r.suppression) {
        lemma_columns(it.by@, keys.1.terms, got.group_by@);
    }
}

} // verus!
