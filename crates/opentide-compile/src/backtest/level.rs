//! The alert level of a rule (`specs/mir.md`, "The alert level"), and the
//! schedule and alert model of a backtest as a view of it (#4523).
//!
//! A platform's file ([`super::extract`]) reads its block once, into a
//! [`Level`]. What a module says of the rule is [`Level::alert`]; what a
//! backtest replays is [`Level::schedule`] and [`Level::model`]. Where a replay
//! knowingly does something else than the rule (consecutive windows for a
//! sliding one), the platform's file changes the view there and says so.
//!
//! That the view is of what the module says is proved ([`meaning`]).

use std::time::Duration;

use jiff::Timestamp;
use jiff::civil::DateTime;
use opentide_lower::alert::{
    Alert, Calendar, Dedup as Same, Grammar, Schedule as Timing, Setting, Stops, Unit as Of, When,
};
use opentide_lower::words::{Edges, PastCap, TriggerOp};
use vstd::prelude::*;

use super::alert_model::{
    AlertModel, Cap, Comparator, Dedup, Guardrail, Past, Suppression, Trigger, Unit,
};
use super::schedule::{Active, Clock, Schedule};
#[cfg(verus_keep_ghost)]
use meaning::{
    compares, instant, lasts, on_a_clock, own, shows_alerts, shows_cap, shows_guardrail,
    shows_runs, shows_suppression, shows_trigger, texts,
};

pub mod meaning;
#[cfg(verus_keep_ghost)]
mod types;

/// What a rule's block says of when it runs and what it raises.
#[verus_verify]
#[derive(Clone)]
pub struct Level {
    /// The alert level of its module.
    pub alert: Alert,
    /// The clock its runs read by: `arrived` is a `clock` of the module's sources.
    pub clock: Clock,
    /// What of the rule [`Self::alert`] does not say, one sentence each. A module
    /// with this alert level would not be the rule while there is one.
    pub missing: Vec<String>,
}

#[verus_verify]
impl Level {
    /// One that says all of its rule.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.alert == alert,
            r.clock == clock,
            r.missing@.len() == 0,
    )]
    pub fn new(alert: Alert, clock: Clock) -> Self {
        Self {
            alert,
            clock,
            missing: Vec::new(),
        }
    }

    /// When a backtest runs the rule, and what each run reads.
    #[must_use]
    #[verus_spec(r =>
        ensures
            shows_runs(*self, r),
    )]
    pub fn schedule(&self) -> Schedule {
        let Timing {
            when,
            lookback,
            delay,
            edges,
            begins,
            ends,
            ..
        } = &self.alert.schedule;
        let lookback = maybe(lookback.as_ref());
        let delay = maybe(delay.as_ref());
        let clock = self.clock;
        match when {
            When::Every(every) => {
                let from = match begins {
                    Some(begins) => read_instant(begins),
                    None => None,
                };
                let to = match ends {
                    Some(ends) => read_instant(ends),
                    None => None,
                };
                Schedule::Interval {
                    every: length(every),
                    lookback,
                    delay,
                    clock,
                    active: if from.is_some() || to.is_some() {
                        Some(Active { from, to })
                    } else {
                        None
                    },
                    mask: None,
                    end_inclusive: matches!(edges, Some(Edges::Closed)),
                }
            }
            When::Times(Calendar {
                grammar,
                text,
                zone,
                start,
            }) => {
                let zone = match zone {
                    Ok(zone) | Err((_, zone)) => zone.clone(),
                };
                match grammar {
                    Grammar::Cron | Grammar::Quartz => Schedule::Cron {
                        expression: text.clone(),
                        zone,
                        lookback,
                        delay,
                        clock,
                    },
                    Grammar::Rrule => Schedule::Recurrence {
                        rrule: text.clone(),
                        zone,
                        start: match start {
                            Some(start) => read_clock(start),
                            None => None,
                        },
                        lookback,
                        delay,
                        clock,
                    },
                }
            }
            When::Stream => Schedule::Streaming { delay, clock },
        }
    }

    /// How a backtest turns a run's rows into alerts. A guardrail is not
    /// verified while its number is open.
    #[must_use]
    #[verus_spec(r =>
        ensures
            shows_alerts(self.alert, r),
    )]
    pub fn model(&self) -> AlertModel {
        let of = &self.alert;
        let (unit, group_by) = match &of.unit {
            Of::Run => (Unit::PerRun, Vec::new()),
            Of::Row => (Unit::PerResult, Vec::new()),
            Of::Event => (Unit::PerEvent, Vec::new()),
            Of::Group(by) => (Unit::PerGroup, names(by)),
        };
        AlertModel {
            unit,
            group_by,
            trigger: trigger(of),
            cap: cap(of),
            dedup: match &of.dedup {
                None => Dedup::None,
                Some(Same::Events) => Dedup::ByDocument,
                Some(Same::Columns(by, _)) => Dedup::ByColumns(names(by)),
                Some(Same::Open {
                    open_for, at_most, ..
                }) => Dedup::OpenSignal {
                    keep_alive: length(open_for),
                    max_duration: length(at_most),
                },
            },
            suppression: suppression(of),
            guardrail: guardrail(of),
            correlation: None,
        }
    }
}

/// A length of time, or what the vendor shows of an open one; none is 0.
#[verus_spec(r =>
    ensures
        lasts(Some(*of), r),
)]
fn length(of: &Setting<Duration>) -> Duration {
    match of.value() {
        Some(long) => *long,
        None => Duration::from_secs(0),
    }
}

/// One that a rule need not say; none is 0.
#[verus_spec(r =>
    ensures
        lasts(own(of), r),
)]
fn maybe(of: Option<&Setting<Duration>>) -> Duration {
    match of {
        Some(of) => length(of),
        None => Duration::from_secs(0),
    }
}

/// The instant that a text names, if any.
// unproved(library): `jiff` reads it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == instant(of@),
)]
fn read_instant(of: &str) -> Option<Timestamp> {
    of.parse().ok()
}

/// The time on a clock that a text names, if any.
// unproved(library): `jiff` reads it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == on_a_clock(of@),
)]
fn read_clock(of: &str) -> Option<DateTime> {
    of.parse().ok()
}

/// The same names, in their order.
#[verus_spec(r =>
    ensures
        texts(r@) == texts(of@),
)]
fn names(of: &[String]) -> Vec<String> {
    let mut r: Vec<String> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@.map(|_i, one: String| &one),
            r@.len() == iter.index(),
            iter.index() <= of@.len(),
            forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i])@ == of@[i]@,
    ))]
    for name in of {
        r.push(name.clone());
    }
    proof! {
        assert(texts(r@) =~= texts(of@));
    }
    r
}

/// What the number of rows has to be.
#[verus_spec(r =>
    ensures
        shows_trigger(of.trigger, r),
)]
fn trigger(of: &Alert) -> Option<Trigger> {
    let Some((op, count)) = &of.trigger else {
        return None;
    };
    Some(Trigger {
        comparator: comparator(*op),
        threshold: count.value()?.0,
    })
}

/// The most alerts of a run, and what happens to the rest.
#[verus_spec(r =>
    ensures
        shows_cap(of.cap, r),
)]
fn cap(of: &Alert) -> Option<Cap> {
    let Some(cap) = &of.cap else {
        return None;
    };
    let n = *cap.n.value()?;
    Some(match cap.past {
        PastCap::Drop => Cap {
            n,
            past: Past::Drop,
        },
        PastCap::Fold => Cap {
            n,
            past: Past::Fold,
        },
        // The one more alert is not counted in a module's `n`, and is in the
        // model's.
        PastCap::Rest | PastCap::All => Cap {
            n: n.saturating_add(1),
            past: Past::Summary,
        },
    })
}

/// How long no other alert follows, and for which. One that holds back
/// notifications alone holds back no alert.
#[verus_spec(r =>
    ensures
        shows_suppression(of.suppression, r),
)]
fn suppression(of: &Alert) -> Option<Suppression> {
    let Some(of) = &of.suppression else {
        return None;
    };
    if matches!(of.stops, Stops::Notification) {
        return None;
    }
    Some(Suppression {
        duration: *of.lasts.value()?,
        group_by: names(&of.by),
    })
}

/// The first number that turns the rule off.
#[verus_spec(r =>
    ensures
        shows_guardrail(of.guardrails@, r),
)]
fn guardrail(of: &Alert) -> Option<Guardrail> {
    if of.guardrails.is_empty() {
        return None;
    }
    let first = &of.guardrails[0];
    Some(Guardrail {
        outcomes: *first.n.value()?,
        per: *first.per.value()?,
        verified: matches!((&first.n, &first.per), (Setting::Is(..), Setting::Is(..))),
    })
}

#[verus_spec(r =>
    ensures
        compares(op, r),
)]
fn comparator(op: TriggerOp) -> Comparator {
    match op {
        TriggerOp::Gt => Comparator::Gt,
        TriggerOp::Ge => Comparator::Ge,
        TriggerOp::Lt => Comparator::Lt,
        TriggerOp::Le => Comparator::Le,
        TriggerOp::Eq => Comparator::Eq,
        TriggerOp::Ne => Comparator::Ne,
    }
}

/// The operator of a trigger, as a module has it.
#[must_use]
#[verus_spec(r =>
    ensures
        compares(r, of),
)]
pub fn operator(of: Comparator) -> TriggerOp {
    match of {
        Comparator::Gt => TriggerOp::Gt,
        Comparator::Ge => TriggerOp::Ge,
        Comparator::Lt => TriggerOp::Lt,
        Comparator::Le => TriggerOp::Le,
        Comparator::Eq => TriggerOp::Eq,
        Comparator::Ne => TriggerOp::Ne,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_lower::alert::Suppression as Quiet;
    use opentide_lower::words::MissingKey;

    #[test]
    fn an_instant_and_a_clock_are_read_as_written() {
        let noon = Timestamp::from_second(1_767_182_400).unwrap();
        assert_eq!(read_instant("2025-12-31T12:00:00Z"), Some(noon));
        assert_eq!(read_instant("2025-12-31T14:00:00+02:00"), Some(noon));
        assert_eq!(read_instant("noon"), None);
        assert_eq!(
            read_clock("2027-03-28T02:30:00"),
            Some(jiff::civil::date(2027, 3, 28).at(2, 30, 0, 0))
        );
        assert_eq!(read_clock("noon"), None);
    }

    #[test]
    fn a_suppression_of_notifications_holds_back_no_alert() {
        let hour = || Setting::rule(Duration::from_secs(3_600));
        let mut alert = Alert::new(Timing::new(When::Every(hour()), None), Of::Run);
        for (stops, held) in [(Stops::Alert, true), (Stops::Notification, false)] {
            alert.suppression = Some(Quiet {
                lasts: hour(),
                by: Vec::new(),
                missing_key: Ok(MissingKey::Alone),
                stops,
            });
            let model = Level::new(alert.clone(), Clock::Event).model();
            assert_eq!(model.suppression.is_some(), held);
        }
    }
}
