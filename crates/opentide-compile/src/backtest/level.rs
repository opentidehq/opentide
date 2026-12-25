//! The alert level of a rule (`specs/mir.md`, "The alert level"), and the
//! schedule and alert model of a backtest as a view of it (#4523).
//!
//! A platform's file ([`super::extract`]) reads its block once, into a
//! [`Level`]. What a module says of the rule is [`Level::alert`]; what a
//! backtest replays is [`Level::schedule`] and [`Level::model`]. Where a replay
//! knowingly does something else than the rule (consecutive windows for a
//! sliding one), the platform's file changes the view there and says so.
//!
//! Verus: out of scope (rule 1): each field of the view is one field of the level,
//! and the backtests of each platform hold what a replay counts

use std::time::Duration;

use opentide_lower::alert::{
    Alert, Calendar, Dedup as Same, Grammar, Schedule as Timing, Setting, Unit as Of, When,
};
use opentide_lower::words::{Edges, PastCap, TriggerOp};

use super::alert_model::{
    AlertModel, Cap, Comparator, Dedup, Guardrail, Past, Suppression, Trigger, Unit,
};
use super::schedule::{Active, Clock, Schedule};

/// What a rule's block says of when it runs and what it raises.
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

impl Level {
    /// One that says all of its rule.
    #[must_use]
    pub fn new(alert: Alert, clock: Clock) -> Self {
        Self {
            alert,
            clock,
            missing: Vec::new(),
        }
    }

    /// When a backtest runs the rule, and what each run reads.
    #[must_use]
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
        let known = |of: &Option<Setting<Duration>>| {
            of.as_ref()
                .and_then(Setting::value)
                .copied()
                .unwrap_or_default()
        };
        let (lookback, delay, clock) = (known(lookback), known(delay), self.clock);
        match when {
            When::Every(every) => {
                let at = |of: &Option<String>| of.as_ref().and_then(|at| at.parse().ok());
                let active = Active {
                    from: at(begins),
                    to: at(ends),
                };
                Schedule::Interval {
                    every: every.value().copied().unwrap_or_default(),
                    lookback,
                    delay,
                    clock,
                    active: (active != Active::default()).then_some(active),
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
                        start: start.as_ref().and_then(|start| start.parse().ok()),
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
    pub fn model(&self) -> AlertModel {
        let Alert {
            unit,
            trigger,
            cap,
            dedup,
            suppression,
            guardrails,
            ..
        } = &self.alert;
        let (unit, group_by) = match unit {
            Of::Run => (Unit::PerRun, Vec::new()),
            Of::Row => (Unit::PerResult, Vec::new()),
            Of::Event => (Unit::PerEvent, Vec::new()),
            Of::Group(by) => (Unit::PerGroup, by.clone()),
        };
        AlertModel {
            unit,
            group_by,
            trigger: trigger.as_ref().and_then(|(op, count)| {
                Some(Trigger {
                    comparator: comparator(*op),
                    threshold: count.value()?.0,
                })
            }),
            cap: cap.as_ref().and_then(|cap| {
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
                    // The one more alert is not counted in a module's `n`, and is
                    // in the model's.
                    PastCap::Rest | PastCap::All => Cap {
                        n: n.saturating_add(1),
                        past: Past::Summary,
                    },
                })
            }),
            dedup: match dedup {
                None => Dedup::None,
                Some(Same::Events) => Dedup::ByDocument,
                Some(Same::Columns(by, _)) => Dedup::ByColumns(by.clone()),
                Some(Same::Open {
                    open_for, at_most, ..
                }) => Dedup::OpenSignal {
                    keep_alive: open_for.value().copied().unwrap_or_default(),
                    max_duration: at_most.value().copied().unwrap_or_default(),
                },
            },
            suppression: suppression.as_ref().and_then(|of| {
                Some(Suppression {
                    duration: *of.lasts.value()?,
                    group_by: of.by.clone(),
                })
            }),
            guardrail: guardrails.first().and_then(|of| {
                Some(Guardrail {
                    outcomes: *of.n.value()?,
                    per: *of.per.value()?,
                    verified: matches!((&of.n, &of.per), (Setting::Is(..), Setting::Is(..))),
                })
            }),
            correlation: None,
        }
    }
}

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
