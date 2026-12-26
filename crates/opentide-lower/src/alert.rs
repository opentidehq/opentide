//! The alert level (`specs/mir.md`, "The alert level"): when a rule runs, and
//! what the rows of its query raise.
//!
//! A platform's block says it and not the query, so it is typed here and
//! filled by whoever reads blocks (`opentide-compile`). It stays typed until
//! [`Alert::json`]: a backtest reads the same value that a module is made of.
//!
//! Verus: out of scope (rule 1): each function writes the one key its name says;
//! `opentide_mir::check`, which is proved, refuses whatever is wrong

use std::time::Duration;

use vstd::prelude::*;

use crate::form::{From, Unknown};
#[cfg(verus_keep_ghost)]
use meaning::{is_among, is_column, is_one_of, reads, shown};

use crate::words::{Edges, MissingKey, PastCap, TriggerOp};

pub mod meaning;
mod written;

#[cfg(verus_keep_ghost)]
pub use written::{lemma_rule_around, says_alert};

/// A setting, and who set it.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Setting<T> {
    /// It is this.
    Is(T, From),
    /// The vendor does not say; perhaps what it shows.
    Open(Unknown, Option<T>),
}

#[verus_verify]
impl<T> Setting<T> {
    /// A key of the rule's block says it.
    #[verus_spec(returns Self::Is(value, From::Rule))]
    pub fn rule(value: T) -> Self {
        Self::Is(value, From::Rule)
    }

    /// The platform's default.
    #[verus_spec(returns Self::Is(value, From::Default))]
    pub fn default(value: T) -> Self {
        Self::Is(value, From::Default)
    }

    /// The platform's fixed behaviour.
    #[verus_spec(returns Self::Is(value, From::Engine))]
    pub fn engine(value: T) -> Self {
        Self::Is(value, From::Engine)
    }

    /// Its value, or the example of one that is open.
    #[verus_spec(r =>
        ensures
            r matches Some(value) ==> shown(*self) == Some(*value),
            r is None ==> shown(*self) is None,
    )]
    pub fn value(&self) -> Option<&T> {
        match self {
            Self::Is(value, _) => Some(value),
            Self::Open(_, example) => example.as_ref(),
        }
    }
}

/// The grammar of a calendar's text.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Grammar {
    /// Five fields.
    Cron,
    /// Quartz's six or seven.
    Quartz,
    /// RFC 5545's recurrence rule.
    Rrule,
}

/// The times of a clock that a rule runs at.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Calendar {
    /// Its grammar.
    pub grammar: Grammar,
    /// The expression, as the platform receives it.
    pub text: String,
    /// The zone its times are in: a name, or open.
    pub zone: Result<String, (Unknown, String)>,
    /// The first time a recurrence may give, on the clock of its zone.
    pub start: Option<String>,
}

/// When a rule runs.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum When {
    /// Again after each such time.
    Every(Setting<Duration>),
    /// At the times of a calendar.
    Times(Calendar),
    /// At the arrival of each event of its sources.
    Stream,
}

/// When a rule runs, and what a run reads.
#[verus_verify]
#[derive(Clone)]
pub struct Schedule {
    /// When it runs.
    pub when: When,
    /// How far back a run reads. A rule that is no stream has one.
    pub lookback: Option<Setting<Duration>>,
    /// How long before the run its window ends.
    pub delay: Option<Setting<Duration>>,
    /// What the ends of the window are cut to a multiple of.
    pub snap: Option<Setting<Duration>>,
    /// Which ends belong to the window, where that is not the default.
    pub edges: Option<Edges>,
    /// How much later the same window is read again.
    pub reruns: Vec<Setting<Duration>>,
    /// The time before which it has no runs, as RFC 3339 with `Z`.
    pub begins: Option<String>,
    /// The time after which it has none.
    pub ends: Option<String>,
}

#[verus_verify]
impl Schedule {
    /// One with nothing else to say.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.when == when && r.lookback == lookback,
            r.delay is None && r.snap is None && r.edges is None,
            r.reruns@.len() == 0 && r.begins is None && r.ends is None,
    )]
    pub fn new(when: When, lookback: Option<Setting<Duration>>) -> Self {
        Self {
            when,
            lookback,
            delay: None,
            snap: None,
            edges: None,
            reruns: Vec::new(),
            begins: None,
            ends: None,
        }
    }
}

/// Which days some hours are of.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Days {
    /// Of the week: 1 is Monday.
    Week(Vec<u8>),
    /// Of the month, and whether its last one is among them.
    Month(Vec<u8>, bool),
}

/// Hours in which a run may alert.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hours {
    /// The days they start on.
    pub days: Days,
    /// `08:00`, which is one of them.
    pub from: String,
    /// `17:00`, which is not.
    pub to: String,
    /// Their zone.
    pub zone: String,
}

/// What one alert is of.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unit {
    /// A run.
    Run,
    /// A row.
    Row,
    /// An event.
    Event,
    /// The rows with the same in these columns.
    Group(Vec<String>),
}

/// What happens when an alert is like an earlier one.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Dedup {
    /// One of the same events is not raised again.
    Events,
    /// One of the same in these columns is not, for so long or ever.
    Columns(Vec<String>, Option<Setting<Duration>>),
    /// It joins the one that is open.
    Open {
        /// How long without a match closes it.
        open_for: Setting<Duration>,
        /// How long it stays open at most.
        at_most: Setting<Duration>,
        /// The columns it is open for.
        by: Vec<String>,
    },
}

/// What a suppression stops.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stops {
    /// The alert.
    Alert,
    /// Its notification alone.
    Notification,
}

/// No other alert for a while.
#[verus_verify]
#[derive(Clone)]
pub struct Suppression {
    /// How long.
    pub lasts: Setting<Duration>,
    /// For each value of these columns; for the whole rule where there are none.
    pub by: Vec<String>,
    /// What an alert without one of them is, or that nobody says it.
    pub missing_key: Result<MissingKey, Unknown>,
    /// What it stops.
    pub stops: Stops,
}

/// The most alerts of a run.
#[verus_verify]
#[derive(Clone)]
pub struct Cap {
    /// How many.
    pub n: Setting<u32>,
    /// What becomes of the others.
    pub past: PastCap,
}

/// How many alerts turn a rule off.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Guardrail {
    /// More than this many.
    pub n: Setting<u32>,
    /// In so long.
    pub per: Setting<Duration>,
}

/// The number of rows a trigger compares with: the largest a module can write, where
/// it is more.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Count(pub u64);

/// A rule's alert level.
#[verus_verify]
#[derive(Clone)]
pub struct Alert {
    /// When it runs.
    pub schedule: Schedule,
    /// The hours it may alert in; all of them where it has none.
    pub active: Vec<Hours>,
    /// What an alert is of.
    pub unit: Unit,
    /// What the number of rows has to be, where that is not "more than none".
    pub trigger: Option<(TriggerOp, Setting<Count>)>,
    /// The most alerts of a run.
    pub cap: Option<Cap>,
    /// What happens to an alert like an earlier one.
    pub dedup: Option<Dedup>,
    /// The columns for whose values an alert uses up the rows it was raised of.
    pub consumes: Option<Vec<String>>,
    /// How long no other alert follows.
    pub suppression: Option<Suppression>,
    /// What turns the rule off.
    pub guardrails: Vec<Guardrail>,
    /// What an alert shows, by the profile's names: a column, or a text of the
    /// rule's own.
    pub payload: Vec<(String, Shown)>,
}

/// What an alert shows under a name.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Shown {
    /// A column of its rows.
    Column(String),
    /// A text of the rule.
    Text(String),
    /// A field that the platform cannot reach from the alert: always missing.
    Unreachable,
}

#[verus_verify]
impl Alert {
    /// One with nothing else to say.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.schedule == schedule && r.unit == unit,
            r.active@.len() == 0 && r.trigger is None && r.cap is None && r.dedup is None,
            r.consumes is None && r.suppression is None,
            r.guardrails@.len() == 0 && r.payload@.len() == 0,
    )]
    pub fn new(schedule: Schedule, unit: Unit) -> Self {
        Self {
            schedule,
            active: Vec::new(),
            unit,
            trigger: None,
            cap: None,
            dedup: None,
            consumes: None,
            suppression: None,
            guardrails: Vec::new(),
            payload: Vec::new(),
        }
    }

    /// The columns that it reads of the query's result, each once: a lowering
    /// takes them for columns that the query names.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r@.no_duplicates(),
            forall|name: Seq<char>| #[trigger] is_among(r@, name) <==> reads(*self, name),
    )]
    pub fn columns(&self) -> Vec<&str> {
        let mut all: Vec<&str> = Vec::new();
        if let Unit::Group(by) = &self.unit {
            each_once(&mut all, by);
        }
        match &self.dedup {
            Some(Dedup::Columns(by, _)) => each_once(&mut all, by),
            Some(Dedup::Open { by, .. }) => each_once(&mut all, by),
            Some(Dedup::Events) | None => {}
        }
        if let Some(per) = &self.consumes {
            each_once(&mut all, per);
        }
        if let Some(of) = &self.suppression {
            each_once(&mut all, &of.by);
        }
        proof_decl! { let ghost before = all@; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.payload@.len(),
                all@.no_duplicates(),
                forall|name: Seq<char>| #[trigger] is_among(all@, name) <==> is_among(before, name)
                    || exists|k: int| 0 <= k < i && is_column((#[trigger] self.payload@[k]).1, name),
            decreases self.payload@.len() - i,
        ))]
        while i < self.payload.len() {
            if let Shown::Column(name) = &self.payload[i].1 {
                once(&mut all, name);
            }
            i += 1;
        }
        all
    }
}

/// Puts a name after some others, where it is not among them.
#[verus_spec(
    requires
        old(all)@.no_duplicates(),
    ensures
        final(all)@.no_duplicates(),
        forall|n: Seq<char>| #[trigger] is_among(final(all)@, n) <==> is_among(old(all)@, n) || n == name@,
)]
fn once<'a>(all: &mut Vec<&'a str>, name: &'a str) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == old(all)@,
            all@.no_duplicates(),
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ != name@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == name {
            proof! { assert(all@[i as int]@ == name@); }
            return;
        }
        i += 1;
    }
    all.push(name);
    proof! {
        assert(all@.last()@ == name@);
        assert forall|n: Seq<char>| #[trigger] is_among(all@, n) <==> is_among(old(all)@, n) || n == name@ by {
            if is_among(old(all)@, n) {
                let k = choose|k: int| 0 <= k < old(all)@.len() && (#[trigger] old(all)@[k])@ == n;
                assert(all@[k]@ == n);
            }
            if is_among(all@, n) {
                let k = choose|k: int| 0 <= k < all@.len() && (#[trigger] all@[k])@ == n;
                assert(k < old(all)@.len() ==> old(all)@[k]@ == n);
            }
        }
    }
}

/// The same of several names, in their order.
#[verus_spec(
    requires
        old(all)@.no_duplicates(),
    ensures
        final(all)@.no_duplicates(),
        forall|n: Seq<char>| #[trigger] is_among(final(all)@, n) <==> is_among(old(all)@, n)
            || is_one_of(names@, n),
)]
fn each_once<'a>(all: &mut Vec<&'a str>, names: &'a [String]) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all@.no_duplicates(),
            forall|n: Seq<char>| #[trigger] is_among(all@, n) <==> is_among(old(all)@, n)
                || exists|k: int| 0 <= k < i && (#[trigger] names@[k])@ == n,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        once(all, &names[i]);
        i += 1;
    }
}
