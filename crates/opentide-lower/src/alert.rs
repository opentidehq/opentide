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

use crate::form::{Choice, Constant, From, Json, Term, Unknown, Value, int, list, object, text};
use crate::words::{Edges, MissingKey, PastCap, TriggerOp};

pub mod meaning;

/// A setting, and who set it.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Setting<T> {
    /// It is this.
    Is(T, From),
    /// The vendor does not say; perhaps what it shows.
    Open(Unknown, Option<T>),
}

impl<T> Setting<T> {
    /// A key of the rule's block says it.
    pub fn rule(value: T) -> Self {
        Self::Is(value, From::Rule)
    }

    /// The platform's default.
    pub fn default(value: T) -> Self {
        Self::Is(value, From::Default)
    }

    /// The platform's fixed behaviour.
    pub fn engine(value: T) -> Self {
        Self::Is(value, From::Engine)
    }

    /// Its value, or the example of one that is open.
    pub fn value(&self) -> Option<&T> {
        match self {
            Self::Is(value, _) => Some(value),
            Self::Open(_, example) => example.as_ref(),
        }
    }
}

impl<T: Value> Setting<T> {
    fn limit(self) -> Json {
        match self {
            Self::Is(value, from) => crate::form::Limit::by(from, value).json(),
            Self::Open(why, example) => crate::form::Limit::any(&why, example).json(),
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

impl Schedule {
    /// One with nothing else to say.
    #[must_use]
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

impl Alert {
    /// One with nothing else to say.
    #[must_use]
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
    pub fn columns(&self) -> Vec<&str> {
        let mut all: Vec<&str> = Vec::new();
        let grouped = match &self.unit {
            Unit::Group(by) => by.as_slice(),
            Unit::Run | Unit::Row | Unit::Event => &[],
        };
        let same = match &self.dedup {
            Some(Dedup::Columns(by, _) | Dedup::Open { by, .. }) => by.as_slice(),
            Some(Dedup::Events) | None => &[],
        };
        let shown = self.payload.iter().filter_map(|(_, of)| match of {
            Shown::Column(name) => Some(name),
            Shown::Text(_) | Shown::Unreachable => None,
        });
        for name in grouped
            .iter()
            .chain(same)
            .chain(self.consumes.iter().flatten())
            .chain(self.suppression.iter().flat_map(|of| &of.by))
            .chain(shown)
        {
            if !all.contains(&name.as_str()) {
                all.push(name);
            }
        }
        all
    }
}

fn columns(of: &[String]) -> Json {
    list(
        of.iter()
            .map(|name| Term::field(name, None).json())
            .collect(),
    )
}

impl Value for Duration {
    /// The longest a module can write where it is more: no two times of a trace
    /// are further apart.
    fn json(self) -> Json {
        crate::form::Duration(i64::try_from(self.as_nanos()).unwrap_or(i64::MAX)).json()
    }
}

impl Value for Count {
    fn json(self) -> Json {
        int(i64::try_from(self.0).unwrap_or(i64::MAX))
    }
}

impl Value for Calendar {
    fn json(self) -> Json {
        let grammar = match self.grammar {
            Grammar::Cron => "cron",
            Grammar::Quartz => "quartz",
            Grammar::Rrule => "rrule",
        };
        let zone = match self.zone {
            Ok(name) => text(&name),
            Err((why, example)) => {
                crate::form::Limit::<&str>::any(&why, Some(example.as_str())).json()
            }
        };
        let mut of = vec![
            ("in", text(grammar)),
            ("text", text(&self.text)),
            ("zone", zone),
        ];
        if let Some(start) = &self.start {
            of.push(("start", text(start)));
        }
        object(of)
    }
}

impl Value for Schedule {
    fn json(self) -> Json {
        let mut of = vec![match self.when {
            When::Every(every) => ("every", every.limit()),
            When::Times(of) => ("times", list(vec![of.json()])),
            When::Stream => ("stream", crate::form::boolean(true)),
        }];
        let mut put = |key: &'static str, value: Option<Json>| {
            if let Some(value) = value {
                of.push((key, value));
            }
        };
        put("begins", self.begins.as_deref().map(text));
        put("ends", self.ends.as_deref().map(text));
        put("lookback", self.lookback.map(Setting::limit));
        put("delay", self.delay.map(Setting::limit));
        put("snap", self.snap.map(Setting::limit));
        put("edges", self.edges.map(Value::json));
        put(
            "reruns",
            (!self.reruns.is_empty())
                .then(|| list(self.reruns.into_iter().map(Setting::limit).collect())),
        );
        object(of)
    }
}

impl Value for Hours {
    fn json(self) -> Json {
        let numbers = |of: Vec<u8>| of.into_iter().map(|day| int(i64::from(day))).collect();
        let days = match self.days {
            Days::Week(days) => ("days", list(numbers(days))),
            Days::Month(days, last) => {
                let mut dates: Vec<Json> = numbers(days);
                if last {
                    dates.push(text("last"));
                }
                ("dates", list(dates))
            }
        };
        object(vec![
            days,
            ("from", text(&self.from)),
            ("to", text(&self.to)),
            ("zone", text(&self.zone)),
        ])
    }
}

impl Value for Dedup {
    fn json(self) -> Json {
        let ever = || Json {
            at: 0,
            kind: opentide_mir::Kind::Null,
        };
        match self {
            Self::Events => object(vec![("by", text("events")), ("for", ever())]),
            Self::Columns(by, lasts) => object(vec![
                ("by", columns(&by)),
                ("for", lasts.map_or_else(ever, Setting::limit)),
            ]),
            Self::Open {
                open_for,
                at_most,
                by,
            } => object(vec![
                ("open_for", open_for.limit()),
                ("at_most", at_most.limit()),
                ("by", columns(&by)),
            ]),
        }
    }
}

impl Value for Suppression {
    fn json(self) -> Json {
        let missing = match self.missing_key {
            Ok(it) => it.json(),
            Err(why) => Choice::<MissingKey>::any(&why).json(),
        };
        let keyed = !self.by.is_empty();
        let mut of = vec![
            ("for", self.lasts.limit()),
            ("by", columns(&self.by)),
            (
                "what",
                text(match self.stops {
                    Stops::Alert => "alert",
                    Stops::Notification => "notification",
                }),
            ),
        ];
        if keyed {
            of.push(("missing_key", missing));
        }
        object(of)
    }
}

impl Value for Alert {
    fn json(self) -> Json {
        let (unit, by) = match &self.unit {
            Unit::Run => ("run", None),
            Unit::Row => ("row", None),
            Unit::Event => ("event", None),
            Unit::Group(by) => ("group", Some(columns(by))),
        };
        let mut of = vec![("schedule", self.schedule.json()), ("unit", text(unit))];
        let mut put = |key: &'static str, value: Option<Json>| {
            if let Some(value) = value {
                of.push((key, value));
            }
        };
        put("group_by", by);
        put(
            "active",
            (!self.active.is_empty())
                .then(|| list(self.active.into_iter().map(Value::json).collect())),
        );
        put(
            "trigger",
            self.trigger
                .map(|(op, count)| object(vec![("op", op.json()), ("count", count.limit())])),
        );
        put(
            "cap",
            self.cap
                .map(|cap| object(vec![("n", cap.n.limit()), ("past", cap.past.json())])),
        );
        put("dedup", self.dedup.map(Value::json));
        put(
            "consumes",
            self.consumes
                .map(|per| object(vec![("per", columns(&per))])),
        );
        put("suppression", self.suppression.map(Value::json));
        put(
            "guardrails",
            (!self.guardrails.is_empty()).then(|| {
                let one =
                    |of: Guardrail| object(vec![("n", of.n.limit()), ("per", of.per.limit())]);
                list(self.guardrails.into_iter().map(one).collect())
            }),
        );
        put(
            "payload",
            (!self.payload.is_empty()).then(|| {
                let one = |(name, of): (String, Shown)| {
                    let term = match of {
                        Shown::Column(column) => Term::field(&column, None),
                        Shown::Text(words) => Term::constant(Constant::Text(words)),
                        Shown::Unreachable => Term::constant(Constant::Missing),
                    };
                    list(vec![text(&name), term.json()])
                };
                list(self.payload.into_iter().map(one).collect())
            }),
        );
        object(of)
    }
}
