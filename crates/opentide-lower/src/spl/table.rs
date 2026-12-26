//! What is known of the rows between two stages.

use std::collections::BTreeMap;

use crate::form::{Choice, Constant, Order, Plan, Term};
use crate::profile::Profile;
use crate::words::{As, Dir, Place};

/// What a value is, as far as the search's text says.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    /// A field of an event: a text, read as a number where it is one.
    Text,
    /// A number.
    Num,
    /// A time of the module's, which Splunk has as seconds.
    Time,
    /// A text that something made.
    Str,
}

/// A column.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Column {
    pub kind: Kind,
    /// Whether it may have several values.
    pub list: bool,
    /// Whether `eval` made it: `nomv` puts a line feed between the values of
    /// such a list, and what the command that made it says between others'.
    pub evaluated: bool,
}

impl Column {
    pub(super) const TEXT: Self = Self {
        kind: Kind::Text,
        list: true,
        evaluated: false,
    };
    pub(super) const fn one(kind: Kind) -> Self {
        Self {
            kind,
            list: false,
            evaluated: false,
        }
    }
}

/// What `_time` is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Clock {
    /// The event's own.
    Own,
    /// A column, if there is one.
    Column,
    /// Not there.
    Gone,
}

/// The order rows run in.
pub(super) enum Running {
    /// By these keys; `true` is descending.
    By(Vec<(Term, bool)>),
    /// Nobody says.
    Unknown,
}

/// The rows after a stage.
pub(super) struct Table {
    pub plan: Plan,
    pub columns: BTreeMap<String, Column>,
    /// Whether it has no other column.
    pub closed: bool,
    pub clock: Clock,
    pub order: Running,
}

impl Table {
    /// Before the first stage.
    pub(super) fn nothing() -> Self {
        Self {
            plan: Plan::values(Vec::new(), Vec::new()),
            columns: BTreeMap::new(),
            closed: true,
            clock: Clock::Gone,
            order: Running::Unknown,
        }
    }

    /// The events of a source, newest first.
    pub(super) fn events(plan: Plan) -> Self {
        Self {
            plan,
            columns: BTreeMap::new(),
            closed: false,
            clock: Clock::Own,
            order: Running::By(vec![(Term::field("$time", None), true)]),
        }
    }

    /// Rows of which nothing is known.
    pub(super) fn unknown(plan: Plan) -> Self {
        Self {
            plan,
            columns: BTreeMap::new(),
            closed: false,
            clock: Clock::Column,
            order: Running::Unknown,
        }
    }

    /// Rows with these columns.
    // unproved(pending #5244)
    pub(super) fn of(plan: Plan, columns: BTreeMap<String, Column>, order: Running) -> Self {
        let clock = if columns.contains_key("_time") {
            Clock::Column
        } else {
            Clock::Gone
        };
        Self {
            plan,
            columns,
            closed: true,
            clock,
            order,
        }
    }

    /// The same, with another plan.
    pub(super) fn with(self, make: impl FnOnce(Plan) -> Plan) -> Self {
        Self {
            plan: make(self.plan),
            ..self
        }
    }

    /// What is known of a column.
    // unproved(pending #5244)
    pub(super) fn column(&self, name: &str) -> Column {
        match (name, self.clock) {
            ("_time", Clock::Own) => return Column::one(Kind::Time),
            ("_indextime", _) if !self.columns.contains_key(name) && !self.closed => {
                return Column::one(Kind::Time);
            }
            _ => {}
        }
        self.columns.get(name).copied().unwrap_or(Column::TEXT)
    }

    /// Whether rows may have it.
    // unproved(pending #5244)
    pub(super) fn may_have(&self, name: &str) -> bool {
        !self.closed
            || self.columns.contains_key(name)
            || (name == "_time" && self.clock == Clock::Own)
    }

    /// The term that reads a column.
    // unproved(pending #5244)
    pub(super) fn read(&self, name: &str) -> Term {
        match name {
            "_time" if self.clock == Clock::Own => Term::field("$time", None),
            "_indextime" if !self.closed && !self.columns.contains_key(name) => {
                Term::field("$arrived", None)
            }
            _ => Term::field(&own(name), None),
        }
    }

    /// The time a row has, for what goes by time.
    // unproved(pending #5244)
    pub(super) fn time(&self) -> Option<Term> {
        match self.clock {
            Clock::Own => Some(Term::field("$time", None)),
            Clock::Column if self.column("_time").kind == Kind::Time => {
                Some(Term::field("_time", None))
            }
            Clock::Column => Some(moment(Term::field("_time", None))),
            Clock::Gone => None,
        }
    }

    /// A column a stage sets.
    // unproved(pending #5244)
    pub(super) fn set(&mut self, name: &str, column: Column) {
        if name == "_time" {
            self.clock = Clock::Column;
        }
        self.columns.insert(name.to_owned(), column);
    }

    /// A column a stage takes away.
    // unproved(pending #5244)
    pub(super) fn unset(&mut self, name: &str) {
        if name == "_time" {
            self.clock = Clock::Gone;
        }
        self.columns.remove(name);
    }

    /// The order it runs in, for the node that reads it.
    // unproved(pending #5244)
    pub(super) fn running(&self, profile: &Profile) -> Choice<Order> {
        match &self.order {
            Running::By(keys) => Choice::of(ordered(keys.iter().map(|(t, d)| (t.again(), *d)))),
            Running::Unknown => Choice::any(&profile.unknown("order")),
        }
    }

    /// The other way round.
    // unproved(pending #5244)
    pub(super) fn backwards(&self, profile: &Profile) -> Choice<Order> {
        match &self.order {
            Running::By(keys) => Choice::of(ordered(keys.iter().map(|(t, d)| (t.again(), !*d)))),
            Running::Unknown => Choice::any(&profile.unknown("order")),
        }
    }
}

/// A field's name as a module writes it: a `$` at its start is twice there.
// unproved(pending #5244)
pub(super) fn own(name: &str) -> String {
    if name.starts_with('$') {
        format!("${name}")
    } else {
        name.to_owned()
    }
}

/// An order with what lacks a key last.
// unproved(pending #5244)
pub(super) fn ordered(keys: impl Iterator<Item = (Term, bool)>) -> Order {
    Order(
        keys.map(|(by, down)| {
            let dir = if down { Dir::Desc } else { Dir::Asc };
            (by, Choice::of(dir), Choice::of(Place::Last))
        })
        .collect(),
    )
}

/// The time so many seconds are.
pub(super) fn moment(of: Term) -> Term {
    Term::call("cast", vec![of])
        .with("to", As::Time)
        .with("unit", "1s")
}

/// The seconds a time is.
pub(super) fn seconds(of: Term) -> Term {
    Term::call("cast", vec![of])
        .with("to", "real")
        .with("unit", "1s")
}

/// A number, or nothing.
pub(super) fn number(of: Term) -> Term {
    Term::call("cast", vec![of]).with("to", "real")
}

/// A whole number.
pub(super) fn whole(of: i64) -> Term {
    Term::constant(Constant::Int(of))
}

/// A list, or nothing where it has no element: Splunk has no empty list.
// unproved(pending #5244)
pub(super) fn full(list: Term) -> Term {
    let there = crate::form::Predicate::present(list.again());
    Term::choose(vec![(there, list)], None)
}

/// One element of a list, from its end where the number is negative.
pub(super) fn element(list: Term, at: i64) -> Term {
    Term::call("get", vec![list, whole(at)])
}
