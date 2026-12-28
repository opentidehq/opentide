//! What a rule's alert level means: the module's alert level, in the words of
//! `opentide-semantics`, for each thing an `Alert` says.
//!
//! It is written from `specs/mir.md` ("The alert level"), key by key. It names no
//! JSON and no function that writes one, so that the proof in [`super`] is not a
//! copy of the code: `is_alert` is what somebody who reads the two side by side
//! has to agree with.
//!
//! Who set a value (`form::From`) is not here, because a module means the
//! same whoever set it.

#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{clock_time, utc_time};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Edges, Grammar as Written, ListKey, TriggerOp, Unit as Counted};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::nanos;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    Alert, Calendar, Cap, Count, Days, Dedup, Grammar, Guardrail, Hours, Schedule, Setting, Shown,
    Stops, Suppression, Unit, When,
};
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;

verus! {

/// The longest time and the largest count that a module is given. A module can hold
/// no more: the specification refuses one that does. What a rule says beyond it is
/// taken as this, 292 years or as many rows, which is opentide's choice.
pub open spec fn most() -> int {
    i64::MAX as int
}

/// A number, or the largest there is.
pub open spec fn at_most(n: int) -> int {
    if n <= most() {
        n
    } else {
        most()
    }
}

/// Something nobody states: any value the key takes, under one name.
pub open spec fn unstated<T>(why: Unknown) -> means::Choice<T> {
    means::Choice::Open(means::Open { id: why.name(), candidates: None })
}

/// A length of time.
pub open spec fn is_time(of: Setting<std::time::Duration>, m: means::Choice<int>) -> bool {
    match of {
        Setting::Is(long, _) => m == means::Choice::Set(at_most(nanos(long) as int)),
        Setting::Open(why, _) => m == unstated::<int>(why),
    }
}

/// A number of alerts.
pub open spec fn is_number(of: Setting<u32>, m: means::Choice<nat>) -> bool {
    match of {
        Setting::Is(n, _) => m == means::Choice::Set(n as nat),
        Setting::Open(why, _) => m == unstated::<nat>(why),
    }
}

/// A number of rows.
pub open spec fn is_count(of: Setting<Count>, m: means::Choice<nat>) -> bool {
    match of {
        Setting::Is(n, _) => m == means::Choice::Set(at_most(n.0 as int) as nat),
        Setting::Open(why, _) => m == unstated::<nat>(why),
    }
}

/// A length of time that a rule need not say, and what it is then.
pub open spec fn is_time_or(
    of: Option<Setting<std::time::Duration>>,
    unsaid: int,
    m: means::Choice<int>,
) -> bool {
    match of {
        Some(of) => is_time(of, m),
        None => m == means::Choice::Set(unsaid),
    }
}

/// One that a rule need not say, and which is none then.
pub open spec fn maybe_time(
    of: Option<Setting<std::time::Duration>>,
    m: Option<means::Choice<int>>,
) -> bool {
    match (of, m) {
        (Some(of), Some(m)) => is_time(of, m),
        (None, None) => true,
        _ => false,
    }
}

/// The columns, in their order, each of the row and of no side of it.
pub open spec fn are_columns(of: Seq<String>, m: Seq<means::Term>) -> bool {
    &&& m.len() == of.len()
    &&& forall|i: int| 0 <= i < of.len() ==> #[trigger] m[i] == means::Term::Field(of[i]@, None)
}

/// A grammar.
pub open spec fn is_grammar(of: Grammar, m: Written) -> bool {
    match of {
        Grammar::Cron => m is Cron,
        Grammar::Quartz => m is Quartz,
        Grammar::Rrule => m is Rrule,
    }
}

/// A calendar: the text as the platform receives it, on the clock of its zone.
pub open spec fn is_calendar(of: Calendar, m: means::Calendar) -> bool {
    &&& is_grammar(of.grammar, m.grammar)
    &&& m.text == of.text@
    &&& m.zone == match of.zone {
        Ok(name) => means::Choice::Set(name@),
        Err((why, _)) => unstated::<Seq<char>>(why),
    }
    &&& match of.start {
        Some(start) => m.start is Some && m.start == clock_time(formal::Json::Str(start@)),
        None => m.start is None,
    }
}

/// A time that a rule need not say.
pub open spec fn maybe_instant(of: Option<String>, m: Option<int>) -> bool {
    match of {
        Some(of) => m is Some && m == utc_time(formal::Json::Str(of@)),
        None => m is None,
    }
}

/// When a rule runs, and what a run reads. What is left out is the default of
/// `specs/mir.md`: a window that ends at the run and is not cut, without its end,
/// or, of a stream, with the event that starts the run.
pub open spec fn is_schedule(of: Schedule, m: means::Schedule) -> bool {
    &&& match of.when {
        When::Every(every) => m.timing matches means::Timing::Every(long) && is_time(every, long),
        When::Times(calendar) => m.timing matches means::Timing::Times(all) && all.len() == 1
            && is_calendar(calendar, all[0]),
        When::Stream => m.timing is Stream,
    }
    &&& maybe_time(of.lookback, m.lookback)
    &&& is_time_or(of.delay, 0, m.delay)
    &&& is_time_or(of.snap, 1, m.snap)
    &&& m.edges == means::Choice::Set(
        match of.edges {
            Some(edges) => edges,
            None => if of.when is Stream {
                Edges::Closed
            } else {
                Edges::RightOpen
            },
        },
    )
    &&& m.reruns.len() == of.reruns@.len()
    &&& forall|i: int| 0 <= i < of.reruns@.len() ==> is_time(of.reruns@[i], #[trigger] m.reruns[i])
    &&& maybe_instant(of.begins, m.begins)
    &&& maybe_instant(of.ends, m.ends)
}

/// The days some hours start on.
pub open spec fn are_days(of: Days, m: means::Days) -> bool {
    match of {
        Days::Week(days) => m matches means::Days::OfWeek(all) && all =~= days@.map_values(
            |day: u8| day as nat,
        ),
        Days::Month(days, last) => m matches means::Days::OfMonth(all) && all =~= days@.map_values(
            |day: u8| means::MonthDay::Nth(day as nat),
        ) + if last {
            seq![means::MonthDay::Last]
        } else {
            Seq::empty()
        },
    }
}

/// Hours in which a run may alert.
pub open spec fn are_hours(of: Hours, m: means::Hours) -> bool {
    &&& are_days(of.days, m.days)
    &&& m.from == of.from@
    &&& m.to == of.to@
    &&& m.zone == of.zone@
}

/// The hours of a rule: a rule with none of its own may alert at any time.
pub open spec fn are_all_hours(of: Seq<Hours>, m: Option<Seq<means::Hours>>) -> bool {
    match m {
        None => of.len() == 0,
        Some(all) => 0 < of.len() == all.len() && forall|i: int|
            0 <= i < of.len() ==> are_hours(of[i], #[trigger] all[i]),
    }
}

/// What an alert is of, and the columns whose values tell its groups apart.
pub open spec fn is_unit(of: Unit, m: Counted, by: Seq<means::Term>) -> bool {
    match of {
        Unit::Run => m is Run && by.len() == 0,
        Unit::Row => m is Row && by.len() == 0,
        Unit::Event => m is Event && by.len() == 0,
        Unit::Group(columns) => m is Group && are_columns(columns@, by),
    }
}

/// What the number of rows has to be: more than none, where the rule does not say.
pub open spec fn is_trigger(
    of: Option<(TriggerOp, Setting<Count>)>,
    m: (TriggerOp, means::Choice<nat>),
) -> bool {
    match of {
        Some((op, count)) => m.0 == op && is_count(count, m.1),
        None => m == (TriggerOp::Gt, means::Choice::Set(0nat)),
    }
}

/// The most alerts of each run. Nothing says which of them come first.
pub open spec fn is_cap(of: Option<Cap>, m: Option<means::Cap>) -> bool {
    match (of, m) {
        (Some(of), Some(m)) => {
            &&& is_number(of.n, m.n)
            &&& m.per is None
            &&& m.order is None
            &&& m.past == means::Choice::Set(of.past)
        },
        (None, None) => true,
        _ => false,
    }
}

/// What happens to an alert like an earlier one.
pub open spec fn is_dedup(of: Option<Dedup>, m: Option<means::Dedup>) -> bool {
    match (of, m) {
        // One of the same events never is again.
        (Some(Dedup::Events), Some(means::Dedup::SameEvents(long))) => long is None,
        (Some(Dedup::Columns(by, lasts)), Some(means::Dedup::SameValues(terms, long))) => {
            are_columns(by@, terms) && maybe_time(lasts, long)
        },
        (
            Some(Dedup::Open { open_for, at_most, by }),
            Some(means::Dedup::Joins(silent, whole, terms)),
        ) => {
            &&& is_time(open_for, silent)
            &&& maybe_time(Some(at_most), whole)
            &&& are_columns(by@, terms)
        },
        (None, None) => true,
        _ => false,
    }
}

/// How long no other alert follows, and for which. One for the whole rule has no
/// key that an alert could lack.
pub open spec fn is_suppression(
    of: Option<Suppression>,
    m: Option<(means::Choice<int>, means::Keyed, bool)>,
) -> bool {
    match (of, m) {
        (Some(of), Some((lasts, keys, notifications))) => {
            &&& is_time(of.lasts, lasts)
            &&& are_columns(of.by@, keys.terms)
            &&& keys.list == means::Choice::Set(ListKey::Whole)
            &&& if of.by@.len() == 0 {
                keys.missing is None
            } else {
                keys.missing == Some(
                    match of.missing_key {
                        Ok(it) => means::Choice::Set(it),
                        Err(why) => unstated(why),
                    },
                )
            }
            &&& notifications == (of.stops is Notification)
        },
        (None, None) => true,
        _ => false,
    }
}

/// What turns the rule off, each counted in alerts.
pub open spec fn are_guardrails(
    of: Seq<Guardrail>,
    m: Seq<(means::Choice<nat>, means::Choice<int>, Option<Seq<char>>)>,
) -> bool {
    &&& m.len() == of.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> is_number(of[i].n, (#[trigger] m[i]).0) && is_time(of[i].per, m[i].1)
            && m[i].2 is None
}

/// What an alert shows under a name.
pub open spec fn is_shown(of: Shown, m: means::Term) -> bool {
    match of {
        Shown::Column(name) => m == means::Term::Field(name@, None),
        Shown::Text(words) => m == means::Term::Const(Value::Str(words@)),
        // "A field that the platform cannot reach from the alert: always missing."
        Shown::Unreachable => m == means::Term::Const(Value::Missing),
    }
}

/// What an alert shows, in the rule's order.
pub open spec fn is_payload(of: Seq<(String, Shown)>, m: Seq<(Seq<char>, means::Term)>) -> bool {
    &&& m.len() == of.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> (#[trigger] m[i]).0 == of[i].0@ && is_shown(of[i].1, m[i].1)
}

/// Whether a module's alert level is the one a rule has.
pub open spec fn is_alert(of: Alert, m: means::Alert) -> bool {
    &&& is_schedule(of.schedule, m.schedule)
    &&& are_all_hours(of.active@, m.active)
    &&& is_unit(of.unit, m.unit, m.group_by)
    &&& is_trigger(of.trigger, m.trigger)
    &&& is_cap(of.cap, m.cap)
    &&& is_dedup(of.dedup, m.dedup)
    &&& match (of.consumes, m.consumes) {
        (Some(per), Some(terms)) => are_columns(per@, terms),
        (None, None) => true,
        _ => false,
    }
    &&& is_suppression(of.suppression, m.suppression)
    &&& are_guardrails(of.guardrails@, m.guardrails)
    &&& is_payload(of.payload@, m.payload)
}

/// What a setting is, or what the vendor shows of one that is open.
pub open spec fn shown<T>(of: Setting<T>) -> Option<T> {
    match of {
        Setting::Is(value, _) => Some(value),
        Setting::Open(_, example) => example,
    }
}

/// Whether a name is one of these.
pub open spec fn is_among(of: Seq<&str>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i])@ == name
}

/// Whether a name is that of one of these columns.
pub open spec fn is_one_of(of: Seq<String>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i])@ == name
}

/// Whether what an alert shows is this column.
pub open spec fn is_column(of: Shown, name: Seq<char>) -> bool {
    of matches Shown::Column(column) && column@ == name
}

/// Whether a rule's alert level reads a column of the query's result.
pub open spec fn reads(of: Alert, name: Seq<char>) -> bool {
    ||| of.unit matches Unit::Group(by) && is_one_of(by@, name)
    ||| of.dedup matches Some(Dedup::Columns(by, _)) && is_one_of(by@, name)
    ||| of.dedup matches Some(Dedup::Open { by, .. }) && is_one_of(by@, name)
    ||| of.consumes matches Some(per) && is_one_of(per@, name)
    ||| of.suppression matches Some(it) && is_one_of(it.by@, name)
    ||| exists|i: int| 0 <= i < of.payload@.len() && is_column((#[trigger] of.payload@[i]).1, name)
}

/// Whether one of some terms is this column.
pub open spec fn has_column(of: Seq<means::Term>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < of.len() && #[trigger] of[i] == means::Term::Field(name, None)
}

/// Whether a module's alert level reads a column of the plan `main`.
pub open spec fn module_reads(m: means::Alert, name: Seq<char>) -> bool {
    ||| has_column(m.group_by, name)
    ||| m.dedup matches Some(means::Dedup::SameValues(by, _)) && has_column(by, name)
    ||| m.dedup matches Some(means::Dedup::Joins(_, _, by)) && has_column(by, name)
    ||| m.consumes matches Some(per) && has_column(per, name)
    ||| m.suppression matches Some(it) && has_column(it.1.terms, name)
    ||| exists|i: int|
        0 <= i < m.payload.len() && (#[trigger] m.payload[i]).1 == means::Term::Field(name, None)
}

proof fn lemma_has_column(of: Seq<String>, m: Seq<means::Term>, name: Seq<char>)
    requires
        are_columns(of, m),
    ensures
        is_one_of(of, name) <==> has_column(m, name),
{
    if is_one_of(of, name) {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i])@ == name;
        assert(m[i] == means::Term::Field(name, None));
    }
    if has_column(m, name) {
        let i = choose|i: int|
            0 <= i < m.len() && #[trigger] m[i] == means::Term::Field(name, None);
        assert(of[i]@ == name);
    }
}

/// The columns that [`Alert::columns`] gives are those that the module's alert
/// level reads.
pub proof fn lemma_reads(of: Alert, m: means::Alert, name: Seq<char>)
    requires
        is_alert(of, m),
    ensures
        reads(of, name) <==> module_reads(m, name),
{
    if let Unit::Group(by) = of.unit {
        lemma_has_column(by@, m.group_by, name);
    }
    match (of.dedup, m.dedup) {
        (Some(Dedup::Columns(by, _)), Some(means::Dedup::SameValues(terms, _))) => {
            lemma_has_column(by@, terms, name);
        },
        (Some(Dedup::Open { by, .. }), Some(means::Dedup::Joins(_, _, terms))) => {
            lemma_has_column(by@, terms, name);
        },
        _ => {},
    }
    if let (Some(per), Some(terms)) = (of.consumes, m.consumes) {
        lemma_has_column(per@, terms, name);
    }
    if let (Some(it), Some(keys)) = (of.suppression, m.suppression) {
        lemma_has_column(it.by@, keys.1.terms, name);
    }
    if exists|i: int| 0 <= i < of.payload@.len() && is_column((#[trigger] of.payload@[i]).1, name) {
        let i = choose|i: int|
            0 <= i < of.payload@.len() && is_column((#[trigger] of.payload@[i]).1, name);
        assert(is_shown(of.payload@[i].1, m.payload[i].1));
    }
    if exists|i: int|
        0 <= i < m.payload.len() && (#[trigger] m.payload[i]).1 == means::Term::Field(name, None) {
        let i = choose|i: int|
            0 <= i < m.payload.len() && (#[trigger] m.payload[i]).1 == means::Term::Field(
                name,
                None,
            );
        assert(is_shown(of.payload@[i].1, m.payload[i].1));
    }
}

} // verus!
