//! From rows to alerts, run by run (specs/mir.md, "The alert level" and
//! "Meaning"; specs/backtest.md, "The alert model").

use vstd::multiset::Multiset;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::brought::names_of;
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::formed::alert_parts;
#[cfg(verus_keep_ghost)]
use crate::function::{different, present, sorted};
use crate::keys::*;
use crate::meaning::*;
#[cfg(verus_keep_ghost)]
use crate::module::entry;
use crate::module::{Alert as Rule, Days, Dedup, Keyed, Module, MonthDay, Schedule, Timing};
#[cfg(verus_keep_ghost)]
use crate::nodes::named;
#[cfg(verus_keep_ghost)]
use crate::part::{At, Part, Way, at, part_at};
#[cfg(verus_keep_ghost)]
use crate::text::{civil, date, day_number, digits_value, month_days};
use crate::value::*;
use crate::words::*;

verus! {

/// "Each cut down to a multiple of `snap`."
pub open spec fn snapped(at: int, snap: int) -> int {
    if snap > 0 {
        at / snap * snap
    } else {
        at
    }
}

/// The run at a time: "it reads rows whose `clock` is between [`start` and
/// `end`], of events that had arrived by t".
pub open spec fn run_at(
    t: Trace,
    nth: nat,
    now: int,
    start: Option<int>,
    end: Option<int>,
    edges: Edges,
    started_by: Option<Text>,
) -> Run {
    Run {
        id: match started_by {
            Some(event) => RunId::Of(event),
            None => RunId::Nth(nth),
        },
        now,
        start,
        end,
        edges,
        events: t.events.filter(|v: Event| v.arrived <= now),
        started_by,
    }
}

/// When a run happens, whose window is read, and the event that starts it.
pub ghost struct Moment {
    /// When it runs.
    pub now: int,
    /// The time its window is reckoned from: "a second run with the same
    /// `start` and `end`, that much later".
    pub from: int,
    /// The event.
    pub started_by: Option<Text>,
}

/// Whether a module reads the events of a source: "each event that a `source`
/// or `alerts` node of its module names, whatever filters stand above that
/// node". A term of the alert may hold a node too, in a `scalar`.
pub open spec fn is_read(m: Module, source: Text) -> bool {
    ||| exists|place: At|
        #![trigger at(m, place)]
        at(m, place) is Some && is_named(at(m, place)->0, source)
    ||| m.alert is Some && exists|i: int, way: Way|
        #![trigger part_at(alert_parts(m.alert->0)[i].0, way)]
        0 <= i < alert_parts(m.alert->0).len() && part_at(alert_parts(m.alert->0)[i].0, way) is Some
            && is_named(part_at(alert_parts(m.alert->0)[i].0, way)->0, source)
}

/// Whether a part is a `source` or `alerts` node that names a source.
pub open spec fn is_named(of: Part, source: Text) -> bool {
    of matches Part::Plan(p) && names_of(p) matches Some(names) && named(names, source)
}

/// The moments a schedule runs at, in order.
pub open spec fn moments(m: Module, e: Env, s: Schedule, t: Trace) -> Seq<Moment> {
    let by_time = |a: Moment, b: Moment| numbers(a.now, b.now);
    if !(s.timing is Stream) {
        let of = |from: int|
            seq![Moment { now: from, from, started_by: None }] + s.reruns.map_values(
                |later: crate::module::Choice<int>|
                    Moment { now: from + taken(e, later), from, started_by: None },
            );
        sorted(t.times.map_values(of).flatten(), by_time)
    } else {
        // "A `stream` rule runs at the arrival of each event that a `source` or
        // `alerts` node of its module names […], with t that instant."
        let seen = t.events.filter(
            |v: Event| t.times.len() > 0 && v.arrived <= t.times.last() && is_read(m, v.source),
        );
        sorted(
            seen.map_values(
                |v: Event| Moment { now: v.arrived, from: v.arrived, started_by: Some(v.id) },
            ),
            by_time,
        )
    }
}

/// "Each run fixes `now`, `start` and `end`, and sees the events that had
/// arrived."
pub open spec fn runs(m: Module, t: Trace, e: Env) -> Seq<Run> {
    match m.alert {
        // "A query with no rule around it […] reads all that has arrived, and
        // `start` is `missing`."
        None => if t.times.len() == 0 {
            Seq::empty()
        } else {
            seq![run_at(t, 0, t.times.last(), None, None, Edges::RightOpen, None)]
        },
        Some(rule) => {
            let s = rule.schedule;
            let at = moments(m, e, s, t);
            Seq::new(
                at.len(),
                |i: int|
                    {
                        let end = at[i].from - taken(e, s.delay);
                        let snap = taken(e, s.snap);
                        run_at(
                            t,
                            i as nat,
                            at[i].now,
                            match s.lookback {
                                Some(back) => Some(snapped(end - taken(e, back), snap)),
                                None => None,
                            },
                            Some(snapped(end, snap)),
                            taken(e, s.edges),
                            at[i].started_by,
                        )
                    },
            )
        },
    }
}

/// The world of a run.
pub open spec fn world(m: Module, e: Env, run: Run) -> World {
    World { module: m, env: e, run, left: m.plans.dom().len() }
}

/// The rows of a named plan in a run.
pub open spec fn rows_of(m: Module, plan: Text, e: Env, run: Run) -> Fate<Table> {
    if m.plans.contains_key(plan) {
        let start = Scope::empty(Site { run: run.id, way: seq![Crumb::Plan(plan)] });
        match table(world(m, e, run), m.plans[plan], start) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok(
                match run.started_by {
                    // "And raises only rows that have the new event behind
                    // them."
                    Some(id) => rows.filter(|t: Tuple| t.behind.contains(id)),
                    None => rows,
                },
            ),
        }
    } else {
        Ok(Seq::empty())
    }
}

/// A row as a consumer sees it: what each column holds, without the module's
/// own columns, and without those that are `missing`, which is what a column
/// that is not there is. The order of the columns says nothing.
pub ghost struct Shown {
    /// Its columns.
    pub row: IMap<Text, Value>,
    /// The events behind it.
    pub behind: Set<Text>,
}

/// An alert as a consumer sees it. It does not hold its run, whose events
/// include those that nothing reads.
pub ghost struct Alert {
    /// The time of the run.
    pub at: int,
    /// Its rows, and the events behind each.
    pub rows: Multiset<Shown>,
    /// Its payload.
    pub payload: Record,
}

/// An alert raised, or about to be.
pub ghost struct Raised {
    /// The run that found it.
    pub run: Run,
    /// When it was raised.
    pub at: int,
    /// Its rows.
    pub rows: Table,
    /// "One more alert, which holds the rest or the whole result, and is not
    /// counted in n."
    pub more: bool,
}

/// An alert that matches still join.
pub ghost struct Opened {
    /// Its values of `by`.
    pub key: Seq<Key>,
    /// When it opened.
    pub since: int,
    /// When a match last joined it.
    pub last: int,
}

/// What a run leaves for the next.
pub ghost struct History {
    /// The alerts raised, as a consumer gets them.
    pub raised: Seq<Raised>,
    /// Each alert that was raised, "on its own or inside the one more alert of
    /// a `cap`": what counts as an earlier one.
    pub known: Seq<Raised>,
    /// Those that "wait for a later run".
    pub waiting: Seq<Raised>,
    /// Those that are open.
    pub open: Seq<Opened>,
    /// How many rows each guardrail's plan gave, run by run.
    pub counts: Seq<(int, Seq<nat>)>,
    /// Whether the platform turned the rule off.
    pub off: bool,
}

/// The row an alert's terms read: its first.
pub open spec fn first_row(rows: Table) -> Record {
    if rows.len() == 0 {
        Seq::empty()
    } else {
        rows[0].row
    }
}

/// The scope of an alert's terms.
pub open spec fn alert_scope(run: RunId, n: nat, row: Record) -> Scope {
    Scope { row, ..Scope::empty(Site { run, way: seq![Crumb::Part(n)] }) }
}

/// What the alert's own terms make of a `drop`: they "have no row of a plan to
/// drop, so one that a `drop` stops is `missing`, and the alert stays".
pub open spec fn undropped(of: Fate<Value>) -> Fate<Value> {
    match of {
        Err(Stop::Row) => Ok(Value::Missing),
        of => of,
    }
}

/// A term that nothing drops.
pub open spec fn stays(of: Reads) -> Reads {
    |at: Scope| undropped(of(at))
}

/// Terms that nothing drops.
pub open spec fn all_stay(of: Seq<Reads>) -> Seq<Reads> {
    of.map_values(|f: Reads| stays(f))
}

/// An order whose terms nothing drops.
pub open spec fn order_stays(of: Seq<By>) -> Seq<By> {
    of.map_values(|b: By| By { term: stays(b.term), ..b })
}

/// The world of the run that raised an alert: "what a later run compares with
/// is what these terms gave in the run that raised the alert".
pub open spec fn found_in(w: World, r: Raised) -> World {
    world(w.module, w.env, r.run)
}

/// What an alert's rows give for some terms.
pub open spec fn alert_key(w: World, of: Seq<crate::module::Term>, rows: Table) -> Fate<Seq<Key>> {
    match read_all(all_stay(reads(w, of)), alert_scope(w.run.id, 0, first_row(rows))) {
        Ok(values) => Ok(as_keys(values)),
        Err(stop) => Err(stop),
    }
}

/// Whether an event is read: "once an alert is raised for a key, later runs do
/// not read that key's rows up to the alert's last event".
pub open spec fn consumed(
    w: World,
    per: Seq<crate::module::Term>,
    raised: Seq<Raised>,
    v: Event,
) -> bool {
    is_read(w.module, v.source) && exists|i: int, j: int|
        0 <= i < raised.len() && 0 <= j < w.run.events.len() && {
            let last = #[trigger] w.run.events[j];
            &&& is_read(w.module, last.source)
            &&& behind((#[trigger] raised[i]).rows).contains(last.id)
            &&& v.time <= last.time
            &&& alert_key(found_in(w, raised[i]), per, raised[i].rows) is Ok
            &&& alert_key(found_in(w, raised[i]), per, raised[i].rows) == event_key(w, per, v)
        }
}

/// What an event gives for the terms of `consumes`.
pub open spec fn event_key(w: World, per: Seq<crate::module::Term>, v: Event) -> Fate<Seq<Key>> {
    alert_key(w, per, seq![Tuple { row: crate::nodes::event_row(v), behind: Set::empty() }])
}

/// What `consumes` reads of the events: of "each event the run could read,
/// once the rule has raised an alert".
pub open spec fn event_keys(w: World, rule: Rule, raised: Seq<Raised>) -> Fate<Seq<Seq<Key>>> {
    match rule.consumes {
        Some(per) if raised.len() > 0 => {
            let read = w.run.events.filter(|v: Event| is_read(w.module, v.source));
            each(read.len(), |i: int| event_key(w, per, read[i]))
        },
        _ => Ok(Seq::empty()),
    }
}

/// The run without the events consumed.
pub open spec fn unconsumed(w: World, rule: Rule, raised: Seq<Raised>) -> World {
    match rule.consumes {
        None => w,
        Some(per) => World {
            run: Run {
                events: w.run.events.filter(|v: Event| !consumed(w, per, raised, v)),
                ..w.run
            },
            ..w
        },
    }
}

/// "`op` is `gt`, `ge`, `lt`, `le`, `eq` or `ne`."
pub open spec fn triggers(op: TriggerOp, many: nat, count: nat) -> bool {
    match op {
        TriggerOp::Gt => many > count,
        TriggerOp::Ge => many >= count,
        TriggerOp::Lt => many < count,
        TriggerOp::Le => many <= count,
        TriggerOp::Eq => many == count,
        TriggerOp::Ne => many != count,
    }
}

/// The rows, together when the same events stand behind them.
pub open spec fn by_events(rows: Table) -> Seq<Table>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        with_events(by_events(rows.drop_last()), rows.last())
    }
}

/// A row put with those that have the same events behind them, or by itself.
pub open spec fn with_events(of: Seq<Table>, row: Tuple) -> Seq<Table>
    decreases of.len(),
{
    if of.len() == 0 {
        seq![seq![row]]
    } else if of[0][0].behind == row.behind {
        seq![of[0].push(row)] + of.drop_first()
    } else {
        seq![of[0]] + with_events(of.drop_first(), row)
    }
}

/// What a run's rows would raise: "on the number of the run's rows, or the
/// group's". Only a unit of `run` can raise an alert without a row.
pub open spec fn found(w: World, rule: Rule, rows: Table) -> Fate<Seq<Table>> {
    let (op, count) = (rule.trigger.0, taken(w.env, rule.trigger.1));
    let all = triggers(op, rows.len(), count);
    match rule.unit {
        Unit::Run => Ok(
            if all {
                seq![rows]
            } else {
                Seq::empty()
            },
        ),
        Unit::Row => Ok(
            if all {
                rows.map_values(|t: Tuple| seq![t])
            } else {
                Seq::empty()
            },
        ),
        Unit::Event => Ok(
            if all {
                by_events(rows)
            } else {
                Seq::empty()
            },
        ),
        Unit::Group => {
            let by = KeyedBy {
                terms: reads(w, rule.group_by),
                missing: MissingKey::Same,
                list: ListKey::Whole,
            };
            match grouped_by(by, rows, alert_scope(w.run.id, 1, Seq::empty()), rows.len()) {
                Err(stop) => Err(stop),
                Ok(g) => Ok(
                    g.groups.filter(|g: Group| triggers(op, g.rows.len(), count)).map_values(
                        |g: Group| those(rows, g.rows),
                    ),
                ),
            }
        },
    }
}

/// Whether an alert is the same for `dedup` as an earlier one, `a`, of the run
/// of `u`.
pub open spec fn same_alert(u: World, w: World, dedup: Dedup, a: Table, b: Table) -> bool {
    match dedup {
        Dedup::SameEvents(_) => behind(a) == behind(b),
        Dedup::SameValues(of, _) | Dedup::Joins(_, _, of) => alert_key(u, of, a) is Ok && alert_key(
            u,
            of,
            a,
        ) == alert_key(w, of, b),
    }
}

/// `dedup`, `suppression` and `consumes` read their terms "for each alert a
/// run finds and each that waited for it, before any of them acts", and one
/// that fails fails the run.
pub open spec fn has_keys(w: World, rule: Rule, rows: Table) -> Fate<()> {
    let by_dedup = match rule.dedup {
        Some(Dedup::SameValues(of, _)) | Some(Dedup::Joins(_, _, of)) => alert_key(w, of, rows),
        _ => Ok(Seq::empty()),
    };
    let by_suppression = match rule.suppression {
        Some((_, by, false)) => suppressed_by(w, keyed(w, by), rows),
        // "A `suppression` of notifications reads none."
        _ => Ok(Seq::empty()),
    };
    let by_consumes = match rule.consumes {
        Some(per) => alert_key(w, per, rows),
        None => Ok(Seq::empty()),
    };
    match (by_dedup, by_suppression, by_consumes) {
        (Err(stop), _, _) | (Ok(_), Err(stop), _) | (Ok(_), Ok(_), Err(stop)) => Err(stop),
        _ => Ok(()),
    }
}

/// The same of some alerts.
pub open spec fn all_keyed(w: World, rule: Rule, all: Seq<Table>) -> Fate<Seq<()>> {
    each(all.len(), |i: int| has_keys(w, rule, all[i]))
}

/// The alerts that are none again: "an alert with the same events, or values,
/// as an earlier one, of this run or another, is not raised again". One that
/// waits, `waited`, "has not been raised, but one of a later run that is the
/// same for `dedup` is not raised beside it".
pub open spec fn fresh(
    w: World,
    dedup: Dedup,
    raised: Seq<Raised>,
    waited: Seq<Table>,
    now: Seq<Table>,
) -> Seq<Table>
    decreases now.len(),
{
    if now.len() == 0 {
        now
    } else {
        let (before, last) = (fresh(w, dedup, raised, waited, now.drop_last()), now.last());
        let limit = match dedup {
            Dedup::SameEvents(limit) | Dedup::SameValues(_, limit) => taken_if(w.env, limit),
            Dedup::Joins(..) => None,
        };
        let again = {
            ||| exists|i: int|
                0 <= i < before.len() && same_alert(w, w, dedup, #[trigger] before[i], last)
            ||| exists|i: int|
                0 <= i < waited.len() && same_alert(w, w, dedup, #[trigger] waited[i], last)
            ||| !(dedup is Joins) && exists|i: int|
                0 <= i < raised.len() && same_alert(
                    found_in(w, #[trigger] raised[i]),
                    w,
                    dedup,
                    raised[i].rows,
                    last,
                ) && (limit matches Some(limit) ==> w.run.now < raised[i].at + limit)
        };
        if again {
            before
        } else {
            before.push(last)
        }
    }
}

/// Whether an open alert still takes matches: "until `open_for` passes without
/// one, or `at_most` since it opened".
pub open spec fn takes(e: Env, dedup: Dedup, o: Opened, now: int) -> bool {
    match dedup {
        Dedup::Joins(open_for, at_most, _) => {
            &&& now <= o.last + taken(e, open_for)
            &&& taken_if(e, at_most) matches Some(most) ==> now <= o.since + most
        },
        _ => false,
    }
}

/// The open alerts that still take matches after one match, and whether it
/// joined one. A match opens none: only an alert that is raised does.
pub open spec fn joined_to(e: Env, dedup: Dedup, open: Seq<Opened>, key: Seq<Key>, now: int) -> (
    Seq<Opened>,
    bool,
) {
    let fits = |o: Opened| o.key == key && takes(e, dedup, o, now);
    let still = open.filter(|o: Opened| takes(e, dedup, o, now));
    if exists|i: int| 0 <= i < open.len() && fits(#[trigger] open[i]) {
        (
            still.map_values(
                |o: Opened|
                    if o.key == key {
                        Opened { last: now, ..o }
                    } else {
                        o
                    },
            ),
            true,
        )
    } else {
        (still, false)
    }
}

/// Whether an alert is the same as one that waits, or as one found before it.
pub open spec fn beside(
    w: World,
    dedup: Dedup,
    waited: Seq<Table>,
    before: Seq<Table>,
    last: Table,
) -> bool {
    ||| exists|i: int| 0 <= i < before.len() && same_alert(w, w, dedup, #[trigger] before[i], last)
    ||| exists|i: int| 0 <= i < waited.len() && same_alert(w, w, dedup, #[trigger] waited[i], last)
}

/// The matches that join no open alert and are beside no other, and the alerts
/// that are open still.
pub open spec fn opening(
    w: World,
    dedup: Dedup,
    open: Seq<Opened>,
    waited: Seq<Table>,
    now: Seq<Table>,
) -> Fate<(Seq<Opened>, Seq<Table>)>
    decreases now.len(),
{
    if now.len() == 0 {
        Ok((open, now))
    } else {
        match (opening(w, dedup, open, waited, now.drop_last()), dedup) {
            (Ok((open, before)), Dedup::Joins(_, _, of)) => match alert_key(w, of, now.last()) {
                Err(stop) => Err(stop),
                Ok(key) => {
                    let (open, joins) = joined_to(w.env, dedup, open, key, w.run.now);
                    Ok(
                        (
                            open,
                            if joins || beside(w, dedup, waited, before, now.last()) {
                                before
                            } else {
                                before.push(now.last())
                            },
                        ),
                    )
                },
            },
            (out, _) => out,
        }
    }
}

/// The alerts that are open once some are raised: "only then does it open an
/// alert for `open_for`".
pub open spec fn opened_by(w: World, rule: Rule, open: Seq<Opened>, raised: Seq<Table>) -> Seq<
    Opened,
> {
    match rule.dedup {
        Some(Dedup::Joins(_, _, of)) => open + raised.map_values(
            |rows: Table|
                Opened {
                    key: match alert_key(w, of, rows) {
                        Ok(key) => key,
                        Err(_) => Seq::empty(),
                    },
                    since: w.run.now,
                    last: w.run.now,
                },
        ),
        _ => open,
    }
}

/// The rows of the alerts that wait.
pub open spec fn waiting(h: History) -> Seq<Table> {
    h.waiting.map_values(|r: Raised| r.rows)
}

/// `dedup`: the alerts it leaves, and the open ones.
pub open spec fn deduplicated(w: World, rule: Rule, h: History, now: Seq<Table>) -> Fate<
    (Seq<Opened>, Seq<Table>),
> {
    match rule.dedup {
        None => Ok((h.open, now)),
        Some(dedup) => if dedup is Joins {
            opening(w, dedup, h.open, waiting(h), now)
        } else {
            Ok((h.open, fresh(w, dedup, h.known, waiting(h), now)))
        },
    }
}

/// The keys a suppression knows an alert by; none for one that is not raised
/// at all.
pub open spec fn suppressed_by(w: World, by: KeyedBy, rows: Table) -> Fate<Seq<RowKey>> {
    row_keys(KeyedBy { terms: all_stay(by.terms), ..by }, alert_scope(w.run.id, 2, first_row(rows)))
}

/// Whether an alert shares a suppression key with an earlier one, `a`, of the
/// run of `u`.
pub open spec fn alike(u: World, w: World, by: Keyed, a: Table, b: Table) -> bool {
    match (suppressed_by(u, keyed(u, by), a), suppressed_by(w, keyed(w, by), b)) {
        (Ok(a), Ok(b)) => crate::nodes::share(a, b),
        _ => false,
    }
}

/// The alerts `suppression` lets through. "Whole-rule suppression is decided
/// per run […]. Per-group suppression is decided per alert: within a run, the
/// first alert of a group is raised and the rest of that group are suppressed.
/// A window ends exactly at its start plus `duration`, […] and a suppressed
/// alert never extends it."
pub open spec fn unsuppressed(
    w: World,
    by: Keyed,
    length: int,
    raised: Seq<Raised>,
    now: Seq<Table>,
) -> Seq<Table>
    decreases now.len(),
{
    if now.len() == 0 {
        now
    } else {
        let (before, last) = (unsuppressed(w, by, length, raised, now.drop_last()), now.last());
        let held = {
            ||| exists|i: int|
                0 <= i < raised.len() && w.run.now < (#[trigger] raised[i]).at + length && alike(
                    found_in(w, raised[i]),
                    w,
                    by,
                    raised[i].rows,
                    last,
                )
            ||| by.terms.len() > 0 && exists|i: int|
                0 <= i < before.len() && alike(w, w, by, #[trigger] before[i], last)
        };
        if held || suppressed_by(w, keyed(w, by), last) == Ok::<Seq<RowKey>, Stop>(Seq::empty()) {
            before
        } else {
            before.push(last)
        }
    }
}

/// The same for a rule: `notification` holds back no alert.
pub open spec fn let_through(w: World, rule: Rule, h: History, now: Seq<Table>) -> Seq<Table> {
    match rule.suppression {
        Some((length, by, false)) => unsuppressed(w, by, taken(w.env, length), h.known, now),
        _ => now,
    }
}

/// How many alerts count against a cap already: "with `per` it is n in each
/// such period, counted from the epoch, and not per run".
pub open spec fn counted(e: Env, cap: crate::module::Cap, raised: Seq<Raised>, now: int) -> nat {
    match taken_if(e, cap.per) {
        Some(per) if per > 0 => raised.filter(|r: Raised| !r.more && r.at / per == now / per).len(),
        _ => 0,
    }
}

/// `cap`: the alerts raised, and those that wait. "Past it, the others are
/// lost (`drop`), wait for a later run (`fold`), or are raised as one more
/// alert, which holds the rest (`rest`) or the whole result (`all`)." Last,
/// each alert that is in one of those raised.
pub open spec fn capped(w: World, rule: Rule, h: History, now: Seq<Table>) -> Fate<
    (Seq<(Table, bool)>, Seq<Table>, Seq<Table>),
> {
    let plain = |of: Seq<Table>| of.map_values(|t: Table| (t, false));
    match rule.cap {
        None => Ok((plain(now), Seq::empty(), now)),
        Some(cap) => {
            let (n, had) = (taken(w.env, cap.n), counted(w.env, cap, h.raised, w.run.now));
            let left = if had < n {
                (n - had) as nat
            } else {
                0
            };
            if now.len() <= left {
                Ok((plain(now), Seq::empty(), now))
            } else {
                let heads = now.map_values(
                    |t: Table| Tuple { row: first_row(t), behind: Set::empty() },
                );
                // With no `order`, "the engine picks".
                let order = match cap.order {
                    Some(order) => order_stays(ordering(w, order)),
                    None => Seq::empty(),
                };
                match ordered(
                    w.env,
                    order,
                    heads,
                    all_rows(heads),
                    alert_scope(w.run.id, 3, Seq::empty()),
                ) {
                    Err(stop) => Err(stop),
                    Ok(rows) => {
                        let all = rows.map_values(|p: Placed| now[p.row]);
                        let left = if left <= all.len() {
                            left as int
                        } else {
                            all.len() as int
                        };
                        let kept = plain(all.take(left));
                        let rest = all.skip(left);
                        Ok(
                            match taken(w.env, cap.past) {
                                PastCap::Drop => (kept, Seq::empty(), all.take(left)),
                                PastCap::Fold => (kept, rest, all.take(left)),
                                PastCap::Rest => (
                                    kept.push((rest.flatten(), true)),
                                    Seq::empty(),
                                    all,
                                ),
                                PastCap::All => (
                                    kept.push((all.flatten(), true)),
                                    Seq::empty(),
                                    all,
                                ),
                            },
                        )
                    },
                }
            }
        },
    }
}

/// How many rows each guardrail's plan gives in this run; 0 for one on alerts.
pub open spec fn guarded(w: World, rule: Rule) -> Seq<nat> {
    rule.guardrails.map_values(
        |g: (crate::module::Choice<nat>, crate::module::Choice<int>, Option<Text>)|
            match g.2 {
                None => 0,
                Some(plan) => match rows_of(w.module, plan, w.env, w.run) {
                    Ok(rows) => rows.len(),
                    Err(_) => 0,
                },
            },
    )
}

/// The sum of a guardrail's counts since a time.
pub open spec fn since(counts: Seq<(int, Seq<nat>)>, i: int, from: int) -> nat
    decreases counts.len(),
{
    if counts.len() == 0 {
        0
    } else {
        since(counts.drop_last(), i, from) + if counts.last().0 > from {
            counts.last().1[i]
        } else {
            0
        }
    }
}

/// "More alerts than this, or more rows of the plan `of`, turn the rule off."
pub open spec fn broken(w: World, rule: Rule, h: History) -> bool {
    exists|i: int|
        0 <= i < rule.guardrails.len() && {
            let (n, per, of) = #[trigger] rule.guardrails[i];
            let from = w.run.now - taken(w.env, per);
            taken(w.env, n) < match of {
                None => h.raised.filter(|r: Raised| r.at > from).len(),
                Some(_) => since(h.counts, i, from),
            }
        }
}

/// The second of the day `HH:MM` names.
pub open spec fn second_of(s: Text) -> int {
    if s.len() == 5 {
        (digits_value(s.take(2)) * 3600 + digits_value(s.skip(3)) * 60) as int
    } else {
        0
    }
}

/// Whether hours start on a day of the epoch. "A date that a month does not
/// have is no day of it."
pub open spec fn starts_on(days: Days, day: int) -> bool {
    match days {
        Days::OfWeek(of) => of.contains(((day + 3) % 7 + 1) as nat),
        Days::OfMonth(of) => {
            let (year, month, nth) = date(day);
            ||| of.contains(MonthDay::Nth(nth as nat))
            ||| of.contains(MonthDay::Last) && nth == month_days(year, month)
        },
    }
}

/// Whether a run may alert: "the hours outside which no run alerts". Hours
/// that end no later than they start go on into the next day.
pub open spec fn is_active(rule: Rule, now: int) -> bool {
    match rule.active {
        None => true,
        Some(hours) => exists|i: int|
            0 <= i < hours.len() && {
                let crate::module::Hours { days, from, to, zone } = #[trigger] hours[i];
                let c = civil(zone, now);
                let today = day_number(c.year, c.month, c.day);
                let (from, to) = (second_of(from), second_of(to));
                if from < to {
                    starts_on(days, today) && from <= c.second < to
                } else {
                    ||| starts_on(days, today) && from <= c.second
                    ||| starts_on(days, today - 1) && c.second < to
                }
            },
    }
}

/// What is left after a run that raises some alerts, and lets others wait.
pub open spec fn left_after(
    w: World,
    rule: Rule,
    h: History,
    capped: (Seq<(Table, bool)>, Seq<Table>, Seq<Table>),
    open: Seq<Opened>,
) -> History {
    let raised = |rows: Table, more: bool| Raised { run: w.run, at: w.run.now, rows, more };
    let after = History {
        raised: h.raised + capped.0.map_values(|o: (Table, bool)| raised(o.0, o.1)),
        known: h.known + capped.2.map_values(|rows: Table| raised(rows, false)),
        waiting: capped.1.map_values(|rows: Table| raised(rows, false)),
        open: opened_by(w, rule, open, capped.2),
        counts: h.counts.push((w.run.now, guarded(w, rule))),
        off: false,
    };
    History { off: broken(w, rule, after), ..after }
}

/// What one run adds: "the parts act in this order: `consumes`, `unit` and
/// `trigger`, `dedup`, `suppression`, `cap`, `guardrails`".
pub open spec fn ran(w: World, rule: Rule, h: History) -> Fate<History> {
    match event_keys(w, rule, h.known) {
        Err(stop) => Err(stop),
        Ok(_) => ran_on(unconsumed(w, rule, h.known), rule, h),
    }
}

/// Whether a part of a rule reads a row of an alert.
pub open spec fn reads_a_row(rule: Rule) -> bool {
    let by_dedup = match rule.dedup {
        Some(Dedup::SameValues(..)) | Some(Dedup::Joins(..)) => true,
        _ => false,
    };
    let by_suppression = match rule.suppression {
        Some((_, _, false)) => true,
        _ => false,
    };
    let by_cap = match rule.cap {
        Some(cap) => cap.order is Some,
        None => false,
    };
    rule.consumes is Some || by_dedup || by_suppression || by_cap
}

/// The alerts of a run, each with the row it is known by first: "an alert of
/// several rows is known by one of them, which the engine picks once".
pub open spec fn led(w: World, rule: Rule, now: Seq<Table>) -> Seq<Table> {
    if reads_a_row(rule) {
        let site = alert_scope(w.run.id, 6, Seq::empty()).site;
        now.map(|i: int, rows: Table| shuffled(w.env, site.at(Crumb::Row(i as nat)), rows))
    } else {
        now
    }
}

/// The alerts of a run in the order they are looked at. "A table has no order",
/// so where only one of several alike is raised, "the engine picks" which.
pub open spec fn in_turn(w: World, rule: Rule, now: Seq<Table>) -> Seq<Table> {
    if rule.dedup is Some || rule.suppression matches Some((_, _, false)) {
        shuffled(w.env, alert_scope(w.run.id, 5, Seq::empty()).site, now)
    } else {
        now
    }
}

/// The same, on the events that are not consumed. Outside its hours a rule
/// raises none, and an alert that waits goes on waiting.
pub open spec fn ran_on(w: World, rule: Rule, h: History) -> Fate<History> {
    match rows_of(w.module, entry(), w.env, w.run) {
        Err(stop) => Err(stop),
        Ok(rows) => if is_active(rule, w.run.now) {
            match found(w, rule, rows) {
                Err(stop) => Err(stop),
                Ok(now) => raising(w, rule, h, in_turn(w, rule, led(w, rule, now))),
            }
        } else {
            Ok(idle(w, rule, h))
        },
    }
}

/// What a run outside the rule's hours leaves: it only counts.
pub open spec fn idle(w: World, rule: Rule, h: History) -> History {
    let after = History { counts: h.counts.push((w.run.now, guarded(w, rule))), off: false, ..h };
    History { off: broken(w, rule, after), ..after }
}

/// What the parts make of the alerts a run finds.
pub open spec fn raising(w: World, rule: Rule, h: History, now: Seq<Table>) -> Fate<History> {
    let waited = waiting(h);
    match all_keyed(w, rule, waited + now) {
        Err(stop) => Err(stop),
        Ok(_) => match deduplicated(w, rule, h, now) {
            Err(stop) => Err(stop),
            Ok((open, now)) => {
                // "An alert carried to a later run by a per-run cap passes
                // that run's suppression like any other."
                match capped(w, rule, h, let_through(w, rule, h, waited + now)) {
                    Err(stop) => Err(stop),
                    Ok(out) => Ok(left_after(w, rule, h, out, open)),
                }
            },
        },
    }
}

/// What the first `n` runs leave.
pub open spec fn history(m: Module, rule: Rule, e: Env, all: Seq<Run>, n: nat) -> History
    decreases n,
{
    if n == 0 {
        History {
            raised: Seq::empty(),
            known: Seq::empty(),
            waiting: Seq::empty(),
            open: Seq::empty(),
            counts: Seq::empty(),
            off: false,
        }
    } else {
        let h = history(m, rule, e, all, (n - 1) as nat);
        if h.off {
            h
        } else {
            match ran(world(m, e, all[n - 1]), rule, h) {
                Ok(h) => h,
                Err(Stop::Off) => History { off: true, ..h },
                // "When any part fails the run, the run gives no rows."
                Err(_) => h,
            }
        }
    }
}

/// What a payload's term reads of a row. "`payload` says what an alert shows
/// and not whether there is one, so a term that fails there is `missing`."
pub open spec fn carried_of(w: World, x: crate::module::Term, i: nat, row: Record) -> Value {
    match term(w, x, alert_scope(w.run.id, 4, Seq::empty()).on(i, row)) {
        Ok(v) => v,
        Err(_) => Value::Missing,
    }
}

/// The same of each row, or of none.
pub open spec fn each_carried(w: World, x: crate::module::Term, rows: Table) -> Seq<Value> {
    if rows.len() == 0 {
        seq![carried_of(w, x, 0, Seq::empty())]
    } else {
        Seq::new(rows.len(), |i: int| carried_of(w, x, i as nat, rows[i].row))
    }
}

/// "`payload`: terms over an alert's rows, each giving their different
/// values": the value when there is one, a list of several, and `missing` for
/// none. It "shows its values the same way" as a `group` its keys.
pub open spec fn carried(w: World, x: crate::module::Term, rows: Table) -> Value {
    let kept = different(present(each_carried(w, x, rows)));
    if kept.len() == 0 {
        Value::Missing
    } else {
        with_ints(one(Value::List(kept)))
    }
}

/// A raised alert as a consumer sees it. "[The module's own columns are] never
/// part of a result."
pub open spec fn as_alert(m: Module, rule: Rule, e: Env, r: Raised) -> Alert {
    let w = world(m, e, r.run);
    Alert {
        at: r.run.now,
        rows: shown_rows(r.rows),
        payload: rule.payload.map_values(
            |p: (Text, crate::module::Term)| (p.0, carried(w, p.1, r.rows)),
        ),
    }
}

/// Rows without the module's own columns.
pub open spec fn shown_rows(rows: Table) -> Multiset<Shown> {
    rows.map_values(|t: Tuple| shown(t)).to_multiset()
}

/// A row without them.
pub open spec fn shown(t: Tuple) -> Shown {
    Shown {
        row: IMap::new(
            |c: Text| !own(c) && !(value_at(t.row, c) is Missing),
            |c: Text| value_at(t.row, c),
        ),
        behind: t.behind,
    }
}

/// "A module means a function from a trace and an environment to alerts." A
/// query with no rule around it means its rows: they are those of one alert.
pub open spec fn meaning(m: Module, t: Trace, e: Env) -> Multiset<Alert> {
    let all = runs(m, t, e);
    match m.alert {
        None => if all.len() == 0 {
            Multiset::empty()
        } else {
            match rows_of(m, entry(), e, all[0]) {
                Ok(rows) => Multiset::singleton(
                    Alert { at: all[0].now, rows: shown_rows(rows), payload: Seq::empty() },
                ),
                Err(_) => Multiset::empty(),
            }
        },
        Some(rule) => history(m, rule, e, all, all.len()).raised.map_values(
            |r: Raised| as_alert(m, rule, e, r),
        ).to_multiset(),
    }
}

/// The table of a plan of a module in a run, as a multiset: "a table has no
/// order". A run that fails "gives no rows".
pub open spec fn rows(m: Module, p: crate::module::Plan, e: Env, run: Run) -> Multiset<Tuple> {
    match table(world(m, e, run), p, Scope::empty(Site { run: run.id, way: Seq::empty() })) {
        Ok(rows) => rows.to_multiset(),
        Err(_) => Multiset::empty(),
    }
}

/// The value of a term in a run, or what stops it.
pub open spec fn eval_term(m: Module, x: crate::module::Term, e: Env, run: Run, at: Scope) -> Fate<
    Value,
> {
    term(world(m, e, run), x, at)
}

/// The truth of a predicate in a run, or what stops it.
pub open spec fn eval_pred(
    m: Module,
    p: crate::module::Predicate,
    e: Env,
    run: Run,
    at: Scope,
) -> Fate<crate::truth::Truth> {
    pred(world(m, e, run), p, at)
}

} // verus!
