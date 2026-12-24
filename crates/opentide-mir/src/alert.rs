//! When a module's rows become alerts, from its JSON: the schedule, and what
//! each run raises.
//!
//! As in `form`, each function reads what the one of its name in
//! `opentide_semantics::form` defines, and is proved to give just that.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, depth, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Choice as Chosen;
use opentide_semantics::words::{Edges, Grammar, PastCap, TriggerOp, Unit};

use crate::form::{columns, is_true, keyed, no_columns, no_terms, none, order, part, says, terms};
use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{json, jsons};
use crate::module::*;
use crate::moment;
use crate::shape::*;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::view::*;

/// A function that reads a part that holds no term, predicate or plan: the
/// same as `part`, with nothing to count.
macro_rules! flat {
    ($(#[$doc:meta])* $name:ident($j:ident) -> $of:ty, $spec:ident, $it:ident => $view:expr, $body:block) => {
        $(#[$doc])*
        #[verus_verify(spinoff_prover)]
        #[verus_spec(r =>
            requires
                sound(*$j),
            ensures
                match r {
                    Ok($it) => form::$spec(json(*$j)) == Some($view),
                    Err(_) => form::$spec(json(*$j)) is None,
                },
        )]
        pub(crate) fn $name($j: &Json) -> Result<$of, Problem> {
            proof! { reveal(form::$spec); }
            $body
        }
    };
}

none! {
    /// No reruns.
    no_reruns -> Choice<i64>, r => spans_of(r)
}
none! {
    /// No guardrails.
    no_guardrails -> (Choice<u64>, Choice<i64>, Option<String>), r => guardrails_of(r)
}

flat! {
    /// A day of the week, 1 for Monday.
    day(j) -> u64, day, it => it as nat, {
        let n = natural(j)?;
        if n == 0 || n > 7 {
            return Err(wrong(j, "a day is 1, for Monday, to 7"));
        }
        Ok(n)
    }
}
list! {
    /// The days of the week an alert is raised on.
    days[]() -> u64, day, |v: formal::Json| form::day(v), j => form::days(json(*j)), v => v as nat, all => counts_of(all)
}

flat! {
    /// A day of the month, or the last.
    month_day(j) -> MonthDay, month_day, it => date_of(it), {
        if says(j, "last") {
            return Ok(MonthDay::Last);
        }
        let n = natural(j)?;
        if n == 0 || n > 31 {
            return Err(wrong(j, "a date is 1 to 31, or `last`"));
        }
        Ok(MonthDay::Nth(n))
    }
}
list! {
    /// The days of the month an alert is raised on.
    dates[]() -> MonthDay, month_day, |v: formal::Json| form::month_day(v), j => form::dates(json(*j)), v => date_of(v), all => dates_of(all)
}
flat! {
    /// The days on which hours start.
    starting_days(j) -> Days, starting_days, it => days_of(it), {
        match (find(j, "days"), find(j, "dates")) {
            (Some(v), None) => Ok(Days::OfWeek(days(v)?)),
            (None, Some(v)) => {
                let all = dates(v)?;
                if all.is_empty() {
                    return Err(wrong(v, "one date at least is expected"));
                }
                Ok(Days::OfMonth(all))
            }
            _ => Err(wrong(j, "hours have `days` or `dates`, and not both")),
        }
    }
}

flat! {
    /// Hours in which runs alert.
    hours(j) -> Hours, hours, it => hours_of(it), {
        keys_of!(exactly, j, "days", "dates", "from", "to", "zone");
        Ok(Hours {
            days: starting_days(j)?,
            from: must!(j, "from", v => name(v)?),
            to: must!(j, "to", v => name(v)?),
            zone: must!(j, "zone", v => name(v)?),
        })
    }
}
list! {
    /// All the hours in which runs alert.
    all_hours[]() -> Hours, hours, |h: formal::Json| form::hours(h),
    j => form::all_hours(json(*j)), v => hours_of(v), all => hours_list_of(all)
}
list! {
    /// How much later the same window is read again.
    reruns[]() -> Choice<i64>, lasting, |l: formal::Json| form::lasting(l),
    j => form::reruns(json(*j)), v => span_of(v), all => spans_of(all)
}

/// A duration that is set.
#[verus_spec(r =>
    ensures
        span_of(r) == Chosen::Set(n as int),
)]
fn fixed(n: i64) -> Choice<i64> {
    Choice::Set(n)
}

flat! {
    /// A time with nothing but `Z` for its zone.
    utc_time(j) -> i64, utc_time, it => it as int, {
        if let Kind::Str(s) = &j.kind {
            if let Some(at) = moment::utc_time(s.as_str()) {
                return Ok(at);
            }
        }
        Err(wrong(j, "a time in UTC between the years 1677 and 2262 is expected, such as `2026-01-01T09:00:00Z`"))
    }
}

flat! {
    /// A time on the clock of a zone that something else names.
    clock_time(j) -> i64, clock_time, it => it as int, {
        if let Kind::Str(s) = &j.kind {
            if let Some(at) = moment::clock_time(s.as_str()) {
                return Ok(at);
            }
        }
        Err(wrong(j, "a time without a zone is expected, such as `2026-01-01T09:00:00`"))
    }
}

flat! {
    /// One of the calendars a rule runs by.
    calendar(j) -> Calendar, calendar, it => calendar_of(it), {
        keys_of!(exactly, j, "in", "text", "zone", "start");
        let grammar = must!(j, "in", v => word::<Grammar>(v)?);
        let text = must!(j, "text", v => name(v)?);
        let zone = must!(j, "zone", v => name_option(v)?);
        let start = may!(j, "start", v => clock_time(v)?);
        if start.is_some() && !matches!(grammar, Grammar::Rrule) {
            return Err(wrong(j, "only an `rrule` has a `start`"));
        }
        Ok(Calendar { grammar, text, zone, start })
    }
}
list! {
    /// The calendars a rule runs by.
    calendars[]() -> Calendar, calendar, |v: formal::Json| form::calendar(v), j => form::calendars(json(*j)), v => calendar_of(v), all => calendars_of(all)
}

flat! {
    /// The times a rule that is no `stream` runs at.
    timing(j) -> Timing, timing, it => timing_of(it), {
        match (find(j, "every"), find(j, "times")) {
            (Some(v), None) => Ok(Timing::Every(lasting(v)?)),
            (None, Some(v)) => {
                let all = calendars(v)?;
                if all.is_empty() {
                    return Err(wrong(v, "one calendar at least is expected"));
                }
                Ok(Timing::Times(all))
            }
            _ => Err(wrong(j, "a schedule has one of `every`, `times` and `stream`")),
        }
    }
}

flat! {
    /// When the plan runs.
    schedule(j) -> Schedule, schedule, it => schedule_of(it), {
        if let Some(stream) = find(j, "stream") {
            keys_of!(exactly, j, "stream", "lookback", "delay", "edges");
            if !is_true(stream) {
                return Err(wrong(stream, "`stream` is true, or left out"));
            }
            return Ok(Schedule {
                timing: Timing::Stream,
                begins: None,
                ends: None,
                lookback: may!(j, "lookback", v => lasting(v)?),
                delay: or!(j, "delay", v => lasting(v)?, fixed(0)),
                snap: fixed(1),
                edges: or!(j, "edges", v => option::<Edges>(v)?, Choice::Set(Edges::Closed)),
                reruns: no_reruns(),
            });
        }
        keys_of!(exactly, j, "every", "times", "begins", "ends", "lookback", "reruns", "delay", "snap", "edges");
        let reruns = match find(j, "reruns") {
            Some(v) => {
                let all = reruns(v)?;
                if all.is_empty() {
                    return Err(wrong(v, "one rerun at least is expected"));
                }
                all
            }
            None => no_reruns(),
        };
        Ok(Schedule {
            timing: timing(j)?,
            begins: may!(j, "begins", v => utc_time(v)?),
            ends: may!(j, "ends", v => utc_time(v)?),
            lookback: Some(must!(j, "lookback", v => lasting(v)?)),
            delay: or!(j, "delay", v => lasting(v)?, fixed(0)),
            snap: or!(j, "snap", v => lasting(v)?, fixed(1)),
            edges: or!(j, "edges", v => option::<Edges>(v)?, Choice::Set(Edges::RightOpen)),
            reruns,
        })
    }
}

flat! {
    /// What the number of rows is compared with, and how.
    trigger(j) -> (TriggerOp, Choice<u64>), trigger, it => (it.0, limit_of(it.1)), {
        keys_of!(exactly, j, "op", "count");
        let op = must!(j, "op", v => word::<TriggerOp>(v)?);
        Ok((op, must!(j, "count", v => count(v)?)))
    }
}

/// "The trigger is more than 0 rows" where nothing says it.
#[verus_spec(r =>
    ensures
        (r.0, limit_of(r.1)) == (TriggerOp::Gt, Chosen::Set(0nat)),
)]
fn any_row() -> (TriggerOp, Choice<u64>) {
    (TriggerOp::Gt, Choice::Set(0))
}

part! {
    /// A cap on alerts.
    cap(j, deep, 6) -> Cap, form::cap(readers(deep as nat), json(*j)), it => cap_of(it), {
        proof! { reveal(form::cap); }
        keys_of!(exactly, j, "n", "per", "order", "past");
        Ok(Cap {
            n: must!(j, "n", v => count(v)?),
            per: may!(j, "per", v => lasting(v)?),
            order: may!(j, "order", v => order(v, deep)?),
            past: must!(j, "past", v => option::<PastCap>(v)?),
        })
    }
}

part! {
    /// Which alert is not raised again.
    dedup(j, deep, 6) -> Dedup, form::dedup(readers(deep as nat), json(*j)), it => dedup_of(it), {
        proof! { reveal(form::dedup); }
        if let Some(open_for) = find(j, "open_for") {
            keys_of!(exactly, j, "open_for", "at_most", "by");
            let open_for = lasting(open_for)?;
            let at_most = may!(j, "at_most", v => lasting(v)?);
            return Ok(Dedup::Joins(open_for, at_most, or!(j, "by", v => terms(v, deep)?, no_terms())));
        }
        keys_of!(exactly, j, "by", "for");
        let long = must!(j, "for", v => match v.kind {
            Kind::Null => None,
            _ => Some(lasting(v)?),
        });
        let by = must!(j, "by", v => v);
        if says(by, "events") {
            return Ok(Dedup::SameEvents(long));
        }
        Ok(Dedup::SameValues(terms(by, deep)?, long))
    }
}

part! {
    /// The key whose rows later runs do not read again.
    consumes(j, deep, 6) -> Vec<Term>, form::consumes(readers(deep as nat), json(*j)), it => terms_of(it), {
        proof! { reveal(form::consumes); }
        keys_of!(exactly, j, "per");
        Ok(must!(j, "per", v => terms(v, deep)?))
    }
}

part! {
    /// For how long an alert holds back the next, by what, and whether only
    /// its notification is held back.
    suppression(j, deep, 6) -> (Choice<i64>, Keyed, bool),
    form::suppression(readers(deep as nat), json(*j)), it => (span_of(it.0), keyed_of(it.1), it.2), {
        proof! {
            reveal(form::suppression);
            reveal(form::keyed_by);
        }
        keys_of!(exactly, j, "by", "missing_key", "what", "for");
        let long = must!(j, "for", v => lasting(v)?);
        let by = keyed(j, must!(j, "by", v => terms(v, deep)?))?;
        let what = must!(j, "what", v => v);
        proof! {
            reveal_strlit("alert");
            reveal_strlit("notification");
        }
        if says(what, "alert") {
            Ok((long, by, false))
        } else if says(what, "notification") {
            Ok((long, by, true))
        } else {
            Err(wrong(what, "`what` is alert or notification"))
        }
    }
}

flat! {
    /// The most alerts, or rows of a plan, in a period.
    guardrail(j) -> (Choice<u64>, Choice<i64>, Option<String>), guardrail,
    it => (limit_of(it.0), span_of(it.1), match it.2 { Some(v) => Some(v.view()), None => None }), {
        keys_of!(exactly, j, "n", "per", "of");
        let n = must!(j, "n", v => count(v)?);
        let per = must!(j, "per", v => lasting(v)?);
        Ok((n, per, may!(j, "of", v => name(v)?)))
    }
}
list! {
    /// All of them.
    guardrails[]() -> (Choice<u64>, Choice<i64>, Option<String>), guardrail, |g: formal::Json| form::guardrail(g),
    j => form::guardrails(json(*j)),
    v => (limit_of(v.0), span_of(v.1), match v.2 { Some(v) => Some(v.view()), None => None }),
    all => guardrails_of(all)
}

flat! {
    /// A limit that no node can state.
    bound(j) -> (String, Choice<Value>), bound, it => (it.0.view(), amount_of(it.1)), {
        keys_of!(exactly, j, "name", "max", "reason", "at");
        if let Some(at) = find(j, "at") {
            span(at)?;
        }
        let name = needed(j, "name")?;
        Ok((name, must!(j, "max", v => amount(v)?)))
    }
}
list! {
    /// All of them.
    bounds[]() -> (String, Choice<Value>), bound, |b: formal::Json| form::bound(b),
    j => form::bounds(json(*j)), v => (v.0.view(), amount_of(v.1)), all => bounds_of(all)
}
none! {
    /// No bounds.
    no_bounds -> (String, Choice<Value>), r => bounds_of(r)
}

verus! {

/// A list is empty when what it was read as is.
proof fn lemma_no_items<T>(j: formal::Json, read: spec_fn(formal::Json) -> Option<T>)
    ensures
        form::all_of(j, read) matches Some(all) ==> (all.len() == 0 <==> j == formal::Json::List(
            Seq::empty(),
        )),
{
    if let formal::Json::List(of) = j {
        if of.len() == 0 {
            assert(of =~= Seq::empty());
        }
    }
}

} // verus!

part! {
    /// When the plan `main` runs and what its rows raise.
    alert(j, deep, 9) -> Alert, form::alert_form(readers(deep as nat), json(*j)), it => alert_of(it), {
        proof! { reveal(form::alert_form); }
        keys_of!(
            exactly, j, "schedule", "active", "unit", "group_by", "trigger", "cap", "dedup", "consumes", "suppression",
            "guardrails", "payload"
        );
        let group_by = match find(j, "group_by") {
            Some(v) => {
                let all = terms(v, deep)?;
                if all.is_empty() {
                    return Err(wrong(v, "one term at least is expected"));
                }
                all
            }
            None => no_terms(),
        };
        let guardrails = match find(j, "guardrails") {
            Some(v) => {
                let all = guardrails(v)?;
                proof! { lemma_no_items(json(*v), |g: formal::Json| form::guardrail(g)); }
                if all.is_empty() {
                    return Err(wrong(v, "one guardrail at least is expected"));
                }
                all
            }
            None => no_guardrails(),
        };
        Ok(Alert {
            schedule: must!(j, "schedule", v => schedule(v)?),
            active: may!(j, "active", v => all_hours(v)?),
            unit: must!(j, "unit", v => word::<Unit>(v)?),
            group_by,
            trigger: or!(j, "trigger", v => trigger(v)?, any_row()),
            cap: may!(j, "cap", v => cap(v, deep)?),
            dedup: may!(j, "dedup", v => dedup(v, deep)?),
            consumes: may!(j, "consumes", v => consumes(v, deep)?),
            suppression: may!(j, "suppression", v => suppression(v, deep)?),
            guardrails,
            payload: or!(j, "payload", v => columns(v, deep)?, no_columns()),
        })
    }
}
