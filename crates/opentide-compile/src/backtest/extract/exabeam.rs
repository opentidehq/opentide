//! Exabeam New-Scale SIEM: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms; RFC 0023 A.10).
//!
//! A correlation rule runs every 4 minutes over 4 minutes, the read ending
//! `delay` before the run (`7m` to `180m`; 7 minutes when null), on
//! `approxLogTime`, which is the event's time. When the block has `schedule`
//! recurrences they are a **mask** over those runs, not a schedule of their
//! own ([`Mask`]): a run is kept when any recurrence names its time. A `delay`
//! outside its range is `validate`'s to report; extraction takes the value as
//! written.
//!
//! The mask's expressions are the block's recurrences, one string each, in
//! the order written, all in UTC (the block's times are UTC). Each is read
//! into a typed value first and written in one canonical form, times as
//! `HH:MMZ` (`8:00Z` becomes `08:00Z`), weekday names in lowercase and month
//! days as numbers; a recurrence that does not read (a `week` or `month`
//! with no days, a time the model refuses, a day that is not a weekday name
//! or a number from 1 to 31) is unsupported, with its path:
//!
//! | `every` | expression |
//! |---------|------------|
//! | `day` | `day 08:00Z-17:00Z` |
//! | `week` | `week monday,friday 08:00Z-17:00Z` |
//! | `month` | `month 1,15,last 08:00Z-17:00Z` (`last` for `last_day: true`) |
//! | `days` | `days monday-friday 08:00Z-17:00Z` |
//!
//! Alert model. A sequence without a `threshold` triggers on every matching
//! event. A `count` threshold (`more_than`) on one sequence is
//! [`Correlation`] with `matches_required` of the count plus one within the
//! threshold's `within`, per `group_by`. Two or more sequences are an ordered
//! [`Correlation`] over `correlation.within`, per `correlation.group_by`.
//! `suppression` (`for`, `group_by`) is [`Suppression`]. Only `outcome` `alert`
//! (the default) or `case` counts, and nothing under `test_mode`, whose default
//! is the **tenant's** (`tenant_setup.test_mode`); those are reported beside
//! the budget ([`Extracted::not_counted`]).
//!
//! A threshold that is not a `count` of more than a whole number, or any
//! threshold beside a correlation, is **unsupported**: a per-group alert with
//! no condition would over-count, which fails a pull request for alerts the
//! rule never raises.
//!
//! What no vendor source confirms is listed in [`Extracted::unverified`]: the
//! guardrail (50 triggers or 500 sequence matches in 5 minutes stops the rule,
//! carried with `verified: false`, so the gate never reports `would_deactivate`
//! for it), and what a recurrence's end and an overnight span (a `from` later
//! than its `to`) mean.

use std::time::Duration;

use opentide_lower::alert::{
    Alert, Days, Guardrail as Limit, Hours, Schedule as Timing, Setting, Stops,
    Suppression as Quiet, Unit as Of, When,
};
use opentide_lower::form::Unknown;
use opentide_schema::objects::platform::exabeam::{
    WEEKDAYS, delay_minutes, duration, recurrence_time_ok,
};

use super::{Extracted, Read, Unsupported, bounded, no_key};
use crate::Json;
use crate::backtest::alert_model::{Correlation, Unit};
#[cfg(test)]
use crate::backtest::alert_model::{Guardrail, Suppression};
use crate::backtest::level::Level;
use crate::backtest::schedule::{Clock, Mask, Schedule};
use crate::exabeam::setup_test_mode;

/// How often a rule runs, and how much each run reads.
const RUN: Duration = Duration::from_mins(4);

/// The delay of a rule that sets none.
const DEFAULT_DELAY: Duration = Duration::from_mins(7);

/// How long Exabeam's search reads back by default (RFC 0023 A.10: 31 days).
const RETENTION: Duration = Duration::from_hours(31 * 24);

/// The triggers in `GUARDRAIL_PER` past which the platform stops a rule
/// (unverified).
const GUARDRAIL_TRIGGERS: u32 = 50;

/// The sequence matches in `GUARDRAIL_PER` past which it does (unverified).
const GUARDRAIL_MATCHES: u32 = 500;

/// The period the guardrail counts over.
const GUARDRAIL_PER: Duration = Duration::from_mins(5);

/// The schedule and alert model of `block`, an Exabeam rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (`test_mode` is read from it).
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
    let delay = delay(block)?;
    let Recurrences {
        expressions,
        hours,
        overnight,
    } = recurrences(block)?;
    let mask = (!expressions.is_empty()).then(|| Mask {
        expressions,
        zone: "UTC".to_owned(),
    });

    let sequences: Vec<&Json> = block
        .get("sequences")
        .and_then(Json::as_array)
        .map(|sequences| sequences.iter().collect())
        .unwrap_or_default();
    if sequences.is_empty() {
        return Err(Unsupported::Kind("sequences is required".to_owned()));
    }

    let mut unverified = Vec::new();
    let mut missing = Vec::new();
    if mask.is_some() {
        missing.push(
            "Exabeam does not say whether a recurrence's `to` is one of its times".to_owned(),
        );
        unverified.push(
            "whether a recurrence's end is inclusive is not confirmed by a vendor source"
                .to_owned(),
        );
    }
    if overnight {
        missing.push(
            "Exabeam does not say what a recurrence is whose `from` is later than its `to`"
                .to_owned(),
        );
        unverified.push(
            "a recurrence whose from is later than its to is read as written (an overnight \
             span); no vendor source confirms it"
                .to_owned(),
        );
    }
    unverified.push(format!(
        "the rule is modelled as stopped past {GUARDRAIL_TRIGGERS} triggers in 5 minutes, which \
         is never reported as would_deactivate; {GUARDRAIL_MATCHES} sequence matches in 5 \
         minutes is not modelled (unverified, RFC 0023 question 16)"
    ));
    let matched = if sequences.len() == 1 {
        single(sequences[0])?
    } else {
        correlated(block, &sequences)?
    };
    let mut timing = Timing::new(
        When::Every(Setting::engine(RUN)),
        Some(Setting::engine(RUN)),
    );
    timing.delay = Some(delay);
    // A row of a query with a threshold or a correlation is one time that it is met.
    let unit = if matched.is_some() {
        Of::Row
    } else {
        Of::Event
    };
    let mut alert = Alert::new(timing, unit);
    alert.active = hours;
    alert.suppression = suppression(block)?;
    alert.guardrails = vec![guardrail()];
    let level = Level {
        missing,
        ..Level::new(alert, Clock::Event)
    };
    let mut model = level.model();
    if let Some((unit, group_by, correlation)) = matched {
        // The simulator's rows are events, which it correlates itself.
        model.unit = unit;
        model.group_by = group_by;
        model.correlation = Some(correlation);
    }
    let mut schedule = level.schedule();
    if let Schedule::Interval { mask: of, .. } = &mut schedule {
        *of = mask;
    }

    Ok(Read {
        extracted: Extracted {
            schedule,
            model,
            retention: Some(RETENTION),
            source_note: None,
            unverified,
            not_counted: not_counted(block, tenant_setup)?,
            append_search: None,
            scope: Vec::new(),
            reads_tenant_default: false,
        },
        level,
    })
}

/// The triggers past which Exabeam stops a rule.
fn guardrail() -> Limit {
    Limit {
        n: Setting::Open(
            Unknown::new(
                "exabeam::triggers",
                "The number of triggers past which Exabeam stops a rule is not confirmed.",
            ),
            Some(GUARDRAIL_TRIGGERS),
        ),
        per: Setting::engine(GUARDRAIL_PER),
    }
}

/// A non-empty string at `key` of `object`.
fn text<'a>(object: &'a Json, key: &str) -> Option<&'a str> {
    object
        .get(key)
        .and_then(Json::as_str)
        .filter(|text| !text.is_empty())
}

/// `written`, a duration in one of `units` (`m`, `h`, `d`, `w`), as a span.
fn span(path: &str, written: &str, units: &str) -> Result<Duration, Unsupported> {
    let (count, unit) = duration(written, units).ok_or_else(|| {
        Unsupported::Kind(format!("{path} {written:?} is not a duration in {units}"))
    })?;
    let unit_seconds: u128 = match unit {
        'm' => 60,
        'h' => 3_600,
        'd' => 86_400,
        _ => 604_800,
    };
    bounded(u128::from(count) * unit_seconds)
        .ok_or_else(|| Unsupported::Kind(format!("{path} {written:?} is too long")))
}

/// The names of a list of fields at `key`, in order.
fn fields(object: &Json, key: &str) -> Vec<String> {
    object
        .get(key)
        .and_then(Json::as_array)
        .map(|items| {
            items
                .iter()
                .filter_map(Json::as_str)
                .filter(|name| !name.is_empty())
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default()
}

/// The block's `delay`: 7 minutes when it is absent, null or empty, else the
/// value as written (an out-of-range one is `validate`'s to report). A value that
/// is not a string, not minutes or hours, or too long to subtract from a time
/// is unsupported.
fn delay(block: &Json) -> Result<Setting<Duration>, Unsupported> {
    let written = match block.get("delay") {
        None | Some(Json::Null) => return Ok(Setting::default(DEFAULT_DELAY)),
        Some(Json::Str(written)) if written.is_empty() => {
            return Ok(Setting::default(DEFAULT_DELAY));
        }
        Some(Json::Str(written)) => written,
        Some(other) => {
            return Err(Unsupported::Kind(format!(
                "delay {} is not a duration in m or h",
                other.to_compact()
            )));
        }
    };
    let minutes = delay_minutes(written).ok_or_else(|| {
        Unsupported::Kind(format!("delay {written:?} is not a duration in m or h"))
    })?;
    bounded(u128::from(minutes) * 60)
        .map(Setting::rule)
        .ok_or_else(|| Unsupported::Kind(format!("delay {written:?} is too long")))
}

/// One recurrence time, `H:MMZ` or `HH:MMZ`, in its canonical form `HH:MMZ`.
fn time(index: usize, key: &str, item: &Json) -> Result<String, Unsupported> {
    let written = text(item, key)
        .ok_or_else(|| Unsupported::Kind(format!("schedule[{index}].{key} is required")))?;
    if !recurrence_time_ok(written) {
        return Err(Unsupported::Kind(format!(
            "schedule[{index}].{key} {written:?} is not a time of day in UTC (08:00Z)"
        )));
    }
    Ok(if written.len() == 5 {
        format!("0{written}")
    } else {
        written.to_owned()
    })
}

/// A weekday name at `key` of a recurrence.
fn weekday<'a>(index: usize, key: &str, item: &'a Json) -> Result<&'a str, Unsupported> {
    let written = text(item, key)
        .ok_or_else(|| Unsupported::Kind(format!("schedule[{index}].{key} is required")))?;
    WEEKDAYS
        .iter()
        .copied()
        .find(|day| *day == written)
        .ok_or_else(|| {
            Unsupported::Kind(format!(
                "schedule[{index}].{key} {written:?} is not a weekday name (monday to sunday)"
            ))
        })
}

/// The `days` of a recurrence: a list of items `read` accepts, or an error
/// naming the item.
fn day_list<T>(
    index: usize,
    item: &Json,
    what: &str,
    read: impl Fn(&Json) -> Option<T>,
) -> Result<Vec<T>, Unsupported> {
    let days = item
        .get("days")
        .and_then(Json::as_array)
        .filter(|days| !days.is_empty())
        .ok_or_else(|| Unsupported::Kind(format!("schedule[{index}].days is required")))?;
    days.iter()
        .enumerate()
        .map(|(at, day)| {
            read(day).ok_or_else(|| {
                Unsupported::Kind(format!(
                    "schedule[{index}].days[{at}] {} is not {what}",
                    day.to_compact()
                ))
            })
        })
        .collect()
}

/// The block's `schedule` recurrences, read.
#[derive(Default)]
struct Recurrences {
    /// As mask expressions (the module's table).
    expressions: Vec<String>,
    /// As the hours of an alert level.
    hours: Vec<Hours>,
    /// Whether any is overnight (`from` later than `to`).
    overnight: bool,
}

/// The number of a weekday's name: 1 is Monday.
fn number(day: &str) -> u8 {
    const NAMES: [&str; 7] = [
        "monday",
        "tuesday",
        "wednesday",
        "thursday",
        "friday",
        "saturday",
        "sunday",
    ];
    (1..=7)
        .zip(NAMES)
        .find(|(_, name)| *name == day)
        .map_or(0, |(number, _)| number)
}

/// The block's `schedule` recurrences.
fn recurrences(block: &Json) -> Result<Recurrences, Unsupported> {
    let Some(items) = block.get("schedule").and_then(Json::as_array) else {
        return Ok(Recurrences::default());
    };
    let mut expressions = Vec::new();
    let mut hours = Vec::new();
    let mut overnight = false;
    for (index, item) in items.iter().enumerate() {
        let from = time(index, "from", item)?;
        let to = time(index, "to", item)?;
        overnight |= from > to;
        let times = format!("{from}-{to}");
        let every = text(item, "every")
            .ok_or_else(|| Unsupported::Kind(format!("schedule[{index}].every is required")))?;
        let (expression, days) = match every {
            "day" => (format!("day {times}"), Days::Week((1..=7).collect())),
            "week" => {
                let days = day_list(index, item, "a weekday name", |day| {
                    let name = day.as_str()?;
                    WEEKDAYS.iter().copied().find(|known| *known == name)
                })?;
                let numbers = days.iter().map(|day| number(day)).collect();
                (
                    format!("week {} {times}", days.join(",")),
                    Days::Week(numbers),
                )
            }
            "month" => {
                let last = item.get("last_day").is_some_and(Json::is_true);
                let days: Vec<u8> = if item.get("days").is_some_and(|d| !d.is_null()) {
                    day_list(index, item, "a day of the month from 1 to 31", |day| {
                        let day = u8::try_from(day.as_i64()?).ok()?;
                        (1..=31).contains(&day).then_some(day)
                    })?
                } else if last {
                    Vec::new()
                } else {
                    return Err(Unsupported::Kind(format!(
                        "schedule[{index}].days is required"
                    )));
                };
                let mut names: Vec<String> = days.iter().map(u8::to_string).collect();
                if last {
                    names.push("last".to_owned());
                }
                (
                    format!("month {} {times}", names.join(",")),
                    Days::Month(days, last),
                )
            }
            "days" => {
                let first = weekday(index, "first", item)?;
                let last = weekday(index, "last", item)?;
                let (from, to) = (number(first), number(last));
                // `friday` to `monday` goes over the end of the week.
                let days = if from <= to {
                    (from..=to).collect()
                } else {
                    (1..=to).chain(from..=7).collect()
                };
                (format!("days {first}-{last} {times}"), Days::Week(days))
            }
            other => {
                return Err(Unsupported::Kind(format!(
                    "schedule[{index}].every {other:?} is not day, week, month or days"
                )));
            }
        };
        expressions.push(expression);
        hours.push(Hours {
            days,
            from: from.trim_end_matches('Z').to_owned(),
            to: to.trim_end_matches('Z').to_owned(),
            zone: "UTC".to_owned(),
        });
    }
    Ok(Recurrences {
        expressions,
        hours,
        overnight,
    })
}

/// The label of the `index`th sequence: its `name`, else `sequence_<n>`.
fn label(sequence: &Json, index: usize) -> String {
    text(sequence, "name").map_or_else(|| format!("sequence_{}", index + 1), str::to_owned)
}

/// A sequence's threshold when it is a `count` of more than a number: the
/// matches it needs per group, and the window. Anything else is `None`.
fn count_threshold(threshold: &Json) -> Option<(u32, &str)> {
    let function = text(threshold, "function")?;
    let operator = text(threshold, "operator")?;
    let within = text(threshold, "within")?;
    if function != "count" || operator != "more_than" {
        return None;
    }
    let more_than = threshold.get("value")?.as_u64()?;
    let needed = u32::try_from(more_than.checked_add(1)?).ok()?;
    Some((needed, within))
}

/// What a threshold says, for a refusal.
fn threshold_text(threshold: &Json) -> String {
    let word = |key: &str| text(threshold, key).unwrap_or("?").to_owned();
    let value = threshold
        .get("value")
        .map_or_else(|| "(none)".to_owned(), Json::to_compact);
    format!(
        "{} {} {} {value} within {}",
        word("function"),
        text(threshold, "field").unwrap_or("events"),
        word("operator"),
        word("within")
    )
}

/// The refusal of a threshold the model cannot carry.
fn unmodelled(index: usize, name: &str, threshold: &Json, why: &str) -> Unsupported {
    Unsupported::Kind(format!(
        "sequences[{index}] {name}: threshold ({}) is not modelled, {why}",
        threshold_text(threshold)
    ))
}

/// How a rule's events are correlated into one alert, and for what.
type Matched = (Unit, Vec<String>, Correlation);

/// The correlation of a rule with one sequence: none without a threshold.
fn single(sequence: &Json) -> Result<Option<Matched>, Unsupported> {
    let Some(threshold) = sequence
        .get("threshold")
        .filter(|threshold| threshold.as_object().is_some())
    else {
        // Without a threshold the rule triggers on every matching event, a
        // `group_by` or not.
        return Ok(None);
    };
    let name = label(sequence, 0);
    let Some((needed, within)) = count_threshold(threshold) else {
        return Err(unmodelled(
            0,
            &name,
            threshold,
            "only a count of more than a whole number is, and a per-group alert without its \
             condition would over-count",
        ));
    };
    let group_by = fields(sequence, "group_by");
    // A threshold per group alerts per group; without a `group_by` the whole
    // rule is the one group and it alerts per run.
    let unit = if group_by.is_empty() {
        Unit::PerRun
    } else {
        Unit::PerGroup
    };
    Ok(Some((
        unit,
        group_by,
        Correlation {
            labels: vec![name],
            within: span("sequences[0].threshold.within", within, "mhd")?,
            matches_required: needed,
            ordered: false,
        },
    )))
}

/// The correlation of a rule with two or more sequences: an ordered correlation.
fn correlated(block: &Json, sequences: &[&Json]) -> Result<Option<Matched>, Unsupported> {
    let correlation = block
        .get("correlation")
        .filter(|correlation| correlation.as_object().is_some())
        .ok_or_else(|| {
            Unsupported::Kind("correlation is required with two or more sequences".to_owned())
        })?;
    let within = text(correlation, "within")
        .ok_or_else(|| Unsupported::Kind("correlation.within is required".to_owned()))?;
    let labels: Vec<String> = sequences
        .iter()
        .enumerate()
        .map(|(index, sequence)| label(sequence, index))
        .collect();
    for (index, (sequence, name)) in sequences.iter().zip(&labels).enumerate() {
        if let Some(threshold) = sequence
            .get("threshold")
            .filter(|threshold| threshold.as_object().is_some())
        {
            return Err(unmodelled(
                index,
                name,
                threshold,
                "not beside a correlation, where the sequence would alert without its condition",
            ));
        }
    }
    Ok(Some((
        Unit::PerGroup,
        fields(correlation, "group_by"),
        Correlation {
            labels,
            within: span("correlation.within", within, "mhd")?,
            matches_required: 1,
            ordered: true,
        },
    )))
}

/// The block's `suppression`.
fn suppression(block: &Json) -> Result<Option<Quiet>, Unsupported> {
    let Some(suppression) = block
        .get("suppression")
        .filter(|suppression| suppression.as_object().is_some())
    else {
        return Ok(None);
    };
    let held = text(suppression, "for")
        .ok_or_else(|| Unsupported::Kind("suppression.for is required".to_owned()))?;
    Ok(Some(Quiet {
        lasts: Setting::rule(span("suppression.for", held, "mhdw")?),
        by: fields(suppression, "group_by"),
        missing_key: Err(no_key("exabeam", "Exabeam")),
        stops: Stops::Alert,
    }))
}

/// Why the rule's triggers are reported beside the budget, when they are:
/// `outcome` `none`, or `test_mode` (the block's, else the tenant's).
fn not_counted(block: &Json, tenant_setup: &Json) -> Result<Option<String>, Unsupported> {
    let mut reasons = Vec::new();
    match text(block, "outcome").unwrap_or("alert") {
        "alert" | "case" => {}
        "none" => reasons.push("outcome is none: the rule raises no alert or case"),
        other => {
            return Err(Unsupported::Kind(format!(
                "outcome {other:?} is not alert, case or none"
            )));
        }
    }
    let test_mode = match block.get("test_mode").and_then(Json::as_bool) {
        Some(test_mode) => test_mode,
        None => setup_test_mode(tenant_setup),
    };
    if test_mode {
        reasons.push("test_mode is on: the rule triggers with no outcome");
    }
    Ok((!reasons.is_empty()).then(|| {
        format!(
            "{}, so its triggers are reported beside the budget",
            reasons.join(" and ")
        )
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
        read(block, tenant_setup).map(|read| read.extracted)
    }
    use crate::backtest::alert_model::Dedup;

    const MINUTE: Duration = Duration::from_mins(1);
    const HOUR: Duration = Duration::from_hours(1);

    fn run(block: &str, setup: &str) -> Result<Extracted, Unsupported> {
        extract(&Json::parse(block).unwrap(), &Json::parse(setup).unwrap())
    }

    fn ok(block: &str) -> Extracted {
        run(block, "null").unwrap()
    }

    fn kind(result: Result<Extracted, Unsupported>) -> String {
        match result {
            Err(Unsupported::Kind(text)) => text,
            other => panic!("expected Unsupported::Kind, got {other:?}"),
        }
    }

    /// One sequence, with `extra` members added to the block.
    fn one(extra: &str) -> Extracted {
        ok(&format!(
            r#"{{"sequences":[{{"query":"a"}}]{}{extra}}}"#,
            if extra.is_empty() { "" } else { "," }
        ))
    }

    fn delay_of(extracted: &Extracted) -> Duration {
        extracted.schedule.delay()
    }

    fn with_delay(delay: &str) -> Result<Extracted, Unsupported> {
        run(
            &format!(r#"{{"sequences":[{{"query":"a"}}],"delay":{delay}}}"#),
            "null",
        )
    }

    fn mask(extracted: &Extracted) -> Option<Mask> {
        match &extracted.schedule {
            Schedule::Interval { mask, .. } => mask.clone(),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_rule_runs_every_four_minutes_over_four_minutes_on_event_time() {
        let extracted = one("");
        assert_eq!(
            extracted.schedule,
            Schedule::Interval {
                every: 4 * MINUTE,
                lookback: 4 * MINUTE,
                delay: 7 * MINUTE,
                clock: Clock::Event,
                active: None,
                mask: None,
                end_inclusive: false,
            }
        );
        assert_eq!(extracted.retention, Some(Duration::from_hours(31 * 24)));
        assert_eq!(extracted.source_note, None);
        assert_eq!(extracted.append_search, None);
    }

    #[test]
    fn a_null_or_absent_delay_is_seven_minutes() {
        assert_eq!(delay_of(&one("")), 7 * MINUTE);
        assert_eq!(delay_of(&with_delay("null").unwrap()), 7 * MINUTE);
        assert_eq!(delay_of(&with_delay(r#""""#).unwrap()), 7 * MINUTE);
    }

    #[test]
    fn a_delay_is_read_at_each_edge_of_its_range() {
        assert_eq!(delay_of(&with_delay(r#""7m""#).unwrap()), 7 * MINUTE);
        assert_eq!(delay_of(&with_delay(r#""8m""#).unwrap()), 8 * MINUTE);
        assert_eq!(delay_of(&with_delay(r#""180m""#).unwrap()), 180 * MINUTE);
        assert_eq!(delay_of(&with_delay(r#""3h""#).unwrap()), 3 * HOUR);
    }

    #[test]
    fn a_delay_out_of_range_is_taken_as_written_for_validate_to_report() {
        assert_eq!(delay_of(&with_delay(r#""6m""#).unwrap()), 6 * MINUTE);
        assert_eq!(delay_of(&with_delay(r#""181m""#).unwrap()), 181 * MINUTE);
        assert_eq!(delay_of(&with_delay(r#""4h""#).unwrap()), 4 * HOUR);
    }

    #[test]
    fn a_delay_that_is_not_minutes_or_hours_is_unsupported() {
        for written in ["90s", "1d", "soon", "-5m", "0m"] {
            assert_eq!(
                kind(with_delay(&format!("\"{written}\""))),
                format!("delay \"{written}\" is not a duration in m or h"),
                "{written}"
            );
        }
    }

    #[test]
    fn no_schedule_recurrences_is_no_mask() {
        assert_eq!(mask(&one("")), None);
        assert_eq!(mask(&one(r#""schedule":[]"#)), None);
        assert_eq!(mask(&one(r#""schedule":null"#)), None);
    }

    #[test]
    fn a_daily_recurrence_is_a_mask_in_utc() {
        let extracted = one(r#""schedule":[{"every":"day","from":"08:00Z","to":"17:00Z"}]"#);
        assert_eq!(
            mask(&extracted),
            Some(Mask {
                expressions: vec!["day 08:00Z-17:00Z".to_owned()],
                zone: "UTC".to_owned()
            })
        );
        // The mask thins the runs; it does not change them.
        assert_eq!(extracted.schedule.every(), Some(4 * MINUTE));
        assert_eq!(extracted.schedule.lookback(), 4 * MINUTE);
    }

    #[test]
    fn a_recurrence_missing_a_part_or_of_an_unknown_kind_is_unsupported() {
        for (item, reason) in [
            (
                r#"{"every":"day","to":"17:00Z"}"#,
                "schedule[0].from is required",
            ),
            (
                r#"{"every":"day","from":"08:00Z"}"#,
                "schedule[0].to is required",
            ),
            (
                r#"{"from":"08:00Z","to":"17:00Z"}"#,
                "schedule[0].every is required",
            ),
            (
                r#"{"every":"days","from":"08:00Z","to":"17:00Z","last":"friday"}"#,
                "schedule[0].first is required",
            ),
            (
                r#"{"every":"days","from":"08:00Z","to":"17:00Z","first":"monday"}"#,
                "schedule[0].last is required",
            ),
            (
                r#"{"every":"year","from":"08:00Z","to":"17:00Z"}"#,
                "schedule[0].every \"year\" is not day, week, month or days",
            ),
        ] {
            assert_eq!(
                kind(run(
                    &format!(r#"{{"sequences":[{{"query":"a"}}],"schedule":[{item}]}}"#),
                    "null"
                )),
                reason,
                "{item}"
            );
        }
    }

    #[test]
    fn a_sequence_without_a_threshold_triggers_on_every_matching_event() {
        let model = one("").model;
        assert_eq!(model.unit, Unit::PerEvent);
        assert_eq!(model.correlation, None);
        assert_eq!(model.trigger, None);
        assert_eq!(model.cap, None);
        assert_eq!(model.dedup, Dedup::None);
    }

    #[test]
    fn a_group_by_without_a_threshold_still_triggers_on_every_event() {
        let extracted = ok(r#"{"sequences":[{"query":"a","group_by":["user"]}]}"#);
        assert_eq!(extracted.model.unit, Unit::PerEvent);
        assert!(extracted.model.group_by.is_empty());
    }

    fn threshold(function: &str, operator: &str, value: &str, within: &str) -> Extracted {
        ok(&format!(
            r#"{{"sequences":[{{"query":"a","name":"burst","group_by":["user","host"],"threshold":{{"function":"{function}","operator":"{operator}","value":{value},"within":"{within}"}}}}]}}"#
        ))
    }

    #[test]
    fn a_count_of_more_than_n_needs_n_plus_one_matches_per_group_within_the_window() {
        for (value, needed) in [(0_u32, 1_u32), (1, 2), (4, 5), (49, 50)] {
            let model = threshold("count", "more_than", &value.to_string(), "10m").model;
            assert_eq!(model.unit, Unit::PerGroup, "{value}");
            assert_eq!(model.group_by, ["user", "host"], "{value}");
            assert_eq!(
                model.correlation,
                Some(Correlation {
                    labels: vec!["burst".to_owned()],
                    within: 10 * MINUTE,
                    matches_required: needed,
                    ordered: false
                }),
                "{value}"
            );
        }
    }

    #[test]
    fn the_threshold_window_is_in_minutes_hours_or_days() {
        for (within, span) in [("30m", 30 * MINUTE), ("2h", 2 * HOUR), ("1d", 24 * HOUR)] {
            let model = threshold("count", "more_than", "3", within).model;
            assert_eq!(model.correlation.map(|c| c.within), Some(span), "{within}");
        }
    }

    #[test]
    fn a_threshold_window_in_weeks_is_unsupported() {
        let result = run(
            r#"{"sequences":[{"query":"a","threshold":{"function":"count","operator":"more_than","value":3,"within":"1w"}}]}"#,
            "null",
        );
        assert_eq!(
            kind(result),
            "sequences[0].threshold.within \"1w\" is not a duration in mhd"
        );
    }

    #[test]
    fn a_nameless_sequence_is_labelled_by_its_position() {
        let extracted = ok(
            r#"{"sequences":[{"query":"a","threshold":{"function":"count","operator":"more_than","value":2,"within":"5m"}}]}"#,
        );
        assert_eq!(
            extracted.model.correlation.map(|c| c.labels),
            Some(vec!["sequence_1".to_owned()])
        );
    }

    fn two(extra: &str) -> Result<Extracted, Unsupported> {
        run(
            &format!(
                r#"{{"sequences":[{{"query":"a","name":"first"}},{{"query":"b"}}],"correlation":{{"within":"1h","group_by":["user"]}}{extra}}}"#
            ),
            "null",
        )
    }

    #[test]
    fn two_sequences_are_an_ordered_correlation_over_the_correlation_window() {
        let model = two("").unwrap().model;
        assert_eq!(model.unit, Unit::PerGroup);
        assert_eq!(model.group_by, ["user"]);
        assert_eq!(
            model.correlation,
            Some(Correlation {
                labels: vec!["first".to_owned(), "sequence_2".to_owned()],
                within: HOUR,
                matches_required: 1,
                ordered: true
            })
        );
    }

    #[test]
    fn three_sequences_have_three_labels() {
        let extracted = ok(
            r#"{"sequences":[{"query":"a"},{"query":"b"},{"query":"c","name":"last"}],"correlation":{"within":"90m"}}"#,
        );
        let correlation = extracted.model.correlation.unwrap();
        assert_eq!(correlation.labels, ["sequence_1", "sequence_2", "last"]);
        assert_eq!(correlation.within, 90 * MINUTE);
        assert!(extracted.model.group_by.is_empty());
    }

    #[test]
    fn two_sequences_without_a_correlation_are_unsupported() {
        assert_eq!(
            kind(run(
                r#"{"sequences":[{"query":"a"},{"query":"b"}]}"#,
                "null"
            )),
            "correlation is required with two or more sequences"
        );
        assert_eq!(
            kind(run(
                r#"{"sequences":[{"query":"a"},{"query":"b"}],"correlation":{}}"#,
                "null"
            )),
            "correlation.within is required"
        );
    }

    #[test]
    fn no_sequences_is_unsupported() {
        assert_eq!(kind(run(r#"{}"#, "null")), "sequences is required");
        assert_eq!(
            kind(run(r#"{"sequences":[]}"#, "null")),
            "sequences is required"
        );
    }

    #[test]
    fn suppression_is_whole_rule_or_per_group_for_the_duration() {
        assert_eq!(one("").model.suppression, None);
        assert_eq!(
            one(r#""suppression":{"for":"30m"}"#).model.suppression,
            Some(Suppression {
                duration: 30 * MINUTE,
                group_by: Vec::new()
            })
        );
        assert_eq!(
            one(r#""suppression":{"for":"2h","group_by":["user","host"]}"#)
                .model
                .suppression,
            Some(Suppression {
                duration: 2 * HOUR,
                group_by: vec!["user".to_owned(), "host".to_owned()]
            })
        );
    }

    #[test]
    fn suppression_takes_days_and_weeks_too() {
        for (held, span) in [
            ("1d", Duration::from_hours(24)),
            ("2w", Duration::from_hours(14 * 24)),
        ] {
            let model = one(&format!(r#""suppression":{{"for":"{held}"}}"#)).model;
            assert_eq!(model.suppression.map(|s| s.duration), Some(span), "{held}");
        }
    }

    #[test]
    fn a_suppression_that_is_missing_or_not_a_duration_is_unsupported() {
        for (extra, reason) in [
            (
                r#""suppression":{}"#,
                "suppression.for is required".to_owned(),
            ),
            (
                r#""suppression":{"for":"1y"}"#,
                "suppression.for \"1y\" is not a duration in mhdw".to_owned(),
            ),
        ] {
            let result = run(
                &format!(r#"{{"sequences":[{{"query":"a"}}],{extra}}}"#),
                "null",
            );
            assert_eq!(kind(result), reason, "{extra}");
        }
    }

    #[test]
    fn the_guardrail_is_50_triggers_in_5_minutes_and_unverified() {
        let extracted = one("");
        assert_eq!(
            extracted.model.guardrail,
            Some(Guardrail {
                outcomes: 50,
                per: 5 * MINUTE,
                verified: false
            })
        );
        assert_eq!(extracted.unverified.len(), 1);
        assert!(extracted.unverified[0].contains("50 triggers in 5 minutes"));
        assert!(extracted.unverified[0].contains("never reported as would_deactivate"));
        assert!(extracted.unverified[0].contains("500 sequence matches"));
    }

    #[test]
    fn alert_and_case_count_and_so_does_an_unset_outcome() {
        for block in [
            r#"{"sequences":[{"query":"a"}]}"#,
            r#"{"sequences":[{"query":"a"}],"outcome":"alert"}"#,
            r#"{"sequences":[{"query":"a"}],"outcome":"case"}"#,
        ] {
            assert_eq!(ok(block).not_counted, None, "{block}");
        }
    }

    #[test]
    fn an_outcome_of_none_is_reported_beside_the_budget() {
        assert_eq!(
            ok(r#"{"sequences":[{"query":"a"}],"outcome":"none"}"#)
                .not_counted
                .as_deref(),
            Some(
                "outcome is none: the rule raises no alert or case, so its triggers are \
                 reported beside the budget"
            )
        );
    }

    #[test]
    fn an_unknown_outcome_is_unsupported() {
        assert_eq!(
            kind(run(
                r#"{"sequences":[{"query":"a"}],"outcome":"page"}"#,
                "null"
            )),
            "outcome \"page\" is not alert, case or none"
        );
    }

    #[test]
    fn test_mode_defaults_to_the_tenants() {
        let block = r#"{"sequences":[{"query":"a"}]}"#;
        assert_eq!(
            run(block, r#"{"test_mode":false}"#).unwrap().not_counted,
            None
        );
        assert_eq!(run(block, "{}").unwrap().not_counted, None);
        assert_eq!(run(block, "null").unwrap().not_counted, None);
        assert_eq!(
            run(block, r#"{"test_mode":true}"#)
                .unwrap()
                .not_counted
                .as_deref(),
            Some(
                "test_mode is on: the rule triggers with no outcome, so its triggers are \
                 reported beside the budget"
            )
        );
    }

    #[test]
    fn the_blocks_test_mode_wins_over_the_tenants_both_ways() {
        let on = r#"{"sequences":[{"query":"a"}],"test_mode":true}"#;
        let off = r#"{"sequences":[{"query":"a"}],"test_mode":false}"#;
        assert!(
            run(on, r#"{"test_mode":false}"#)
                .unwrap()
                .not_counted
                .is_some()
        );
        assert!(run(on, "null").unwrap().not_counted.is_some());
        assert_eq!(run(off, r#"{"test_mode":true}"#).unwrap().not_counted, None);
    }

    #[test]
    fn test_mode_and_an_outcome_of_none_give_both_reasons() {
        assert_eq!(
            run(
                r#"{"sequences":[{"query":"a"}],"outcome":"none","test_mode":true}"#,
                "null"
            )
            .unwrap()
            .not_counted
            .as_deref(),
            Some(
                "outcome is none: the rule raises no alert or case and test_mode is on: the \
                 rule triggers with no outcome, so its triggers are reported beside the budget"
            )
        );
    }

    fn masked(item: &str) -> Result<Extracted, Unsupported> {
        run(
            &format!(r#"{{"sequences":[{{"query":"a"}}],"schedule":[{item}]}}"#),
            "null",
        )
    }

    fn expression(item: &str) -> String {
        mask(&masked(item).unwrap()).unwrap().expressions.remove(0)
    }

    #[test]
    fn a_day_recurrence_is_written_in_the_canonical_form() {
        // `8:00Z` is padded; `08:00Z` is kept; the edges of the clock are taken.
        assert_eq!(
            expression(r#"{"every":"day","from":"8:00Z","to":"17:00Z"}"#),
            "day 08:00Z-17:00Z"
        );
        assert_eq!(
            expression(r#"{"every":"day","from":"00:00Z","to":"23:59Z"}"#),
            "day 00:00Z-23:59Z"
        );
    }

    #[test]
    fn a_week_recurrence_lists_its_weekdays_in_the_order_written() {
        assert_eq!(
            expression(
                r#"{"every":"week","from":"9:30Z","to":"18:00Z","days":["friday","monday"]}"#
            ),
            "week friday,monday 09:30Z-18:00Z"
        );
    }

    #[test]
    fn a_month_recurrence_lists_its_days_and_the_last_day() {
        let month = |extra: &str| {
            expression(&format!(
                r#"{{"every":"month","from":"00:00Z","to":"06:00Z"{extra}}}"#
            ))
        };
        assert_eq!(month(r#","days":[1,15]"#), "month 1,15 00:00Z-06:00Z");
        assert_eq!(month(r#","last_day":true"#), "month last 00:00Z-06:00Z");
        assert_eq!(
            month(r#","days":[28],"last_day":true"#),
            "month 28,last 00:00Z-06:00Z"
        );
        assert_eq!(
            month(r#","days":[3],"last_day":false"#),
            "month 3 00:00Z-06:00Z"
        );
        // The first and the last day of a month.
        assert_eq!(month(r#","days":[1,31]"#), "month 1,31 00:00Z-06:00Z");
    }

    #[test]
    fn a_days_recurrence_is_a_range_of_weekdays() {
        assert_eq!(
            expression(
                r#"{"every":"days","from":"09:00Z","to":"10:00Z","first":"monday","last":"friday"}"#
            ),
            "days monday-friday 09:00Z-10:00Z"
        );
    }

    #[test]
    fn recurrences_keep_the_order_written() {
        let extracted = masked(
            r#"{"every":"day","from":"22:00Z","to":"23:00Z"},{"every":"day","from":"01:00Z","to":"02:00Z"}"#,
        )
        .unwrap();
        assert_eq!(
            mask(&extracted).map(|mask| mask.expressions),
            Some(vec![
                "day 22:00Z-23:00Z".to_owned(),
                "day 01:00Z-02:00Z".to_owned()
            ])
        );
    }

    #[test]
    fn a_week_or_month_without_days_is_unsupported() {
        for (item, reason) in [
            (
                r#"{"every":"week","from":"08:00Z","to":"17:00Z"}"#,
                "schedule[0].days is required",
            ),
            (
                r#"{"every":"week","from":"08:00Z","to":"17:00Z","days":[]}"#,
                "schedule[0].days is required",
            ),
            (
                r#"{"every":"month","from":"08:00Z","to":"17:00Z"}"#,
                "schedule[0].days is required",
            ),
            (
                r#"{"every":"month","from":"08:00Z","to":"17:00Z","days":[],"last_day":false}"#,
                "schedule[0].days is required",
            ),
        ] {
            assert_eq!(kind(masked(item)), reason, "{item}");
        }
    }

    #[test]
    fn a_time_the_model_refuses_is_unsupported() {
        for written in [
            "banana",
            "25:00Z",
            "8:00",
            "08:60Z",
            "8:00-9:00Z",
            "08:00 Z",
            "",
            "０８:00Z",
            "朝8:00Z",
        ] {
            let item = format!(r#"{{"every":"day","from":"{written}","to":"17:00Z"}}"#);
            let reason = kind(masked(&item));
            let expected = if written.is_empty() {
                "schedule[0].from is required".to_owned()
            } else {
                format!("schedule[0].from {written:?} is not a time of day in UTC (08:00Z)")
            };
            assert_eq!(reason, expected, "{written:?}");
        }
        assert_eq!(
            kind(masked(r#"{"every":"day","from":"08:00Z","to":"24:00Z"}"#)),
            "schedule[0].to \"24:00Z\" is not a time of day in UTC (08:00Z)"
        );
    }

    #[test]
    fn a_day_that_is_not_what_its_kind_takes_is_unsupported_not_stringified() {
        for (item, reason) in [
            (
                r#"{"every":"week","from":"08:00Z","to":"17:00Z","days":[5]}"#,
                "schedule[0].days[0] 5 is not a weekday name",
            ),
            (
                r#"{"every":"week","from":"08:00Z","to":"17:00Z","days":["monday","Tuesday"]}"#,
                "schedule[0].days[1] \"Tuesday\" is not a weekday name",
            ),
            (
                r#"{"every":"week","from":"08:00Z","to":"17:00Z","days":["月曜"]}"#,
                "schedule[0].days[0] \"月曜\" is not a weekday name",
            ),
            (
                r#"{"every":"month","from":"08:00Z","to":"17:00Z","days":["1"]}"#,
                "schedule[0].days[0] \"1\" is not a day of the month from 1 to 31",
            ),
            (
                r#"{"every":"month","from":"08:00Z","to":"17:00Z","days":[0]}"#,
                "schedule[0].days[0] 0 is not a day of the month from 1 to 31",
            ),
            (
                r#"{"every":"month","from":"08:00Z","to":"17:00Z","days":[1,32]}"#,
                "schedule[0].days[1] 32 is not a day of the month from 1 to 31",
            ),
            (
                r#"{"every":"month","from":"08:00Z","to":"17:00Z","days":[1.5]}"#,
                "schedule[0].days[0] 1.5 is not a day of the month from 1 to 31",
            ),
            (
                r#"{"every":"days","from":"08:00Z","to":"17:00Z","first":"monday","last":"noday"}"#,
                "schedule[0].last \"noday\" is not a weekday name (monday to sunday)",
            ),
        ] {
            assert_eq!(kind(masked(item)), reason, "{item}");
        }
    }

    #[test]
    fn a_recurrence_names_its_index_in_the_reason() {
        let result = run(
            r#"{"sequences":[{"query":"a"}],"schedule":[{"every":"day","from":"08:00Z","to":"17:00Z"},{"every":"day","from":"x","to":"17:00Z"}]}"#,
            "null",
        );
        assert_eq!(
            kind(result),
            "schedule[1].from \"x\" is not a time of day in UTC (08:00Z)"
        );
    }

    #[test]
    fn a_recurrence_says_what_is_unconfirmed_and_an_overnight_span_says_so_too() {
        assert_eq!(one("").unverified.len(), 1);
        let daytime = masked(r#"{"every":"day","from":"08:00Z","to":"17:00Z"}"#).unwrap();
        assert_eq!(daytime.unverified.len(), 2);
        assert_eq!(
            daytime.unverified[0],
            "whether a recurrence's end is inclusive is not confirmed by a vendor source"
        );
        // from == to is not overnight; from later than to is.
        let equal = masked(r#"{"every":"day","from":"08:00Z","to":"08:00Z"}"#).unwrap();
        assert_eq!(equal.unverified.len(), 2);
        let overnight = masked(r#"{"every":"day","from":"22:00Z","to":"06:00Z"}"#).unwrap();
        assert_eq!(overnight.unverified.len(), 3);
        assert!(
            overnight.unverified[1].starts_with("a recurrence whose from is later than its to")
        );
        // Overnight is judged on the padded time: 9:00 is before 10:00.
        let padded = masked(r#"{"every":"day","from":"9:00Z","to":"10:00Z"}"#).unwrap();
        assert_eq!(padded.unverified.len(), 2);
    }

    #[test]
    fn a_huge_delay_is_unsupported_not_a_panic() {
        for written in [
            "99999999999999999999m",
            "99999999999999999999h",
            "18446744073709551615m",
        ] {
            assert_eq!(
                kind(with_delay(&format!("\"{written}\""))),
                format!("delay \"{written}\" is too long"),
                "{written}"
            );
        }
        // The longest span is fine, one minute more is not.
        assert!(with_delay("\"153722867280912m\"").is_ok());
        assert!(with_delay("\"153722867280913m\"").is_err());
    }

    #[test]
    fn a_delay_that_is_not_a_string_is_unsupported_not_the_default() {
        for (written, shown) in [
            ("30", "30"),
            ("true", "true"),
            ("[\"7m\"]", "[\"7m\"]"),
            ("7.5", "7.5"),
        ] {
            assert_eq!(
                kind(with_delay(written)),
                format!("delay {shown} is not a duration in m or h"),
                "{written}"
            );
        }
    }

    fn sequence_with(threshold: &str, group_by: &str) -> Result<Extracted, Unsupported> {
        run(
            &format!(
                r#"{{"sequences":[{{"query":"a","name":"s",{group_by}"threshold":{threshold}}}]}}"#
            ),
            "null",
        )
    }

    #[test]
    fn a_threshold_that_is_not_a_count_of_more_than_a_whole_number_is_unsupported() {
        for (function, operator, value, shown) in [
            (
                "count",
                "less_than",
                "5",
                "count events less_than 5 within 10m",
            ),
            (
                "count",
                "more_than",
                "4.5",
                "count events more_than 4.5 within 10m",
            ),
            (
                "count",
                "more_than",
                "-1",
                "count events more_than -1 within 10m",
            ),
            (
                "unique_count",
                "more_than",
                "5",
                "unique_count events more_than 5 within 10m",
            ),
            (
                "sum",
                "more_than",
                "100",
                "sum events more_than 100 within 10m",
            ),
            ("count", "in", "[1,2]", "count events in [1,2] within 10m"),
        ] {
            let threshold = format!(
                r#"{{"function":"{function}","operator":"{operator}","value":{value},"within":"10m"}}"#
            );
            assert_eq!(
                kind(sequence_with(&threshold, r#""group_by":["user"],"#)),
                format!(
                    "sequences[0] s: threshold ({shown}) is not modelled, only a count of more \
                     than a whole number is, and a per-group alert without its condition would \
                     over-count"
                ),
                "{function} {operator} {value}"
            );
        }
    }

    #[test]
    fn a_threshold_beside_a_correlation_is_unsupported() {
        let result = run(
            r#"{"sequences":[{"query":"a","name":"x","threshold":{"function":"count","operator":"more_than","value":9,"within":"5m"}},{"query":"b"}],"correlation":{"within":"1h"}}"#,
            "null",
        );
        assert_eq!(
            kind(result),
            "sequences[0] x: threshold (count events more_than 9 within 5m) is not modelled, not \
             beside a correlation, where the sequence would alert without its condition"
        );
        // The second sequence's threshold names index 1 and its position label.
        let result = run(
            r#"{"sequences":[{"query":"a"},{"query":"b","threshold":{"function":"sum","field":"bytes","operator":"more_than","value":1,"within":"5m"}}],"correlation":{"within":"1h"}}"#,
            "null",
        );
        assert!(
            kind(result).starts_with("sequences[1] sequence_2: threshold (sum bytes more_than 1")
        );
    }

    #[test]
    fn a_count_threshold_with_a_group_by_is_per_group_and_without_one_is_per_run() {
        let threshold = r#"{"function":"count","operator":"more_than","value":4,"within":"10m"}"#;
        let grouped = sequence_with(threshold, r#""group_by":["user"],"#)
            .unwrap()
            .model;
        assert_eq!(grouped.unit, Unit::PerGroup);
        assert_eq!(grouped.group_by, ["user"]);
        let ungrouped = sequence_with(threshold, "").unwrap().model;
        assert_eq!(ungrouped.unit, Unit::PerRun);
        assert!(ungrouped.group_by.is_empty());
        assert_eq!(ungrouped.correlation.map(|c| c.matches_required), Some(5));
        let empty = sequence_with(threshold, r#""group_by":[],"#).unwrap().model;
        assert_eq!(empty.unit, Unit::PerRun);
    }

    #[test]
    fn multi_byte_names_fields_and_setup_are_kept_exactly() {
        let extracted = run(
            r#"{"sequences":[{"query":"a","name":"ブルート","group_by":["ユーザー"],"threshold":{"function":"count","operator":"more_than","value":2,"within":"5m"}}],"suppression":{"for":"1h","group_by":["ホスト"]}}"#,
            r#"{"test_mode":true,"テスト":"あ"}"#,
        )
        .unwrap();
        assert_eq!(extracted.model.group_by, ["ユーザー"]);
        assert_eq!(
            extracted.model.correlation.map(|c| c.labels),
            Some(vec!["ブルート".to_owned()])
        );
        assert_eq!(
            extracted.model.suppression.map(|s| s.group_by),
            Some(vec!["ホスト".to_owned()])
        );
        assert!(extracted.not_counted.is_some());
        // A multi-byte unit or digit is refused, never sliced.
        assert_eq!(
            kind(with_delay("\"７m\"")),
            "delay \"７m\" is not a duration in m or h"
        );
        assert_eq!(
            kind(run(
                r#"{"sequences":[{"query":"a"}],"suppression":{"for":"1時間"}}"#,
                "null"
            )),
            "suppression.for \"1時間\" is not a duration in mhdw"
        );
    }
}
