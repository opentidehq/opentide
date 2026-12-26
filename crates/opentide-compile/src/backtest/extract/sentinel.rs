//! Microsoft Sentinel: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms; RFC 0023 A.1).
//!
//! Scheduled rule: every `scheduling.frequency`, reading `scheduling.lookback`
//! back from five minutes before the run, on the event clock (`TimeGenerated`).
//! NRT rule (`scheduling.nrt`): every minute over the previous minute, two
//! minutes late, on the ingestion clock. Per run: `trigger` on the result
//! count, one alert per run (`SingleAlert`) or per row (`AlertPerResult`,
//! capped at 150 with the last a summary, 30 for NRT), `alert.suppression`
//! stopping the whole rule, and no deduplication across runs.
//!
//! The block's durations are read as `opentide_schema`'s
//! `sentinel::check_duration` reads them: ISO 8601 (`PT1H`, `P1D`, `p1w`) or
//! the shorthand (`30m`, `1h10m`), the one grammar deploy uses
//! ([`opentide_core::duration::SENTINEL`]). A value outside Sentinel's 5 minute
//! to 14 day bounds, or a lookback shorter than the frequency, is `validate`'s
//! to report: here the schedule is returned as written.
//!
//! Proved with Verus (#5252): [`level`] gives the alert level that
//! `meaning::says` reads in the block, and refuses only what `meaning::refused`
//! names. [`read`] adds what only a plan prints.

use std::time::Duration;

use opentide_core::duration::{Iso8601Error, SENTINEL};
#[cfg(verus_keep_ghost)]
use opentide_core::duration::{iso_from, iso8601_spec, run_from};
use opentide_lower::alert::{
    Cap as Most, Count, Setting, Stops, Suppression as Quiet, Unit as Of, When,
};
use opentide_lower::form::From as Who;
use opentide_lower::words::{MissingKey, PastCap, TriggerOp};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_core::json::{at, text_of, under};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::{nanos, trimmed};

use super::{Extracted, Read, Unsupported, plain_alert, plain_schedule};
use crate::Json;
use crate::backtest::level::Level;
use crate::backtest::schedule::Clock;
#[cfg(test)]
use crate::backtest::{
    alert_model::{Cap, Comparator, Dedup, Past, Suppression, Trigger, Unit},
    schedule::Schedule,
};

pub mod meaning;

/// The delay Sentinel puts between a scheduled run and the data it reads
/// (RFC 0023 A.1; unverified).
#[verus_spec(ensures nanos(SCHEDULED_DELAY) == 300_000_000_000)]
const SCHEDULED_DELAY: Duration = Duration::from_mins(5);
/// An NRT rule runs every minute, over the last minute.
#[verus_spec(ensures nanos(NRT_EVERY) == 60_000_000_000)]
const NRT_EVERY: Duration = Duration::from_mins(1);
/// How late an NRT rule's run reads (A.1).
#[verus_spec(ensures nanos(NRT_DELAY) == 120_000_000_000)]
const NRT_DELAY: Duration = Duration::from_mins(2);
/// Alerts one scheduled run raises, `AlertPerResult` (A.1; unverified).
#[verus_verify]
const RESULT_CAP: u32 = 150;
/// Alerts one NRT run raises, `AlertPerResult` (A.1; unverified).
#[verus_verify]
const NRT_RESULT_CAP: u32 = 30;

/// The schedule and alert model of `block`, a Microsoft Sentinel rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (not read: Sentinel's schedule is the block's).
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
    let level = level(block, tenant_setup)?;
    let nrt = near_real_time(block);
    let cap =
        (level.alert.unit == Of::Row).then_some(if nrt { NRT_RESULT_CAP } else { RESULT_CAP });

    let mut unverified = Vec::new();
    if !nrt {
        unverified.push(
            "Sentinel's built-in delay of 5 minutes between a run and the data it reads is \
             modelled as stated, not observed"
                .to_owned(),
        );
    }
    if let Some(cap) = cap {
        unverified.push(format!(
            "an AlertPerResult run is modelled as capped at {cap} alerts, the last a summary, as \
             stated, not observed"
        ));
    }

    Ok(Read {
        extracted: Extracted {
            schedule: level.schedule(),
            model: level.model(),
            retention: None,
            source_note: source_note(block),
            unverified,
            not_counted: None,
            append_search: None,
            scope: Vec::new(),
            reads_tenant_default: false,
        },
        level,
    })
}

/// The alert level of `block`.
#[verus_spec(r =>
    ensures
        r matches Ok(level) ==> meaning::says(*block, level),
        r is Err ==> meaning::refused(*block),
)]
pub(super) fn level(block: &Json, tenant_setup: &Json) -> Result<Level, Unsupported> {
    let _ = tenant_setup;
    let nrt = near_real_time(block);
    let (every, lookback, delay, clock) = if nrt {
        (
            Setting::Is(NRT_EVERY, Who::Engine),
            Setting::Is(NRT_EVERY, Who::Engine),
            NRT_DELAY,
            Clock::Ingest,
        )
    } else {
        let every = required_duration(block, "frequency")?;
        let lookback = required_duration(block, "lookback")?;
        (
            Setting::Is(every, Who::Rule),
            Setting::Is(lookback, Who::Rule),
            SCHEDULED_DELAY,
            Clock::Event,
        )
    };
    let mut timing = plain_schedule(When::Every(every), Some(lookback));
    timing.delay = Some(Setting::Is(delay, Who::Engine));

    let event = grouping_event(block)?;
    let unit = if event == "SingleAlert" {
        Of::Run
    } else if event == "AlertPerResult" {
        Of::Row
    } else {
        return Err(Unsupported::Kind(format!(
            "grouping.event {event:?} is neither SingleAlert nor AlertPerResult"
        )));
    };
    // The last of the alerts a run may raise is the summary, which a module
    // does not count.
    let cap = match unit {
        Of::Row => Some(Most {
            n: Setting::Is(
                if nrt { NRT_RESULT_CAP } else { RESULT_CAP } - 1,
                Who::Engine,
            ),
            past: PastCap::All,
        }),
        _ => None,
    };
    let mut alert = plain_alert(timing, unit);
    alert.cap = cap;
    // NRT rules have no threshold: the block's `trigger` is ignored.
    alert.trigger = if nrt { None } else { trigger(block)? };
    alert.suppression = suppression(block)?;
    Ok(Level::new(alert, clock))
}

/// Whether the block is a near-real-time rule's: `scheduling.nrt` is true.
#[verus_spec(r => ensures r == meaning::near_real_time(*block))]
fn near_real_time(block: &Json) -> bool {
    match block.get("scheduling") {
        Some(scheduling) => match scheduling.get("nrt") {
            Some(nrt) => nrt.is_true(),
            None => false,
        },
        None => false,
    }
}

/// A `scheduling` duration the block must state, as a `Duration`.
#[verus_spec(r =>
    ensures
        match r {
            Ok(length) => meaning::written(under(at(*block, "scheduling"@), key@)) matches Some(s)
                && nanos(length) == s * 1_000_000_000,
            Err(_) => meaning::written(under(at(*block, "scheduling"@), key@)) is None,
        },
)]
fn required_duration(block: &Json, key: &str) -> Result<Duration, Unsupported> {
    let value = match block.get("scheduling") {
        Some(scheduling) => scheduling.get(key),
        None => None,
    };
    let text = match value {
        Some(value) => value.as_str(),
        None => None,
    };
    let text = match text {
        Some(text) => text.trim(),
        None => "",
    };
    proof! { reveal_strlit(""); }
    if text.is_empty() {
        proof! {
            lemma_nothing_is_no_duration();
            if let Some(written) = text_of(under(at(*block, "scheduling"@), key@)) {
                assert(trimmed(written) =~= Seq::<char>::empty());
            }
        }
        return Err(Unsupported::Kind(format!(
            "scheduling.{key} is required unless scheduling.nrt is true"
        )));
    }
    duration(text, &format!("scheduling.{key}"))
}

/// `text`, a Sentinel duration, read as `path`'s value.
#[verus_spec(r =>
    ensures
        match r {
            Ok(length) => iso8601_of(text@) matches Ok(s) && nanos(length) == s * 1_000_000_000,
            Err(_) => iso8601_of(text@) is Err,
        },
)]
fn duration(text: &str, path: &str) -> Result<Duration, Unsupported> {
    match SENTINEL.seconds(text) {
        Ok(seconds) => Ok(Duration::from_secs(seconds)),
        Err(Iso8601Error::Format) => Err(Unsupported::Kind(format!(
            "{path} {text:?} is not an ISO 8601 duration (PT1H, P1D) or a shorthand duration (30m, 1h)"
        ))),
        Err(Iso8601Error::TooLong) => Err(Unsupported::Kind(format!(
            "{path} {text:?} is longer than Sentinel takes"
        ))),
    }
}

/// `grouping.event`, which deploy requires.
#[verus_spec(r =>
    ensures
        match r {
            Ok(event) => text_of(under(at(*block, "grouping"@), "event"@)) == Some(event@),
            Err(_) => text_of(under(at(*block, "grouping"@), "event"@)) is None,
        },
)]
fn grouping_event(block: &Json) -> Result<&str, Unsupported> {
    let event = match block.get("grouping") {
        Some(grouping) => grouping.get("event"),
        None => None,
    };
    let event = match event {
        Some(event) => event.as_str(),
        None => None,
    };
    match event {
        Some(event) => Ok(event),
        None => Err(Unsupported::Kind("grouping.event is required".to_owned())),
    }
}

/// `trigger.operator` and `threshold`, when the block has a `trigger`.
#[verus_spec(r =>
    requires
        !meaning::near_real_time(*block),
    ensures
        match r {
            Ok(None) => meaning::trigger(*block) == Some(None::<(TriggerOp, int)>),
            Ok(Some((op, count))) => meaning::trigger(*block) matches Some(Some((said, n))) && op
                == said && count == Setting::Is(Count(n as u64), Who::Rule),
            Err(_) => meaning::trigger(*block) is None,
        },
)]
fn trigger(block: &Json) -> Result<Option<(TriggerOp, Setting<Count>)>, Unsupported> {
    let trigger = match block.get("trigger") {
        Some(trigger) if !trigger.is_null() => trigger,
        _ => return Ok(None),
    };
    let operator = match trigger.get("operator") {
        Some(operator) => operator.as_str(),
        None => None,
    };
    let Some(operator) = operator else {
        return Err(Unsupported::Kind("trigger.operator is required".to_owned()));
    };
    let comparator = if operator == "GreaterThan" {
        TriggerOp::Gt
    } else if operator == "LessThan" {
        TriggerOp::Lt
    } else if operator == "Equal" {
        TriggerOp::Eq
    } else if operator == "NotEqual" {
        TriggerOp::Ne
    } else {
        return Err(Unsupported::Kind(format!(
            "trigger.operator {operator:?} is not GreaterThan, LessThan, Equal or NotEqual"
        )));
    };
    let threshold = match trigger.get("threshold") {
        Some(threshold) => threshold.as_i64(),
        None => None,
    };
    let Some(threshold) = threshold else {
        return Err(Unsupported::Kind(
            "trigger.threshold is required".to_owned(),
        ));
    };
    let Ok(threshold) = u64::try_from(threshold) else {
        return Err(Unsupported::Kind(format!(
            "trigger.threshold {threshold} is below zero"
        )));
    };
    Ok(Some((comparator, Setting::Is(Count(threshold), Who::Rule))))
}

/// `alert.suppression`: a duration suppresses the whole rule for it after an
/// alert; `false` (the default) does not. `true` fails deploy.
#[verus_spec(r =>
    ensures
        match r {
            Ok(None) => meaning::suppression(*block) == Some(None::<u64>),
            Ok(Some(quiet)) => meaning::suppression(*block) matches Some(Some(lasts))
                && meaning::is_time(quiet.lasts, lasts, Who::Rule) && quiet.by@.len() == 0
                && quiet.stops == Stops::Alert,
            Err(_) => meaning::suppression(*block) is None,
        },
)]
fn suppression(block: &Json) -> Result<Option<Quiet>, Unsupported> {
    let value = match block.get("alert") {
        Some(alert) => alert.get("suppression"),
        None => None,
    };
    match value {
        None | Some(Json::Null | Json::Bool(false)) => Ok(None),
        Some(Json::Str(text)) => Ok(Some(Quiet {
            lasts: Setting::Is(
                duration(text.as_str().trim(), "alert.suppression")?,
                Who::Rule,
            ),
            by: Vec::new(),
            missing_key: Ok(MissingKey::Same),
            stops: Stops::Alert,
        })),
        Some(other) => Err(not_a_suppression(other)),
    }
}

/// Why `value` is no `alert.suppression`.
// unproved(no-promise): the wording of a message; `to_compact` writes the value.
#[verus_verify(external_body)]
fn not_a_suppression(value: &Json) -> Unsupported {
    Unsupported::Kind(format!(
        "alert.suppression {} is neither a duration nor false",
        value.to_compact()
    ))
}

// Ghost only, erased from a normal build.
verus! {

/// What the grammar reads of a text given without blanks: `SENTINEL`'s.
spec fn iso8601_of(text: Seq<char>) -> Result<u64, Iso8601Error> {
    iso8601_spec(true, true, true, 86_399_999_999_999, text)
}

/// An empty text is no duration.
proof fn lemma_nothing_is_no_duration()
    ensures
        iso8601_of(Seq::empty()) is Err,
{
    reveal_with_fuel(run_from, 2);
    reveal_with_fuel(iso_from, 2);
}

} // verus!

/// The tables the query reads, where it parses.
fn source_note(block: &Json) -> Option<String> {
    let query = block.get("query").and_then(Json::as_str)?;
    let shape = opentide_kql::shape::shape(query)?;
    let mut tables: Vec<&str> = Vec::new();
    for (table, _) in &shape.tables {
        if !tables.contains(&table.as_str()) {
            tables.push(table);
        }
    }
    (!tables.is_empty()).then(|| format!("the query reads {}", tables.join(", ")))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
        read(block, tenant_setup).map(|read| read.extracted)
    }

    const MINUTE: Duration = Duration::from_mins(1);
    const HOUR: Duration = Duration::from_hours(1);
    const DAY: Duration = Duration::from_hours(24);

    fn block(json: &str) -> Json {
        Json::parse(json).unwrap()
    }

    fn run(json: &str) -> Result<Extracted, Unsupported> {
        extract(&block(json), &Json::Null)
    }

    fn scheduled(frequency: &str, lookback: &str, grouping: &str) -> String {
        format!(
            r#"{{"query":"SecurityEvent | take 1","scheduling":{{"frequency":"{frequency}","lookback":"{lookback}"}},"grouping":{{"event":"{grouping}"}}}}"#
        )
    }

    fn kind(result: Result<Extracted, Unsupported>) -> String {
        match result {
            Err(Unsupported::Kind(text)) => text,
            other => panic!("expected Unsupported::Kind, got {other:?}"),
        }
    }

    #[test]
    fn a_scheduled_rule_runs_every_frequency_reading_lookback_five_minutes_late() {
        let got = run(&scheduled("PT1H", "PT2H", "SingleAlert")).unwrap();
        assert_eq!(
            got.schedule,
            Schedule::interval(HOUR, 2 * HOUR, 5 * MINUTE, Clock::Event)
        );
    }

    #[test]
    fn an_nrt_rule_runs_every_minute_two_minutes_late_on_the_ingest_clock() {
        let got = run(r#"{"scheduling":{"nrt":true},"grouping":{"event":"SingleAlert"}}"#).unwrap();
        assert_eq!(
            got.schedule,
            Schedule::interval(MINUTE, MINUTE, 2 * MINUTE, Clock::Ingest)
        );
    }

    #[test]
    fn nrt_false_is_a_scheduled_rule() {
        let got = run(
            r#"{"scheduling":{"nrt":false,"frequency":"1h","lookback":"1h"},"grouping":{"event":"SingleAlert"}}"#,
        )
        .unwrap();
        assert_eq!(
            got.schedule,
            Schedule::interval(HOUR, HOUR, 5 * MINUTE, Clock::Event)
        );
    }

    /// An NRT rule ignores the rest of `scheduling` and its `trigger`.
    #[test]
    fn an_nrt_rule_ignores_its_frequency_lookback_and_trigger() {
        let got = run(
            r#"{"scheduling":{"nrt":true,"frequency":"1d","lookback":"1d"},"trigger":{"operator":"GreaterThan","threshold":5},"grouping":{"event":"SingleAlert"}}"#,
        )
        .unwrap();
        assert_eq!(got.schedule.every(), Some(MINUTE));
        assert_eq!(got.model.trigger, None);
    }

    #[test]
    fn durations_read_as_validate_reads_them() {
        let every = |frequency: &str, lookback: &str| {
            let got = run(&scheduled(frequency, lookback, "SingleAlert")).unwrap();
            (got.schedule.every().unwrap(), got.schedule.lookback())
        };
        assert_eq!(every("PT30M", "1h10m"), (30 * MINUTE, 70 * MINUTE));
        assert_eq!(every("P1D", "p1w"), (DAY, 7 * DAY));
        assert_eq!(every("  2h  ", "P1DT2H"), (2 * HOUR, 26 * HOUR));
    }

    /// Sentinel's bounds: 5 minutes to 14 days. At each end and a lookback
    /// equal to the frequency the schedule is as written.
    #[test]
    fn the_bounds_are_read_as_written() {
        let got = run(&scheduled("PT5M", "PT5M", "SingleAlert")).unwrap();
        assert_eq!(
            got.schedule,
            Schedule::interval(5 * MINUTE, 5 * MINUTE, 5 * MINUTE, Clock::Event)
        );
        let got = run(&scheduled("P14D", "P14D", "SingleAlert")).unwrap();
        assert_eq!(got.schedule.every(), Some(14 * DAY));
        assert_eq!(got.schedule.lookback(), 14 * DAY);
    }

    /// `validate` reports what is outside the bounds; extraction does not
    /// panic and returns what the block says.
    #[test]
    fn a_value_outside_the_bounds_or_a_short_lookback_is_returned_as_written() {
        let got = run(&scheduled("PT4M", "P15D", "SingleAlert")).unwrap();
        assert_eq!(got.schedule.every(), Some(4 * MINUTE));
        assert_eq!(got.schedule.lookback(), 15 * DAY);
        let got = run(&scheduled("PT2H", "PT1H", "SingleAlert")).unwrap();
        assert_eq!(got.schedule.every(), Some(2 * HOUR));
        assert_eq!(got.schedule.lookback(), HOUR);
    }

    #[test]
    fn a_missing_frequency_or_lookback_is_unsupported_naming_the_field() {
        assert_eq!(
            kind(run(
                r#"{"scheduling":{"lookback":"1h"},"grouping":{"event":"SingleAlert"}}"#
            )),
            "scheduling.frequency is required unless scheduling.nrt is true"
        );
        assert_eq!(
            kind(run(
                r#"{"scheduling":{"frequency":"1h"},"grouping":{"event":"SingleAlert"}}"#
            )),
            "scheduling.lookback is required unless scheduling.nrt is true"
        );
        assert_eq!(
            kind(run(
                r#"{"scheduling":{"frequency":"  ","lookback":"1h"},"grouping":{"event":"SingleAlert"}}"#
            )),
            "scheduling.frequency is required unless scheduling.nrt is true"
        );
        assert_eq!(
            kind(run(r#"{"grouping":{"event":"SingleAlert"}}"#)),
            "scheduling.frequency is required unless scheduling.nrt is true"
        );
    }

    #[test]
    fn a_duration_that_is_not_one_is_unsupported_naming_the_field() {
        assert_eq!(
            kind(run(&scheduled("hourly", "1h", "SingleAlert"))),
            "scheduling.frequency \"hourly\" is not an ISO 8601 duration (PT1H, P1D) or a \
             shorthand duration (30m, 1h)"
        );
        assert_eq!(
            kind(run(&scheduled("1h", "1000000000d", "SingleAlert"))),
            "scheduling.lookback \"1000000000d\" is longer than Sentinel takes"
        );
    }

    #[test]
    fn a_single_alert_grouping_is_one_alert_per_run_with_no_cap() {
        let got = run(&scheduled("1h", "1h", "SingleAlert")).unwrap();
        assert_eq!(got.model.unit, Unit::PerRun);
        assert_eq!(got.model.cap, None);
        assert_eq!(got.model.dedup, Dedup::None);
    }

    #[test]
    fn an_alert_per_result_grouping_is_capped_at_150_with_a_summary() {
        let got = run(&scheduled("1h", "1h", "AlertPerResult")).unwrap();
        assert_eq!(got.model.unit, Unit::PerResult);
        assert_eq!(
            got.model.cap,
            Some(Cap {
                n: 150,
                past: Past::Summary
            })
        );
    }

    #[test]
    fn an_nrt_alert_per_result_grouping_is_capped_at_30() {
        let got =
            run(r#"{"scheduling":{"nrt":true},"grouping":{"event":"AlertPerResult"}}"#).unwrap();
        assert_eq!(
            got.model.cap,
            Some(Cap {
                n: 30,
                past: Past::Summary
            })
        );
    }

    #[test]
    fn a_missing_or_unknown_grouping_is_unsupported() {
        assert_eq!(
            kind(run(r#"{"scheduling":{"frequency":"1h","lookback":"1h"}}"#)),
            "grouping.event is required"
        );
        assert_eq!(
            kind(run(&scheduled("1h", "1h", "PerGroup"))),
            "grouping.event \"PerGroup\" is neither SingleAlert nor AlertPerResult"
        );
    }

    #[test]
    fn each_trigger_operator_is_its_comparator() {
        for (operator, comparator) in [
            ("GreaterThan", Comparator::Gt),
            ("LessThan", Comparator::Lt),
            ("Equal", Comparator::Eq),
            ("NotEqual", Comparator::Ne),
        ] {
            let text = format!(
                r#"{{"scheduling":{{"frequency":"1h","lookback":"1h"}},"grouping":{{"event":"SingleAlert"}},"trigger":{{"operator":"{operator}","threshold":7}}}}"#
            );
            assert_eq!(
                run(&text).unwrap().model.trigger,
                Some(Trigger {
                    comparator,
                    threshold: 7
                }),
                "{operator}"
            );
        }
    }

    #[test]
    fn a_rule_without_a_trigger_has_none() {
        let got = run(&scheduled("1h", "1h", "SingleAlert")).unwrap();
        assert_eq!(got.model.trigger, None);
        let got = run(
            r#"{"scheduling":{"frequency":"1h","lookback":"1h"},"grouping":{"event":"SingleAlert"},"trigger":null}"#,
        )
        .unwrap();
        assert_eq!(got.model.trigger, None);
    }

    #[test]
    fn a_trigger_that_cannot_be_read_is_unsupported() {
        let with = |trigger: &str| {
            format!(
                r#"{{"scheduling":{{"frequency":"1h","lookback":"1h"}},"grouping":{{"event":"SingleAlert"}},"trigger":{trigger}}}"#
            )
        };
        assert_eq!(
            kind(run(&with(r#"{"threshold":1}"#))),
            "trigger.operator is required"
        );
        assert_eq!(
            kind(run(&with(
                r#"{"operator":"GreaterThanOrEqual","threshold":1}"#
            ))),
            "trigger.operator \"GreaterThanOrEqual\" is not GreaterThan, LessThan, Equal or NotEqual"
        );
        assert_eq!(
            kind(run(&with(r#"{"operator":"Equal"}"#))),
            "trigger.threshold is required"
        );
        assert_eq!(
            kind(run(&with(r#"{"operator":"Equal","threshold":-1}"#))),
            "trigger.threshold -1 is below zero"
        );
        // Zero is a threshold.
        assert_eq!(
            run(&with(r#"{"operator":"GreaterThan","threshold":0}"#))
                .unwrap()
                .model
                .trigger,
            Some(Trigger {
                comparator: Comparator::Gt,
                threshold: 0
            })
        );
    }

    #[test]
    fn suppression_stops_the_whole_rule_for_its_duration() {
        let with = |suppression: &str| {
            format!(
                r#"{{"scheduling":{{"frequency":"1h","lookback":"1h"}},"grouping":{{"event":"SingleAlert"}},"alert":{{"suppression":{suppression}}}}}"#
            )
        };
        assert_eq!(
            run(&with(r#""PT5H""#)).unwrap().model.suppression,
            Some(Suppression {
                duration: 5 * HOUR,
                group_by: Vec::new()
            })
        );
        assert_eq!(
            run(&with(r#""90m""#)).unwrap().model.suppression,
            Some(Suppression {
                duration: 90 * MINUTE,
                group_by: Vec::new()
            })
        );
        assert_eq!(run(&with("false")).unwrap().model.suppression, None);
        assert_eq!(
            kind(run(&with("true"))),
            "alert.suppression true is neither a duration nor false"
        );
        assert_eq!(
            kind(run(&with("5"))),
            "alert.suppression 5 is neither a duration nor false"
        );
        assert_eq!(
            kind(run(&with(r#""soon""#))),
            "alert.suppression \"soon\" is not an ISO 8601 duration (PT1H, P1D) or a shorthand \
             duration (30m, 1h)"
        );
        // No `alert` block at all: not suppressed.
        assert_eq!(
            run(&scheduled("1h", "1h", "SingleAlert"))
                .unwrap()
                .model
                .suppression,
            None
        );
    }

    /// The columns an observation carries: Sentinel names none.
    #[test]
    fn the_model_names_no_column() {
        let got = run(&scheduled("1h", "1h", "AlertPerResult")).unwrap();
        assert_eq!(got.model.columns(), Vec::<String>::new());
        assert_eq!(got.model.guardrail, None);
        assert_eq!(got.model.correlation, None);
    }

    #[test]
    fn what_is_unverified_is_named_for_the_rule_it_applies_to() {
        const DELAY: &str = "Sentinel's built-in delay of 5 minutes between a run and the data it reads is modelled as stated, not observed";
        let cap = |n: u32| {
            format!(
                "an AlertPerResult run is modelled as capped at {n} alerts, the last a summary, as stated, not observed"
            )
        };
        let got = run(&scheduled("1h", "1h", "SingleAlert")).unwrap();
        assert_eq!(got.unverified, [DELAY]);
        let got = run(&scheduled("1h", "1h", "AlertPerResult")).unwrap();
        assert_eq!(got.unverified, [DELAY.to_owned(), cap(150)]);
        let got =
            run(r#"{"scheduling":{"nrt":true},"grouping":{"event":"AlertPerResult"}}"#).unwrap();
        assert_eq!(got.unverified, [cap(30)]);
        let got = run(r#"{"scheduling":{"nrt":true},"grouping":{"event":"SingleAlert"}}"#).unwrap();
        assert_eq!(got.unverified, Vec::<String>::new());
        assert_eq!(got.not_counted, None);
        assert_eq!(got.retention, None);
    }

    #[test]
    fn the_source_is_the_tables_the_query_reads() {
        let got = run(
            r#"{"query":"SecurityEvent | join kind=inner (Syslog | take 1) on Computer | union SecurityEvent","scheduling":{"nrt":true},"grouping":{"event":"SingleAlert"}}"#,
        )
        .unwrap();
        assert_eq!(
            got.source_note.as_deref(),
            Some("the query reads SecurityEvent, Syslog")
        );
        // No query, or one that is not KQL's, names none.
        let got = run(r#"{"scheduling":{"nrt":true},"grouping":{"event":"SingleAlert"}}"#).unwrap();
        assert_eq!(got.source_note, None);
    }

    /// A tenant whose name is multi-byte: nothing indexes into text.
    #[test]
    fn a_multi_byte_tenant_setup_is_not_read() {
        let setup = block(r#"{"workspace":"日本語-テナント","note":"é"}"#);
        let got = extract(&block(&scheduled("1h", "1h", "SingleAlert")), &setup).unwrap();
        assert_eq!(got.schedule.every(), Some(HOUR));
    }
}
