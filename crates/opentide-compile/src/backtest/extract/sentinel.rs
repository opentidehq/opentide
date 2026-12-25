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

use std::time::Duration;

use opentide_core::duration::{Iso8601Error, SENTINEL};
use opentide_lower::alert::{
    Alert, Cap as Most, Count, Schedule as Timing, Setting, Stops, Suppression as Quiet,
    Unit as Of, When,
};
use opentide_lower::words::{MissingKey, PastCap, TriggerOp};

use super::{Extracted, Read, Unsupported};
use crate::Json;
use crate::backtest::level::Level;
use crate::backtest::schedule::Clock;
#[cfg(test)]
use crate::backtest::{
    alert_model::{Cap, Comparator, Dedup, Past, Suppression, Trigger, Unit},
    schedule::Schedule,
};

/// The delay Sentinel puts between a scheduled run and the data it reads
/// (RFC 0023 A.1; unverified).
const SCHEDULED_DELAY: Duration = Duration::from_mins(5);
/// An NRT rule runs every minute, over the last minute.
const NRT_EVERY: Duration = Duration::from_mins(1);
/// How late an NRT rule's run reads (A.1).
const NRT_DELAY: Duration = Duration::from_mins(2);
/// Alerts one scheduled run raises, `AlertPerResult` (A.1; unverified).
const RESULT_CAP: u32 = 150;
/// Alerts one NRT run raises, `AlertPerResult` (A.1; unverified).
const NRT_RESULT_CAP: u32 = 30;

/// The schedule and alert model of `block`, a Microsoft Sentinel rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (not read: Sentinel's schedule is the block's).
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
    let _ = tenant_setup;
    let scheduling = block.get("scheduling");
    let nrt = scheduling
        .and_then(|scheduling| scheduling.get("nrt"))
        .and_then(Json::as_bool)
        == Some(true);

    let (every, lookback, delay, clock) = if nrt {
        let minute = Setting::engine(NRT_EVERY);
        (minute.clone(), minute, NRT_DELAY, Clock::Ingest)
    } else {
        let every = required_duration(scheduling, "frequency")?;
        let lookback = required_duration(scheduling, "lookback")?;
        (
            Setting::rule(every),
            Setting::rule(lookback),
            SCHEDULED_DELAY,
            Clock::Event,
        )
    };
    let mut timing = Timing::new(When::Every(every), Some(lookback));
    timing.delay = Some(Setting::engine(delay));

    let unit = match grouping_event(block)? {
        "SingleAlert" => Of::Run,
        "AlertPerResult" => Of::Row,
        other => {
            return Err(Unsupported::Kind(format!(
                "grouping.event {other:?} is neither SingleAlert nor AlertPerResult"
            )));
        }
    };
    // The last of the alerts a run may raise is the summary, which a module
    // does not count.
    let cap = (unit == Of::Row).then_some(if nrt { NRT_RESULT_CAP } else { RESULT_CAP });
    let mut alert = Alert::new(timing, unit);
    alert.cap = cap.map(|n| Most {
        n: Setting::engine(n - 1),
        past: PastCap::All,
    });
    // NRT rules have no threshold: the block's `trigger` is ignored.
    alert.trigger = if nrt { None } else { trigger(block)? };
    alert.suppression = suppression(block)?;
    let level = Level::new(alert, clock);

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

/// A `scheduling` duration the block must state, as a `Duration`.
fn required_duration(scheduling: Option<&Json>, key: &str) -> Result<Duration, Unsupported> {
    let text = scheduling
        .and_then(|scheduling| scheduling.get(key))
        .and_then(Json::as_str)
        .map(str::trim)
        .filter(|text| !text.is_empty())
        .ok_or_else(|| {
            Unsupported::Kind(format!(
                "scheduling.{key} is required unless scheduling.nrt is true"
            ))
        })?;
    duration(text, &format!("scheduling.{key}"))
}

/// `text`, a Sentinel duration, read as `path`'s value.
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
fn grouping_event(block: &Json) -> Result<&str, Unsupported> {
    block
        .get("grouping")
        .and_then(|grouping| grouping.get("event"))
        .and_then(Json::as_str)
        .ok_or_else(|| Unsupported::Kind("grouping.event is required".to_owned()))
}

/// `trigger.operator` and `threshold`, when the block has a `trigger`.
fn trigger(block: &Json) -> Result<Option<(TriggerOp, Setting<Count>)>, Unsupported> {
    let Some(trigger) = block.get("trigger").filter(|trigger| !trigger.is_null()) else {
        return Ok(None);
    };
    let operator = trigger
        .get("operator")
        .and_then(Json::as_str)
        .ok_or_else(|| Unsupported::Kind("trigger.operator is required".to_owned()))?;
    let comparator = match operator {
        "GreaterThan" => TriggerOp::Gt,
        "LessThan" => TriggerOp::Lt,
        "Equal" => TriggerOp::Eq,
        "NotEqual" => TriggerOp::Ne,
        other => {
            return Err(Unsupported::Kind(format!(
                "trigger.operator {other:?} is not GreaterThan, LessThan, Equal or NotEqual"
            )));
        }
    };
    let threshold = trigger
        .get("threshold")
        .and_then(Json::as_i64)
        .ok_or_else(|| Unsupported::Kind("trigger.threshold is required".to_owned()))?;
    let threshold = u64::try_from(threshold)
        .map_err(|_| Unsupported::Kind(format!("trigger.threshold {threshold} is below zero")))?;
    Ok(Some((comparator, Setting::rule(Count(threshold)))))
}

/// `alert.suppression`: a duration suppresses the whole rule for it after an
/// alert; `false` (the default) does not. `true` fails deploy.
fn suppression(block: &Json) -> Result<Option<Quiet>, Unsupported> {
    match block
        .get("alert")
        .and_then(|alert| alert.get("suppression"))
    {
        None | Some(Json::Null | Json::Bool(false)) => Ok(None),
        Some(Json::Str(text)) => Ok(Some(Quiet {
            lasts: Setting::rule(duration(text.trim(), "alert.suppression")?),
            by: Vec::new(),
            missing_key: Ok(MissingKey::Same),
            stops: Stops::Alert,
        })),
        Some(other) => Err(Unsupported::Kind(format!(
            "alert.suppression {} is neither a duration nor false",
            other.to_compact()
        ))),
    }
}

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
