//! CrowdStrike Falcon: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms; RFC 0023 A.8).
//!
//! `schedule.frequency` is how often the correlation rule's search runs and
//! `schedule.lookback` how far back each run reads, on event time. A rule runs
//! only between `schedule.start` and `schedule.end` when they are set
//! ([`Active`]); a `start` that is not before the `end` leaves no run at all,
//! which is unsupported: an empty rule would measure 0 alerts and pass the
//! gate.
//!
//! `details.trigger = summary` raises one outcome per non-empty run;
//! `verbose` one per row, capped at 50 a run (the rest are dropped).
//! `details.outcome` is `detection` or `incident` and both count. Thresholds
//! and grouping are in the CQL, so the model has no trigger.
//!
//! The vendor's bounds on frequency and lookback (5m, 168h; a rule outside them
//! is extracted and the plan names the value) and the guardrail
//! (the rule is deactivated past 50 outcomes a day, 100 for a rule that runs
//! at most once a day) are unverified (RFC 0023 question 16): the guardrail is
//! carried with `verified: false`, so the gate never reports
//! `would_deactivate` for it, and both are listed in [`Extracted::unverified`].

use std::time::Duration;

use jiff::Timestamp;
use opentide_core::duration::duration_seconds;
use opentide_lower::alert::{
    Alert, Cap as Most, Guardrail as Limit, Schedule as Timing, Setting, Unit as Of, When,
};
use opentide_lower::form::Unknown;
use opentide_lower::words::PastCap;

use super::{Extracted, Read, Unsupported, bounded};
use crate::Json;
use crate::backtest::level::Level;
use crate::backtest::schedule::{Clock, duration_text};
#[cfg(test)]
use crate::backtest::{
    alert_model::{Cap, Guardrail, Past, Unit},
    schedule::{Active, Schedule},
};
use crate::crowdstrike::fix_datetime;

/// The most outcomes one run of a `verbose` rule raises.
const VERBOSE_CAP: u32 = 50;

/// The outcomes a day past which the platform deactivates a rule that runs
/// more than once a day, and one that runs at most once a day (unverified).
const GUARDRAIL_FREQUENT: u32 = 50;
const GUARDRAIL_DAILY: u32 = 100;

/// A day, the period a guardrail counts over and the longest a "frequent" rule
/// waits between runs.
const DAY: Duration = Duration::from_hours(24);

/// The vendor's shortest frequency and longest lookback (unverified).
const MIN_FREQUENCY: Duration = Duration::from_mins(5);
const MAX_LOOKBACK: Duration = Duration::from_hours(168);

/// The schedule and alert model of `block`, a CrowdStrike Falcon rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (not read: the schedule is the block's).
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
    let _ = tenant_setup;
    let schedule = block
        .get("schedule")
        .filter(|schedule| schedule.as_object().is_some())
        .ok_or_else(|| Unsupported::Kind("schedule is required".to_owned()))?;
    let every = span(schedule, "frequency")?;
    let lookback = span(schedule, "lookback")?;
    let from = instant(schedule, "start")?;
    let to = instant(schedule, "end")?;
    if let (Some(from), Some(to)) = (from, to)
        && from >= to
    {
        return Err(Unsupported::Kind(format!(
            "schedule.start {from} is not before schedule.end {to}: the rule never runs"
        )));
    }
    let mut timing = Timing::new(
        When::Every(Setting::rule(every)),
        Some(Setting::rule(lookback)),
    );
    timing.begins = from.map(|at| at.to_string());
    timing.ends = to.map(|at| at.to_string());

    let details = block
        .get("details")
        .filter(|details| details.as_object().is_some())
        .ok_or_else(|| Unsupported::Kind("details is required".to_owned()))?;
    let outcome = lowercase(details, "outcome")?;
    if !matches!(outcome.as_str(), "detection" | "incident") {
        return Err(Unsupported::Kind(format!(
            "details.outcome {outcome:?} is neither detection nor incident"
        )));
    }
    let mut alert = match lowercase(details, "trigger")?.as_str() {
        "summary" => Alert::new(timing, Of::Run),
        "verbose" => Alert {
            cap: Some(Most {
                n: Setting::engine(VERBOSE_CAP),
                past: PastCap::Drop,
            }),
            ..Alert::new(timing, Of::Row)
        },
        other => {
            return Err(Unsupported::Kind(format!(
                "details.trigger {other:?} is neither summary nor verbose"
            )));
        }
    };
    let outcomes = if every < DAY {
        GUARDRAIL_FREQUENT
    } else {
        GUARDRAIL_DAILY
    };
    alert.guardrails = vec![guardrail(outcomes)];
    let level = Level::new(alert, Clock::Event);

    let mut unverified = vec![
        "the vendor's bounds on schedule.frequency (5m) and schedule.lookback (168h) are \
         not checked (unverified, RFC 0023 A.8 and question 16)"
            .to_owned(),
    ];
    if every < MIN_FREQUENCY {
        unverified.push(format!(
            "this rule's schedule.frequency {} is below the vendor's 5m bound",
            duration_text(every)
        ));
    }
    if lookback > MAX_LOOKBACK {
        unverified.push(format!(
            "this rule's schedule.lookback {} is above the vendor's 168h bound",
            duration_text(lookback)
        ));
    }
    unverified.push(format!(
        "the rule is modelled as deactivated past {outcomes} outcomes a day, which is never \
         reported as would_deactivate (unverified, RFC 0023 question 16)"
    ));
    if to.is_some() {
        unverified.push(
            "schedule.end is read as exclusive: whether a run at the end instant itself runs is \
             not confirmed by a vendor source (unverified)"
                .to_owned(),
        );
    }

    Ok(Read {
        extracted: Extracted {
            schedule: level.schedule(),
            model: level.model(),
            retention: None,
            source_note: None,
            unverified,
            not_counted: None,
            append_search: None,
            scope: Vec::new(),
            reads_tenant_default: false,
        },
        level,
    })
}

/// The outcomes a day past which Falcon deactivates a rule.
fn guardrail(outcomes: u32) -> Limit {
    Limit {
        n: Setting::Open(
            Unknown::new(
                "crowdstrike::outcomes_per_day",
                "The number of outcomes in a day past which Falcon deactivates a rule is not \
                 confirmed.",
            ),
            Some(outcomes),
        ),
        per: Setting::engine(DAY),
    }
}

/// A non-empty string at `key` of `object`.
fn text<'a>(object: &'a Json, key: &str) -> Option<&'a str> {
    object
        .get(key)
        .and_then(Json::as_str)
        .filter(|text| !text.is_empty())
}

/// `details.<key>`, lowercased as deploy does.
fn lowercase(details: &Json, key: &str) -> Result<String, Unsupported> {
    text(details, key)
        .map(str::to_lowercase)
        .ok_or_else(|| Unsupported::Kind(format!("details.{key} is required")))
}

/// `schedule.<key>` as a span of time: a duration such as `30m` or `1h`.
fn span(schedule: &Json, key: &str) -> Result<Duration, Unsupported> {
    let written = text(schedule, key)
        .ok_or_else(|| Unsupported::Kind(format!("schedule.{key} is required")))?;
    duration_seconds(written, false)
        .ok()
        .and_then(bounded)
        .ok_or_else(|| {
            Unsupported::Kind(format!(
                "schedule.{key} {written:?} is not a duration (30m, 1h, 7d)"
            ))
        })
}

/// `schedule.<key>` as an instant, read as deploy sends it; `None` when unset.
fn instant(schedule: &Json, key: &str) -> Result<Option<Timestamp>, Unsupported> {
    let Some(written) = text(schedule, key) else {
        return Ok(None);
    };
    fix_datetime(written)
        .parse::<Timestamp>()
        .map(Some)
        .map_err(|_| {
            Unsupported::Kind(format!(
                "schedule.{key} {written:?} is not a date and time (2026-01-02T03:04:05Z)"
            ))
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
        read(block, tenant_setup).map(|read| read.extracted)
    }

    const MINUTE: Duration = Duration::from_mins(1);
    const HOUR: Duration = Duration::from_hours(1);

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    /// A block with `schedule` and `details` objects given as JSON text.
    fn run(schedule: &str, trigger: &str, outcome: &str) -> Result<Extracted, Unsupported> {
        let block = format!(
            r#"{{"query":"event_simpleName=ProcessRollup2","schedule":{schedule},"details":{{"trigger":"{trigger}","outcome":"{outcome}"}}}}"#
        );
        extract(&Json::parse(&block).unwrap(), &Json::Null)
    }

    fn ok(schedule: &str, trigger: &str, outcome: &str) -> Extracted {
        run(schedule, trigger, outcome).unwrap()
    }

    fn kind(result: Result<Extracted, Unsupported>) -> String {
        match result {
            Err(Unsupported::Kind(text)) => text,
            other => panic!("expected Unsupported::Kind, got {other:?}"),
        }
    }

    const HOURLY: &str = r#"{"frequency":"1h","lookback":"2h"}"#;

    #[test]
    fn frequency_and_lookback_are_the_blocks_on_event_time_with_no_delay() {
        let extracted = ok(
            r#"{"frequency":"30m","lookback":"90m"}"#,
            "summary",
            "detection",
        );
        assert_eq!(
            extracted.schedule,
            Schedule::Interval {
                every: 30 * MINUTE,
                lookback: 90 * MINUTE,
                delay: Duration::ZERO,
                clock: Clock::Event,
                active: None,
                mask: None,
                end_inclusive: false,
            }
        );
        assert_eq!(extracted.retention, None);
        assert_eq!(extracted.source_note, None);
        assert_eq!(extracted.not_counted, None);
        assert_eq!(extracted.append_search, None);
    }

    #[test]
    fn a_lookback_shorter_than_the_frequency_is_a_gap_not_an_error() {
        let extracted = ok(
            r#"{"frequency":"1h","lookback":"15m"}"#,
            "summary",
            "detection",
        );
        assert_eq!(extracted.schedule.every(), Some(HOUR));
        assert_eq!(extracted.schedule.lookback(), 15 * MINUTE);
    }

    #[test]
    fn a_day_and_a_compound_duration_are_read() {
        let extracted = ok(
            r#"{"frequency":"1d","lookback":"1h30m"}"#,
            "summary",
            "detection",
        );
        assert_eq!(extracted.schedule.every(), Some(DAY));
        assert_eq!(extracted.schedule.lookback(), 90 * MINUTE);
    }

    fn active(extracted: &Extracted) -> Option<Active> {
        match extracted.schedule {
            Schedule::Interval { active, .. } => active,
            ref other => panic!("{other:?}"),
        }
    }

    #[test]
    fn no_start_and_no_end_is_no_active_span() {
        assert_eq!(active(&ok(HOURLY, "summary", "detection")), None);
    }

    #[test]
    fn a_start_alone_opens_the_span_at_it() {
        let extracted = ok(
            r#"{"frequency":"1h","lookback":"2h","start":"2026-03-01T08:00:00Z"}"#,
            "summary",
            "detection",
        );
        assert_eq!(
            active(&extracted),
            Some(Active {
                from: Some(ts("2026-03-01T08:00:00Z")),
                to: None
            })
        );
    }

    #[test]
    fn an_end_alone_closes_the_span_at_it() {
        let extracted = ok(
            r#"{"frequency":"1h","lookback":"2h","end":"2026-03-02T09:30:00Z"}"#,
            "summary",
            "detection",
        );
        assert_eq!(
            active(&extracted),
            Some(Active {
                from: None,
                to: Some(ts("2026-03-02T09:30:00Z"))
            })
        );
    }

    #[test]
    fn a_start_and_an_end_bound_the_span() {
        let extracted = ok(
            r#"{"frequency":"1h","lookback":"2h","start":"2026-03-01T08:00:00Z","end":"2026-03-02T09:30:00Z"}"#,
            "summary",
            "detection",
        );
        assert_eq!(
            active(&extracted),
            Some(Active {
                from: Some(ts("2026-03-01T08:00:00Z")),
                to: Some(ts("2026-03-02T09:30:00Z"))
            })
        );
    }

    #[test]
    fn a_start_after_the_end_leaves_no_run_and_is_unsupported() {
        let reason = kind(run(
            r#"{"frequency":"1h","lookback":"2h","start":"2026-03-05T00:00:00Z","end":"2026-03-01T00:00:00Z"}"#,
            "summary",
            "detection",
        ));
        assert_eq!(
            reason,
            "schedule.start 2026-03-05T00:00:00Z is not before schedule.end \
             2026-03-01T00:00:00Z: the rule never runs"
        );
    }

    #[test]
    fn a_start_equal_to_the_end_is_unsupported_and_one_second_before_is_not() {
        let equal = kind(run(
            r#"{"frequency":"1h","lookback":"2h","start":"2026-03-01T00:00:00Z","end":"2026-03-01T00:00:00Z"}"#,
            "summary",
            "detection",
        ));
        assert!(equal.contains("is not before"), "{equal}");
        let before = ok(
            r#"{"frequency":"1h","lookback":"2h","start":"2026-03-01T00:00:00Z","end":"2026-03-01T00:00:01Z"}"#,
            "summary",
            "detection",
        );
        assert!(active(&before).is_some());
    }

    #[test]
    fn a_start_and_end_in_different_offsets_are_compared_as_instants() {
        // 10:00+02:00 is 08:00Z: after an end of 07:30Z, before one of 08:30Z.
        let after = kind(run(
            r#"{"frequency":"1h","lookback":"2h","start":"2026-03-01T10:00:00+02:00","end":"2026-03-01T07:30:00Z"}"#,
            "summary",
            "detection",
        ));
        assert!(after.contains("is not before"), "{after}");
        let extracted = ok(
            r#"{"frequency":"1h","lookback":"2h","start":"2026-03-01T10:00:00+02:00","end":"2026-03-01T08:30:00Z"}"#,
            "summary",
            "detection",
        );
        assert_eq!(
            active(&extracted),
            Some(Active {
                from: Some(ts("2026-03-01T08:00:00Z")),
                to: Some(ts("2026-03-01T08:30:00Z"))
            })
        );
    }

    #[test]
    fn an_end_with_an_offset_is_moved_to_utc() {
        let extracted = ok(
            r#"{"frequency":"1h","lookback":"2h","end":"2026-03-01T08:00:00-05:00"}"#,
            "summary",
            "detection",
        );
        assert_eq!(
            active(&extracted).and_then(|span| span.to),
            Some(ts("2026-03-01T13:00:00Z"))
        );
    }

    #[test]
    fn a_date_only_start_is_midnight_utc_as_deploy_sends_it() {
        let extracted = ok(
            r#"{"frequency":"1h","lookback":"2h","start":"2026-03-01"}"#,
            "summary",
            "detection",
        );
        assert_eq!(
            active(&extracted).and_then(|span| span.from),
            Some(ts("2026-03-01T00:00:00Z"))
        );
    }

    #[test]
    fn a_start_without_a_zone_is_read_as_utc_as_deploy_sends_it() {
        let extracted = ok(
            r#"{"frequency":"1h","lookback":"2h","start":"2026-03-01 08:00:00"}"#,
            "summary",
            "detection",
        );
        assert_eq!(
            active(&extracted).and_then(|span| span.from),
            Some(ts("2026-03-01T08:00:00Z"))
        );
    }

    #[test]
    fn a_start_with_an_offset_is_moved_to_utc() {
        let extracted = ok(
            r#"{"frequency":"1h","lookback":"2h","start":"2026-03-01T08:00:00+02:00"}"#,
            "summary",
            "detection",
        );
        assert_eq!(
            active(&extracted).and_then(|span| span.from),
            Some(ts("2026-03-01T06:00:00Z"))
        );
    }

    #[test]
    fn an_empty_start_is_not_set() {
        let extracted = ok(
            r#"{"frequency":"1h","lookback":"2h","start":"","end":""}"#,
            "summary",
            "detection",
        );
        assert_eq!(active(&extracted), None);
    }

    #[test]
    fn a_start_that_is_not_a_date_is_unsupported() {
        let reason = kind(run(
            r#"{"frequency":"1h","lookback":"2h","start":"next week"}"#,
            "summary",
            "detection",
        ));
        assert!(reason.starts_with("schedule.start \"next week\" is not a date"));
        let reason = kind(run(
            r#"{"frequency":"1h","lookback":"2h","end":"soon"}"#,
            "summary",
            "detection",
        ));
        assert!(reason.starts_with("schedule.end \"soon\" is not a date"));
    }

    #[test]
    fn summary_is_one_outcome_per_run_with_no_cap() {
        let model = ok(HOURLY, "summary", "detection").model;
        assert_eq!(model.unit, Unit::PerRun);
        assert_eq!(model.cap, None);
        assert_eq!(model.trigger, None);
        assert!(model.group_by.is_empty());
    }

    #[test]
    fn verbose_is_one_outcome_per_row_capped_at_50_a_run() {
        let model = ok(HOURLY, "verbose", "detection").model;
        assert_eq!(model.unit, Unit::PerResult);
        assert_eq!(
            model.cap,
            Some(Cap {
                n: 50,
                past: Past::Drop
            })
        );
    }

    #[test]
    fn the_trigger_is_read_in_any_case() {
        assert_eq!(
            ok(HOURLY, "VERBOSE", "detection").model.unit,
            Unit::PerResult
        );
        assert_eq!(ok(HOURLY, "Summary", "detection").model.unit, Unit::PerRun);
    }

    #[test]
    fn detection_and_incident_both_count_in_any_case() {
        for outcome in ["detection", "incident", "Detection", "INCIDENT"] {
            let extracted = ok(HOURLY, "summary", outcome);
            assert_eq!(extracted.not_counted, None, "{outcome}");
            assert_eq!(extracted.model.unit, Unit::PerRun, "{outcome}");
        }
    }

    #[test]
    fn an_unknown_trigger_or_outcome_is_unsupported() {
        assert_eq!(
            kind(run(HOURLY, "burst", "detection")),
            "details.trigger \"burst\" is neither summary nor verbose"
        );
        assert_eq!(
            kind(run(HOURLY, "summary", "alert")),
            "details.outcome \"alert\" is neither detection nor incident"
        );
    }

    #[test]
    fn the_guardrail_is_50_a_day_for_a_rule_that_runs_more_than_once_a_day() {
        // 23h59m is the longest frequency that is more than once a day.
        for frequency in ["5m", "1h", "23h59m"] {
            let schedule = format!(r#"{{"frequency":"{frequency}","lookback":"1h"}}"#);
            let guardrail = ok(&schedule, "summary", "detection").model.guardrail;
            assert_eq!(
                guardrail,
                Some(Guardrail {
                    outcomes: 50,
                    per: DAY,
                    verified: false
                }),
                "{frequency}"
            );
        }
    }

    #[test]
    fn the_guardrail_is_100_a_day_for_a_rule_that_runs_at_most_once_a_day() {
        // 24h is exactly once a day: the boundary.
        for frequency in ["24h", "1d", "2d"] {
            let schedule = format!(r#"{{"frequency":"{frequency}","lookback":"1d"}}"#);
            let guardrail = ok(&schedule, "summary", "detection").model.guardrail;
            assert_eq!(
                guardrail,
                Some(Guardrail {
                    outcomes: 100,
                    per: DAY,
                    verified: false
                }),
                "{frequency}"
            );
        }
    }

    #[test]
    fn the_guardrail_is_never_verified_and_the_plan_says_what_is_not() {
        let extracted = ok(HOURLY, "summary", "detection");
        assert_eq!(extracted.model.guardrail.map(|g| g.verified), Some(false));
        assert_eq!(extracted.unverified.len(), 2);
        assert!(extracted.unverified[0].contains("5m"));
        assert!(extracted.unverified[0].contains("168h"));
        assert!(extracted.unverified[1].contains("50 outcomes a day"));
        assert!(extracted.unverified[1].contains("never reported as would_deactivate"));
    }

    #[test]
    fn the_cap_and_the_guardrail_do_not_touch_dedup_or_suppression() {
        let model = ok(HOURLY, "verbose", "incident").model;
        assert_eq!(model.dedup, crate::backtest::alert_model::Dedup::None);
        assert_eq!(model.suppression, None);
        assert_eq!(model.correlation, None);
    }

    #[test]
    fn a_missing_part_is_unsupported_and_says_which() {
        for (block, reason) in [
            (r#"{}"#, "schedule is required"),
            (
                r#"{"schedule":{"frequency":"1h","lookback":"1h"}}"#,
                "details is required",
            ),
            (
                r#"{"schedule":{"lookback":"1h"},"details":{"trigger":"summary","outcome":"detection"}}"#,
                "schedule.frequency is required",
            ),
            (
                r#"{"schedule":{"frequency":"1h"},"details":{"trigger":"summary","outcome":"detection"}}"#,
                "schedule.lookback is required",
            ),
            (
                r#"{"schedule":{"frequency":"1h","lookback":"1h"},"details":{"outcome":"detection"}}"#,
                "details.trigger is required",
            ),
            (
                r#"{"schedule":{"frequency":"1h","lookback":"1h"},"details":{"trigger":"summary"}}"#,
                "details.outcome is required",
            ),
        ] {
            assert_eq!(
                kind(extract(&Json::parse(block).unwrap(), &Json::Null)),
                reason,
                "{block}"
            );
        }
    }

    #[test]
    fn a_frequency_or_lookback_that_is_not_a_duration_or_is_zero_is_unsupported() {
        for (schedule, key) in [
            (r#"{"frequency":"hourly","lookback":"1h"}"#, "frequency"),
            (r#"{"frequency":"0m","lookback":"1h"}"#, "frequency"),
            (r#"{"frequency":"1h","lookback":"a day"}"#, "lookback"),
            (r#"{"frequency":"1h","lookback":"0h"}"#, "lookback"),
        ] {
            let reason = kind(run(schedule, "summary", "detection"));
            assert!(
                reason.starts_with(&format!("schedule.{key} "))
                    && reason.contains("not a duration"),
                "{schedule}: {reason}"
            );
        }
    }

    #[test]
    fn a_frequency_below_5m_and_a_lookback_above_168h_are_named_in_the_plan() {
        let extracted = ok(
            r#"{"frequency":"4m","lookback":"169h"}"#,
            "summary",
            "detection",
        );
        assert_eq!(extracted.unverified.len(), 4);
        assert_eq!(
            extracted.unverified[1],
            "this rule's schedule.frequency 4m is below the vendor's 5m bound"
        );
        assert_eq!(
            extracted.unverified[2],
            "this rule's schedule.lookback 169h is above the vendor's 168h bound"
        );
    }

    #[test]
    fn an_end_the_rule_sets_is_named_unverified_and_a_rule_without_one_is_not() {
        let with_end = ok(
            r#"{"frequency":"1h","lookback":"2h","end":"2026-03-02T09:30:00Z"}"#,
            "summary",
            "detection",
        );
        assert_eq!(with_end.unverified.len(), 3);
        assert_eq!(
            with_end.unverified[2],
            "schedule.end is read as exclusive: whether a run at the end instant itself runs is \
             not confirmed by a vendor source (unverified)"
        );
        // a start alone has no end to be unsure of
        let start_only = ok(
            r#"{"frequency":"1h","lookback":"2h","start":"2026-03-01T08:00:00Z"}"#,
            "summary",
            "detection",
        );
        assert_eq!(start_only.unverified.len(), 2);
    }

    #[test]
    fn a_frequency_of_5m_and_a_lookback_of_168h_are_inside_the_bounds() {
        let extracted = ok(
            r#"{"frequency":"5m","lookback":"168h"}"#,
            "summary",
            "detection",
        );
        assert_eq!(extracted.unverified.len(), 2);
        // One past each edge.
        let extracted = ok(
            r#"{"frequency":"299s","lookback":"10081m"}"#,
            "summary",
            "detection",
        );
        assert_eq!(extracted.unverified.len(), 4);
    }

    #[test]
    fn a_span_past_the_longest_deploy_sends_is_unsupported() {
        // 9_223_372_036_854_775 s is the longest; one more second is not.
        let longest = ok(
            r#"{"frequency":"9223372036854775s","lookback":"1h"}"#,
            "summary",
            "detection",
        );
        assert_eq!(
            longest.schedule.every(),
            Some(Duration::from_secs(9_223_372_036_854_775))
        );
        for schedule in [
            r#"{"frequency":"9223372036854776s","lookback":"1h"}"#,
            r#"{"frequency":"1h","lookback":"99999999999999999999999d"}"#,
        ] {
            let reason = kind(run(schedule, "summary", "detection"));
            assert!(reason.contains("is not a duration"), "{schedule}: {reason}");
        }
    }

    #[test]
    fn multi_byte_text_is_refused_not_read() {
        for schedule in [
            r#"{"frequency":"１h","lookback":"1h"}"#,
            r#"{"frequency":"1h","lookback":"2時間"}"#,
            r#"{"frequency":"1h","lookback":"1h","start":"２０２６-03-01T00:00:00Z"}"#,
            r#"{"frequency":"1h","lookback":"1h","end":"終わり"}"#,
        ] {
            let reason = kind(run(schedule, "summary", "detection"));
            assert!(reason.contains("schedule."), "{schedule}: {reason}");
        }
        assert_eq!(
            kind(run(HOURLY, "概要", "detection")),
            "details.trigger \"概要\" is neither summary nor verbose"
        );
        assert_eq!(
            kind(run(HOURLY, "summary", "検知")),
            "details.outcome \"検知\" is neither detection nor incident"
        );
    }
}
