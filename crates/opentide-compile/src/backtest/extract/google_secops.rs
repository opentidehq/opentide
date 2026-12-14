//! Google Security Operations: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms; RFC 0023 A.5).
//!
//! The backtest is native: the vendor's test rule applies the run frequency
//! itself, so the schedule here is what the plan **records**, not what a
//! simulator walks.
//!
//! | `run_frequency` | schedule |
//! |-----------------|----------|
//! | `LIVE` | streaming, no delay |
//! | `LIVE_CUSTOMIZABLE` | streaming, delayed by `schedule.late_arriving_data_adjustment` |
//! | `HOURLY_CUSTOMIZABLE` | every hour, delayed by the same |
//! | `DAILY` | every 24 hours |
//! | unset | Google's default, modelled by the rule's shape (unverified) |
//!
//! An interval's lookback is `match.window` when the rule has one, else its
//! frequency. `schedule.late_arriving_data_adjustment` and
//! `schedule.ensure_enrichment_completeness` are kept in
//! [`Extracted::source_note`] for the plan, where the frequency allows them.
//!
//! A rule with a `match` section raises one detection per match group per
//! window; one without raises one per matching event. `options.suppression_window`
//! suppresses repeats per match group and is applied by the test rule.
//! Detections count only when the block's `alerting` is on **as released**
//! (the extraction is called with the released block, where an unset
//! `alerting` is on); with it off they are reported as detections beside the
//! budget ([`Extracted::not_counted`]). A rule version is limited to 10,000
//! detections a day, a guardrail the RFC states without an unverified mark.

use std::time::Duration;

use opentide_schema::objects::platform::google_secops::duration_seconds;

use super::{Extracted, Unsupported};
use crate::Json;
use crate::backtest::alert_model::{AlertModel, Guardrail, Suppression, Unit};
use crate::backtest::schedule::{Clock, Schedule};

/// How long SecOps keeps the data a rule reads (RFC 0023 A.5: 12 months).
const RETENTION: Duration = Duration::from_hours(365 * 24);

/// The detections a day past which a rule version is deactivated.
const GUARDRAIL_DETECTIONS: u32 = 10_000;

const HOUR: Duration = Duration::from_hours(1);
const DAY: Duration = Duration::from_hours(24);

/// The schedule and alert model of `block`, a Google SecOps rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (not read), called with the block as released.
pub(super) fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
    let _ = tenant_setup;
    let window = match block.get("match").filter(|m| m.as_object().is_some()) {
        Some(group) => match text(group, "window") {
            Some(written) => Some(span("match.window", written)?),
            None => None,
        },
        None => None,
    };
    let schedule_block = block
        .get("schedule")
        .filter(|schedule| schedule.as_object().is_some());
    let late =
        match schedule_block.and_then(|schedule| text(schedule, "late_arriving_data_adjustment")) {
            Some(written) => Some(span("schedule.late_arriving_data_adjustment", written)?),
            None => None,
        };
    let enrichment = schedule_block
        .and_then(|schedule| schedule.get("ensure_enrichment_completeness"))
        .and_then(Json::as_bool);
    let has_match = block.get("match").is_some_and(|m| m.as_object().is_some());

    let frequency = text(block, "run_frequency");
    let mut unverified = Vec::new();
    let schedule = schedule_of(frequency, window, late, has_match, &mut unverified)?;
    if late.is_some() {
        unverified.push(
            "whether the test rule applies late_arriving_data_adjustment re-runs or counts each \
             detection once is unsettled (RFC 0023 question 15)"
                .to_owned(),
        );
    }

    let group_by: Vec<String> = block
        .get("match")
        .and_then(|group| group.get("group_by"))
        .and_then(Json::as_array)
        .map(|names| {
            names
                .iter()
                .filter_map(Json::as_str)
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default();
    let mut model = if has_match {
        AlertModel {
            group_by: group_by.clone(),
            ..AlertModel::new(Unit::PerGroup)
        }
    } else {
        AlertModel::new(Unit::PerEvent)
    };
    model.suppression = match block
        .get("options")
        .and_then(|options| text(options, "suppression_window"))
    {
        Some(written) => Some(Suppression {
            duration: span("options.suppression_window", written)?,
            group_by,
        }),
        None => None,
    };
    model.guardrail = Some(Guardrail {
        outcomes: GUARDRAIL_DETECTIONS,
        per: DAY,
        verified: true,
    });

    let not_counted = (block.get("alerting").and_then(Json::as_bool) == Some(false)).then(|| {
        "alerting is off: the rule's detections are reported as detections, beside the budget"
            .to_owned()
    });

    Ok(Extracted {
        schedule,
        model,
        retention: Some(RETENTION),
        source_note: Some(note(frequency, late, enrichment)),
        unverified,
        not_counted,
        append_search: None,
    })
}

/// The schedule `run_frequency` names, over `window` (`match.window`) and
/// delayed by `late` where the frequency allows it; what is assumed without a
/// frequency is added to `unverified`.
fn schedule_of(
    frequency: Option<&str>,
    window: Option<Duration>,
    late: Option<Duration>,
    has_match: bool,
    unverified: &mut Vec<String>,
) -> Result<Schedule, Unsupported> {
    Ok(match frequency {
        Some("LIVE") => Schedule::Streaming {
            delay: Duration::ZERO,
            clock: Clock::Event,
        },
        Some("LIVE_CUSTOMIZABLE") => Schedule::Streaming {
            delay: late.unwrap_or_default(),
            clock: Clock::Event,
        },
        Some("HOURLY_CUSTOMIZABLE") => Schedule::interval(
            HOUR,
            window.unwrap_or(HOUR),
            late.unwrap_or_default(),
            Clock::Event,
        ),
        Some("DAILY") => {
            Schedule::interval(DAY, window.unwrap_or(DAY), Duration::ZERO, Clock::Event)
        }
        Some(other) => {
            return Err(Unsupported::Kind(format!(
                "run_frequency {other:?} is not LIVE, LIVE_CUSTOMIZABLE, HOURLY_CUSTOMIZABLE or DAILY"
            )));
        }
        None => {
            unverified.push(
                "run_frequency is not set, so Google's default applies; it is modelled as \
                 real-time for a rule without a match section and hourly for one with it \
                 (unverified)"
                    .to_owned(),
            );
            if has_match {
                Schedule::interval(HOUR, window.unwrap_or(HOUR), Duration::ZERO, Clock::Event)
            } else {
                Schedule::Streaming {
                    delay: Duration::ZERO,
                    clock: Clock::Event,
                }
            }
        }
    })
}

/// A non-empty string at `key` of `object`.
fn text<'a>(object: &'a Json, key: &str) -> Option<&'a str> {
    object
        .get(key)
        .and_then(Json::as_str)
        .filter(|text| !text.is_empty())
}

/// `written`, a duration (`30m`, `2h`, `1d`), as a span, for `path`.
fn span(path: &str, written: &str) -> Result<Duration, Unsupported> {
    duration_seconds(written)
        .map(Duration::from_secs)
        .ok_or_else(|| Unsupported::Kind(format!("{path} {written:?} is not a duration (30m, 2h)")))
}

/// What the native plan records of the run settings, one sentence.
fn note(frequency: Option<&str>, late: Option<Duration>, enrichment: Option<bool>) -> String {
    let mut parts = vec![format!(
        "the test rule runs at run_frequency {}",
        frequency.unwrap_or("(not set)")
    )];
    if let Some(late) = late {
        parts.push(format!(
            "late_arriving_data_adjustment {}",
            crate::backtest::schedule::duration_text(late)
        ));
    }
    if let Some(enrichment) = enrichment {
        parts.push(format!(
            "ensure_enrichment_completeness {}",
            if enrichment { "on" } else { "off" }
        ));
    }
    parts.join(", ")
}

#[cfg(test)]
mod tests {
    use super::*;

    const MINUTE: Duration = Duration::from_mins(1);

    fn run(block: &str) -> Result<Extracted, Unsupported> {
        extract(&Json::parse(block).unwrap(), &Json::Null)
    }

    fn ok(block: &str) -> Extracted {
        run(block).unwrap()
    }

    fn kind(result: Result<Extracted, Unsupported>) -> String {
        match result {
            Err(Unsupported::Kind(text)) => text,
            other => panic!("expected Unsupported::Kind, got {other:?}"),
        }
    }

    /// A single-event rule with `extra` members.
    fn single(extra: &str) -> Extracted {
        ok(&format!(r#"{{"events":"$e.x = 1"{extra}}}"#))
    }

    /// A rule with a match section of `window` and `extra` members.
    fn matched(window: &str, extra: &str) -> Extracted {
        ok(&format!(
            r#"{{"events":"$e.x = 1","match":{{"group_by":["$user","$host"],"window":"{window}"}}{extra}}}"#
        ))
    }

    #[test]
    fn live_is_streaming_with_no_delay_and_ignores_a_customization() {
        let extracted =
            single(r#","run_frequency":"LIVE","schedule":{"late_arriving_data_adjustment":"30m"}"#);
        assert_eq!(
            extracted.schedule,
            Schedule::Streaming {
                delay: Duration::ZERO,
                clock: Clock::Event
            }
        );
    }

    #[test]
    fn live_customizable_is_streaming_delayed_by_the_late_data_adjustment() {
        let extracted = single(
            r#","run_frequency":"LIVE_CUSTOMIZABLE","schedule":{"late_arriving_data_adjustment":"30m"}"#,
        );
        assert_eq!(
            extracted.schedule,
            Schedule::Streaming {
                delay: 30 * MINUTE,
                clock: Clock::Event
            }
        );
        let plain = single(r#","run_frequency":"LIVE_CUSTOMIZABLE""#);
        assert_eq!(plain.schedule.delay(), Duration::ZERO);
    }

    #[test]
    fn hourly_customizable_is_every_hour_over_the_match_window_after_the_adjustment() {
        let extracted = matched(
            "4h",
            r#","run_frequency":"HOURLY_CUSTOMIZABLE","schedule":{"late_arriving_data_adjustment":"2h"}"#,
        );
        assert_eq!(
            extracted.schedule,
            Schedule::Interval {
                every: HOUR,
                lookback: 4 * HOUR,
                delay: 2 * HOUR,
                clock: Clock::Event,
                active: None,
                mask: None
            }
        );
    }

    #[test]
    fn hourly_customizable_without_a_match_window_reads_one_hour_with_no_delay() {
        let extracted = single(r#","run_frequency":"HOURLY_CUSTOMIZABLE""#);
        assert_eq!(
            extracted.schedule,
            Schedule::interval(HOUR, HOUR, Duration::ZERO, Clock::Event)
        );
    }

    #[test]
    fn daily_is_every_24_hours_and_ignores_a_customization() {
        let extracted = matched(
            "72h",
            r#","run_frequency":"DAILY","schedule":{"late_arriving_data_adjustment":"1h"}"#,
        );
        assert_eq!(
            extracted.schedule,
            Schedule::interval(DAY, 72 * HOUR, Duration::ZERO, Clock::Event)
        );
        let plain = single(r#","run_frequency":"DAILY""#);
        assert_eq!(
            plain.schedule,
            Schedule::interval(DAY, DAY, Duration::ZERO, Clock::Event)
        );
    }

    #[test]
    fn an_unset_run_frequency_follows_the_rules_shape_and_says_so() {
        let streaming = single("");
        assert_eq!(
            streaming.schedule,
            Schedule::Streaming {
                delay: Duration::ZERO,
                clock: Clock::Event
            }
        );
        let hourly = matched("30m", "");
        assert_eq!(
            hourly.schedule,
            Schedule::interval(HOUR, 30 * MINUTE, Duration::ZERO, Clock::Event)
        );
        for extracted in [&streaming, &hourly] {
            assert_eq!(extracted.unverified.len(), 1);
            assert!(extracted.unverified[0].starts_with("run_frequency is not set"));
        }
    }

    #[test]
    fn a_set_run_frequency_has_nothing_unverified_but_the_late_data_question() {
        for frequency in ["LIVE", "DAILY", "HOURLY_CUSTOMIZABLE"] {
            let extracted = single(&format!(r#","run_frequency":"{frequency}""#));
            assert!(extracted.unverified.is_empty(), "{frequency}");
        }
        let extracted = single(
            r#","run_frequency":"LIVE_CUSTOMIZABLE","schedule":{"late_arriving_data_adjustment":"5m"}"#,
        );
        assert_eq!(extracted.unverified.len(), 1);
        assert!(extracted.unverified[0].contains("question 15"));
    }

    #[test]
    fn an_unknown_run_frequency_is_unsupported() {
        assert_eq!(
            kind(run(r#"{"events":"x","run_frequency":"weekly"}"#)),
            "run_frequency \"weekly\" is not LIVE, LIVE_CUSTOMIZABLE, HOURLY_CUSTOMIZABLE or DAILY"
        );
        // The values are the vendor's, spelled in capitals.
        assert!(run(r#"{"events":"x","run_frequency":"daily"}"#).is_err());
    }

    #[test]
    fn the_match_window_is_read_in_minutes_hours_and_days() {
        for (window, span) in [("30m", 30 * MINUTE), ("2h", 2 * HOUR), ("14d", 14 * DAY)] {
            let extracted = matched(window, r#","run_frequency":"HOURLY_CUSTOMIZABLE""#);
            assert_eq!(extracted.schedule.lookback(), span, "{window}");
        }
    }

    #[test]
    fn a_window_or_adjustment_or_suppression_that_is_not_a_duration_is_unsupported() {
        assert_eq!(
            kind(run(
                r#"{"events":"x","match":{"group_by":["$u"],"window":"soon"},"run_frequency":"DAILY"}"#
            )),
            "match.window \"soon\" is not a duration (30m, 2h)"
        );
        assert_eq!(
            kind(run(
                r#"{"events":"x","run_frequency":"LIVE_CUSTOMIZABLE","schedule":{"late_arriving_data_adjustment":"later"}}"#
            )),
            "schedule.late_arriving_data_adjustment \"later\" is not a duration (30m, 2h)"
        );
        assert_eq!(
            kind(run(
                r#"{"events":"x","options":{"suppression_window":"0m"}}"#
            )),
            "options.suppression_window \"0m\" is not a duration (30m, 2h)"
        );
    }

    #[test]
    fn a_rule_without_a_match_section_is_one_detection_per_event() {
        let model = single("").model;
        assert_eq!(model.unit, Unit::PerEvent);
        assert!(model.group_by.is_empty());
        assert_eq!(model.trigger, None);
        assert_eq!(model.cap, None);
        assert_eq!(model.correlation, None);
    }

    #[test]
    fn a_rule_with_a_match_section_is_one_detection_per_match_group() {
        let model = matched("1h", "").model;
        assert_eq!(model.unit, Unit::PerGroup);
        assert_eq!(model.group_by, ["$user", "$host"]);
    }

    #[test]
    fn the_suppression_window_suppresses_repeats_per_match_group() {
        let model = matched("1h", r#","options":{"suppression_window":"3h"}"#).model;
        assert_eq!(
            model.suppression,
            Some(Suppression {
                duration: 3 * HOUR,
                group_by: vec!["$user".to_owned(), "$host".to_owned()]
            })
        );
    }

    #[test]
    fn a_suppression_window_without_a_match_section_suppresses_the_whole_rule() {
        let model = single(r#","options":{"suppression_window":"10m"}"#).model;
        assert_eq!(
            model.suppression,
            Some(Suppression {
                duration: 10 * MINUTE,
                group_by: Vec::new()
            })
        );
    }

    #[test]
    fn options_without_a_suppression_window_suppress_nothing() {
        assert_eq!(single("").model.suppression, None);
        assert_eq!(
            single(r#","options":{"allow_zero_values":true}"#)
                .model
                .suppression,
            None
        );
    }

    #[test]
    fn the_guardrail_is_10000_detections_a_day_and_verified() {
        assert_eq!(
            single("").model.guardrail,
            Some(Guardrail {
                outcomes: 10_000,
                per: DAY,
                verified: true
            })
        );
    }

    #[test]
    fn retention_is_twelve_months() {
        assert_eq!(single("").retention, Some(365 * DAY));
    }

    #[test]
    fn detections_count_when_alerting_is_on_or_unset_as_released() {
        assert_eq!(single("").not_counted, None);
        assert_eq!(single(r#","alerting":true"#).not_counted, None);
        assert_eq!(single(r#","alerting":null"#).not_counted, None);
    }

    #[test]
    fn detections_are_reported_beside_the_budget_when_alerting_is_off() {
        let extracted = single(r#","alerting":false"#);
        assert_eq!(
            extracted.not_counted.as_deref(),
            Some(
                "alerting is off: the rule's detections are reported as detections, beside the \
                 budget"
            )
        );
        // The schedule and the model are still extracted: the detections are measured.
        assert_eq!(extracted.model.unit, Unit::PerEvent);
    }

    #[test]
    fn the_plan_records_the_run_settings() {
        assert_eq!(
            single("").source_note.as_deref(),
            Some("the test rule runs at run_frequency (not set)")
        );
        assert_eq!(
            single(r#","run_frequency":"DAILY""#).source_note.as_deref(),
            Some("the test rule runs at run_frequency DAILY")
        );
        assert_eq!(
            single(
                r#","run_frequency":"HOURLY_CUSTOMIZABLE","schedule":{"late_arriving_data_adjustment":"90m","ensure_enrichment_completeness":true}"#
            )
            .source_note
            .as_deref(),
            Some(
                "the test rule runs at run_frequency HOURLY_CUSTOMIZABLE, \
                 late_arriving_data_adjustment 90m, ensure_enrichment_completeness on"
            )
        );
        assert_eq!(
            single(
                r#","run_frequency":"LIVE_CUSTOMIZABLE","schedule":{"ensure_enrichment_completeness":false}"#
            )
            .source_note
            .as_deref(),
            Some(
                "the test rule runs at run_frequency LIVE_CUSTOMIZABLE, \
                 ensure_enrichment_completeness off"
            )
        );
    }

    #[test]
    fn nothing_names_a_retrohunt_and_nothing_appends_to_the_search() {
        let extracted = matched(
            "1h",
            r#","run_frequency":"HOURLY_CUSTOMIZABLE","alerting":false,"schedule":{"late_arriving_data_adjustment":"1h"}"#,
        );
        let everything = format!("{extracted:?}").to_lowercase();
        assert!(!everything.contains("retrohunt"));
        assert_eq!(extracted.append_search, None);
    }
}
