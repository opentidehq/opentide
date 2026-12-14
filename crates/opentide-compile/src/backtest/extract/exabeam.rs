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
//! the order written, all in UTC (the block's times are UTC):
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
//! What no vendor source confirms is left off and listed in
//! [`Extracted::unverified`]: the guardrail (50 triggers or 500 sequence
//! matches in 5 minutes stops the rule, carried with `verified: false`, so the
//! gate never reports `would_deactivate` for it), and the thresholds that are
//! not a `count` of more than a number.

use std::time::Duration;

use opentide_schema::objects::platform::exabeam::{delay_minutes, duration};

use super::{Extracted, Unsupported};
use crate::Json;
use crate::backtest::alert_model::{AlertModel, Correlation, Guardrail, Suppression, Unit};
use crate::backtest::schedule::{Clock, Mask, Schedule};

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
pub(super) fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
    let delay = match block.get("delay").and_then(Json::as_str) {
        Some(written) if !written.is_empty() => {
            let minutes = delay_minutes(written).ok_or_else(|| {
                Unsupported::Kind(format!("delay {written:?} is not a duration in m or h"))
            })?;
            Duration::from_mins(minutes)
        }
        _ => DEFAULT_DELAY,
    };
    let expressions = recurrences(block)?;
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

    let mut unverified = vec![format!(
        "the rule is modelled as stopped past {GUARDRAIL_TRIGGERS} triggers in 5 minutes, which \
         is never reported as would_deactivate; {GUARDRAIL_MATCHES} sequence matches in 5 \
         minutes is not modelled (unverified, RFC 0023 question 16)"
    )];
    let mut model = if sequences.len() == 1 {
        single(sequences[0], &mut unverified)?
    } else {
        correlated(block, &sequences, &mut unverified)?
    };
    model.suppression = suppression(block)?;
    model.guardrail = Some(Guardrail {
        outcomes: GUARDRAIL_TRIGGERS,
        per: GUARDRAIL_PER,
        verified: false,
    });

    Ok(Extracted {
        schedule: Schedule::Interval {
            every: RUN,
            lookback: RUN,
            delay,
            clock: Clock::Event,
            active: None,
            mask,
        },
        model,
        retention: Some(RETENTION),
        source_note: None,
        unverified,
        not_counted: not_counted(block, tenant_setup)?,
        append_search: None,
    })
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
    let unit_seconds: u64 = match unit {
        'm' => 60,
        'h' => 3_600,
        'd' => 86_400,
        _ => 604_800,
    };
    count
        .checked_mul(unit_seconds)
        .map(Duration::from_secs)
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

/// The block's `schedule` recurrences as mask expressions (the module's table).
fn recurrences(block: &Json) -> Result<Vec<String>, Unsupported> {
    let Some(items) = block.get("schedule").and_then(Json::as_array) else {
        return Ok(Vec::new());
    };
    items
        .iter()
        .enumerate()
        .map(|(index, item)| {
            let at = |key: &str| {
                text(item, key).ok_or_else(|| {
                    Unsupported::Kind(format!("schedule[{index}].{key} is required"))
                })
            };
            let every = at("every")?;
            let times = format!("{}-{}", at("from")?, at("to")?);
            let names = |key: &str| -> Vec<String> {
                match item.get(key) {
                    Some(Json::Array(days)) => days
                        .iter()
                        .map(|day| day.as_str().map_or_else(|| day.to_text(), str::to_owned))
                        .collect(),
                    _ => Vec::new(),
                }
            };
            match every {
                "day" => Ok(format!("day {times}")),
                "week" => Ok(format!("week {} {times}", names("days").join(","))),
                "month" => {
                    let mut days = names("days");
                    if item.get("last_day").is_some_and(Json::is_true) {
                        days.push("last".to_owned());
                    }
                    Ok(format!("month {} {times}", days.join(",")))
                }
                "days" => Ok(format!("days {}-{} {times}", at("first")?, at("last")?)),
                other => Err(Unsupported::Kind(format!(
                    "schedule[{index}].every {other:?} is not day, week, month or days"
                ))),
            }
        })
        .collect()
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

/// What a threshold says, for the plan, when the model leaves it off.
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

/// The model of a rule with one sequence.
fn single(sequence: &Json, unverified: &mut Vec<String>) -> Result<AlertModel, Unsupported> {
    let Some(threshold) = sequence
        .get("threshold")
        .filter(|threshold| threshold.as_object().is_some())
    else {
        // Without a threshold the rule triggers on every matching event, a
        // `group_by` or not.
        return Ok(AlertModel::new(Unit::PerEvent));
    };
    let mut model = AlertModel {
        group_by: fields(sequence, "group_by"),
        ..AlertModel::new(Unit::PerGroup)
    };
    match count_threshold(threshold) {
        Some((needed, within)) => {
            model.correlation = Some(Correlation {
                labels: vec![label(sequence, 0)],
                within: span("sequences[0].threshold.within", within, "mhd")?,
                matches_required: needed,
                ordered: false,
            });
        }
        None => unverified.push(format!(
            "the threshold of sequence {} ({}) is not modelled: only a count of more than a \
             whole number is",
            label(sequence, 0),
            threshold_text(threshold)
        )),
    }
    Ok(model)
}

/// The model of a rule with two or more sequences: an ordered correlation.
fn correlated(
    block: &Json,
    sequences: &[&Json],
    unverified: &mut Vec<String>,
) -> Result<AlertModel, Unsupported> {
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
    for (sequence, name) in sequences.iter().zip(&labels) {
        if let Some(threshold) = sequence
            .get("threshold")
            .filter(|threshold| threshold.as_object().is_some())
        {
            unverified.push(format!(
                "the threshold of sequence {name} ({}) is not modelled across a correlation",
                threshold_text(threshold)
            ));
        }
    }
    Ok(AlertModel {
        group_by: fields(correlation, "group_by"),
        correlation: Some(Correlation {
            labels,
            within: span("correlation.within", within, "mhd")?,
            matches_required: 1,
            ordered: true,
        }),
        ..AlertModel::new(Unit::PerGroup)
    })
}

/// The block's `suppression`.
fn suppression(block: &Json) -> Result<Option<Suppression>, Unsupported> {
    let Some(suppression) = block
        .get("suppression")
        .filter(|suppression| suppression.as_object().is_some())
    else {
        return Ok(None);
    };
    let held = text(suppression, "for")
        .ok_or_else(|| Unsupported::Kind("suppression.for is required".to_owned()))?;
    Ok(Some(Suppression {
        duration: span("suppression.for", held, "mhdw")?,
        group_by: fields(suppression, "group_by"),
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
        None => tenant_setup.get("test_mode").is_some_and(Json::is_true),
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
    fn each_kind_of_recurrence_has_its_expression_in_the_order_written() {
        let extracted = one(r#""schedule":[
                {"every":"week","from":"8:00Z","to":"18:00Z","days":["monday","friday"]},
                {"every":"month","from":"00:00Z","to":"06:00Z","days":[1,15]},
                {"every":"month","from":"00:00Z","to":"06:00Z","last_day":true},
                {"every":"month","from":"00:00Z","to":"06:00Z","days":[28],"last_day":true},
                {"every":"month","from":"00:00Z","to":"06:00Z","days":[3],"last_day":false},
                {"every":"days","from":"09:00Z","to":"10:00Z","first":"monday","last":"friday"},
                {"every":"day","from":"22:00Z","to":"23:00Z"}
            ]"#);
        assert_eq!(
            mask(&extracted).map(|mask| mask.expressions),
            Some(vec![
                "week monday,friday 8:00Z-18:00Z".to_owned(),
                "month 1,15 00:00Z-06:00Z".to_owned(),
                "month last 00:00Z-06:00Z".to_owned(),
                "month 28,last 00:00Z-06:00Z".to_owned(),
                "month 3 00:00Z-06:00Z".to_owned(),
                "days monday-friday 09:00Z-10:00Z".to_owned(),
                "day 22:00Z-23:00Z".to_owned(),
            ])
        );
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
    fn a_threshold_that_is_not_a_count_of_more_than_a_whole_number_is_listed_not_modelled() {
        for (function, operator, value) in [
            ("count", "less_than", "5"),
            ("count", "more_than", "4.5"),
            ("unique_count", "more_than", "5"),
            ("sum", "more_than", "100"),
            ("count", "in", r#"[1,2]"#),
        ] {
            let extracted = threshold(function, operator, value, "10m");
            let case = format!("{function} {operator} {value}");
            assert_eq!(extracted.model.correlation, None, "{case}");
            // The unit and the grouping stay: the rule still alerts per group.
            assert_eq!(extracted.model.unit, Unit::PerGroup, "{case}");
            assert_eq!(extracted.model.group_by, ["user", "host"], "{case}");
            assert_eq!(extracted.unverified.len(), 2, "{case}");
            assert!(
                extracted.unverified[1].starts_with("the threshold of sequence burst ("),
                "{case}: {}",
                extracted.unverified[1]
            );
            assert!(extracted.unverified[1].contains(&format!("{operator} {value} within 10m")));
        }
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
    fn a_threshold_inside_a_correlation_is_listed_not_modelled() {
        let extracted = ok(
            r#"{"sequences":[{"query":"a","name":"x","threshold":{"function":"count","operator":"more_than","value":9,"within":"5m"}},{"query":"b"}],"correlation":{"within":"1h"}}"#,
        );
        assert_eq!(extracted.model.correlation.unwrap().matches_required, 1);
        assert_eq!(extracted.unverified.len(), 2);
        assert_eq!(
            extracted.unverified[1],
            "the threshold of sequence x (count events more_than 9 within 5m) is not modelled \
             across a correlation"
        );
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
}
