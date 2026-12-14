//! Graylog: the schedule and the alert model of a block (`specs/backtest.md`,
//! Schedules and runs and Platforms; RFC 0023 A.9).
//!
//! A definition runs every `schedule.every` (5m when unset) over
//! `schedule.window` (the interval when unset), or at each fire time of
//! `schedule.cron` in `schedule.timezone` (UTC when unset), which needs a
//! `window`. Equal values tumble; a longer window hops, and Graylog raises an
//! event per message per hop, which is [`Dedup::None`] over overlapping
//! lookbacks (the hops are `window / every`); a window shorter than the
//! interval leaves a gap, and is not an error here.
//!
//! A filter-only definition raises one event per message, at most
//! `event_limit` a run (1 to 1,000, 100 when unset; the rest are dropped). An
//! aggregation raises one event per `group_by` bucket that meets its
//! condition, or one a run without a `group_by`; the condition is the
//! backtester's to evaluate. Only `alert: true` definitions count: the events
//! of the others are reported beside the budget.
//!
//! The streams a rule names are aliases a tenant resolves (what deploy does);
//! extraction has no tenant, so [`Extracted::source_note`] keeps the aliases
//! for the plan.

use std::time::Duration;

use opentide_core::duration::duration_seconds;

use super::{Extracted, Unsupported};
use crate::Json;
use crate::backtest::alert_model::{AlertModel, Cap, Past, Unit};
use crate::backtest::schedule::{Clock, Schedule};

/// The interval of a definition that sets none.
const DEFAULT_EVERY: Duration = Duration::from_mins(5);

/// The most events a filter raises a run when `event_limit` is unset.
const DEFAULT_EVENT_LIMIT: u32 = 100;

/// The time zone of a cron schedule that names none.
const DEFAULT_TIMEZONE: &str = "UTC";

/// The schedule and alert model of `block`, a Graylog event definition's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (not read: the stream aliases are left for the plan).
pub(super) fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
    let _ = tenant_setup;
    let schedule = block
        .get("schedule")
        .filter(|schedule| schedule.as_object().is_some());
    let cron = schedule.and_then(|schedule| text(schedule, "cron"));
    let window = match schedule.and_then(|schedule| text(schedule, "window")) {
        Some(written) => Some(span("schedule.window", written)?),
        None => None,
    };

    let schedule = if let Some(expression) = cron {
        // A cron schedule has no interval, so the window is the lookback and
        // is required.
        let lookback = window.ok_or_else(|| {
            Unsupported::Kind("schedule.window is required with schedule.cron".to_owned())
        })?;
        let zone = schedule
            .and_then(|schedule| text(schedule, "timezone"))
            .unwrap_or(DEFAULT_TIMEZONE);
        Schedule::Cron {
            expression: expression.to_owned(),
            zone: zone.to_owned(),
            lookback,
            delay: Duration::ZERO,
            clock: Clock::Event,
        }
    } else {
        let every = match schedule.and_then(|schedule| text(schedule, "every")) {
            Some(written) => span("schedule.every", written)?,
            None => DEFAULT_EVERY,
        };
        Schedule::interval(every, window.unwrap_or(every), Duration::ZERO, Clock::Event)
    };

    let model = match block.get("aggregation").filter(|a| a.as_object().is_some()) {
        Some(aggregation) => {
            let group_by = list(aggregation.get("group_by"));
            let unit = if group_by.is_empty() {
                Unit::PerRun
            } else {
                Unit::PerGroup
            };
            AlertModel {
                group_by,
                ..AlertModel::new(unit)
            }
        }
        None => AlertModel {
            cap: Some(Cap {
                n: event_limit(block)?,
                past: Past::Drop,
            }),
            ..AlertModel::new(Unit::PerResult)
        },
    };

    // `alert` defaults to true; only a written `false` turns it off.
    let not_counted = (block.get("alert").and_then(Json::as_bool) == Some(false)).then(|| {
        "alert is false: the definition's events are not alerts, so they are reported beside \
         the budget"
            .to_owned()
    });

    Ok(Extracted {
        schedule,
        model,
        retention: None,
        source_note: source_note(block),
        unverified: Vec::new(),
        not_counted,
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

/// `written` as a span of time, for `path`.
fn span(path: &str, written: &str) -> Result<Duration, Unsupported> {
    duration_seconds(written, false)
        .ok()
        .and_then(|seconds| u64::try_from(seconds).ok())
        .map(Duration::from_secs)
        .ok_or_else(|| Unsupported::Kind(format!("{path} {written:?} is not a duration (5m, 1h)")))
}

/// `event_limit`, or its default: the most events a filter raises a run. A
/// value outside 1 to 1,000 is `validate`'s to report; the number is taken as
/// written when it can be a count.
fn event_limit(block: &Json) -> Result<u32, Unsupported> {
    match block.get("event_limit") {
        None | Some(Json::Null) => Ok(DEFAULT_EVENT_LIMIT),
        Some(value) => value
            .as_i64()
            .and_then(|limit| u32::try_from(limit).ok())
            .ok_or_else(|| {
                Unsupported::Kind(format!(
                    "event_limit {} is not a whole number of events",
                    value.to_compact()
                ))
            }),
    }
}

/// A `StringOrList` value as a list of names: a string is one, a list its
/// strings, and anything else none.
fn list(value: Option<&Json>) -> Vec<String> {
    match value {
        Some(Json::Str(name)) if !name.is_empty() => vec![name.clone()],
        Some(Json::Array(items)) => items
            .iter()
            .filter_map(Json::as_str)
            .filter(|name| !name.is_empty())
            .map(str::to_owned)
            .collect(),
        _ => Vec::new(),
    }
}

/// Where the rule's source is named: the streams and stream categories the
/// block lists. The stream aliases are resolved per tenant as deploy resolves
/// them, which extraction cannot do without a tenant.
fn source_note(block: &Json) -> Option<String> {
    let streams = list(block.get("streams"));
    let categories = list(block.get("stream_categories"));
    let mut parts = Vec::new();
    if !streams.is_empty() {
        parts.push(format!(
            "stream aliases {} (resolved per tenant)",
            streams.join(", ")
        ));
    }
    if !categories.is_empty() {
        parts.push(format!("stream categories {}", categories.join(", ")));
    }
    (!parts.is_empty()).then(|| format!("the definition searches {}", parts.join(" and ")))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backtest::alert_model::Dedup;

    const MINUTE: Duration = Duration::from_mins(1);
    const HOUR: Duration = Duration::from_hours(1);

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

    /// A filter with a `schedule` object given as JSON text.
    fn filter(schedule: &str) -> Extracted {
        ok(&format!(r#"{{"query":"x","schedule":{schedule}}}"#))
    }

    fn interval(extracted: &Extracted) -> (Duration, Duration) {
        match &extracted.schedule {
            Schedule::Interval {
                every,
                lookback,
                delay,
                clock,
                active,
                mask,
            } => {
                assert_eq!(
                    (*delay, *clock, *active, mask.as_ref()),
                    (Duration::ZERO, Clock::Event, None, None)
                );
                (*every, *lookback)
            }
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn no_schedule_is_every_five_minutes_over_five_minutes() {
        let extracted = ok(r#"{"query":"x"}"#);
        assert_eq!(interval(&extracted), (5 * MINUTE, 5 * MINUTE));
    }

    #[test]
    fn a_schedule_object_without_keys_is_the_same() {
        assert_eq!(interval(&filter("{}")), (5 * MINUTE, 5 * MINUTE));
    }

    #[test]
    fn the_window_defaults_to_the_interval() {
        assert_eq!(
            interval(&filter(r#"{"every":"20m"}"#)),
            (20 * MINUTE, 20 * MINUTE)
        );
    }

    #[test]
    fn the_interval_defaults_to_five_minutes_beside_a_window() {
        assert_eq!(interval(&filter(r#"{"window":"1h"}"#)), (5 * MINUTE, HOUR));
    }

    #[test]
    fn a_window_equal_to_the_interval_tumbles() {
        let extracted = filter(r#"{"every":"10m","window":"10m"}"#);
        assert_eq!(interval(&extracted), (10 * MINUTE, 10 * MINUTE));
        assert_eq!(extracted.model.dedup, Dedup::None);
    }

    #[test]
    fn a_window_one_hop_longer_than_the_interval_hops() {
        // 20m over 10m is two hops: each message is read by two runs and each
        // run raises its own event (no deduplication across runs).
        let extracted = filter(r#"{"every":"10m","window":"20m"}"#);
        let (every, lookback) = interval(&extracted);
        assert_eq!((every, lookback), (10 * MINUTE, 20 * MINUTE));
        assert_eq!(lookback.as_secs() / every.as_secs(), 2);
        assert_eq!(extracted.model.dedup, Dedup::None);
        assert_eq!(extracted.model.unit, Unit::PerResult);
    }

    #[test]
    fn a_window_shorter_than_the_interval_is_a_gap_not_an_error() {
        let extracted = filter(r#"{"every":"10m","window":"9m"}"#);
        assert_eq!(interval(&extracted), (10 * MINUTE, 9 * MINUTE));
    }

    #[test]
    fn a_cron_schedule_has_its_window_as_the_lookback_and_its_zone() {
        let extracted =
            filter(r#"{"cron":"0 0 9 ? * MON-FRI","timezone":"Europe/Paris","window":"24h"}"#);
        assert_eq!(
            extracted.schedule,
            Schedule::Cron {
                expression: "0 0 9 ? * MON-FRI".to_owned(),
                zone: "Europe/Paris".to_owned(),
                lookback: 24 * HOUR,
                delay: Duration::ZERO,
                clock: Clock::Event,
            }
        );
    }

    #[test]
    fn a_cron_schedule_without_a_timezone_is_in_utc() {
        let extracted = filter(r#"{"cron":"0 */5 * * * ?","window":"5m"}"#);
        match extracted.schedule {
            Schedule::Cron { zone, .. } => assert_eq!(zone, "UTC"),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_cron_schedule_without_a_window_is_unsupported() {
        assert_eq!(
            kind(run(r#"{"query":"x","schedule":{"cron":"0 */5 * * * ?"}}"#)),
            "schedule.window is required with schedule.cron"
        );
    }

    #[test]
    fn the_cron_is_taken_over_an_every_the_block_also_sets() {
        let extracted = filter(r#"{"cron":"0 0 * * * ?","every":"1m","window":"1h"}"#);
        assert!(matches!(extracted.schedule, Schedule::Cron { .. }));
        assert_eq!(extracted.schedule.every(), None);
        assert_eq!(extracted.schedule.lookback(), HOUR);
    }

    #[test]
    fn an_every_or_window_that_is_not_a_duration_is_unsupported() {
        assert_eq!(
            kind(run(r#"{"query":"x","schedule":{"every":"often"}}"#)),
            "schedule.every \"often\" is not a duration (5m, 1h)"
        );
        assert_eq!(
            kind(run(r#"{"query":"x","schedule":{"window":"0m"}}"#)),
            "schedule.window \"0m\" is not a duration (5m, 1h)"
        );
        assert_eq!(
            kind(run(r#"{"query":"x","schedule":{"every":"0s"}}"#)),
            "schedule.every \"0s\" is not a duration (5m, 1h)"
        );
    }

    #[test]
    fn a_filter_is_one_event_per_message_capped_at_100_by_default() {
        let model = ok(r#"{"query":"x"}"#).model;
        assert_eq!(model.unit, Unit::PerResult);
        assert_eq!(
            model.cap,
            Some(Cap {
                n: 100,
                past: Past::Drop
            })
        );
        assert!(model.group_by.is_empty());
        assert_eq!(model.trigger, None);
    }

    #[test]
    fn the_event_limit_is_the_cap_at_each_edge_of_its_range() {
        for limit in [1_u32, 2, 999, 1000] {
            let cap = ok(&format!(r#"{{"query":"x","event_limit":{limit}}}"#))
                .model
                .cap;
            assert_eq!(
                cap,
                Some(Cap {
                    n: limit,
                    past: Past::Drop
                }),
                "{limit}"
            );
        }
    }

    #[test]
    fn an_event_limit_out_of_range_is_taken_as_written_for_validate_to_report() {
        for limit in [0_u32, 1001, 5000] {
            let cap = ok(&format!(r#"{{"query":"x","event_limit":{limit}}}"#))
                .model
                .cap;
            assert_eq!(cap.map(|cap| cap.n), Some(limit), "{limit}");
        }
    }

    #[test]
    fn a_null_event_limit_is_the_default() {
        let cap = ok(r#"{"query":"x","event_limit":null}"#).model.cap;
        assert_eq!(cap.map(|cap| cap.n), Some(100));
    }

    #[test]
    fn an_event_limit_that_is_negative_or_not_a_number_is_unsupported() {
        assert_eq!(
            kind(run(r#"{"query":"x","event_limit":-1}"#)),
            "event_limit -1 is not a whole number of events"
        );
        assert_eq!(
            kind(run(r#"{"query":"x","event_limit":"many"}"#)),
            "event_limit \"many\" is not a whole number of events"
        );
    }

    #[test]
    fn an_aggregation_with_a_group_by_is_one_event_per_bucket_and_has_no_cap() {
        let model = ok(
            r#"{"query":"x","event_limit":7,"aggregation":{"group_by":["user","host"],"condition":"count() > 5"}}"#,
        )
        .model;
        assert_eq!(model.unit, Unit::PerGroup);
        assert_eq!(model.group_by, ["user", "host"]);
        // `event_limit` is for filters only.
        assert_eq!(model.cap, None);
    }

    #[test]
    fn a_group_by_given_as_one_string_is_one_column() {
        let model =
            ok(r#"{"query":"x","aggregation":{"group_by":"user","condition":"count() > 5"}}"#)
                .model;
        assert_eq!(model.unit, Unit::PerGroup);
        assert_eq!(model.group_by, ["user"]);
    }

    #[test]
    fn an_aggregation_without_a_group_by_is_one_event_a_run() {
        for aggregation in [
            r#"{"condition":"count() > 5"}"#,
            r#"{"group_by":[],"condition":"count() > 5"}"#,
            r#"{"group_by":null,"condition":"count() > 5"}"#,
        ] {
            let model = ok(&format!(r#"{{"query":"x","aggregation":{aggregation}}}"#)).model;
            assert_eq!(model.unit, Unit::PerRun, "{aggregation}");
            assert!(model.group_by.is_empty(), "{aggregation}");
            assert_eq!(model.cap, None, "{aggregation}");
        }
    }

    #[test]
    fn an_alert_definition_counts_whether_alert_is_true_or_unset() {
        assert_eq!(ok(r#"{"query":"x"}"#).not_counted, None);
        assert_eq!(ok(r#"{"query":"x","alert":true}"#).not_counted, None);
        assert_eq!(ok(r#"{"query":"x","alert":null}"#).not_counted, None);
    }

    #[test]
    fn a_definition_with_alert_false_is_reported_beside_the_budget() {
        let extracted = ok(r#"{"query":"x","alert":false}"#);
        assert_eq!(
            extracted.not_counted.as_deref(),
            Some(
                "alert is false: the definition's events are not alerts, so they are reported \
                 beside the budget"
            )
        );
        // Its schedule and model are still extracted, so the events are measured.
        assert_eq!(extracted.model.unit, Unit::PerResult);
    }

    #[test]
    fn the_streams_stay_aliases_in_the_source_note() {
        let note = ok(r#"{"query":"x","streams":["firewall","dns"]}"#).source_note;
        assert_eq!(
            note.as_deref(),
            Some("the definition searches stream aliases firewall, dns (resolved per tenant)")
        );
        let note = ok(r#"{"query":"x","streams":"firewall"}"#).source_note;
        assert_eq!(
            note.as_deref(),
            Some("the definition searches stream aliases firewall (resolved per tenant)")
        );
    }

    #[test]
    fn stream_categories_are_named_too() {
        let note = ok(r#"{"query":"x","stream_categories":["network"]}"#).source_note;
        assert_eq!(
            note.as_deref(),
            Some("the definition searches stream categories network")
        );
        let note = ok(r#"{"query":"x","streams":["a"],"stream_categories":["b","c"]}"#).source_note;
        assert_eq!(
            note.as_deref(),
            Some(
                "the definition searches stream aliases a (resolved per tenant) and stream \
                 categories b, c"
            )
        );
    }

    #[test]
    fn no_streams_is_no_note_and_nothing_else_is_extracted() {
        for block in [
            r#"{"query":"x"}"#,
            r#"{"query":"x","streams":[],"stream_categories":null}"#,
        ] {
            let extracted = ok(block);
            assert_eq!(extracted.source_note, None, "{block}");
            assert_eq!(extracted.retention, None);
            assert!(extracted.unverified.is_empty());
            assert_eq!(extracted.append_search, None);
            assert_eq!(extracted.model.guardrail, None);
            assert_eq!(extracted.model.suppression, None);
        }
    }
}
