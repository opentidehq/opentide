//! Elastic Security: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms; RFC 0023 A.4).
//!
//! Kibana runs the rule every `scheduling.interval` (default `5m`) over
//! `interval + scheduling.lookback` (default `1m`), which is what deploy sends
//! as `from: now-<window>`, on `@timestamp` or the `overrides.timestamp` field.
//! A run raises at most `scheduling.max_alerts` alerts (default 100, sent as
//! `max_signals`). Documents are deduplicated across overlapping runs; an
//! ES|QL result without `_id` is not. `suppression` groups, and with a
//! duration suppresses across runs. A `building_block` rule is not counted. A
//! `machine_learning` rule is `unsupported` ([`super::unsupported`]).
//!
//! The backtest itself is Kibana's rule preview, which replays the schedule and
//! the alert model with its own state: what this module reduces them to is
//! what `--plan` prints and the result's schedule summary reports.

use std::time::Duration;

use opentide_core::duration::{DurationError, elastic_seconds};
use opentide_lower::alert::{
    Alert, Cap as Most, Count, Dedup as Same, Schedule as Timing, Setting, Stops,
    Suppression as Quiet, Unit as Of, When,
};
use opentide_lower::form::From;
use opentide_lower::words::{Edges, MissingKey, PastCap, TriggerOp};

use super::{Extracted, Read, Unsupported};
use crate::Json;
use crate::backtest::level::Level;
use crate::backtest::schedule::Clock;
#[cfg(test)]
use crate::backtest::{
    alert_model::{Cap, Comparator, Dedup, Past, Suppression, Trigger, Unit},
    schedule::Schedule,
};

/// How often a rule runs when the block says nothing (`ElasticScheduling`).
const DEFAULT_INTERVAL: &str = "5m";
/// The extra lookback when the block says nothing.
const DEFAULT_LOOKBACK: &str = "1m";
/// Alerts a run raises at most, when the block says nothing.
pub const DEFAULT_MAX_ALERTS: u32 = 100;

/// The schedule and alert model of `block`, an Elastic rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (its `index` names the source of a rule that sets none).
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
    let kind = block
        .get("type")
        .and_then(Json::as_str)
        .ok_or_else(|| Unsupported::Kind("type is required".to_owned()))?;
    let mut unverified = Vec::new();

    let scheduling = block.get("scheduling");
    let interval = seconds(scheduling, "interval", DEFAULT_INTERVAL, false)?;
    let lookback = seconds(scheduling, "lookback", DEFAULT_LOOKBACK, true)?;
    // Kibana reads `interval + lookback` back from the run. Each is at most
    // `i64::MAX` seconds, so the sum is exact in a `Duration`.
    let window = match (&interval, lookback) {
        (Setting::Is(interval, From::Default), Setting::Is(lookback, From::Default)) => {
            Setting::default(interval.saturating_add(lookback))
        }
        (interval, lookback) => {
            let of = |setting: &Setting<Duration>| setting.value().copied().unwrap_or_default();
            Setting::rule(of(interval).saturating_add(of(&lookback)))
        }
    };

    let override_clock = block
        .get("overrides")
        .and_then(|overrides| overrides.get("timestamp"))
        .and_then(Json::as_str)
        .filter(|field| !field.is_empty() && *field != "@timestamp");
    let clock = if let Some(field) = override_clock {
        unverified.push(format!(
            "the timestamp override {field:?} is taken as an ingestion clock"
        ));
        Clock::Ingest
    } else {
        Clock::Event
    };
    // Kibana's range filter is `lte`: a run reads its end instant too (spec 1.11).
    let mut timing = Timing::new(When::Every(interval), Some(window));
    timing.edges = Some(Edges::Closed);

    // A tenant whose `setup.suppression` is `false` deploys no
    // `alert_suppression` (`elastic::Setup::from_tenant`).
    let suppression_on = !matches!(tenant_setup.get("suppression"), Some(Json::Bool(false)));
    let mut level = Level::new(Alert::new(timing, Of::Row), clock);
    alert_level(
        block,
        kind,
        scheduling,
        suppression_on,
        &mut level,
        &mut unverified,
    )?;
    // Only a `building_block` rule is `not_counted`. The building-block alerts of
    // an EQL sequence are a per-alert exclusion the simulator makes.
    let building_block = block
        .get("building_block")
        .and_then(Json::as_bool)
        .unwrap_or(false);

    let scope = scope(block, kind);
    // An ES|QL rule names its sources in its `FROM`; any other falls back on the
    // tenant's `index` list when the block names none (and no data view).
    let default = scope.is_empty() && kind != "esql";
    Ok(Read {
        extracted: Extracted {
        schedule: level.schedule(),
        model: level.model(),
        retention: None,
        source_note: source_note(block, kind, tenant_setup),
        unverified,
        not_counted: building_block.then(|| {
            "a building_block rule's alerts are hidden from the default Alerts view, so a budget \
             does not count them"
                .to_owned()
        }),
        append_search: None,
        scope,
        reads_tenant_default: default,
        },
        level,
    })
}

/// The marker a rule on a data view has in its [`Extracted::scope`]: deploy
/// sends the view's id, and its indices are Kibana's. The native preview, which
/// runs the rule as deployed, ignores it. A replay resolves it before any
/// search (`Backtester::scope`, Elastic's `resolve_scope`: the one place that
/// reads it, beside the guard in `indices()` that refuses an unresolved one):
/// the view's title, or the rule is `unsupported`. `#` is not valid in an index
/// name, so the marker is no pattern.
pub const DATA_VIEW_SCOPE_PREFIX: &str = "#data_view:";

/// The sources the block names, as deploy sends them: none for an ES|QL rule
/// (its query names its sources); the data view (as [`DATA_VIEW_SCOPE_PREFIX`]
/// and its id) when the block names one, which deploy prefers to `index`; else
/// the block's `index` patterns, none when it names none (the tenant's
/// applies).
fn scope(block: &Json, kind: &str) -> Vec<String> {
    if kind == "esql" {
        return Vec::new();
    }
    if let Some(view) = block
        .get("data_view_id")
        .and_then(Json::as_str)
        .filter(|view| !view.is_empty())
    {
        return vec![format!("{DATA_VIEW_SCOPE_PREFIX}{view}")];
    }
    // As deploy reads it: a list of strings.
    block
        .get("index")
        .and_then(Json::as_array)
        .map(|items| {
            items
                .iter()
                .filter_map(Json::as_str)
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default()
}

/// A `scheduling` duration, or its default, in seconds as a `Duration`.
fn seconds(
    scheduling: Option<&Json>,
    key: &str,
    default: &str,
    allow_zero: bool,
) -> Result<Setting<Duration>, Unsupported> {
    let path = format!("scheduling.{key}");
    let Some(written) = scheduling
        .and_then(|scheduling| scheduling.get(key))
        .filter(|value| !value.is_null())
    else {
        return duration(&path, default, allow_zero).map(Setting::default);
    };
    let text = written
        .as_str()
        .ok_or_else(|| Unsupported::Kind(format!("{path} is not a duration")))?;
    duration(&path, text, allow_zero).map(Setting::rule)
}

/// `text`, `path`'s value, as an Elastic duration.
fn duration(path: &str, text: &str, allow_zero: bool) -> Result<Duration, Unsupported> {
    match elastic_seconds(text, allow_zero) {
        Ok(seconds) => u64::try_from(seconds)
            .map(Duration::from_secs)
            .map_err(|_| Unsupported::Kind(format!("{path} {text:?} is too long"))),
        Err(DurationError::Format) => Err(Unsupported::Kind(format!(
            "{path} {text:?} is not an Elastic duration (5m, 1h, PT30M)"
        ))),
        Err(DurationError::NotPositive) => Err(Unsupported::Kind(format!(
            "{path} {text:?} must be positive"
        ))),
        Err(DurationError::TooLong) => {
            Err(Unsupported::Kind(format!("{path} {text:?} is too long")))
        }
    }
}

/// How a run's results become alerts.
fn alert_level(
    block: &Json,
    kind: &str,
    scheduling: Option<&Json>,
    suppression_on: bool,
    level: &mut Level,
    unverified: &mut Vec<String>,
) -> Result<(), Unsupported> {
    level.alert.cap = Some(Most {
        n: max_alerts(scheduling)?,
        past: PastCap::Drop,
    });

    if kind == "threshold" {
        threshold(block, level, unverified)?;
    } else {
        // A document raises one alert however many runs read it, where it has
        // an `_id` to be known by.
        let known = kind != "esql"
            || block
                .get("query")
                .and_then(Json::as_str)
                .is_some_and(opentide_esql::requests_document_id);
        level.alert.dedup = known.then_some(Same::Events);
    }

    if suppression_on {
        suppression(block, kind, &mut level.alert, unverified)?;
    }
    Ok(())
}

/// `scheduling.max_alerts`, or the default of 100.
fn max_alerts(scheduling: Option<&Json>) -> Result<Setting<u32>, Unsupported> {
    let Some(value) = scheduling
        .and_then(|scheduling| scheduling.get("max_alerts"))
        .filter(|value| !value.is_null())
    else {
        return Ok(Setting::default(DEFAULT_MAX_ALERTS));
    };
    value
        .as_i64()
        .and_then(|max| u32::try_from(max).ok())
        .filter(|max| *max > 0)
        .map(Setting::rule)
        .ok_or_else(|| {
            Unsupported::Kind(format!(
                "scheduling.max_alerts {} is not a positive number",
                value.to_compact()
            ))
        })
}

/// A threshold rule: per group of `threshold.field` (or per run when it names
/// none), when the count reaches `threshold.value`.
fn threshold(
    block: &Json,
    level: &mut Level,
    unverified: &mut Vec<String>,
) -> Result<(), Unsupported> {
    let threshold = block
        .get("threshold")
        .filter(|threshold| !threshold.is_null())
        .ok_or_else(|| {
            Unsupported::Kind("threshold is required for a threshold rule".to_owned())
        })?;
    let value = threshold
        .get("value")
        .and_then(Json::as_i64)
        .and_then(|value| u64::try_from(value).ok())
        .ok_or_else(|| {
            Unsupported::Kind("threshold.value is required and is not below zero".to_owned())
        })?;
    level.alert.trigger = Some((TriggerOp::Ge, Setting::rule(Count(value))));
    let fields = names(threshold.get("field"), "threshold.field")?;
    // One alert for the run, unless the rule groups.
    level.alert.unit = if fields.is_empty() {
        Of::Run
    } else {
        Of::Group(fields)
    };
    if threshold
        .get("cardinality")
        .is_some_and(|cardinality| !cardinality.is_null())
    {
        level
            .missing
            .push("threshold.cardinality, the distinct values a group has to have".to_owned());
        unverified.push(
            "threshold.cardinality is not modelled: a group is taken to meet the threshold on its \
             count alone"
                .to_owned(),
        );
    }
    level
        .missing
        .push("how a threshold rule's group repeats when its runs overlap".to_owned());
    unverified.push(
        "how a threshold rule's group repeats across overlapping runs is Elastic's own and is not \
         modelled"
            .to_owned(),
    );
    Ok(())
}

/// `suppression`: alerts per group of `group_by`, and with a `duration` none
/// for it after an alert, across runs.
fn suppression(
    block: &Json,
    kind: &str,
    alert: &mut Alert,
    unverified: &mut Vec<String>,
) -> Result<(), Unsupported> {
    let Some(suppression) = block
        .get("suppression")
        .filter(|suppression| !suppression.is_null())
    else {
        return Ok(());
    };
    // A threshold rule suppresses per group of its own `threshold.field` and
    // takes only a `duration`: deploy sends no `group_by` for it.
    let threshold = kind == "threshold";
    let group_by = if threshold {
        match &alert.unit {
            Of::Group(by) => by.clone(),
            Of::Run | Of::Row | Of::Event => Vec::new(),
        }
    } else {
        names(suppression.get("group_by"), "suppression.group_by")?
    };
    if group_by.is_empty() && !threshold {
        return Ok(());
    }
    let duration = match suppression
        .get("duration")
        .filter(|duration| !duration.is_null())
    {
        None => None,
        Some(text) => Some(duration(
            "suppression.duration",
            text.as_str().ok_or_else(|| {
                Unsupported::Kind("suppression.duration is not a duration".to_owned())
            })?,
            false,
        )?),
    };
    // One alert a group within a run, whether or not it lasts across runs.
    // `missing_fields_strategy` is not sent for a threshold rule.
    let do_not_suppress = kind != "threshold"
        && suppression
            .get("missing_fields_strategy")
            .and_then(Json::as_str)
            == Some("doNotSuppress");
    if !threshold {
        alert.unit = Of::Group(group_by.clone());
    }
    if let Some(duration) = duration {
        alert.suppression = Some(Quiet {
            lasts: Setting::rule(duration),
            by: group_by,
            missing_key: Ok(if do_not_suppress {
                MissingKey::Alone
            } else {
                MissingKey::Same
            }),
            stops: Stops::Alert,
        });
    }
    if do_not_suppress {
        unverified.push(
            "suppression.missing_fields_strategy is doNotSuppress: documents missing a group \
             field raise an alert each, which is not modelled; they are taken as one group"
                .to_owned(),
        );
    }
    Ok(())
}

/// A list of names at `path`; none when the key is absent or null.
fn names(value: Option<&Json>, path: &str) -> Result<Vec<String>, Unsupported> {
    let Some(value) = value.filter(|value| !value.is_null()) else {
        return Ok(Vec::new());
    };
    let bad = || Unsupported::Kind(format!("{path} is not a list of field names"));
    value
        .as_array()
        .ok_or_else(bad)?
        .iter()
        .map(|item| item.as_str().map(str::to_owned).ok_or_else(bad))
        .collect()
}

/// Where the rule reads, as deploy sends it: its data view, else its index
/// patterns, else the tenant's.
fn source_note(block: &Json, kind: &str, tenant_setup: &Json) -> Option<String> {
    if kind == "esql" {
        return None;
    }
    if let Some(view) = block
        .get("data_view_id")
        .and_then(Json::as_str)
        .filter(|view| !view.is_empty())
    {
        return Some(format!("the rule reads the data view {view}"));
    }
    if let Some(indices) = block.get("index").and_then(Json::as_array) {
        let names: Vec<&str> = indices.iter().filter_map(Json::as_str).collect();
        if !names.is_empty() {
            return Some(format!("the rule reads {}", names.join(", ")));
        }
    }
    // As deploy reads it: a list of strings.
    let indices = tenant_setup.get("index")?.as_array()?;
    let names: Vec<&str> = indices.iter().filter_map(Json::as_str).collect();
    (!names.is_empty()).then(|| format!("the rule reads the tenant's index {}", names.join(", ")))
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

    fn run(block: &str) -> Result<Extracted, Unsupported> {
        extract(&Json::parse(block).unwrap(), &Json::Null)
    }

    fn kind(result: Result<Extracted, Unsupported>) -> String {
        match result {
            Err(Unsupported::Kind(text)) => text,
            other => panic!("expected Unsupported::Kind, got {other:?}"),
        }
    }

    fn query(rule: &str) -> String {
        format!(r#"{{"type":"{rule}","query":"event.code:4625"}}"#)
    }

    fn with(rule: &str, extra: &str) -> String {
        format!(r#"{{"type":"{rule}","query":"event.code:4625",{extra}}}"#)
    }

    // ---- the schedule

    /// The defaults of `ElasticScheduling`: every 5 minutes over 5 + 1.
    #[test]
    fn a_rule_without_scheduling_runs_every_5m_over_6m() {
        assert_eq!(
            run(&query("query")).unwrap().schedule,
            Schedule::interval(5 * MINUTE, 6 * MINUTE, Duration::ZERO, Clock::Event)
                .with_end_inclusive()
        );
    }

    /// Kibana's range filter is `lte` (spec 1.11): a run reads its end instant,
    /// so an event at exactly a run's time is that run's, and the replay
    /// agrees with the native preview on the one that matters, the last run of a
    /// UTC day.
    #[test]
    fn a_run_reads_its_end_instant_and_the_replay_assigns_an_event_on_it_to_that_run() {
        use crate::backtest::{Observation, Window, simulate::simulate};
        let got = run(&query("query")).unwrap();
        let window = Window::new(
            "2026-12-09T00:00:00Z".parse().unwrap(),
            "2026-12-11T00:00:00Z".parse().unwrap(),
        )
        .unwrap();
        let runs: Vec<_> = got
            .schedule
            .runs(&window, Duration::ZERO)
            .unwrap()
            .collect();
        let last_of_day = runs
            .iter()
            .find(|run| run.t == "2026-12-09T23:55:00Z".parse::<jiff::Timestamp>().unwrap())
            .unwrap();
        // `[23:49:00, 23:55:00]` at a millisecond resolution.
        assert_eq!(
            last_of_day.read_from,
            "2026-12-09T23:49:00Z".parse().unwrap()
        );
        assert_eq!(
            last_of_day.read_to,
            "2026-12-09T23:55:00.001Z".parse().unwrap()
        );
        // One event exactly on that run's time, one a millisecond after.
        let mut on = Observation::new("2026-12-09T23:55:00Z".parse().unwrap());
        on.id = Some("on".into());
        let mut after = Observation::new("2026-12-09T23:55:00.001Z".parse().unwrap());
        after.id = Some("after".into());
        let simulated = simulate(&got.model, &runs, &[on, after], &window).unwrap();
        // The first is raised by run 23:55 on the 9th, as Kibana raises it; the
        // second by the 10th's first run, the 00:00 one.
        assert_eq!(simulated.daily.as_slice(), [1, 1]);
    }

    #[test]
    fn the_lookback_is_the_interval_plus_the_additional_lookback() {
        let got = run(&with(
            "query",
            r#""scheduling":{"interval":"1h","lookback":"10m"}"#,
        ))
        .unwrap();
        assert_eq!(
            got.schedule,
            Schedule::interval(HOUR, 70 * MINUTE, Duration::ZERO, Clock::Event)
                .with_end_inclusive()
        );
    }

    /// A key left out of `scheduling` is its own default, not the other's.
    #[test]
    fn each_scheduling_key_defaults_on_its_own() {
        let got = run(&with("query", r#""scheduling":{"interval":"10m"}"#)).unwrap();
        assert_eq!(got.schedule.every(), Some(10 * MINUTE));
        assert_eq!(got.schedule.lookback(), 11 * MINUTE);
        let got = run(&with("query", r#""scheduling":{"lookback":"4m"}"#)).unwrap();
        assert_eq!(got.schedule.every(), Some(5 * MINUTE));
        assert_eq!(got.schedule.lookback(), 9 * MINUTE);
        let got = run(&with(
            "query",
            r#""scheduling":{"interval":null,"lookback":null}"#,
        ))
        .unwrap();
        assert_eq!(got.schedule.every(), Some(5 * MINUTE));
        assert_eq!(got.schedule.lookback(), 6 * MINUTE);
        // A zero additional lookback reads just the interval.
        let got = run(&with("query", r#""scheduling":{"lookback":"0m"}"#)).unwrap();
        assert_eq!(got.schedule.lookback(), 5 * MINUTE);
    }

    #[test]
    fn durations_read_as_deploy_reads_them() {
        let every = |interval: &str| {
            run(&with(
                "query",
                &format!(r#""scheduling":{{"interval":"{interval}"}}"#),
            ))
            .unwrap()
            .schedule
            .every()
            .unwrap()
        };
        assert_eq!(every("30s"), Duration::from_secs(30));
        assert_eq!(every("1h10m"), 70 * MINUTE);
        assert_eq!(every("PT30M"), 30 * MINUTE);
        assert_eq!(every("P1D"), DAY);
        assert_eq!(every("2d"), 2 * DAY);
    }

    #[test]
    fn an_unreadable_duration_is_unsupported_naming_the_field() {
        let bad = |scheduling: &str| {
            kind(run(&with(
                "query",
                &format!(r#""scheduling":{scheduling}"#),
            )))
        };
        assert_eq!(
            bad(r#"{"interval":"often"}"#),
            "scheduling.interval \"often\" is not an Elastic duration (5m, 1h, PT30M)"
        );
        assert_eq!(
            bad(r#"{"lookback":"1w"}"#),
            "scheduling.lookback \"1w\" is not an Elastic duration (5m, 1h, PT30M)"
        );
        assert_eq!(
            bad(r#"{"interval":"0m"}"#),
            "scheduling.interval \"0m\" must be positive"
        );
        assert_eq!(
            bad(r#"{"interval":"9223372036854775808s"}"#),
            "scheduling.interval \"9223372036854775808s\" is too long"
        );
        assert_eq!(
            bad(r#"{"interval":5}"#),
            "scheduling.interval is not a duration"
        );
        // Each at its bound, i64::MAX seconds: the window is their exact sum.
        let got = run(&with(
            "query",
            r#""scheduling":{"interval":"9223372036854775807s","lookback":"9223372036854775807s"}"#,
        ))
        .unwrap();
        assert_eq!(
            got.schedule.every(),
            Some(Duration::from_secs(i64::MAX as u64))
        );
        assert_eq!(
            got.schedule.lookback(),
            Duration::from_secs(i64::MAX as u64 * 2)
        );
    }

    /// The `lookback` a rule overrides to a clock other than `@timestamp`.
    #[test]
    fn a_timestamp_override_is_the_ingest_clock_and_said() {
        let got = run(&with(
            "query",
            r#""overrides":{"timestamp":"event.ingested"}"#,
        ))
        .unwrap();
        assert_eq!(got.schedule.clock(), Clock::Ingest);
        assert_eq!(
            got.unverified,
            ["the timestamp override \"event.ingested\" is taken as an ingestion clock"]
        );
        // `@timestamp` itself, an empty override and no override are the event clock.
        for overrides in [
            r#""overrides":{"timestamp":"@timestamp"}"#,
            r#""overrides":{"timestamp":""}"#,
            r#""overrides":{"name":"x"}"#,
            r#""overrides":null"#,
        ] {
            let got = run(&with("query", overrides)).unwrap();
            assert_eq!(got.schedule.clock(), Clock::Event, "{overrides}");
            assert_eq!(got.unverified, Vec::<String>::new(), "{overrides}");
        }
    }

    // ---- the cap

    #[test]
    fn a_run_is_capped_at_max_alerts_defaulting_to_100() {
        let cap = |scheduling: &str| {
            run(&with("query", &format!(r#""scheduling":{scheduling}"#)))
                .unwrap()
                .model
                .cap
        };
        assert_eq!(
            run(&query("query")).unwrap().model.cap,
            Some(Cap {
                n: 100,
                past: Past::Drop
            })
        );
        assert_eq!(
            cap(r#"{"max_alerts":250}"#),
            Some(Cap {
                n: 250,
                past: Past::Drop
            })
        );
        assert_eq!(cap(r#"{"max_alerts":1}"#).unwrap().n, 1);
        assert_eq!(cap(r#"{"max_alerts":null}"#).unwrap().n, 100);
        assert_eq!(cap(r#"{"interval":"1h"}"#).unwrap().n, 100);
        assert_eq!(cap(r#"{"max_alerts":4294967295}"#).unwrap().n, u32::MAX);
    }

    #[test]
    fn a_max_alerts_that_is_not_a_positive_count_is_unsupported() {
        for bad in ["0", "-1", "4294967296", r#""many""#, "1.5"] {
            assert_eq!(
                kind(run(&with(
                    "query",
                    &format!(r#""scheduling":{{"max_alerts":{bad}}}"#)
                ))),
                format!("scheduling.max_alerts {bad} is not a positive number"),
                "{bad}"
            );
        }
    }

    // ---- the unit and the dedup

    #[test]
    fn a_document_is_deduplicated_across_overlapping_runs() {
        for rule in ["query", "eql", "new_terms", "threat_match"] {
            let got = run(&query(rule)).unwrap().model;
            assert_eq!(got.unit, Unit::PerResult, "{rule}");
            assert_eq!(got.dedup, Dedup::ByDocument, "{rule}");
            assert_eq!(got.trigger, None, "{rule}");
        }
    }

    /// ES|QL keeps a document's identity only where the query asks for `_id`.
    #[test]
    fn an_esql_result_is_deduplicated_only_with_its_id() {
        let dedup = |esql: &str| {
            let block = format!(
                r#"{{"type":"esql","query":{}}}"#,
                Json::Str(esql.into()).to_compact()
            );
            run(&block).unwrap().model.dedup
        };
        assert_eq!(
            dedup("FROM logs-* METADATA _id, _version, _index | WHERE a == 1"),
            Dedup::ByDocument
        );
        assert_eq!(
            dedup("from logs-* metadata _id | where a == 1"),
            Dedup::ByDocument
        );
        assert_eq!(
            dedup("FROM logs-*\n  METADATA _version,\n  _id\n| LIMIT 5"),
            Dedup::ByDocument
        );
        assert_eq!(dedup("FROM logs-* METADATA   _id"), Dedup::ByDocument);
        assert_eq!(dedup("FROM logs-* | WHERE a == 1"), Dedup::None);
        assert_eq!(
            dedup("FROM logs-* | STATS c = COUNT(*) BY host"),
            Dedup::None
        );
        assert_eq!(
            dedup("FROM logs-* METADATA _version, _index | WHERE a == 1"),
            Dedup::None
        );
        // `_id` after the clause is not in it.
        assert_eq!(dedup("FROM logs-* METADATA _index | KEEP _id"), Dedup::None);
        // Another field that holds `_id` in its name is not `_id`.
        assert_eq!(dedup("FROM logs-* METADATA _idx, my_id"), Dedup::None);
        // `metadata` inside a word is not the clause.
        assert_eq!(
            dedup("FROM logs-* | WHERE x == \"metadata_id\""),
            Dedup::None
        );
        assert_eq!(dedup("FROM metadata_logs | KEEP _id"), Dedup::None);
        // A word character on one side of `metadata` only is enough.
        assert_eq!(dedup("FROM logs-* | KEEP nometadata, _id"), Dedup::None);
        assert_eq!(dedup("FROM logs-* | KEEP metadata_x, _id"), Dedup::None);
        // A comment beside the name, in the clause or before it (#4688).
        for query in [
            "FROM logs-* METADATA /* c */ _id | WHERE a == 1",
            "FROM logs-* METADATA _id/* c */ | WHERE a == 1",
            "FROM logs-* METADATA _version, // the version\n _id | WHERE a == 1",
            "FROM logs-* /* a | b */ METADATA _id | WHERE a == 1",
            "// METADATA\nFROM logs-* METADATA _id",
            "FROM logs-* [METADATA _id]",
        ] {
            assert_eq!(dedup(query), Dedup::ByDocument, "{query}");
        }
        // One that only a comment or a string has is not a clause.
        for query in [
            "FROM logs-* /* METADATA _id */ | WHERE a == 1",
            "// metadata _id\nFROM logs-* | WHERE a == 1",
            "FROM logs-* | WHERE x == \"metadata _id\"",
        ] {
            assert_eq!(dedup(query), Dedup::None, "{query}");
        }
        // A subquery's documents have theirs.
        assert_eq!(
            dedup("FROM a, (FROM b METADATA _id | WHERE x == 1) | WHERE y == 2"),
            Dedup::ByDocument
        );
        // No query: nothing to read it from.
        assert_eq!(run(r#"{"type":"esql"}"#).unwrap().model.dedup, Dedup::None);
        // Multi-byte text around it is read whole.
        assert_eq!(
            dedup("FROM 日本語-* METADATA _id | WHERE n == 'é'"),
            Dedup::ByDocument
        );
        assert_eq!(dedup("FROM 日本語-* | WHERE n == 'metadataé'"), Dedup::None);
    }

    // ---- threshold

    #[test]
    fn a_threshold_rule_alerts_per_group_when_the_count_reaches_the_value() {
        let got = run(&with(
            "threshold",
            r#""threshold":{"field":["host.name","user.name"],"value":5}"#,
        ))
        .unwrap();
        assert_eq!(got.model.unit, Unit::PerGroup);
        assert_eq!(
            got.model.group_by,
            ["host.name".to_owned(), "user.name".to_owned()]
        );
        assert_eq!(
            got.model.trigger,
            Some(Trigger {
                comparator: Comparator::Ge,
                threshold: 5
            })
        );
        assert_eq!(got.model.dedup, Dedup::None);
    }

    #[test]
    fn a_threshold_rule_with_no_field_alerts_per_run() {
        for field in [r#""field":[],"#, ""] {
            let got = run(&with(
                "threshold",
                &format!(r#""threshold":{{{field}"value":1}}"#),
            ))
            .unwrap();
            assert_eq!(got.model.unit, Unit::PerRun, "{field}");
            assert!(got.model.group_by.is_empty(), "{field}");
            assert_eq!(
                got.model.trigger,
                Some(Trigger {
                    comparator: Comparator::Ge,
                    threshold: 1
                })
            );
        }
        // Zero is a value.
        let got = run(&with("threshold", r#""threshold":{"value":0}"#)).unwrap();
        assert_eq!(got.model.trigger.unwrap().threshold, 0);
    }

    #[test]
    fn a_threshold_cardinality_and_repeat_are_said() {
        let plain = run(&with(
            "threshold",
            r#""threshold":{"field":["a"],"value":2}"#,
        ))
        .unwrap();
        assert_eq!(plain.unverified.len(), 1);
        assert!(plain.unverified[0].starts_with("how a threshold rule's group repeats"));
        let got = run(&with(
            "threshold",
            r#""threshold":{"field":["a"],"value":2,"cardinality":{"field":"b","value":3}}"#,
        ))
        .unwrap();
        assert_eq!(got.unverified.len(), 2);
        assert!(got.unverified[0].starts_with("threshold.cardinality is not modelled"));
        let got = run(&with(
            "threshold",
            r#""threshold":{"field":["a"],"value":2,"cardinality":null}"#,
        ))
        .unwrap();
        assert_eq!(got.unverified.len(), 1);
    }

    #[test]
    fn a_threshold_that_cannot_be_read_is_unsupported() {
        assert_eq!(
            kind(run(&query("threshold"))),
            "threshold is required for a threshold rule"
        );
        assert_eq!(
            kind(run(&with("threshold", r#""threshold":{"field":["a"]}"#))),
            "threshold.value is required and is not below zero"
        );
        assert_eq!(
            kind(run(&with("threshold", r#""threshold":{"value":-1}"#))),
            "threshold.value is required and is not below zero"
        );
        assert_eq!(
            kind(run(&with(
                "threshold",
                r#""threshold":{"field":"a","value":1}"#
            ))),
            "threshold.field is not a list of field names"
        );
        assert_eq!(
            kind(run(&with(
                "threshold",
                r#""threshold":{"field":["a",1],"value":1}"#
            ))),
            "threshold.field is not a list of field names"
        );
    }

    // ---- suppression

    #[test]
    fn a_suppression_with_a_duration_is_per_group_and_across_runs() {
        let got = run(&with(
            "query",
            r#""suppression":{"group_by":["host.name"],"duration":"1h","missing_fields_strategy":"suppress"}"#,
        ))
        .unwrap();
        assert_eq!(got.model.unit, Unit::PerGroup);
        assert_eq!(got.model.group_by, ["host.name".to_owned()]);
        assert_eq!(
            got.model.suppression,
            Some(Suppression {
                duration: HOUR,
                group_by: vec!["host.name".into()]
            })
        );
        assert_eq!(got.model.dedup, Dedup::ByDocument);
        assert_eq!(got.model.columns(), ["host.name".to_owned()]);
        assert_eq!(got.unverified, Vec::<String>::new());
    }

    /// Without a duration, an alert per group for each run, none across runs.
    #[test]
    fn a_suppression_without_a_duration_is_per_group_within_a_run() {
        let got = run(&with("query", r#""suppression":{"group_by":["a","b"]}"#)).unwrap();
        assert_eq!(got.model.unit, Unit::PerGroup);
        assert_eq!(got.model.group_by, ["a".to_owned(), "b".to_owned()]);
        assert_eq!(got.model.suppression, None);
    }

    #[test]
    fn a_suppression_that_names_no_group_changes_nothing() {
        for suppression in [
            r#""suppression":{"duration":"1h"}"#,
            r#""suppression":{"group_by":[],"duration":"1h"}"#,
            r#""suppression":{}"#,
            r#""suppression":null"#,
        ] {
            let got = run(&with("query", suppression)).unwrap();
            assert_eq!(got.model.unit, Unit::PerResult, "{suppression}");
            assert_eq!(got.model.suppression, None, "{suppression}");
        }
    }

    /// A threshold rule is per group of its own `threshold.field` and takes
    /// only a `duration` (deploy sends no `group_by` for it): the suppression
    /// is per those groups.
    #[test]
    fn a_threshold_suppression_is_its_duration_over_the_rules_own_groups() {
        let got = run(&with(
            "threshold",
            r#""threshold":{"field":["host.name"],"value":3},"suppression":{"duration":"30m"}"#,
        ))
        .unwrap();
        assert_eq!(got.model.unit, Unit::PerGroup);
        assert_eq!(got.model.group_by, ["host.name".to_owned()]);
        assert_eq!(
            got.model.suppression,
            Some(Suppression {
                duration: 30 * MINUTE,
                group_by: vec!["host.name".into()]
            })
        );
        // No field: the whole run.
        let got = run(&with(
            "threshold",
            r#""threshold":{"value":3},"suppression":{"duration":"30m"}"#,
        ))
        .unwrap();
        assert_eq!(got.model.unit, Unit::PerRun);
        assert_eq!(
            got.model.suppression.unwrap().group_by,
            Vec::<String>::new()
        );
        // No duration: nothing to suppress across runs.
        let got = run(&with(
            "threshold",
            r#""threshold":{"field":["h"],"value":3},"suppression":{}"#,
        ))
        .unwrap();
        assert_eq!(got.model.suppression, None);
        // A `group_by` is not read for a threshold rule, and its strategy is not said.
        let got = run(&with(
            "threshold",
            r#""threshold":{"field":["h"],"value":3},"suppression":{"group_by":["other"],"duration":"5m","missing_fields_strategy":"doNotSuppress"}"#,
        ))
        .unwrap();
        assert_eq!(got.model.group_by, ["h".to_owned()]);
        assert_eq!(got.model.suppression.unwrap().group_by, ["h".to_owned()]);
        assert!(!got.unverified.iter().any(|n| n.starts_with("suppression.")));
    }

    /// Every other rule type groups by `suppression.group_by`.
    #[test]
    fn the_other_rule_types_group_by_the_suppression_group_by() {
        for rule in ["query", "eql", "new_terms", "threat_match"] {
            let got = run(&with(
                rule,
                r#""suppression":{"group_by":["host.name"],"duration":"1h"}"#,
            ))
            .unwrap();
            assert_eq!(got.model.group_by, ["host.name".to_owned()], "{rule}");
            assert_eq!(
                got.model.suppression.unwrap().group_by,
                ["host.name".to_owned()],
                "{rule}"
            );
        }
    }

    /// A tenant with `setup.suppression: false` deploys no `alert_suppression`.
    #[test]
    fn a_tenant_that_turns_suppression_off_models_none() {
        let block = with(
            "query",
            r#""suppression":{"group_by":["host.name"],"duration":"1h","missing_fields_strategy":"doNotSuppress"}"#,
        );
        let with_setup = |setup: &str| {
            extract(&Json::parse(&block).unwrap(), &Json::parse(setup).unwrap()).unwrap()
        };
        let off = with_setup(r#"{"suppression":false}"#);
        assert_eq!(off.model.suppression, None);
        assert_eq!(off.model.unit, Unit::PerResult);
        assert!(off.model.group_by.is_empty());
        assert_eq!(off.unverified, Vec::<String>::new());
        // Anything but `false` leaves it on, as deploy reads it.
        for setup in [
            r#"{"suppression":true}"#,
            "{}",
            r#"{"suppression":"false"}"#,
            r#"{"suppression":null}"#,
        ] {
            let on = with_setup(setup);
            assert_eq!(on.model.suppression.unwrap().duration, HOUR, "{setup}");
            assert_eq!(on.model.unit, Unit::PerGroup, "{setup}");
        }
        // Off for a threshold rule too.
        let threshold = with(
            "threshold",
            r#""threshold":{"field":["h"],"value":3},"suppression":{"duration":"5m"}"#,
        );
        let got = extract(
            &Json::parse(&threshold).unwrap(),
            &Json::parse(r#"{"suppression":false}"#).unwrap(),
        )
        .unwrap();
        assert_eq!(got.model.suppression, None);
        assert_eq!(got.model.unit, Unit::PerGroup);
    }

    #[test]
    fn do_not_suppress_is_said() {
        let got = run(&with(
            "query",
            r#""suppression":{"group_by":["a"],"missing_fields_strategy":"doNotSuppress"}"#,
        ))
        .unwrap();
        assert_eq!(got.unverified.len(), 1);
        assert!(
            got.unverified[0].starts_with("suppression.missing_fields_strategy is doNotSuppress")
        );
        let got = run(&with(
            "query",
            r#""suppression":{"group_by":["a"],"missing_fields_strategy":"suppress"}"#,
        ))
        .unwrap();
        assert_eq!(got.unverified, Vec::<String>::new());
    }

    #[test]
    fn a_suppression_that_cannot_be_read_is_unsupported() {
        let bad = |suppression: &str| {
            kind(run(&with(
                "query",
                &format!(r#""suppression":{suppression}"#),
            )))
        };
        assert_eq!(
            bad(r#"{"group_by":"host"}"#),
            "suppression.group_by is not a list of field names"
        );
        assert_eq!(
            bad(r#"{"group_by":["a"],"duration":"never"}"#),
            "suppression.duration \"never\" is not an Elastic duration (5m, 1h, PT30M)"
        );
        assert_eq!(
            bad(r#"{"group_by":["a"],"duration":"0s"}"#),
            "suppression.duration \"0s\" must be positive"
        );
        assert_eq!(
            bad(r#"{"group_by":["a"],"duration":5}"#),
            "suppression.duration is not a duration"
        );
    }

    // ---- what is not counted or not extracted

    #[test]
    fn a_building_block_rule_is_marked_not_counted() {
        let got = run(&with("query", r#""building_block":true"#)).unwrap();
        assert_eq!(
            got.not_counted.as_deref(),
            Some(
                "a building_block rule's alerts are hidden from the default Alerts view, so a \
                 budget does not count them"
            )
        );
        for flag in ["false", "null"] {
            assert_eq!(
                run(&with("query", &format!(r#""building_block":{flag}"#)))
                    .unwrap()
                    .not_counted,
                None,
                "{flag}"
            );
        }
        assert_eq!(run(&query("query")).unwrap().not_counted, None);
    }

    #[test]
    fn a_block_without_a_type_is_unsupported() {
        assert_eq!(kind(run(r#"{"query":"x"}"#)), "type is required");
        assert_eq!(kind(run(r#"{"type":5}"#)), "type is required");
    }

    #[test]
    fn the_model_has_no_guardrail_correlation_or_retention() {
        let got = run(&query("query")).unwrap();
        assert_eq!(got.model.guardrail, None);
        assert_eq!(got.model.correlation, None);
        assert_eq!(got.retention, None);
        assert_eq!(got.append_search, None);
    }

    // ---- the source

    #[test]
    fn the_source_is_the_index_the_data_view_or_the_tenants() {
        let note = |block: &str, setup: &str| {
            extract(&Json::parse(block).unwrap(), &Json::parse(setup).unwrap())
                .unwrap()
                .source_note
        };
        assert_eq!(
            note(&with("query", r#""index":["logs-*","winlogbeat-*"]"#), "{}").as_deref(),
            Some("the rule reads logs-*, winlogbeat-*")
        );
        // Deploy sends the view and leaves `index` out: the view wins.
        assert_eq!(
            note(&with("query", r#""data_view_id":"dv-1""#), "{}").as_deref(),
            Some("the rule reads the data view dv-1")
        );
        assert_eq!(
            note(
                &with("query", r#""index":["a"],"data_view_id":"dv-1""#),
                r#"{"index":["t"]}"#
            )
            .as_deref(),
            Some("the rule reads the data view dv-1")
        );
        assert_eq!(
            note(&query("query"), r#"{"index":["logs-tenant-*","b-*"]}"#).as_deref(),
            Some("the rule reads the tenant's index logs-tenant-*, b-*")
        );
        // Deploy reads a list: a string is not an index.
        assert_eq!(note(&query("query"), r#"{"index":"logs-tenant-*"}"#), None);
        assert_eq!(note(&query("query"), "{}"), None);
        assert_eq!(note(&query("query"), r#"{"index":[]}"#), None);
        assert_eq!(note(&with("query", r#""index":[]"#), "{}"), None);
        // ES|QL names its source in the query.
        assert_eq!(
            note(&with("esql", r#""index":["logs-*"]"#), r#"{"index":["x"]}"#),
            None
        );
        // The block's index wins over the tenant's.
        assert_eq!(
            note(&with("query", r#""index":["a"]"#), r#"{"index":["t"]}"#).as_deref(),
            Some("the rule reads a")
        );
    }

    fn reads_default(block: &str, setup: &str) -> bool {
        extract(&Json::parse(block).unwrap(), &Json::parse(setup).unwrap())
            .unwrap()
            .reads_tenant_default
    }

    #[test]
    fn a_rule_reads_the_tenants_default_index_exactly_when_it_names_no_source() {
        let setup = r#"{"index":["t"]}"#;
        // Kibana KQL, Lucene and EQL rules with no index read the tenant's.
        assert!(reads_default(&query("query"), setup));
        assert!(reads_default(&query("eql"), setup));
        assert!(reads_default(&with("query", r#""index":[]"#), setup));
        // An index, a data view (which wins over an index) or an ES|QL `FROM`
        // names the source: nothing is the tenant's default.
        assert!(!reads_default(&with("query", r#""index":["a"]"#), setup));
        assert!(!reads_default(
            &with("query", r#""data_view_id":"dv-1""#),
            setup
        ));
        assert!(!reads_default(
            &with("query", r#""index":["a"],"data_view_id":"dv-1""#),
            setup
        ));
        assert!(!reads_default(&query("esql"), setup));
    }

    fn scope_of(block: &str, setup: &str) -> Vec<String> {
        extract(&Json::parse(block).unwrap(), &Json::parse(setup).unwrap())
            .unwrap()
            .scope
    }

    #[test]
    fn the_scope_is_the_index_the_block_names_as_deploy_sends_it() {
        assert_eq!(
            scope_of(&with("query", r#""index":["logs-*","winlogbeat-*"]"#), "{}"),
            ["logs-*", "winlogbeat-*"]
        );
        // The block's own wins over the tenant's.
        assert_eq!(
            scope_of(&with("query", r#""index":["a"]"#), r#"{"index":["t"]}"#),
            ["a"]
        );
        // Multi-byte names are read whole.
        assert_eq!(
            scope_of(&with("query", r#""index":["日本語-*"]"#), "{}"),
            ["日本語-*"]
        );
    }

    #[test]
    fn a_block_that_names_no_index_has_no_scope_and_the_tenants_applies() {
        assert!(scope_of(&query("query"), r#"{"index":["t"]}"#).is_empty());
        assert!(scope_of(&query("query"), "{}").is_empty());
        // Deploy sends no index for an empty list either.
        assert!(scope_of(&with("query", r#""index":[]"#), r#"{"index":["t"]}"#).is_empty());
    }

    #[test]
    fn an_esql_rule_has_no_scope_its_query_names_its_sources() {
        assert!(scope_of(&with("esql", r#""index":["logs-*"]"#), r#"{"index":["x"]}"#).is_empty());
        assert!(scope_of(&with("esql", r#""data_view_id":"dv""#), "{}").is_empty());
    }

    #[test]
    fn a_rule_on_a_data_view_has_the_view_as_its_scope_and_deploy_prefers_it_to_an_index() {
        assert_eq!(DATA_VIEW_SCOPE_PREFIX, "#data_view:");
        assert_eq!(
            scope_of(&with("query", r#""data_view_id":"dv-1""#), "{}"),
            ["#data_view:dv-1"]
        );
        // Deploy sends the view and leaves the index out when a block has both.
        assert_eq!(
            scope_of(
                &with("query", r#""index":["a"],"data_view_id":"dv-1""#),
                "{}"
            ),
            ["#data_view:dv-1"]
        );
        // An empty id is no view, as in deploy.
        assert_eq!(
            scope_of(&with("query", r#""index":["a"],"data_view_id":"""#), "{}"),
            ["a"]
        );
    }

    /// Multi-byte text in the block and the tenant is read whole.
    #[test]
    fn multi_byte_names_are_read_whole() {
        let got = extract(
            &Json::parse(&with(
                "threshold",
                r#""index":["日本語-*"],"threshold":{"field":["ホスト.名"],"value":2},"suppression":{"group_by":["ホスト.名"],"duration":"5m"}"#,
            ))
            .unwrap(),
            &Json::parse(r#"{"index":["é"]}"#).unwrap(),
        )
        .unwrap();
        assert_eq!(got.model.group_by, ["ホスト.名".to_owned()]);
        assert_eq!(got.source_note.as_deref(), Some("the rule reads 日本語-*"));
    }
}
