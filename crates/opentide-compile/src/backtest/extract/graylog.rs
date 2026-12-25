//! Graylog: the schedule and the alert model of a block (`specs/backtest.md`,
//! Schedules and runs and Platforms; RFC 0023 A.9).
//!
//! A definition runs every `schedule.every` (5m when unset) over
//! `schedule.window` (the interval when unset), or at each fire time of
//! `schedule.cron` in `schedule.timezone` (UTC when unset), which needs a
//! `window`. Equal values tumble; a longer window hops, and Graylog raises an
//! event per message per hop, which is `Dedup::None` over overlapping
//! lookbacks (the hops are `window / every`); a window shorter than the
//! interval leaves a gap, and is not an error here.
//!
//! A filter-only definition raises one event per message, at most
//! `event_limit` a run (1 to 1,000, 100 when unset; the rest are dropped). An
//! aggregation raises one event per `group_by` bucket that meets its
//! condition, or one a run without a `group_by`. The condition is the model's
//! trigger, judged on each bucket's own message count (the simulator's
//! per-group unit): only one comparison of `count()` with a whole number is
//! modelled (`count() > 5`); any other condition (another function, `count`
//! of a field, `AND`, `OR`, `NOT`, a fraction) is `unsupported`, because the
//! replay reads messages, not series, and a count that ignored it would be
//! the count of a rule with no condition. Only `alert: true` definitions
//! count: the events of the others are reported beside the budget.
//!
//! The streams a rule names are aliases a tenant resolves (what deploy does):
//! the block's `streams`, else the tenant's `setup.streams`, read by the one
//! function deploy uses ([`default_streams`]). Extraction does not resolve
//! them to ids, so [`Extracted::source_note`] keeps the aliases for the plan,
//! with the hop count (`ceil(window / every)`) when a message is read by more
//! than one run.
//!
//! A cron expression and a time zone are checked with `cron_ok` and
//! `timezone_ok`, as `validate` does, and an `event_limit` outside 1 to 1,000
//! is unsupported (deploy refuses it, and a cap of 0 would drop every event).

use std::time::Duration;

use opentide_core::duration::duration_seconds;
use opentide_lower::alert::{
    Alert, Calendar, Cap as Most, Count, Grammar, Schedule as Timing, Setting, Unit as Of, When,
};
use opentide_lower::words::{PastCap, TriggerOp};
use opentide_schema::objects::platform::graylog::condition::Expr;
use opentide_schema::objects::platform::graylog::{cron_ok, parse_condition, timezone_ok};

use super::{Extracted, Read, Unsupported, bounded};
use crate::Json;
#[cfg(test)]
use crate::backtest::alert_model::{Cap, Comparator, Past, Trigger, Unit};
use crate::backtest::level::Level;
use crate::backtest::schedule::{Clock, Schedule};
use crate::graylog::default_streams;

/// The interval of a definition that sets none.
const DEFAULT_EVERY: Duration = Duration::from_mins(5);

/// The most events a filter raises a run when `event_limit` is unset.
const DEFAULT_EVENT_LIMIT: u32 = 100;

/// The range of `event_limit`.
const EVENT_LIMIT_RANGE: std::ops::RangeInclusive<i64> = 1..=1000;

/// The time zone of a cron schedule that names none.
const DEFAULT_TIMEZONE: &str = "UTC";

/// The plan's note on a cron expression read in a zone other than UTC.
fn zone_note(zone: &str) -> Option<String> {
    (!matches!(zone, "UTC" | "Etc/UTC")).then(|| {
        format!(
            "the cron expression is read on the clock of {zone}, daylight saving time included: \
             an hour of `*`, all 24 hours or a step over several runs at every real instant of a \
             matching local time (a repeated one twice, a skipped one never), and a fixed hour \
             runs once: later by the length of the gap when the clock skips it, at its first \
             occurrence when it repeats it; Graylog states neither (unverified)"
        )
    })
}

/// The schedule and alert model of `block`, a Graylog event definition's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (`streams` is its default stream aliases).
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
    // Deploy sends `stream_categories` beside `streams`, and the deployed
    // definition searches every stream of each category. Graylog's search API
    // as the replay uses it (`/api/search/messages`, `/api/search/aggregate`)
    // is not recorded to take categories, so the replay could only read the
    // listed streams or, with none, every stream: a count that is never the
    // definition's. The rule is unsupported, not approximated.
    let categories = list(block.get("stream_categories"));
    if !categories.is_empty() {
        return Err(Unsupported::Kind(format!(
            "stream_categories [{}] are searched by the deployed definition and are not read by \
             the replay, so its count would not be the definition's",
            categories.join(", ")
        )));
    }
    let schedule = block
        .get("schedule")
        .filter(|schedule| schedule.as_object().is_some());
    let cron = schedule.and_then(|schedule| text(schedule, "cron"));
    let window = match schedule.and_then(|schedule| text(schedule, "window")) {
        Some(written) => Some(span("schedule.window", written)?),
        None => None,
    };

    let mut unverified = Vec::new();
    let timing = if let Some(expression) = cron {
        // A cron schedule has no interval, so the window is the lookback and
        // is required.
        let lookback = window.ok_or_else(|| {
            Unsupported::Kind("schedule.window is required with schedule.cron".to_owned())
        })?;
        if !cron_ok(expression) {
            return Err(Unsupported::Kind(format!(
                "schedule.cron {expression:?} is not a Quartz expression of 6 or 7 fields"
            )));
        }
        let zone = schedule
            .and_then(|schedule| text(schedule, "timezone"))
            .unwrap_or(DEFAULT_TIMEZONE);
        if !timezone_ok(zone) {
            return Err(Unsupported::Kind(format!(
                "schedule.timezone {zone:?} is not an IANA time zone"
            )));
        }
        unverified.extend(zone_note(zone));
        let times = Calendar {
            grammar: Grammar::Quartz,
            text: expression.to_owned(),
            zone: Ok(zone.to_owned()),
            start: None,
        };
        Timing::new(When::Times(times), Some(Setting::rule(lookback)))
    } else {
        let every = match schedule.and_then(|schedule| text(schedule, "every")) {
            Some(written) => Setting::rule(span("schedule.every", written)?),
            None => Setting::default(DEFAULT_EVERY),
        };
        let lookback = window.map_or_else(|| every.clone(), Setting::rule);
        Timing::new(When::Every(every), Some(lookback))
    };

    // `alert` defaults to true; only a written `false` turns it off.
    let not_counted = (block.get("alert").and_then(Json::as_bool) == Some(false)).then(|| {
        "alert is false: the definition's events are not alerts, so they are reported beside \
         the budget"
            .to_owned()
    });

    // A definition whose events are not alerts is `skipped`, whatever its
    // condition or limit says: a condition the replay cannot judge, or a limit
    // deploy refuses, is no reason to call it `unsupported`.
    let uncounted = not_counted.is_some();
    let mut alert = Alert::new(timing, Of::Row);
    match block.get("aggregation").filter(|a| a.as_object().is_some()) {
        Some(aggregation) => {
            let group_by = list(aggregation.get("group_by"));
            alert.trigger = match trigger(text(aggregation, "condition"), group_by.is_empty()) {
                Ok(trigger) => Some(trigger),
                Err(_) if uncounted => None,
                Err(error) => return Err(error),
            };
            alert.unit = if group_by.is_empty() {
                Of::Run
            } else {
                Of::Group(group_by)
            };
        }
        None => {
            alert.cap = Some(Most {
                n: match event_limit(block) {
                    Ok(limit) => limit,
                    Err(_) if uncounted => Setting::default(DEFAULT_EVENT_LIMIT),
                    Err(error) => return Err(error),
                },
                past: PastCap::Drop,
            });
        }
    }
    let level = Level::new(alert, Clock::Event);
    let schedule = level.schedule();

    let source_note = source_note(block, tenant_setup, &schedule);
    let scope = list(block.get("streams"));
    Ok(Read {
        extracted: Extracted {
            schedule,
            model: level.model(),
            retention: None,
            source_note,
            unverified,
            not_counted,
            append_search: None,
            // The block's own streams, as deploy sends them; the tenant's default
            // is the backtester's when this is empty.
            scope: scope.clone(),
            // No stream named: deploy sends the tenant's default streams.
            reads_tenant_default: scope.is_empty(),
        },
        level,
    })
}

/// The trigger of an aggregation's `condition`: one comparison of `count()`
/// with a whole number. The replay reads messages and counts them per bucket,
/// so that is all of Graylog's condition it can judge; another function, a
/// `count` of a field, `AND`, `OR`, `NOT` or a threshold that is not a whole
/// number is [`Unsupported`], never a count with the condition left out.
fn trigger(
    condition: Option<&str>,
    of_the_run: bool,
) -> Result<(TriggerOp, Setting<Count>), Unsupported> {
    let Some(condition) = condition else {
        return Err(Unsupported::Kind(
            "aggregation.condition is missing, so the alerts of the aggregation cannot be counted"
                .to_owned(),
        ));
    };
    let not_modelled = |why: &str| {
        Unsupported::Kind(format!(
            "aggregation.condition ({condition}) is not replayed: {why}"
        ))
    };
    let parsed = parse_condition(condition)
        .map_err(|error| not_modelled(&format!("it does not parse ({error})")))?;
    let Expr::Compare { op, series, value } = &parsed.expr else {
        return Err(not_modelled(
            "only one comparison of count() with a number is, not AND, OR or NOT",
        ));
    };
    let counts_messages = parsed
        .series
        .iter()
        .any(|s| &s.id == series && s.function == "count" && s.field.is_none());
    if !counts_messages {
        return Err(not_modelled(
            "only count() is, not another function or the count of a field",
        ));
    }
    let threshold = match value.0.parse::<u64>() {
        Ok(threshold) => threshold,
        Err(_) if value.0.bytes().all(|b| b.is_ascii_digit()) => {
            return Err(not_modelled(
                "its number is more than 18446744073709551615, which no count reaches",
            ));
        }
        Err(_) => {
            return Err(not_modelled(
                "its number is not written as the digits of a whole number (a fraction such \
                 as 3.0, or a negative number)",
            ));
        }
    };
    let comparator = match *op {
        ">" => TriggerOp::Gt,
        ">=" => TriggerOp::Ge,
        "<" => TriggerOp::Lt,
        "<=" => TriggerOp::Le,
        "==" => TriggerOp::Eq,
        _ => {
            return Err(not_modelled(
                "its comparison is not one Graylog's grammar has",
            ));
        }
    };
    // A bucket exists only where a message does, so a per-group condition is
    // never judged on 0 messages. A run with no group by is: whether Graylog
    // raises an event for a search that matched nothing is not documented, so
    // a condition that holds at 0 is not guessed at.
    let holds_at_zero = match comparator {
        TriggerOp::Gt | TriggerOp::Ne => false,
        TriggerOp::Ge | TriggerOp::Eq => threshold == 0,
        TriggerOp::Lt => threshold > 0,
        TriggerOp::Le => true,
    };
    if of_the_run && holds_at_zero {
        return Err(not_modelled(
            "it holds for a run that matched no message, and Graylog's documentation does not \
             say whether such a run raises an event",
        ));
    }
    Ok((comparator, Setting::rule(Count(threshold))))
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
        .and_then(bounded)
        .ok_or_else(|| Unsupported::Kind(format!("{path} {written:?} is not a duration (5m, 1h)")))
}

/// `event_limit`, or its default: the most events a filter raises a run, 1 to
/// 1,000.
fn event_limit(block: &Json) -> Result<Setting<u32>, Unsupported> {
    match block.get("event_limit") {
        None | Some(Json::Null) => Ok(Setting::default(DEFAULT_EVENT_LIMIT)),
        Some(value) => value
            .as_i64()
            .filter(|limit| EVENT_LIMIT_RANGE.contains(limit))
            .and_then(|limit| u32::try_from(limit).ok())
            .map(Setting::rule)
            .ok_or_else(|| {
                Unsupported::Kind(format!(
                    "event_limit {} is not a whole number from 1 to 1000",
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

/// Where the rule's source is named and how often a message is read: the
/// streams (the block's, else the tenant's), and the hop
/// count of a window longer than the interval. The stream aliases are resolved
/// per tenant as deploy resolves them, which extraction does not do.
fn source_note(block: &Json, tenant_setup: &Json, schedule: &Schedule) -> Option<String> {
    let streams = default_streams(list(block.get("streams")), Some(tenant_setup));
    let mut parts = Vec::new();
    if !streams.is_empty() {
        parts.push(format!(
            "stream aliases {} (resolved per tenant)",
            streams.join(", ")
        ));
    }
    let mut note =
        (!parts.is_empty()).then(|| format!("the definition searches {}", parts.join(" and ")));
    if let Some(hops) = hops(schedule) {
        let hops = format!(
            "each message is read by {hops} runs, and Graylog raises an event per message per hop"
        );
        note = Some(note.map_or(hops.clone(), |note| format!("{note}; {hops}")));
    }
    note
}

/// How many runs read one message when the window is longer than the interval
/// (`ceil(window / every)`, hopping windows); `None` when it is not.
fn hops(schedule: &Schedule) -> Option<u64> {
    let every = schedule.every()?;
    let window = schedule.lookback();
    (window > every).then(|| window.as_secs().div_ceil(every.as_secs()))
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
                ..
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
    fn a_rule_reads_the_tenants_default_streams_exactly_when_it_names_none() {
        let reads = |block: &str| {
            extract(&Json::parse(block).unwrap(), &Json::parse("{}").unwrap())
                .unwrap()
                .reads_tenant_default
        };
        assert!(reads(r#"{"query":"x"}"#));
        assert!(reads(r#"{"query":"x","streams":[]}"#));
        assert!(!reads(r#"{"query":"x","streams":["a"]}"#));
        assert!(!reads(r#"{"query":"x","streams":"a"}"#));
    }

    #[test]
    fn an_empty_stream_name_names_no_stream() {
        let reads = |block: &str| {
            extract(&Json::parse(block).unwrap(), &Json::parse("{}").unwrap())
                .unwrap()
                .reads_tenant_default
        };
        assert!(reads(r#"{"query":"x","streams":""}"#));
        assert!(reads(r#"{"query":"x","streams":[""]}"#));
        assert!(!reads(r#"{"query":"x","streams":["", "a"]}"#));
        assert_eq!(list(Some(&Json::Str(String::new()))), Vec::<String>::new());
        assert_eq!(list(Some(&Json::Str("a".into()))), vec!["a".to_owned()]);
    }

    #[test]
    fn the_scope_is_the_streams_the_block_names_not_the_tenants() {
        let scope = |block: &str, setup: &str| {
            extract(&Json::parse(block).unwrap(), &Json::parse(setup).unwrap())
                .unwrap()
                .scope
        };
        let tenant = r#"{"streams":["sysmon"]}"#;
        assert_eq!(
            scope(r#"{"query":"x","streams":["a","b"]}"#, tenant),
            ["a", "b"]
        );
        assert_eq!(scope(r#"{"query":"x","streams":"a"}"#, tenant), ["a"]);
        // None named: the tenant's default is the backtester's.
        assert!(scope(r#"{"query":"x"}"#, tenant).is_empty());
        assert!(scope(r#"{"query":"x","streams":[]}"#, tenant).is_empty());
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
    fn a_null_event_limit_is_the_default() {
        let cap = ok(r#"{"query":"x","event_limit":null}"#).model.cap;
        assert_eq!(cap.map(|cap| cap.n), Some(100));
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

    /// `alert: false` is checked before the condition and the limit: such a
    /// definition is not counted, so it is not `unsupported` for a condition
    /// the replay cannot judge or a limit deploy refuses.
    #[test]
    fn an_alert_false_definition_is_not_counted_whatever_its_condition_or_limit() {
        for aggregation in [
            r#""aggregation":{"group_by":"u","condition":"avg(b) > 3"}"#,
            r#""aggregation":{"group_by":"u","condition":"count() > 3 AND count() < 9"}"#,
            r#""aggregation":{"condition":"count() < 5"}"#,
            r#""aggregation":{"group_by":"u","condition":"("}"#,
            r#""event_limit":0"#,
            r#""event_limit":5000"#,
        ] {
            let extracted = ok(&format!(r#"{{"query":"x","alert":false,{aggregation}}}"#));
            assert!(extracted.not_counted.is_some(), "{aggregation}");
            // The same definition with `alert` true is unsupported.
            let counted = run(&format!(r#"{{"query":"x","alert":true,{aggregation}}}"#));
            assert!(counted.is_err(), "{aggregation}");
        }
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
    fn stream_categories_make_the_rule_unsupported_alone_or_beside_streams() {
        assert_eq!(
            kind(run(r#"{"query":"x","stream_categories":["network"]}"#)),
            "stream_categories [network] are searched by the deployed definition and are not \
             read by the replay, so its count would not be the definition's"
        );
        assert_eq!(
            kind(run(
                r#"{"query":"x","streams":["a"],"stream_categories":["b","c"]}"#
            )),
            "stream_categories [b, c] are searched by the deployed definition and are not \
             read by the replay, so its count would not be the definition's"
        );
        // Empty or null names none.
        assert!(run(r#"{"query":"x","stream_categories":[]}"#).is_ok());
        assert!(run(r#"{"query":"x","stream_categories":null}"#).is_ok());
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

    #[test]
    fn an_event_limit_outside_1_to_1000_is_unsupported_at_each_edge() {
        for limit in ["0", "1001", "5000", "-1"] {
            assert_eq!(
                kind(run(&format!(r#"{{"query":"x","event_limit":{limit}}}"#))),
                format!("event_limit {limit} is not a whole number from 1 to 1000"),
                "{limit}"
            );
        }
        assert_eq!(
            kind(run(r#"{"query":"x","event_limit":"many"}"#)),
            "event_limit \"many\" is not a whole number from 1 to 1000"
        );
        assert_eq!(
            kind(run(r#"{"query":"x","event_limit":2.5}"#)),
            "event_limit 2.5 is not a whole number from 1 to 1000"
        );
    }

    #[test]
    fn a_cron_that_is_not_quartz_is_unsupported() {
        // A five-field Unix cron, and a Quartz one with no `?`.
        for cron in ["*/5 * * * *", "0 0 9 * * *", "soon"] {
            assert_eq!(
                kind(run(&format!(
                    r#"{{"query":"x","schedule":{{"cron":"{cron}","window":"5m"}}}}"#
                ))),
                format!("schedule.cron \"{cron}\" is not a Quartz expression of 6 or 7 fields"),
                "{cron}"
            );
        }
    }

    #[test]
    fn a_timezone_that_is_not_iana_is_unsupported() {
        for zone in ["Mars/Phobos", "paris", " "] {
            assert_eq!(
                kind(run(&format!(
                    r#"{{"query":"x","schedule":{{"cron":"0 0 9 ? * *","timezone":"{zone}","window":"5m"}}}}"#
                ))),
                format!("schedule.timezone \"{zone}\" is not an IANA time zone"),
                "{zone:?}"
            );
        }
        // The zone of an `every` schedule is not read.
        assert!(run(r#"{"query":"x","schedule":{"every":"5m","timezone":"Mars/Phobos"}}"#).is_ok());
    }

    #[test]
    fn a_span_past_the_longest_deploy_sends_is_unsupported() {
        let longest = ok(r#"{"query":"x","schedule":{"every":"9223372036854775s"}}"#);
        assert_eq!(
            longest.schedule.every(),
            Some(Duration::from_secs(9_223_372_036_854_775))
        );
        assert_eq!(
            kind(run(
                r#"{"query":"x","schedule":{"every":"9223372036854776s"}}"#
            )),
            "schedule.every \"9223372036854776s\" is not a duration (5m, 1h)"
        );
        assert_eq!(
            kind(run(
                r#"{"query":"x","schedule":{"window":"99999999999999999999999d"}}"#
            )),
            "schedule.window \"99999999999999999999999d\" is not a duration (5m, 1h)"
        );
    }

    #[test]
    fn the_tenants_streams_are_the_default_the_blocks_win_and_none_is_none() {
        let run_with = |block: &str, setup: &str| {
            extract(&Json::parse(block).unwrap(), &Json::parse(setup).unwrap())
                .unwrap()
                .source_note
        };
        let tenant = r#"{"streams":["main","audit"]}"#;
        assert_eq!(
            run_with(r#"{"query":"x"}"#, tenant).as_deref(),
            Some("the definition searches stream aliases main, audit (resolved per tenant)")
        );
        assert_eq!(
            run_with(r#"{"query":"x","streams":["dns"]}"#, tenant).as_deref(),
            Some("the definition searches stream aliases dns (resolved per tenant)")
        );
        // A block with an empty list has none, so the tenant's apply, as in deploy.
        assert_eq!(
            run_with(r#"{"query":"x","streams":[]}"#, tenant).as_deref(),
            Some("the definition searches stream aliases main, audit (resolved per tenant)")
        );
        assert_eq!(
            run_with(r#"{"query":"x"}"#, r#"{"streams":"main"}"#).as_deref(),
            Some("the definition searches stream aliases main (resolved per tenant)")
        );
        assert_eq!(run_with(r#"{"query":"x"}"#, "{}"), None);
        assert_eq!(run_with(r#"{"query":"x"}"#, "null"), None);
    }

    #[test]
    fn a_window_longer_than_the_interval_says_how_many_runs_read_a_message() {
        let note = |schedule: &str| filter(schedule).source_note;
        assert_eq!(
            note(r#"{"every":"10m","window":"30m"}"#).as_deref(),
            Some("each message is read by 3 runs, and Graylog raises an event per message per hop")
        );
        // 25m over 10m: the last hop is partial, three runs still read the oldest.
        assert_eq!(
            note(r#"{"every":"10m","window":"25m"}"#).as_deref(),
            Some("each message is read by 3 runs, and Graylog raises an event per message per hop")
        );
        assert_eq!(
            note(r#"{"every":"10m","window":"11m"}"#).as_deref(),
            Some("each message is read by 2 runs, and Graylog raises an event per message per hop")
        );
        // Equal, shorter, and cron have no hops.
        assert_eq!(note(r#"{"every":"10m","window":"10m"}"#), None);
        assert_eq!(note(r#"{"every":"10m","window":"9m"}"#), None);
        assert_eq!(note(r#"{"cron":"0 0 * * * ?","window":"3h"}"#), None);
        // Beside streams the two are joined.
        let both = ok(r#"{"query":"x","streams":["a"],"schedule":{"every":"5m","window":"10m"}}"#)
            .source_note;
        assert_eq!(
            both.as_deref(),
            Some(
                "the definition searches stream aliases a (resolved per tenant); each message \
                 is read by 2 runs, and Graylog raises an event per message per hop"
            )
        );
    }

    /// The condition is the model's trigger: `count() > 3` is the difference
    /// between a rule that alerts on every group that sent a message and one
    /// that alerts on the groups over 3.
    #[test]
    fn a_count_comparison_is_the_trigger_at_each_operator() {
        for (written, comparator) in [
            (">", Comparator::Gt),
            (">=", Comparator::Ge),
            ("<", Comparator::Lt),
            ("<=", Comparator::Le),
            ("==", Comparator::Eq),
        ] {
            let extracted = ok(&format!(
                r#"{{"query":"x","aggregation":{{"group_by":"u","condition":"count() {written} 3"}}}}"#
            ));
            assert_eq!(
                extracted.model.trigger,
                Some(Trigger {
                    comparator,
                    threshold: 3
                }),
                "{written}"
            );
            assert!(extracted.unverified.is_empty(), "{written}");
        }
        assert_eq!(ok(r#"{"query":"x"}"#).model.trigger, None);
    }

    /// Parentheses round one comparison, and no spaces, change nothing.
    #[test]
    fn parentheses_and_spacing_do_not_change_the_trigger() {
        for condition in ["(count() > 3)", "count()>3", "((count() > 3))"] {
            let extracted = ok(&format!(
                r#"{{"query":"x","aggregation":{{"group_by":"u","condition":"{condition}"}}}}"#
            ));
            assert_eq!(
                extracted.model.trigger,
                Some(Trigger {
                    comparator: Comparator::Gt,
                    threshold: 3
                }),
                "{condition}"
            );
        }
    }

    /// The live case that found it: a grouped aggregation `count() > 3` over
    /// an hour with u1 x5, u2 x3 and u3 x4 raises 2 alerts (u1 and u3), not
    /// one per group that sent a message (3).
    #[test]
    fn the_extracted_condition_makes_the_simulator_alert_only_on_the_groups_over_it() {
        use crate::backtest::Window;
        use crate::backtest::observation::Observation;
        use crate::backtest::schedule::Run;
        use crate::backtest::simulate::simulate;

        let extracted = ok(
            r#"{"query":"x","schedule":{"every":"1h","window":"1h"},"aggregation":{"group_by":"user","condition":"count() > 3"}}"#,
        );
        let t = |text: &str| text.parse::<jiff::Timestamp>().unwrap();
        let rows: Vec<Observation> = [("u1", 5), ("u2", 3), ("u3", 4)]
            .into_iter()
            .flat_map(|(user, n)| {
                (0..n).map(move |i| {
                    Observation::new(t(&format!("2026-12-11T10:{:02}:00Z", 10 + i)))
                        .with_group([user])
                })
            })
            .collect();
        let runs = [Run::at(
            t("2026-12-11T11:00:00Z"),
            std::time::Duration::from_hours(1),
            std::time::Duration::ZERO,
        )];
        let window = Window::new(t("2026-12-11T00:00:00Z"), t("2026-12-12T00:00:00Z")).unwrap();
        let simulated = simulate(&extracted.model, &runs, &rows, &window).unwrap();
        assert_eq!(simulated.daily.as_slice(), [2]);
    }

    #[test]
    fn the_threshold_is_the_whole_number_written() {
        let threshold = |written: &str| {
            ok(&format!(
                r#"{{"query":"x","aggregation":{{"group_by":"u","condition":"count() > {written}"}}}}"#
            ))
            .model
            .trigger
            .map(|trigger| trigger.threshold)
        };
        assert_eq!(threshold("0"), Some(0));
        assert_eq!(threshold("1000"), Some(1000));
        assert_eq!(threshold("18446744073709551615"), Some(u64::MAX));
    }

    #[test]
    fn a_condition_the_replay_cannot_judge_is_unsupported_never_counted_without_it() {
        for (condition, why) in [
            (
                "count() > 3 AND count() < 9",
                "only one comparison of count() with a number is, not AND, OR or NOT",
            ),
            (
                "count() > 3 OR count() < 1",
                "only one comparison of count() with a number is, not AND, OR or NOT",
            ),
            (
                "NOT count() > 3",
                "only one comparison of count() with a number is, not AND, OR or NOT",
            ),
            (
                "avg(bytes) > 3",
                "only count() is, not another function or the count of a field",
            ),
            (
                "count(bytes) > 3",
                "only count() is, not another function or the count of a field",
            ),
            (
                "count() > 2.5",
                "its number is not written as the digits of a whole number",
            ),
            (
                "count() > 3.0",
                "its number is not written as the digits of a whole number",
            ),
            (
                "count() > -1",
                "its number is not written as the digits of a whole number",
            ),
            (
                "count() > 18446744073709551616",
                "its number is more than 18446744073709551615",
            ),
            ("3 < count()", "it does not parse"),
            ("count() != 3", "it does not parse"),
            (
                "count() >",
                "it does not parse (expected more, got end of input)",
            ),
        ] {
            let block = format!(
                r#"{{"query":"x","aggregation":{{"group_by":"u","condition":"{condition}"}}}}"#
            );
            let text = kind(run(&block));
            assert!(
                text.starts_with(&format!(
                    "aggregation.condition ({condition}) is not replayed: "
                )),
                "{condition}: {text}"
            );
            assert!(text.contains(why), "{condition}: {text}");
        }
        assert_eq!(
            kind(run(r#"{"query":"x","aggregation":{"group_by":"u"}}"#)),
            "aggregation.condition is missing, so the alerts of the aggregation cannot be counted"
        );
    }

    /// A bucket exists only where a message does, so a per-group condition
    /// that holds at 0 is judged on groups that have messages; a run with no
    /// group by is judged on a run that may have matched none, which Graylog
    /// does not document.
    #[test]
    fn a_condition_that_holds_at_zero_is_unsupported_only_without_a_group_by() {
        for condition in [
            "count() < 5",
            "count() <= 5",
            "count() == 0",
            "count() >= 0",
        ] {
            let grouped = format!(
                r#"{{"query":"x","aggregation":{{"group_by":"u","condition":"{condition}"}}}}"#
            );
            assert!(run(&grouped).is_ok(), "{condition}");
            let ungrouped =
                format!(r#"{{"query":"x","aggregation":{{"condition":"{condition}"}}}}"#);
            assert!(
                kind(run(&ungrouped)).contains("matched no message"),
                "{condition}"
            );
        }
        for condition in [
            "count() > 0",
            "count() >= 1",
            "count() == 5",
            "count() < 0",
            "count() > 5",
        ] {
            let ungrouped =
                format!(r#"{{"query":"x","aggregation":{{"condition":"{condition}"}}}}"#);
            assert!(run(&ungrouped).is_ok(), "{condition}");
        }
    }

    #[test]
    fn multi_byte_streams_group_by_and_setup_are_kept_exactly() {
        let extracted = extract(
            &Json::parse(
                r#"{"query":"x","aggregation":{"group_by":["ユーザー","хост"],"condition":"count() > 1"},"streams":"ファイアウォール"}"#,
            )
            .unwrap(),
            &Json::parse(r#"{"streams":["дефолт"]}"#).unwrap(),
        )
        .unwrap();
        assert_eq!(extracted.model.group_by, ["ユーザー", "хост"]);
        assert_eq!(
            extracted.source_note.as_deref(),
            Some("the definition searches stream aliases ファイアウォール (resolved per tenant)")
        );
        let tenant = extract(
            &Json::parse(r#"{"query":"x"}"#).unwrap(),
            &Json::parse(r#"{"streams":["дефолт"]}"#).unwrap(),
        )
        .unwrap();
        assert_eq!(
            tenant.source_note.as_deref(),
            Some("the definition searches stream aliases дефолт (resolved per tenant)")
        );
        // Multi-byte durations are refused, not sliced.
        assert_eq!(
            kind(run(r#"{"query":"x","schedule":{"every":"５m"}}"#)),
            "schedule.every \"５m\" is not a duration (5m, 1h)"
        );
    }
}
