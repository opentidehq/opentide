//! Splunk Enterprise Security: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms; RFC 0023 A.3), read
//! from `platform::splunk::1.0`.
//!
//! The schedule is `scheduling.schedule.cron` (which wins) or `frequency`; the
//! read span is `scheduling.timerange.earliest` and `latest`, or
//! `scheduling.timerange.lookback` with the tenant's `allow_skew` and
//! `schedule_offset`, as deploy writes `cron_schedule` and
//! `dispatch.earliest_time` and `latest_time`
//! ([`crate::splunk::splunk_timerange`] is the one conversion). `scheduling.type
//! = "Real Time"` deploys `rt` windows: streaming, which is estimated.
//!
//! The alert model is `trigger.condition`, `comparator` and `threshold` per run,
//! `trigger.type = once` (or unset) for one notable per run (else one per result),
//! `trigger.throttling` per group, and `trigger.custom_condition` carried as
//! the search to append ([`Extracted::append_search`]).
//!
//! RFC 0030 (draft) renames these paths (`schedule.cron`,
//! `schedule.earliest`, `realtime`, `trigger.mode`, `trigger.throttle`). Every
//! read of the block's paths is in [`read`], so its extraction is one function
//! to replace.

use std::time::Duration;

use super::{Extracted, Unsupported};
use crate::Json;
use crate::backtest::alert_model::{AlertModel, Comparator, Suppression, Trigger, Unit};
use crate::backtest::schedule::{Clock, Schedule};
use crate::splunk::{skew_and_offset, splunk_timerange};

/// What the block says, at the paths `platform::splunk::1.0` puts it at; the
/// one place those paths are read.
#[derive(Debug, Default, PartialEq)]
struct Fields<'a> {
    /// `scheduling.type`.
    kind: Option<&'a str>,
    /// `scheduling.schedule.cron`.
    cron: Option<&'a str>,
    /// `scheduling.schedule.frequency`.
    frequency: Option<&'a str>,
    /// `scheduling.timerange.lookback`.
    lookback: Option<&'a str>,
    /// `scheduling.timerange.earliest`.
    earliest: Option<&'a str>,
    /// `scheduling.timerange.latest`.
    latest: Option<&'a str>,
    /// `trigger.condition`.
    condition: Option<&'a str>,
    /// `trigger.comparator`.
    comparator: Option<&'a str>,
    /// `trigger.threshold`.
    threshold: Option<&'a Json>,
    /// `trigger.custom_condition`.
    custom_condition: Option<&'a str>,
    /// `trigger.type`.
    trigger_type: Option<&'a str>,
    /// `trigger.throttling.fields`.
    throttle_by: Option<&'a Json>,
    /// `trigger.throttling.duration`.
    throttle_duration: Option<&'a str>,
}

/// The value at `path` of `block`, unless it is absent or null.
fn at<'a>(block: &'a Json, path: &[&str]) -> Option<&'a Json> {
    path.iter()
        .try_fold(block, |value, key| value.get(key))
        .filter(|value| !value.is_null())
}

/// A non-empty string at `path` of `block`.
fn text_at<'a>(block: &'a Json, path: &[&str]) -> Option<&'a str> {
    at(block, path)
        .and_then(Json::as_str)
        .filter(|text| !text.trim().is_empty())
}

/// The fields of `block`, at the paths of `platform::splunk::1.0`.
fn read(block: &Json) -> Fields<'_> {
    Fields {
        kind: text_at(block, &["scheduling", "type"]),
        cron: text_at(block, &["scheduling", "schedule", "cron"]),
        frequency: text_at(block, &["scheduling", "schedule", "frequency"]),
        lookback: text_at(block, &["scheduling", "timerange", "lookback"]),
        earliest: text_at(block, &["scheduling", "timerange", "earliest"]),
        latest: text_at(block, &["scheduling", "timerange", "latest"]),
        condition: text_at(block, &["trigger", "condition"]),
        comparator: text_at(block, &["trigger", "comparator"]),
        threshold: at(block, &["trigger", "threshold"]),
        custom_condition: text_at(block, &["trigger", "custom_condition"]),
        trigger_type: text_at(block, &["trigger", "type"]),
        throttle_by: at(block, &["trigger", "throttling", "fields"]),
        throttle_duration: text_at(block, &["trigger", "throttling", "duration"]),
    }
}

/// The schedule and alert model of `block`, a Splunk rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (`allow_skew` and `schedule_offset` are read from it).
pub(super) fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
    let fields = read(block);
    let tenant = tenant(tenant_setup)?;
    let mut unverified = Vec::new();

    let schedule = if fields
        .kind
        .is_some_and(|kind| kind.trim().eq_ignore_ascii_case("real time"))
        || fields.earliest.is_some_and(is_real_time)
    {
        unverified.push(
            "a real-time search has no runs: each matching event is modelled as raised at its own \
             time, which estimates it"
                .to_owned(),
        );
        Schedule::Streaming {
            delay: Duration::ZERO,
            clock: Clock::Event,
        }
    } else {
        scheduled(&fields, tenant, &mut unverified)?
    };

    let (mut model, append_search) = alert_model(&fields, &mut unverified)?;
    if schedule.is_streaming() {
        // A real-time search has no runs, and the simulator walks a streaming
        // rule only when its unit is per event: with any other unit it has
        // nothing to walk and counts no alert, so a real-time rule over its
        // budget would read `within` with 0 alerts.
        model.unit = Unit::PerEvent;
        if model.trigger.is_some() || append_search.is_some() {
            unverified.push(
                "a real-time search's trigger condition counts results in its rolling window, \
                 which has no runs to count in: it is not applied, so every matching event is \
                 an alert, which can only count more"
                    .to_owned(),
            );
        }
    }

    Ok(Extracted {
        schedule,
        model,
        retention: None,
        source_note: None,
        unverified,
        not_counted: None,
        append_search,
        scope: Vec::new(),
        reads_tenant_default: false,
    })
}

/// A real-time time modifier: `rt`, `rt-5m`.
fn is_real_time(text: &str) -> bool {
    text.trim().to_ascii_lowercase().starts_with("rt")
}

/// The tenant's skew and offset.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Tenant {
    /// `allow_skew`, 0.1 for 10 %; `None` when unset or 0.
    skew: Option<f64>,
    /// `schedule_offset`, in minutes.
    offset: i64,
}

/// `allow_skew` and `schedule_offset` of the tenant's `setup`, read by the
/// function deploy reads them with.
fn tenant(setup: &Json) -> Result<Tenant, Unsupported> {
    let (skew, offset) =
        skew_and_offset(setup).map_err(|error| Unsupported::Kind(error.to_string()))?;
    Ok(Tenant { skew, offset })
}

/// A scheduled search: its cron or frequency, and what each run reads.
fn scheduled(
    fields: &Fields<'_>,
    tenant: Tenant,
    unverified: &mut Vec<String>,
) -> Result<Schedule, Unsupported> {
    let (lookback, delay) = span(fields, tenant, unverified)?;
    if let Some(cron) = fields.cron {
        unverified.push(
            "the cron expression is read in UTC: Splunk reads it in the search head's time zone"
                .to_owned(),
        );
        return Ok(Schedule::Cron {
            expression: cron.trim().to_owned(),
            zone: "UTC".to_owned(),
            lookback,
            delay,
            clock: Clock::Event,
        });
    }
    let frequency = fields.frequency.ok_or_else(|| {
        Unsupported::Kind(
            "scheduling.schedule has neither cron nor frequency, so the search is not scheduled"
                .to_owned(),
        )
    })?;
    Ok(Schedule::interval(
        frequency_span(frequency)?,
        lookback,
        delay,
        Clock::Event,
    ))
}

/// A frequency, `Nm`, `Nh` or `Nd`, as a span; `N` at least 1.
fn frequency_span(frequency: &str) -> Result<Duration, Unsupported> {
    let bad = || {
        Unsupported::Kind(format!(
            "scheduling.schedule.frequency {frequency:?} must be a whole number of at least 1 \
             followed by m, h or d"
        ))
    };
    let mut chars = frequency.trim().chars();
    let unit = chars.next_back();
    let count: u64 = chars.as_str().trim().parse().map_err(|_| bad())?;
    let seconds = match unit {
        Some('m') => 60,
        Some('h') => 3600,
        Some('d') => 86_400,
        _ => return Err(bad()),
    };
    if count == 0 {
        return Err(bad());
    }
    count
        .checked_mul(seconds)
        .map(Duration::from_secs)
        .ok_or_else(bad)
}

/// What each run reads: the span it covers (`earliest` less `latest`, the
/// lookback), and how long before the run the read ends (`latest`, the delay).
///
/// `earliest` wins over `lookback`, as in deploy. A `lookback` is stretched by
/// the tenant's skew and moved by its offset, which is what deploy writes.
fn span(
    fields: &Fields<'_>,
    tenant: Tenant,
    unverified: &mut Vec<String>,
) -> Result<(Duration, Duration), Unsupported> {
    let earliest = if let Some(earliest) = fields.earliest {
        earliest.to_owned()
    } else if let Some(lookback) = fields.lookback {
        splunk_timerange(lookback, tenant.skew, tenant.offset)
            .map_err(|error| Unsupported::Kind(error.to_string()))?
    } else {
        return Err(Unsupported::Kind(
            "scheduling.timerange has neither earliest nor lookback".to_owned(),
        ));
    };
    let lookback = relative("scheduling.timerange.earliest", &earliest, unverified)?;
    let delay = match fields.latest {
        None => Relative::default(),
        Some(latest) => relative("scheduling.timerange.latest", latest, unverified)?,
    };
    if lookback.future {
        return Err(Unsupported::Kind(format!(
            "scheduling.timerange.earliest {earliest:?} is after the search runs"
        )));
    }
    if delay.future {
        return Err(Unsupported::Kind(format!(
            "scheduling.timerange.latest {:?} is after the search runs",
            fields.latest.unwrap_or_default()
        )));
    }
    // A run reads `[t - delay - lookback, t - delay)`: `earliest` is `delay +
    // lookback` back and `latest` is `delay` back.
    let read = lookback
        .span
        .checked_sub(delay.span)
        .filter(|read| !read.is_zero());
    let Some(read) = read else {
        if lookback.snapped && fields.latest != Some(earliest.as_str()) {
            return Err(Unsupported::Kind(format!(
                "scheduling.timerange.earliest {earliest:?} snaps to a boundary, so how much a run \
                 reads up to scheduling.timerange.latest {:?} differs from run to run",
                fields.latest.unwrap_or("now")
            )));
        }
        return Err(Unsupported::Kind(format!(
            "scheduling.timerange.earliest {earliest:?} is not before scheduling.timerange.latest {:?}, so a run reads nothing",
            fields.latest.unwrap_or("now")
        )));
    };
    Ok((read, delay.span))
}

/// A relative time modifier, read.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
struct Relative {
    /// How far from `now` it is.
    span: Duration,
    /// Whether it is after `now` (`+5m`).
    future: bool,
    /// Whether it snaps to a boundary coarser than the minute (`@h`).
    snapped: bool,
}

/// `text`, the value of `path`, a relative time modifier (`now`, `-5m`,
/// `-24h@h`, `@m`) as a span back from `now`.
///
/// As Splunk reads them (its `search/timeparser`, 10.6.1), a snap with nothing
/// before it is an offset of zero (`@m` is `-0m@m`), and an offset with no count
/// counts one unit (`-h` is `-1h`).
///
/// A snap (`@h`) moves the time to a boundary by up to its unit: it is ignored,
/// and said so, except to the minute. A modifier that is absolute, has no
/// fixed length (a month, a quarter, a year) or has a second term after the
/// snap is [`Unsupported::Kind`].
fn relative(path: &str, text: &str, unverified: &mut Vec<String>) -> Result<Relative, Unsupported> {
    let not_read =
        |why: &str| Unsupported::Kind(format!("{path} {text:?} cannot be read as a span: {why}"));
    let trimmed = text.trim();
    if trimmed.eq_ignore_ascii_case("now") {
        return Ok(Relative::default());
    }
    let (offset, snap) = match trimmed.split_once('@') {
        Some((offset, snap)) => (offset, Some(snap)),
        None => (trimmed, None),
    };
    let (future, rest) = if offset.is_empty() && snap.is_some() {
        (false, "0s")
    } else if let Some(rest) = offset.strip_prefix('-') {
        (false, rest)
    } else if let Some(rest) = offset.strip_prefix('+') {
        (true, rest)
    } else {
        return Err(not_read("it is not an offset from now"));
    };
    let digits_end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    let (count, unit) = rest.split_at(digits_end);
    let count: u64 = if count.is_empty() {
        1
    } else {
        count.parse().map_err(|_| not_read("it is too long"))?
    };
    let seconds: u64 = match unit.to_ascii_lowercase().as_str() {
        "s" | "sec" | "secs" | "second" | "seconds" => 1,
        "m" | "min" | "mins" | "minute" | "minutes" => 60,
        "h" | "hr" | "hrs" | "hour" | "hours" => 3_600,
        "d" | "day" | "days" => 86_400,
        "w" | "week" | "weeks" => 604_800,
        "mon" | "month" | "months" | "q" | "qtr" | "qtrs" | "quarter" | "quarters" | "y" | "yr"
        | "yrs" | "year" | "years" => {
            return Err(not_read("a month, quarter or year has no fixed length"));
        }
        _ => return Err(not_read("its unit is not s, m, h, d or w")),
    };
    let span = count
        .checked_mul(seconds)
        .map(Duration::from_secs)
        .ok_or_else(|| not_read("it is too long"))?;
    let mut snapped = false;
    if let Some(snap) = snap {
        let snap = snap.to_ascii_lowercase();
        if !snap.chars().all(|c| c.is_ascii_alphanumeric()) || snap.is_empty() {
            return Err(not_read("what follows the snap is not read"));
        }
        if !matches!(snap.as_str(), "s" | "m") {
            snapped = true;
            unverified.push(format!(
                "{path} snaps to @{snap}: the snap is ignored, and a run reads up to a unit of it \
                 more or less than the span states"
            ));
        }
    }
    Ok(Relative {
        span,
        future,
        snapped,
    })
}

/// The alert model, and the search to append to the replayed one.
fn alert_model(
    fields: &Fields<'_>,
    unverified: &mut Vec<String>,
) -> Result<(AlertModel, Option<String>), Unsupported> {
    // `once` is one notable per run that returns a result; so is an unset type,
    // because a deploy that sets none leaves Splunk's `alert.digest_mode` at its
    // default of 1 (specs/backtest.md 1.10). Any other type is one per result.
    let unit = if fields
        .trigger_type
        .is_none_or(|kind| kind.trim().eq_ignore_ascii_case("once"))
    {
        Unit::PerRun
    } else {
        Unit::PerResult
    };
    let mut model = AlertModel::new(unit);
    let mut append_search = None;

    let condition = fields
        .condition
        .map(|text| text.trim().to_ascii_lowercase());
    match condition.as_deref() {
        None | Some("always") => {}
        Some("number of events" | "number of results") => {
            model.trigger = Some(trigger(fields)?);
        }
        Some("custom") => {
            append_search = Some(
                fields
                    .custom_condition
                    .ok_or_else(|| {
                        Unsupported::Kind(
                            "trigger.condition is custom but trigger.custom_condition is not set"
                                .to_owned(),
                        )
                    })?
                    .trim()
                    .to_owned(),
            );
        }
        Some(other @ ("number of hosts" | "number of sources")) => {
            return Err(Unsupported::Kind(format!(
                "trigger.condition {other:?} counts distinct values, which a run's result count \
                 does not give"
            )));
        }
        Some(_) => {
            return Err(Unsupported::Kind(format!(
                "trigger.condition {:?} is not always, number of events, number of hosts, number \
                 of sources or custom",
                fields.condition.unwrap_or_default()
            )));
        }
    }

    if let Some(duration) = fields.throttle_duration {
        model.suppression = Some(Suppression {
            duration: suppress_period(duration)?,
            group_by: throttle_fields(fields.throttle_by)?,
        });
    } else if !throttle_fields(fields.throttle_by)?.is_empty() {
        unverified.push(
            "trigger.throttling.fields is set without a duration: deploy does not enable \
             throttling, so none is modelled"
                .to_owned(),
        );
    }
    Ok((model, append_search))
}

/// `trigger.comparator` and `threshold`, of a result-count condition.
fn trigger(fields: &Fields<'_>) -> Result<Trigger, Unsupported> {
    let comparator = fields.comparator.ok_or_else(|| {
        Unsupported::Kind("trigger.comparator is required with a result-count condition".to_owned())
    })?;
    let comparator = match comparator.trim().to_ascii_lowercase().as_str() {
        "greater than" => Comparator::Gt,
        "less than" => Comparator::Lt,
        "equal to" => Comparator::Eq,
        "not equal to" => Comparator::Ne,
        "drops by" | "rises by" => {
            return Err(Unsupported::Kind(format!(
                "trigger.comparator {comparator:?} compares with the previous run's results, \
                 which a replay does not carry"
            )));
        }
        _ => {
            return Err(Unsupported::Kind(format!(
                "trigger.comparator {comparator:?} is not greater than, less than, equal to, not \
                 equal to, drops by or rises by"
            )));
        }
    };
    let threshold = fields
        .threshold
        .and_then(Json::as_i64)
        .ok_or_else(|| Unsupported::Kind("trigger.threshold is required".to_owned()))?;
    let threshold = u64::try_from(threshold)
        .map_err(|_| Unsupported::Kind(format!("trigger.threshold {threshold} is below zero")))?;
    Ok(Trigger {
        comparator,
        threshold,
    })
}

/// `alert.suppress.period`: a count and `s`, `m`, `h` or `d`; a bare count is
/// seconds.
fn suppress_period(text: &str) -> Result<Duration, Unsupported> {
    let bad = || {
        Unsupported::Kind(format!(
            "trigger.throttling.duration {text:?} must be a whole number followed by s, m, h or d"
        ))
    };
    let trimmed = text.trim();
    let digits_end = trimmed
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(trimmed.len());
    let (count, unit) = trimmed.split_at(digits_end);
    let count: u64 = count.parse().map_err(|_| bad())?;
    let seconds = match unit {
        "" | "s" => 1,
        "m" => 60,
        "h" => 3_600,
        "d" => 86_400,
        _ => return Err(bad()),
    };
    count
        .checked_mul(seconds)
        .map(Duration::from_secs)
        .ok_or_else(bad)
}

/// `trigger.throttling.fields`: names of the result fields that name a group.
fn throttle_fields(fields: Option<&Json>) -> Result<Vec<String>, Unsupported> {
    let Some(fields) = fields else {
        return Ok(Vec::new());
    };
    let Some(items) = fields.as_array() else {
        return Err(Unsupported::Kind(
            "trigger.throttling.fields is not a list of field names".to_owned(),
        ));
    };
    items
        .iter()
        .map(|item| {
            item.as_str().map(str::to_owned).ok_or_else(|| {
                Unsupported::Kind(
                    "trigger.throttling.fields is not a list of field names".to_owned(),
                )
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const MINUTE: Duration = Duration::from_mins(1);
    const HOUR: Duration = Duration::from_hours(1);
    const DAY: Duration = Duration::from_hours(24);

    fn run_with(block: &str, setup: &str) -> Result<Extracted, Unsupported> {
        extract(&Json::parse(block).unwrap(), &Json::parse(setup).unwrap())
    }

    fn run(block: &str) -> Result<Extracted, Unsupported> {
        run_with(block, "{}")
    }

    fn kind(result: Result<Extracted, Unsupported>) -> String {
        match result {
            Err(Unsupported::Kind(text)) => text,
            other => panic!("expected Unsupported::Kind, got {other:?}"),
        }
    }

    /// A block with the given `scheduling` and `trigger` bodies.
    fn block(scheduling: &str, trigger: &str) -> String {
        format!(r#"{{"query":"index=main","scheduling":{scheduling},"trigger":{trigger}}}"#)
    }

    fn schedule(scheduling: &str) -> Schedule {
        run(&block(scheduling, r#"{"type":"once"}"#))
            .unwrap()
            .schedule
    }

    fn model(trigger: &str) -> AlertModel {
        run(&block(
            r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
            trigger,
        ))
        .unwrap()
        .model
    }

    // ---- the paths

    #[test]
    fn every_path_is_read_in_one_function() {
        let value = Json::parse(
            r#"{"scheduling":{"type":"Real Time","schedule":{"cron":"c","frequency":"f"},
            "timerange":{"lookback":"l","earliest":"e","latest":"t"}},
            "trigger":{"condition":"d","comparator":"p","threshold":3,"custom_condition":"u",
            "type":"y","throttling":{"fields":["a"],"duration":"5m"}}}"#,
        )
        .unwrap();
        let fields = read(&value);
        assert_eq!(fields.kind, Some("Real Time"));
        assert_eq!(fields.cron, Some("c"));
        assert_eq!(fields.frequency, Some("f"));
        assert_eq!(fields.lookback, Some("l"));
        assert_eq!(fields.earliest, Some("e"));
        assert_eq!(fields.latest, Some("t"));
        assert_eq!(fields.condition, Some("d"));
        assert_eq!(fields.comparator, Some("p"));
        assert_eq!(fields.threshold, Some(&Json::Int(3)));
        assert_eq!(fields.custom_condition, Some("u"));
        assert_eq!(fields.trigger_type, Some("y"));
        assert_eq!(
            fields.throttle_by,
            Some(&Json::Array(vec![Json::Str("a".into())]))
        );
        assert_eq!(fields.throttle_duration, Some("5m"));
        assert_eq!(read(&Json::parse("{}").unwrap()), Fields::default());
        // A blank string and a null are not set.
        let blank = Json::parse(r#"{"scheduling":{"type":"  ","schedule":null}}"#).unwrap();
        assert_eq!(read(&blank), Fields::default());
    }

    // ---- the schedule

    #[test]
    fn a_frequency_is_an_interval_on_the_event_clock() {
        for (frequency, every) in [
            ("5m", 5 * MINUTE),
            ("2h", 2 * HOUR),
            ("1d", DAY),
            (" 30m ", 30 * MINUTE),
        ] {
            assert_eq!(
                schedule(&format!(
                    r#"{{"schedule":{{"frequency":"{frequency}"}},"timerange":{{"lookback":"1h"}}}}"#
                )),
                Schedule::interval(every, HOUR, Duration::ZERO, Clock::Event),
                "{frequency}"
            );
        }
    }

    #[test]
    fn a_cron_expression_is_a_cron_schedule_and_wins_over_a_frequency() {
        let got = schedule(
            r#"{"schedule":{"cron":"*/15 * * * *","frequency":"1d"},"timerange":{"lookback":"1h"}}"#,
        );
        assert_eq!(
            got,
            Schedule::Cron {
                expression: "*/15 * * * *".into(),
                zone: "UTC".into(),
                lookback: HOUR,
                delay: Duration::ZERO,
                clock: Clock::Event,
            }
        );
    }

    #[test]
    fn real_time_is_streaming_whatever_else_is_set() {
        for kind in ["Real Time", "real time", "REAL TIME", " Real Time "] {
            assert_eq!(
                schedule(&format!(
                    r#"{{"type":"{kind}","schedule":{{"cron":"* * * * *"}}}}"#
                )),
                Schedule::Streaming {
                    delay: Duration::ZERO,
                    clock: Clock::Event
                },
                "{kind}"
            );
        }
        // An rt earliest time is real time too.
        assert!(schedule(r#"{"timerange":{"earliest":"rt-5m","latest":"rt"}}"#).is_streaming());
        // A scheduled type is not.
        assert!(!schedule(
            r#"{"type":"Scheduled","schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#
        )
        .is_streaming());
        let got = run(&block(r#"{"type":"Real Time"}"#, r#"{"type":"once"}"#)).unwrap();
        assert_eq!(got.unverified.len(), 1);
        assert!(got.unverified[0].starts_with("a real-time search has no runs"));
    }

    #[test]
    fn a_real_time_search_is_one_alert_per_event_whatever_its_trigger_type() {
        // The simulator walks a streaming rule only per event: any other unit
        // counted no alert at all for a real-time search (a false `within`).
        for trigger in [r"{}", r#"{"type":"once"}"#, r#"{"type":"always"}"#] {
            let got = run(&block(r#"{"type":"Real Time"}"#, trigger)).unwrap();
            assert_eq!(got.model.unit, Unit::PerEvent, "{trigger}");
            assert!(got.schedule.is_streaming(), "{trigger}");
        }
        // An rt time modifier is real time too.
        let got = run(&block(
            r#"{"timerange":{"earliest":"rt-5m","latest":"rt"}}"#,
            r"{}",
        ))
        .unwrap();
        assert_eq!(got.model.unit, Unit::PerEvent);
        // A scheduled search keeps its own unit.
        let scheduled = block(
            r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
            r#"{"type":"once"}"#,
        );
        assert_eq!(run(&scheduled).unwrap().model.unit, Unit::PerRun);
    }

    #[test]
    fn a_real_time_trigger_is_not_applied_and_says_so() {
        let counted =
            r#"{"condition":"number of events","comparator":"greater than","threshold":5}"#;
        let got = run(&block(r#"{"type":"Real Time"}"#, counted)).unwrap();
        assert!(
            got.unverified
                .iter()
                .any(|line| line.starts_with("a real-time search's trigger condition")),
            "{:?}",
            got.unverified
        );
        // Throttling is kept: the simulator applies a suppression per event.
        let throttled = r#"{"throttling":{"fields":["host"],"duration":"1h"}}"#;
        let got = run(&block(r#"{"type":"Real Time"}"#, throttled)).unwrap();
        assert!(got.model.suppression.is_some());
        assert_eq!(got.unverified.len(), 1, "{:?}", got.unverified);
        // No trigger, nothing to say beyond the estimate.
        let got = run(&block(r#"{"type":"Real Time"}"#, r"{}")).unwrap();
        assert!(
            got.unverified
                .iter()
                .all(|line| !line.contains("trigger condition")),
            "{:?}",
            got.unverified
        );
        // A scheduled search applies its trigger: nothing is said.
        let scheduled = block(
            r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
            counted,
        );
        assert!(
            run(&scheduled)
                .unwrap()
                .unverified
                .iter()
                .all(|line| !line.contains("trigger condition"))
        );
    }

    #[test]
    fn a_search_with_no_schedule_or_no_span_is_unsupported() {
        assert_eq!(
            kind(run(&block(r#"{"timerange":{"lookback":"1h"}}"#, r"{}"))),
            "scheduling.schedule has neither cron nor frequency, so the search is not scheduled"
        );
        assert_eq!(
            kind(run(&block(r#"{"schedule":{"frequency":"1h"}}"#, r"{}"))),
            "scheduling.timerange has neither earliest nor lookback"
        );
        assert_eq!(
            kind(run(r#"{"query":"index=main"}"#)),
            "scheduling.timerange has neither earliest nor lookback"
        );
    }

    #[test]
    fn a_frequency_that_is_not_one_is_unsupported() {
        for bad in [
            "0m",
            "1w",
            "m",
            "xh",
            "-5m",
            "1.5h",
            "99999999999999999999d",
            "18446744073709551615d",
        ] {
            assert_eq!(
                kind(run(&block(
                    &format!(
                        r#"{{"schedule":{{"frequency":"{bad}"}},"timerange":{{"lookback":"1h"}}}}"#
                    ),
                    r"{}"
                ))),
                format!(
                    "scheduling.schedule.frequency {bad:?} must be a whole number of at least 1 followed by m, h or d"
                ),
                "{bad}"
            );
        }
    }

    // ---- what a run reads

    #[test]
    fn a_lookback_is_read_as_deploy_writes_it() {
        for (lookback, span) in [
            ("90m", 90 * MINUTE),
            ("1h", HOUR),
            ("2d", 2 * DAY),
            ("1m", MINUTE),
        ] {
            let got = schedule(&format!(
                r#"{{"schedule":{{"frequency":"1h"}},"timerange":{{"lookback":"{lookback}"}}}}"#
            ));
            assert_eq!(got.lookback(), span, "{lookback}");
            assert_eq!(got.delay(), Duration::ZERO, "{lookback}");
        }
    }

    /// `earliest` and `latest` are the span; `earliest` wins over `lookback`.
    #[test]
    fn earliest_and_latest_are_the_span_and_earliest_wins_over_lookback() {
        let got = schedule(
            r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"9h","earliest":"-70m","latest":"-10m"}}"#,
        );
        assert_eq!(
            got,
            Schedule::interval(HOUR, 60 * MINUTE, 10 * MINUTE, Clock::Event)
        );
        let got = schedule(
            r#"{"schedule":{"frequency":"1h"},"timerange":{"earliest":"-1d","latest":"now"}}"#,
        );
        assert_eq!(got.lookback(), DAY);
        assert_eq!(got.delay(), Duration::ZERO);
    }

    #[test]
    fn a_time_modifier_reads_each_unit_spelling() {
        for (text, seconds) in [
            ("-30s", 30),
            ("-30sec", 30),
            ("-30secs", 30),
            ("-30seconds", 30),
            ("-5m", 300),
            ("-5min", 300),
            ("-5mins", 300),
            ("-5minutes", 300),
            ("-2h", 7_200),
            ("-2hr", 7_200),
            ("-2hrs", 7_200),
            ("-2hours", 7_200),
            ("-1d", 86_400),
            ("-1day", 86_400),
            ("-3days", 259_200),
            ("-1w", 604_800),
            ("-2weeks", 1_209_600),
            ("-5M", 300),
            ("now", 0),
            ("NOW", 0),
            ("  -5m  ", 300),
            ("-0m", 0),
            ("-m", 60),
            ("-h", 3_600),
            ("-d", 86_400),
        ] {
            let mut unverified = Vec::new();
            assert_eq!(
                relative("p", text, &mut unverified).unwrap(),
                Relative {
                    span: Duration::from_secs(seconds),
                    future: false,
                    snapped: false
                },
                "{text}"
            );
            assert!(unverified.is_empty(), "{text}");
        }
    }

    /// A snap to a minute or second is not worth a note; any other is ignored
    /// and said so.
    #[test]
    fn a_snap_is_ignored_and_a_coarse_one_is_said() {
        let snapped = |text: &str| {
            let mut unverified = Vec::new();
            let got = relative("scheduling.timerange.earliest", text, &mut unverified).unwrap();
            (got.span, unverified)
        };
        assert_eq!(snapped("-70m@m"), (70 * MINUTE, Vec::new()));
        assert_eq!(snapped("-70m@s"), (70 * MINUTE, Vec::new()));
        let (span, notes) = snapped("-24h@h");
        assert_eq!(span, DAY);
        assert_eq!(
            notes,
            [
                "scheduling.timerange.earliest snaps to @h: the snap is ignored, and a run reads up \
              to a unit of it more or less than the span states"
            ]
        );
        assert_eq!(snapped("-7d@w1").1.len(), 1);
        assert_eq!(snapped("-1d@D").1.len(), 1);
        // A snap with nothing before it is an offset of zero.
        assert_eq!(snapped("@m"), (Duration::ZERO, Vec::new()));
        assert_eq!(snapped("@s"), (Duration::ZERO, Vec::new()));
        let (span, notes) = snapped("@h");
        assert_eq!(span, Duration::ZERO);
        assert_eq!(notes.len(), 1);
        assert!(notes[0].contains("snaps to @h"), "{notes:?}");
        // An offset with no count counts one.
        assert_eq!(snapped("-h@m"), (HOUR, Vec::new()));
        assert_eq!(snapped("-d@d").0, DAY);
    }

    #[test]
    fn a_time_modifier_that_is_not_a_span_is_unsupported() {
        let not_read = |text: &str, why: &str| {
            let mut unverified = Vec::new();
            assert_eq!(
                relative("p", text, &mut unverified),
                Err(Unsupported::Kind(format!(
                    "p {text:?} cannot be read as a span: {why}"
                ))),
                "{text}"
            );
        };
        not_read("", "it is not an offset from now");
        not_read("@", "what follows the snap is not read");
        not_read("@d+6h", "what follows the snap is not read");
        not_read("5m", "it is not an offset from now");
        not_read("1700000000", "it is not an offset from now");
        not_read("01/01/2026:00:00:00", "it is not an offset from now");
        not_read("-", "its unit is not s, m, h, d or w");
        not_read("-@h", "its unit is not s, m, h, d or w");
        not_read("-mon", "a month, quarter or year has no fixed length");
        not_read("-5", "its unit is not s, m, h, d or w");
        not_read("-5x", "its unit is not s, m, h, d or w");
        not_read("-1mon", "a month, quarter or year has no fixed length");
        not_read("-1q", "a month, quarter or year has no fixed length");
        not_read("-1y", "a month, quarter or year has no fixed length");
        not_read("-1mon@mon", "a month, quarter or year has no fixed length");
        not_read("-99999999999999999999d", "it is too long");
        not_read("-18446744073709551615w", "it is too long");
        not_read("-1d@d+2h", "what follows the snap is not read");
        not_read("-1d@", "what follows the snap is not read");
    }

    #[test]
    fn a_span_after_now_is_unsupported_naming_the_field() {
        assert_eq!(
            kind(run(&block(
                r#"{"schedule":{"frequency":"1h"},"timerange":{"earliest":"+5m"}}"#,
                r"{}"
            ))),
            "scheduling.timerange.earliest \"+5m\" is after the search runs"
        );
        assert_eq!(
            kind(run(&block(
                r#"{"schedule":{"frequency":"1h"},"timerange":{"earliest":"-1h","latest":"+5m"}}"#,
                r"{}"
            ))),
            "scheduling.timerange.latest \"+5m\" is after the search runs"
        );
    }

    /// `earliest` at or after `latest` reads nothing: unsupported, naming the fields.
    #[test]
    fn an_empty_or_inverted_span_is_unsupported() {
        for (earliest, latest) in [
            ("-5m", "-1h"),
            ("-1h", "-1h"),
            ("now", "now"),
            ("-0m", "now"),
            ("@d", "@d"),
        ] {
            let got = run(&block(
                &format!(
                    r#"{{"schedule":{{"frequency":"1h"}},"timerange":{{"earliest":"{earliest}","latest":"{latest}"}}}}"#
                ),
                r"{}",
            ));
            assert_eq!(
                kind(got),
                format!(
                    "scheduling.timerange.earliest {earliest:?} is not before scheduling.timerange.latest {latest:?}, so a run reads nothing"
                ),
                "{earliest}..{latest}"
            );
        }
        // One minute apart is a span.
        let got = schedule(
            r#"{"schedule":{"frequency":"1h"},"timerange":{"earliest":"-61m","latest":"-60m"}}"#,
        );
        assert_eq!(got.lookback(), MINUTE);
        assert_eq!(got.delay(), HOUR);
    }

    /// `latest: "@m"` ends where `-0m@m` and `now` do (#4483), and the usual
    /// "the whole hour (day) before" ranges read one unit.
    #[test]
    fn a_range_that_ends_at_a_bare_snap_is_read() {
        let range = |earliest: &str, latest: &str| {
            run(&block(
                &format!(
                    r#"{{"schedule":{{"frequency":"1h"}},"timerange":{{"earliest":"{earliest}","latest":"{latest}"}}}}"#
                ),
                r"{}",
            ))
            .unwrap()
        };
        let bare = range("-60m@m", "@m");
        assert_eq!(bare, range("-60m@m", "-0m@m"));
        assert_eq!(bare.schedule.lookback(), HOUR);
        assert_eq!(bare.schedule.delay(), Duration::ZERO);
        assert!(bare.unverified.is_empty(), "{:?}", bare.unverified);
        for (earliest, latest, read) in [("-1h@h", "@h", HOUR), ("-d@d", "@d", DAY)] {
            let got = range(earliest, latest);
            assert_eq!(got.schedule.lookback(), read, "{earliest}..{latest}");
            assert_eq!(got.schedule.delay(), Duration::ZERO, "{earliest}..{latest}");
            assert_eq!(got.unverified.len(), 2, "{:?}", got.unverified);
        }
    }

    /// Back to the last midnight is no fixed span, and is not called empty.
    #[test]
    fn a_range_that_starts_at_a_boundary_after_its_end_is_unsupported() {
        for (earliest, latest) in [("@d", "now"), ("-0d@d", "now"), ("@d", "-5m")] {
            let got = run(&block(
                &format!(
                    r#"{{"schedule":{{"frequency":"1h"}},"timerange":{{"earliest":"{earliest}","latest":"{latest}"}}}}"#
                ),
                r"{}",
            ));
            assert_eq!(
                kind(got),
                format!(
                    "scheduling.timerange.earliest {earliest:?} snaps to a boundary, so how much a run reads up to scheduling.timerange.latest {latest:?} differs from run to run"
                )
            );
        }
    }

    // ---- the tenant's skew and offset

    fn lookback_with(setup: &str, lookback: &str) -> Result<Duration, Unsupported> {
        run_with(
            &block(
                &format!(
                    r#"{{"schedule":{{"frequency":"1h"}},"timerange":{{"lookback":"{lookback}"}}}}"#
                ),
                r"{}",
            ),
            setup,
        )
        .map(|got| got.schedule.lookback())
    }

    #[test]
    fn the_tenants_skew_stretches_a_lookback_and_its_offset_moves_it() {
        // 60 min * 1.1 = 66.
        assert_eq!(
            lookback_with(r#"{"allow_skew":"10%"}"#, "1h"),
            Ok(66 * MINUTE)
        );
        assert_eq!(
            lookback_with(r#"{"allow_skew":0.1}"#, "1h"),
            Ok(66 * MINUTE)
        );
        assert_eq!(
            lookback_with(r#"{"allow_skew":"0.1"}"#, "1h"),
            Ok(66 * MINUTE)
        );
        // 60 min + 5.
        assert_eq!(
            lookback_with(r#"{"schedule_offset":5}"#, "1h"),
            Ok(65 * MINUTE)
        );
        assert_eq!(
            lookback_with(r#"{"schedule_offset":" 5 "}"#, "1h"),
            Ok(65 * MINUTE)
        );
        assert_eq!(
            lookback_with(r#"{"schedule_offset":-2}"#, "1h"),
            Ok(58 * MINUTE)
        );
        // Both: 60 * 1.1 + 5.
        assert_eq!(
            lookback_with(r#"{"allow_skew":"10%","schedule_offset":5}"#, "1h"),
            Ok(71 * MINUTE)
        );
        // Half to even: 5 * 1.1 = 5.5 is 6; 15 * 1.1 = 16.5 is 16.
        assert_eq!(
            lookback_with(r#"{"allow_skew":"10%"}"#, "5m"),
            Ok(6 * MINUTE)
        );
        assert_eq!(
            lookback_with(r#"{"allow_skew":"10%"}"#, "15m"),
            Ok(16 * MINUTE)
        );
        // A skew of 0, an empty one, and none are the lookback as it is.
        assert_eq!(lookback_with(r#"{"allow_skew":0}"#, "1h"), Ok(HOUR));
        assert_eq!(lookback_with(r#"{"allow_skew":""}"#, "1h"), Ok(HOUR));
        assert_eq!(lookback_with(r#"{"allow_skew":null}"#, "1h"), Ok(HOUR));
        assert_eq!(lookback_with("{}", "1h"), Ok(HOUR));
        assert_eq!(lookback_with("null", "1h"), Ok(HOUR));
    }

    /// An explicit `earliest` is the block's own: the tenant's skew and offset
    /// move only a `lookback`, as in deploy.
    #[test]
    fn the_skew_and_offset_do_not_move_an_explicit_earliest() {
        let got = run_with(
            &block(
                r#"{"schedule":{"frequency":"1h"},"timerange":{"earliest":"-1h"}}"#,
                r"{}",
            ),
            r#"{"allow_skew":"10%","schedule_offset":5}"#,
        )
        .unwrap();
        assert_eq!(got.schedule.lookback(), HOUR);
    }

    #[test]
    fn a_setting_that_deploy_refuses_is_unsupported() {
        assert_eq!(
            lookback_with(r#"{"allow_skew":"lots"}"#, "1h"),
            Err(Unsupported::Kind(
                "Splunk cannot compile this rule: allow_skew must be a number or a percentage, got \"lots\"".into()
            ))
        );
        assert_eq!(
            lookback_with(r#"{"schedule_offset":"soon"}"#, "1h"),
            Err(Unsupported::Kind(
                "Splunk cannot compile this rule: schedule_offset must be an integer, got \"soon\""
                    .into()
            ))
        );
        // An offset that takes the earliest time past the run.
        assert_eq!(
            lookback_with(r#"{"schedule_offset":-61}"#, "1h")
                .unwrap_err()
                .to_string(),
            "Splunk cannot compile this rule: lookback \"1h\" is -1 minutes once allow_skew and \
             schedule_offset apply: the earliest time cannot be after the search runs"
        );
        assert_eq!(
            lookback_with("{}", "1w").unwrap_err().to_string(),
            "Splunk cannot compile this rule: Time unit not supported by the Splunk earliest-time converter (expects m, h or d)"
        );
    }

    /// A tenant whose setup and block are multi-byte: nothing indexes into text.
    #[test]
    fn multi_byte_text_is_read_whole() {
        let got = run_with(
            r#"{"query":"index=日本語","scheduling":{"schedule":{"cron":"0 * * * *"},"timerange":{"lookback":"1h"}},"trigger":{"type":"once","throttling":{"fields":["ホスト","é"],"duration":"5m"}}}"#,
            r#"{"name":"テナント","allow_skew":"10%"}"#,
        )
        .unwrap();
        assert_eq!(got.schedule.lookback(), 66 * MINUTE);
        assert_eq!(
            got.model.suppression.unwrap().group_by,
            ["ホスト".to_owned(), "é".to_owned()]
        );
        // A multi-byte unit is not a unit, and does not split a character.
        assert_eq!(
            kind(run(&block(
                r#"{"schedule":{"frequency":"1é"},"timerange":{"lookback":"1h"}}"#,
                r"{}"
            ))),
            "scheduling.schedule.frequency \"1é\" must be a whole number of at least 1 followed by m, h or d"
        );
        let mut unverified = Vec::new();
        assert!(relative("p", "-5é", &mut unverified).is_err());
        assert!(relative("p", "é", &mut unverified).is_err());
        assert!(suppress_period("5é").is_err());
    }

    // ---- the alert model

    #[test]
    fn a_once_trigger_is_one_notable_per_run_and_any_other_is_one_per_result() {
        for kind in ["once", "Once", "ONCE", " once "] {
            assert_eq!(
                model(&format!(r#"{{"type":"{kind}"}}"#)).unit,
                Unit::PerRun,
                "{kind}"
            );
        }
        for kind in ["for_each", "per result", "onc"] {
            assert_eq!(
                model(&format!(r#"{{"type":"{kind}"}}"#)).unit,
                Unit::PerResult,
                "{kind}"
            );
        }
        // An unset type is once per search too: a deploy sets no `alert.digest_mode`
        // and Splunk's default is 1 (specs/backtest.md 1.10).
        assert_eq!(model("{}").unit, Unit::PerRun);
        assert_eq!(model(r#"{"type":null}"#).unit, Unit::PerRun);
    }

    #[test]
    fn an_unset_type_is_one_notable_per_run_and_says_nothing_is_unverified() {
        let scheduling = r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#;
        let unset = run(&block(scheduling, "{}")).unwrap();
        assert_eq!(unset.model.unit, Unit::PerRun);
        assert!(
            !unset
                .unverified
                .iter()
                .any(|note| note.starts_with("trigger.type")),
            "{:?}",
            unset.unverified
        );
        let each = run(&block(scheduling, r#"{"type":"for_each"}"#)).unwrap();
        assert_eq!(each.model.unit, Unit::PerResult);
    }

    #[test]
    fn each_comparator_is_its_own_with_the_threshold() {
        for (relation, comparator) in [
            ("greater than", Comparator::Gt),
            ("less than", Comparator::Lt),
            ("equal to", Comparator::Eq),
            ("not equal to", Comparator::Ne),
            ("Greater Than", Comparator::Gt),
        ] {
            for condition in ["number of events", "number of results"] {
                assert_eq!(
                    model(&format!(
                        r#"{{"condition":"{condition}","comparator":"{relation}","threshold":7}}"#
                    ))
                    .trigger,
                    Some(Trigger {
                        comparator,
                        threshold: 7
                    }),
                    "{condition} {relation}"
                );
            }
        }
        assert_eq!(
            model(r#"{"condition":"number of events","comparator":"greater than","threshold":0}"#)
                .trigger,
            Some(Trigger {
                comparator: Comparator::Gt,
                threshold: 0
            })
        );
    }

    #[test]
    fn always_and_no_condition_have_no_trigger() {
        assert_eq!(model(r#"{"condition":"always"}"#).trigger, None);
        assert_eq!(
            model(r#"{"condition":"Always","threshold":3}"#).trigger,
            None
        );
        assert_eq!(
            model(r#"{"threshold":3,"comparator":"greater than"}"#).trigger,
            None
        );
    }

    #[test]
    fn a_trigger_that_cannot_be_modelled_is_unsupported_and_says_why() {
        let bad = |trigger: &str| {
            kind(run(&block(
                r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
                trigger,
            )))
        };
        assert_eq!(
            bad(r#"{"condition":"number of hosts","comparator":"greater than","threshold":1}"#),
            "trigger.condition \"number of hosts\" counts distinct values, which a run's result count does not give"
        );
        assert_eq!(
            bad(r#"{"condition":"number of sources"}"#),
            "trigger.condition \"number of sources\" counts distinct values, which a run's result count does not give"
        );
        assert_eq!(
            bad(r#"{"condition":"sometimes"}"#),
            "trigger.condition \"sometimes\" is not always, number of events, number of hosts, number of sources or custom"
        );
        assert_eq!(
            bad(r#"{"condition":"number of events","threshold":1}"#),
            "trigger.comparator is required with a result-count condition"
        );
        assert_eq!(
            bad(r#"{"condition":"number of events","comparator":"drops by","threshold":1}"#),
            "trigger.comparator \"drops by\" compares with the previous run's results, which a replay does not carry"
        );
        assert_eq!(
            bad(r#"{"condition":"number of events","comparator":"rises by","threshold":1}"#),
            "trigger.comparator \"rises by\" compares with the previous run's results, which a replay does not carry"
        );
        assert_eq!(
            bad(r#"{"condition":"number of events","comparator":"about","threshold":1}"#),
            "trigger.comparator \"about\" is not greater than, less than, equal to, not equal to, drops by or rises by"
        );
        assert_eq!(
            bad(r#"{"condition":"number of events","comparator":"greater than"}"#),
            "trigger.threshold is required"
        );
        assert_eq!(
            bad(r#"{"condition":"number of events","comparator":"greater than","threshold":-1}"#),
            "trigger.threshold -1 is below zero"
        );
    }

    #[test]
    fn a_custom_condition_is_carried_as_the_search_to_append() {
        let got = run(&block(
            r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
            r#"{"condition":"custom","custom_condition":"  search count > 5  ","comparator":"greater than","threshold":1}"#,
        ))
        .unwrap();
        assert_eq!(got.append_search.as_deref(), Some("search count > 5"));
        // A custom condition replaces the count's trigger.
        assert_eq!(got.model.trigger, None);
        assert_eq!(
            kind(run(&block(
                r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
                r#"{"condition":"custom"}"#,
            ))),
            "trigger.condition is custom but trigger.custom_condition is not set"
        );
        // Splunk applies it only to a custom condition.
        let got = run(&block(
            r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
            r#"{"condition":"number of events","comparator":"greater than","threshold":1,"custom_condition":"search x"}"#,
        ))
        .unwrap();
        assert_eq!(got.append_search, None);
        assert_eq!(model("{}").trigger, None);
    }

    #[test]
    fn throttling_suppresses_per_group_for_its_duration() {
        let throttled = |throttling: &str| {
            model(&format!(r#"{{"type":"once","throttling":{throttling}}}"#)).suppression
        };
        assert_eq!(
            throttled(r#"{"fields":["host","user"],"duration":"1h"}"#),
            Some(Suppression {
                duration: HOUR,
                group_by: vec!["host".into(), "user".into()]
            })
        );
        // No fields: the whole search.
        assert_eq!(
            throttled(r#"{"duration":"5m"}"#),
            Some(Suppression {
                duration: 5 * MINUTE,
                group_by: Vec::new()
            })
        );
        assert_eq!(
            throttled(r#"{"duration":"90s","fields":[]}"#),
            Some(Suppression {
                duration: Duration::from_secs(90),
                group_by: Vec::new()
            })
        );
        assert_eq!(throttled(r#"{"duration":"2d"}"#).unwrap().duration, 2 * DAY);
        assert_eq!(
            throttled(r#"{"duration":"300"}"#).unwrap().duration,
            5 * MINUTE
        );
        // The group's columns are the model's columns.
        let got = model(r#"{"throttling":{"fields":["host"],"duration":"1h"}}"#);
        assert_eq!(got.columns(), ["host".to_owned()]);
        // Without a duration deploy sends no throttling.
        assert_eq!(throttled(r#"{"fields":["host"]}"#), None);
        assert_eq!(throttled("{}"), None);
        assert_eq!(model(r#"{"type":"once"}"#).suppression, None);
    }

    #[test]
    fn throttling_fields_without_a_duration_are_said() {
        let got = run(&block(
            r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
            r#"{"type":"once","throttling":{"fields":["host"]}}"#,
        ))
        .unwrap();
        assert_eq!(got.unverified.len(), 1);
        assert!(
            got.unverified[0].starts_with("trigger.throttling.fields is set without a duration")
        );
        let got = run(&block(
            r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
            r#"{"type":"once","throttling":{"fields":[]}}"#,
        ))
        .unwrap();
        assert!(
            !got.unverified
                .iter()
                .any(|note| note.starts_with("trigger.throttling"))
        );
    }

    #[test]
    fn a_throttling_that_cannot_be_read_is_unsupported() {
        let bad = |throttling: &str| {
            kind(run(&block(
                r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
                &format!(r#"{{"type":"once","throttling":{throttling}}}"#),
            )))
        };
        for duration in [
            "soon",
            "5w",
            "-5m",
            "m",
            "5 m",
            "99999999999999999999s",
            "18446744073709551615d",
        ] {
            assert_eq!(
                bad(&format!(r#"{{"duration":"{duration}"}}"#)),
                format!(
                    "trigger.throttling.duration {duration:?} must be a whole number followed by s, m, h or d"
                ),
                "{duration}"
            );
        }
        assert_eq!(
            bad(r#"{"fields":"host","duration":"5m"}"#),
            "trigger.throttling.fields is not a list of field names"
        );
        assert_eq!(
            bad(r#"{"fields":["host",3],"duration":"5m"}"#),
            "trigger.throttling.fields is not a list of field names"
        );
    }

    #[test]
    fn the_model_has_no_cap_dedup_guardrail_or_correlation() {
        let got = model(r#"{"type":"once"}"#);
        assert_eq!(got, AlertModel::new(Unit::PerRun));
    }

    #[test]
    fn the_cron_zone_is_said_and_a_frequency_has_none() {
        let cron = run(&block(
            r#"{"schedule":{"cron":"0 * * * *"},"timerange":{"lookback":"1h"}}"#,
            r#"{"type":"once"}"#,
        ))
        .unwrap();
        assert_eq!(cron.unverified.len(), 1);
        assert!(cron.unverified[0].starts_with("the cron expression is read in UTC"));
        let interval = run(&block(
            r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
            r#"{"type":"once"}"#,
        ))
        .unwrap();
        assert_eq!(interval.unverified, Vec::<String>::new());
        assert_eq!(interval.retention, None);
        assert_eq!(interval.source_note, None);
        assert_eq!(interval.not_counted, None);
    }
}
