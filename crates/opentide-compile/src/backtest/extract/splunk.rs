//! Splunk Enterprise Security: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms; RFC 0023 A.3), read
//! from the saved search a deploy writes for it.
//!
//! Nothing here reads the block's `scheduling`, `trigger` or `advanced`: the
//! settings are [`deployed_run_settings`]', which `compile` builds its writes
//! with, so what is replayed is what runs (#4687). A second reading of the block
//! modelled `frequency: 45m` as a run every 45 minutes, where deploy sends
//! `*/45 * * * *`, which runs at `:00` and `:45`, and read nothing of
//! `advanced`, whose keys win over the block's.
//!
//! The schedule is `cron_schedule`, a frequency's included; the read span is
//! `dispatch.earliest_time` to `dispatch.latest_time`, the tenant's skew and
//! offset applied. An `rt` window (`scheduling.type = "Real Time"`) is
//! streaming, which is estimated.
//!
//! The alert model is `alert_type`, `alert_comparator` and `alert_threshold` per
//! run, `alert.digest_mode` (1, Splunk's default, for one notable per run, else
//! one per result), `alert.suppress` per group of `alert.suppress.fields`, and a
//! custom `alert_condition` carried as the search to append
//! ([`Extracted::append_search`]).
//!
//! A message names a setting as the author wrote it: the block's field, or
//! `advanced."<key>"` ([`Deployed::path`]).

use std::time::Duration;

use opentide_lower::alert::{
    Alert, Calendar, Count, Grammar, Schedule as Timing, Setting, Stops, Suppression as Quiet,
    Unit as Of, When,
};
use opentide_lower::form::Unknown;
use opentide_lower::words::TriggerOp;

use super::{Extracted, Read, Unsupported, no_key};
use crate::Json;
use crate::backtest::level::Level;
use crate::backtest::schedule::Clock;
#[cfg(test)]
use crate::backtest::{
    alert_model::{AlertModel, Comparator, Suppression, Trigger, Unit},
    schedule::Schedule,
};
use crate::deploy::send_time;
use crate::json::Object;
use crate::splunk::deployed_run_settings;

const EARLIEST: &str = "dispatch.earliest_time";
const LATEST: &str = "dispatch.latest_time";

/// Settings only `advanced` can hold that change what a run reads, and that no
/// replay applies: a rule that sets one is unsupported, not counted without it.
const NOT_REPLAYED: [&str; 2] = ["dispatch.index_earliest", "dispatch.index_latest"];

/// The saved search a deploy writes, as far as a backtest reads it, and the
/// block, for the names of its fields.
struct Deployed<'a> {
    settings: Object,
    block: &'a Json,
}

impl Deployed<'_> {
    /// The setting `key` as Splunk receives it, its text; `None` when the deploy
    /// does not send it, or sends it empty.
    fn get(&self, key: &str) -> Option<String> {
        self.settings
            .get(key)
            .map(Json::to_text)
            .filter(|text| !text.trim().is_empty())
    }

    /// The setting `key` as a switch, as Splunk stores its text; `None` when the
    /// deploy does not send it.
    fn switch(&self, key: &str) -> Option<bool> {
        self.get(key).map(|text| {
            matches!(
                text.trim().to_ascii_lowercase().as_str(),
                "1" | "t" | "true" | "yes"
            )
        })
    }

    /// Whether `advanced` sets `key`.
    fn is_advanced(&self, key: &str) -> bool {
        self.block
            .get("advanced")
            .is_some_and(|advanced| advanced.get(key).is_some())
    }

    /// Where the rule says `key`: `advanced`, which wins, else the block's `field`.
    fn path(&self, key: &str, field: &str) -> String {
        if self.is_advanced(key) {
            format!("advanced.{key:?}")
        } else {
            field.to_owned()
        }
    }

    /// [`Self::path`] of the earliest time a run reads from.
    fn earliest_path(&self) -> String {
        self.path(EARLIEST, "scheduling.timerange.earliest")
    }

    /// [`Self::path`] of the latest time a run reads to.
    fn latest_path(&self) -> String {
        self.path(LATEST, "scheduling.timerange.latest")
    }
}

/// The schedule and alert model of `block`, the Splunk block of the rule
/// `rule_uuid` as `modifiers::rule_for_tenant` returns it for a tenant, with that
/// tenant's `setup` (`frequency_scheduling`, `allow_skew` and `schedule_offset`
/// change what deploy writes).
pub(super) fn read(
    rule_uuid: &str,
    block: &Json,
    tenant_setup: &Json,
) -> Result<Read, Unsupported> {
    let deployed = Deployed {
        settings: deployed_run_settings(rule_uuid, block, tenant_setup)
            .map_err(|error| Unsupported::Kind(error.to_string()))?,
        block,
    };
    if let Some(key) = NOT_REPLAYED
        .into_iter()
        .find(|key| deployed.get(key).is_some())
    {
        return Err(Unsupported::Kind(format!(
            "advanced.{key:?} bounds what a run reads by index time, which is not replayed, so \
             the count would not be the saved search's"
        )));
    }
    if deployed.is_advanced("disabled") && deployed.switch("disabled") == Some(true) {
        return Err(Unsupported::Kind(
            "advanced.\"disabled\" turns the saved search off, so it never runs".to_owned(),
        ));
    }
    let mut unverified = Vec::new();

    let real_time = |key: &str| deployed.get(key).is_some_and(|text| is_real_time(&text));
    let mut missing = Vec::new();
    let timing = if real_time(EARLIEST) || real_time(LATEST) {
        unverified.push(
            "a real-time search has no runs: each matching event is modelled as raised at its own \
             time, which estimates it"
                .to_owned(),
        );
        missing.push("the rolling window of a real-time search".to_owned());
        Timing::new(When::Stream, None)
    } else {
        scheduled(&deployed, &mut unverified, &mut missing)?
    };

    let (mut alert, append_search) = alert_of(&deployed, timing, &mut unverified)?;
    if append_search.is_some() {
        missing.push("the custom trigger condition, a search over a run's results".to_owned());
    }
    if matches!(alert.schedule.when, When::Stream) {
        // A real-time search has no runs, and the simulator walks a streaming
        // rule only when its unit is per event: with any other unit it has
        // nothing to walk and counts no alert, so a real-time rule over its
        // budget would read `within` with 0 alerts.
        alert.unit = Of::Event;
        if alert.trigger.is_some() || append_search.is_some() {
            unverified.push(
                "a real-time search's trigger condition counts results in its rolling window, \
                 which has no runs to count in: it is not applied, so every matching event is \
                 an alert, which can only count more"
                    .to_owned(),
            );
        }
    }

    let level = Level {
        missing,
        ..Level::new(alert, Clock::Event)
    };
    Ok(Read {
        extracted: Extracted {
            schedule: level.schedule(),
            model: level.model(),
            retention: None,
            source_note: None,
            unverified,
            not_counted: None,
            append_search,
            scope: Vec::new(),
            reads_tenant_default: false,
        },
        level,
    })
}

/// A real-time time modifier: `rt`, `rt-5m`.
fn is_real_time(text: &str) -> bool {
    text.trim().to_ascii_lowercase().starts_with("rt")
}

/// A scheduled search: when its cron expression runs it, and what each run
/// reads.
fn scheduled(
    deployed: &Deployed<'_>,
    unverified: &mut Vec<String>,
    missing: &mut Vec<String>,
) -> Result<Timing, Unsupported> {
    let read = unverified.len();
    let (lookback, delay) = span(deployed, unverified)?;
    // What it says is of a snap, which the runs, each on a whole minute, do not
    // make true by themselves.
    missing.extend(unverified.iter().skip(read).cloned());
    let Some(cron) = deployed
        .get("cron_schedule")
        .filter(|_| deployed.switch("is_scheduled") == Some(true))
    else {
        return Err(Unsupported::Kind(
            if deployed.is_advanced("cron_schedule") || deployed.is_advanced("is_scheduled") {
                "advanced leaves the saved search without a schedule: it runs only with \
                 is_scheduled on and a cron_schedule"
            } else {
                "scheduling.schedule has neither cron nor frequency, so the search is not scheduled"
            }
            .to_owned(),
        ));
    };
    unverified.push(
        "the cron expression is read in UTC: Splunk reads it in the search head's time zone"
            .to_owned(),
    );
    // Under `frequency_scheduling = "current"` a deploy writes the time it is
    // sent at, which no backtest knows: it moves the runs, not how many there are.
    let (minute, hour) = (send_time("minute"), send_time("hour"));
    if cron.contains(&minute) || cron.contains(&hour) {
        missing.push("the minute and hour of the deploy, which its runs are at".to_owned());
        unverified.push(
            "frequency_scheduling is current, so a deploy writes the minute and hour it is sent \
             at: the runs are modelled from 00:00"
                .to_owned(),
        );
    }
    let times = Calendar {
        grammar: Grammar::Cron,
        text: cron.trim().replace(&minute, "0").replace(&hour, "0"),
        zone: Err((
            Unknown::new(
                "splunk::cron_zone",
                "Splunk reads a cron expression in the search head's time zone, which the saved \
                 search does not name.",
            ),
            "UTC".to_owned(),
        )),
        start: None,
    };
    let mut timing = Timing::new(When::Times(times), Some(Setting::rule(lookback)));
    timing.delay = Some(Setting::rule(delay));
    Ok(timing)
}

/// What each run reads: the span it covers (`earliest` less `latest`, the
/// lookback), and how long before the run the read ends (`latest`, the delay).
///
/// A `lookback` is an earliest time by then, stretched by the tenant's skew and
/// moved by its offset.
fn span(
    deployed: &Deployed<'_>,
    unverified: &mut Vec<String>,
) -> Result<(Duration, Duration), Unsupported> {
    let Some(earliest) = deployed.get(EARLIEST) else {
        return Err(Unsupported::Kind(
            "scheduling.timerange has neither earliest nor lookback".to_owned(),
        ));
    };
    let latest = deployed.get(LATEST);
    let (earliest_path, latest_path) = (deployed.earliest_path(), deployed.latest_path());
    let lookback = relative(&earliest_path, &earliest, unverified)?;
    let delay = match &latest {
        None => Relative::default(),
        Some(latest) => relative(&latest_path, latest, unverified)?,
    };
    let shown = latest.as_deref().unwrap_or("now");
    if lookback.future {
        return Err(Unsupported::Kind(format!(
            "{earliest_path} {earliest:?} is after the search runs"
        )));
    }
    if delay.future {
        return Err(Unsupported::Kind(format!(
            "{latest_path} {shown:?} is after the search runs"
        )));
    }
    // A run reads `[t - delay - lookback, t - delay)`: `earliest` is `delay +
    // lookback` back and `latest` is `delay` back.
    let read = lookback
        .span
        .checked_sub(delay.span)
        .filter(|read| !read.is_zero());
    let Some(read) = read else {
        if lookback.snapped && latest.as_deref() != Some(earliest.as_str()) {
            return Err(Unsupported::Kind(format!(
                "{earliest_path} {earliest:?} snaps to a boundary, so how much a run reads up to \
                 {latest_path} {shown:?} differs from run to run"
            )));
        }
        return Err(Unsupported::Kind(format!(
            "{earliest_path} {earliest:?} is not before {latest_path} {shown:?}, so a run reads \
             nothing"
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

/// The alert level, and the search to append to the replayed one.
fn alert_of(
    deployed: &Deployed<'_>,
    timing: Timing,
    unverified: &mut Vec<String>,
) -> Result<(Alert, Option<String>), Unsupported> {
    // One notable per run that returns a result, or one per result; a deploy
    // that sends no `alert.digest_mode` leaves Splunk's default of 1
    // (specs/backtest.md 1.10).
    let unit = if deployed.switch("alert.digest_mode").unwrap_or(true) {
        Of::Run
    } else {
        Of::Row
    };
    let mut alert = Alert::new(timing, unit);
    let mut append_search = None;

    let written = deployed.get("alert_type").unwrap_or_default();
    let path = deployed.path("alert_type", "trigger.condition");
    match written.trim().to_ascii_lowercase().as_str() {
        "" | "always" => {}
        "number of events" | "number of results" => {
            alert.trigger = Some(trigger(deployed)?);
        }
        "custom" => {
            append_search = Some(
                deployed
                    .get("alert_condition")
                    .ok_or_else(|| {
                        Unsupported::Kind(format!(
                            "{path} is custom but trigger.custom_condition is not set"
                        ))
                    })?
                    .trim()
                    .to_owned(),
            );
        }
        other @ ("number of hosts" | "number of sources") => {
            return Err(Unsupported::Kind(format!(
                "{path} {other:?} counts distinct values, which a run's result count does not give"
            )));
        }
        _ => {
            return Err(Unsupported::Kind(format!(
                "{path} {written:?} is not always, number of events, number of hosts, number of \
                 sources or custom"
            )));
        }
    }

    let fields = suppress_fields(deployed);
    match deployed.switch("alert.suppress") {
        Some(true) => {
            let path = deployed.path("alert.suppress.period", "trigger.throttling.duration");
            let period = deployed.get("alert.suppress.period").ok_or_else(|| {
                Unsupported::Kind(format!("{path} is required with alert.suppress on"))
            })?;
            alert.suppression = Some(Quiet {
                lasts: Setting::rule(suppress_period(&path, &period)?),
                by: fields,
                missing_key: Err(no_key("splunk", "Splunk")),
                stops: Stops::Alert,
            });
        }
        None if !fields.is_empty() => unverified.push(format!(
            "{} is set without a duration: deploy does not enable throttling, so none is modelled",
            deployed.path("alert.suppress.fields", "trigger.throttling.fields")
        )),
        Some(false) | None => {}
    }
    Ok((alert, append_search))
}

/// `alert_comparator` and `alert_threshold`, of a result-count condition.
fn trigger(deployed: &Deployed<'_>) -> Result<(TriggerOp, Setting<Count>), Unsupported> {
    let path = deployed.path("alert_comparator", "trigger.comparator");
    let comparator = deployed.get("alert_comparator").ok_or_else(|| {
        Unsupported::Kind(format!("{path} is required with a result-count condition"))
    })?;
    let comparator = match comparator.trim().to_ascii_lowercase().as_str() {
        "greater than" => TriggerOp::Gt,
        "less than" => TriggerOp::Lt,
        "equal to" => TriggerOp::Eq,
        "not equal to" => TriggerOp::Ne,
        "drops by" | "rises by" => {
            return Err(Unsupported::Kind(format!(
                "{path} {comparator:?} compares with the previous run's results, which a replay \
                 does not carry"
            )));
        }
        _ => {
            return Err(Unsupported::Kind(format!(
                "{path} {comparator:?} is not greater than, less than, equal to, not equal to, \
                 drops by or rises by"
            )));
        }
    };
    let path = deployed.path("alert_threshold", "trigger.threshold");
    let written = deployed
        .get("alert_threshold")
        .ok_or_else(|| Unsupported::Kind(format!("{path} is required")))?;
    let threshold = written
        .trim()
        .parse::<i64>()
        .map_err(|_| Unsupported::Kind(format!("{path} {written:?} is not a whole number")))?;
    let threshold = u64::try_from(threshold)
        .map_err(|_| Unsupported::Kind(format!("{path} {threshold} is below zero")))?;
    Ok((comparator, Setting::rule(Count(threshold))))
}

/// `alert.suppress.period`, the value of `path`: a count and `s`, `m`, `h` or
/// `d`; a bare count is seconds.
fn suppress_period(path: &str, text: &str) -> Result<Duration, Unsupported> {
    let bad = || {
        Unsupported::Kind(format!(
            "{path} {text:?} must be a whole number followed by s, m, h or d"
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

/// `alert.suppress.fields`: the names of the result fields that name a group,
/// a list separated by commas.
fn suppress_fields(deployed: &Deployed<'_>) -> Vec<String> {
    deployed
        .get("alert.suppress.fields")
        .unwrap_or_default()
        .split(',')
        .map(str::trim)
        .filter(|field| !field.is_empty())
        .map(str::to_owned)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn extract(
        rule_uuid: &str,
        block: &Json,
        tenant_setup: &Json,
    ) -> Result<Extracted, Unsupported> {
        read(rule_uuid, block, tenant_setup).map(|read| read.extracted)
    }

    const MINUTE: Duration = Duration::from_mins(1);
    const HOUR: Duration = Duration::from_hours(1);
    const DAY: Duration = Duration::from_hours(24);

    /// The rule's own minute and hour are 9 past 5
    /// (`crate::splunk::rule_minute_and_hour`).
    const UUID: &str = "11111111-2222-4333-8444-555555555555";

    /// The block with the `status` every deployed block has.
    fn run_with(block: &str, setup: &str) -> Result<Extracted, Unsupported> {
        let mut block = Json::parse(block).unwrap();
        if let Json::Object(members) = &mut block {
            members.insert("status".into(), "RELEASE".into());
        }
        extract(UUID, &block, &Json::parse(setup).unwrap())
    }

    fn cron(expression: &str, lookback: Duration, delay: Duration) -> Schedule {
        Schedule::Cron {
            expression: expression.into(),
            zone: "UTC".into(),
            lookback,
            delay,
            clock: Clock::Event,
        }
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

    // ---- the saved search deploy writes

    /// A frequency runs when the cron deploy sends for it does, at the rule's
    /// own minute and hour.
    #[test]
    fn a_frequency_is_the_cron_deploy_sends() {
        for (frequency, expression) in [
            ("5m", "*/5 * * * *"),
            ("45m", "*/45 * * * *"),
            ("90m", "*/90 * * * *"),
            ("2h", "9 */2 * * *"),
            ("1d", "9 5 */1 * *"),
        ] {
            assert_eq!(
                schedule(&format!(
                    r#"{{"schedule":{{"frequency":"{frequency}"}},"timerange":{{"lookback":"1h"}}}}"#
                )),
                cron(expression, HOUR, Duration::ZERO),
                "{frequency}"
            );
        }
    }

    /// `45m` ran 32 times a day in a backtest and 48 on the tenant (#4687).
    #[test]
    fn a_frequency_that_does_not_divide_its_hour_or_day_runs_as_often_as_deployed() {
        use crate::backtest::Window;
        let window = Window::new(
            "2026-12-01T00:00:00Z".parse().unwrap(),
            "2026-12-02T00:00:00Z".parse().unwrap(),
        )
        .unwrap();
        for (frequency, runs) in [("45m", 48), ("40m", 48), ("5h", 5), ("7h", 4), ("15m", 96)] {
            let got = schedule(&format!(
                r#"{{"schedule":{{"frequency":"{frequency}"}},"timerange":{{"lookback":"1h"}}}}"#
            ));
            assert_eq!(
                got.runs(&window, Duration::ZERO).unwrap().len(),
                runs,
                "{frequency}"
            );
        }
    }

    /// The tenant's `frequency_scheduling`, as deploy reads it: `custom` needs a
    /// `custom_time`, which wins in any mode, and `current` is the send's time,
    /// which is modelled from 00:00 and said.
    #[test]
    fn a_frequency_follows_the_tenants_scheduling_mode() {
        let daily = |schedule: &str, setup: &str| {
            run_with(
                &block(
                    &format!(r#"{{"schedule":{schedule},"timerange":{{"lookback":"1d"}}}}"#),
                    "{}",
                ),
                setup,
            )
        };
        let current = r#"{"frequency_scheduling":"current"}"#;
        let got = daily(r#"{"frequency":"1d"}"#, current).unwrap();
        assert_eq!(got.schedule, cron("0 0 */1 * *", DAY, Duration::ZERO));
        assert!(
            got.unverified
                .iter()
                .any(|line| line.starts_with("frequency_scheduling is current")),
            "{:?}",
            got.unverified
        );
        // Minutes hold nothing of the send's time.
        let got = daily(r#"{"frequency":"30m"}"#, current).unwrap();
        assert_eq!(got.schedule, cron("*/30 * * * *", DAY, Duration::ZERO));
        assert_eq!(got.unverified.len(), 1, "{:?}", got.unverified);
        for setup in [current, "{}", r#"{"frequency_scheduling":"custom"}"#] {
            let got = daily(r#"{"frequency":"1d","custom_time":"09h15"}"#, setup).unwrap();
            assert_eq!(got.schedule, cron("15 09 */1 * *", DAY, Duration::ZERO));
        }
        assert!(
            kind(daily(
                r#"{"frequency":"1d"}"#,
                r#"{"frequency_scheduling":"custom"}"#
            ))
            .contains("custom time")
        );
    }

    fn advanced(table: &str, trigger: &str) -> Result<Extracted, Unsupported> {
        run(&format!(
            r#"{{"query":"index=main","scheduling":{{"schedule":{{"frequency":"1h"}},"timerange":{{"lookback":"1h"}}}},"trigger":{trigger},"advanced":{table}}}"#
        ))
    }

    /// `advanced` is sent last, so what it sets is what is replayed (#4687).
    #[test]
    fn advanced_wins_over_the_blocks_fields() {
        let got = advanced(
            r#"{"cron_schedule":"*/10 * * * *","dispatch.earliest_time":"-20m","dispatch.latest_time":"-5m"}"#,
            "{}",
        )
        .unwrap();
        assert_eq!(got.schedule, cron("*/10 * * * *", 15 * MINUTE, 5 * MINUTE));

        let counted = r#"{"condition":"number of events","comparator":"greater than","threshold":1,"type":"once","throttling":{"fields":["host"],"duration":"1h"}}"#;
        let got = advanced(
            r#"{"alert_comparator":"less than","alert_threshold":5,"alert.digest_mode":false,"alert.suppress.period":"2h","alert.suppress.fields":"user, src"}"#,
            counted,
        )
        .unwrap()
        .model;
        assert_eq!(
            got.trigger,
            Some(Trigger {
                comparator: Comparator::Lt,
                threshold: 5
            })
        );
        assert_eq!(got.unit, Unit::PerResult);
        assert_eq!(
            got.suppression,
            Some(Suppression {
                duration: 2 * HOUR,
                group_by: vec!["user".into(), "src".into()]
            })
        );

        let got = advanced(
            r#"{"alert.suppress":"0","alert_type":"custom","alert_condition":"search count > 3"}"#,
            counted,
        )
        .unwrap();
        assert_eq!(got.model.suppression, None);
        assert_eq!(got.model.trigger, None);
        assert_eq!(got.append_search.as_deref(), Some("search count > 3"));

        for on in ["1", "true", "T", "yes"] {
            let table = format!(r#"{{"alert.digest_mode":"{on}"}}"#);
            let got = advanced(&table, r#"{"type":"for_each"}"#).unwrap();
            assert_eq!(got.model.unit, Unit::PerRun, "{on}");
        }
        assert!(
            advanced(
                r#"{"dispatch.earliest_time":"rt-5m","dispatch.latest_time":"rt"}"#,
                "{}"
            )
            .unwrap()
            .schedule
            .is_streaming()
        );
    }

    /// A value `advanced` sets is refused under the name the author wrote it.
    #[test]
    fn a_refusal_names_the_advanced_key_that_set_the_value() {
        let counted =
            r#"{"condition":"number of events","comparator":"greater than","threshold":1}"#;
        for (table, trigger, text) in [
            (
                r#"{"dispatch.earliest_time":"yesterday"}"#,
                "{}",
                "advanced.\"dispatch.earliest_time\" \"yesterday\" cannot be read as a span: it is not an offset from now",
            ),
            (
                r#"{"dispatch.latest_time":"+5m"}"#,
                "{}",
                "advanced.\"dispatch.latest_time\" \"+5m\" is after the search runs",
            ),
            (
                r#"{"alert_threshold":"5%"}"#,
                counted,
                "advanced.\"alert_threshold\" \"5%\" is not a whole number",
            ),
            (
                r#"{"alert_comparator":null}"#,
                counted,
                "advanced.\"alert_comparator\" is required with a result-count condition",
            ),
            (
                r#"{"alert.suppress":true}"#,
                "{}",
                "trigger.throttling.duration is required with alert.suppress on",
            ),
            (
                r#"{"cron_schedule":null}"#,
                "{}",
                "advanced leaves the saved search without a schedule: it runs only with is_scheduled on and a cron_schedule",
            ),
            (
                r#"{"is_scheduled":false}"#,
                "{}",
                "advanced leaves the saved search without a schedule: it runs only with is_scheduled on and a cron_schedule",
            ),
            (
                r#"{"disabled":true}"#,
                "{}",
                "advanced.\"disabled\" turns the saved search off, so it never runs",
            ),
            (
                r#"{"dispatch.index_earliest":"-15m"}"#,
                "{}",
                "advanced.\"dispatch.index_earliest\" bounds what a run reads by index time, which is not replayed, so the count would not be the saved search's",
            ),
            (
                r#"{"dispatch.index_latest":"now"}"#,
                "{}",
                "advanced.\"dispatch.index_latest\" bounds what a run reads by index time, which is not replayed, so the count would not be the saved search's",
            ),
        ] {
            assert_eq!(kind(advanced(table, trigger)), text, "{table}");
        }
        // Switched off, or empty, it is not set.
        assert!(advanced(r#"{"disabled":false,"dispatch.index_earliest":null}"#, "{}").is_ok());
    }

    /// A cron in `advanced` beside no `scheduling` is stored but not scheduled:
    /// deploy sends `is_scheduled` only for a block that has a schedule.
    #[test]
    fn an_advanced_cron_with_no_scheduling_is_not_scheduled() {
        let table = |extra: &str| {
            run(&format!(
                r#"{{"query":"index=main","advanced":{{"cron_schedule":"0 * * * *","dispatch.earliest_time":"-1h"{extra}}}}}"#
            ))
        };
        assert!(kind(table("")).starts_with("advanced leaves the saved search without"));
        assert_eq!(
            table(r#","is_scheduled":1"#).unwrap().schedule,
            cron("0 * * * *", HOUR, Duration::ZERO)
        );
    }

    // ---- the schedule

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
        for kind in ["Real Time", "real time", "REAL TIME"] {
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
        let not_a_count =
            |bad: &str| format!("frequency {bad:?} must be a whole number followed by m, h or d");
        for (bad, why) in [
            (
                "0m",
                "frequency \"0m\" must be at least 1 followed by m, h or d".to_owned(),
            ),
            (
                "1w",
                "Time unit not supported by the crontab converter (expects m, h or d)".to_owned(),
            ),
            ("m", not_a_count("m")),
            ("xh", not_a_count("xh")),
            ("-5m", not_a_count("-5m")),
            ("1.5h", not_a_count("1.5h")),
            (
                "99999999999999999999d",
                not_a_count("99999999999999999999d"),
            ),
        ] {
            assert_eq!(
                kind(run(&block(
                    &format!(
                        r#"{{"schedule":{{"frequency":"{bad}"}},"timerange":{{"lookback":"1h"}}}}"#
                    ),
                    r"{}"
                ))),
                format!("Splunk cannot compile this rule: {why}"),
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
        assert_eq!(got, cron("9 */1 * * *", 60 * MINUTE, 10 * MINUTE));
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
        // Only the cron's zone.
        assert_eq!(bare.unverified.len(), 1, "{:?}", bare.unverified);
        for (earliest, latest, read) in [("-1h@h", "@h", HOUR), ("-d@d", "@d", DAY)] {
            let got = range(earliest, latest);
            assert_eq!(got.schedule.lookback(), read, "{earliest}..{latest}");
            assert_eq!(got.schedule.delay(), Duration::ZERO, "{earliest}..{latest}");
            assert_eq!(got.unverified.len(), 3, "{:?}", got.unverified);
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
            "Splunk cannot compile this rule: Time unit not supported by the crontab converter (expects m, h or d)"
        );
        let mut unverified = Vec::new();
        assert!(relative("p", "-5é", &mut unverified).is_err());
        assert!(relative("p", "é", &mut unverified).is_err());
        assert!(suppress_period("p", "5é").is_err());
    }

    // ---- the alert model

    #[test]
    fn a_once_trigger_is_one_notable_per_run_and_any_other_is_one_per_result() {
        for kind in ["once", "Once", "ONCE"] {
            assert_eq!(
                model(&format!(r#"{{"type":"{kind}"}}"#)).unit,
                Unit::PerRun,
                "{kind}"
            );
        }
        // Deploy does not trim it.
        for kind in ["for_each", "per result", "onc", " once "] {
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
        assert_eq!(got.unverified.len(), 2);
        assert!(
            got.unverified[1].starts_with("trigger.throttling.fields is set without a duration")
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
        for fields in [r#""host""#, r#"["host",3]"#] {
            let text = bad(&format!(r#"{{"fields":{fields},"duration":"5m"}}"#));
            assert!(
                text.contains("configurations.splunk.trigger.throttling.fields"),
                "{text}"
            );
        }
    }

    #[test]
    fn the_model_has_no_cap_dedup_guardrail_or_correlation() {
        let got = model(r#"{"type":"once"}"#);
        assert_eq!(got, AlertModel::new(Unit::PerRun));
    }

    #[test]
    fn the_cron_zone_is_said_a_frequencys_too() {
        for schedule in [r#"{"cron":"0 * * * *"}"#, r#"{"frequency":"1h"}"#] {
            let got = run(&block(
                &format!(r#"{{"schedule":{schedule},"timerange":{{"lookback":"1h"}}}}"#),
                r#"{"type":"once"}"#,
            ))
            .unwrap();
            assert_eq!(got.unverified.len(), 1);
            assert!(got.unverified[0].starts_with("the cron expression is read in UTC"));
            assert_eq!(got.retention, None);
            assert_eq!(got.source_note, None);
            assert_eq!(got.not_counted, None);
        }
    }

    /// One real-time bound makes the search real-time.
    #[test]
    fn either_real_time_bound_makes_the_search_streaming() {
        for timerange in [
            r#"{"earliest":"rt-5m","latest":"now"}"#,
            r#"{"earliest":"-5m","latest":"rt"}"#,
        ] {
            let got = schedule(&format!(r#"{{"timerange":{timerange}}}"#));
            assert!(got.is_streaming(), "{timerange}: {got:?}");
        }
    }

    /// An hourly frequency holds the send's minute and no hour, and is said
    /// to be modelled from 00:00 all the same.
    #[test]
    fn a_cron_with_only_the_sends_minute_is_said_to_be_the_deploys() {
        let got = run_with(
            &block(
                r#"{"schedule":{"frequency":"1h"},"timerange":{"lookback":"1h"}}"#,
                "{}",
            ),
            r#"{"frequency_scheduling":"current"}"#,
        )
        .unwrap();
        assert_eq!(got.schedule, cron("0 */1 * * *", HOUR, Duration::ZERO));
        assert!(
            got.unverified
                .iter()
                .any(|line| line.starts_with("frequency_scheduling is current")),
            "{:?}",
            got.unverified
        );
    }
}
