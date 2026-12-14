//! Datadog Cloud SIEM: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms; RFC 0023 A.6).
//!
//! What cannot be replayed (`from: signals`, `third_party`, `anomaly` and
//! `impossible_travel`) is [`super::unsupported`]'s, decided before this file
//! reads the block.
//!
//! A real-time rule slides `detection.window` continuously; the model takes it
//! as consecutive windows of that length (listed in [`Extracted::unverified`]),
//! which is what the estimate over the logs aggregate does. A `sequence` has a
//! window for each step, and the longest is read. A `new_value` rule has no
//! window: each event is tested against what was learned. A scheduled rule
//! (`schedule.rrule`) runs at its recurrences, each over `detection.window`.
//!
//! Each case's condition is the trigger when it is one whole-number comparison
//! of one query; any other is left to the replay, which has the aggregates.
//! Matches update an open signal per group, which stays open while a case
//! matches again within `signal.keep_alive` (default 1 h) and closes
//! `signal.max_duration` (default 1 d) after its first match.
//! `signal.downgrade_non_production` changes a signal's severity, not its
//! count, so the model never reads it.

use std::time::Duration;

use jiff::civil::DateTime;
use opentide_schema::objects::platform::datadog::condition::{Operand, parse};
use opentide_schema::objects::platform::datadog::{
    DEFAULT_KEEP_ALIVE, DEFAULT_MAX_DURATION, DEFAULT_METHOD, DEFAULT_WINDOW, window_seconds,
};

use super::{Extracted, Unsupported};
use crate::Json;
use crate::backtest::alert_model::{AlertModel, Comparator, Correlation, Dedup, Trigger, Unit};
use crate::backtest::schedule::{Clock, Schedule};

/// The schedule and alert model of `block`, a Datadog Cloud SIEM rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (not read).
pub(super) fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
    let _ = tenant_setup;
    let detection = block.get("detection");
    let method = detection
        .and_then(|detection| detection.get("method"))
        .and_then(Json::as_str)
        .unwrap_or(DEFAULT_METHOD);
    let mut unverified = Vec::new();

    let queries = block
        .get("queries")
        .and_then(Json::as_array)
        .filter(|list| !list.is_empty())
        .ok_or_else(|| Unsupported::Kind("queries is required".to_owned()))?;
    let cases = block
        .get("cases")
        .and_then(Json::as_array)
        .filter(|list| !list.is_empty())
        .ok_or_else(|| Unsupported::Kind("cases is required".to_owned()))?;

    let mut model = AlertModel::new(Unit::PerRun);
    for query in queries {
        for field in strings(query.get("group_by")) {
            if !model.group_by.contains(&field) {
                model.group_by.push(field);
            }
        }
    }
    if !model.group_by.is_empty() {
        model.unit = Unit::PerGroup;
    }

    // The window a rule reads, when it has one.
    let window = match method {
        "new_value" => None,
        "sequence" => Some(sequence(detection, &mut model, &mut unverified)?),
        _ => Some(window_of(detection)?),
    };

    let schedule = match (block.get("schedule").filter(|s| !s.is_null()), window) {
        (Some(schedule), window) => {
            let window = window.ok_or_else(|| {
                Unsupported::Kind(format!(
                    "a scheduled {method} rule has no detection.window to read"
                ))
            })?;
            recurrence(schedule, window, &mut unverified)?
        }
        (None, None) => {
            model.unit = Unit::PerEvent;
            unverified.push(
                "a new_value rule tests each event against the values learned before it; the \
                 learning period is the replay's"
                    .to_owned(),
            );
            Schedule::Streaming {
                delay: Duration::ZERO,
                clock: Clock::Event,
            }
        }
        (None, Some(window)) if window.is_zero() => {
            model.unit = Unit::PerEvent;
            Schedule::Streaming {
                delay: Duration::ZERO,
                clock: Clock::Event,
            }
        }
        (None, Some(window)) => {
            unverified.push(format!(
                "a real-time rule slides its {window}-second window continuously; the model reads \
                 consecutive windows of that length",
                window = window.as_secs()
            ));
            Schedule::interval(window, window, Duration::ZERO, Clock::Event)
        }
    };

    trigger(cases, &mut model, &mut unverified);

    let signal = block.get("signal");
    let keep_alive = signal_window(signal, "keep_alive", DEFAULT_KEEP_ALIVE)?;
    let max_duration = signal_window(signal, "max_duration", DEFAULT_MAX_DURATION)?;
    model.dedup = Dedup::OpenSignal {
        keep_alive,
        max_duration,
    };
    signal_group_by(signal, &mut model, &mut unverified);

    Ok(Extracted {
        schedule,
        model,
        retention: None,
        source_note: Some(sources(queries)),
        unverified,
        not_counted: None,
        append_search: None,
    })
}

/// Open signals are keyed on the model's `group_by`, so `signal.group_by` is the
/// model's when the block sets it.
fn signal_group_by(signal: Option<&Json>, model: &mut AlertModel, unverified: &mut Vec<String>) {
    let signal_by = strings(signal.and_then(|signal| signal.get("group_by")));
    if signal_by.is_empty() {
        return;
    }
    if model
        .group_by
        .iter()
        .any(|field| !signal_by.contains(field))
    {
        unverified.push(format!(
            "signal.group_by {signal_by:?} is coarser than the queries' group_by {:?}: the \
             model counts and keeps one open signal for each of signal.group_by",
            model.group_by
        ));
    }
    model.group_by = signal_by;
}

/// The strings of a list, as written; none when it is not a list.
fn strings(value: Option<&Json>) -> Vec<String> {
    value
        .and_then(Json::as_array)
        .map(|list| {
            list.iter()
                .filter_map(Json::as_str)
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default()
}

/// A window-valued key's span: a text of the model's window list, or `0`.
fn window_text(value: &Json, path: &str) -> Result<Duration, Unsupported> {
    let text = match value {
        Json::Int(0) => "0",
        other => other.as_str().unwrap_or_default(),
    };
    window_seconds(text)
        .and_then(|seconds| u64::try_from(seconds).ok())
        .map(Duration::from_secs)
        .ok_or_else(|| {
            let shown = value
                .as_str()
                .map_or_else(|| format!("{value:?}"), str::to_owned);
            Unsupported::Kind(format!("{path} {shown:?} is not a Datadog window"))
        })
}

/// `detection.window`, its default `5m` when it is not set.
fn window_of(detection: Option<&Json>) -> Result<Duration, Unsupported> {
    match detection
        .and_then(|detection| detection.get("window"))
        .filter(|value| !value.is_null())
    {
        Some(value) => window_text(value, "detection.window"),
        None => window_text(&Json::str(DEFAULT_WINDOW), "detection.window"),
    }
}

/// `signal.keep_alive` or `signal.max_duration`, a window value.
fn signal_window(signal: Option<&Json>, key: &str, default: &str) -> Result<Duration, Unsupported> {
    match signal
        .and_then(|signal| signal.get(key))
        .filter(|value| !value.is_null())
    {
        Some(value) => window_text(value, &format!("signal.{key}")),
        None => window_text(&Json::str(default), key),
    }
}

/// A `sequence`: its steps are the correlation's labels, in order, within the
/// steps' own `within` spans in total; the window read is the longest step's.
fn sequence(
    detection: Option<&Json>,
    model: &mut AlertModel,
    unverified: &mut Vec<String>,
) -> Result<Duration, Unsupported> {
    let steps = detection
        .and_then(|detection| detection.get("steps"))
        .and_then(Json::as_array)
        .filter(|list| list.len() >= 2)
        .ok_or_else(|| {
            Unsupported::Kind("detection.steps is required for a sequence, with two or more".into())
        })?;
    let mut labels = Vec::new();
    let mut longest = Duration::ZERO;
    let mut within = Duration::ZERO;
    for (index, step) in steps.iter().enumerate() {
        let name = step.get("name").and_then(Json::as_str).ok_or_else(|| {
            Unsupported::Kind(format!("detection.steps[{index}].name is required"))
        })?;
        labels.push(name.to_owned());
        let window = window_text(
            step.get("window").unwrap_or(&Json::Null),
            &format!("detection.steps[{index}].window"),
        )?;
        longest = longest.max(window);
        // Each later step follows the one before within `within`, else within
        // its own window.
        if index > 0 {
            let span = match step.get("within").filter(|value| !value.is_null()) {
                Some(value) => window_text(value, &format!("detection.steps[{index}].within"))?,
                None => window,
            };
            within = within.checked_add(span).ok_or_else(|| {
                Unsupported::Kind("detection.steps[].within add up to a span too long".to_owned())
            })?;
        }
    }
    model.correlation = Some(Correlation {
        labels,
        within,
        matches_required: 1,
        ordered: true,
    });
    unverified.push(
        "a sequence is estimated per entity: each step's condition is tested over its own window \
         and the next step must follow within its `within`"
            .to_owned(),
    );
    Ok(longest)
}

/// A scheduled rule's recurrence, from `schedule.start` in `schedule.timezone`.
fn recurrence(
    schedule: &Json,
    lookback: Duration,
    unverified: &mut Vec<String>,
) -> Result<Schedule, Unsupported> {
    let text = |key: &str| {
        schedule
            .get(key)
            .and_then(Json::as_str)
            .filter(|value| !value.trim().is_empty())
            .ok_or_else(|| Unsupported::Kind(format!("schedule.{key} is required")))
    };
    let rrule = text("rrule")?;
    let zone = text("timezone")?;
    let start = match schedule
        .get("start")
        .and_then(Json::as_str)
        .filter(|value| !value.is_empty())
    {
        None => None,
        Some(start) => {
            let local: DateTime = start.parse().map_err(|_| {
                Unsupported::Kind(format!(
                    "schedule.start {start:?} is not YYYY-MM-DDThh:mm:ss"
                ))
            })?;
            if zone == "UTC" {
                jiff::tz::TimeZone::UTC.to_timestamp(local).ok()
            } else {
                unverified.push(format!(
                    "schedule.start {start} is a local time in {zone}, which is not converted \
                     here: the runs are counted from the first recurrence of the window"
                ));
                None
            }
        }
    };
    Ok(Schedule::Recurrence {
        rrule: rrule.to_owned(),
        zone: zone.to_owned(),
        start,
        lookback,
        delay: Duration::ZERO,
        clock: Clock::Event,
    })
}

/// The trigger of the cases: one case whose condition is one whole-number
/// comparison. Cases are tested in order and the first that matches raises the
/// signal, so a rule with several, or a condition of several comparisons, is
/// left to the replay.
fn trigger(cases: &[Json], model: &mut AlertModel, unverified: &mut Vec<String>) {
    if cases.len() > 1 {
        unverified.push(format!(
            "{} cases are tested in order and the first that matches raises the signal; the \
             replay evaluates them",
            cases.len()
        ));
        return;
    }
    let Some(text) = cases[0].get("condition").and_then(Json::as_str) else {
        return;
    };
    let single = parse(text).ok().and_then(|condition| {
        let [comparison] = condition.comparisons.as_slice() else {
            return None;
        };
        let Operand::Number { text: number, .. } = &comparison.right else {
            return None;
        };
        let comparator = match comparison.op {
            ">" => Comparator::Gt,
            ">=" => Comparator::Ge,
            "<" => Comparator::Lt,
            "<=" => Comparator::Le,
            _ => return None,
        };
        Some(Trigger {
            comparator,
            threshold: number.parse().ok()?,
        })
    });
    match single {
        Some(trigger) => model.trigger = Some(trigger),
        None => unverified.push(format!(
            "the condition {text:?} is not one whole-number comparison; the replay evaluates it \
             on the aggregates"
        )),
    }
}

/// Where the queries read, for `--plan`: `a from logs, b from audit`.
fn sources(queries: &[Json]) -> String {
    let parts: Vec<String> = queries
        .iter()
        .enumerate()
        .map(|(index, query)| {
            let name = query.get("name").and_then(Json::as_str).map_or_else(
                || char::from(b'a' + u8::try_from(index % 26).unwrap_or(0)).to_string(),
                str::to_owned,
            );
            let from = query.get("from").and_then(Json::as_str).unwrap_or("logs");
            format!("{name} from {from}")
        })
        .collect();
    format!("the queries read: {}", parts.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backtest::alert_model::Unit;

    fn yaml(text: &str) -> Json {
        let loaded = opentide_schema::node::load_bytes(text.as_bytes()).unwrap();
        Json::from_node(loaded.root_node().unwrap())
    }

    fn run(block: &str) -> Result<Extracted, Unsupported> {
        extract(&yaml(block), &Json::Null)
    }

    fn kind(result: Result<Extracted, Unsupported>) -> String {
        match result {
            Err(Unsupported::Kind(text)) => text,
            other => panic!("expected Unsupported::Kind, got {other:?}"),
        }
    }

    /// A rule of one query, one case, and `extra` keys of the block.
    fn rule(condition: &str, extra: &str) -> String {
        format!(
            "queries:\n  - query: x\n    group_by: [u]\ncases:\n  - condition: \"{condition}\"\n{extra}"
        )
    }

    #[test]
    fn a_comparison_is_the_trigger_at_each_operator() {
        for (text, comparator) in [
            ("a > 7", Comparator::Gt),
            ("a >= 7", Comparator::Ge),
            ("a < 7", Comparator::Lt),
            ("a <= 7", Comparator::Le),
        ] {
            assert_eq!(
                run(&rule(text, "")).unwrap().model.trigger,
                Some(Trigger {
                    comparator,
                    threshold: 7
                }),
                "{text}"
            );
        }
    }

    #[test]
    fn a_trigger_needs_a_whole_number_and_one_comparison() {
        for text in [
            "a > 1.5",
            "a > b",
            "a > 1 && b > 1",
            "a > 1 || a < 9",
            "a > 1 THEN b > 1",
        ] {
            let extracted = run(&rule(text, "")).unwrap();
            assert_eq!(extracted.model.trigger, None, "{text}");
            assert!(
                extracted
                    .unverified
                    .iter()
                    .any(|line| line.contains("is not one whole-number comparison")),
                "{text}"
            );
        }
        // A condition that does not parse at all is the model's to refuse;
        // here it is left to the replay as well.
        assert_eq!(run(&rule("a =", "")).unwrap().model.trigger, None);
        // A case with no condition has no trigger and nothing to say about one.
        let extracted = run("queries:\n  - query: x\ncases:\n  - severity: low\n").unwrap();
        assert_eq!(extracted.model.trigger, None);
        assert!(
            !extracted
                .unverified
                .iter()
                .any(|line| line.contains("comparison")),
            "{:?}",
            extracted.unverified
        );
    }

    #[test]
    fn two_cases_are_not_a_trigger_and_one_is() {
        let two = "queries:\n  - query: x\ncases:\n  - condition: a > 1\n  - condition: a > 9\n";
        assert_eq!(run(two).unwrap().model.trigger, None);
        let one = "queries:\n  - query: x\ncases:\n  - condition: a > 1\n";
        assert_eq!(
            run(one).unwrap().model.trigger.map(|t| t.threshold),
            Some(1)
        );
    }

    #[test]
    fn the_defaults_are_the_models() {
        let extracted = run(&rule("a > 1", "")).unwrap();
        assert_eq!(
            extracted.schedule,
            Schedule::interval(
                Duration::from_mins(5),
                Duration::from_mins(5),
                Duration::ZERO,
                Clock::Event
            )
        );
        assert_eq!(
            extracted.model.dedup,
            Dedup::OpenSignal {
                keep_alive: Duration::from_hours(1),
                max_duration: Duration::from_hours(24)
            }
        );
    }

    #[test]
    fn every_window_of_the_model_is_read() {
        for (text, seconds) in [
            ("1m", 60),
            ("5m", 300),
            ("10m", 600),
            ("15m", 900),
            ("30m", 1800),
            ("1h", 3600),
            ("2h", 7200),
            ("3h", 10_800),
            ("6h", 21_600),
            ("12h", 43_200),
            ("1d", 86_400),
        ] {
            let extracted =
                run(&rule("a > 1", &format!("detection:\n  window: {text}\n"))).unwrap();
            assert_eq!(
                extracted.schedule.lookback(),
                Duration::from_secs(seconds),
                "{text}"
            );
            assert_eq!(
                extracted.schedule.every(),
                Some(Duration::from_secs(seconds))
            );
        }
    }

    #[test]
    fn a_window_that_is_not_a_window_is_refused_where_it_is_read() {
        assert_eq!(
            kind(run(&rule("a > 1", "detection:\n  window: 7m\n"))),
            "detection.window \"7m\" is not a Datadog window"
        );
        assert_eq!(
            kind(run(&rule("a > 1", "detection:\n  window: 5\n"))),
            "detection.window \"Int(5)\" is not a Datadog window"
        );
        assert_eq!(
            kind(run(&rule("a > 1", "signal:\n  keep_alive: 20m\n"))),
            "signal.keep_alive \"20m\" is not a Datadog window"
        );
        assert_eq!(
            kind(run(&rule("a > 1", "signal:\n  max_duration: 2d\n"))),
            "signal.max_duration \"2d\" is not a Datadog window"
        );
    }

    #[test]
    fn the_signal_keeps_what_the_block_says() {
        let extracted = run(&rule(
            "a > 1",
            "signal:\n  keep_alive: 15m\n  max_duration: 6h\n",
        ))
        .unwrap();
        assert_eq!(
            extracted.model.dedup,
            Dedup::OpenSignal {
                keep_alive: Duration::from_mins(15),
                max_duration: Duration::from_hours(6)
            }
        );
        // One of the two set: the other is the default.
        let extracted = run(&rule("a > 1", "signal:\n  keep_alive: 2h\n")).unwrap();
        assert_eq!(
            extracted.model.dedup,
            Dedup::OpenSignal {
                keep_alive: Duration::from_hours(2),
                max_duration: Duration::from_hours(24)
            }
        );
    }

    #[test]
    fn the_units_follow_the_group_by_and_the_window() {
        assert_eq!(run(&rule("a > 1", "")).unwrap().model.unit, Unit::PerGroup);
        let ungrouped = "queries:\n  - query: x\ncases:\n  - condition: a > 1\n";
        assert_eq!(run(ungrouped).unwrap().model.unit, Unit::PerRun);
        // Zero is no window: each event.
        let zero = format!("{ungrouped}detection:\n  window: 0\n");
        assert_eq!(run(&zero).unwrap().model.unit, Unit::PerEvent);
        let new_value = format!("{ungrouped}detection:\n  method: new_value\n");
        assert_eq!(run(&new_value).unwrap().model.unit, Unit::PerEvent);
    }

    #[test]
    fn group_by_fields_of_every_query_count_once() {
        let two = "queries:\n  - query: x\n    group_by: [u, ip]\n  - query: y\n    group_by: [ip, host]\ncases:\n  - condition: a > 1\n";
        assert_eq!(run(two).unwrap().model.group_by, ["u", "ip", "host"]);
    }

    #[test]
    fn the_signal_group_by_is_the_models_and_a_coarser_one_is_said() {
        let read = |signal: &str| {
            let extracted = run(&format!(
                "queries:\n  - query: x\n    group_by: [u, ip]\ncases:\n  - condition: a > 1\nsignal:\n  group_by: {signal}\n"
            ))
            .unwrap();
            let said = extracted
                .unverified
                .iter()
                .any(|line| line.starts_with("signal.group_by"));
            (extracted.model.group_by, said)
        };
        let names = |fields: &[&str]| fields.iter().map(|f| (*f).to_owned()).collect::<Vec<_>>();
        assert_eq!(read("[u]"), (names(&["u"]), true), "a subset");
        assert_eq!(
            read("[u, host]"),
            (names(&["u", "host"]), true),
            "a different field"
        );
        assert_eq!(
            read("[ip, u]"),
            (names(&["ip", "u"]), false),
            "the same fields"
        );
        assert_eq!(
            read("[u, ip, host]"),
            (names(&["u", "ip", "host"]), false),
            "a superset"
        );
        assert_eq!(read("[]"), (names(&["u", "ip"]), false), "none");
    }

    #[test]
    fn a_rule_needs_queries_and_cases() {
        assert_eq!(
            kind(run("cases:\n  - condition: a > 1\n")),
            "queries is required"
        );
        assert_eq!(
            kind(run("queries: []\ncases:\n  - condition: a > 1\n")),
            "queries is required"
        );
        assert_eq!(kind(run("queries:\n  - query: x\n")), "cases is required");
        assert_eq!(
            kind(run("queries:\n  - query: x\ncases: []\n")),
            "cases is required"
        );
    }

    #[test]
    fn a_sequence_needs_two_named_steps_with_windows() {
        let steps = |body: &str| {
            format!(
                "queries:\n  - query: x\ncases:\n  - condition: s2 > 0\ndetection:\n  method: sequence\n  steps:\n{body}"
            )
        };
        assert_eq!(
            kind(run(&steps("    - name: s1\n      window: 5m\n"))),
            "detection.steps is required for a sequence, with two or more"
        );
        assert_eq!(
            kind(run(&steps(
                "    - window: 5m\n    - name: s2\n      window: 5m\n"
            ))),
            "detection.steps[0].name is required"
        );
        assert_eq!(
            kind(run(&steps(
                "    - name: s1\n      window: 5m\n    - name: s2\n      window: 9m\n"
            ))),
            "detection.steps[1].window \"9m\" is not a Datadog window"
        );
        assert_eq!(
            kind(run(&steps(
                "    - name: s1\n      window: 5m\n    - name: s2\n      window: 5m\n      within: 9m\n"
            ))),
            "detection.steps[1].within \"9m\" is not a Datadog window"
        );
    }

    #[test]
    fn a_step_without_within_follows_within_its_own_window() {
        let block = "queries:\n  - query: x\ncases:\n  - condition: s3 > 0\ndetection:\n  method: sequence\n  steps:\n    - name: s1\n      window: 5m\n    - name: s2\n      window: 10m\n    - name: s3\n      window: 30m\n      within: 1m\n";
        let extracted = run(block).unwrap();
        // 10m (its own window) + 1m, and the longest window is read.
        assert_eq!(
            extracted.model.correlation.unwrap().within,
            Duration::from_mins(11)
        );
        assert_eq!(extracted.schedule.lookback(), Duration::from_mins(30));
    }

    #[test]
    fn a_schedule_needs_a_recurrence_and_a_zone_and_a_start_that_reads() {
        let scheduled = |schedule: &str| rule("a > 1", &format!("schedule:\n{schedule}"));
        assert_eq!(
            kind(run(&scheduled("  timezone: UTC\n"))),
            "schedule.rrule is required"
        );
        assert_eq!(
            kind(run(&scheduled("  rrule: FREQ=DAILY\n"))),
            "schedule.timezone is required"
        );
        assert_eq!(
            kind(run(&scheduled(
                "  rrule: FREQ=DAILY\n  timezone: UTC\n  start: tomorrow\n"
            ))),
            "schedule.start \"tomorrow\" is not YYYY-MM-DDThh:mm:ss"
        );
        let utc = run(&scheduled(
            "  rrule: FREQ=DAILY\n  timezone: UTC\n  start: \"2026-12-01T08:30:00\"\n",
        ))
        .unwrap();
        assert_eq!(
            match utc.schedule {
                Schedule::Recurrence { start, .. } => start.map(|start| start.to_string()),
                other => panic!("{other:?}"),
            },
            Some("2026-12-01T08:30:00Z".to_owned())
        );
        assert!(utc.unverified.is_empty(), "{:?}", utc.unverified);
    }

    #[test]
    fn the_source_note_names_each_query_and_where_it_reads() {
        let block = "queries:\n  - query: x\n  - query: y\n    from: audit\n  - name: z\n    query: w\n    from: events\ncases:\n  - condition: a > 1\n";
        assert_eq!(
            run(block).unwrap().source_note.as_deref(),
            Some("the queries read: a from logs, b from audit, z from events")
        );
    }
}
