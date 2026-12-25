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
//! (`schedule.rrule`, in `schedule.timezone`, daylight saving time included) runs
//! at its recurrences, each over
//! `detection.window`, which must not be `0` (a run would read no events).
//!
//! **Where a case's condition is evaluated.** A [`Trigger`] here means the
//! simulator applies the condition to each window's raw row count, so it is
//! emitted only for one case whose condition is one whole-number comparison of
//! a plain count (a query with no `sum`, `max` or `count_distinct`), and never
//! for a `sequence`. Every other condition has no `Trigger` and is evaluated
//! by the backtester (11i) on the aggregates before it returns rows, so no
//! condition is applied twice; each says so in [`Extracted::unverified`].
//! The same holds for a sequence's steps: its `matches_required` of 1 and the
//! per-step thresholds are right only because 11i evaluates each
//! `steps[].condition` over its window and returns the step matches.
//!
//! Matches update an open signal, which stays open while a case matches again
//! within `signal.keep_alive` (default 1 h) and closes `signal.max_duration`
//! (default 1 d) after its first match; under a threshold window of `0` the
//! model requires both to be `0` and an unset one is `0`.
//! `signal.downgrade_non_production` changes a signal's severity, not its
//! count, so the model never reads it. Retention is not stated here (A.6 gives
//! 12 to 15 months): 11i owns it with the historical job.

use std::time::Duration;

use jiff::civil::DateTime;
use opentide_lower::alert::{
    Alert, Calendar, Count, Dedup as Same, Grammar, Schedule as Timing, Setting, Unit as Of, When,
};
use opentide_lower::words::TriggerOp;
use opentide_schema::objects::platform::datadog::condition::{Operand, parse};
use opentide_schema::objects::platform::datadog::{
    DEFAULT_KEEP_ALIVE, DEFAULT_MAX_DURATION, DEFAULT_METHOD, DEFAULT_WINDOW, default_query_name,
    rrule_problem, window_seconds,
};
use opentide_schema::objects::platform::graylog::cron::timezone_ok;

use super::{Extracted, Read, Unsupported};
use crate::Json;
use crate::backtest::alert_model::{AlertModel, Correlation};
#[cfg(test)]
use crate::backtest::alert_model::{Comparator, Dedup, Trigger};
use crate::backtest::level::Level;
use crate::backtest::schedule::{Clock, Schedule};

/// The measures a query may compare instead of a row count.
const MEASURES: [&str; 3] = ["count_distinct", "sum", "max"];

/// The schedule and alert model of `block`, a Datadog Cloud SIEM rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (not read).
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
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

    let mut group_by: Vec<String> = Vec::new();
    for query in queries {
        for field in strings(query.get("group_by")) {
            if !group_by.contains(&field) {
                group_by.push(field);
            }
        }
    }
    let mut missing = Vec::new();
    let mut correlation = None;

    // The window a rule reads, when it has one.
    let window = match method {
        "new_value" => None,
        "sequence" => {
            let (longest, steps) = sequence(detection, &mut unverified)?;
            correlation = Some(steps);
            missing.push("the steps of a sequence, which its query has to put in order".to_owned());
            Some(longest)
        }
        _ => Some(window_of(detection)?),
    };
    let timing = schedule_of(block, method, window.clone(), &mut unverified)?;
    if window.is_none() {
        missing.push("the values that a new_value rule has learned".to_owned());
    }

    // A rule with no window, or one of 0, tests each event by itself.
    let unit = match (&timing.when, &timing.lookback) {
        (When::Stream, None) => Of::Event,
        _ if group_by.is_empty() => Of::Run,
        _ => Of::Group(group_by.clone()),
    };
    let mut alert = Alert::new(timing, unit);
    if method != "sequence" {
        alert.trigger = trigger(cases, queries, &mut unverified);
        if alert.trigger.is_none() {
            missing.push(
                "the conditions of its cases, where they are more than one comparison of a number \
                 of events"
                    .to_owned(),
            );
        }
    }

    let signal = block.get("signal");
    let unmatched = method == "threshold" && window.as_ref().is_some_and(is_zero);
    let keep_alive = signal_window(signal, "keep_alive", DEFAULT_KEEP_ALIVE, unmatched)?;
    let max_duration = signal_window(signal, "max_duration", DEFAULT_MAX_DURATION, unmatched)?;
    alert.dedup = Some(Same::Open {
        open_for: keep_alive,
        at_most: max_duration,
        by: strings(signal.and_then(|signal| signal.get("group_by"))),
    });
    let level = Level {
        missing,
        ..Level::new(alert, Clock::Event)
    };

    let mut model = level.model();
    // Open signals are keyed on the model's `group_by`, one of single events too.
    model.group_by = group_by;
    model.correlation = correlation;
    signal_group_by(signal, &mut model, &mut unverified);

    let mut schedule = level.schedule();
    if let (When::Stream, Some(window)) = (
        &level.alert.schedule.when,
        level
            .alert
            .schedule
            .lookback
            .as_ref()
            .and_then(Setting::value),
    ) {
        // The estimate reads consecutive windows where the rule slides one.
        schedule = Schedule::interval(*window, *window, Duration::ZERO, Clock::Event);
    }
    Ok(Read {
        extracted: Extracted {
            schedule,
            model,
            retention: None,
            source_note: Some(sources(queries)),
            unverified,
            not_counted: None,
            append_search: None,
            scope: Vec::new(),
            reads_tenant_default: false,
        },
        level,
    })
}

/// How the rule runs: a recurrence, consecutive windows, or each event.
fn schedule_of(
    block: &Json,
    method: &str,
    window: Option<Setting<Duration>>,
    unverified: &mut Vec<String>,
) -> Result<Timing, Unsupported> {
    if let Some(schedule) = block.get("schedule").filter(|s| !s.is_null()) {
        let window = window.ok_or_else(|| {
            Unsupported::Kind(format!(
                "a scheduled {method} rule has no detection.window to read"
            ))
        })?;
        if is_zero(&window) {
            return Err(Unsupported::Kind(
                "a scheduled rule with detection.window 0 reads no events".to_owned(),
            ));
        }
        return recurrence(schedule, window, unverified);
    }
    Ok(match window {
        None => {
            unverified.push(
                "a new_value rule tests each event against the values learned before it; the \
                 learning period is the replay's"
                    .to_owned(),
            );
            Timing::new(When::Stream, None)
        }
        Some(window) if is_zero(&window) => Timing::new(When::Stream, None),
        Some(window) => {
            unverified.push(format!(
                "a real-time rule slides its {}-second window continuously; the model reads \
                 consecutive windows of that length",
                window.value().map_or(0, Duration::as_secs)
            ));
            Timing::new(When::Stream, Some(window))
        }
    })
}

/// Whether a window is `0`, which is no window.
fn is_zero(window: &Setting<Duration>) -> bool {
    window.value().is_some_and(Duration::is_zero)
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
            Unsupported::Kind(format!(
                "{path} {:?} is not a Datadog window",
                value.to_text()
            ))
        })
}

/// `detection.window`, its default `5m` when it is not set.
fn window_of(detection: Option<&Json>) -> Result<Setting<Duration>, Unsupported> {
    match detection
        .and_then(|detection| detection.get("window"))
        .filter(|value| !value.is_null())
    {
        Some(value) => window_text(value, "detection.window").map(Setting::rule),
        None => window_text(&Json::str(DEFAULT_WINDOW), "detection.window").map(Setting::default),
    }
}

/// `signal.keep_alive` or `signal.max_duration`, a window value; `0` when the
/// block sets none under a threshold window of `0`, which keeps no signal open.
fn signal_window(
    signal: Option<&Json>,
    key: &str,
    default: &str,
    unmatched: bool,
) -> Result<Setting<Duration>, Unsupported> {
    match signal
        .and_then(|signal| signal.get(key))
        .filter(|value| !value.is_null())
    {
        Some(value) => window_text(value, &format!("signal.{key}")).map(Setting::rule),
        None if unmatched => Ok(Setting::default(Duration::ZERO)),
        None => window_text(&Json::str(default), key).map(Setting::default),
    }
}

/// Open signals are keyed on the model's `group_by`, so `signal.group_by` is the
/// model's when the block sets it. Without it the model's default is no signal
/// grouping; the queries' own `group_by` is kept as the key (the trigger counts
/// per group), which opens a signal for each group and so can only count more:
/// said in `unverified`.
fn signal_group_by(signal: Option<&Json>, model: &mut AlertModel, unverified: &mut Vec<String>) {
    let signal_by = strings(signal.and_then(|signal| signal.get("group_by")));
    if signal_by.is_empty() {
        if !model.group_by.is_empty() {
            unverified.push(format!(
                "signal.group_by is not set: Datadog's default is no signal grouping, but the \
                 model keeps a signal open for each of the queries' groups {:?}, which can only \
                 count more signals",
                model.group_by
            ));
        }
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

/// A `sequence`: its steps are the correlation's labels, in order. Each step
/// follows the one before within its own `within` (deploy refuses one with
/// none), so the correlation's single `within` is the sum of `steps[1..].within`,
/// which can only be longer than any one chain needs and so can only count
/// more; the lookback is the longest step `window`.
fn sequence(
    detection: Option<&Json>,
    unverified: &mut Vec<String>,
) -> Result<(Setting<Duration>, Correlation), Unsupported> {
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
        if index > 0 {
            let value = step
                .get("within")
                .filter(|value| !value.is_null() && value.as_str() != Some(""))
                .ok_or_else(|| {
                    Unsupported::Kind(format!("detection.steps[{index}].within is required"))
                })?;
            let span = window_text(value, &format!("detection.steps[{index}].within"))?;
            within = within.checked_add(span).ok_or_else(|| {
                Unsupported::Kind("detection.steps[].within add up to a span too long".to_owned())
            })?;
        }
    }
    let correlation = Correlation {
        labels,
        within,
        matches_required: 1,
        ordered: true,
    };
    unverified.push(
        "a sequence is estimated per entity: the backtester evaluates each step's condition over \
         its own window and returns the step matches (so one match per step is required here), \
         and the next step must follow within the sum of the steps' `within`, which can only \
         count more sequences than the steps' own spans"
            .to_owned(),
    );
    Ok((Setting::rule(longest), correlation))
}

/// A scheduled rule's recurrence, from `schedule.start`, in `schedule.timezone`.
fn recurrence(
    schedule: &Json,
    lookback: Setting<Duration>,
    unverified: &mut Vec<String>,
) -> Result<Timing, Unsupported> {
    let text = |key: &str| {
        schedule
            .get(key)
            .and_then(Json::as_str)
            .filter(|value| !value.trim().is_empty())
            .ok_or_else(|| Unsupported::Kind(format!("schedule.{key} is required")))
    };
    let rrule = text("rrule")?;
    let zone = text("timezone")?;
    let start_text = schedule
        .get("start")
        .and_then(Json::as_str)
        .filter(|value| !value.is_empty());
    if let Some(problem) = rrule_problem(rrule, start_text.is_some()) {
        return Err(Unsupported::Kind(format!(
            "schedule.rrule is not valid: {problem}"
        )));
    }
    if !timezone_ok(zone) {
        return Err(Unsupported::Kind(format!(
            "schedule.timezone {zone:?} is not a time zone"
        )));
    }
    // `start` is a time on the zone's clock, which the schedule keeps as written:
    // a start in a skipped hour keeps its time of day for every later run.
    let start = start_text
        .map(|start| {
            start.parse::<DateTime>().map_err(|_| {
                Unsupported::Kind(format!(
                    "schedule.start {start:?} is not YYYY-MM-DDThh:mm:ss"
                ))
            })
        })
        .transpose()?;
    if !matches!(zone, "UTC" | "Etc/UTC") {
        unverified.push(format!(
            "the schedule is read on the clock of {zone}, daylight saving time included: a rule \
             that fires every hour, minute or second (with no BYHOUR) runs at every real instant of a \
             matching \
             local time (a repeated one twice, a skipped one never), and a fixed local hour runs \
             once: later by the length of the gap when the clock skips it, at its first occurrence \
             when it repeats it; schedule.start is a time on that clock; Datadog states none of \
             this (unverified)"
        ));
    }
    let times = Calendar {
        grammar: Grammar::Rrule,
        text: rrule.to_owned(),
        zone: Ok(zone.to_owned()),
        start: start.map(|start| start.to_string()),
    };
    Ok(Timing::new(When::Times(times), Some(lookback)))
}

/// The trigger of the cases: one case whose condition is one whole-number
/// comparison of a plain count. Cases are tested in order and the first that
/// matches raises the signal, so a rule with several, a condition of several
/// comparisons, or one over a `sum`, `max` or `count_distinct`, is evaluated by
/// the backtester on the aggregates (said), not here.
fn trigger(
    cases: &[Json],
    queries: &[Json],
    unverified: &mut Vec<String>,
) -> Option<(TriggerOp, Setting<Count>)> {
    if cases.len() > 1 {
        unverified.push(format!(
            "{} cases are tested in order and the first that matches raises the signal; the \
             backtester evaluates them on the aggregates",
            cases.len()
        ));
        return None;
    }
    let text = cases[0].get("condition").and_then(Json::as_str)?;
    let Some(condition) = parse(text).ok().filter(|c| c.comparisons.len() == 1) else {
        unverified.push(format!(
            "the condition {text:?} is not one comparison; the backtester evaluates it on the \
             aggregates"
        ));
        return None;
    };
    let comparison = &condition.comparisons[0];
    let Operand::Number { text: number, .. } = &comparison.right else {
        unverified.push(format!(
            "the condition {text:?} compares two queries; the backtester evaluates it on the \
             aggregates"
        ));
        return None;
    };
    let comparator = match comparison.op {
        ">" => Some(TriggerOp::Gt),
        ">=" => Some(TriggerOp::Ge),
        "<" => Some(TriggerOp::Lt),
        "<=" => Some(TriggerOp::Le),
        _ => None,
    };
    let threshold = number.parse::<u64>().ok();
    if let Some(measure) = measure_of(queries, &comparison.query) {
        unverified.push(format!(
            "the condition {text:?} compares the {measure} of query {:?}, not a row count; the \
             backtester evaluates it on the aggregates",
            comparison.query
        ));
        return None;
    }
    match (comparator, threshold) {
        (Some(comparator), Some(threshold)) => Some((comparator, Setting::rule(Count(threshold)))),
        _ => {
            unverified.push(format!(
                "the condition {text:?} is not a whole-number comparison; the backtester \
                 evaluates it on the aggregates"
            ));
            None
        }
    }
}

/// The measure (`sum`, `max`, `count_distinct`) the query named `name` compares
/// instead of a row count, when it sets one; its name is its `name`, else its
/// position's.
fn measure_of(queries: &[Json], name: &str) -> Option<&'static str> {
    queries
        .iter()
        .enumerate()
        .find(|(index, query)| {
            query
                .get("name")
                .and_then(Json::as_str)
                .map_or_else(|| default_query_name(*index) == name, |own| own == name)
        })
        .and_then(|(_, query)| {
            MEASURES
                .into_iter()
                .find(|measure| query.get(measure).is_some_and(|value| !value.is_null()))
        })
}

/// Where the queries read, for `--plan`: `a from logs, b from audit`.
fn sources(queries: &[Json]) -> String {
    let parts: Vec<String> = queries
        .iter()
        .enumerate()
        .map(|(index, query)| {
            let name = query
                .get("name")
                .and_then(Json::as_str)
                .map_or_else(|| default_query_name(index), str::to_owned);
            let from = query.get("from").and_then(Json::as_str).unwrap_or("logs");
            format!("{name} from {from}")
        })
        .collect();
    format!("the queries read: {}", parts.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
        read(block, tenant_setup).map(|read| read.extracted)
    }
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

    /// What the extraction says about the condition, apart from the window and
    /// the signal grouping.
    fn condition_notes(extracted: &Extracted) -> Vec<&str> {
        extracted
            .unverified
            .iter()
            .map(String::as_str)
            .filter(|line| line.starts_with("the condition"))
            .collect()
    }

    #[test]
    fn a_trigger_needs_a_whole_number_and_one_comparison() {
        for (text, note) in [
            (
                "a > 1.5",
                "the condition \"a > 1.5\" is not a whole-number comparison; the backtester \
                 evaluates it on the aggregates",
            ),
            (
                "a > b",
                "the condition \"a > b\" compares two queries; the backtester evaluates it on \
                 the aggregates",
            ),
            (
                "a > 1 && b > 1",
                "the condition \"a > 1 && b > 1\" is not one comparison; the backtester \
                 evaluates it on the aggregates",
            ),
            (
                "a > 1 || a < 9",
                "the condition \"a > 1 || a < 9\" is not one comparison; the backtester \
                 evaluates it on the aggregates",
            ),
            (
                "a > 1 THEN b > 1",
                "the condition \"a > 1 THEN b > 1\" is not one comparison; the backtester \
                 evaluates it on the aggregates",
            ),
            (
                "a =",
                "the condition \"a =\" is not one comparison; the backtester evaluates it on \
                 the aggregates",
            ),
        ] {
            let extracted = run(&rule(text, "")).unwrap();
            assert_eq!(extracted.model.trigger, None, "{text}");
            assert_eq!(condition_notes(&extracted), [note], "{text}");
        }
        // A case with no condition has no trigger and nothing to say about one.
        let extracted = run("queries:\n  - query: x\ncases:\n  - severity: low\n").unwrap();
        assert_eq!(extracted.model.trigger, None);
        assert_eq!(condition_notes(&extracted), Vec::<&str>::new());
    }

    #[test]
    fn a_trigger_is_a_plain_count_and_never_a_measure() {
        for measure in ["sum", "max", "count_distinct"] {
            let block = format!(
                "queries:\n  - query: x\n    {measure}: size\ncases:\n  - condition: a > 7\n"
            );
            let extracted = run(&block).unwrap();
            assert_eq!(extracted.model.trigger, None, "{measure}");
            assert_eq!(
                condition_notes(&extracted),
                [format!(
                    "the condition \"a > 7\" compares the {measure} of query \"a\", not a row \
                     count; the backtester evaluates it on the aggregates"
                )
                .as_str()],
                "{measure}"
            );
        }
        // A measure on another query than the one compared is not the compared
        // one's: `b` is a plain count and `a` a sum.
        let two =
            "queries:\n  - query: x\n    sum: size\n  - query: y\ncases:\n  - condition: b > 7\n";
        assert_eq!(
            run(two).unwrap().model.trigger.map(|t| t.threshold),
            Some(7)
        );
        // A named query is found by its name, not its position.
        let named = "queries:\n  - name: big\n    query: x\n    sum: size\ncases:\n  - condition: big > 7\n";
        assert_eq!(run(named).unwrap().model.trigger, None);
        let renamed = "queries:\n  - name: big\n    query: x\n    sum: size\n  - query: y\ncases:\n  - condition: b > 7\n";
        assert_eq!(
            run(renamed).unwrap().model.trigger.map(|t| t.threshold),
            Some(7)
        );
        // `new_value`'s own measure is not a count compared either, and has no
        // case condition to compare.
        assert!(MEASURES.iter().all(|measure| *measure != "new_value"));
    }

    #[test]
    fn a_sequence_has_no_trigger() {
        let block = "queries:\n  - query: x\ncases:\n  - condition: s2 > 3\ndetection:\n  method: sequence\n  steps:\n    - name: s1\n      condition: a > 1\n      window: 5m\n    - name: s2\n      condition: a > 1\n      window: 5m\n      within: 5m\n";
        let extracted = run(block).unwrap();
        assert_eq!(extracted.model.trigger, None);
        assert_eq!(condition_notes(&extracted), Vec::<&str>::new());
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
            "detection.window \"5\" is not a Datadog window"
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
                .any(|line| line.contains("is coarser than"));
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
    fn a_step_after_the_first_needs_a_within_and_they_add_up() {
        let block = |within: &str| {
            format!(
                "queries:\n  - query: x\ncases:\n  - condition: s3 > 0\ndetection:\n  method: sequence\n  steps:\n    - name: s1\n      window: 5m\n    - name: s2\n      window: 10m\n      within: 5m\n    - name: s3\n      window: 30m\n{within}"
            )
        };
        assert_eq!(
            kind(run(&block(""))),
            "detection.steps[2].within is required"
        );
        assert_eq!(
            kind(run(&block("      within: \"\"\n"))),
            "detection.steps[2].within is required"
        );
        let extracted = run(&block("      within: 1m\n")).unwrap();
        // 5m + 1m, and the longest window is read.
        assert_eq!(
            extracted.model.correlation.unwrap().within,
            Duration::from_mins(6)
        );
        assert_eq!(extracted.schedule.lookback(), Duration::from_mins(30));
        assert!(
            extracted
                .unverified
                .iter()
                .any(|line| line.contains("can only count more")),
            "{:?}",
            extracted.unverified
        );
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
            Some("2026-12-01T08:30:00".to_owned())
        );
        // Nothing is said of the zone or the start.
        assert!(
            !utc.unverified.iter().any(|line| line.contains("schedule.")),
            "{:?}",
            utc.unverified
        );
    }

    #[test]
    fn a_schedule_is_read_in_its_zone_and_its_rrule_and_zone_are_checked() {
        let scheduled = |rrule: &str, zone: &str| {
            rule(
                "a > 1",
                &format!("schedule:\n  rrule: {rrule}\n  timezone: {zone}\n"),
            )
        };
        for zone in ["UTC", "Etc/UTC"] {
            assert!(run(&scheduled("FREQ=DAILY", zone)).is_ok(), "{zone}");
        }
        // A zone other than UTC is read: its daylight saving time is the run's,
        // and the plan says what the vendor does not state (#3710).
        for zone in ["Europe/Brussels", "America/New_York", "Asia/Tokyo"] {
            let extracted = run(&scheduled("FREQ=DAILY", zone)).unwrap();
            assert!(matches!(
                &extracted.schedule,
                Schedule::Recurrence { zone: held, .. } if held == zone
            ));
            let note = format!(
                "the schedule is read on the clock of {zone}, daylight saving time \
                 included: a rule that fires every hour, minute or second (with no BYHOUR) runs at \
                 every real instant of a matching local time (a repeated one twice, a skipped one \
                 never), and a fixed local hour runs once: later by the length of the gap \
                 when the clock skips it, at its first occurrence when it repeats it; \
                 schedule.start is a time on that clock; Datadog states none of this \
                 (unverified)"
            );
            assert_eq!(
                extracted
                    .unverified
                    .iter()
                    .filter(|held| **held == note)
                    .count(),
                1,
                "{zone}"
            );
        }
        // UTC has no clock change to be unsure of
        let utc = run(&scheduled("FREQ=DAILY", "UTC")).unwrap();
        assert!(
            utc.unverified
                .iter()
                .all(|note| !note.contains("daylight saving"))
        );
        // A zone that does not exist, and a name that only looks like UTC, are
        // not zones: they are refused as such, before the UTC test.
        for zone in ["Mars/Phobos", "utc", "UTC ", "Ｕ東京"] {
            assert_eq!(
                kind(run(&scheduled("FREQ=DAILY", &format!("\"{zone}\"")))),
                format!("schedule.timezone {zone:?} is not a time zone"),
                "{zone}"
            );
        }
        assert!(
            kind(run(&scheduled("FREQ=BANANA", "UTC")))
                .starts_with("schedule.rrule is not valid: "),
        );
        assert!(
            kind(run(&scheduled("freq=daily", "UTC"))).starts_with("schedule.rrule is not valid: "),
        );
    }

    #[test]
    fn a_scheduled_rule_reads_a_window_and_a_start_that_exists() {
        let scheduled = |window: &str, start: &str| {
            rule(
                "a > 1",
                &format!(
                    "detection:\n  window: {window}\nsignal:\n  keep_alive: 1d\n  max_duration: 1d\nschedule:\n  rrule: FREQ=DAILY\n  timezone: UTC\n{start}"
                ),
            )
        };
        assert_eq!(
            kind(run(&scheduled("0", ""))),
            "a scheduled rule with detection.window 0 reads no events"
        );
        let one_minute = run(&scheduled("1m", "")).unwrap();
        assert_eq!(one_minute.schedule.lookback(), Duration::from_mins(1));
        // A date that is not a date is refused where it is read, not dropped.
        assert_eq!(
            kind(run(&scheduled("1m", "  start: \"2026-02-30T00:00:00\"\n"))),
            "schedule.start \"2026-02-30T00:00:00\" is not YYYY-MM-DDThh:mm:ss"
        );
        assert_eq!(
            kind(run(&scheduled(
                "1m",
                "  start: \"９９９９-01-01T00:00:00\"\n"
            ))),
            "schedule.start \"９９９９-01-01T00:00:00\" is not YYYY-MM-DDThh:mm:ss"
        );
    }

    #[test]
    fn a_threshold_window_of_zero_keeps_no_signal_open_unless_the_block_says_so() {
        let zero = |signal: &str| {
            run(&rule(
                "a > 1",
                &format!("detection:\n  window: 0\n{signal}"),
            ))
            .unwrap()
        };
        assert_eq!(
            zero("").model.dedup,
            Dedup::OpenSignal {
                keep_alive: Duration::ZERO,
                max_duration: Duration::ZERO
            }
        );
        assert_eq!(
            zero("signal:\n  keep_alive: 0\n").model.dedup,
            Dedup::OpenSignal {
                keep_alive: Duration::ZERO,
                max_duration: Duration::ZERO
            }
        );
        // What the block writes is read, the model's to refuse.
        assert_eq!(
            zero("signal:\n  keep_alive: 1h\n").model.dedup,
            Dedup::OpenSignal {
                keep_alive: Duration::from_hours(1),
                max_duration: Duration::ZERO
            }
        );
        // A window of 0 under another method is not the threshold's zero: a
        // sequence has no window, and a real window has the defaults.
        assert_eq!(
            run(&rule("a > 1", "")).unwrap().model.dedup,
            Dedup::OpenSignal {
                keep_alive: Duration::from_hours(1),
                max_duration: Duration::from_hours(24)
            }
        );
    }

    #[test]
    fn the_signal_grouping_default_is_said_and_multi_byte_fields_are_kept_whole() {
        let extracted = run(
            "queries:\n  - query: x\n    group_by: [\"@usr.名前\", \"@réseau.ip\"]\ncases:\n  - condition: a > 1\n",
        )
        .unwrap();
        assert_eq!(extracted.model.group_by, ["@usr.名前", "@réseau.ip"]);
        assert!(
            extracted
                .unverified
                .iter()
                .any(|line| line.starts_with("signal.group_by is not set")
                    && line.contains("@usr.名前")),
            "{:?}",
            extracted.unverified
        );
        // Set: it is the model's, and said only when coarser.
        let finer = run(
            "queries:\n  - query: x\n    group_by: [\"@usr.名前\"]\ncases:\n  - condition: a > 1\nsignal:\n  group_by: [\"@usr.名前\"]\n",
        )
        .unwrap();
        assert_eq!(finer.model.group_by, ["@usr.名前"]);
        assert!(
            !finer
                .unverified
                .iter()
                .any(|line| line.contains("signal.group_by")),
            "{:?}",
            finer.unverified
        );
        // No group_by anywhere: nothing to say about signal grouping.
        let none = run("queries:\n  - query: x\ncases:\n  - condition: a > 1\n").unwrap();
        assert!(
            !none
                .unverified
                .iter()
                .any(|line| line.contains("signal.group_by"))
        );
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
