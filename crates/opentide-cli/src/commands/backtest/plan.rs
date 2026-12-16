//! `opentide backtest --plan`: what would be measured and how, with no
//! tenant, no credential and no network (`specs/backtest.md`, Usage).
//!
//! For each rule on each tenant its release reaches: the status and the
//! strategy it is reached under, the schedule and alert model its block
//! extracts to, and what the extraction says besides (where the source is,
//! behaviours left unmodelled, why alerts are not counted). A rule with no
//! tenant says why (`plan::unrouted_reason`), a retired rule is `skipped`, an
//! inert one has no result.
//!
//! The planner's own part (the runs, the plan and fidelity it expects, the
//! queries it would send) and the budget with each key's source join this
//! document with issues #3702 and #3635.

use std::path::Path;

use opentide_compile::backtest::Window;
use opentide_compile::backtest::schedule::{Schedule, duration_text};

use super::route::{Disposition, Entry, Routed};
use super::select::Selected;
use super::{Args, COMMAND, Context, Request, Scope, render};
use crate::commands::result::{ExitCode, Status};
use crate::commands::{Block, Report};
use crate::envelope::Failure;
use crate::json::{Json, Object};
use crate::render::text::Text;

/// The `--plan` report.
pub fn report(
    args: &Args,
    request: &Request,
    window: &Window,
    selected: &Selected,
    routed: &Routed,
    cx: &Context<'_>,
) -> Report {
    let mut data = document(request, window, routed);
    data.insert(
        "selection_warnings".into(),
        Json::Array(selected.warnings.iter().map(Json::str).collect()),
    );
    let mut report = Report::completed(COMMAND, data.clone());
    report.outcome.summary = data
        .get("summary")
        .and_then(Json::as_object)
        .cloned()
        .unwrap_or_default();
    if selected.rules.is_empty() {
        report.outcome.status = Status::Skipped;
        report.outcome.message = match request.scope {
            Scope::Changed => "No rule file changed, so there is nothing to plan".to_owned(),
            Scope::All | Scope::Named => "No rule selected".to_owned(),
        };
    }
    let text = text(routed);
    let json = crate::json::document_text(&Json::Object(data), true);
    let shown = if request.format == render::Format::Json {
        &json
    } else {
        &text
    };
    match args.output.as_deref() {
        Some(output) => {
            match crate::commands::findings::write_report(Path::new(output), cx.cwd, shown) {
                Ok(path) => {
                    report
                        .outcome
                        .data
                        .insert("output".into(), Json::str(path.to_string_lossy().as_ref()));
                    report.body = body(routed);
                }
                Err(error) => {
                    return Report::failed(
                        COMMAND,
                        ExitCode::Usage,
                        Failure::new(
                            "output_not_written",
                            format!("{output} could not be written: {error}"),
                        ),
                    );
                }
            }
        }
        None if request.format == render::Format::Json => report.whole_stdout = Some(json),
        None => report.body = body(routed),
    }
    report
}

/// A rule's reference, as the results print it.
fn rule_json(rule: &opentide_compile::backtest::RuleRef) -> Json {
    Json::object([
        ("uuid", Json::str(&rule.uuid)),
        ("name", Json::str(&rule.name)),
        ("path", Json::str(&rule.path)),
    ])
}

/// One entry of the plan.
fn entry_json(entry: &Entry) -> Json {
    let mut object = Object::new();
    object.insert("rule".into(), rule_json(&entry.rule));
    object.insert("platform".into(), Json::str(entry.platform.as_str()));
    object.insert("tenant".into(), Json::str(&entry.tenant));
    object.insert("status".into(), Json::str(&entry.status));
    object.insert("strategy".into(), Json::str(entry.strategy.name()));
    object.insert("reached_as".into(), Json::str(entry.reached_as.name()));
    object.insert("change".into(), Json::str(entry.change.name()));
    match &entry.disposition {
        Disposition::Retired => {
            object.insert("disposition".into(), Json::str("retired"));
            object.insert("reason".into(), Json::str("retired"));
        }
        Disposition::Invalid(reason) => {
            object.insert("disposition".into(), Json::str("invalid"));
            object.insert("reason".into(), Json::str(reason));
        }
        Disposition::Measure(extracted) => match extracted.as_ref() {
            Err(reason) => {
                object.insert("disposition".into(), Json::str("unsupported"));
                object.insert("reason".into(), Json::str(reason.to_string()));
            }
            Ok(extracted) => {
                object.insert("disposition".into(), Json::str("measure"));
                object.insert("reason".into(), Json::Null);
                let schedule = &extracted.schedule;
                object.insert(
                    "schedule".into(),
                    Json::object([
                        (
                            "every",
                            schedule
                                .every()
                                .map_or(Json::Null, |every| Json::Str(duration_text(every))),
                        ),
                        (
                            "cron",
                            schedule
                                .pattern()
                                .filter(|(kind, _, _)| *kind == "cron")
                                .map_or(Json::Null, |(_, expression, _)| Json::str(expression)),
                        ),
                        (
                            "rrule",
                            schedule
                                .pattern()
                                .filter(|(kind, _, _)| *kind == "rrule")
                                .map_or(Json::Null, |(_, expression, _)| Json::str(expression)),
                        ),
                        (
                            "zone",
                            schedule
                                .pattern()
                                .map_or(Json::Null, |(_, _, zone)| Json::str(zone)),
                        ),
                        ("lookback", Json::Str(duration_text(schedule.lookback()))),
                        ("delay", Json::Str(duration_text(schedule.delay()))),
                        ("clock", Json::str(schedule.clock().name())),
                        ("streaming", Json::Bool(schedule.is_streaming())),
                    ]),
                );
                object.insert(
                    "alert_model".into(),
                    serde_json::to_value(&extracted.model)
                        .map_or(Json::Null, |value| Json::from(&value)),
                );
                object.insert(
                    "retention".into(),
                    extracted
                        .retention
                        .map_or(Json::Null, |kept| Json::Str(duration_text(kept))),
                );
                object.insert(
                    "source".into(),
                    extracted
                        .source_note
                        .as_deref()
                        .map_or(Json::Null, Json::str),
                );
                object.insert(
                    "unverified".into(),
                    Json::Array(extracted.unverified.iter().map(Json::str).collect()),
                );
                object.insert(
                    "not_counted".into(),
                    extracted
                        .not_counted
                        .as_deref()
                        .map_or(Json::Null, Json::str),
                );
            }
        },
    }
    Json::Object(object)
}

/// The document: `{mode, selection, window, entries, unrouted, inert,
/// summary}`.
fn document(request: &Request, window: &Window, routed: &Routed) -> Object {
    let count = |what: fn(&Entry) -> bool| {
        Json::from(routed.entries.iter().filter(|entry| what(entry)).count())
    };
    let mut object = Object::new();
    object.insert("mode".into(), Json::str("plan"));
    object.insert(
        "selection".into(),
        Json::str(match request.scope {
            Scope::Changed => "changed",
            Scope::All => "all",
            Scope::Named => "named",
        }),
    );
    object.insert("window".into(), window.to_json());
    object.insert(
        "entries".into(),
        Json::Array(routed.entries.iter().map(entry_json).collect()),
    );
    object.insert(
        "unrouted".into(),
        Json::Array(
            routed
                .unrouted
                .iter()
                .map(|block| {
                    Json::object([
                        ("rule", rule_json(&block.rule)),
                        ("platform", Json::str(block.platform.as_str())),
                        ("status", Json::str(&block.status)),
                        ("reason", Json::str(&block.reason)),
                    ])
                })
                .collect(),
        ),
    );
    object.insert(
        "inert".into(),
        Json::Array(
            routed
                .inert
                .iter()
                .map(|block| {
                    Json::object([
                        ("rule", rule_json(&block.rule)),
                        ("platform", Json::str(block.platform.as_str())),
                        ("status", Json::str(&block.status)),
                    ])
                })
                .collect(),
        ),
    );
    object.insert(
        "summary".into(),
        Json::object([
            (
                "measure",
                count(|entry| {
                    matches!(&entry.disposition, Disposition::Measure(result) if result.is_ok())
                }),
            ),
            (
                "unsupported",
                count(|entry| {
                    matches!(&entry.disposition, Disposition::Measure(result) if result.is_err())
                }),
            ),
            (
                "retired",
                count(|entry| matches!(entry.disposition, Disposition::Retired)),
            ),
            (
                "invalid",
                count(|entry| matches!(entry.disposition, Disposition::Invalid(_))),
            ),
            ("unrouted", Json::from(routed.unrouted.len())),
            ("inert", Json::from(routed.inert.len())),
        ]),
    );
    object
}

/// How a schedule reads in the plan's text: `every 1h`, `cron */15 * * * * (UTC)`
/// or `rrule FREQ=DAILY (Europe/Brussels)`, then the lookback and delay; a
/// streaming schedule has only its delay. A cron expression and a zone are the
/// block's own text, so control characters are replaced: the text goes to
/// `--output` as it is, and a newline in an expression would start a line of
/// the file that no rule wrote.
fn schedule_text(schedule: &Schedule) -> String {
    if schedule.is_streaming() {
        return format!("streaming, delay {}", duration_text(schedule.delay()));
    }
    let when = schedule.every().map_or_else(
        || {
            schedule
                .pattern()
                .map_or_else(String::new, |(kind, expression, zone)| {
                    format!("{kind} {} ({})", printable(expression), printable(zone))
                })
        },
        |every| format!("every {}", duration_text(every)),
    );
    format!(
        "{when}, lookback {}, delay {}",
        duration_text(schedule.lookback()),
        duration_text(schedule.delay())
    )
}

/// `text` with each control character (a newline, an escape) replaced by `?`.
fn printable(text: &str) -> String {
    text.chars()
        .map(|c| if c.is_control() { '?' } else { c })
        .collect()
}

/// Printed under an entry whose trigger a cut read can also meet.
const CUT_READ_NOTE: &str = "  a cut read is no bound under this `<`, `<=`, `==` or `!=` trigger: such a result is incomplete, never over";

/// The plan as lines.
fn lines(routed: &Routed) -> Vec<String> {
    let mut lines = Vec::new();
    for entry in &routed.entries {
        let place = format!("{}/{}", entry.platform, entry.tenant);
        let what = match &entry.disposition {
            Disposition::Retired => "skipped (retired)".to_owned(),
            Disposition::Invalid(reason) => format!("invalid: {reason}"),
            Disposition::Measure(extracted) => match extracted.as_ref() {
                Err(reason) => format!("unsupported: {reason}"),
                Ok(extracted) => schedule_text(&extracted.schedule),
            },
        };
        lines.push(format!(
            "{place}  {} ({})  {} as {}: {what}",
            entry.rule.name,
            entry.rule.uuid,
            entry.status,
            entry.reached_as.name()
        ));
        if let Disposition::Measure(extracted) = &entry.disposition
            && let Ok(extracted) = extracted.as_ref()
            && !extracted.model.cut_is_a_bound()
        {
            lines.push(CUT_READ_NOTE.to_owned());
        }
    }
    for block in &routed.unrouted {
        lines.push(format!(
            "{}  {} ({})  {}: {}",
            block.platform, block.rule.name, block.rule.uuid, block.status, block.reason
        ));
    }
    for block in &routed.inert {
        lines.push(format!(
            "{}  {} ({})  {}: inert, no result",
            block.platform, block.rule.name, block.rule.uuid, block.status
        ));
    }
    lines
}

/// The plan as the text `--output` writes.
fn text(routed: &Routed) -> String {
    let mut text = lines(routed).join("\n");
    if !text.is_empty() {
        text.push('\n');
    }
    text
}

/// The plan as the report's body.
fn body(routed: &Routed) -> Vec<Block> {
    let lines: Vec<Text> = lines(routed).iter().map(|line| Text::plain(line)).collect();
    if lines.is_empty() {
        Vec::new()
    } else {
        vec![Block::Lines(lines)]
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use opentide_compile::backtest::Clock;

    use super::*;

    fn cron(expression: &str, zone: &str) -> Schedule {
        Schedule::Cron {
            expression: expression.into(),
            zone: zone.into(),
            lookback: Duration::from_mins(15),
            delay: Duration::ZERO,
            clock: Clock::Event,
        }
    }

    #[test]
    fn a_cron_reads_as_its_expression_and_zone() {
        assert_eq!(
            schedule_text(&cron("*/15 * * * *", "UTC")),
            "cron */15 * * * * (UTC), lookback 15m, delay 0m"
        );
    }

    #[test]
    fn a_recurrence_reads_as_its_rule_and_zone() {
        let recurrence = Schedule::Recurrence {
            rrule: "FREQ=DAILY;INTERVAL=1".into(),
            zone: "Europe/Brussels".into(),
            start: None,
            lookback: Duration::from_hours(24),
            delay: Duration::ZERO,
            clock: Clock::Event,
        };
        assert_eq!(
            schedule_text(&recurrence),
            "rrule FREQ=DAILY;INTERVAL=1 (Europe/Brussels), lookback 1d, delay 0m"
        );
    }

    #[test]
    fn an_interval_and_a_streaming_schedule_read_as_before() {
        let interval = Schedule::interval(
            Duration::from_hours(1),
            Duration::from_hours(2),
            Duration::from_mins(5),
            Clock::Event,
        );
        assert_eq!(schedule_text(&interval), "every 1h, lookback 2h, delay 5m");
        let streaming = Schedule::Streaming {
            delay: Duration::from_mins(2),
            clock: Clock::Event,
        };
        assert_eq!(schedule_text(&streaming), "streaming, delay 2m");
    }

    #[test]
    fn a_control_character_in_an_expression_or_a_zone_never_starts_a_line() {
        let forged = cron("0 * * * *\n[rule] injected\u{1b}[31m", "UTC\r\nX");
        let text = schedule_text(&forged);
        assert!(!text.contains(['\n', '\r', '\u{1b}']), "{text:?}");
        assert_eq!(
            text,
            "cron 0 * * * *?[rule] injected?[31m (UTC??X), lookback 15m, delay 0m"
        );
    }
}
