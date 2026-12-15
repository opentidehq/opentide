//! The report of a run that measured: the `--json` document (10b's), the text
//! of `--format`, the status and the exit code.
//!
//! The exit code is the gate's (`gate::exit_code`): 1 when a result is at level
//! `error`, else 0, and nothing else here sets 1. A run that could not start
//! (a usage error, an invalid `backtest.toml`) is 2 and never gets here, and a
//! tenant that could not be queried is `unreachable` at the budget's
//! `unmeasured` level, so it fails only when the gate says so.

use std::path::Path;

use opentide_compile::backtest::gate::exit_code;
use opentide_compile::backtest::{BacktestResult, Level, Status, Window};

use super::{COMMAND, Context, Request, render};
use crate::commands::result::{ExitCode, Status as Outcome};
use crate::commands::{Block, Report};
use crate::envelope::Failure;
use crate::json::Json;
use crate::render::text::Text;

/// `failure.code` of a run with a result over its budget at level `error`.
pub const OVER_BUDGET: &str = "backtest_over_budget";
/// `failure.code` of a run whose only result at `error` could not be measured
/// (`incomplete`, `unreachable`).
pub const UNMEASURED: &str = "backtest_unmeasured";

/// The report of `results`.
pub fn report(
    args: &super::Args,
    request: &Request,
    window: &Window,
    results: Vec<BacktestResult>,
    secrets: Vec<String>,
    max_exception_days: u32,
    cx: &Context<'_>,
) -> Report {
    let shown = render::Report {
        window: *window,
        results: results.clone(),
        today: jiff::tz::Offset::UTC.to_datetime(cx.now).date(),
        max_exception_days,
        secrets,
        version: cx.version.to_owned(),
    };
    let mut report = Report::completed(
        COMMAND,
        render::json::document(window, &shown_results(&shown))
            .as_object()
            .cloned()
            .unwrap_or_default(),
    );
    let pairs: Vec<(Status, Level)> = results
        .iter()
        .map(|result| (result.status, result.level))
        .collect();
    report.outcome.summary = report
        .outcome
        .data
        .get("summary")
        .and_then(Json::as_object)
        .cloned()
        .unwrap_or_default();
    if exit_code(&pairs) == 1 {
        let (code, message) = failure(&results);
        report.outcome.status = Outcome::Failed;
        report.outcome.exit_code = ExitCode::Failure;
        report.outcome.message.clone_from(&message);
        report.outcome.failure = Some(Failure::new(code, message));
    } else {
        report.outcome.message = passed_message(results.iter().map(|result| result.status));
    }
    let text = render::emit(request.format, &shown);
    match (args.format.is_some(), args.output.as_deref()) {
        (_, Some(output)) => {
            match crate::commands::findings::write_report(Path::new(output), cx.cwd, &text) {
                Ok(path) => {
                    report
                        .outcome
                        .data
                        .insert("output".into(), Json::str(path.to_string_lossy().as_ref()));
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
            report.body = table_body(&shown);
        }
        (true, None) => report.whole_stdout = Some(text),
        (false, None) => report.body = lines(&text),
    }
    report
}

/// The message of a run with no result at level `error`: how many results were
/// measured, and how many were not (`skipped`, `unreachable`, `unsupported`:
/// nothing was counted for them), so that a run of tenants that could not be
/// queried does not say it measured them.
fn passed_message(statuses: impl Iterator<Item = Status>) -> String {
    let (mut measured, mut not_measured) = (0_usize, 0_usize);
    for status in statuses {
        match status {
            Status::Skipped | Status::Unreachable | Status::Unsupported => not_measured += 1,
            _ => measured += 1,
        }
    }
    if not_measured == 0 {
        format!("{measured} measured, none at error")
    } else {
        format!("{measured} measured, {not_measured} not measured, none at error")
    }
}

/// The results as the `--json` document lists them (the renderer's own order
/// and redaction are `emit`'s; the document is the results as measured).
fn shown_results(report: &render::Report) -> Vec<BacktestResult> {
    let mut sorted = report.results.clone();
    sorted.sort_by(|a, b| {
        (a.platform, &a.tenant, &a.rule.uuid).cmp(&(b.platform, &b.tenant, &b.rule.uuid))
    });
    render::redacted(&sorted, &report.secrets)
}

/// The failure code and message of a run with a result at `error`.
fn failure(results: &[BacktestResult]) -> (&'static str, String) {
    let at_error: Vec<&BacktestResult> = results
        .iter()
        .filter(|result| result.level == Level::Error)
        .collect();
    let count = |status: Status| at_error.iter().filter(|r| r.status == status).count();
    let over = count(Status::Over) + count(Status::WouldDeactivate);
    if over > 0 {
        (
            OVER_BUDGET,
            format!(
                "{} over budget",
                crate::render::progress::plural(over, "result", None)
            ),
        )
    } else {
        (
            UNMEASURED,
            format!(
                "{} could not be measured",
                crate::render::progress::plural(at_error.len(), "result", None)
            ),
        )
    }
}

/// The table as the body of the text modes.
fn table_body(report: &render::Report) -> Vec<Block> {
    lines(&render::emit(render::Format::Table, report))
}

/// `text` as the lines of a body.
fn lines(text: &str) -> Vec<Block> {
    let lines: Vec<Text> = text.lines().map(Text::plain).collect();
    if lines.is_empty() {
        Vec::new()
    } else {
        vec![Block::Lines(lines)]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_compile::backtest::{Measurement, ResolvedBudget, RuleRef};
    use opentide_schema::platforms::PlatformId;

    fn result(status: Status, level: Level) -> BacktestResult {
        BacktestResult {
            rule: RuleRef {
                uuid: "00000000-0000-4000-8047-000000000001".into(),
                name: "R".into(),
                path: "objects/rules/r.yaml".into(),
            },
            platform: PlatformId::Sentinel,
            tenant: "prod".into(),
            measurement: Measurement::empty(Window::ending_before(
                "2026-12-04T05:00:00Z".parse().unwrap(),
                14,
            )),
            status,
            level,
            reason: None,
            base: None,
            budget: ResolvedBudget::bundled(),
            breaches: Vec::new(),
            exception: None,
            samples: Vec::new(),
            cause: None,
        }
    }

    /// The code says what failed: a result over its budget (or that would
    /// deactivate the rule) is `backtest_over_budget`, and only results that
    /// could not be measured are `backtest_unmeasured`.
    #[test]
    fn the_failure_code_names_what_failed() {
        let code = |results: Vec<BacktestResult>| failure(&results).0;
        assert_eq!(code(vec![result(Status::Over, Level::Error)]), OVER_BUDGET);
        assert_eq!(
            code(vec![result(Status::WouldDeactivate, Level::Error)]),
            OVER_BUDGET
        );
        assert_eq!(
            code(vec![result(Status::Unreachable, Level::Error)]),
            UNMEASURED
        );
        assert_eq!(
            code(vec![result(Status::Incomplete, Level::Error)]),
            UNMEASURED
        );
        // One over beside one unmeasured is still over budget.
        assert_eq!(
            code(vec![
                result(Status::Unreachable, Level::Error),
                result(Status::Over, Level::Error),
            ]),
            OVER_BUDGET
        );
        // Only a result at `error` counts: an over result at `warning` does not.
        assert_eq!(
            code(vec![
                result(Status::Over, Level::Warning),
                result(Status::Unreachable, Level::Error),
            ]),
            UNMEASURED
        );
    }

    #[test]
    fn the_message_counts_the_results_at_error() {
        let results = vec![
            result(Status::Over, Level::Error),
            result(Status::Over, Level::Error),
            result(Status::Over, Level::Warning),
        ];
        assert_eq!(failure(&results).1, "2 results over budget");
        assert_eq!(
            failure(&[result(Status::Unreachable, Level::Error)]).1,
            "1 result could not be measured"
        );
    }

    #[test]
    fn a_result_nothing_was_counted_for_is_not_a_measured_one() {
        assert_eq!(
            passed_message([Status::Within, Status::NoData, Status::Over].into_iter()),
            "3 measured, none at error"
        );
        assert_eq!(
            passed_message([Status::Unreachable, Status::Unreachable].into_iter()),
            "0 measured, 2 not measured, none at error"
        );
        assert_eq!(
            passed_message(
                [
                    Status::Within,
                    Status::Skipped,
                    Status::Unsupported,
                    Status::Unreachable
                ]
                .into_iter()
            ),
            "1 measured, 3 not measured, none at error"
        );
        // Not counted for want of data is still a measurement: the platform answered.
        assert_eq!(
            passed_message(
                [Status::Incomplete, Status::Excepted, Status::Grandfathered].into_iter()
            ),
            "3 measured, none at error"
        );
    }
}
