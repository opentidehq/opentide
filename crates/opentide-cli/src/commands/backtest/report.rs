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
        window: window.clone(),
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
        report.outcome.message = message.clone();
        report.outcome.failure = Some(Failure::new(code, message));
    } else {
        report.outcome.message = format!("{} measured, none at error", results.len());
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
