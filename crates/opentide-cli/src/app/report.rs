//! A command's report, printed in the run's mode.

use super::{KEEPING_DOCUMENT, KEPT_DOCUMENT, Run, data_text};
use crate::commands::result::ExitCode;
use crate::envelope::{INTERRUPTED_EXIT_CODE, Outcome};
use crate::json::document_text;
use crate::mode::Mode;
use crate::render::outcome::Console;
use crate::render::text::Text;
use std::io::Write;

impl Run<'_> {
    /// Prints `report` in this run's mode; its exit code.
    pub(super) fn emit_report(
        &self,
        report: &crate::commands::Report,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        if let Some(code) = self.report_ends_early(report, out, err)? {
            return Ok(code);
        }
        let outcome = &report.outcome;
        if !report.stderr_first.is_empty() {
            err.write_all(report.stderr_first.as_bytes())?;
            err.flush()?;
        }
        let events = self.step_events_at_once(report, err)?;
        if self.mode == Mode::Json {
            return self.emit_report_json(report, out);
        }
        self.write_steps_and_log(report, events, err)?;
        self.write_ci_summary(report, out)?;
        let stdout = self.console(self.host.stdout_tty);
        if let Some(whole) = &report.whole_stdout {
            if self.mode != Mode::Mcp {
                out.write_all(whole.as_bytes())?;
            }
            out.flush()?;
            return Ok(outcome.exit_code.code());
        }
        if self.mode != Mode::Mcp {
            self.write_body(report, stdout, out, err)?;
        }
        if report.body_only && outcome.exit_code == ExitCode::Success {
            out.flush()?;
            err.flush()?;
            return Ok(outcome.exit_code.code());
        }
        self.unparsed_file_frames(outcome, err)?;
        self.write_result(report, stdout, out, err)?;
        Ok(outcome.exit_code.code())
    }

    /// The reports that print nothing more: one a Ctrl-C stopped, one that
    /// exits bare, and a usage error the command found itself, which is
    /// refused as a clap error is. Keeps the document `--json` reads back
    /// for `run_keeping_document` first. The exit code, `None` otherwise.
    fn report_ends_early(
        &self,
        report: &crate::commands::Report,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<Option<i32>> {
        if self.interrupted() {
            return Ok(Some(INTERRUPTED_EXIT_CODE));
        }
        let outcome = &report.outcome;
        if KEEPING_DOCUMENT.with(std::cell::Cell::get) {
            let document = outcome.document(self.duration_ms());
            KEPT_DOCUMENT.with(|kept| *kept.borrow_mut() = Some(document));
        }
        if report.bare_exit {
            out.flush()?;
            err.flush()?;
            return Ok(Some(outcome.exit_code.code()));
        }
        if report.usage_notes
            && let Some(failure) = &outcome.failure
        {
            let words: Vec<String> = outcome
                .command
                .split_whitespace()
                .map(str::to_owned)
                .collect();
            return self.refuse(&words, failure.clone(), out, err).map(Some);
        }
        Ok(None)
    }

    /// Whether the steps' rows print one by one, each as its step ends, and
    /// not all at once.
    fn rows_one_by_one(&self, report: &crate::commands::Report) -> bool {
        !report.steps.is_empty()
            && !matches!(self.mode, Mode::Json | Mode::Mcp)
            && !self.globals.quiet
            && (self.mode != Mode::Human || !self.host.stderr_tty)
    }

    /// Each finished step's `OPENTIDE_PROGRESS=json` event, in every mode:
    /// before its row where the rows print one by one, else all at once, which
    /// this writes. The number of steps the events count, if they are on.
    fn step_events_at_once(
        &self,
        report: &crate::commands::Report,
        err: &mut dyn Write,
    ) -> std::io::Result<Option<usize>> {
        let events = report
            .step_events
            .filter(|_| crate::render::progress::Progress::from_env(self.env).enabled());
        if let Some(total) = events
            && !self.rows_one_by_one(report)
        {
            for (index, step) in report.steps.iter().enumerate() {
                err.write_all(step_event(index + 1, step, total).as_bytes())?;
            }
            err.flush()?;
        }
        Ok(events)
    }

    /// The `--json` document, with the report's warnings; its exit code.
    fn emit_report_json(
        &self,
        report: &crate::commands::Report,
        out: &mut dyn Write,
    ) -> std::io::Result<i32> {
        let outcome = &report.outcome;
        for line in &report.after_steps {
            line.log();
        }
        let mut document = outcome.document(self.duration_ms());
        if let crate::json::Json::Object(members) = &mut document {
            crate::envelope::put_warnings(members, &report.warnings);
        }
        out.write_all(document_text(&document, self.indent).as_bytes())?;
        out.flush()?;
        Ok(outcome.exit_code.code())
    }

    /// The steps' checklist or rows on stderr, and the log lines that came
    /// with them, above the checklist or after the rows.
    fn write_steps_and_log(
        &self,
        report: &crate::commands::Report,
        events: Option<usize>,
        err: &mut dyn Write,
    ) -> std::io::Result<()> {
        let mut logged = false;
        if !report.steps.is_empty() && self.mode != Mode::Mcp && !self.globals.quiet {
            let console = self.console(self.host.stderr_tty);
            if self.mode == Mode::Human && self.host.stderr_tty {
                // The lines logged while the steps ran are written first, so
                // they end up above the checklist rather than inside it.
                for line in &report.after_steps {
                    line.log();
                }
                logged = true;
                err.write_all(
                    crate::render::progress::checklist(
                        &report.steps,
                        self.host.width.unwrap_or(80),
                        console.colour,
                    )
                    .as_bytes(),
                )?;
            } else {
                for (index, step) in report.steps.iter().enumerate() {
                    if let Some(total) = events {
                        err.write_all(step_event(index + 1, step, total).as_bytes())?;
                    }
                    err.write_all(
                        console
                            .line(&crate::render::progress::step_line(step))
                            .as_bytes(),
                    )?;
                }
            }
        }
        if !logged && !report.after_steps.is_empty() {
            // Log lines go to the log sink: the rows above reach it first.
            err.flush()?;
            for line in &report.after_steps {
                line.log();
            }
        }
        Ok(())
    }

    /// The run's CI summary, appended where the CI reads it; the lines the
    /// append reports go to stdout.
    fn write_ci_summary(
        &self,
        report: &crate::commands::Report,
        out: &mut dyn Write,
    ) -> std::io::Result<()> {
        let outcome = &report.outcome;
        if let Some(markdown) = &report.ci_summary
            && outcome.exit_code != ExitCode::Usage
        {
            use crate::render::{ci, summary};
            let markdown = summary::fit(markdown, summary::MAX_SUMMARY_BYTES);
            let written =
                ci::append_summary(&markdown, &outcome.command, self.mode, self.env, &self.cwd);
            for line in &written.stdout {
                out.write_all(format!("{line}\n").as_bytes())?;
            }
        }
        Ok(())
    }

    /// The command's own text: its blocks, laid out for `stdout`.
    fn write_body(
        &self,
        report: &crate::commands::Report,
        stdout: Console,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<()> {
        use crate::commands::Block;
        // Lines wrap at a terminal only: a pipe, a file, a CI log or an
        // agent keeps each line whole, a long path on one line, as 0.28.1
        // did (`docs/cli/json-output.md`, Output modes). 0 is no wrap.
        let width = if self.host.stdout_tty && self.mode != Mode::Agent {
            self.stdout_width()
        } else {
            0
        };
        for block in &report.body {
            match block {
                Block::Lines(lines) => {
                    for line in lines {
                        for row in line.wrap(width, &Text::default()) {
                            out.write_all(stdout.line(&row).as_bytes())?;
                        }
                    }
                }
                Block::Table(table) => {
                    for line in table.render(stdout.width) {
                        out.write_all(stdout.line(&line).as_bytes())?;
                    }
                }
                Block::Hanging(lines) => {
                    for (line, hang) in lines {
                        out.write_all(stdout.print_line(line, *hang).as_bytes())?;
                    }
                }
                Block::Raw(text) => out.write_all(text.as_bytes())?,
                Block::Stderr(text) => {
                    out.flush()?;
                    err.write_all(text.as_bytes())?;
                    err.flush()?;
                }
            }
        }
        Ok(())
    }

    /// The result's lines: the outcome, its note and help, the warnings and
    /// the next steps.
    fn write_result(
        &self,
        report: &crate::commands::Report,
        stdout: Console,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<()> {
        use crate::render::outcome::{ResultView, render_result};
        let outcome = &report.outcome;
        let view = ResultView {
            message: outcome.message.clone(),
            outcome: report.outcome_line.clone(),
            status: outcome.status.as_str().to_owned(),
            ok: outcome.ok(),
            outcome_kind: report.outcome_kind,
            failure: outcome
                .failure
                .as_ref()
                .map(|failure| (failure.code.clone(), failure.suggestion.clone())),
            // A result's `detail` is a `note:` and its `advice` a `help:`
            // under the outcome.
            detail: data_text(&outcome.data, "detail"),
            advice: data_text(&outcome.data, "advice"),
            warnings: report.warnings.clone(),
            next_actions: outcome.next_actions.clone(),
            numbered_next: report.numbered_next,
        };
        let (text_out, text_err) = render_result(
            &view,
            stdout,
            self.console(self.host.stderr_tty),
            self.mode,
            self.globals.quiet,
        );
        if self.mode != Mode::Mcp {
            out.write_all(text_out.as_bytes())?;
        }
        err.write_all(text_err.as_bytes())?;
        out.flush()?;
        err.flush()
    }

    /// The code frames of this run, drawn for `stderr`.
    pub(super) fn frames(&self, stderr: Console) -> crate::render::codeframe::Frames {
        crate::render::codeframe::Frames {
            colour: stderr.colour,
            links: self.mode == Mode::Human && self.host.stderr_tty,
            columns: stderr.width,
            highlight: self.mode == Mode::Human,
            cwd: self.cwd.clone(),
            env: self.env.clone(),
        }
    }

    /// A file a run could not read, framed like any other finding (B10, D9):
    /// the source line with the place marked, above the `✗` line that repeats
    /// `path:line:column`. A configuration TOML file that does not parse
    /// (`config_parse`, from `commands::open_for`) and a rule file that is not
    /// one mapping (`yaml_parse`, from `deploy`) carry the finding in the
    /// outcome's `diagnostics`; the text modes only.
    pub(super) fn unparsed_file_frames(
        &self,
        outcome: &Outcome,
        err: &mut dyn Write,
    ) -> std::io::Result<()> {
        if matches!(self.mode, Mode::Json | Mode::Mcp)
            || outcome.failure.as_ref().is_none_or(|failure| {
                ![crate::commands::CONFIG_PARSE, crate::commands::YAML_PARSE]
                    .contains(&failure.code.as_str())
            })
        {
            return Ok(());
        }
        let Some(crate::json::Json::Array(items)) = outcome.data.get("diagnostics") else {
            return Ok(());
        };
        let found: Vec<crate::render::diagnostic::Diagnostic> = items
            .iter()
            .filter_map(|item| serde_json::from_str(&item.to_compact()).ok())
            .collect();
        if found.is_empty() {
            return Ok(());
        }
        let frames = self.frames(self.console(self.host.stderr_tty));
        let mut sources = crate::render::diagnostic::SourceFiles::default();
        err.write_all(frames.render(&found, &mut sources, false).as_bytes())?;
        err.flush()
    }
}

/// The `OPENTIDE_PROGRESS=json` line of the `done`th of `total` steps.
fn step_event(done: usize, step: &crate::render::progress::Step, total: usize) -> String {
    crate::render::progress::event_line(&crate::render::progress::progress_event(
        &step.name,
        done,
        Some(total),
    ))
}
