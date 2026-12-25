//! The commands that ship rules: `deploy`, with and without `--dry-run`, and
//! `share` with its subcommands.

use super::Run;
use super::dispatch::Line;
use crate::commands::result::ExitCode;
use crate::envelope::{Failure, INTERRUPTED_EXIT_CODE, Outcome, code};
use crate::json::document_text;
use crate::mode::Mode;
use crate::render::outcome::OutcomeKind;
use crate::render::text::Text;
use crate::tree::RootCommand;
use anstyle::Style;
use clap::parser::ValueSource;
use std::io::Write;

impl Run<'_> {
    /// Runs `deploy` or `share`; the exit code, `None` where `command` is
    /// neither.
    pub(super) fn ship_command(
        &self,
        command: &RootCommand,
        line: &Line,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<Option<i32>> {
        match command {
            RootCommand::Deploy(deploy) => self.run_deploy(deploy, out, err).map(Some),
            RootCommand::Share(share) => {
                match self.share(share, &line.matches, &line.words.join(" ")) {
                    Ok(report) => self.emit_report(&report, out, err),
                    Err(failure) => self.refuse(&line.words, *failure, out, err),
                }
                .map(Some)
            }
            _ => Ok(None),
        }
    }

    /// `opentide deploy --dry-run`, from its parsed arguments.
    fn deploy(&self, args: &crate::tree::DeployArgs) -> crate::commands::deploy::DryRun {
        let parsed = crate::commands::deploy::Args::from(args);
        crate::commands::deploy::run(
            &parsed,
            &crate::commands::deploy::Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                debug: self.globals.debug || self.env.opentide_debug(),
                proxy: self.globals.proxy.as_deref(),
                now: jiff::Timestamp::now(),
            },
        )
    }

    /// `opentide deploy` without `--dry-run` (UC-4.6, #979): the plan, then
    /// each rule sent through its platform's connector, its line printed as
    /// it ends; the CI job summary's section.
    fn deploy_send(
        &self,
        args: &crate::tree::DeployArgs,
        parsed: crate::commands::deploy::Args,
    ) -> crate::commands::Report {
        use crate::commands::deploy_send::{Args, Context, run};
        let send_args = Args {
            strategies: parsed.strategies,
            all: parsed.all,
            uuids: parsed.uuids,
            files: parsed.files,
            platform: parsed.platform,
            wide: parsed.wide,
            keep_deprecated: parsed.keep_deprecated,
            skip_promotion: args.skip_promotion,
            skip_unconfigured: args.skip_unconfigured,
            persist_state_externally: args.persist_state_externally,
            change_states: args.change_states.clone(),
            prune: parsed.prune,
            retire_definitions: parsed.retire_definitions,
            allow_bulk: parsed.allow_bulk,
            tenants: Vec::new(),
            definitions: Vec::new(),
            splunk_macros: Vec::new(),
            // On unless `--no-verify` (RFC 0034).
            verify: args.verify.or(true),
            strict: args.strict,
            pace: crate::commands::deploy_send::Pace::default(),
        };
        let interrupt = &self.host.interrupt;
        let interrupted = || interrupt.requested();
        // The built-in platforms, then the platform plugins (UC-4.5b).
        let registry = crate::plugins::registry(&opentide_connectors::Environment::from_pairs(
            self.env.iter(),
        ));
        let mut lines = self.send_lines();
        lines.live = lines.terminal.then(|| self.host.width.unwrap_or(80));
        let sent = run(
            &send_args,
            &Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                proxy: self.globals.proxy.as_deref(),
                interrupted: &interrupted,
                now: jiff::Timestamp::now(),
                registry: &registry,
                lines,
                debug: self.globals.debug,
            },
        );
        let mut report = sent.report();
        report.ci_summary = Some(crate::render::summary::deploy_summary(
            &sent.result_json(),
            None,
            Some(false),
        ));
        report
    }

    /// The CI run's warning of a deploy over the workspace's platforms that
    /// matched no rule, on stdout before the result; none
    /// in the machine modes or outside CI.
    fn no_rules_warning(&self, report: &mut crate::commands::Report) {
        if ![
            opentide_compile::dry_run::NO_RULES_MATCHED,
            opentide_compile::dry_run::NO_RULE_FILE_CHANGED,
        ]
        .contains(&report.outcome.message.as_str())
        {
            return;
        }
        let provider = crate::render::ci::active_provider(self.mode, self.env);
        if let Some(line) = crate::render::ci::warning_line(provider, &report.outcome.message, None)
        {
            report
                .body
                .insert(0, crate::commands::Block::Raw(format!("{line}\n")));
        }
    }

    /// The CI run's warning for a push whose diff starts at its last commit's
    /// parent (Azure Pipelines names no earlier commit): a build-summary issue
    /// on Azure beside the `warning:` line; none in the machine modes or
    /// outside CI.
    fn push_note_lines(&self, warnings: &[String]) -> Vec<String> {
        let provider = crate::render::ci::active_provider(self.mode, self.env);
        warnings
            .iter()
            .filter(|warning| warning.starts_with(opentide_compile::git::LAST_COMMIT_ONLY_PREFIX))
            .filter_map(|warning| crate::render::ci::warning_line(provider, warning, None))
            .collect()
    }

    /// `opentide deploy change-states`: the forge's answers for the staging
    /// cleanup.
    fn run_change_states(
        &self,
        asked: &crate::tree::DeployChangeStatesArgs,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        if self.interrupted() {
            // No answer of an earlier run is left for the cleanup to read.
            let _ = crate::commands::deploy_change_states::discard(&self.cwd.join(&asked.output));
            return Ok(INTERRUPTED_EXIT_CODE);
        }
        let interrupt = &self.host.interrupt;
        let interrupted = || interrupt.requested();
        let report = crate::commands::deploy_change_states::report(
            &crate::commands::deploy_change_states::Args {
                forge: asked.forge.clone(),
                output: asked.output.clone(),
            },
            &crate::commands::deploy_change_states::Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                proxy: self.globals.proxy.as_deref(),
                interrupted: &interrupted,
                time_limit: crate::commands::deploy_change_states::TOTAL,
            },
        );
        self.emit_report(&report, out, err)
    }

    /// `opentide deploy`: a send, a dry run, or one of its subcommands.
    pub(super) fn run_deploy(
        &self,
        deploy: &crate::tree::DeployArgs,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        use crate::tree::DeployCommand as Command;
        match &deploy.command {
            Some(Command::ReplayState(replay)) => {
                if self.interrupted() {
                    return Ok(INTERRUPTED_EXIT_CODE);
                }
                let report = crate::commands::deploy_replay::report(
                    &self.cwd,
                    self.env,
                    &replay.state_commit,
                );
                self.emit_report(&report, out, err)
            }
            Some(Command::RetireStaging(retire)) => {
                if self.interrupted() {
                    return Ok(INTERRUPTED_EXIT_CODE);
                }
                let interrupt = &self.host.interrupt;
                let interrupted = || interrupt.requested();
                let registry = crate::plugins::registry(
                    &opentide_connectors::Environment::from_pairs(self.env.iter()),
                );
                let report = crate::commands::deploy_retire_staging::report(
                    &crate::commands::deploy_retire_staging::Args {
                        closed_unmerged: retire.closed_unmerged.clone(),
                        forge: retire.forge.clone(),
                        change_states: retire.change_states.clone(),
                    },
                    &crate::commands::deploy_retire_staging::Context {
                        repo: self.globals.repo.as_deref(),
                        env: self.env,
                        cwd: &self.cwd,
                        proxy: self.globals.proxy.as_deref(),
                        interrupted: &interrupted,
                        registry: &registry,
                        now: jiff::Timestamp::now(),
                    },
                );
                self.emit_report(&report, out, err)
            }
            Some(Command::ChangeStates(asked)) => self.run_change_states(asked, out, err),
            Some(Command::Metadata(metadata)) => {
                let platform = clap::ValueEnum::to_possible_value(&metadata.platform)
                    .map(|value| value.get_name().to_owned())
                    .unwrap_or_default();
                let failure = Failure::new(
                    "not_implemented",
                    format!("Metadata deployment is not implemented for {platform}"),
                );
                self.emit(
                    &Outcome::failed("deploy metadata", ExitCode::Usage, failure),
                    &[],
                    out,
                    err,
                )
            }
            Some(Command::MigrateState(_)) => {
                let report = crate::commands::migrate_state::run(
                    self.globals.repo.as_deref(),
                    self.env,
                    &self.cwd,
                );
                self.emit_report(&report, out, err)
            }
            None if deploy.dry_run => {
                let run = self.deploy(deploy);
                self.emit_deploy(&run, out, err)
            }
            None => {
                let parsed = crate::commands::deploy::Args::from(deploy);
                if let Some(refused) = crate::commands::deploy::refusal(&parsed) {
                    return self.emit_deploy(&refused, out, err);
                }
                let every_platform = parsed.platform.is_none();
                let mut report = self.deploy_send(deploy, parsed);
                if every_platform {
                    // A run over the workspace's platforms that matched no
                    // rule says so to the CI run as a whole.
                    self.no_rules_warning(&mut report);
                }
                for line in self.push_note_lines(&report.warnings).into_iter().rev() {
                    report
                        .body
                        .insert(0, crate::commands::Block::Raw(format!("{line}\n")));
                }
                self.emit_report(&report, out, err)
            }
        }
    }

    /// Prints a dry run in this run's mode, in this order: the
    /// progress events, then the plan (stdout), the rules that would fail
    /// (stderr), the CI job summary, the result, and the closing note.
    fn emit_deploy(
        &self,
        run: &crate::commands::deploy::DryRun,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        use crate::render::outcome::{ResultView, render_result};
        use crate::render::{ci, progress, summary};
        if self.interrupted() {
            return Ok(INTERRUPTED_EXIT_CODE);
        }
        let outcome = &run.outcome;
        if progress::Progress::from_env(self.env).enabled() {
            let total = run.compiled.len();
            for (index, platform) in run.compiled.iter().enumerate() {
                let event = progress::progress_event(platform, index + 1, Some(total));
                err.write_all(progress::event_line(&event).as_bytes())?;
            }
            err.flush()?;
        }
        if self.mode == Mode::Json {
            let document = run.document(self.duration_ms());
            out.write_all(document_text(&document, self.indent).as_bytes())?;
            out.flush()?;
            return Ok(outcome.exit().code());
        }
        let stdout = self.console(self.host.stdout_tty);
        let stderr = self.console(self.host.stderr_tty);
        let text_out = self.mode != Mode::Mcp;
        if !run.refused && !self.globals.quiet && text_out {
            for (line, hang) in run.plan_lines() {
                let text = match hang {
                    Some(hang) => stdout.print_line(&line, hang),
                    None => stdout.line(&line),
                };
                out.write_all(text.as_bytes())?;
            }
            out.flush()?;
        }
        if run.diagnostics.is_empty() {
            self.unparsed_file_frames(outcome, err)?;
        } else {
            // Errors print under --quiet too: the tally that follows counts them.
            let frames = self.frames(stderr);
            let mut sources = crate::render::diagnostic::SourceFiles::default();
            err.write_all(
                frames
                    .render(&run.diagnostics, &mut sources, false)
                    .as_bytes(),
            )?;
            err.flush()?;
        }
        if !run.refused && outcome.exit() != ExitCode::Usage {
            let markdown = summary::fit(
                &summary::deploy_summary(&run.result, None, Some(true)),
                summary::MAX_SUMMARY_BYTES,
            );
            let written = ci::append_summary(&markdown, "deploy", self.mode, self.env, &self.cwd);
            for line in &written.stdout {
                out.write_all(format!("{line}\n").as_bytes())?;
            }
        }
        for line in self.push_note_lines(&run.warnings) {
            out.write_all(format!("{line}\n").as_bytes())?;
        }
        let view = ResultView {
            message: outcome.message.clone(),
            outcome: run.outcome_line.clone(),
            status: outcome.status.as_str().to_owned(),
            ok: outcome.ok(),
            outcome_kind: run.plan_kind.then_some(OutcomeKind::Plan),
            failure: outcome
                .failure
                .as_ref()
                .map(|failure| (failure.code.clone(), failure.suggestion.clone())),
            detail: run.detail(),
            advice: run.advice(),
            warnings: run.warnings.clone(),
            next_actions: outcome.next_actions.clone(),
            numbered_next: false,
        };
        let (result_out, result_err) =
            render_result(&view, stdout, stderr, self.mode, self.globals.quiet);
        if text_out {
            out.write_all(result_out.as_bytes())?;
        }
        err.write_all(result_err.as_bytes())?;
        if !run.refused && !self.globals.quiet && text_out {
            let note = Text::styled(
                crate::commands::deploy::DRY_RUN_NOTE,
                &Style::new().dimmed(),
            );
            out.write_all(stdout.line(&note).as_bytes())?;
        }
        out.flush()?;
        err.flush()?;
        Ok(outcome.exit().code())
    }

    /// `share` and its subcommands (UC-4.4b, #834): the group's options
    /// handed down to the subcommand that takes them too, or refused, then
    /// the run.
    pub(super) fn share(
        &self,
        share: &crate::tree::ShareArgs,
        matches: &clap::ArgMatches,
        path: &str,
    ) -> Result<crate::commands::Report, Box<Failure>> {
        use crate::commands::share::{Args, Context, Mode, run};
        let Some(("share", group)) = matches.subcommand() else {
            return Ok(crate::commands::Report::error(path, "share was not parsed"));
        };
        let typed = |matches: &clap::ArgMatches, id: &str| {
            matches.try_contains_id(id).unwrap_or(false)
                && matches.value_source(id) == Some(ValueSource::CommandLine)
        };
        // The group's options, in its order, with their flags.
        const GROUP: [(&str, &str); 10] = [
            ("target", "--target"),
            ("uuid", "--uuid"),
            ("object_type", "--type"),
            ("file", "--file"),
            ("dry_run", "--dry-run"),
            ("publish", "--publish"),
            ("no_publish", "--no-publish"),
            ("workers", "--workers"),
            ("changed", "--changed"),
            ("since", "--since"),
        ];
        use crate::tree::ShareCommand as Command;
        let mode = match &share.command {
            None | Some(Command::Push(_)) => Mode::Push,
            Some(Command::Preview(_)) => Mode::Preview,
            Some(Command::Status(_)) => Mode::Status,
            Some(Command::Retract(_)) => Mode::Retract,
            Some(Command::Targets(_)) => Mode::Targets,
        };
        let sub = group.subcommand();
        let args = sub.map_or(group, |(_, own)| own);
        let accepts = |id: &str| match mode {
            Mode::Push => true,
            Mode::Preview => matches!(id, "target" | "uuid" | "object_type" | "file" | "workers"),
            Mode::Status => matches!(id, "target" | "uuid" | "object_type" | "file"),
            Mode::Retract => matches!(id, "target" | "uuid" | "object_type" | "file" | "workers"),
            Mode::Targets => false,
        };
        if let Some((name, _)) = sub {
            let mut refused: Vec<&str> = Vec::new();
            let mut twice: Vec<&str> = Vec::new();
            for (id, flag) in GROUP {
                if !typed(group, id) {
                    continue;
                }
                if !accepts(id) {
                    if !refused.contains(&flag) {
                        refused.push(flag);
                    }
                } else if typed(args, id) && !twice.contains(&flag) {
                    twice.push(flag);
                }
            }
            let problem = if !refused.is_empty() {
                let verb = if refused.len() == 1 {
                    "configures"
                } else {
                    "configure"
                };
                Some(format!(
                    "{} {verb} `opentide share` itself and would be ignored by `opentide share \
                     {name}`.",
                    refused.join(", ")
                ))
            } else if !twice.is_empty() {
                Some(format!(
                    "Pass {} once, before or after `{name}`, not both: `opentide share {name}` \
                     would use only the second.",
                    twice.join(", ")
                ))
            } else {
                None
            };
            if let Some(problem) = problem {
                // A usage error, in clap's layout.
                let failure = Failure::new(code::USAGE_INVALID_VALUE, problem);
                return Err(Box::new(failure));
            }
        }
        let parsed = Args::from_cli(share, |id| typed(group, id));
        Ok(run(
            &parsed,
            &Context {
                command: path,
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                proxy: self.globals.proxy.as_deref(),
                version: &self.host.version,
            },
        ))
    }
}
