//! `opentide validate` and `validate query`, from their parsed arguments to
//! the command's report, or to a `--watch` that runs until Ctrl-C.

use super::Run;
use crate::commands::result::ExitCode;
use crate::envelope::{Failure, code};
use std::io::Write;

impl Run<'_> {
    /// `opentide validate`: its report, or a `--watch` until Ctrl-C.
    pub(super) fn run_validate(
        &self,
        args: &crate::tree::ValidateArgs,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        let (parsed, report) = self.validate(args);
        if let Some(report) = report {
            return self.emit_report(&report, out, err);
        }
        let terminal = self.terminal();
        let interrupt = self.host.interrupt.clone();
        let code = crate::commands::watch::run(
            &parsed,
            &crate::commands::validate::Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                version: &self.host.version,
                terminal: &terminal,
                proxy: self.globals.proxy.as_deref(),
            },
            out,
            err,
            &|| interrupt.requested(),
        )?;
        // Ctrl-C is how a watch stops.
        self.host.interrupt.consume();
        Ok(code)
    }

    /// `opentide validate`, from its parsed arguments: its report, or `None`
    /// for a `--watch` the options allow, which runs until Ctrl-C.
    fn validate(
        &self,
        args: &crate::tree::ValidateArgs,
    ) -> (
        crate::commands::validate::Args,
        Option<crate::commands::Report>,
    ) {
        use crate::commands::validate::{Args, Context, run};
        let parsed = Args::from(args);
        if parsed.watch && crate::commands::validate::refuse(&parsed, self.mode).is_none() {
            return (parsed, None);
        }
        let terminal = self.terminal();
        let report = run(
            &parsed,
            &Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                version: &self.host.version,
                terminal: &terminal,
                proxy: self.globals.proxy.as_deref(),
            },
        );
        (parsed, Some(report))
    }

    /// `opentide validate query`, from its parsed arguments. The options of
    /// `validate` it also takes, typed before `query`, are its own; the
    /// others are refused, as is one typed on both.
    pub(super) fn validate_query(
        &self,
        validate: &crate::tree::ValidateArgs,
        query: &crate::tree::ValidateQueryArgs,
    ) -> crate::commands::Report {
        use crate::commands::validate_query::{Args, COMMAND, Context, plugin_live, refusal, run};
        if let Some(problem) = refusal(validate, query) {
            let failure = Failure::new(code::USAGE_INVALID_VALUE, problem);
            return crate::commands::Report::failed(COMMAND, ExitCode::Usage, failure);
        }
        let parsed = Args::from_cli(validate, query);
        let plugin = parsed
            .platform
            .clone()
            .filter(|platform| crate::plugins::is_plugin(platform));
        if parsed.live && plugin.is_none() {
            return self.validate_query_live(&parsed);
        }
        let terminal = self.terminal();
        let interrupt = &self.host.interrupt;
        let interrupted = || interrupt.requested();
        let cx = Context {
            repo: self.globals.repo.as_deref(),
            env: self.env,
            cwd: &self.cwd,
            terminal: &terminal,
            proxy: self.globals.proxy.as_deref(),
            interrupted: &interrupted,
        };
        match plugin {
            // A platform plugin's live check (UC-4.5).
            Some(platform) if parsed.live => plugin_live(&parsed, &platform, &cx),
            _ => run(&parsed, &cx),
        }
    }

    /// `opentide validate query --live`: the usage checks, then a platform
    /// whose tenants check no query answers `supported: false`, and the
    /// others run on the connectors (`validate_live`). Every run that is
    /// not a usage error adds its section to the CI job summary.
    fn validate_query_live(
        &self,
        parsed: &crate::commands::validate_query::Args,
    ) -> crate::commands::Report {
        use crate::commands::{validate_live, validate_query};
        use crate::render::summary;
        if let Some(report) = validate_query::live_usage(parsed, self.env) {
            return report;
        }
        if let Some(mut report) = validate_query::unsupported(parsed) {
            let result = report.outcome.document(0);
            report.ci_summary = Some(summary::query_summary(&result, None));
            return report;
        }
        if parsed.platform.is_none() {
            // A live check reads one platform's tenants: refused as a usage
            // failure, which writes no CI job summary.
            return validate_query::live_without_platform().report(validate_query::COMMAND);
        }
        let interrupt = &self.host.interrupt;
        let interrupted = || interrupt.requested();
        let registry = opentide_connectors::builtin();
        let live = validate_live::run(
            parsed,
            &validate_live::Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                proxy: self.globals.proxy.as_deref(),
                interrupted: &interrupted,
                now: jiff::Timestamp::now(),
                registry: &registry,
                debug: self.globals.debug,
            },
        );
        let mut report = live.report(self.env);
        report.ci_summary = Some(summary::query_summary(&live.result_json(), None));
        if !live.findings.is_empty() {
            // The refused queries as CI annotations on their rule files; the
            // job summary above already lists them.
            let terminal = self.terminal();
            let provider = crate::render::ci::active_provider(terminal.mode, self.env);
            let root = crate::render::ci::checkout_root(provider, self.env);
            let lines =
                crate::render::ci::annotation_lines(&live.findings, provider, root.as_deref());
            if !lines.is_empty() {
                report
                    .body
                    .push(crate::commands::Block::Raw(lines.join("\n") + "\n"));
            }
        }
        report
    }
}
