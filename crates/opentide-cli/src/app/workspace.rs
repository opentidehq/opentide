//! The workspace commands: `setup`, `doctor`, `migrate`, `sync` and `tui`.

use super::Run;
use super::dispatch::Line;
use crate::mode::Mode;
use crate::tree::{
    DoctorArgs, DriftArgs, DriftCommand, DriftFixArgs, MigrateArgs, MigrateCommand, RootCommand,
    SyncArgs, SyncCommand,
};
use std::io::Write;

impl Run<'_> {
    /// Runs `setup`, `doctor`, `migrate vocab-scope` or `tui`; the exit code,
    /// `None` where `command` is none of them.
    pub(super) fn workspace_command(
        &self,
        command: &RootCommand,
        line: &Line,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<Option<i32>> {
        let report = match command {
            RootCommand::Setup(args) => self.setup(args, &line.matches),
            RootCommand::Doctor(args) => self.doctor(args),
            RootCommand::Drift(args) => self.drift(args),
            RootCommand::Migrate(MigrateArgs {
                command: Some(MigrateCommand::VocabScope(args)),
            }) => crate::commands::migrate::run(
                &crate::commands::migrate::Args::from(args),
                self.globals.repo.as_deref(),
                self.env,
                &self.cwd,
            ),
            RootCommand::Sync(SyncArgs {
                command: Some(SyncCommand::Sysdig(args)),
            }) => self.sync_sysdig(args),
            RootCommand::Tui(_) => return self.run_tui(out, err).map(Some),
            _ => return Ok(None),
        };
        self.emit_report(&report, out, err).map(Some)
    }

    /// `opentide sync sysdig`, from its parsed arguments (#3452).
    fn sync_sysdig(&self, args: &crate::tree::SyncSysdigArgs) -> crate::commands::Report {
        let interrupt = self.host.interrupt.clone();
        let interrupted = move || interrupt.requested();
        crate::commands::sync::run(
            &args.into(),
            &crate::commands::sync::Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                proxy: self.globals.proxy.as_deref(),
                interrupted: &interrupted,
                now: jiff::Timestamp::now(),
                text: self.mode != Mode::Json,
            },
        )
    }

    /// `opentide doctor`, from its parsed arguments.
    fn doctor(&self, args: &DoctorArgs) -> crate::commands::Report {
        let interrupt = self.host.interrupt.clone();
        let interrupted = || interrupt.requested();
        crate::commands::doctor::run(
            args.into(),
            &crate::commands::doctor::Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                version: &self.host.version,
                text: self.mode != Mode::Json && !self.globals.quiet,
                proxy: self.globals.proxy.as_deref(),
                interrupted: &interrupted,
            },
        )
    }

    /// `opentide drift`, from its parsed arguments.
    fn drift(&self, args: &DriftArgs) -> crate::commands::Report {
        let interrupt = self.host.interrupt.clone();
        let interrupted = || interrupt.requested();
        let compare = crate::commands::drift::Args {
            platform: args.platform.as_ref().map(|platform| platform.0.clone()),
            tenants: args.tenants.clone(),
            strategies: args.strategies.clone(),
            kinds: args.kinds.clone(),
            format: args.format.clone(),
            output: args.output.clone(),
            allow_drift: args.allow_drift,
        };
        if let Some(DriftCommand::Fix(fix)) = &args.command {
            return self.drift_fix(compare, fix, &interrupted);
        }
        crate::commands::drift::run(
            &compare,
            &crate::commands::drift::Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                proxy: self.globals.proxy.as_deref(),
                version: &self.host.version,
                interrupted: &interrupted,
            },
        )
    }

    /// `opentide drift fix`, from its parsed arguments. `--allow-drift` is
    /// `opentide drift`'s, so a run that names it with `fix` is refused
    /// rather than leaving it out.
    fn drift_fix(
        &self,
        compare: crate::commands::drift::Args,
        fix: &DriftFixArgs,
        interrupted: &(dyn Fn() -> bool + Sync),
    ) -> crate::commands::Report {
        use crate::commands::drift_fix::{Args, Context, Direction, To};
        if compare.allow_drift {
            return crate::commands::Report::usage(
                crate::commands::drift_fix::COMMAND,
                "--allow-drift belongs to opentide drift: a fix reports what it could not resolve \
                 with its own exit codes",
                crate::envelope::code::USAGE_ERROR,
                "--allow-drift",
                None,
                &[],
            );
        }
        let args = Args {
            compare,
            to: fix.to.as_deref().and_then(To::parse),
            only: fix.only.as_deref().and_then(Direction::parse),
            delete: fix.delete,
            yes: fix.yes,
        };
        let json = self.mode == Mode::Json;
        let lines = crate::commands::deploy_send::Lines {
            sink: self.host.log_sink.clone(),
            console: self.console(self.host.stderr_tty),
            silent: matches!(self.mode, Mode::Json | Mode::Mcp),
            quiet: self.globals.quiet,
            progress: crate::render::progress::Progress::from_env(self.env).enabled(),
            terminal: self.mode == Mode::Human && self.host.stderr_tty,
            live: None,
        };
        crate::commands::drift_fix::run(
            &args,
            &Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                proxy: self.globals.proxy.as_deref(),
                version: &self.host.version,
                interrupted,
                now: jiff::Timestamp::now(),
                lines,
                json,
                debug: self.globals.debug,
            },
        )
    }

    /// `opentide tui`: the terminal UI for a person at a terminal, else the
    /// refusal.
    pub(super) fn run_tui(&self, out: &mut dyn Write, err: &mut dyn Write) -> std::io::Result<i32> {
        use std::io::IsTerminal as _;
        let place = crate::commands::tui::Place {
            mode: self.mode,
            interactive: std::io::stdin().is_terminal() && self.host.stdout_tty,
            no_color: self.globals.no_color,
            env: self.env,
        };
        if let Some(report) = crate::commands::tui::gate(&place) {
            return self.emit_report(&report, out, err);
        }
        // A person at a terminal: the UI (UC-3.6d), which owns the
        // terminal until it quits.
        #[cfg(feature = "terminal")]
        {
            let launch = crate::tui::Launch {
                repo: self.globals.repo.clone(),
                env: self.env.clone(),
                cwd: self.cwd.clone(),
                version: self.host.version.clone(),
            };
            // A configuration file that does not parse is refused as every
            // command refuses it, before the terminal is taken (#1659).
            let (_, roots) =
                crate::commands::placement(launch.repo.as_deref(), &launch.env, &launch.cwd);
            match crate::commands::open_for("tui", roots) {
                Ok(workspace) => super::release(workspace),
                Err(refused) => return self.emit_report(&refused, out, err),
            }
            crate::tui::open(&launch)
        }
        // A build without the terminal UI (the WASI build) refuses
        // it, as a run without a terminal is refused above.
        #[cfg(not(feature = "terminal"))]
        {
            let report = crate::commands::tui::unavailable();
            self.emit_report(&report, out, err)
        }
    }
}
