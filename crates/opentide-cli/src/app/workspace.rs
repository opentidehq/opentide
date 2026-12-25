//! The workspace commands: `setup`, `doctor`, `migrate`, `sync` and `tui`.

use super::Run;
use super::dispatch::Line;
use crate::mode::Mode;
use crate::tree::{
    BacktestArgs, DoctorArgs, DriftArgs, DriftCommand, DriftFixArgs, DriftScope, ExclusionsArgs,
    ExclusionsCommand, ExclusionsHygieneArgs, MigrateArgs, MigrateCommand, RootCommand, SyncArgs,
    SyncCommand,
};
use std::io::Write;

/// The comparison's arguments, from the options `drift` and `drift fix`
/// share.
fn compare_args(scope: &DriftScope, allow_drift: bool) -> crate::commands::drift::Args {
    crate::commands::drift::Args {
        platforms: scope
            .platforms
            .iter()
            .map(|platform| platform.0.clone())
            .collect(),
        tenants: scope.tenants.clone(),
        strategies: scope.strategies.clone(),
        kinds: scope.kinds.clone(),
        format: scope.format.clone(),
        output: scope.output.clone(),
        allow_drift,
        inflight_max_age: None,
        only: Vec::new(),
    }
}

/// The refusal of an option given to `opentide migrate` before a subcommand.
fn misplaced_migrate_option(args: &MigrateArgs) -> crate::commands::Report {
    let option = if args.apply {
        "--apply"
    } else if args.exclusions_owner.is_some() {
        "--exclusions-owner"
    } else {
        "--exclusions-expire-in"
    };
    let advice = if args.apply {
        "put it after the command"
    } else {
        "run opentide migrate without a command to rewrite exclusions"
    };
    crate::commands::Report::usage(
        crate::commands::migrate_exclusions::COMMAND,
        format!("{option} belongs to opentide migrate without a command: {advice}"),
        crate::envelope::code::USAGE_ERROR,
        option,
        None,
        &[],
    )
}

/// The first option given to `opentide drift` itself while its subcommand
/// `fix` was named: the options of the group before `fix` are not the
/// fix's.
fn misplaced_option(parent: &DriftArgs) -> Option<&'static str> {
    let scope = &parent.scope;
    [
        (!scope.platforms.is_empty(), "--platform"),
        (!scope.tenants.is_empty(), "--tenant"),
        (!scope.strategies.is_empty(), "--strategy"),
        (!scope.kinds.is_empty(), "--kind"),
        (scope.format.is_some(), "--format"),
        (scope.output.is_some(), "--output"),
        (parent.allow_drift, "--allow-drift"),
    ]
    .into_iter()
    .find_map(|(given, name)| given.then_some(name))
}

impl Run<'_> {
    /// Runs `setup`, `doctor`, `migrate vocab-scope`, `migrate
    /// carbon-black-report` or `tui`; the exit code,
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
            RootCommand::Exclusions(ExclusionsArgs {
                command: Some(ExclusionsCommand::Hygiene(args)),
            }) => self.exclusions_hygiene(args),
            RootCommand::Exclusions(ExclusionsArgs {
                command: Some(ExclusionsCommand::List(args)),
            }) => crate::commands::exclusions::list(
                &crate::commands::exclusions::Filters {
                    expiring: args.expiring,
                    expired: args.expired,
                    tenant: args.tenant.clone(),
                    rule: args.rule.clone(),
                    owner: args.owner.clone(),
                },
                &self.exclusions_context(),
            ),
            RootCommand::Exclusions(ExclusionsArgs {
                command: Some(ExclusionsCommand::Explain(args)),
            }) => crate::commands::exclusions::explain(
                &args.rule,
                &args.tenant,
                args.platform.as_deref(),
                &self.exclusions_context(),
            ),
            RootCommand::Backtest(args) => self.backtest(args),
            RootCommand::Migrate(MigrateArgs {
                command: Some(MigrateCommand::VocabScope(args)),
                apply: false,
                exclusions_owner: None,
                exclusions_expire_in: None,
            }) => crate::commands::migrate::run(
                &crate::commands::migrate::Args::from(args),
                self.globals.repo.as_deref(),
                self.env,
                &self.cwd,
            ),
            RootCommand::Migrate(MigrateArgs {
                command: Some(MigrateCommand::CarbonBlackReport(args)),
                apply: false,
                exclusions_owner: None,
                exclusions_expire_in: None,
            }) => crate::commands::migrate_carbon_black::run(
                args.into(),
                self.globals.repo.as_deref(),
                self.env,
                &self.cwd,
            ),
            RootCommand::Migrate(args) if args.command.is_none() => {
                crate::commands::migrate_exclusions::run(
                    &args.into(),
                    self.globals.repo.as_deref(),
                    self.env,
                    &self.cwd,
                )
            }
            // What is left named a subcommand after an option of `migrate`
            // itself, which the subcommand does not read.
            RootCommand::Migrate(args) => misplaced_migrate_option(args),
            RootCommand::Sync(SyncArgs {
                command: Some(SyncCommand::Sysdig(args)),
            }) => self.sync_sysdig(args),
            RootCommand::Sync(SyncArgs {
                command: Some(SyncCommand::Splunk(args)),
            }) => self.sync_splunk(args),
            RootCommand::Tui(_) => return self.run_tui(out, err).map(Some),
            _ => return Ok(None),
        };
        self.emit_report(&report, out, err).map(Some)
    }

    /// What `opentide exclusions list` and `explain` read.
    fn exclusions_context(&self) -> crate::commands::exclusions::Context<'_> {
        crate::commands::exclusions::Context {
            repo: self.globals.repo.as_deref(),
            env: self.env,
            cwd: &self.cwd,
            now: jiff::Timestamp::now(),
        }
    }

    /// `opentide exclusions hygiene`, from its parsed arguments.
    fn exclusions_hygiene(&self, args: &ExclusionsHygieneArgs) -> crate::commands::Report {
        use crate::commands::exclusions_hygiene::{Args, Context, run};
        let interrupt = self.host.interrupt.clone();
        let interrupted = || interrupt.requested();
        run(
            &Args {
                rearm: args.rearm,
                allow_bulk: args.allow_bulk,
                remove_expired: args.remove_expired,
                forget: args.forget.clone(),
                unused: args.unused.clone(),
                format: args.format.clone(),
                output: args.output.clone(),
            },
            &Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                proxy: self.globals.proxy.as_deref(),
                version: &self.host.version,
                interrupted: &interrupted,
                now: jiff::Timestamp::now(),
                lines: self.send_lines(),
                debug: self.globals.debug,
            },
        )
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

    /// `opentide sync splunk`, from its parsed arguments (#3554).
    fn sync_splunk(&self, args: &crate::tree::SyncSplunkArgs) -> crate::commands::Report {
        let interrupt = self.host.interrupt.clone();
        let interrupted = move || interrupt.requested();
        crate::commands::sync_splunk::run(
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

    /// `opentide backtest`, from its parsed arguments.
    fn backtest(&self, args: &BacktestArgs) -> crate::commands::Report {
        let interrupt = self.host.interrupt.clone();
        let interrupted = || interrupt.requested();
        crate::commands::backtest::run(
            &crate::commands::backtest::Args {
                platforms: args.platforms.iter().map(|p| p.0.clone()).collect(),
                tenants: args.tenants.clone(),
                changed: args.changed,
                all: args.all,
                files: args.files.clone(),
                uuids: args.uuids.clone(),
                window: args.window.clone(),
                from: args.from.clone(),
                to: args.to.clone(),
                phases: args.phases.clone(),
                no_base: args.no_base,
                as_deployed: args.as_deployed,
                exclusions: args.exclusions,
                plan: args.plan,
                calibrate: args.calibrate,
                samples: args.samples.clone(),
                format: args.format.clone(),
                output: args.output.clone(),
            },
            &crate::commands::backtest::Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                proxy: self.globals.proxy.as_deref(),
                version: &self.host.version,
                interrupted: &interrupted,
                now: jiff::Timestamp::now(),
            },
        )
    }

    /// `opentide drift`, from its parsed arguments.
    fn drift(&self, args: &DriftArgs) -> crate::commands::Report {
        let interrupt = self.host.interrupt.clone();
        let interrupted = || interrupt.requested();
        if let Some(DriftCommand::Fix(fix)) = &args.command {
            return self.drift_fix(args, fix, &interrupted);
        }
        let compare = compare_args(&args.scope, args.allow_drift);
        crate::commands::drift::run(
            &compare,
            &crate::commands::drift::Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                proxy: self.globals.proxy.as_deref(),
                version: &self.host.version,
                interrupted: &interrupted,
                now: jiff::Timestamp::now(),
            },
        )
    }

    /// `opentide drift fix`, from its parsed arguments. An option given to
    /// `opentide drift` before `fix` belongs to the comparison of `drift`
    /// alone, so a run that names one is refused rather than leaving it out.
    fn drift_fix(
        &self,
        parent: &DriftArgs,
        fix: &DriftFixArgs,
        interrupted: &(dyn Fn() -> bool + Sync),
    ) -> crate::commands::Report {
        use crate::commands::drift_fix::{Args, Context, Direction, To};
        if let Some(option) = misplaced_option(parent) {
            return crate::commands::Report::usage(
                crate::commands::drift_fix::COMMAND,
                format!(
                    "{option} was given before fix, to opentide drift: put it after fix \
                     (opentide drift fix {option} …)"
                ),
                crate::envelope::code::USAGE_ERROR,
                option,
                None,
                &[],
            );
        }
        let args = Args {
            compare: compare_args(&fix.scope, false),
            to: fix.to.as_deref().and_then(To::parse),
            only: fix.only.as_deref().and_then(Direction::parse),
            delete: fix.delete,
            yes: fix.yes,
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
                lines: self.send_lines(),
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

#[cfg(test)]
mod tests {
    use clap::Parser as _;

    use super::compare_args;
    use crate::tree::{Cli, DriftCommand, RootCommand};

    fn drift(words: &[&str]) -> crate::tree::DriftArgs {
        let words = std::iter::once("opentide").chain(words.iter().copied());
        match Cli::try_parse_from(words).map(|cli| cli.command) {
            Ok(Some(RootCommand::Drift(drift))) => drift,
            other => panic!("not a drift command: {other:?}"),
        }
    }

    #[test]
    fn drift_takes_each_platform_given() {
        let args = drift(&["drift", "--platform", "sentinel", "--platform", "datadog"]);
        let compare = compare_args(&args.scope, false);
        assert_eq!(compare.platforms, ["sentinel", "datadog"]);
        assert!(
            compare_args(&drift(&["drift"]).scope, false)
                .platforms
                .is_empty()
        );
    }

    #[test]
    fn drift_fix_takes_each_platform_given() {
        let args = drift(&[
            "drift",
            "fix",
            "--platform",
            "sysdig",
            "--platform",
            "datadog",
            "--tenant",
            "a",
        ]);
        let Some(DriftCommand::Fix(fix)) = args.command else {
            panic!("not drift fix")
        };
        let compare = compare_args(&fix.scope, false);
        assert_eq!(compare.platforms, ["sysdig", "datadog"]);
        assert_eq!(compare.tenants, ["a"]);
    }

    #[test]
    fn a_platform_before_fix_is_still_refused() {
        let args = drift(&["drift", "--platform", "sysdig", "fix"]);
        assert_eq!(super::misplaced_option(&args), Some("--platform"));
    }
}
