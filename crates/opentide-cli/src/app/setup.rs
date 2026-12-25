//! `opentide setup`, its steps and `setup skills`, from their parsed
//! arguments to the command's report.

use super::Run;
use crate::commands::result::ExitCode;
use crate::envelope::code;
use crate::mode::Mode;
use crate::tree::SetupArgs;
use clap::parser::ValueSource;

impl Run<'_> {
    /// `opentide setup`: the group's own run, or one of its subcommands.
    /// `matches` is only asked where an option came from.
    pub(super) fn setup(
        &self,
        args: &SetupArgs,
        matches: &clap::ArgMatches,
    ) -> crate::commands::Report {
        use crate::commands::setup::files::RepoOptions;
        use crate::commands::setup::run::Step;
        use crate::tree::{SetupCommand as Command, SetupSkillsCommand as Skills};
        let Some(group) = matches.subcommand_matches("setup") else {
            return crate::commands::Report::error("setup", "no setup command");
        };
        match &args.command {
            None => crate::commands::setup::run::group(
                &crate::commands::setup::run::GroupArgs::from(args),
                &self.setup_context(),
            ),
            Some(Command::Ci(ci)) => self.setup_ci(args, ci, group),
            Some(Command::Env(env)) => {
                self.setup_step(args, group, Step::Env, &env.target, &env.confirm)
            }
            Some(Command::Hooks(hooks)) => {
                let step = Step::Hooks {
                    install: hooks.install.or(true),
                };
                self.setup_step(args, group, step, &hooks.target, &hooks.confirm)
            }
            Some(Command::Platforms(platforms)) => {
                let step = Step::Platforms(platforms.enabled());
                self.setup_step(args, group, step, &platforms.target, &platforms.confirm)
            }
            Some(Command::Repo(repo)) => {
                let step = Step::Repo(RepoOptions::from(&repo.repo));
                self.setup_step(args, group, step, &repo.target, &repo.confirm)
            }
            Some(Command::Mcp(mcp)) => {
                let step = Step::Mcp(mcp.hosts());
                self.setup_step(args, group, step, &mcp.target, &mcp.confirm)
            }
            Some(Command::Vscode(vscode)) => {
                let step = Step::Vscode(crate::commands::setup::vscode::Options {
                    generate: !vscode.no_generate,
                    merge: !vscode.no_merge,
                    mcp: vscode.mcp,
                    ..crate::commands::setup::vscode::Options::from_flags(
                        vscode.settings,
                        vscode.snippets,
                    )
                });
                let confirm = crate::tree::SetupConfirm {
                    plan: vscode.plan,
                    yes: vscode.yes,
                };
                self.setup_step(args, group, step, &vscode.target, &confirm)
            }
            Some(Command::Skills(skills)) => match &skills.command {
                None => self.setup_skills(args, skills, group),
                Some(Skills::Discover(discover)) => {
                    self.setup_skills_catalogue(matches, group, SkillsCommand::Discover(discover))
                }
                Some(Skills::Show(show)) => {
                    self.setup_skills_catalogue(matches, group, SkillsCommand::Show(show))
                }
            },
        }
    }

    /// `opentide setup ci`: its options, and the `setup` group's handed down.
    fn setup_ci(
        &self,
        args: &SetupArgs,
        ci: &crate::tree::SetupCiArgs,
        group: &clap::ArgMatches,
    ) -> crate::commands::Report {
        use crate::commands::setup::{CiArgs, ci as run};
        let own = group.subcommand().map(|(_, own)| own);
        let pipeline = &ci.pipeline;
        let parsed = CiArgs {
            provider: ci.ci_platform.into(),
            path: own
                .is_some_and(|own| given(own, "path"))
                .then(|| ci.path.clone()),
            group_path: given(group, "path").then(|| args.path.clone()),
            staging: pipeline.staging.or(true),
            inflight: pipeline.inflight.or(true),
            sharing: pipeline.sharing.or(false),
            lint_changed: pipeline.lint_changed.or(false),
            promotion: pipeline.promotion.get(),
            promotion_target: pipeline.promotion_target.clone(),
            python_version: pipeline.python_version.clone(),
            explorer_pages: pipeline.explorer_pages.or(false),
            variable_group: pipeline.variable_group.clone(),
            app_token: pipeline.app_token.get(),
            prune: pipeline.prune.get(),
            drift: pipeline.drift.get(),
            drift_flags: crate::commands::setup::DriftFlags::from(pipeline),
            exclusions: pipeline.exclusions.get(),
            exclusions_flags: crate::commands::setup::ExclusionsFlags::from(pipeline),
            backtest: pipeline.backtest.get(),
            stdout: ci.stdout,
            default_branch: pipeline.default_branch.clone(),
            plan: ci.confirm.plan || args.plan,
            yes: ci.confirm.yes || args.yes,
            group_only: self.setup_group_only(group),
        };
        run(&parsed, &self.setup_context())
    }

    /// The `setup` group's own options given on the command line before a
    /// subcommand, which it would ignore, named as the group's help names
    /// them (`--staging/--no-staging`).
    fn setup_group_only(&self, group: &clap::ArgMatches) -> Vec<String> {
        let given = |matches: &clap::ArgMatches, id: &str| {
            matches.value_source(id) == Some(ValueSource::CommandLine)
        };
        let setup = self.root.find_subcommand("setup");
        let mut group_only: Vec<String> = Vec::new();
        for arg in setup.into_iter().flat_map(clap::Command::get_arguments) {
            let id = arg.get_id().as_str();
            if matches!(id, "path" | "yes" | "plan") || !given(group, id) {
                continue;
            }
            let long = |arg: &clap::Arg| arg.get_long().map(|long| format!("--{long}"));
            let partner = setup
                .into_iter()
                .flat_map(clap::Command::get_arguments)
                .find(|other| {
                    other.get_id() != arg.get_id()
                        && (other.get_id().as_str() == format!("no_{id}")
                            || id == format!("no_{}", other.get_id().as_str())
                            || (id, other.get_id().as_str()) == ("lint_all", "lint_changed")
                            || (id, other.get_id().as_str()) == ("lint_changed", "lint_all"))
                });
            let name = match (long(arg), partner.and_then(long)) {
                (Some(own), Some(other)) if id.starts_with("no_") || id == "lint_all" => {
                    format!("{other}/{own}")
                }
                (Some(own), Some(other)) => format!("{own}/{other}"),
                (Some(own), None) => own,
                _ => id.to_owned(),
            };
            if !group_only.contains(&name) {
                group_only.push(name);
            }
        }
        group_only
    }

    /// The setup commands' context.
    fn setup_context(&self) -> crate::commands::setup::Context<'_> {
        crate::commands::setup::Context {
            repo: self.globals.repo.as_deref(),
            env: self.env,
            cwd: &self.cwd,
            mode: self.mode,
            version: &self.host.version,
            quiet: self.globals.quiet,
            terminal: self.terminal(),
            interrupt: self.host.interrupt.clone(),
            stderr: self.host.log_sink.clone(),
            proxy: self.globals.proxy.as_deref(),
        }
    }

    /// `opentide setup env|hooks|platforms|repo|mcp|vscode`: the step, where
    /// it writes, and whether to ask first.
    fn setup_step(
        &self,
        args: &SetupArgs,
        group: &clap::ArgMatches,
        step: crate::commands::setup::run::Step,
        target: &crate::tree::SetupTarget,
        confirm: &crate::tree::SetupConfirm,
    ) -> crate::commands::Report {
        use crate::commands::setup::run::{Paths, subcommand};
        let own = group.subcommand().map(|(_, own)| own);
        let flag_given = own.is_some_and(|own| given(own, "path_flag"));
        let positional_given = own.is_some_and(|own| given(own, "path"));
        let paths = Paths {
            own: if flag_given {
                Some(target.path_flag.clone())
            } else if positional_given {
                Some(target.path.clone())
            } else {
                None
            },
            group: given(group, "path").then(|| args.path.clone()),
            both: flag_given && positional_given,
            group_only: self.setup_group_only(group),
        };
        subcommand(
            &step,
            &paths,
            confirm.yes || args.yes,
            confirm.plan || args.plan,
            &self.setup_context(),
        )
    }

    /// `opentide setup skills` without a subcommand: the install.
    fn setup_skills(
        &self,
        args: &SetupArgs,
        skills: &crate::tree::SetupSkillsArgs,
        group: &clap::ArgMatches,
    ) -> crate::commands::Report {
        use crate::commands::setup::run::{Paths, SkillsArgs, skills as install};
        let own = group.subcommand().map(|(_, own)| own);
        let paths = Paths {
            own: own
                .is_some_and(|own| given(own, "path"))
                .then(|| skills.path.clone()),
            group: given(group, "path").then(|| args.path.clone()),
            both: false,
            group_only: self.setup_group_only(group),
        };
        let parsed = SkillsArgs {
            options: skills.into(),
            yes: skills.yes || args.yes,
            plan: skills.plan || args.plan,
        };
        install(&parsed, &paths, &self.setup_context())
    }

    /// `setup skills discover` and `setup skills show` (UC-4.1, #831): the
    /// target the command and its groups name, then the catalogue.
    fn setup_skills_catalogue(
        &self,
        matches: &clap::ArgMatches,
        group: &clap::ArgMatches,
        skills_command: SkillsCommand<'_>,
    ) -> crate::commands::Report {
        let path = match skills_command {
            SkillsCommand::Discover(_) => "setup skills discover",
            SkillsCommand::Show(_) => "setup skills show",
        };
        let (group_paths, refusal) = self.skills_group_options(matches);
        if let Some(refusal) = refusal {
            return skills_usage_error(path, refusal);
        }
        // `setup skills`' own matches, then the subcommand's.
        let leaf = group
            .subcommand()
            .and_then(|(_, skills)| skills.subcommand())
            .map(|(_, leaf)| leaf);
        let mut warnings = Vec::new();
        let own = match self.skills_own_path(skills_command, leaf, &mut warnings) {
            Ok(own) => own,
            Err(message) => return skills_usage_error(path, message),
        };
        let named: Vec<String> = group_paths.into_iter().chain(own).collect();
        let repo = match self.skills_target(&named) {
            Ok(repo) => repo,
            Err(message) => return skills_usage_error(path, message),
        };
        let mut report = self.read_skills_catalogue(skills_command, repo);
        report.warnings.splice(0..0, warnings);
        report
    }

    /// The options of the groups above a `setup skills` subcommand, which the
    /// subcommand would ignore, and their paths, which it takes: the paths,
    /// and the refusal naming the first group option typed.
    fn skills_group_options(&self, matches: &clap::ArgMatches) -> (Vec<String>, Option<String>) {
        let mut group_paths: Vec<String> = Vec::new();
        let mut refusal: Option<String> = None;
        let mut current = matches;
        let mut command = self.root.clone();
        let mut words = vec![crate::catalog::PROGRAM.to_owned()];
        while let Some((name, sub)) = current.subcommand() {
            let Some(group) = command.find_subcommand(name).cloned() else {
                break;
            };
            words.push(name.to_owned());
            if sub.subcommand().is_none() {
                break;
            }
            let invoked = sub.subcommand_name().unwrap_or_default().to_owned();
            let ignored: Vec<String> = group
                .get_arguments()
                .filter(|arg| {
                    let id = arg.get_id().as_str();
                    !matches!(id, "path" | "yes" | "plan") && given(sub, id)
                })
                .map(|arg| {
                    let mut names: Vec<String> = Vec::new();
                    if let Some(long) = arg.get_long() {
                        names.push(format!("--{long}"));
                    }
                    if let Some(short) = arg.get_short() {
                        names.push(format!("-{short}"));
                    }
                    names.join("/")
                })
                .collect();
            if !ignored.is_empty() && refusal.is_none() {
                let verb = if ignored.len() == 1 {
                    "configures"
                } else {
                    "configure"
                };
                refusal = Some(format!(
                    "{} {verb} `{}` itself and would be ignored by `{} {invoked}`.",
                    ignored.join(", "),
                    words.join(" "),
                    words.join(" ")
                ));
            }
            if given(sub, "path")
                && let Some(value) = sub.get_one::<String>("path")
            {
                group_paths.push(value.clone());
            }
            current = sub;
            command = group;
        }
        (group_paths, refusal)
    }

    /// The path the subcommand itself names, if any: `discover` takes it as
    /// `--path/-C` or as the deprecated positional (a warning, or the
    /// `cli_command_deprecated` log under `--json`); `show` as its positional.
    /// A usage message where `discover` is given both.
    fn skills_own_path(
        &self,
        skills_command: SkillsCommand<'_>,
        leaf: Option<&clap::ArgMatches>,
        warnings: &mut Vec<String>,
    ) -> Result<Option<String>, String> {
        let leaf_given = |id: &str| leaf.is_some_and(|leaf| given(leaf, id));
        Ok(match skills_command {
            SkillsCommand::Discover(discover) => {
                let flag = leaf_given("path_flag");
                let positional = leaf_given("path");
                if flag && positional {
                    return Err(
                        "Pass the repository path once: use --path/-C or the positional PATH, not both."
                            .to_owned(),
                    );
                }
                if positional {
                    let value = discover.path.clone();
                    let legacy =
                        format!("positional PATH (opentide setup skills discover {value})");
                    if self.mode == Mode::Json {
                        tracing::warn!(
                            legacy = legacy.as_str(),
                            use_instead = "--path/-C",
                            "cli_command_deprecated"
                        );
                    } else {
                        warnings.push(format!("{legacy} is deprecated; use --path/-C"));
                    }
                    Some(value)
                } else if flag {
                    Some(discover.path_flag.clone())
                } else {
                    None
                }
            }
            SkillsCommand::Show(show) => leaf_given("path").then(|| show.path.clone()),
        })
    }

    /// The folder `given` names, from the working directory; `--repo` where
    /// the path is the default `.` and `--repo` points elsewhere.
    fn setup_path(&self, given: &str) -> std::path::PathBuf {
        let candidate = std::path::Path::new(given);
        match self.globals.repo.as_deref() {
            Some(repo)
                if candidate == std::path::Path::new(".")
                    && crate::commands::setup::resolved(&self.cwd, std::path::Path::new(repo))
                        != crate::commands::setup::resolved(&self.cwd, &self.cwd) =>
            {
                self.cwd.join(repo)
            }
            _ => self.cwd.join(candidate),
        }
    }

    /// The repository the paths `named` (the groups', then the subcommand's)
    /// name, or the usage message where they name different ones.
    fn skills_target(&self, named: &[String]) -> Result<std::path::PathBuf, String> {
        let mut targets: Vec<std::path::PathBuf> = named
            .iter()
            .map(|given| crate::commands::setup::resolved(&self.cwd, &self.setup_path(given)))
            .collect();
        targets.dedup();
        if targets.len() > 1 {
            return Err(format!(
                "Pass the repository path once: {} name different targets.",
                named.join(" and ")
            ));
        }
        Ok(self.setup_path(named.last().map_or(".", String::as_str)))
    }

    /// Reads the catalogue of `repo`: `discover`'s list or `show`'s skill.
    fn read_skills_catalogue(
        &self,
        skills_command: SkillsCommand<'_>,
        repo: std::path::PathBuf,
    ) -> crate::commands::Report {
        use crate::commands::skills;
        let interrupt = &self.host.interrupt;
        let interrupted = || interrupt.requested();
        let network = skills::Network {
            env: self.env,
            proxy: self.globals.proxy.as_deref(),
            interrupted: &interrupted,
        };
        match skills_command {
            SkillsCommand::Discover(discover) => skills::discover(
                &skills::DiscoverArgs {
                    repo,
                    query: discover.query.clone(),
                    installed_only: discover.installed,
                    refresh: discover.refresh,
                },
                network,
                self.stdout_width(),
            ),
            SkillsCommand::Show(show) => skills::show(
                &show.name,
                &repo,
                show.refresh,
                network,
                self.mode == Mode::Json,
            ),
        }
    }
}

/// The subcommands of `setup skills` that read the catalogue.
#[derive(Clone, Copy)]
enum SkillsCommand<'a> {
    Discover(&'a crate::tree::SetupSkillsDiscoverArgs),
    Show(&'a crate::tree::SetupSkillsShowArgs),
}

/// Whether `id` was typed on the command line, not defaulted.
fn given(matches: &clap::ArgMatches, id: &str) -> bool {
    matches.value_source(id) == Some(ValueSource::CommandLine)
}

/// `setup skills discover|show` refused with `message`, a usage error.
fn skills_usage_error(path: &str, message: String) -> crate::commands::Report {
    let mut failure = crate::envelope::Failure::new(code::USAGE_INVALID_VALUE, message);
    failure.argument = None;
    crate::commands::Report::failed(path, ExitCode::Usage, failure)
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use crate::env::Env;

    /// `opentide <args>` in `cwd` with no network: the exit code, stdout and
    /// stderr.
    fn opentide(cwd: &Path, args: &[&str]) -> (i32, String, String) {
        let env = Env::from_pairs([
            ("HTTPS_PROXY", "http://[proxy"),
            ("HTTP_PROXY", "http://[proxy"),
        ]);
        let typed: Vec<String> = args.iter().map(|arg| (*arg).to_owned()).collect();
        let ran = crate::embed::run_captured(&typed, &env, cwd, "0.0.0", false);
        (
            ran.exit_code,
            String::from_utf8(ran.stdout).unwrap(),
            String::from_utf8(ran.stderr).unwrap(),
        )
    }

    /// The usage error of `opentide --json <args>`: its message.
    fn refused(args: &[&str]) -> String {
        let dir = tempfile::tempdir().unwrap();
        let args: Vec<&str> = std::iter::once("--json")
            .chain(args.iter().copied())
            .collect();
        let (code, stdout, stderr) = opentide(dir.path(), &args);
        assert_eq!(code, 2, "{args:?}: {stdout}{stderr}");
        let document: serde_json::Value = serde_json::from_str(&stdout).unwrap();
        assert_eq!(
            document["failure"]["code"], "usage_invalid_value",
            "{document}"
        );
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 0);
        document["message"].as_str().unwrap().to_owned()
    }

    #[test]
    fn options_a_subcommand_would_ignore_are_refused_by_name() {
        let cases: [(&[&str], &str); 4] = [
            (
                &["setup", "--no-staging", "--lint-all", "env"],
                "--staging/--no-staging, --lint-changed/--lint-all configure `opentide setup` itself and would be ignored by `opentide setup env`.",
            ),
            (
                &["setup", "--env", "skills", "discover"],
                "--env configures `opentide setup` itself and would be ignored by `opentide setup skills`.",
            ),
            (
                &["setup", "skills", "--cursor", "discover"],
                "--cursor configures `opentide setup skills` itself and would be ignored by `opentide setup skills discover`.",
            ),
            (
                &["setup", "skills", "--cursor", "--all", "show", "x"],
                "--cursor, --all configure `opentide setup skills` itself and would be ignored by `opentide setup skills show`.",
            ),
        ];
        for (args, message) in cases {
            assert_eq!(refused(args), message, "{args:?}");
        }
    }

    #[test]
    fn a_catalogue_command_takes_one_repository_path() {
        assert_eq!(
            refused(&["setup", "--path", "a", "skills", "discover", "--path", "b"]),
            "Pass the repository path once: a and b name different targets."
        );
        // The positional PATH counts as one too.
        assert_eq!(
            refused(&["setup", "--path", "a", "skills", "discover", "b"]),
            "Pass the repository path once: a and b name different targets."
        );
        assert_eq!(
            refused(&["setup", "skills", "discover", "a", "--path", "a"]),
            "Pass the repository path once: use --path/-C or the positional PATH, not both."
        );
    }

    #[test]
    fn a_positional_path_is_where_a_step_writes() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir(dir.path().join("ws")).unwrap();
        let (code, stdout, stderr) =
            opentide(dir.path(), &["--json", "setup", "env", "ws", "--yes"]);
        assert_eq!(code, 0, "{stdout}{stderr}");
        assert!(dir.path().join("ws/.env.example").is_file());
        assert!(!dir.path().join(".env.example").exists());
    }

    /// The positional path of `skills discover` still works and says what
    /// replaces it: on stderr, or in the log under `--json`.
    #[test]
    fn a_positional_catalogue_path_is_deprecated() {
        let dir = tempfile::tempdir().unwrap();
        let (_, _, stderr) = opentide(dir.path(), &["setup", "skills", "discover", "."]);
        assert!(
            stderr.contains(
                "positional PATH (opentide setup skills discover .) is deprecated; use --path/-C"
            ),
            "{stderr}"
        );
        let (_, stdout, stderr) =
            opentide(dir.path(), &["--json", "setup", "skills", "discover", "."]);
        assert!(!stdout.contains("is deprecated"), "{stdout}");
        let logged: serde_json::Value = stderr
            .lines()
            .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
            .find(|line| line["event"] == "cli_command_deprecated")
            .unwrap_or_else(|| panic!("{stderr}"));
        assert_eq!(
            logged["legacy"],
            "positional PATH (opentide setup skills discover .)"
        );
        assert_eq!(logged["use_instead"], "--path/-C");
    }

    /// `--repo` stands in for the default `.`, so naming the same folder
    /// again is one target.
    #[test]
    fn the_repo_flag_stands_in_for_a_default_catalogue_path() {
        let dir = tempfile::tempdir().unwrap();
        let (code, stdout, stderr) = opentide(
            dir.path(),
            &[
                "--json", "--repo", "other", "setup", "--path", ".", "skills", "discover",
                "--path", "other",
            ],
        );
        // Not a usage error: the command runs, and fails at the proxy above,
        // which is no address.
        assert_eq!(code, 1, "{stdout}{stderr}");
        let document: serde_json::Value = serde_json::from_str(&stdout).unwrap();
        assert_eq!(document["command"], "setup skills discover", "{document}");
        assert!(
            !format!("{stdout}{stderr}").contains("name different targets"),
            "{stdout}{stderr}"
        );
    }
}
