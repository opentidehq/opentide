//! One run of `opentide`: from the command line to the exit code.
//!
//! [`run`] reads the global flags, resolves the output mode, sets up logging
//! for it, parses the command line with clap, reports usage errors through
//! the contract, runs the command and catches whatever it did not expect
//! ([`crate::crash`]). It writes to the streams it is given, so the binary,
//! the Python and npm launchers and the tests all run the same code.

use crate::catalog;
use crate::commands::result::{ExitCode, Status};
use crate::crash::{self, Facts, Internal};
use crate::env::Env;
use crate::envelope::{Failure, INTERRUPTED_EXIT_CODE, NextAction, Outcome, USAGE_EXIT_CODE, code};
use crate::json::Object;
use crate::json::document_text;
use crate::logging::{self, LogLayer, Sink};
use crate::mode::{self, Inputs, Mode};
use crate::redact::{Redactor, url_secrets, workspace_redactor};
use crate::render::outcome::{Console, OutcomeKind};
use crate::render::text::{Colour, Text};
use crate::usage;
use anstyle::Style;
use clap::FromArgMatches;
use clap::parser::ValueSource;

use crate::tree::RootCommand;
use std::cell::RefCell;
use std::io::Write;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant, SystemTime};

mod author;
mod report;
mod servers;
mod setup;
mod ship;
mod validate;

/// What the embedding process tells the run about itself.
pub struct Host {
    /// opentide's version, as `--version` and the catalogue print it.
    pub version: String,
    /// Whether stdout is a terminal.
    pub stdout_tty: bool,
    /// Whether stderr is a terminal.
    pub stderr_tty: bool,
    /// Where log lines go: stderr.
    pub log_sink: Sink,
    /// The working directory, whose workspace the redactor reads.
    pub cwd: Option<PathBuf>,
    /// The terminal's width in columns, when there is a terminal.
    pub width: Option<usize>,
    /// Ctrl-C for this run: set by the handler ([`install_interrupt_handler`]),
    /// polled by long jobs ([`Interrupt::requested`]).
    pub interrupt: Interrupt,
}

/// Ctrl-C, as one run sees it.
///
/// The first Ctrl-C sets it: long jobs (tenant calls) poll
/// [`Interrupt::requested`], stop and clean up, and the run then prints
/// `error: interrupted` on stderr and exits 130 with no JSON document. A
/// second Ctrl-C, or a run that has not stopped after [`INTERRUPT_GRACE`],
/// ends the process at once with the same line and code.
#[derive(Clone, Debug, Default)]
pub struct Interrupt {
    requested: Arc<AtomicBool>,
    reported: Arc<AtomicBool>,
    at_once: Arc<AtomicBool>,
}

impl Interrupt {
    /// Records a Ctrl-C; whether one was recorded before.
    pub fn request(&self) -> bool {
        self.requested.swap(true, Ordering::SeqCst)
    }

    /// Whether Ctrl-C was pressed: long jobs poll this and stop.
    pub fn requested(&self) -> bool {
        self.requested.load(Ordering::SeqCst)
    }

    /// Has the first Ctrl-C end the process at once, with no grace: for a
    /// run that blocks without polling [`Interrupt::requested`] and holds
    /// nothing to clean up (`lsp start`'s server on stdio).
    pub fn stop_at_once(&self) {
        self.at_once.store(true, Ordering::SeqCst);
    }

    /// Takes back a Ctrl-C a command handled as its way to stop
    /// (`validate --watch` exits 0): the run then reports no interruption.
    pub fn consume(&self) {
        self.requested.store(false, Ordering::SeqCst);
    }

    /// Prints `error: interrupted` once, whoever reports it first; 130.
    pub fn report(&self, err: &mut dyn Write) -> i32 {
        if !self.reported.swap(true, Ordering::SeqCst) {
            let _ignored = err.write_all(b"error: interrupted\n");
            let _ignored = err.flush();
        }
        INTERRUPTED_EXIT_CODE
    }
}

/// How long the run has to stop after the first Ctrl-C before the process
/// ends without it.
pub const INTERRUPT_GRACE: Duration = Duration::from_secs(5);

/// The parsed root options and global flags: what every command shares.
#[expect(
    clippy::struct_excessive_bools,
    reason = "the root's flags, one field each, as the command line has them"
)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Globals {
    /// `--json`.
    pub json: bool,
    /// `--no-color`.
    pub no_color: bool,
    /// `--debug`.
    pub debug: bool,
    /// `--quiet`.
    pub quiet: bool,
    /// `--verbose`: print notes too.
    pub verbose: bool,
    /// `--version` or `-V`.
    pub version: bool,
    /// `--install-completion`.
    pub install_completion: bool,
    /// `--show-completion`.
    pub show_completion: bool,
    /// `--repo`, as typed on the command line (not from the environment).
    pub repo: Option<String>,
    /// `--proxy`, from the command line or `OPENTIDE_PROXY`.
    pub proxy: Option<String>,
    /// `--data`, as typed on the command line (not from the environment).
    pub data: Option<String>,
}

/// `args` parsed as far as clap can: the global flags, the root's options and
/// the command path, even from a command line with a usage error in it (the
/// error is reported once the run's mode is known).
pub fn lenient_matches(root: &clap::Command, args: &[String]) -> clap::ArgMatches {
    // `--help` is a flag here, so the help's run knows its globals too.
    fn lenient(command: clap::Command) -> clap::Command {
        let command = command.ignore_errors(true).mut_subcommands(lenient);
        if command.get_arguments().any(|arg| arg.get_id() == "help") {
            command.mut_arg("help", |arg| arg.action(clap::ArgAction::SetTrue))
        } else {
            command
        }
    }
    lenient(root.clone())
        .try_get_matches_from(
            std::iter::once(catalog::PROGRAM.to_owned()).chain(args.iter().cloned()),
        )
        .unwrap_or_default()
}

/// The command path `args` name (`["generate", "docs", "rules"]`), as far as
/// it parses.
pub fn command_words(root: &clap::Command, args: &[String]) -> Vec<String> {
    command_path(&lenient_matches(root, args))
}

/// Reads the root's options and the global flags of `args`, parsed into
/// `matches` by [`lenient_matches`].
///
/// A global flag is any of its words before `--`: no option takes a value
/// that starts with `-` but by `=`, so that is what clap reads too, and it
/// still holds where clap stopped short, after a usage error
/// (`valdiate --json`) or after `generate`'s phases (`generate docs --json`).
pub fn globals(args: &[String], matches: &clap::ArgMatches, env: &Env) -> Globals {
    let typed_flag = |name: &str| {
        args.iter()
            .take_while(|word| *word != "--")
            .any(|word| word == name)
    };
    let flag = |id: &str| matches.try_get_one::<bool>(id).ok().flatten() == Some(&true);
    // `--repo` and `--data` as typed: their environment variables are read
    // where the workspace is found.
    let typed = |id: &str| {
        let value = matches.try_get_one::<String>(id).ok().flatten()?;
        (matches.value_source(id) == Some(ValueSource::CommandLine)).then(|| value.clone())
    };
    Globals {
        json: typed_flag("--json"),
        no_color: typed_flag("--no-color"),
        debug: typed_flag("--debug"),
        quiet: typed_flag("--quiet"),
        verbose: typed_flag("--verbose"),
        version: flag("version"),
        install_completion: flag("install_completion"),
        show_completion: flag("show_completion"),
        repo: typed("repo"),
        data: typed("data"),
        proxy: typed("proxy").or_else(|| env.get("OPENTIDE_PROXY").map(str::to_owned)),
    }
}

/// What a run resolved before it started the command.
struct Run<'a> {
    args: Vec<String>,
    root: clap::Command,
    globals: Globals,
    mode: Mode,
    indent: bool,
    env: &'a Env,
    host: &'a Host,
    /// The working directory the commands read: [`Host::cwd`], or an empty
    /// path, which the commands take as the process's own, when the host
    /// gave none. Resolved once here so no command repeats it.
    cwd: PathBuf,
    started: Instant,
}

impl Run<'_> {
    fn duration_ms(&self) -> i64 {
        i64::try_from(self.started.elapsed().as_millis()).unwrap_or(i64::MAX)
    }

    /// Whether Ctrl-C was pressed: long jobs poll this and stop.
    pub fn interrupted(&self) -> bool {
        self.host.interrupt.requested()
    }

    /// Prints `outcome` in this run's mode; its exit code. A run Ctrl-C
    /// stopped prints nothing here: [`run`] reports it. A write that fails
    /// is the run's error ([`run`] reports it).
    fn emit(
        &self,
        outcome: &Outcome,
        lines: &[String],
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        if self.interrupted() {
            return Ok(INTERRUPTED_EXIT_CODE);
        }
        match self.mode {
            Mode::Json => {
                let text = document_text(&outcome.document(self.duration_ms()), self.indent);
                out.write_all(text.as_bytes())?;
            }
            _ if outcome.failure.is_some() && outcome.exit_code != ExitCode::Success => {
                let message = outcome
                    .failure
                    .as_ref()
                    .map_or(outcome.message.as_str(), |failure| failure.message.as_str());
                let console = self.console(self.host.stderr_tty);
                let mut text = console.error(message, &[], self.mode, false);
                text.push_str(&console.next_actions(&outcome.next_actions));
                text.push_str(&console.agent_tip(self.mode));
                err.write_all(text.as_bytes())?;
            }
            Mode::Mcp => {}
            _ => {
                let console = self.console(self.host.stdout_tty);
                let bold = Style::new().bold();
                for line in lines {
                    out.write_all(console.line(&Text::styled(line, &bold)).as_bytes())?;
                }
                out.write_all(
                    console
                        .outcome(OutcomeKind::Ok, &outcome.message)
                        .as_bytes(),
                )?;
                out.write_all(console.next_actions(&outcome.next_actions).as_bytes())?;
            }
        }
        out.flush()?;
        err.flush()?;
        Ok(outcome.exit_code.code())
    }

    /// A usage error a command found itself once the line parsed: exit 2,
    /// the envelope under `--json`, else clap's error layout for the command
    /// at `path` (its `Usage:` line and `--help` hint).
    fn refuse(
        &self,
        path: &[String],
        failure: Failure,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        let mut root = self.root.clone();
        // Built, every command knows its parents' names (`opentide setup`).
        root.build();
        let rendered = usage::command_at(&root, path)
            .clone()
            .error(clap::error::ErrorKind::ValueValidation, &failure.message)
            .render();
        let problem = usage::UsageError {
            command: path.join(" "),
            failure,
            rendered,
        };
        self.emit_usage(problem, out, err)
    }

    /// A clap parse error: the envelope under `--json`, else clap's own
    /// rendered error on stderr. Exit 2.
    fn emit_usage(
        &self,
        problem: usage::UsageError,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        if self.mode == Mode::Json {
            let outcome = Outcome::failed(&problem.command, ExitCode::Usage, problem.failure);
            return self.emit(&outcome, &[], out, err);
        }
        let console = self.console(self.host.stderr_tty);
        let text = if console.colour == Colour::Full {
            problem.rendered.ansi().to_string()
        } else {
            problem.rendered.to_string()
        };
        err.write_all(text.as_bytes())?;
        err.write_all(console.agent_tip(self.mode).as_bytes())?;
        err.flush()?;
        Ok(USAGE_EXIT_CODE)
    }

    /// The stream the lines go to: colour in `human` mode, bold and dim only
    /// in `plain` mode, on a terminal that is not `TERM=dumb`; wrapped at its
    /// width there, whole on a pipe. `FORCE_COLOR` (or `CLICOLOR_FORCE`) asks
    /// for colour on a pipe, in CI and under `TERM=dumb` too, in `human` and
    /// `plain` modes ([`Run::forced_colour`]); the other modes stay free of it.
    fn console(&self, tty: bool) -> Console {
        let dumb = self
            .env
            .get("TERM")
            .unwrap_or_default()
            .trim()
            .eq_ignore_ascii_case("dumb");
        let colour = match self.mode {
            Mode::Human | Mode::Plain if self.forced_colour() => Colour::Full,
            _ if !tty || dumb => Colour::None,
            Mode::Human => Colour::Full,
            Mode::Plain => Colour::Mono,
            _ => Colour::None,
        };
        Console {
            colour,
            // A coding agent's pty is no person's terminal: its lines stay
            // whole, as off a terminal.
            width: self
                .host
                .width
                .filter(|_| tty && matches!(self.mode, Mode::Human | Mode::Plain)),
        }
    }

    /// Whether the environment forces colour on this run: `FORCE_COLOR` or
    /// `CLICOLOR_FORCE`, in `human` and `plain` modes. An explicit `--no-color`
    /// wins over it, as `NO_COLOR` does (`Env::colour_choice`).
    fn forced_colour(&self) -> bool {
        matches!(self.mode, Mode::Human | Mode::Plain)
            && !self.globals.no_color
            && self.env.colour_choice() == Some(true)
    }

    /// The help of the command at `path` on `out`; `code`. Coloured in `human`
    /// mode and where the environment forces colour.
    fn help(&self, path: &[String], code: i32, out: &mut dyn Write) -> std::io::Result<i32> {
        let colour = self.mode == Mode::Human || self.forced_colour();
        let text = crate::help::render(&self.root, path, colour);
        out.write_all(text.as_bytes())?;
        out.flush()?;
        Ok(code)
    }

    /// The home screen of a bare `opentide` (`commands::home`), for this
    /// run's terminal; `None` where it cannot be drawn and the help shows.
    fn home(&self) -> Option<String> {
        let cwd = self
            .host
            .cwd
            .clone()
            .or_else(|| std::env::current_dir().ok())?;
        let home = self
            .env
            .get(if cfg!(windows) { "USERPROFILE" } else { "HOME" })
            .filter(|home| !home.is_empty())
            .map(PathBuf::from);
        let facts = crate::commands::home::gather(&self.host.version, &cwd, self.env);
        let console = self.console(self.host.stdout_tty);
        Some(crate::commands::home::render(
            &facts,
            &crate::commands::home::Screen {
                colour: console.colour,
                width: self.host.width.unwrap_or(80),
                cwd: &cwd,
                home: home.as_deref(),
            },
        ))
    }

    /// `--show-completion [SHELL]` (`install` false) or
    /// `--install-completion [SHELL]`: the script on stdout, or installed.
    fn completion(
        &self,
        install: bool,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        use crate::commands::completion;
        let option = if install {
            "--install-completion"
        } else {
            "--show-completion"
        };
        // The shell named after the option: `--show-completion bash`.
        let words: Vec<String> = self
            .args
            .iter()
            .skip_while(|word| !option.eq(*word))
            .skip(1)
            .filter(|word| !word.starts_with('-'))
            .cloned()
            .collect();
        let shell = match completion::named_shell(&words, option) {
            Ok(Some(shell)) => shell,
            Ok(None) => {
                if let Some(shell) = completion::detect(self.env.get("SHELL")) {
                    shell
                } else {
                    let message = format!(
                        "Could not tell which shell this is. Name it: {}",
                        completion::form(option)
                    );
                    return self.refuse(&[], Failure::new(code::USAGE_ERROR, message), out, err);
                }
            }
            Err(message) => {
                let mut failure = Failure::new(code::USAGE_INVALID_VALUE, message);
                failure.argument = Some(option.to_owned());
                return self.refuse(&[], failure, out, err);
            }
        };
        let script = completion::script(shell);
        if !install {
            out.write_all(script.as_bytes())?;
            out.flush()?;
            return Ok(0);
        }
        let home = self
            .env
            .get(if cfg!(windows) { "USERPROFILE" } else { "HOME" })
            .filter(|home| !home.is_empty())
            .map(PathBuf::from);
        let profile = matches!(shell, "powershell" | "pwsh")
            .then(|| completion::powershell_profile(shell))
            .flatten();
        let installed = home.as_deref().map_or_else(
            || {
                Err(std::io::Error::new(
                    std::io::ErrorKind::NotFound,
                    "no home folder (HOME is not set)",
                ))
            },
            |home| completion::install(shell, &script, home, profile.as_deref()),
        );
        let outcome = match installed {
            Ok(installed) => {
                let shown = completion::person_path(&installed.path, &self.cwd, home.as_deref());
                let next = if installed.reload.is_empty() {
                    NextAction::new(installed.reason, "")
                } else {
                    NextAction::new(installed.reload, installed.reason)
                };
                Outcome {
                    command: String::new(),
                    status: Status::Completed,
                    message: format!("Installed {shell} completion in {shown}"),
                    data: Object::from([
                        ("shell".into(), crate::json::Json::Str(shell.to_owned())),
                        (
                            "path".into(),
                            crate::json::Json::Str(installed.path.to_string_lossy().into_owned()),
                        ),
                    ]),
                    exit_code: ExitCode::Success,
                    summary: Object::new(),
                    next_actions: vec![next],
                    failure: None,
                }
            }
            Err(error) => Outcome::failed(
                "",
                ExitCode::Failure,
                Failure::new(
                    "io_error",
                    format!("Could not install {shell} completion: {error}"),
                ),
            ),
        };
        self.emit(&outcome, &[], out, err)
    }

    #[expect(clippy::too_many_lines, reason = "kept whole; split when next touched")]
    fn dispatch(&self, out: &mut dyn Write, err: &mut dyn Write) -> std::io::Result<i32> {
        if self.globals.version {
            writeln!(out, "{} {}", catalog::PROGRAM, self.host.version)?;
            out.flush()?;
            return Ok(0);
        }
        if self.globals.install_completion || self.globals.show_completion {
            return self.completion(self.globals.install_completion, out, err);
        }
        if self.args.is_empty() && self.mode == Mode::Human {
            // A person at a terminal: the home screen (D3), else the help.
            if let Some(screen) = self.home() {
                out.write_all(screen.as_bytes())?;
                out.flush()?;
                return Ok(0);
            }
        }
        if self.args.is_empty() && !self.mode.is_machine() {
            return self.help(&[], 0, out);
        }
        let typed_line =
            std::iter::once(catalog::PROGRAM.to_owned()).chain(self.args.iter().cloned());
        let matches = match self.root.clone().try_get_matches_from(typed_line) {
            Ok(matches) => matches,
            Err(error) => {
                let path = command_words(&self.root, &self.args);
                match error.kind() {
                    clap::error::ErrorKind::DisplayHelp => return self.help(&path, 0, out),
                    // `opentide mcp`: a person gets the group's help, exit 2;
                    // json and agent mode get the usage error below.
                    clap::error::ErrorKind::DisplayHelpOnMissingArgumentOrSubcommand
                        if matches!(self.mode, Mode::Human | Mode::Plain) =>
                    {
                        return self.help(&path, USAGE_EXIT_CODE, out);
                    }
                    _ => {}
                }
                let problem = usage::describe(&self.root, &self.args, error);
                return self.emit_usage(problem, out, err);
            }
        };
        let words = command_path(&matches);
        let typed = match crate::tree::Cli::from_arg_matches(&matches) {
            Ok(cli) => cli,
            // The tree and its derive disagree: a bug, reported as one.
            Err(error) => return Err(std::io::Error::other(error.to_string())),
        };
        // `OPENTIDE_REPO_ROOT` and `OPENTIDE_TIDE_WORKSPACE` are held to the
        // same test (A10): a typo in a CI variable would otherwise read as
        // an empty catalogue that passes. Each one set must name a folder,
        // as the MCP server requires. The servers a host starts (`mcp`,
        // `lsp`, `serve`) answer for it per request instead: MCP's catalogue
        // tools refuse with `workspace_not_found`; `doctor` reports it as its
        // failed `workspace` check, which exists to diagnose it. An empty
        // value names no folder. A typed `--repo` replaces both.
        let first = words.first().map(String::as_str);
        let mut named: Vec<(&str, String)> = match &self.globals.repo {
            Some(repo) if first != Some("setup") => vec![("--repo", repo.clone())],
            Some(_) => Vec::new(),
            None if matches!(first, Some("setup" | "mcp" | "lsp" | "serve" | "doctor")) => {
                Vec::new()
            }
            None => ["OPENTIDE_REPO_ROOT", "OPENTIDE_TIDE_WORKSPACE"]
                .into_iter()
                .filter_map(|name| {
                    self.env
                        .get(name)
                        .filter(|value| !value.is_empty())
                        .map(|value| (name, value.to_owned()))
                })
                .collect(),
        };
        // The data root (A9) is held to the same test by every command: it
        // changes only `--technique` completion, so a path that names no
        // folder was accepted and ignored. A typed `--data` replaces the
        // variable.
        match &self.globals.data {
            Some(data) => named.push(("--data", data.clone())),
            None => named.extend(
                self.env
                    .get("OPENTIDE_DATA_ROOT")
                    .filter(|value| !value.is_empty())
                    .map(|value| ("OPENTIDE_DATA_ROOT", value.to_owned())),
            ),
        }
        if let Some((named, repo)) = named
            .into_iter()
            .find(|(_, repo)| !self.resolve(repo).is_dir())
        {
            let problem = if self.resolve(&repo).exists() {
                "is not a directory"
            } else {
                "does not exist"
            };
            let message = if named.starts_with("--") {
                format!("{named} {repo} {problem}")
            } else {
                format!("{named}={repo} {problem}")
            };
            let mut failure = Failure::new(code::USAGE_INVALID_VALUE, message);
            failure.argument = Some(named.into());
            let mut outcome = Outcome::failed("", ExitCode::Usage, failure);
            let reason = match named {
                "--repo" => "--repo takes the folder with .opentide/ in it",
                "OPENTIDE_REPO_ROOT" => {
                    "OPENTIDE_REPO_ROOT names the folder with .opentide/ in it, as --repo does"
                }
                "--data" => "--data takes a folder; only --technique completion reads it",
                "OPENTIDE_DATA_ROOT" => {
                    "OPENTIDE_DATA_ROOT names a folder, as --data does; only --technique \
                     completion reads it"
                }
                _ => "OPENTIDE_TIDE_WORKSPACE names the folder whose objects are read",
            };
            outcome.next_actions = vec![NextAction::new("opentide --help", reason)];
            return self.emit(&outcome, &[], out, err);
        }
        if self.globals.quiet && self.globals.verbose {
            let mut failure = Failure::new(
                code::USAGE_ERROR,
                "--quiet and --verbose cannot be used together",
            );
            failure.argument = Some("--verbose".into());
            let outcome = Outcome::failed("", ExitCode::Usage, failure);
            return self.emit(&outcome, &[], out, err);
        }
        // The commands dispatched by their clap derive structs (`tree.rs`).
        match &typed.command {
            Some(RootCommand::Info(args)) => {
                let report = self.info(args);
                let code = self.emit_report(&report, out, err);
                // `info catalog`'s document is large (see `release`).
                release(report);
                return code;
            }
            Some(RootCommand::Validate(args)) if args.command.is_none() => {
                return self.run_validate(args, out, err);
            }
            Some(RootCommand::Lint(args)) => {
                let report = self.lint(args);
                return self.emit_report(&report, out, err);
            }
            Some(RootCommand::New(crate::tree::NewArgs {
                command: Some(command),
            })) => {
                let report = self.new_object(command);
                return self.emit_report(&report, out, err);
            }
            Some(RootCommand::Query(args)) => {
                let report = self.query(args);
                return self.emit_report(&report, out, err);
            }
            Some(RootCommand::Explain(args)) => {
                let report = crate::commands::explain::run(args.code.as_deref(), &self.terminal());
                return self.emit_report(&report, out, err);
            }
            Some(RootCommand::Commands(_)) => {
                let (data, summary) = catalog::document(&self.host.version);
                let count = catalog::entries(&self.root).len();
                let outcome = Outcome {
                    command: "commands".into(),
                    status: Status::Completed,
                    message: format!("{count} commands"),
                    data: Object::from_iter(data),
                    exit_code: ExitCode::Success,
                    summary: Object::from_iter(summary),
                    next_actions: Vec::new(),
                    failure: None,
                };
                let lines = if self.mode == Mode::Json {
                    Vec::new()
                } else {
                    catalog::tree_lines()
                };
                return self.emit(&outcome, &lines, out, err);
            }
            Some(RootCommand::Generate(args)) => {
                let report = self.generate(args, &matches);
                return self.emit_report(&report, out, err);
            }
            Some(RootCommand::Validate(
                validate @ crate::tree::ValidateArgs {
                    command: Some(crate::tree::ValidateCommand::Query(query)),
                    ..
                },
            )) => {
                let report = self.validate_query(validate, query);
                return self.emit_report(&report, out, err);
            }
            Some(RootCommand::Migrate(crate::tree::MigrateArgs {
                command: Some(crate::tree::MigrateCommand::VocabScope(args)),
            })) => {
                let report = crate::commands::migrate::run(
                    &crate::commands::migrate::Args::from(args),
                    self.globals.repo.as_deref(),
                    self.env,
                    &self.cwd,
                );
                return self.emit_report(&report, out, err);
            }
            Some(RootCommand::Deploy(deploy)) => return self.run_deploy(deploy, out, err),
            Some(RootCommand::Setup(args)) => {
                let report = self.setup(args, &matches);
                return self.emit_report(&report, out, err);
            }
            Some(RootCommand::Mcp(crate::tree::McpArgs {
                command: Some(crate::tree::McpCommand::Start(_)),
            })) => {
                // The server never polls the interrupt and serves stdio until
                // its client closes stdin: after a Ctrl-C it does not start
                // ([`run`] reports the interrupt).
                if self.interrupted() {
                    return Ok(INTERRUPTED_EXIT_CODE);
                }
                // stdout is JSON-RPC's: nothing is emitted around the server.
                let places = self.server_places();
                let launch = crate::mcp::Launch {
                    cwd: places.cwd,
                    repo: places.repo,
                    data: places.data,
                    proxy: places.proxy,
                    debug: places.debug,
                };
                return crate::mcp::serve(&launch, &self.host.version);
            }
            Some(RootCommand::Serve(_)) => {
                // As `mcp start`: it does not start after a Ctrl-C.
                if self.interrupted() {
                    return Ok(INTERRUPTED_EXIT_CODE);
                }
                let places = self.server_places();
                let launch = crate::serve::Launch {
                    cwd: places.cwd,
                    repo: places.repo,
                    data: places.data,
                    proxy: places.proxy,
                    debug: places.debug,
                };
                return crate::serve::serve(&launch, &self.host.version, &self.host.interrupt);
            }
            Some(RootCommand::Tui(_)) => return self.run_tui(out, err),
            Some(RootCommand::Lsp(crate::tree::LspArgs {
                command: Some(crate::tree::LspCommand::Start(_)),
            })) => {
                // The server blocks on stdin and polls no interrupt: Ctrl-C
                // ends it at once, with exit 130 (interrupted), as for every
                // other command.
                self.host.interrupt.stop_at_once();
                // stdout is the protocol's: nothing is emitted around the server.
                return crate::commands::lsp::start_stdio(&self.host.version, err);
            }
            Some(RootCommand::Share(share)) => {
                return match self.share(share, &matches, &words.join(" ")) {
                    Ok(report) => self.emit_report(&report, out, err),
                    Err(failure) => self.refuse(&words, *failure, out, err),
                };
            }
            Some(RootCommand::Doctor(args)) => {
                let interrupt = self.host.interrupt.clone();
                let interrupted = || interrupt.requested();
                let report = crate::commands::doctor::run(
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
                );
                return self.emit_report(&report, out, err);
            }
            Some(RootCommand::Rules(crate::tree::RulesArgs {
                command: Some(crate::tree::RulesCommand::Unreviewed(args)),
            })) => {
                let report = crate::commands::rules::run(
                    &args.older_than,
                    self.globals.repo.as_deref(),
                    self.env,
                    &self.cwd,
                    jiff::Timestamp::now(),
                    self.mode != Mode::Json,
                );
                return self.emit_report(&report, out, err);
            }
            _ => {}
        }
        // Every command has a typed arm above: a tree and a dispatch that
        // disagree are a bug, reported as one.
        self.emit(&unhandled(&words.join(" ")), &[], out, err)
    }

    /// The streams, as a command lays its text out for them.
    fn terminal(&self) -> crate::commands::Terminal {
        crate::commands::Terminal {
            mode: self.mode,
            stdout: self.console(self.host.stdout_tty),
            stderr: self.console(self.host.stderr_tty),
            quiet: self.globals.quiet,
            verbose: self.globals.verbose,
            typed: self.args.clone(),
            stdout_tty: self.host.stdout_tty,
            width: self.host.width,
        }
    }

    /// The width a table or a long line is laid out at on stdout: `COLUMNS`,
    /// else the terminal's, else 80.
    fn stdout_width(&self) -> usize {
        if let Some(columns) = self
            .env
            .get("COLUMNS")
            .filter(|value| !value.is_empty() && value.bytes().all(|b| b.is_ascii_digit()))
            .and_then(|value| value.parse::<usize>().ok())
        {
            return columns;
        }
        if self.host.stdout_tty {
            self.host.width.unwrap_or(80)
        } else {
            80
        }
    }

    fn resolve(&self, path: &str) -> PathBuf {
        let path = PathBuf::from(path);
        match (&self.host.cwd, path.is_absolute()) {
            (Some(cwd), false) => cwd.join(path),
            _ => path,
        }
    }

    fn workspaces(&self) -> Vec<PathBuf> {
        let mut out = Vec::new();
        if let Some(repo) = &self.globals.repo {
            out.push(self.resolve(repo));
        }
        for name in ["OPENTIDE_TIDE_WORKSPACE", "OPENTIDE_REPO_ROOT"] {
            if let Some(value) = self.env.get(name).filter(|value| !value.is_empty()) {
                out.push(self.resolve(value));
            }
        }
        out.extend(self.host.cwd.clone());
        out
    }
}

impl Run<'_> {}

/// Where a stdio server runs, as its launch takes it.
struct ServerPlaces {
    cwd: Option<PathBuf>,
    repo: Option<String>,
    data: Option<String>,
    proxy: Option<String>,
    debug: bool,
}

/// The subcommand path `matches` ran.
/// The string a result holds at `key`, if any.
fn data_text(data: &crate::json::Object, key: &str) -> Option<String> {
    data.get(key).and_then(|value| match value {
        crate::json::Json::Str(text) => Some(text.clone()),
        _ => None,
    })
}

fn command_path(matches: &clap::ArgMatches) -> Vec<String> {
    let mut words = Vec::new();
    let mut current = matches;
    while let Some((name, sub)) = current.subcommand() {
        words.push(name.to_owned());
        current = sub;
    }
    words
}

thread_local! {
    static LAST_PANIC: RefCell<Option<Recorded>> = const { RefCell::new(None) };
}

/// What the panic hook keeps of a panic: its message, its location and the
/// backtrace, captured but not resolved. Resolving the symbols can take
/// hundreds of milliseconds on a large binary, so the hook leaves it to the
/// report ([`Recorded::into_internal`]): the hook stays cheap, a panic that
/// is caught and swallowed never pays for it, and a worker's panic reaches
/// [`catch_panic`], which stops the other workers, sooner.
struct Recorded {
    message: String,
    location: String,
    backtrace: std::backtrace::Backtrace,
}

impl Recorded {
    /// The crash report's record, with the backtrace resolved.
    fn into_internal(self) -> Internal {
        Internal {
            kind: "panic".into(),
            message: self.message,
            trace: format!("{}{}", self.location, self.backtrace),
        }
    }
}

/// Records each panic's message, location and backtrace for the crash report,
/// instead of printing them: [`run`] reports the panic itself.
pub fn install_panic_hook() {
    std::panic::set_hook(Box::new(record_panic));
}

/// The panic hook's work: the panic's message, location and backtrace, kept
/// for this thread's crash report.
fn record_panic(info: &std::panic::PanicHookInfo<'_>) {
    let message = crash::panic_message(info.payload());
    let location = info
        .location()
        .map(|location| {
            format!(
                "at {}:{}:{}\n",
                location.file(),
                location.line(),
                location.column()
            )
        })
        .unwrap_or_default();
    let backtrace = std::backtrace::Backtrace::force_capture();
    LAST_PANIC.with(|last| {
        *last.borrow_mut() = Some(Recorded {
            message,
            location,
            backtrace,
        });
    });
}

/// A panic caught on a worker thread, with the message, location and
/// backtrace the panic hook recorded there: [`resume`](Self::resume) raises
/// it again on the thread that joins the worker, whose crash report then
/// shows where the worker panicked. The hook's record is the panicking
/// thread's own and `resume_unwind` does not run the hook again, so a
/// worker's panic re-raised without it would lose its trace.
pub struct CaughtPanic {
    payload: Box<dyn std::any::Any + Send>,
    recorded: Option<Recorded>,
}

impl std::fmt::Debug for CaughtPanic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CaughtPanic")
            .field("message", &crash::panic_message(self.payload.as_ref()))
            .finish_non_exhaustive()
    }
}

impl CaughtPanic {
    /// A panic `join` returned, with what the hook recorded on this thread
    /// (none when the panic was another thread's).
    #[must_use]
    pub fn from_payload(payload: Box<dyn std::any::Any + Send>) -> Self {
        Self {
            payload,
            recorded: None,
        }
    }

    /// Raises the panic again on this thread, with the record of the thread
    /// it was caught on. Without one, this thread's record is cleared, so a
    /// stale record of an earlier panic never stands in for this one.
    pub fn resume(self) -> ! {
        LAST_PANIC.with(|last| *last.borrow_mut() = self.recorded);
        std::panic::resume_unwind(self.payload)
    }
}

/// Runs `work`, catching its panic with what the panic hook recorded on
/// this thread, for a worker thread to hand back ([`CaughtPanic`]).
///
/// # Errors
///
/// The panic of `work`.
pub fn catch_panic<T>(work: impl FnOnce() -> T) -> Result<T, CaughtPanic> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(work)).map_err(|payload| CaughtPanic {
        payload,
        recorded: LAST_PANIC.with(|last| last.borrow_mut().take()),
    })
}

/// The UTC time now: `2026-11-09T10:11:12Z`, the crash log's stamp
/// `20261109T101112123456Z`, and the log lines' `10:11:12`.
pub fn utc_now() -> (String, String, String) {
    utc_at(SystemTime::now())
}

/// [`utc_now`] at `time`, formatted by jiff (RFC 3339, in UTC).
pub fn utc_at(time: SystemTime) -> (String, String, String) {
    // A moment outside jiff's range (before year -9999 or after the end of
    // 9999) stops at the nearest end of it, not at 1970: the stamp stays
    // ordered with the time that made it.
    let at = jiff::Timestamp::try_from(time).unwrap_or(if time >= SystemTime::UNIX_EPOCH {
        jiff::Timestamp::MAX
    } else {
        jiff::Timestamp::MIN
    });
    let iso = at.strftime("%Y-%m-%dT%H:%M:%SZ").to_string();
    let stamp = at.strftime("%Y%m%dT%H%M%S%6fZ").to_string();
    let clock = at.strftime("%H:%M:%S").to_string();
    (iso, stamp, clock)
}

/// A log line's time: `2026-11-09 10:11:12` (UTC), the date-time a JSON line
/// carries; a text line under `--debug` shows the time part.
fn log_clock() -> String {
    utc_now()
        .0
        .replace('T', " ")
        .trim_end_matches('Z')
        .to_owned()
}

thread_local! {
    /// Whether [`run_keeping_document`] runs on this thread.
    static KEEPING_DOCUMENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The JSON document of the report the run printed, as `--json` would
    /// print it, while [`KEEPING_DOCUMENT`] is set.
    static KEPT_DOCUMENT: RefCell<Option<crate::json::Json>> = const { RefCell::new(None) };
}

/// [`run`] for a host that shows a run's output itself (`opentide tui`'s
/// Results tab): the exit code, and the JSON document `--json` would print
/// for the report the run printed, built from the same report (no second
/// run). `None` when the run printed no report (a usage error, a dry run's
/// plan).
pub fn run_keeping_document(
    argv: &[String],
    env: &Env,
    host: &Host,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> (i32, Option<crate::json::Json>) {
    KEPT_DOCUMENT.with(|kept| kept.borrow_mut().take());
    KEEPING_DOCUMENT.with(|keeping| keeping.set(true));
    let code = run(argv, env, host, out, err);
    KEEPING_DOCUMENT.with(|keeping| keeping.set(false));
    let document = KEPT_DOCUMENT.with(|kept| kept.borrow_mut().take());
    (code, document)
}

/// Runs `opentide` with `argv` (without the program name); the exit code.
pub fn run(
    argv: &[String],
    env: &Env,
    host: &Host,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    run_with(argv, env, host, out, err, |run, out, err| {
        Ok(run.dispatch(out, err)?)
    })
}

/// What a command returns: its exit code, or an error it did not expect,
/// which is reported as a crash, as a panic is.
pub type CommandResult = Result<i32, Box<dyn std::error::Error + Send + Sync>>;

/// [`run`], with the command step given: everything around it (modes,
/// logging, the crash handler) is the run's.
fn run_with(
    argv: &[String],
    env: &Env,
    host: &Host,
    out: &mut dyn Write,
    err: &mut dyn Write,
    command: impl FnOnce(&Run<'_>, &mut dyn Write, &mut dyn Write) -> CommandResult,
) -> i32 {
    let started = Instant::now();
    let root = catalog::root();
    let matches = lenient_matches(&root, argv);
    let globals = globals(argv, &matches, env);
    let leading = command_path(&matches);
    let mode = mode::resolve(
        Inputs {
            json_flag: globals.json,
            no_color: globals.no_color,
            command: &leading,
            stdout_tty: host.stdout_tty,
        },
        env,
    );
    let debug = globals.debug || env.debug_requested();
    let run = Run {
        indent: mode::json_indent(env, host.stdout_tty),
        args: argv.to_vec(),
        root,
        globals,
        mode,
        env,
        cwd: host.cwd.clone().unwrap_or_default(),
        host,
        started,
    };
    let mut redactor = workspace_redactor(&run.workspaces(), env);
    if let Some(proxy) = &run.globals.proxy {
        redactor = redactor.with_secrets(url_secrets(proxy).0);
    }
    let layer = LogLayer::new(
        logging::Config {
            debug,
            quiet: run.globals.quiet,
            // `--json` writes its log lines as JSON too, as OPENTIDE_LOG_JSON=1 does.
            json_lines: mode == Mode::Json || env.boolean("OPENTIDE_LOG_JSON").unwrap_or(false),
        },
        host.log_sink.clone(),
        redactor.clone(),
        log_clock,
    );
    let result = tracing::subscriber::with_default(logging::subscriber(layer), || {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| command(&run, out, err)))
    });
    if run.interrupted() {
        // The jobs stopped: one line, no document, whatever they returned.
        return host.interrupt.report(err);
    }
    match result {
        Ok(Ok(code)) => code,
        // The reader went away (`opentide --json commands | head -c1`):
        // nobody reads a report either. Exit 1, quietly, as the CLI always has.
        Ok(Err(error)) if is_broken_pipe(error.as_ref()) => 1,
        Ok(Err(error)) => {
            let internal = Internal::from_error(error.as_ref());
            report_internal(&run, &internal, &redactor, debug, out, err)
        }
        Err(payload) => {
            let internal = LAST_PANIC
                .with(|last| last.borrow_mut().take())
                .map_or_else(
                    || Internal {
                        kind: "panic".into(),
                        message: crash::panic_message(payload.as_ref()),
                        trace: String::new(),
                    },
                    Recorded::into_internal,
                );
            report_internal(&run, &internal, &redactor, debug, out, err)
        }
    }
}

fn report_internal(
    run: &Run<'_>,
    internal: &Internal,
    redactor: &Redactor,
    debug: bool,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    let words = command_words(&run.root, &run.args).join(" ");
    let facts = Facts::current(&run.host.version);
    let now = utc_now();
    crash::report(
        internal,
        &crash::Report {
            argv: &run.args,
            command: &words,
            mode: run.mode,
            debug,
            env: run.env,
            redactor,
            facts: &facts,
            stderr_tty: run.host.stderr_tty,
            indent: run.indent,
            log_dir: crash::crash_log_dir(run.env),
            now: (now.0, now.1),
        },
        out,
        err,
    )
}

/// Whether `error` is, or wraps, a write to a closed pipe.
fn is_broken_pipe(error: &(dyn std::error::Error + 'static)) -> bool {
    let mut current = Some(error);
    while let Some(error) = current {
        if error
            .downcast_ref::<std::io::Error>()
            .is_some_and(|error| error.kind() == std::io::ErrorKind::BrokenPipe)
        {
            return true;
        }
        current = error.source();
    }
    false
}

/// Ctrl-C: `interrupt` is set, and the run stops ([`Interrupt`]). The
/// process ends with `error: interrupted` and 130 on a second Ctrl-C, or when
/// the run has not stopped after [`INTERRUPT_GRACE`].
#[cfg(target_os = "wasi")]
pub fn install_interrupt_handler(interrupt: Interrupt) {
    // WASI delivers no signals: the host ends the module instead.
    let _ = interrupt;
}

/// Ctrl-C: `interrupt` is set, and the run stops ([`Interrupt`]). The
/// process ends with `error: interrupted` and 130 on a second Ctrl-C, or
/// when the run has not stopped after [`INTERRUPT_GRACE`]; a deploy's
/// promoted rule files no tenant received are put back first, since no
/// destructor runs then.
#[cfg(not(target_os = "wasi"))]
pub fn install_interrupt_handler(interrupt: Interrupt) {
    // A second install (an embedding host calling `main` twice) keeps the first.
    let _ignored = ctrlc::set_handler(move || {
        // Everything goes through `on_ctrl_c`: its tests cover the second
        // Ctrl-C's restore and the lock order this closure must keep.
        if let Some(code) = on_ctrl_c(&interrupt) {
            std::process::exit(code);
        }
        let interrupt = interrupt.clone();
        std::thread::spawn(move || {
            std::thread::sleep(INTERRUPT_GRACE);
            crate::commands::deploy_promote::restore_pending();
            std::process::exit(interrupt.report(&mut std::io::stderr().lock()));
        });
    });
}

/// What one Ctrl-C does short of ending the process: [`on_interrupt`] on
/// stderr, then, when the process ends now, a deploy's pending promoted
/// files put back ([`crate::commands::deploy_promote::restore_pending`]);
/// the exit code then, `None` on a first Ctrl-C. stderr is released before
/// the pending files are taken: a run that holds them and logs waits for
/// stderr, so taking both in the other order could block both threads.
pub fn on_ctrl_c(interrupt: &Interrupt) -> Option<i32> {
    let code = on_interrupt(interrupt, &mut std::io::stderr().lock());
    if code.is_some() {
        crate::commands::deploy_promote::restore_pending();
    }
    code
}

/// One Ctrl-C: the first tells the jobs and returns `None` (the run stops
/// and reports it); a second, or the first in a run that stops at once
/// ([`Interrupt::stop_at_once`]), reports it now and returns the exit code,
/// 130.
pub fn on_interrupt(interrupt: &Interrupt, err: &mut dyn Write) -> Option<i32> {
    if interrupt.request() || interrupt.at_once.load(Ordering::SeqCst) {
        Some(interrupt.report(err))
    } else {
        None
    }
}

/// Set by [`exit`]: the process ends when the run returns.
static PROCESS_ENDS: AtomicBool = AtomicBool::new(false);

/// Whether opentide is the whole process ([`exit`]), not a host's call.
/// Read only by the unix signal guard of the promotion
/// (`deploy_promote::guard_termination`).
#[cfg(unix)]
pub(crate) fn process_ends() -> bool {
    PROCESS_ENDS.load(Ordering::Relaxed)
}

/// `opentide` as the whole process: [`main`], then exit with its status.
/// The `opentide` binary calls it; a host that runs commands in its own
/// process (the Python package's `cli_main`) calls [`main`] instead.
pub fn exit(argv: &[String], version: &str) -> ! {
    PROCESS_ENDS.store(true, Ordering::Relaxed);
    std::process::exit(main(argv, version))
}

/// The width of the terminal stderr (else stdout) is, when either is one.
#[cfg(not(target_os = "wasi"))]
fn terminal_width() -> Option<usize> {
    terminal_size::terminal_size_of(std::io::stderr())
        .or_else(|| terminal_size::terminal_size_of(std::io::stdout()))
        .map(|(width, _)| usize::from(width.0))
}

/// The variable a WASI host sets to its terminal's width: WASI preview 1
/// has no call that tells a terminal's size, which the host knows (VS Code's
/// pseudoterminal; the golden harness's pty).
pub const TERMINAL_WIDTH_VARIABLE: &str = "OPENTIDE_TERMINAL_WIDTH";

/// WASI: the width the host names ([`TERMINAL_WIDTH_VARIABLE`]), as
/// natively the terminal itself tells it. The host sets it only when it
/// gives the module a terminal.
#[cfg(target_os = "wasi")]
fn terminal_width() -> Option<usize> {
    std::env::var(TERMINAL_WIDTH_VARIABLE)
        .ok()?
        .parse::<usize>()
        .ok()
        .filter(|width| *width > 0)
}

/// WASI gives a module no working directory: the host names it in `PWD`
/// (a folder it preopened), as a shell does, and relative paths resolve
/// against it from here on. Elsewhere the process has its own.
fn adopt_working_directory() {
    #[cfg(target_os = "wasi")]
    if let Some(pwd) = std::env::var_os("PWD").filter(|pwd| !pwd.is_empty()) {
        let _ignored = std::env::set_current_dir(pwd);
    }
}

/// Frees `value`, unless the process ends when this run returns ([`exit`]):
/// freeing a large document tree (a workspace's index, `info catalog`'s
/// document) takes longer than building it, and the exit reclaims it at no
/// cost. In any other process it is dropped here, so nothing leaks.
pub(crate) fn release<T>(value: T) {
    release_when(value, PROCESS_ENDS.load(Ordering::Relaxed));
}

fn release_when<T>(value: T, process_ends: bool) {
    if process_ends {
        std::mem::forget(value);
    } else {
        drop(value);
    }
}

/// `opentide` in this process: the process's environment and streams.
pub fn main(argv: &[String], version: &str) -> i32 {
    use std::io::IsTerminal;
    // `opentide --version` alone answers before anything else: no
    // environment, working directory, workspace search or command tree, as
    // it checks nothing (#1072; `opentide doctor` does).
    if let Some(line) = version_only(argv, version) {
        let mut out = std::io::stdout().lock();
        return match out.write_all(line.as_bytes()).and_then(|()| out.flush()) {
            Ok(()) => 0,
            // A reader that went away reads no report either (as `run`).
            Err(error) if error.kind() == std::io::ErrorKind::BrokenPipe => 1,
            Err(error) => {
                let _ignored = writeln!(
                    std::io::stderr(),
                    "error: the version could not be written: {error}"
                );
                1
            }
        };
    }
    adopt_working_directory();
    let env = Env::from_process();
    let cwd = std::env::current_dir().ok();
    // A Tab press (`_OPENTIDE_COMPLETE`): its candidates, before anything
    // else can write to stdout.
    if let Some(code) = crate::commands::completion::answer(argv, &env, cwd.as_deref()) {
        return code;
    }
    install_panic_hook();
    let interrupt = Interrupt::default();
    install_interrupt_handler(interrupt.clone());
    let stderr_sink: Sink = std::sync::Arc::new(std::sync::Mutex::new(std::io::stderr()));
    let host = Host {
        version: version.to_owned(),
        stdout_tty: std::io::stdout().is_terminal(),
        stderr_tty: std::io::stderr().is_terminal(),
        log_sink: stderr_sink,
        cwd,
        width: terminal_width(),
        interrupt,
    };
    // The renderers decide whether to style (`App::console`); the console
    // streams only make a Windows console read what they write.
    let mut out = anstream::AutoStream::always(std::io::stdout()).lock();
    let mut err = anstream::AutoStream::always(std::io::stderr());
    run(argv, &env, &host, &mut out, &mut err)
}

/// What `opentide --version` (or `-V`) prints when it is the only argument:
/// the line `dispatch` prints for it in any mode.
fn version_only(argv: &[String], version: &str) -> Option<String> {
    match argv {
        [flag] if flag == "--version" || flag == "-V" => {
            Some(format!("{} {version}\n", catalog::PROGRAM))
        }
        _ => None,
    }
}

/// A command path of the tree that no handler answers: a bug in opentide
/// (`internal`, exit 1). Every path the tree has is answered.
fn unhandled(path: &str) -> Outcome {
    let message = format!("opentide {path} has no implementation: this is a bug in opentide");
    Outcome::failed(
        path,
        ExitCode::Failure,
        Failure::new(code::INTERNAL, message),
    )
}

/// The phase words followed by the subcommand names clap took after them
/// (`generate schemas extract elastic` gives `schemas extract elastic`),
/// the words the phase check always saw.
fn phases_and_subcommands(phases: &[String], matches: &clap::ArgMatches) -> Vec<String> {
    let mut words = phases.to_vec();
    let mut level = matches.subcommand_matches("generate");
    while let Some((name, next)) = level.and_then(clap::ArgMatches::subcommand) {
        words.push(name.to_owned());
        level = Some(next);
    }
    words
}

#[cfg(test)]
mod tests;
