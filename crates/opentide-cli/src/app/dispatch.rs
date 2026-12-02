//! From the parsed command line to the command: what a run answers without
//! a command, the usage errors found before one starts, and the hand-off to
//! the group the command belongs to (`author`, `ship`, `workspace`,
//! `integrations`: the root's help headings).

use super::{Run, command_path, command_words, unhandled};
use crate::catalog;
use crate::commands::result::ExitCode;
use crate::envelope::{Failure, NextAction, Outcome, USAGE_EXIT_CODE, code};
use crate::mode::Mode;
use crate::tree::{Cli, RootCommand};
use crate::usage;
use clap::FromArgMatches;
use std::io::Write;
use std::ops::ControlFlow;

/// The command line after clap parsed it.
pub(super) struct Line {
    /// What clap parsed, for the options whose source a command asks.
    pub(super) matches: clap::ArgMatches,
    /// The command path (`["generate", "docs"]`).
    pub(super) words: Vec<String>,
    command: Option<RootCommand>,
}

impl Run<'_> {
    /// Runs the command the line names; the exit code.
    pub(super) fn dispatch(
        &self,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        if let Some(code) = self.answer_without_a_command(out, err)? {
            return Ok(code);
        }
        let line = match self.parse_line(out, err)? {
            ControlFlow::Continue(line) => line,
            ControlFlow::Break(code) => return Ok(code),
        };
        if let Some(code) = self.refuse_unusable_options(&line.words, out, err)? {
            return Ok(code);
        }
        match &line.command {
            Some(command) => self.run_command(command, &line, out, err),
            None => self.emit(&unhandled(&line.words.join(" ")), &[], out, err),
        }
    }

    /// `--version`, `--show-completion` and `--install-completion`, the home
    /// screen and the help of a bare `opentide`: the exit code of the one that
    /// answered, `None` where a command is named.
    fn answer_without_a_command(
        &self,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<Option<i32>> {
        if self.globals.version {
            writeln!(out, "{} {}", catalog::PROGRAM, self.host.version)?;
            out.flush()?;
            return Ok(Some(0));
        }
        if self.globals.install_completion || self.globals.show_completion {
            return self
                .completion(self.globals.install_completion, out, err)
                .map(Some);
        }
        if self.args.is_empty() && self.mode == Mode::Human {
            // A person at a terminal: the home screen (D3), else the help.
            if let Some(screen) = self.home() {
                out.write_all(screen.as_bytes())?;
                out.flush()?;
                return Ok(Some(0));
            }
        }
        if self.args.is_empty() && !self.mode.is_machine() {
            return self.help(&[], 0, out).map(Some);
        }
        Ok(None)
    }

    /// Parses the command line with clap; where clap refuses it, the help or
    /// the usage error is printed and its exit code is the break.
    fn parse_line(
        &self,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<ControlFlow<i32, Line>> {
        let typed_line =
            std::iter::once(catalog::PROGRAM.to_owned()).chain(self.args.iter().cloned());
        let matches = match self.root.clone().try_get_matches_from(typed_line) {
            Ok(matches) => matches,
            Err(error) => {
                let path = command_words(&self.root, &self.args);
                match error.kind() {
                    clap::error::ErrorKind::DisplayHelp => {
                        return self.help(&path, 0, out).map(ControlFlow::Break);
                    }
                    // `opentide mcp`: a person gets the group's help, exit 2;
                    // json and agent mode get the usage error below.
                    clap::error::ErrorKind::DisplayHelpOnMissingArgumentOrSubcommand
                        if matches!(self.mode, Mode::Human | Mode::Plain) =>
                    {
                        return self
                            .help(&path, USAGE_EXIT_CODE, out)
                            .map(ControlFlow::Break);
                    }
                    _ => {}
                }
                let problem = usage::describe(&self.root, &self.args, error);
                return self.emit_usage(problem, out, err).map(ControlFlow::Break);
            }
        };
        let words = command_path(&matches);
        let typed = match Cli::from_arg_matches(&matches) {
            Ok(cli) => cli,
            // The tree and its derive disagree: a bug, reported as one.
            Err(error) => return Err(std::io::Error::other(error.to_string())),
        };
        Ok(ControlFlow::Continue(Line {
            matches,
            words,
            command: typed.command,
        }))
    }

    /// The usage errors found before the command starts: a folder an option
    /// or a variable names that is not one, and `--quiet` with `--verbose`.
    /// The exit code of the refusal, `None` where the options are usable.
    fn refuse_unusable_options(
        &self,
        words: &[String],
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<Option<i32>> {
        let missing = self
            .folders_named(words.first().map(String::as_str))
            .into_iter()
            .find(|(_, folder)| !self.resolve(folder).is_dir());
        if let Some((named, folder)) = missing {
            return self.refuse_folder(named, &folder, out, err).map(Some);
        }
        if self.globals.quiet && self.globals.verbose {
            let mut failure = Failure::new(
                code::USAGE_ERROR,
                "--quiet and --verbose cannot be used together",
            );
            failure.argument = Some("--verbose".into());
            let outcome = Outcome::failed("", ExitCode::Usage, failure);
            return self.emit(&outcome, &[], out, err).map(Some);
        }
        Ok(None)
    }

    /// The folders the run is told to read, each with the option or variable
    /// that names it.
    ///
    /// `OPENTIDE_REPO_ROOT` and `OPENTIDE_TIDE_WORKSPACE` are held to the
    /// same test (A10): a typo in a CI variable would otherwise read as
    /// an empty catalogue that passes. Each one set must name a folder,
    /// as the MCP server requires. The servers a host starts (`mcp`,
    /// `lsp`, `serve`) answer for it per request instead: MCP's catalogue
    /// tools refuse with `workspace_not_found`; `doctor` reports it as its
    /// failed `workspace` check, which exists to diagnose it. An empty
    /// value names no folder. A typed `--repo` replaces both.
    fn folders_named(&self, first: Option<&str>) -> Vec<(&'static str, String)> {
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
        named
    }

    /// The usage error for `folder`, which `named` (an option or a variable)
    /// gives and which is not a directory.
    fn refuse_folder(
        &self,
        named: &'static str,
        repo: &str,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        let problem = if self.resolve(repo).exists() {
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
        self.emit(&outcome, &[], out, err)
    }

    /// Hands the command to its group, by the root's help headings.
    fn run_command(
        &self,
        command: &RootCommand,
        line: &Line,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<i32> {
        if let Some(code) = self.author_command(command, line, out, err)? {
            return Ok(code);
        }
        if let Some(code) = self.ship_command(command, line, out, err)? {
            return Ok(code);
        }
        if let Some(code) = self.workspace_command(command, line, out, err)? {
            return Ok(code);
        }
        if let Some(code) = self.integration_command(command, out, err)? {
            return Ok(code);
        }
        // Every command has a typed arm: a tree and a dispatch that
        // disagree are a bug, reported as one.
        self.emit(&unhandled(&line.words.join(" ")), &[], out, err)
    }
}
