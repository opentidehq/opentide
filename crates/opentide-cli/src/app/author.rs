//! The authoring commands of one run: `info`, `lint`, `query`, `new` and
//! `generate`, from their parsed arguments to the command's report.

use super::dispatch::Line;
use super::{Run, phases_and_subcommands, release};
use crate::commands::result::ExitCode;
use crate::envelope::{Failure, code};
use crate::mode::Mode;
use crate::tree::{NewArgs, RootCommand, RulesArgs, RulesCommand, ValidateArgs, ValidateCommand};
use clap::parser::ValueSource;
use std::io::Write;

impl Run<'_> {
    /// Runs `validate`, `query`, `lint`, `info`, `new`, `generate` or
    /// `rules unreviewed`; the exit code, `None` where `command` is none of
    /// them.
    pub(super) fn author_command(
        &self,
        command: &RootCommand,
        line: &Line,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<Option<i32>> {
        let report = match command {
            RootCommand::Info(args) => {
                let report = self.info(args);
                let code = self.emit_report(&report, out, err);
                // `info catalog`'s document is large (see `release`).
                release(report);
                return code.map(Some);
            }
            RootCommand::Validate(args) if args.command.is_none() => {
                return self.run_validate(args, out, err).map(Some);
            }
            RootCommand::Lint(args) => self.lint(args),
            RootCommand::New(NewArgs {
                command: Some(command),
            }) => self.new_object(command),
            RootCommand::Query(args) => self.query(args),
            RootCommand::Generate(args) => self.generate(args, &line.matches),
            RootCommand::Validate(
                validate @ ValidateArgs {
                    command: Some(ValidateCommand::Query(query)),
                    ..
                },
            ) => self.validate_query(validate, query),
            RootCommand::Rules(RulesArgs {
                command: Some(RulesCommand::Unreviewed(args)),
            }) => crate::commands::rules::run(
                &args.older_than,
                self.globals.repo.as_deref(),
                self.env,
                &self.cwd,
                jiff::Timestamp::now(),
                self.mode != Mode::Json,
            ),
            _ => return Ok(None),
        };
        self.emit_report(&report, out, err).map(Some)
    }

    /// `opentide info`, from its parsed arguments.
    pub(super) fn info(&self, args: &crate::tree::InfoArgs) -> crate::commands::Report {
        let parsed = crate::commands::info::Args::from(args);
        crate::commands::info::run(
            &parsed,
            &crate::commands::info::Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                version: &self.host.version,
                text: self.mode != Mode::Json,
            },
        )
    }

    /// `opentide lint`, from its parsed arguments.
    pub(super) fn lint(&self, args: &crate::tree::LintArgs) -> crate::commands::Report {
        let parsed = crate::commands::lint::Args::from(args);
        let terminal = self.terminal();
        crate::commands::lint::run(
            &parsed,
            &crate::commands::lint::Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                version: &self.host.version,
                terminal: &terminal,
            },
        )
    }

    /// `opentide query`, from its parsed arguments (UC-4.2c).
    pub(super) fn query(&self, args: &crate::tree::QueryArgs) -> crate::commands::Report {
        use crate::commands::query::{Args, Context, run};
        let parsed = Args::from(args);
        let terminal = self.terminal();
        let interrupt = &self.host.interrupt;
        let interrupted = || interrupt.requested();
        // Read as `--query-file` is: bytes, decoded leniently; only a failed
        // read is an error (#1936).
        let stdin = || read_bounded_text(std::io::stdin(), opentide_core::text_bound::TEXT_LIMIT);
        run(
            &parsed,
            &Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                proxy: self.globals.proxy.as_deref(),
                terminal: &terminal,
                interrupted: &interrupted,
                stdin: &stdin,
                now: jiff::Timestamp::now(),
                log: &self.host.log_sink,
            },
        )
    }

    /// `opentide explain query`, from its parsed arguments.
    pub(super) fn explain_query(
        &self,
        args: &crate::tree::ExplainQueryArgs,
    ) -> crate::commands::Report {
        use crate::commands::explain_query::{Args, Context, run};
        let terminal = self.terminal();
        let stdin = || read_bounded_text(std::io::stdin(), opentide_core::text_bound::TEXT_LIMIT);
        run(
            &Args::from(args),
            &Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                terminal: &terminal,
                stdin: &stdin,
            },
        )
    }

    /// `opentide new <family>`, from its parsed arguments.
    pub(super) fn new_object(&self, command: &crate::tree::NewCommand) -> crate::commands::Report {
        use crate::commands::new::{Context, NewArgs, run, stdin_is_terminal};
        let parsed = NewArgs::from(command);
        let can_prompt = self.mode == Mode::Human && stdin_is_terminal();
        // The questions are the setup wizards': drawn on stderr.
        let prompter = std::cell::RefCell::new(crate::commands::setup::wizard::Inquire::new(
            self.terminal().stderr.colour,
        ));
        run(
            &parsed,
            &Context {
                repo: self.globals.repo.as_deref(),
                env: self.env,
                cwd: &self.cwd,
                version: &self.host.version,
                can_prompt,
                prompter: Some(&prompter),
                interrupt: Some(&self.host.interrupt),
            },
        )
    }

    /// `opentide generate`: the bare pipeline, the phases named as words, or
    /// one of its subcommands. `matches` is only asked where an option came
    /// from.
    pub(super) fn generate(
        &self,
        args: &crate::tree::GenerateArgs,
        matches: &clap::ArgMatches,
    ) -> crate::commands::Report {
        use crate::commands::{extract, generate};
        use crate::tree::{
            GenerateCommand as Command, GenerateExtractCommand as Extract,
            GenerateInflightCommand as Inflight,
        };
        let cx = generate::Context {
            repo: self.globals.repo.as_deref(),
            env: self.env,
            cwd: &self.cwd,
            proxy: self.globals.proxy.as_deref(),
            version: &self.host.version,
        };
        let extract_cx = extract::Context {
            repo: self.globals.repo.as_deref(),
            env: self.env,
            cwd: &self.cwd,
            proxy: self.globals.proxy.as_deref(),
        };
        if !args.phases.is_empty() && args.command.is_some() {
            // A phase word before a subcommand name (`generate schemas
            // extract`): clap parsed the subcommand, but the words were
            // always phases, so the unknown one is refused as it was.
            let words = phases_and_subcommands(&args.phases, matches);
            return generate::phases(&words, &cx, &self.host.version);
        }
        match &args.command {
            None => generate::phases(&args.phases, &cx, &self.host.version),
            Some(Command::Exports(exports)) => generate::exports(exports.into(), &cx),
            Some(Command::Explorer(explorer)) => {
                let typed = matches
                    .subcommand_matches("generate")
                    .and_then(|generate| generate.subcommand_matches("explorer"))
                    .is_some_and(|explorer| {
                        explorer.value_source("visibility_tlp") == Some(ValueSource::CommandLine)
                    });
                generate::explorer(&generate::ExplorerOptions::new(explorer, typed), &cx)
            }
            Some(Command::Docs(docs)) => generate::docs(&docs.into(), &cx),
            Some(Command::Extract(extraction)) => match &extraction.command {
                Some(Extract::Elastic(elastic)) => extract::elastic(
                    &extract_cx,
                    &elastic.space,
                    elastic.include_prebuilt.or(false),
                ),
                Some(Extract::Sentinel(_)) => extract::sentinel(&extract_cx),
                Some(Extract::Defender(_)) => extract::defender(&extract_cx),
                // `generate extract` needs a subcommand: clap refused it.
                None => crate::commands::Report::failed(
                    "generate extract",
                    ExitCode::Failure,
                    Failure::new(
                        code::INTERNAL,
                        "opentide generate extract has no implementation: this is a bug in opentide",
                    ),
                ),
            },
            Some(Command::Inflight(inflight)) => match inflight.command {
                None => generate::inflight_shards(&cx),
                Some(Inflight::Prune(_)) => generate::inflight_prune(&cx),
            },
        }
    }
}

/// The text `reader` holds, read as `--query-file` is (bytes, decoded
/// leniently), refused when it is `limit` bytes or more (#2713). One byte past
/// `limit` is read, so a longer stream is refused, never cut short, and an
/// endless one ends. The server passes the text bound; a test passes less.
fn read_bounded_text(reader: impl std::io::Read, limit: u64) -> std::io::Result<String> {
    use std::io::Read;
    let mut bytes = Vec::new();
    reader
        .take(limit.saturating_add(1))
        .read_to_end(&mut bytes)?;
    let len = bytes.len() as u64;
    opentide_workspace::check_file_len(len)?;
    if len >= limit {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            opentide_core::text_bound::TextTooLarge { len },
        ));
    }
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

#[cfg(test)]
mod stdin_bound_tests {
    use super::read_bounded_text;

    #[test]
    fn a_stream_at_the_limit_is_refused_and_below_it_is_read() {
        assert_eq!(read_bounded_text(&b"1234567"[..], 8).unwrap(), "1234567");
        let error = read_bounded_text(&b"12345678"[..], 8).unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidData);
        assert!(error.to_string().contains("too large"), "{error}");
    }

    #[test]
    fn an_endless_stream_ends_at_the_limit() {
        let error = read_bounded_text(std::io::repeat(b'a'), 8).unwrap_err();
        assert!(error.to_string().contains("too large"), "{error}");
    }
}
