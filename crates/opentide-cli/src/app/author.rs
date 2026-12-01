//! The authoring commands of one run: `info`, `lint`, `query`, `new` and
//! `generate`, from their parsed arguments to the command's report.

use super::{Run, phases_and_subcommands};
use crate::commands::result::ExitCode;
use crate::envelope::{Failure, code};
use crate::mode::Mode;
use clap::parser::ValueSource;

impl Run<'_> {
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
        let stdin = || {
            let mut bytes = Vec::new();
            std::io::Read::read_to_end(&mut std::io::stdin(), &mut bytes)?;
            Ok(String::from_utf8_lossy(&bytes).into_owned())
        };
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
