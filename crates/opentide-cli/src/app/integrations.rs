//! The commands for agents and integrations: `explain`, `commands`, and the
//! servers that run on stdio (`mcp start`, `serve`, `lsp start`).

use super::Run;
use crate::catalog;
use crate::commands::result::{ExitCode, Status};
use crate::envelope::{INTERRUPTED_EXIT_CODE, Outcome};
use crate::json::Object;
use crate::mode::Mode;
use crate::tree::{
    ExplainArgs, ExplainCommand, LspArgs, LspCommand, McpArgs, McpCommand, RootCommand,
};
use std::io::Write;
use std::path::PathBuf;

/// Where a stdio server runs, as its launch takes it.
struct ServerPlaces {
    cwd: Option<PathBuf>,
    repo: Option<String>,
    data: Option<String>,
    proxy: Option<String>,
    debug: bool,
}

impl Run<'_> {
    /// Runs `explain`, `commands`, `mcp start`, `serve` or `lsp start`; the
    /// exit code, `None` where `command` is none of them.
    pub(super) fn integration_command(
        &self,
        command: &RootCommand,
        out: &mut dyn Write,
        err: &mut dyn Write,
    ) -> std::io::Result<Option<i32>> {
        let code = match command {
            RootCommand::Explain(ExplainArgs {
                command: Some(ExplainCommand::Query(args)),
                ..
            }) => {
                let report = self.explain_query(args);
                self.emit_report(&report, out, err)?
            }
            RootCommand::Explain(args) => {
                let report = crate::commands::explain::run(args.code.as_deref(), &self.terminal());
                self.emit_report(&report, out, err)?
            }
            RootCommand::Commands(_) => self.emit_commands(out, err)?,
            RootCommand::Mcp(McpArgs {
                command: Some(McpCommand::Start(_)),
            }) => self.start_mcp()?,
            RootCommand::Serve(_) => self.start_serve()?,
            RootCommand::Lsp(LspArgs {
                command: Some(LspCommand::Start(_)),
            }) => {
                // The server blocks on stdin and polls no interrupt: Ctrl-C
                // ends it at once, with exit 130 (interrupted), as for every
                // other command.
                self.host.interrupt.stop_at_once();
                // stdout is the protocol's: nothing is emitted around the server.
                crate::commands::lsp::start_stdio(&self.host.version, err)?
            }
            _ => return Ok(None),
        };
        Ok(Some(code))
    }

    /// `opentide commands`: the catalogue of the command tree.
    fn emit_commands(&self, out: &mut dyn Write, err: &mut dyn Write) -> std::io::Result<i32> {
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
        self.emit(&outcome, &lines, out, err)
    }

    /// `opentide mcp start`, the MCP server on stdio.
    fn start_mcp(&self) -> std::io::Result<i32> {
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
        crate::mcp::serve(&launch, &self.host.version)
    }

    /// `opentide serve`, the JSON-RPC host on stdio.
    fn start_serve(&self) -> std::io::Result<i32> {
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
        crate::serve::serve(&launch, &self.host.version, &self.host.interrupt)
    }

    /// Where the stdio servers (`mcp start`, `serve`) run: the working
    /// directory and the global options, as the server reads them.
    fn server_places(&self) -> ServerPlaces {
        let resolved =
            |path: Option<&str>| path.map(|path| self.resolve(path).display().to_string());
        ServerPlaces {
            cwd: self.host.cwd.clone(),
            repo: resolved(self.globals.repo.as_deref()),
            data: resolved(self.globals.data.as_deref()),
            proxy: self.globals.proxy.clone(),
            debug: self.globals.debug || self.env.debug_requested(),
        }
    }
}
