//! The commands that hold the terminal or serve a protocol on stdio: the
//! terminal UI and where the stdio servers run.

use super::{Run, ServerPlaces};
use std::io::Write;

impl Run<'_> {
    /// Where the stdio servers (`mcp start`, `serve`) run: the working
    /// directory and the global options, as the server reads them.
    pub(super) fn server_places(&self) -> ServerPlaces {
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
