//! Runs the command line in this process, through [`opentide_cli::run`]: no
//! terminal, no variable of the host's, git held to the scratch folders
//! (`isolate`), stdout and stderr captured. A test file that includes it
//! includes `common/isolate.rs` as `mod isolate` too.
//!
//! `common/snapshot.rs` and `common/tutorial.rs` have runners of their own,
//! which do more; a test of a signal, a terminal or the installed binary
//! starts a process instead.

#![allow(dead_code, reason = "each test binary uses part of the helpers")]
#![allow(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use opentide_cli::Host;
use opentide_cli::app::Interrupt;
use opentide_cli::env::Env;

use crate::isolate;

/// A stream in memory: a clone writes to the same bytes.
#[derive(Clone, Default)]
pub struct Buffer(Arc<Mutex<Vec<u8>>>);

impl Buffer {
    /// What was written so far.
    pub fn text(&self) -> String {
        String::from_utf8(self.0.lock().unwrap().clone()).unwrap()
    }
}

impl Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// A run's exit code, what it printed, and how long it took.
#[derive(Debug)]
pub struct Ran {
    pub code: i32,
    pub stdout: String,
    /// The log lines are in it, in the order they were written, as a person
    /// sees them ([`Cli::without_log`] leaves them out).
    pub stderr: String,
    pub took: Duration,
}

impl Ran {
    /// The one JSON document on stdout (`--json`).
    pub fn json(&self) -> serde_json::Value {
        serde_json::from_str(&self.stdout).unwrap_or_else(|error| {
            panic!(
                "{error}: not one JSON document:\n{}\n{}",
                self.stdout, self.stderr
            )
        })
    }
}

/// `opentide` in one working directory.
pub struct Cli {
    cwd: PathBuf,
    env: Vec<(String, String)>,
    interrupt: Interrupt,
    log: bool,
}

impl Cli {
    /// In `cwd`, with no variable but `isolate`'s.
    pub fn at(cwd: &Path) -> Self {
        Self {
            cwd: cwd.to_path_buf(),
            env: isolate::env().to_vec(),
            interrupt: Interrupt::default(),
            log: true,
        }
    }

    /// With the variable `name`; the last value given to a name counts.
    pub fn env(mut self, name: &str, value: impl Into<String>) -> Self {
        self.env.push((name.to_owned(), value.into()));
        self
    }

    /// [`Self::env`] for each of `vars`.
    pub fn envs<N: AsRef<str>, V: AsRef<str>>(self, vars: &[(N, V)]) -> Self {
        vars.iter().fold(self, |cli, (name, value)| {
            cli.env(name.as_ref(), value.as_ref())
        })
    }

    /// With `home`, made beside the working directory, as `HOME`: outside
    /// the workspace, so that no test finds in it what a run keeps there.
    pub fn home(self) -> Self {
        let home = self.cwd.with_file_name("home");
        std::fs::create_dir_all(&home).unwrap();
        self.env("HOME", home.display().to_string())
    }

    /// Ctrl-C for the run.
    pub fn interrupt(mut self, interrupt: &Interrupt) -> Self {
        self.interrupt = interrupt.clone();
        self
    }

    /// Without the log lines in [`Ran::stderr`].
    pub fn without_log(mut self) -> Self {
        self.log = false;
        self
    }

    /// `opentide <argv>`.
    pub fn run<S: AsRef<str>>(&self, argv: &[S]) -> Ran {
        let argv: Vec<String> = argv.iter().map(|arg| arg.as_ref().to_owned()).collect();
        let env = Env::from_pairs(self.env.iter().cloned());
        let (mut stdout, mut stderr) = (Buffer::default(), Buffer::default());
        let log = if self.log {
            stderr.clone()
        } else {
            Buffer::default()
        };
        let host = Host {
            version: "0.28.1".into(),
            stdout_tty: false,
            stderr_tty: false,
            log_sink: Arc::new(Mutex::new(log)),
            cwd: Some(self.cwd.clone()),
            width: None,
            interrupt: self.interrupt.clone(),
        };
        let started = Instant::now();
        let code = opentide_cli::run(&argv, &env, &host, &mut stdout, &mut stderr);
        Ran {
            code,
            stdout: stdout.text(),
            stderr: stderr.text(),
            took: started.elapsed(),
        }
    }
}
