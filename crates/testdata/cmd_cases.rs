//! The command-line cases of `opentide-cli`, `opentide-lsp` and xtask: each
//! case in a crate's `tests/cmd/` runs a built binary and compares its output
//! and exit status with what the case file holds. One file, which each
//! crate's `tests/cli.rs` includes (`#[path]`), on snapbox. The case files
//! keep trycmd's format, the part of it the cases use (anything else is an
//! error); trycmd itself went with #1513 (it brought the unmaintained
//! `humantime`).
//!
//! - `<case>.trycmd`: Markdown. A fenced block with no info string, or with
//!   `console` or `trycmd` (and no `ignore`), is a session: `$ ` starts a
//!   command (`> ` continues it), an optional `? <exit code>` line follows
//!   (none: 0), then the expected output, stdout and stderr together, up to
//!   the next `$ ` or the closing fence (its last newline is layout).
//!   `<case>.in/` is the working directory, else the crate's directory.
//! - `<case>.toml`: one command, from these keys only: `bin.name`, `args`,
//!   `env.inherit` (default true), `status.code` (default 0), `stdout` and
//!   `stderr` (a stream without its key is not compared), `fs.cwd` (relative
//!   to the case file; default the crate's directory) and `fs.sandbox` (run in
//!   a fresh copy of `fs.cwd`, so nothing the command writes lands in the
//!   checkout).
//!
//! Output is compared with snapbox's filters: `[..]` matches part of a line,
//! `...` alone on a line any number of lines, `[EXE]` the executable suffix;
//! line endings and `\` path separators are normalised.
//!
//! `SNAPSHOTS=overwrite cargo test -p <crate> --test cli` writes each failing
//! case's actual output and exit code into its file (a line that still
//! matches keeps its `[..]`). Read the diff before committing it.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::ops::Range;
use std::path::{Path, PathBuf};

use snapbox::{Data, IntoData as _};

/// The binaries the cases name.
#[derive(Default)]
pub(crate) struct Cases {
    bins: BTreeMap<String, PathBuf>,
}

impl Cases {
    /// `name`, in a case, runs the binary at `path`.
    pub(crate) fn bin(mut self, name: &str, path: &str) -> Self {
        self.bins.insert(name.to_owned(), PathBuf::from(path));
        self
    }

    /// Runs every `*.trycmd` and `*.toml` case in `dir` (relative to the
    /// crate), each on a thread of its own, and panics with every failure.
    pub(crate) fn run(&self, dir: &str) {
        let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let overwrite = std::env::var_os("SNAPSHOTS").is_some_and(|v| v == "overwrite");
        let mut paths: Vec<PathBuf> = std::fs::read_dir(crate_dir.join(dir))
            .unwrap_or_else(|err| panic!("{dir}: {err}"))
            .filter_map(|entry| entry.ok().map(|entry| entry.path()))
            .filter(|path| path.is_file() && (is_ext(path, "trycmd") || is_ext(path, "toml")))
            .collect();
        paths.sort();
        assert!(!paths.is_empty(), "no *.trycmd or *.toml case in {dir}");
        let failures: Vec<String> = std::thread::scope(|scope| {
            let runs: Vec<_> = paths
                .iter()
                .map(|path| {
                    scope.spawn(move || {
                        let name = path.strip_prefix(crate_dir).unwrap_or(path).display();
                        self.run_case(path, crate_dir, overwrite)
                            .err()
                            .map(|err| format!("--- {name}\n{err}"))
                    })
                })
                .collect();
            runs.into_iter()
                .filter_map(|run| {
                    run.join()
                        .unwrap_or_else(|_| Some("a case panicked".into()))
                })
                .collect()
        });
        assert!(
            failures.is_empty(),
            "{}\n{} of {} case files failed (SNAPSHOTS=overwrite rewrites them)",
            failures.join("\n"),
            failures.len(),
            paths.len(),
        );
    }

    /// One case file: every step run, every mismatch reported (or written).
    fn run_case(&self, path: &Path, crate_dir: &Path, overwrite: bool) -> Result<(), String> {
        let toml = is_ext(path, "toml");
        // What trycmd also read beside a case, and no case here uses.
        for ext in ["out", "in", "stdin", "stdout", "stderr"] {
            let sibling = path.with_extension(ext);
            if sibling.exists() && (toml || ext == "out") {
                return Err(format!("{} is not supported", sibling.display()));
            }
        }
        let raw = std::fs::read_to_string(path).map_err(|err| err.to_string())?;
        let text = snapbox::filter::normalize_lines(&raw);
        let case = if toml {
            Case::from_toml(&raw, path)?
        } else {
            Case::from_trycmd(&text, path)?
        };
        let cwd = snapbox::dir::resolve_dir(case.cwd.unwrap_or_else(|| crate_dir.to_owned()))
            .map_err(|err| format!("the working directory: {err}"))?;
        // A copy of the working directory, removed when the case ends.
        let sandbox = if case.sandbox {
            Some(
                snapbox::dir::DirRoot::mutable_temp()
                    .and_then(|root| root.with_template(cwd.as_path()))
                    .map_err(|err| format!("the sandbox: {err}"))?,
            )
        } else {
            None
        };
        let cwd = sandbox
            .as_ref()
            .and_then(|root| root.path())
            .map_or(cwd, Path::to_owned);
        let mut report = String::new();
        let mut outcomes = Vec::new();
        for step in &case.steps {
            let outcome = self.run_step(step, &cwd)?;
            if !outcome.mismatches.is_empty() {
                let _ = writeln!(report, "$ {} (line {}):", step.command(), step.line);
                for mismatch in &outcome.mismatches {
                    let _ = writeln!(report, "{mismatch}");
                }
            }
            outcomes.push(outcome);
        }
        if let Some(sandbox) = sandbox {
            sandbox
                .close()
                .map_err(|err| format!("the sandbox: {err}"))?;
        }
        if report.is_empty() {
            Ok(())
        } else if overwrite {
            let rewritten = if toml {
                overwrite_toml(&raw, &outcomes[0])?
            } else {
                overwrite_trycmd(&text, &case.steps, &outcomes)
            };
            std::fs::write(path, rewritten).map_err(|err| err.to_string())
        } else {
            Err(report)
        }
    }

    fn run_step(&self, step: &Step, cwd: &Path) -> Result<Outcome, String> {
        let bin = self
            .bins
            .get(&step.bin)
            .ok_or_else(|| format!("line {}: unknown binary `{}`", step.line, step.bin))?;
        let mut command = snapbox::cmd::Command::new(bin)
            .args(&step.args)
            .current_dir(cwd);
        if !step.inherit_env {
            command = command.env_clear();
        }
        if step.merged {
            command = command.stderr_to_stdout();
        }
        let output = command
            .output()
            .map_err(|err| format!("$ {}: {err}", step.command()))?;
        let code = output.status.code();
        let mut outcome = Outcome {
            code,
            code_differs: code != Some(step.code),
            stdout: None,
            stderr: None,
            mismatches: Vec::new(),
        };
        if outcome.code_differs {
            let got = code.map_or_else(|| "none (a signal)".to_owned(), |c| c.to_string());
            outcome
                .mismatches
                .push(format!("exit code: expected {}, got {got}", step.code));
        }
        for (name, expected, actual, slot) in [
            ("stdout", &step.stdout, output.stdout, &mut outcome.stdout),
            ("stderr", &step.stderr, output.stderr, &mut outcome.stderr),
        ] {
            let Some(expected) = expected else { continue };
            // snapbox's filters, as trycmd applied them.
            let (actual, expected) =
                snapbox::Assert::new().normalize(actual.into_data(), Data::text(expected));
            if actual != expected {
                let mut diff = String::new();
                snapbox::report::write_diff(
                    &mut diff,
                    &expected,
                    &actual,
                    Some(&format!("expected {name}")),
                    Some(&format!("actual {name}")),
                    snapbox::report::Palette::plain(),
                )
                .map_err(|err| err.to_string())?;
                outcome.mismatches.push(diff);
                *slot = Some(actual.render().unwrap_or_default());
            }
        }
        Ok(outcome)
    }
}

fn is_ext(path: &Path, ext: &str) -> bool {
    path.extension().is_some_and(|e| e == ext)
}

/// A case file, read.
struct Case {
    steps: Vec<Step>,
    cwd: Option<PathBuf>,
    sandbox: bool,
}

/// One command, with what it should print and how it should exit.
struct Step {
    /// The line of the case file it starts on (1 for a `.toml` case).
    line: usize,
    bin: String,
    args: Vec<String>,
    inherit_env: bool,
    code: i32,
    /// stderr into stdout (a `.trycmd` case).
    merged: bool,
    stdout: Option<String>,
    stderr: Option<String>,
    /// In a `.trycmd` case, the indexes of its `? ` line and of its expected
    /// output's lines.
    code_line: Option<usize>,
    output_lines: Range<usize>,
}

impl Step {
    fn command(&self) -> String {
        std::iter::once(self.bin.as_str())
            .chain(self.args.iter().map(String::as_str))
            .collect::<Vec<_>>()
            .join(" ")
    }
}

/// How a step ran: its exit code, and each stream that did not match, as the
/// case would hold it.
struct Outcome {
    code: Option<i32>,
    code_differs: bool,
    stdout: Option<String>,
    stderr: Option<String>,
    mismatches: Vec<String>,
}

/// A `.toml` case's keys.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct OneShot {
    bin: Name,
    #[serde(default)]
    args: Vec<String>,
    #[serde(default)]
    env: Env,
    #[serde(default)]
    status: Code,
    stdout: Option<String>,
    stderr: Option<String>,
    #[serde(default)]
    fs: Fs,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Name {
    name: String,
}

#[derive(Default, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Env {
    inherit: Option<bool>,
}

#[derive(Default, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Code {
    code: i32,
}

#[derive(Default, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Fs {
    cwd: Option<PathBuf>,
    sandbox: Option<bool>,
}

impl Case {
    fn from_toml(text: &str, path: &Path) -> Result<Self, String> {
        let one: OneShot = toml::from_str(text).map_err(|err| err.to_string())?;
        if one.stdout.is_none() && one.stderr.is_none() {
            return Err("neither stdout nor stderr is compared".into());
        }
        let dir = path.parent().unwrap_or_else(|| Path::new("."));
        Ok(Self {
            steps: vec![Step {
                line: 1,
                bin: one.bin.name,
                args: one.args,
                inherit_env: one.env.inherit.unwrap_or(true),
                code: one.status.code,
                merged: false,
                stdout: one.stdout,
                stderr: one.stderr,
                code_line: None,
                output_lines: 0..0,
            }],
            cwd: one.fs.cwd.map(|cwd| dir.join(cwd)),
            sandbox: one.fs.sandbox.unwrap_or(false),
        })
    }

    /// `text`, with its line endings normalised.
    fn from_trycmd(text: &str, path: &Path) -> Result<Self, String> {
        let lines: Vec<&str> = text.split_inclusive('\n').collect();
        let mut steps = Vec::new();
        let mut at = 0;
        while at < lines.len() {
            let info = lines[at].trim_start_matches('`');
            let fence = "`".repeat(lines[at].len() - info.len());
            at += 1;
            if fence.len() < 3 {
                continue;
            }
            let mut info = info.trim().split(',');
            let lang = info.next().unwrap_or_default();
            let session = lang.is_empty()
                || (matches!(lang, "console" | "trycmd") && !info.any(|i| i == "ignore"));
            if !session {
                while at < lines.len() && !lines[at].starts_with(&fence) {
                    at += 1;
                }
                at += 1;
                continue;
            }
            // The block's steps, up to its closing fence.
            loop {
                let Some(&line) = lines.get(at) else {
                    return Err(format!("line {at}: the block is not closed"));
                };
                if line.starts_with(&fence) {
                    at += 1;
                    break;
                }
                let first = at + 1;
                let Some(command) = line.strip_prefix("$ ") else {
                    return Err(format!(
                        "line {first}: expected `$ `, got `{}`",
                        line.trim_end()
                    ));
                };
                let mut words = split_words(command, first)?;
                at += 1;
                while let Some(more) = lines.get(at).and_then(|line| line.strip_prefix("> ")) {
                    words.extend(split_words(more, at + 1)?);
                    at += 1;
                }
                let mut code = 0;
                let mut code_line = None;
                if let Some(raw) = lines.get(at).and_then(|line| line.strip_prefix("? ")) {
                    code = raw.trim().parse().map_err(|_| {
                        format!(
                            "line {}: expected an exit code, got `{}`",
                            at + 1,
                            raw.trim()
                        )
                    })?;
                    code_line = Some(at);
                    at += 1;
                }
                let start = at;
                while at < lines.len()
                    && !lines[at].starts_with("$ ")
                    && !lines[at].starts_with(&fence)
                {
                    at += 1;
                }
                let mut stdout = lines[start..at].concat();
                // The last newline is layout: a case can expect output without one.
                if stdout.ends_with('\n') {
                    stdout.pop();
                }
                let mut words = words.into_iter();
                let bin = words
                    .next()
                    .ok_or_else(|| format!("line {first}: no binary"))?;
                steps.push(Step {
                    line: first,
                    bin,
                    args: words.collect(),
                    inherit_env: true,
                    code,
                    merged: true,
                    stdout: Some(stdout),
                    stderr: None,
                    code_line,
                    output_lines: start..at,
                });
            }
        }
        let input = path.with_extension("in");
        Ok(Self {
            steps,
            cwd: input.is_dir().then_some(input),
            sandbox: false,
        })
    }
}

fn split_words(line: &str, number: usize) -> Result<Vec<String>, String> {
    shlex::split(line.trim()).ok_or_else(|| format!("line {number}: unbalanced quotes"))
}

/// `text` (line endings normalised) with each failing step's output and exit
/// code replaced by what it did.
fn overwrite_trycmd(text: &str, steps: &[Step], outcomes: &[Outcome]) -> String {
    let mut lines: Vec<String> = text.split_inclusive('\n').map(str::to_owned).collect();
    // Last step first, so an earlier step's line indexes stay valid; within a
    // step, its output (below its `? ` line) first.
    for (step, outcome) in steps.iter().zip(outcomes).rev() {
        if let Some(stdout) = &outcome.stdout {
            let written = format!("{stdout}\n")
                .split_inclusive('\n')
                .map(str::to_owned)
                .collect::<Vec<_>>();
            lines.splice(step.output_lines.clone(), written);
        }
        let Some(code) = outcome.code.filter(|_| outcome.code_differs) else {
            continue;
        };
        let new = format!("? {code}\n");
        match step.code_line {
            Some(at) if code == 0 => {
                lines.remove(at);
            }
            Some(at) => lines[at] = new,
            None => lines.insert(step.output_lines.start, new),
        }
    }
    lines.concat()
}

/// A `.toml` case with its mismatched streams and exit code replaced.
fn overwrite_toml(text: &str, outcome: &Outcome) -> Result<String, String> {
    let mut doc: toml_edit::DocumentMut = text.parse().map_err(|err| format!("{err}"))?;
    for (key, actual) in [("stdout", &outcome.stdout), ("stderr", &outcome.stderr)] {
        if let Some(actual) = actual {
            doc[key] = toml_edit::value(actual.as_str());
        }
    }
    if let Some(code) = outcome.code.filter(|_| outcome.code_differs) {
        if code == 0 {
            doc.remove("status");
        } else {
            let mut status = toml_edit::InlineTable::new();
            status.set_dotted(true);
            status.insert("code", i64::from(code).into());
            doc["status"] = toml_edit::value(status);
        }
    }
    Ok(doc.to_string())
}
