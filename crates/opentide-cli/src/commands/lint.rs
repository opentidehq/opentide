//! `opentide lint`: `opentide-workspace`'s lint,
//! its queries check on the query engines
//! ([`crate::queries::EngineLintQueries`]), `--changed` from the git diff
//! `deploy` reads (`opentide_compile::git`), `--format`/`--output` reports
//! and the CI sinks.

use std::path::{Path, PathBuf};

use opentide_workspace::lint::plan::{Part, Plan, Planned};
use opentide_workspace::lint::{
    AllowedFinding, Changed, LintCheck, LintOptions, NO_COMMITS_ADVICE, Skipped,
};
use opentide_workspace::{FileSystem as _, OsFs};

use super::findings::{self, diagnostic};
use super::result::{ExitCode, Status};
use super::{Block, Report, Terminal, placement};
use crate::env::Env;
use crate::envelope::{Failure, NextAction};
use crate::json::{Json, Object};
use crate::queries::EngineLintQueries;
use crate::render::diagnostic::{Diagnostic, SourceFiles};
use crate::render::outcome::OutcomeKind;
use crate::render::report::{ReportFormat, check_report_options};

/// The command's name in the envelope.
pub const COMMAND: &str = "lint";

/// `lint`'s options.
#[derive(Clone, Debug, Default)]
pub struct Args {
    /// `--fix`.
    pub fix: bool,
    /// `--strict`.
    pub strict: bool,
    /// `--check`, repeatable.
    pub checks: Vec<LintCheck>,
    /// `--changed`.
    pub changed: bool,
    /// `--file`, repeatable.
    pub files: Vec<String>,
    /// `--plan`.
    pub plan: Option<String>,
    /// `--format`.
    pub format: ReportFormat,
    /// `--output`.
    pub output: Option<PathBuf>,
}

impl From<&crate::tree::LintArgs> for Args {
    fn from(args: &crate::tree::LintArgs) -> Self {
        Self {
            fix: args.fix,
            strict: args.strict,
            checks: args.check.iter().copied().map(LintCheck::from).collect(),
            changed: args.changed,
            files: args.file.clone(),
            plan: args.plan.clone(),
            format: args.report_format.into(),
            output: args.output.clone(),
        }
    }
}

/// What a run reads besides its options.
#[derive(Clone, Copy, Debug)]
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// opentide's version, for a SARIF driver.
    pub version: &'a str,
    /// The streams.
    pub terminal: &'a Terminal,
}

/// The object files the run changed: the diff
/// `deploy` reads, every file under the workspace and its object folders
/// rather than the rules folder's alone.
fn changed_files(root: &Path, cwd: &Path, env: &Env, objects: &[PathBuf]) -> Changed {
    let lookup = |name: &str| env.get(name).map(str::to_owned);
    let workspace = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let Some(worktree) = opentide_compile::git::worktree(&workspace, &env.os_lookup()) else {
        return Changed::Failed {
            message: format!(
                "--changed needs a git checkout; no .git was found from {}",
                workspace.display()
            ),
            exit_code: 1,
        };
    };
    let source = opentide_compile::git::diff_source(&lookup);
    match opentide_compile::git::changed_paths_noted(&workspace, cwd, &lookup, source) {
        Ok((paths, note)) => {
            let mut files: Vec<PathBuf> = paths
                .iter()
                .map(|entry| worktree.join(entry))
                // `paths.toml` may put an object folder outside the workspace.
                .filter(|path| {
                    path.starts_with(&workspace)
                        || objects.iter().any(|folder| path.starts_with(folder))
                })
                .collect();
            files.sort();
            files.dedup();
            let warning = if files.is_empty() {
                opentide_compile::git::no_commits_warning(&workspace, &lookup, NO_COMMITS_ADVICE)
            } else {
                None
            }
            .or(note)
            .or_else(|| {
                opentide_compile::git::uncommitted_warning(
                    &workspace, &lookup, objects, false, &files,
                )
            });
            Changed::Files { files, warning }
        }
        Err(error) => Changed::Failed {
            message: error.message(),
            exit_code: error.exit_code(),
        },
    }
}

/// Runs the lint of `ws` with `args`' options.
// unproved(pending #5360)
fn run_lint(
    args: &Args,
    cx: &Context<'_>,
    ws: &opentide_workspace::Workspace,
) -> opentide_workspace::lint::LintReport {
    let root = ws.root().to_path_buf();
    let changed = (args.changed && args.files.is_empty()).then(|| {
        changed_files(
            &OsFs.resolve(&root),
            cx.cwd,
            cx.env,
            &super::object_folders(ws),
        )
    });
    let wants_queries = args.checks.is_empty() || args.checks.contains(&LintCheck::Queries);
    let queries = wants_queries.then(|| EngineLintQueries::install(&OsFs, &root));
    // A query file (`.datadog`, #3416) is the queries check's alone.
    let (query_files, files): (Vec<String>, Vec<String>) = args
        .files
        .iter()
        .cloned()
        .partition(|target| super::validate_query::is_query_file(target));
    let routes = opentide_compile::lint::Routes::new(&ws.configuration().resolved);
    let options = LintOptions {
        checks: args.checks.clone(),
        reach: Some(&routes),
        fix: args.fix,
        strict: args.strict,
        files,
        query_files,
        changed: if args.changed && !args.files.is_empty() {
            // lint refuses `--changed` with `--file` itself.
            Some(Changed::Files {
                files: Vec::new(),
                warning: None,
            })
        } else {
            changed
        },
        cwd: cx.cwd.to_path_buf(),
        query_check: queries
            .as_ref()
            .map(|check| check as &dyn opentide_workspace::lint::LintQueryCheck),
        selected: None,
    };
    ws.lint_just_opened(Some(&OsFs), &options)
}

/// The envelope a lint run reports, before any rendering.
// unproved(no-decision): the fields of the lint's report, copied into the envelope's
fn base_report(lint: &opentide_workspace::lint::LintReport) -> Report {
    // `payload()`'s order, with each finding's keys in its own order.
    let data: Object = lint
        .payload()
        .into_iter()
        .map(|(key, value)| {
            let value = match key {
                "findings" => super::json(&lint.findings),
                "allowed" => super::json(&lint.allowed),
                _ => super::json(&value),
            };
            (key.to_owned(), value)
        })
        .collect();
    let mut report = Report::completed(COMMAND, data);
    report.outcome.status = Status::from_text(lint.status.as_str());
    report.outcome.message.clone_from(&lint.message);
    report.outcome.exit_code = ExitCode::of_service(lint.exit_code);
    if lint.exit_code != 0 {
        report.outcome.failure = Some(Failure::new(
            lint.failure_code.unwrap_or(super::COMMAND_FAILED),
            lint.message.clone(),
        ));
    }
    if let Some(summary) = &lint.summary {
        report.outcome.summary = match super::json(summary) {
            Json::Object(members) => members.into_iter().collect(),
            _ => Object::new(),
        };
    }
    report.outcome.next_actions = lint
        .next_actions
        .iter()
        .map(|action| NextAction::new(action.command.clone(), action.reason.clone()))
        .collect();
    report.warnings.clone_from(&lint.warnings);
    report.outcome_line.clone_from(&lint.outcome);
    if lint.outcome_ok {
        report.outcome_kind = Some(OutcomeKind::Ok);
    }
    report
}

/// `opentide lint --plan`: each lint on the object in `file`, its level and the
/// setting it came from.
// unproved(pending #5360)
fn plan(file: &str, cx: &Context<'_>, ws: &opentide_workspace::Workspace) -> Report {
    let resolved = &ws.configuration().resolved;
    let config = match resolved.lint_config() {
        Ok(config) => config,
        Err(error) => {
            let failure = Failure::new(error.code, error.message);
            return Report::failed(COMMAND, ExitCode::Usage, failure);
        }
    };
    let routes = opentide_compile::lint::Routes::new(resolved);
    let Some(plan) = ws.lint_plan(&config, &cx.cwd.join(file), Some(&routes)) else {
        return Report::error(
            COMMAND,
            format!("{file} is no object file of the workspace"),
        );
    };
    let Json::Object(data) = super::json(&plan) else {
        return Report::error(COMMAND, format!("{file} has no plan"));
    };
    let mut report = Report::completed(COMMAND, data);
    report.warnings.clone_from(&config.warnings);
    report.outcome.message = format!("The level of each lint on {}", plan.path);
    if cx.terminal.text() {
        let parts: Vec<String> = plan
            .blocks
            .iter()
            .map(|part| part_text(&plan, part))
            .collect();
        report.body.push(Block::Raw(parts.join("\n")));
    }
    report
}

/// What a run could not judge, a line each (`--verbose`).
// unproved(no-promise): the wording of a line for a person
fn skipped_text(skipped: &[Skipped]) -> String {
    let mut text = String::new();
    for entry in skipped {
        let codes = entry.codes.join(", ");
        let what = match entry.platform {
            Some(platform) => format!("{codes} on {platform}"),
            None if entry.name.is_empty() => codes,
            None => format!("override {} ({codes})", entry.name),
        };
        text.push_str(&format!("skipped: {what}: {}\n", entry.reason));
    }
    text
}

/// What the comments allow, a line each (`--verbose`).
// unproved(no-promise): the wording of a line for each entry
fn allowed_text(allowed: &[AllowedFinding]) -> String {
    let mut text = String::new();
    for entry in allowed {
        text.push_str(&format!(
            "allowed: {} at {}:{}: {}\n",
            entry.finding.code(),
            entry.finding.path(),
            entry.comment_line,
            entry.reason
        ));
    }
    text
}

/// One block of a plan: what it is, then a line for each lint.
// unproved(no-promise): the layout of a table for a person
fn part_text(plan: &Plan, part: &Part) -> String {
    let title = if plan.name.is_empty() {
        &plan.path
    } else {
        &plan.name
    };
    let facts: Vec<&str> = part
        .severity
        .iter()
        .chain(&part.status)
        .map(String::as_str)
        .collect();
    let mut text = match &part.platform {
        Some(platform) => format!("{title} on {platform} ({})\n", facts.join(", ")),
        None => format!("{title} ({})\n", plan.kind),
    };
    let width = |of: fn(&Planned) -> &str| {
        let lengths = part.lints.iter().map(|lint| of(lint).len());
        lengths.max().unwrap_or_default()
    };
    let (codes, levels) = (width(|lint| &lint.code), width(|lint| lint.level));
    for lint in &part.lints {
        let allow = if lint.allow {
            ""
        } else {
            ", no allow comments"
        };
        text.push_str(&format!(
            "  {:codes$}  {:levels$}  {}{allow}\n",
            lint.code, lint.level, lint.from
        ));
    }
    text
}

/// `opentide lint`.
// unproved(pending #5360)
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    let terminal = cx.terminal;
    let format = args.format;
    if let Some(failure) = check_report_options(
        format,
        args.output.is_some(),
        terminal.mode == crate::mode::Mode::Json,
    ) {
        return Report::failed(COMMAND, ExitCode::Usage, failure);
    }
    let (_, root_options) = placement(cx.repo, cx.env, cx.cwd);
    let ws = match super::open_for(COMMAND, root_options) {
        Ok(ws) => ws,
        Err(mut report) => {
            // Every other problem with `lint.toml` exits 2 ("A value lint
            // cannot use"): its syntax error too, with `config_parse` kept
            // (#1659).
            if report.outcome.failure.as_ref().is_some_and(|failure| {
                failure.code == super::CONFIG_PARSE
                    && failure.message.contains("configurations/lint.toml")
            }) {
                report.outcome.exit_code = ExitCode::Usage;
            }
            return *report;
        }
    };
    if let Some(file) = &args.plan {
        return plan(file, cx, &ws);
    }
    let lint = run_lint(args, cx, &ws);
    let mut report = base_report(&lint);
    if terminal.mode == crate::mode::Mode::Json && format == ReportFormat::Text {
        return report;
    }
    let diagnostics: Vec<Diagnostic> = lint
        .findings
        .iter()
        .map(|finding| diagnostic(&finding.diagnostic))
        .collect();
    if format != ReportFormat::Text {
        let mut listed = diagnostics.clone();
        if format == ReportFormat::Sarif {
            // SARIF has a place for them; no other report shows one.
            listed.extend(lint.allowed.iter().map(|allowed| Diagnostic {
                allowed: Some(allowed.reason.clone()),
                ..diagnostic(&allowed.finding.diagnostic)
            }));
        }
        let text =
            findings::report(format, &listed, COMMAND, cx.version, cx.env).unwrap_or_default();
        if let Some(output) = &args.output {
            if let Err(error) = findings::write_report(output, cx.cwd, &text) {
                return Report::error(
                    COMMAND,
                    format!("Could not write {}: {error}", output.display()),
                );
            }
        } else if terminal.text() {
            report.whole_stdout = Some(text);
            return report;
        }
    }
    if !terminal.text() {
        return report;
    }
    let frames = terminal.frames(cx.cwd, cx.env);
    let (text, hidden) = frames.render_notes(
        &diagnostics,
        &mut SourceFiles::default(),
        terminal.quiet,
        terminal.verbose,
    );
    report.body.push(Block::Raw(text));
    if terminal.verbose && !lint.skipped.is_empty() {
        report.body.push(Block::Raw(skipped_text(&lint.skipped)));
    }
    if terminal.verbose && !lint.allowed.is_empty() {
        report.body.push(Block::Raw(allowed_text(&lint.allowed)));
    }
    let outcome = lint.outcome.clone().unwrap_or_else(|| lint.message.clone());
    let published = findings::publish(
        &diagnostics,
        COMMAND,
        &outcome,
        findings::kind_name(report.outcome.status.as_str(), lint.exit_code == 0),
        terminal.mode,
        cx.env,
        cx.cwd,
    );
    if !published.is_empty() {
        report.body.push(Block::Raw(published));
    }
    terminal.hidden_notes_step(&mut report.outcome.next_actions, hidden);
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mode::Mode;

    /// `opentide lint` with `args` in an empty workspace at `dir`.
    fn linted(dir: &Path, args: &Args) -> Report {
        std::fs::create_dir_all(dir.join(".opentide")).unwrap();
        std::fs::create_dir_all(dir.join("objects/rules")).unwrap();
        let env = Env::default();
        let terminal = Terminal::plain(Mode::Plain);
        run(
            args,
            &Context {
                repo: dir.to_str(),
                env: &env,
                cwd: dir,
                version: "9.9.9",
                terminal: &terminal,
            },
        )
    }

    fn args() -> Args {
        Args {
            fix: false,
            strict: false,
            checks: Vec::new(),
            changed: false,
            files: Vec::new(),
            format: ReportFormat::Text,
            output: None,
            plan: None,
        }
    }

    #[test]
    fn changed_and_a_named_file_are_not_taken_together() {
        let dir = tempfile::tempdir().unwrap();
        let report = linted(
            dir.path(),
            &Args {
                changed: true,
                files: vec!["objects/rules/r.yaml".to_owned()],
                ..args()
            },
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        assert_eq!(
            report.outcome.message,
            "--changed cannot be combined with --file"
        );
    }

    // The reason is Unix's words.
    #[cfg(unix)]
    #[test]
    fn a_report_that_cannot_be_written_names_the_path() {
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("out.sarif");
        std::fs::create_dir(&output).unwrap();
        let report = linted(
            dir.path(),
            &Args {
                format: ReportFormat::Sarif,
                output: Some(output.clone()),
                ..args()
            },
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(
            report.outcome.message,
            format!(
                "Could not write {}: Is a directory (os error 21)",
                output.display()
            )
        );
    }
}
