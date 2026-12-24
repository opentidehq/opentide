//! `opentide validate`: the checks of `opentide-workspace`, the
//! queries check on the query engines ([`crate::queries::EngineQueries`]),
//! `--fix` and `--dry-run` as text splices, `--format`/`--output` reports,
//! the CI sinks and `--watch` (`super::watch`).

use std::path::{Path, PathBuf};
use std::time::Instant;

use opentide_compile::validate::Compilers;
use opentide_workspace::fix::{
    FixRun, apply_reason, fix_command, fix_phrase, plural, validate_command,
};
use opentide_workspace::validate::{
    Check, Options, QueriesMode, STRICT_EXEMPT_WARNINGS, Selection, Validation,
};
use opentide_workspace::{OsFs, root};

use super::findings::{self, diagnostic};
use super::result::{ExitCode, Status};
use super::{Block, ISSUES_FOUND, Report, Terminal, placement};
use crate::env::Env;
use crate::envelope::{Failure, NextAction, code};
use crate::json::{Json, Object};
use crate::mode::Mode;
use crate::queries::EngineQueries;
use crate::render::codeframe::{FixedValue, render_diff, render_fixed};
use crate::render::diagnostic::{Diagnostic, SourceFiles};
use crate::render::report::{ReportFormat, check_report_options};

/// The command's name in the envelope.
pub const COMMAND: &str = "validate";

/// `failure.code` of `--watch` in a mode that cannot redraw.
pub const USAGE_WATCH_NEEDS_TTY: &str = "usage_watch_needs_tty";

/// `validate`'s options.
#[derive(Clone, Debug, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the command line's flags, one field each"
)]
pub struct Args {
    /// `--check`.
    pub check: Option<Check>,
    /// `--file`, `--uuid`, `--type`.
    pub selection: Selection,
    /// `--strict`.
    pub strict: bool,
    /// `--allow-empty`: `--strict` passes a full run with no objects.
    pub allow_empty: bool,
    /// `--queries`, when given.
    pub queries: Option<QueriesMode>,
    /// `--fix`.
    pub fix: bool,
    /// `--dry-run`.
    pub dry_run: bool,
    /// `--watch`.
    pub watch: bool,
    /// `--format`.
    pub format: ReportFormat,
    /// `--output`.
    pub output: Option<PathBuf>,
}

impl From<crate::tree::Queries> for QueriesMode {
    fn from(queries: crate::tree::Queries) -> Self {
        match queries {
            crate::tree::Queries::Error => Self::Error,
            crate::tree::Queries::Warn => Self::Warn,
            crate::tree::Queries::Off => Self::Off,
        }
    }
}

impl From<&crate::tree::ValidateArgs> for Args {
    fn from(args: &crate::tree::ValidateArgs) -> Self {
        Self {
            check: args.check.map(Check::from),
            selection: Selection {
                files: args.select.file.clone(),
                uuids: args.select.uuid.clone(),
                types: args.object_type.clone(),
            },
            strict: args.strictness.strict,
            allow_empty: args.allow_empty,
            queries: args.strictness.queries.map(QueriesMode::from),
            fix: args.fix,
            dry_run: args.dry_run,
            watch: args.watch,
            format: args.report_format.into(),
            output: args.output.clone(),
        }
    }
}

/// What a run reads besides its options.
#[derive(Clone, Copy)]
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
    /// `--proxy`: the CVE check's lookups go through it.
    pub proxy: Option<&'a str>,
}

impl std::fmt::Debug for Context<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Context")
            .field("repo", &self.repo)
            .field("env", &self.env)
            .field("cwd", &self.cwd)
            .field("version", &self.version)
            .field("terminal", &self.terminal)
            .field("proxy", &crate::redact::proxy_shown(self.proxy))
            .finish()
    }
}

/// `--queries`'s name.
pub fn queries_name(queries: QueriesMode) -> &'static str {
    queries.as_str()
}

/// `--queries MODE` when not the default, so a rerun keeps it.
fn queries_flag(queries: QueriesMode) -> Option<&'static str> {
    (queries != QueriesMode::Error).then(|| queries_name(queries))
}

/// A usage error of the command itself: exit 2.
pub fn usage(message: impl Into<String>, argument: &str, failure_code: &str) -> Report {
    let mut failure = Failure::new(failure_code, message);
    failure.argument = Some(argument.to_owned());
    Report::failed(COMMAND, ExitCode::Usage, failure)
}

/// The usage errors the options make, before anything runs.
pub fn refuse(args: &Args, mode: Mode) -> Option<Report> {
    let format = args.format;
    if let Some(failure) = check_report_options(format, args.output.is_some(), mode == Mode::Json) {
        return Some(Report::failed(COMMAND, ExitCode::Usage, failure));
    }
    if let Some(refusal) = opentide_workspace::validate::unknown_types(&args.selection.types) {
        return Some(Report::usage(
            COMMAND,
            refusal.message,
            code::USAGE_INVALID_CHOICE,
            refusal.argument,
            Some(&refusal.value),
            &opentide_workspace::validate::OBJECT_TYPES,
        ));
    }
    if args.dry_run && !args.fix {
        return Some(usage(
            "--dry-run previews --fix. Pass both.",
            "--dry-run",
            code::USAGE_ERROR,
        ));
    }
    if args.allow_empty && !args.strict {
        return Some(usage(
            "--allow-empty relaxes --strict. Pass both.",
            "--allow-empty",
            code::USAGE_ERROR,
        ));
    }
    if let (Some(queries), Some(check)) = (args.queries, args.check) {
        if check != Check::Queries {
            return Some(usage(
                format!(
                    "--queries sets how the queries check reports; --check {} does not run it",
                    check.name()
                ),
                "--queries",
                code::USAGE_ERROR,
            ));
        }
        if queries == QueriesMode::Off {
            return Some(usage(
                "--check queries runs the queries check and --queries off skips it: pass one of them",
                "--queries",
                code::USAGE_ERROR,
            ));
        }
    }
    if args.watch {
        if args.fix {
            return Some(usage(
                "--watch cannot be combined with --fix: it would rewrite files while you edit them.",
                "--watch",
                code::USAGE_ERROR,
            ));
        }
        if format != ReportFormat::Text {
            return Some(usage(
                "--watch cannot be combined with --format: a watch prints a view, not a report.",
                "--watch",
                code::USAGE_ERROR,
            ));
        }
        if matches!(mode, Mode::Json | Mode::Agent | Mode::Mcp) {
            let mut report = usage(
                format!(
                    "--watch redraws the terminal until Ctrl-C, so it does not run in {} mode",
                    mode.as_str()
                ),
                "--watch",
                USAGE_WATCH_NEEDS_TTY,
            );
            report.next("opentide validate", "validate once");
            return Some(report);
        }
    }
    None
}

/// `path` as `validate` shows a workspace: `./` or `./sub` from inside,
/// `../` above, absolute elsewhere.
pub fn shown_directory(path: &Path, cwd: &Path) -> String {
    let path = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let cwd = std::fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    if path == cwd {
        return "./".to_owned();
    }
    let posix = |path: &Path| {
        path.components()
            .map(|part| part.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("/")
    };
    if let Ok(rest) = path.strip_prefix(&cwd) {
        return format!("./{}", posix(rest));
    }
    if let Ok(rest) = cwd.strip_prefix(&path) {
        let up = vec![".."; rest.components().count()].join("/");
        return format!("{up}/");
    }
    path.to_string_lossy().replace('\\', "/")
}

/// `3 objects valid · 0.9s` or `2 errors in 1 file · 3 objects checked · 0.9s`;
/// `fix` is what `--fix` did.
pub fn outcome_line(
    summary: &opentide_workspace::validate::Summary,
    failed: bool,
    seconds: f64,
    fix: Option<&str>,
) -> String {
    let sep = " · ";
    let objects = plural(summary.objects, "object");
    let took = format!("{seconds:.1}s");
    if !failed && summary.objects == 0 {
        return format!("Validation passed{sep}{took}");
    }
    let hint = if summary.fixable > 0 && fix.is_none() {
        format!("{sep}{} fixable with --fix", summary.fixable)
    } else {
        String::new()
    };
    let queries = summary.queries.map_or_else(String::new, |count| {
        format!(
            "{sep}{count} {}",
            if count == 1 { "query" } else { "queries" }
        )
    });
    if !failed {
        let mut line = format!("{objects} valid{queries}");
        if summary.warnings > 0 {
            line.push_str(&format!("{sep}{}", plural(summary.warnings, "warning")));
        }
        line.push_str(&hint);
        if let Some(fix) = fix {
            line = format!("{fix}{sep}{line}");
        }
        return format!("{line}{sep}{took}");
    }
    let (counted, files) = if summary.errors > 0 {
        (plural(summary.errors, "error"), summary.files)
    } else {
        (plural(summary.warnings, "warning"), summary.warning_files)
    };
    let place = if files > 0 {
        format!(" in {}", plural(files, "file"))
    } else {
        String::new()
    };
    let done = fix.map_or_else(String::new, |fix| {
        let mut chars = fix.chars();
        let first = chars.next().map(|ch| ch.to_lowercase().collect::<String>());
        format!("{sep}{}{}", first.unwrap_or_default(), chars.as_str())
    });
    let checked = if summary.objects > 0 {
        format!("{sep}{objects} checked")
    } else {
        String::new()
    };
    format!("{counted}{place}{done}{hint}{checked}{queries}{sep}{took}")
}

/// What one run of the checks found, as the command reports it.
pub struct Run {
    /// The validation.
    pub validation: Validation,
    /// Every finding, errors then warnings, as the renderers read them.
    pub diagnostics: Vec<Diagnostic>,
    /// The workspace's root.
    pub root: PathBuf,
}

/// The CVE lookups of `--check cve`, with the workspace's `[cve]`
/// settings; `None` for every other check.
///
/// # Errors
///
/// A `[cve]` setting of the wrong type.
fn online_cve(
    args: &Args,
    ws: &opentide_workspace::Workspace,
    cx: &Context<'_>,
) -> Result<Option<super::cve::OnlineCve>, String> {
    if args.check != Some(Check::Cve) {
        return Ok(None);
    }
    let settings =
        super::cve::Settings::from_documentation(ws.configuration().resolved.get("documentation"))?;
    Ok(Some(super::cve::OnlineCve::new(
        &settings, cx.env, cx.proxy, cx.version,
    )))
}

/// Opens the workspace and validates it once; `Err` with the message when
/// the configuration does not resolve.
pub fn validate_once(args: &Args, cx: &Context<'_>) -> Result<Run, String> {
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let mut ws = super::open(options)?;
    let queries = args.queries.unwrap_or_default();
    let cve = online_cve(args, &ws, cx)?;
    let options = Options {
        check: args.check,
        selection: Some(&args.selection),
        strict: args.strict,
        queries,
        query_check: Some(&EngineQueries),
        cve_check: cve
            .as_ref()
            .map(|cve| cve as &dyn opentide_workspace::validate::CveCheck),
        platform_configurations: crate::plugins::configurations(),
        compile_check: Some(&Compilers),
        drift_policy: Some(&opentide_connectors::drift::policy::Check),
        // The command line's run never stops.
        memo: None,
        stop: None,
        today: None,
    };
    // The run reads no more objects: the index is released before the
    // queries check, and each tree once it is checked (#1071).
    let validation = ws.validate_releasing(&options);
    Ok(run_of(validation, ws.root()))
}

fn run_of(validation: Validation, root: &Path) -> Run {
    let diagnostics = validation
        .report
        .issues
        .iter()
        .chain(&validation.report.warnings)
        .map(diagnostic)
        .collect();
    Run {
        validation,
        diagnostics,
        root: root.to_path_buf(),
    }
}

/// The lines of the warnings `--strict` exempts, which nothing else prints.
fn exempt_lines(validation: &Validation) -> Vec<String> {
    validation
        .report
        .warnings
        .iter()
        .filter(|warning| STRICT_EXEMPT_WARNINGS.contains(&warning.code.as_str()))
        .map(|warning| {
            let mut location = warning.file_path.as_ref().map_or_else(
                || warning.object_uuid.clone(),
                |path| path.to_string_lossy().into_owned(),
            );
            if warning.file_path.is_some()
                && let Some(line) = warning.yaml_line
            {
                location = format!("{location}:{}", line + 1);
            }
            format!(
                "{location}: {}: {}",
                warning.field_path.join("."),
                warning.message
            )
        })
        .collect()
}

/// `checks`: each check run, in the order the run lists them.
fn checks_json(validation: &Validation) -> Json {
    Json::Object(
        validation
            .checks
            .iter()
            .map(|(check, status)| {
                (
                    check.name().to_owned(),
                    Json::object([
                        ("check", Json::str(check.name())),
                        ("status", Json::str(*status)),
                    ]),
                )
            })
            .collect(),
    )
}

/// The JSON of one value `--fix` replaced.
fn change_json(change: &opentide_workspace::fix::FixChange) -> Json {
    super::json(change)
}

/// The workspace, its validation and, with `--fix`, the fix's plan and what
/// it wrote.
fn open_and_validate(
    args: &Args,
    cx: &Context<'_>,
) -> Result<(opentide_workspace::Workspace, Validation, Option<FixRun>), Box<Report>> {
    let queries = args.queries.unwrap_or_default();
    let (_, root_options) = placement(cx.repo, cx.env, cx.cwd);
    let mut ws = super::open_for(COMMAND, root_options)?;
    let cve = match online_cve(args, &ws, cx) {
        Ok(cve) => cve,
        Err(message) => return Err(Box::new(Report::error(COMMAND, message))),
    };
    let options = Options {
        check: args.check,
        selection: Some(&args.selection),
        strict: args.strict,
        queries,
        query_check: Some(&EngineQueries),
        cve_check: cve
            .as_ref()
            .map(|cve| cve as &dyn opentide_workspace::validate::CveCheck),
        platform_configurations: crate::plugins::configurations(),
        compile_check: Some(&Compilers),
        drift_policy: Some(&opentide_connectors::drift::policy::Check),
        // The command line's run never stops.
        memo: None,
        stop: None,
        today: None,
    };
    // `--fix`: the plan of the first run, what was written, the second run.
    let mut fix_run = None;
    let validation = if args.fix {
        match ws.validate_fix(&OsFs, &options, args.dry_run) {
            Ok(run) => {
                let validation = run.validation.clone();
                fix_run = Some(run);
                validation
            }
            Err(error) => return Err(Box::new(Report::error(COMMAND, error.to_string()))),
        }
    } else {
        // The run reads no more objects: the index is released before the
        // queries check, and each tree once it is checked (#1071).
        ws.validate_releasing(&options)
    };
    Ok((ws, validation, fix_run))
}

/// The outcome message of a run.
fn verdict_message(
    failed: bool,
    strict_empty: bool,
    empty: bool,
    root: &Path,
    cwd: &Path,
) -> String {
    if failed {
        "Validation failed".to_owned()
    } else if strict_empty {
        format!(
            "Validation failed: no detection objects were found under {}, and --strict \
             requires at least one",
            shown_directory(root, cwd)
        )
    } else if empty {
        format!(
            "Validation passed, but no detection objects were found under {}",
            shown_directory(root, cwd)
        )
    } else {
        "Validation passed".to_owned()
    }
}

/// Whether a run found no object, and where.
struct Emptiness<'a> {
    /// No object, though nothing was selected.
    empty: bool,
    /// `--strict` fails that run.
    strict_empty: bool,
    /// The workspace's folder.
    root: &'a Path,
}

/// What to do next after a run.
fn next_actions(
    args: &Args,
    validation: &Validation,
    emptiness: &Emptiness<'_>,
    rerun_fix: &str,
) -> Vec<NextAction> {
    let mut next = Vec::new();
    let (empty, strict_empty) = (emptiness.empty, emptiness.strict_empty);
    let failed = validation.failed;
    let summary = validation.summary;
    let check_name = args.check.map(Check::name);
    let queries = args.queries.unwrap_or_default();
    if empty && !root::is_workspace_root(&OsFs, emptiness.root) {
        next.push(NextAction::new(
            "opentide setup",
            "no workspace here: create one",
        ));
    } else if strict_empty {
        next.push(NextAction::new(
            "opentide new rule",
            "add a detection object to the workspace",
        ));
    }
    if failed {
        let first = validation
            .report
            .issues
            .first()
            .or_else(|| validation.report.warnings.first());
        if let Some(first) = first {
            next.push(NextAction::new(
                format!("opentide explain {}", first.code),
                "how to fix it",
            ));
        }
        // The rerun judges as the run did: `--strict` fails on warnings a
        // plain run passes.
        let mut flags = Vec::new();
        if args.strict {
            flags.push("--strict");
            if args.allow_empty {
                flags.push("--allow-empty");
            }
        }
        let rerun = validate_command(&flags, check_name, queries_flag(queries), &args.selection);
        next.push(NextAction::new(rerun, "check again"));
    }
    if summary.fixable > 0 {
        next.insert(
            0,
            NextAction::new(rerun_fix.to_owned(), apply_reason(summary.fixable)),
        );
    }
    next
}

/// The parts of a report that `--fix` adds to.
struct Draft {
    data: Object,
    next: Vec<NextAction>,
    warnings: Vec<String>,
    summary_json: Object,
    /// The fix's words in the outcome line.
    fix_phrase: Option<String>,
    /// One warning per fix that could not be written.
    unwritten: Vec<String>,
}

impl Draft {
    /// What `--fix` planned (`--dry-run`) or wrote, in the report.
    fn apply_fix(&mut self, args: &Args, fix: &FixRun, failed: bool, rerun_fix: &str) {
        let changes = Json::Array(fix.changes.iter().map(change_json).collect());
        if args.dry_run {
            self.data.insert("would_fix".into(), changes);
            self.data.insert(
                "diff".into(),
                Json::str(fix.diff.clone().unwrap_or_default()),
            );
            if !fix.changes.is_empty() {
                self.next = vec![NextAction::new(
                    rerun_fix.to_owned(),
                    apply_reason(fix.changes.len()),
                )];
            }
        } else {
            drop_fix_action(&mut self.next, fix.changes.len(), fix.unwritten_fixes);
            for line in &fix.unwritten {
                let warning = format!("Could not write the fix to {line}");
                self.warnings.push(warning.clone());
                self.unwritten.push(warning);
            }
            self.summary_json
                .insert("fixed".into(), Json::from(fix.changes.len()));
            self.data.insert("fixed".into(), changes);
        }
        if !fix.changes.is_empty() || fix.unwritten_fixes > 0 || failed {
            self.fix_phrase = Some(fix_phrase(
                fix.changes.len(),
                fix.files,
                args.dry_run,
                fix.unwritten_fixes,
            ));
        }
    }
}

/// The data and warnings every report starts with.
fn base_data(
    validation: &Validation,
    ws: &opentide_workspace::Workspace,
    check_name: Option<&str>,
    root: &Path,
) -> (Object, Vec<String>) {
    let mut data = Object::from([
        ("checks".into(), checks_json(validation)),
        ("report".into(), super::json(&validation.report)),
    ]);
    if let Some(name) = check_name {
        data.insert("check".into(), Json::str(name));
    }
    data.insert("workspace".into(), Json::str(root.to_string_lossy()));
    let mut warnings = Vec::new();
    if validation.warned {
        warnings.push("Validation reported warnings".to_owned());
    }
    warnings.extend(exempt_lines(validation));
    warnings.extend(crate::plugins::workspace_warnings(
        ws.configuration().resolved.get("platforms"),
    ));
    (data, warnings)
}

/// The report file `--format` and `--output` ask for, written whatever the
/// mode; `Err` is the report that ends the run, in place of the run's own.
fn write_findings_report(
    args: &Args,
    cx: &Context<'_>,
    run: &Run,
    mut report: Report,
    strict_empty: bool,
) -> Result<Report, Box<Report>> {
    let format = args.format;
    let terminal = cx.terminal;
    // The report file, written whatever the mode.
    if format != ReportFormat::Text {
        let text = findings::report(format, &run.diagnostics, COMMAND, cx.version, cx.env)
            .unwrap_or_default();
        if let Some(output) = &args.output {
            if let Err(error) = findings::write_report(output, cx.cwd, &text) {
                return Err(Box::new(Report::error(
                    COMMAND,
                    format!("Could not write {}: {error}", output.display()),
                )));
            }
        } else if terminal.text() {
            // The report holds no finding that says why the run failed.
            if strict_empty {
                report.stderr_first.push_str(&report.outcome.message);
                report.stderr_first.push('\n');
            }
            report.whole_stdout = Some(text);
            return Err(Box::new(report));
        }
    }
    Ok(report)
}

/// What the text modes show of a run.
struct Rendered<'a> {
    run: &'a Run,
    fix_run: Option<&'a FixRun>,
    /// One warning per fix that could not be written.
    unwritten: &'a [String],
    empty: bool,
    message: String,
    failed: bool,
    exit_code: ExitCode,
    started: Instant,
    fix_phrase: Option<String>,
}

/// The report with the frames, the fix's blocks and the CI sinks the text
/// modes show.
fn render_text(mut report: Report, shown: &Rendered<'_>, args: &Args, cx: &Context<'_>) -> Report {
    let Rendered {
        run,
        fix_run,
        unwritten,
        empty,
        ref message,
        failed,
        exit_code,
        started,
        ref fix_phrase,
    } = *shown;
    let terminal = cx.terminal;
    let summary = run.validation.summary;
    let mut body = Vec::new();
    let frames = terminal.frames(cx.cwd, cx.env);
    let mut shown: Vec<Diagnostic> = run.diagnostics.clone();
    if let Some(fix) = fix_run {
        body.extend(fix_blocks(args, fix, cx, &mut shown));
    }
    if !unwritten.is_empty() && !terminal.quiet {
        body.push(Block::Stderr(terminal.stderr.warnings(unwritten)));
    }
    let (text, hidden) = frames.render_notes(
        &shown,
        &mut SourceFiles::default(),
        terminal.quiet,
        terminal.verbose,
    );
    body.push(Block::Raw(text));
    let line = if empty {
        message.clone()
    } else {
        outcome_line(
            &summary,
            failed,
            started.elapsed().as_secs_f64(),
            fix_phrase.as_deref(),
        )
    };
    let published = findings::publish(
        &run.diagnostics,
        COMMAND,
        &line,
        findings::kind_name(
            report.outcome.status.as_str(),
            exit_code == ExitCode::Success,
        ),
        terminal.mode,
        cx.env,
        cx.cwd,
    );
    if !published.is_empty() {
        body.push(Block::Raw(published));
    }
    report.body = body;
    report.outcome_line = Some(line);
    terminal.hidden_notes_step(&mut report.outcome.next_actions, hidden);
    report
}

/// The report of a run, before any rendering.
fn outcome_report(
    data: Object,
    summary_json: Object,
    next: Vec<NextAction>,
    validation: &Validation,
    strict_empty: bool,
    message: &str,
) -> Report {
    let failed = validation.failed;
    let exit_code = if strict_empty {
        ExitCode::Failure
    } else {
        ExitCode::of_service(validation.exit_code())
    };
    let mut report = Report::completed(COMMAND, data);
    report.outcome.status = if failed || strict_empty {
        Status::Failed
    } else {
        Status::Passed
    };
    message.clone_into(&mut report.outcome.message);
    report.outcome.exit_code = exit_code;
    report.outcome.summary = summary_json.into_iter().collect();
    report.outcome.next_actions = next;
    if failed || strict_empty {
        report.outcome.failure = Some(Failure::new(ISSUES_FOUND, message.to_owned()));
    }
    report
}

/// The blocks that show `--fix`'s diff or fixed values, and the findings
/// the dry run's plan already covers taken out of `shown`.
fn fix_blocks(
    args: &Args,
    fix: &FixRun,
    cx: &Context<'_>,
    shown: &mut Vec<Diagnostic>,
) -> Vec<Block> {
    let terminal = cx.terminal;
    let mut body = Vec::new();
    if args.dry_run {
        if let Some(diff) = &fix.diff {
            body.push(Block::Raw(render_diff(diff, terminal.stdout.colour)));
        }
        let planned: Vec<(PathBuf, usize, usize)> = fix
            .changes
            .iter()
            .map(|change| (change.file_path.clone(), change.line, change.column))
            .collect();
        shown.retain(|item| {
            !item.file_path.as_ref().is_some_and(|path| {
                planned.iter().any(|(file, line, column)| {
                    file == path && Some(*line) == item.line && Some(*column) == item.column
                })
            })
        });
    } else if !terminal.quiet {
        let values: Vec<FixedValue> = fix
            .changes
            .iter()
            .map(|change| FixedValue {
                file_path: change.file_path.clone(),
                path: change.path.clone(),
                line: change.line,
                column: change.column,
                before: change.before.clone(),
                after: change.after.clone(),
            })
            .collect();
        body.push(Block::Raw(render_fixed(
            &values,
            cx.cwd,
            terminal.stdout.colour,
        )));
    }
    body
}

/// `opentide validate`.
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    let started = Instant::now();
    let terminal = cx.terminal;
    if let Some(report) = refuse(args, terminal.mode) {
        return report;
    }
    let queries = args.queries.unwrap_or_default();
    let (ws, validation, fix_run) = match open_and_validate(args, cx) {
        Ok(opened) => opened,
        Err(report) => return *report,
    };
    let check_name = args.check.map(Check::name);
    let rerun_fix = fix_command(check_name, queries_flag(queries), &args.selection);
    let root = ws.root().to_path_buf();
    tracing::debug!(
        objects = validation.summary.objects,
        errors = validation.summary.errors,
        warnings = validation.summary.warnings,
        queries = validation.summary.queries.unwrap_or_default(),
        "Validated the workspace"
    );
    let run = run_of(validation, &root);
    let validation = &run.validation;
    let summary = validation.summary;
    let failed = validation.failed;
    let scope_full = args.selection.is_empty();
    let empty = !failed && args.check.is_none() && scope_full && summary.objects == 0;
    // `--strict` fails a run that checked nothing: a CI job pointed at the
    // wrong folder would otherwise pass every commit.
    // `--allow-empty` passes a workspace with no object yet (a new one, as
    // the commit hook setup writes sees it), never a folder that is not one.
    let strict_empty =
        empty && args.strict && !(args.allow_empty && root::is_workspace_root(&OsFs, &root));
    let message = verdict_message(failed, strict_empty, empty, &root, cx.cwd);
    let (data, warnings) = base_data(validation, &ws, check_name, &root);
    // The workspace is not read after this. Freeing its index (every
    // object's nodes) was the largest serial step left in `validate --file`
    // on the heavy workspace; a worker frees it while the report is built,
    // and a command line that exits first leaves it to the system (#817).
    rayon::spawn(move || drop(ws));
    let next = next_actions(
        args,
        validation,
        &Emptiness {
            empty,
            strict_empty,
            root: &root,
        },
        &rerun_fix,
    );
    let summary_json = match super::json(&summary) {
        Json::Object(members) => members,
        _ => Object::new(),
    };
    let mut draft = Draft {
        data,
        next,
        warnings,
        summary_json,
        fix_phrase: None,
        unwritten: Vec::new(),
    };
    if let Some(fix) = &fix_run {
        draft.apply_fix(args, fix, failed, &rerun_fix);
    }
    let Draft {
        data,
        next,
        warnings,
        summary_json,
        fix_phrase: fix_phrase_text,
        unwritten: unwritten_lines,
    } = draft;
    let mut report = outcome_report(data, summary_json, next, validation, strict_empty, &message);
    let exit_code = report.outcome.exit_code;
    report.stderr_first = progress_lines(cx.env, &summary);
    let mut report = match write_findings_report(args, cx, &run, report, strict_empty) {
        Ok(report) => report,
        Err(done) => return *done,
    };
    if !terminal.text() {
        report.warnings = warnings;
        return report;
    }
    render_text(
        report,
        &Rendered {
            run: &run,
            fix_run: fix_run.as_ref(),
            unwritten: &unwritten_lines,
            empty,
            message,
            failed,
            exit_code,
            started,
            fix_phrase: fix_phrase_text,
        },
        args,
        cx,
    )
}

/// Once `--fix` wrote its `changed` values or could not write `unwritten`
/// of them, running it again is not a next step: what it left is the
/// person's.
fn drop_fix_action(next: &mut Vec<NextAction>, changed: usize, unwritten: usize) {
    if changed > 0 || unwritten > 0 {
        next.retain(|action| !action.command.starts_with("opentide validate --fix"));
    }
}

/// `OPENTIDE_PROGRESS=json`'s events for a run that checked `summary`'s
/// objects and queries: one per object, then the queries.
fn progress_lines(env: &Env, summary: &opentide_workspace::validate::Summary) -> String {
    let progress = crate::render::progress::Progress::from_env(env);
    if !progress.enabled() {
        return String::new();
    }
    let mut out = String::new();
    for done in 1..=summary.objects {
        out.push_str(&crate::render::progress::event_line(
            &crate::render::progress::progress_event("objects", done, Some(summary.objects)),
        ));
    }
    if let Some(queries) = summary.queries {
        out.push_str(&crate::render::progress::event_line(
            &crate::render::progress::progress_event("queries", queries, Some(queries)),
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_workspace::validate::Summary;

    fn summary() -> Summary {
        let mut summary = Summary::default();
        summary.objects = 3;
        summary.queries = Some(1);
        summary
    }

    #[test]
    fn outcome_lines() {
        assert_eq!(
            outcome_line(&summary(), false, 0.94, None),
            "3 objects valid · 1 query · 0.9s"
        );
        let mut failed = summary();
        failed.errors = 2;
        failed.files = 1;
        failed.fixable = 1;
        assert_eq!(
            outcome_line(&failed, true, 0.0, None),
            "2 errors in 1 file · 1 fixable with --fix · 3 objects checked · 1 query · 0.0s"
        );
        assert_eq!(
            outcome_line(&failed, true, 0.0, Some("Would fix 1 value in 1 file")),
            "2 errors in 1 file · would fix 1 value in 1 file · 3 objects checked · 1 query · 0.0s"
        );
        let mut warned = summary();
        warned.warnings = 2;
        warned.warning_files = 2;
        warned.queries = None;
        assert_eq!(
            outcome_line(&warned, true, 0.0, None),
            "2 warnings in 2 files · 3 objects checked · 0.0s"
        );
        assert_eq!(
            outcome_line(&warned, false, 0.0, Some("Fixed 1 value in 1 file")),
            "Fixed 1 value in 1 file · 3 objects valid · 2 warnings · 0.0s"
        );
        let mut none = summary();
        none.objects = 0;
        assert_eq!(
            outcome_line(&none, false, 0.0, None),
            "Validation passed · 0.0s"
        );
    }

    #[test]
    fn usage_errors() {
        let mut args = Args {
            dry_run: true,
            ..Args::default()
        };
        let report = refuse(&args, Mode::Plain).unwrap();
        assert_eq!(
            report.outcome.failure.unwrap().argument.as_deref(),
            Some("--dry-run")
        );
        args.dry_run = false;
        args.watch = true;
        let report = refuse(&args, Mode::Json).unwrap();
        let failure = report.outcome.failure.clone().unwrap();
        assert_eq!(failure.code, USAGE_WATCH_NEEDS_TTY);
        assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        assert_eq!(report.outcome.next_actions[0].command, "opentide validate");
        // Every mode a program reads refuses it; a person's modes run it.
        for mode in [Mode::Agent, Mode::Mcp] {
            let failure = refuse(&args, mode).unwrap().outcome.failure.unwrap();
            assert_eq!(failure.code, USAGE_WATCH_NEEDS_TTY, "{mode:?}");
        }
        assert!(refuse(&args, Mode::Plain).is_none());
        assert!(refuse(&args, Mode::Human).is_none());
        args.watch = false;
        args.selection.types = vec!["rulez".into()];
        let failure = refuse(&args, Mode::Plain).unwrap().outcome.failure.unwrap();
        assert_eq!(failure.suggestion.as_deref(), Some("rule"));
        args.selection.types.clear();
        args.check = Some(Check::Schema);
        args.queries = Some(QueriesMode::Warn);
        assert!(refuse(&args, Mode::Plain).is_some());
        args.check = Some(Check::Queries);
        assert!(refuse(&args, Mode::Plain).is_none());
        args.queries = Some(QueriesMode::Off);
        assert!(refuse(&args, Mode::Plain).is_some());
    }

    #[test]
    fn a_fix_that_wrote_or_failed_drops_the_rerun() {
        let actions = || {
            vec![
                NextAction::new("opentide validate --fix --check schema", "apply 1 safe fix"),
                NextAction::new("opentide explain vocab_unknown", "how to fix it"),
            ]
        };
        let commands = |next: &[NextAction]| -> Vec<String> {
            next.iter().map(|action| action.command.clone()).collect()
        };
        let mut next = actions();
        drop_fix_action(&mut next, 0, 0);
        assert_eq!(next.len(), 2);
        for (changed, unwritten) in [(1, 0), (0, 1)] {
            let mut next = actions();
            drop_fix_action(&mut next, changed, unwritten);
            assert_eq!(commands(&next), ["opentide explain vocab_unknown"]);
        }
    }

    #[test]
    fn shown_directories() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().join("ws");
        std::fs::create_dir_all(root.join("sub")).unwrap();
        assert_eq!(shown_directory(&root, &root), "./");
        assert_eq!(shown_directory(&root.join("sub"), &root), "./sub");
        assert_eq!(shown_directory(&root, &root.join("sub")), "../");
    }
}
