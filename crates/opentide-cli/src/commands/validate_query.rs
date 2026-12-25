//! `opentide validate query` offline: every query of the rule files directly
//! in the rules folder (or those `--changed`, `--file` and `--uuid` select), and
//! the query files `--file` names, checked by the query engines
//! ([`crate::queries`]). The engine's errors are the run's, as `validate`'s
//! queries check reports them; its warnings and notes are `lint`'s.
//!
//! `--live` is the command line's (`App::validate_query_live`): its usage
//! errors ([`live_usage`]), then a platform whose tenants cannot check a
//! query (CrowdStrike, Bitdefender, Sysdig) answers `supported: false`
//! ([`unsupported`], UC-4.2c, #832), and the others check on their tenants
//! ([`super::validate_live`], UC-4.6, #979). A platform plugin's live check
//! is [`plugin_live`]'s (UC-4.5, #835).

use opentide_schema::platforms::PlatformId;
use std::path::{Path, PathBuf};

use opentide_analysis::{LanguageId, QueryPosition, Severity as EngineSeverity};
use opentide_compile::plan::Scope;
use opentide_workspace::validate::QueriesMode;
use opentide_workspace::{FileSystem as _, OsFs, Workspace};
use rayon::prelude::*;

use super::findings;
use super::result::{CommandResult, ExitCode, FailureDetail, Status};
use super::{Block, ISSUES_FOUND, Report, Terminal, placement};
use crate::env::Env;
use crate::envelope::{Failure, NextAction, code};
use crate::json::{Json, Object};
use crate::queries::{CheckedQuery, Finding, Profiles, REPORTED_AS_WARNING_NOTE};
use crate::render::diagnostic::{Diagnostic, Severity, SourceFiles, relative_path};
use crate::render::outcome::OutcomeKind;

/// The command's name in the envelope.
pub const COMMAND: &str = "validate query";

/// The platforms the engine checks offline, in the platform table's order, each with the
/// languages it parses for it.
pub fn offline_query_languages() -> Vec<(&'static str, &'static [&'static str])> {
    use opentide_schema::platforms::select;
    select(|_| true)
        .into_iter()
        .filter_map(|platform| Some((platform.id, platform.offline()?)))
        .collect()
}

/// The platforms whose queries a tenant checks,
/// by name.
pub fn live_query_platforms() -> Vec<&'static str> {
    use opentide_schema::platforms::ids_where;
    ids_where(|platform| platform.live_check)
}

/// The help of a rule file whose queries could not be read.
const UNREADABLE_HELP: &str =
    "opentide validate reports the file; fix it, then check its queries again";

/// What `--changed` advises when HEAD names no commit yet.
const NO_COMMITS_ADVICE: &str = "commit the rules, or drop --changed to check every rule";

/// `validate query`'s options.
#[derive(Clone, Debug, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the command line's flags, one field each"
)]
pub struct Args {
    /// `--platform`.
    pub platform: Option<String>,
    /// `--strategy`, repeatable.
    pub strategies: Vec<String>,
    /// `--plan`, removed: refused when given.
    pub plan: Option<String>,
    /// `--wide`.
    pub wide: bool,
    /// `--live`.
    pub live: bool,
    /// `--changed`.
    pub changed: bool,
    /// `--file`, repeatable.
    pub files: Vec<String>,
    /// `--uuid`, repeatable.
    pub uuids: Vec<String>,
    /// `--strict`.
    pub strict: bool,
    /// `--queries`, when given.
    pub queries: Option<QueriesMode>,
    /// `--check-timeout`.
    pub check_timeout: Option<String>,
    /// `--position`, when given: where a `--file` query will sit.
    pub position: Option<QueryPosition>,
}

/// Why `validate <options> query` is refused, if it is: an option of
/// `validate` that `query` does not take, or one both
/// take typed on both sides. `validate`'s options are read off its struct:
/// one that differs from its default was typed before `query` (a
/// `--format text`, the default, asks for nothing and is let through).
pub fn refusal(
    validate: &crate::tree::ValidateArgs,
    query: &crate::tree::ValidateQueryArgs,
) -> Option<String> {
    // `validate`'s own options, in its order.
    let refused: Vec<&str> = [
        ("--check", validate.check.is_some()),
        ("--type", !validate.object_type.is_empty()),
        ("--allow-empty", validate.allow_empty),
        ("--fix", validate.fix),
        ("--dry-run", validate.dry_run),
        ("--watch", validate.watch),
        (
            "--format",
            validate.report_format != crate::tree::ReportFormat::Text,
        ),
        ("--output", validate.output.is_some()),
    ]
    .into_iter()
    .filter_map(|(flag, typed)| typed.then_some(flag))
    .collect();
    if !refused.is_empty() {
        let verb = if refused.len() == 1 {
            "configures"
        } else {
            "configure"
        };
        return Some(format!(
            "{} {verb} `opentide validate` itself and would be ignored by `opentide validate \
             query`.",
            refused.join(", ")
        ));
    }
    let (group, own) = (Typed::of(validate), Typed::of_query(query));
    let twice: Vec<&str> = [
        ("--file", group.file && own.file),
        ("--uuid", group.uuid && own.uuid),
        ("--strict", group.strict && own.strict),
        ("--queries", group.queries && own.queries),
    ]
    .into_iter()
    .filter_map(|(flag, both)| both.then_some(flag))
    .collect();
    (!twice.is_empty()).then(|| {
        format!(
            "Pass {} once, before or after `query`, not both: `opentide validate query` would \
             use only the second.",
            twice.join(", ")
        )
    })
}

/// Which of the options `validate` and `validate query` share a side holds.
#[derive(Clone, Copy)]
#[expect(clippy::struct_excessive_bools, reason = "one flag per shared option")]
struct Typed {
    file: bool,
    uuid: bool,
    strict: bool,
    queries: bool,
}

impl Typed {
    fn shared(
        select: &crate::tree::QuerySelect,
        strictness: &crate::tree::QueryStrictness,
    ) -> Self {
        Self {
            file: !select.file.is_empty(),
            uuid: !select.uuid.is_empty(),
            strict: strictness.strict,
            queries: strictness.queries.is_some(),
        }
    }

    fn of(validate: &crate::tree::ValidateArgs) -> Self {
        Self::shared(&validate.select, &validate.strictness)
    }

    fn of_query(query: &crate::tree::ValidateQueryArgs) -> Self {
        Self::shared(&query.select, &query.strictness)
    }
}

impl Args {
    /// `validate query`'s run: a shared option typed on `validate`, before
    /// `query`, is `query`'s. [`refusal`] has refused one typed
    /// on both sides, so each comes from the one side that holds it.
    pub fn from_cli(
        validate: &crate::tree::ValidateArgs,
        query: &crate::tree::ValidateQueryArgs,
    ) -> Self {
        let group = Typed::of(validate);
        let (select, strictness) = (&query.select, &query.strictness);
        Self {
            platform: query.platform.as_ref().map(|platform| platform.0.clone()),
            strategies: query.strategy.clone(),
            plan: query.plan.clone(),
            wide: query.wide,
            live: query.live,
            changed: query.changed,
            files: if group.file {
                &validate.select.file
            } else {
                &select.file
            }
            .clone(),
            uuids: if group.uuid {
                &validate.select.uuid
            } else {
                &select.uuid
            }
            .clone(),
            strict: validate.strictness.strict || strictness.strict,
            queries: validate
                .strictness
                .queries
                .or(strictness.queries)
                .map(QueriesMode::from),
            check_timeout: query.check_timeout.clone(),
            position: query.position.map(|position| match position {
                crate::tree::Position::Rule => QueryPosition::Rule,
                crate::tree::Position::Search => QueryPosition::Search,
            }),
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
    /// The streams.
    pub terminal: &'a Terminal,
    /// `--proxy`, for a platform plugin's tenants.
    pub proxy: Option<&'a str>,
    /// Whether Ctrl-C was pressed.
    pub interrupted: &'a (dyn Fn() -> bool + Sync),
}

/// Seconds a live check waits on each query when neither `--check-timeout`
/// nor [`CHECK_TIMEOUT_ENV`] sets it.
pub const CHECK_TIMEOUT_SECONDS: f64 = 120.0;

/// `validate query --live` on a platform plugin (UC-4.5, #835): the usage
/// errors every `--live` run checks first ([`live_usage`]), then the
/// plugin's live check.
pub fn plugin_live(args: &Args, platform: &str, cx: &Context<'_>) -> Report {
    if let Some(refusal) = live_usage(args, cx.env) {
        return refusal;
    }
    let seconds = args
        .check_timeout
        .as_deref()
        .or_else(|| {
            cx.env
                .get(CHECK_TIMEOUT_ENV)
                .filter(|value| !value.trim().is_empty())
        })
        .and_then(|raw| raw.trim().parse::<f64>().ok())
        .unwrap_or(CHECK_TIMEOUT_SECONDS);
    let selection = super::plugin::Selection {
        all: false,
        uuids: args.uuids.clone(),
        files: args.files.clone(),
    };
    super::plugin::validate_live(
        platform,
        &selection,
        std::time::Duration::try_from_secs_f64(seconds).unwrap_or(std::time::Duration::MAX),
        &super::plugin::Context {
            repo: cx.repo,
            env: cx.env,
            cwd: cx.cwd,
            proxy: cx.proxy,
            interrupted: cx.interrupted,
            now: jiff::Timestamp::now(),
        },
    )
}

/// The languages the engine parses for `platform` offline; `None` when it
/// parses none of its queries.
pub fn offline_languages(platform: &str) -> Option<&'static [&'static str]> {
    opentide_schema::platforms::get(platform)?.offline()
}

/// Whether `target` names a query file, by its extension (any case).
pub fn is_query_file(target: &str) -> bool {
    query_file_language(target).is_some()
}

/// [`is_query_file`] under `--platform`: `.yml` and `.yaml` are query files
/// (Sigma) on HarfangLab alone.
pub fn is_query_file_on(target: &str, platform: Option<&str>) -> bool {
    query_file_language_on(target, platform).is_some()
}

/// The language a query file's extension names (`.KQL` as `.kql`).
pub fn query_file_language(target: &str) -> Option<LanguageId> {
    query_file_language_on(target, None)
}

/// Whether `--file` `target` is a query file of this run: [`is_query_file_on`],
/// except that a `.yml` or `.yaml` file (a Tide rule's suffix) is Sigma only when
/// it exists, reads as Sigma and does not name a Tide schema, which keeps
/// `validate query --platform harfanglab --file rules/r.yaml` a rule's.
fn reads_as_query_file(target: &str, platform: Option<&str>, cwd: &Path) -> bool {
    if !is_query_file_on(target, platform) {
        return false;
    }
    if is_query_file(target) {
        return true;
    }
    // Sigma by a Tide suffix: read the file, which a Tide object is not.
    opentide_workspace::read_bounded(cwd.join(target))
        .ok()
        .and_then(|bytes| crate::queries::decode(&bytes).ok())
        .is_some_and(|text| {
            !opentide_core::text::names_tide_schema(&text)
                && opentide_core::text::names_sigma(&text)
        })
}

/// [`query_file_language`] under `--platform`.
pub fn query_file_language_on(target: &str, platform: Option<&str>) -> Option<LanguageId> {
    opentide_analysis::queries::query_file_language_on(Path::new(target), platform)
}

/// A failed result with the keys every refusal carries: `platform`, `mode`,
/// `supported`. Exit 2 is a usage error (`failure_code`).
fn refused(
    platform: Option<&str>,
    message: &str,
    exit_code: ExitCode,
    failure_code: &str,
) -> Report {
    let failure = Failure::new(failure_code, message);
    let mut report = Report::failed(COMMAND, exit_code, failure);
    report.outcome.data = Object::from([
        (
            "platform".into(),
            Json::opt_str(platform.map(str::to_owned)),
        ),
        ("mode".into(), Json::str("offline")),
        ("supported".into(), Json::Bool(true)),
    ]);
    report
}

/// A scope refusal: exit 2 a usage error, exit 1
/// a run that could not read its scope.
fn scope_refused(platform: Option<&str>, message: &str, exit_code: ExitCode) -> Report {
    let failure_code = if exit_code == ExitCode::Usage {
        code::USAGE_ERROR
    } else {
        super::COMMAND_FAILED
    };
    refused(platform, message, exit_code, failure_code)
}

/// A usage error of the command's options: exit 2, no keys of its own.
fn usage(message: impl Into<String>, argument: &str, failure_code: &str) -> Report {
    let mut failure = Failure::new(failure_code, message);
    failure.argument = Some(argument.to_owned());
    Report::failed(COMMAND, ExitCode::Usage, failure)
}

/// The usage errors the options make offline, before anything runs.
pub fn refuse(args: &Args) -> Option<Report> {
    if let Some(plan) = &args.plan {
        return Some(usage(
            opentide_compile::strategy::removed_plan_message(Some(plan), true),
            "--plan",
            code::USAGE_INVALID_VALUE,
        ));
    }
    if args.queries == Some(QueriesMode::Off) {
        return Some(usage(
            "--queries off skips the queries check, which is all validate query runs",
            "--queries",
            code::USAGE_ERROR,
        ));
    }
    for (flag, used) in [
        ("--strategy", !args.strategies.is_empty()),
        ("--wide", args.wide),
    ] {
        if used {
            return Some(usage(
                format!(
                    "{flag} chooses tenants, so it applies to --live; the offline check reads \
                     every query whatever its status"
                ),
                flag,
                code::USAGE_ERROR,
            ));
        }
    }
    if args.check_timeout.is_some() {
        return Some(usage(
            "--check-timeout is how long a tenant may take, so it applies to --live",
            "--check-timeout",
            code::USAGE_ERROR,
        ));
    }
    None
}

/// The platforms whose tenants cannot check a query: a `--live` run on one
/// is answered `supported: false` before any request; the others check on
/// their tenants (`validate_live`).
pub fn live_rust_platforms() -> Vec<&'static str> {
    use opentide_schema::platforms::ids_where;
    ids_where(|platform| !platform.live_check)
}

/// The answer of a platform whose tenants check no query (`supported:
/// false`), or `None` for any other `--platform`.
pub fn unsupported(args: &Args) -> Option<Report> {
    let platform = args.platform.as_deref()?;
    if !live_rust_platforms().contains(&platform) {
        return None;
    }
    let message = format!("query validation not supported for {platform}");
    let mut report = Report::error(COMMAND, message);
    // The envelope writes `error` after the message.
    report.outcome.data = Object::from([
        ("platform".to_owned(), Json::str(platform)),
        ("valid".to_owned(), Json::Null),
        ("supported".to_owned(), Json::Bool(false)),
    ]);
    Some(report)
}

/// The usage errors of a `--live` run, before anything runs; `None` when the
/// options are usable.
pub fn live_usage(args: &Args, env: &Env) -> Option<Report> {
    if let Some(plan) = &args.plan {
        return Some(usage(
            opentide_compile::strategy::removed_plan_message(Some(plan), true),
            "--plan",
            code::USAGE_INVALID_VALUE,
        ));
    }
    if args.queries == Some(QueriesMode::Off) {
        return Some(usage(
            "--queries off skips the queries check, which is all validate query runs",
            "--queries",
            code::USAGE_ERROR,
        ));
    }
    let (raw, source) = match &args.check_timeout {
        Some(value) => (Some(value.as_str()), "--check-timeout"),
        None => (
            env.get(CHECK_TIMEOUT_ENV)
                .filter(|value| !value.trim().is_empty()),
            CHECK_TIMEOUT_ENV,
        ),
    };
    if let Some(raw) = raw {
        let seconds = raw.trim().parse::<f64>().unwrap_or(f64::NAN);
        if !seconds.is_finite() || seconds <= 0.0 {
            return Some(usage(
                format!("{source} must be a positive number of seconds, got {raw:?}"),
                source,
                code::USAGE_INVALID_VALUE,
            ));
        }
    }
    for (flag, used) in [
        ("--strict", args.strict),
        ("--queries", args.queries.is_some()),
        ("--position", args.position.is_some()),
    ] {
        if used {
            return Some(usage(
                format!("{flag} applies to the offline check: a tenant accepts or rejects a query"),
                flag,
                code::USAGE_ERROR,
            ));
        }
    }
    if args.files.iter().any(|target| is_query_file(target)) && !live_searches(args) {
        let message = if args.platform.as_deref() == Some(PlatformId::Datadog.as_str()) {
            "a query file is checked offline: --live sends the queries of rules to tenants, and \
             a Datadog tenant's Logs Search checks .datadog files on their own (no rule file, \
             --uuid or --changed with them)"
        } else {
            "a query file is checked offline: --live sends the queries of rules to tenants"
        };
        return Some(usage(message, "--file", code::USAGE_ERROR));
    }
    None
}

/// Whether a `--live` run checks the searches of `.datadog` query files on
/// the Datadog tenants' Logs Search (RFC rfc-datadog-cloud-siem §8.2, #3416):
/// `--platform datadog` and `--file` naming only `.datadog` files, with no
/// `--uuid` or `--changed`.
pub fn live_searches(args: &Args) -> bool {
    args.platform.as_deref() == Some(PlatformId::Datadog.as_str())
        && !args.files.is_empty()
        && args.uuids.is_empty()
        && !args.changed
        && args
            .files
            .iter()
            .all(|target| query_file_language(target) == Some(LanguageId::Datadog))
}

/// An I/O error in the words the operating system gives (`os_problem`), for
/// the live check of a query file.
pub(crate) fn read_problem(error: &std::io::Error) -> String {
    os_problem(error)
}

/// `OPENTIDE_QUERY_CHECK_TIMEOUT`: the check timeout when `--check-timeout`
/// gives none (`CHECK_TIMEOUT_ENV`).
pub const CHECK_TIMEOUT_ENV: &str = "OPENTIDE_QUERY_CHECK_TIMEOUT";

/// What a `--live` run that names no `--platform` answers: a live check
/// reads one platform's tenants, so the run is refused (exit 2,
/// `usage_missing_option`). The result's own keys are the live check's, in
/// the same order.
pub fn live_without_platform() -> CommandResult {
    let mut result = CommandResult::failed(
        "--live checks one platform's tenants: pass --platform",
        ExitCode::Usage,
    );
    result.failure = FailureDetail {
        code: Some(code::USAGE_MISSING_OPTION.to_owned()),
        argument: Some("--platform".to_owned()),
        suggestion: None,
    };
    result.data = Object::from([
        ("platform".to_owned(), Json::Null),
        ("mode".to_owned(), Json::str("live")),
        ("supported".to_owned(), Json::Bool(true)),
    ]);
    result
}

/// One checked query: the rule or query file it is in, as shown and on disk.
struct Check {
    /// The file on disk.
    file_path: PathBuf,
    /// As the result shows it.
    path: String,
    query: CheckedQuery,
}

/// Logs the object files the workspace's index could not load
/// (`malformed_object_yaml`, `unreadable_object_file`,
/// `missing_identifier_from_model`), when a run reads the rules folder and
/// before it selects its rules.
fn log_load_errors(ws: &Workspace, cwd: &Path) {
    let cwd = OsFs.resolve(cwd);
    for error in &ws.index().load_errors {
        if error.code == opentide_workspace::index::MISSING_UUID {
            tracing::error!(
                file = %error.path.display(),
                "missing_identifier_from_model"
            );
            continue;
        }
        let shown = OsFs.resolve(&error.path).strip_prefix(&cwd).map_or_else(
            |_| error.path.to_string_lossy().into_owned(),
            opentide_workspace::index::posix,
        );
        if error.failure == Some(opentide_workspace::load::FailureKind::Unreadable) {
            tracing::error!(path = %shown, error = %error.error, "unreadable_object_file");
        } else {
            tracing::error!(path = %shown, error = %error.error, "malformed_object_yaml");
        }
    }
}

/// The changed rule files, with the warning a
/// checkout without commits, a push that read only its last commit, or
/// uncommitted rules the scope leaves out give; `Err` with the run's message
/// and exit code.
fn changed_scope(
    root: &Path,
    rules: &Path,
    folder: &str,
    cwd: &Path,
    env: &Env,
) -> Result<(Scope, Option<String>), opentide_compile::dry_run::ScopeError> {
    let lookup = |name: &str| env.get(name).map(str::to_owned);
    let workspace = OsFs.resolve(root);
    let source = opentide_compile::git::diff_source(&lookup);
    let (changed, note) = opentide_compile::git::changed_paths_noted(
        &workspace, cwd, &lookup, source,
    )
    .map_err(|error| opentide_compile::dry_run::ScopeError {
        exit_code: error.exit_code(),
        message: match error {
            opentide_compile::git::GitError::MissingCheckout(searched) => format!(
                "--changed needs a git checkout; no .git was found from {}",
                searched.display()
            ),
            opentide_compile::git::GitError::Failed(message)
            | opentide_compile::git::GitError::PushBase(message)
            | opentide_compile::git::GitError::Refused(message) => message,
        },
    })?;
    let folder = opentide_compile::git::folder_in_checkout(&workspace, cwd, &lookup, rules, folder);
    let (top, nested) = opentide_compile::git::split_rule_paths(&changed, &folder);
    let files: Vec<std::path::PathBuf> = top
        .iter()
        .filter_map(|path| Path::new(path).file_name().map(|name| rules.join(name)))
        .collect();
    tracing::info!(rules = top.len(), "query_scope_changed");
    let warning = opentide_compile::git::no_commits_warning(&workspace, &lookup, NO_COMMITS_ADVICE)
        .or(note)
        .or_else(|| {
            opentide_compile::git::uncommitted_warning(
                &workspace,
                &lookup,
                &[rules.to_path_buf()],
                false,
                &files,
            )
        });
    Ok((Scope { files, nested }, warning))
}

/// Why a rule file has no query the engine could read: not readable, not
/// UTF-8 or not YAML; `None` when it is YAML.
fn unreadable_rule(
    bytes: Result<Vec<u8>, String>,
) -> Option<(String, Option<usize>, Option<usize>)> {
    let bytes = match bytes {
        Ok(bytes) => bytes,
        Err(problem) => return Some((problem, None, None)),
    };
    let body = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&bytes);
    let text = match std::str::from_utf8(body) {
        Ok(text) => text,
        Err(error) => {
            return Some((
                opentide_workspace::load::not_utf8_problem(body, error.valid_up_to()),
                None,
                None,
            ));
        }
    };
    match opentide_schema::node::load(text) {
        Ok(_) => None,
        Err(error) => Some((
            error.problem,
            error.mark.map(|mark| mark.line()),
            error.mark.map(|mark| mark.column()),
        )),
    }
}

/// An I/O error in the words the operating system gives, without Rust's
/// `(os error N)`.
fn os_problem(error: &std::io::Error) -> String {
    let text = error.to_string();
    match text.rsplit_once(" (os error ") {
        Some((head, _)) if text.ends_with(')') => head.to_owned(),
        _ => text,
    }
}

/// An engine finding as a diagnostic, reported
/// as `--queries` says: an error, or a warning with a note. A finding that is
/// a warning of its own ([`Finding::is_validate_warning`]: a Splunk macro call
/// the workspace cannot resolve) stays a warning, with no note.
fn engine_diagnostic(
    finding: &Finding,
    file_path: &Path,
    path: &str,
    queries: QueriesMode,
) -> Diagnostic {
    let own = finding.is_validate_warning();
    let warn = own || queries == QueriesMode::Warn;
    let mut diagnostic = Diagnostic::new(
        &finding.code,
        if warn {
            Severity::Warning
        } else {
            Severity::Error
        },
        &finding.message,
    );
    diagnostic.path = Some(path.to_owned());
    diagnostic.file_path = Some(file_path.to_path_buf());
    diagnostic.line = Some(finding.line);
    diagnostic.column = Some(finding.column);
    diagnostic.end_column = Some(finding.end_column);
    diagnostic.end_line = (finding.end_line != finding.line).then_some(finding.end_line);
    diagnostic.field_path.clone_from(&finding.field_path);
    diagnostic.help = Some(crate::queries::engine_help(
        &finding.code,
        finding.suggestion.as_deref(),
    ));
    if warn && !own {
        diagnostic
            .notes
            .push(("note".to_owned(), REPORTED_AS_WARNING_NOTE.to_owned()));
    }
    diagnostic
}

/// A diagnostic as the result lists it.
pub fn diagnostic_json(item: &Diagnostic) -> Json {
    let number = |value: Option<usize>| value.map_or(Json::Null, Json::from);
    let fix = item.fix.as_ref().map_or(Json::Null, |fix| {
        Json::object([
            ("safe", Json::Bool(fix.safe)),
            (
                "edits",
                Json::Array(
                    fix.edits
                        .iter()
                        .map(|edit| {
                            Json::object([
                                ("line", Json::from(edit.line)),
                                ("column", Json::from(edit.column)),
                                ("end_line", Json::from(edit.last_line())),
                                ("end_column", Json::from(edit.end_column)),
                                ("replacement", Json::str(&edit.replacement)),
                            ])
                        })
                        .collect(),
                ),
            ),
        ])
    });
    Json::object([
        ("code", Json::str(&item.code)),
        ("severity", Json::str(item.severity.as_str())),
        ("message", Json::str(&item.message)),
        ("object_uuid", Json::opt_str(item.object_uuid.clone())),
        (
            "field_path",
            Json::Array(item.field_path.iter().map(Json::str).collect()),
        ),
        ("path", Json::opt_str(item.path.clone())),
        ("line", number(item.line)),
        ("column", number(item.column)),
        ("end_line", number(item.last_line())),
        ("end_column", number(item.end_column)),
        ("help", Json::opt_str(item.help.clone())),
        ("fix", fix),
        ("explain", Json::Str(item.explain())),
    ])
}

/// `count noun` (`plural`).
fn plural(count: usize, noun: &str) -> String {
    super::counted(count, noun)
}

/// The outcome line and its kind when the status does not say it
/// (`findings_outcome`).
fn findings_outcome(
    errors: usize,
    warnings: usize,
    notes: usize,
    (error_files, warning_files): (usize, usize),
    checked: &str,
    failed: bool,
) -> (String, Option<OutcomeKind>) {
    let sep = " · ";
    if errors > 0 || warnings > 0 {
        let (counted, files) = if errors > 0 {
            (plural(errors, "error"), error_files)
        } else {
            (plural(warnings, "warning"), warning_files)
        };
        let place = if files > 0 {
            format!(" in {}", plural(files, "file"))
        } else {
            String::new()
        };
        let line = format!("{counted}{place}{sep}{checked} checked");
        return (line, (!failed).then_some(OutcomeKind::Warning));
    }
    let clean = format!("{checked} valid");
    if notes > 0 {
        return (format!("{clean}{sep}{}", plural(notes, "note")), None);
    }
    (clean, None)
}

/// The refusal for options that cannot check a query offline, if there is
/// one.
fn refuse_platform(args: &Args, platform: Option<&str>) -> Option<Report> {
    // A rule block is a platform's: there is no rule to check a query file
    // as without one (#1993), and no silent fallback to a search.
    if args.position == Some(QueryPosition::Rule) && platform.is_none() {
        let mut report = refused(
            platform,
            "--position rule checks a query as a platform's rule block checks its own: pass \
             --platform",
            ExitCode::Usage,
            code::USAGE_MISSING_OPTION,
        );
        if let Some(failure) = &mut report.outcome.failure {
            failure.argument = Some("--platform".into());
        }
        return Some(report);
    }
    let name = platform?;
    if offline_languages(name).is_some() {
        return None;
    }
    if !live_query_platforms().contains(&name) {
        let mut report = Report::failed(
            COMMAND,
            ExitCode::Failure,
            Failure::new(
                super::COMMAND_FAILED,
                format!("query validation not supported for {name}"),
            ),
        );
        report.outcome.data = Object::from([
            ("platform".into(), Json::str(name)),
            ("valid".into(), Json::Null),
            ("supported".into(), Json::Bool(false)),
        ]);
        return Some(report);
    }
    let mut report = refused(
        platform,
        &format!(
            "{name} queries are checked on the tenant only; the offline engine does not \
             parse them. Re-run with --live."
        ),
        ExitCode::Usage,
        code::USAGE_MISSING_OPTION,
    );
    if let Some(failure) = &mut report.outcome.failure {
        failure.argument = Some("--live".into());
    }
    Some(report)
}

/// The refusal for `--file` query files and `--position` that cannot be
/// checked, if there is one.
fn refuse_query_files(
    args: &Args,
    cx: &Context<'_>,
    platform: Option<&str>,
    query_files: &[&String],
) -> Option<Report> {
    // A rule block's query is checked as a rule by where it sits: the
    // position says where a query file's will.
    if args.position.is_some() && query_files.is_empty() {
        let mut report = refused(
            platform,
            "--position says where a --file query will sit; a rule's own queries are checked as \
             its blocks check them",
            ExitCode::Usage,
            code::USAGE_ERROR,
        );
        if let Some(failure) = &mut report.outcome.failure {
            failure.argument = Some("--position".into());
        }
        return Some(report);
    }
    if args.changed && !query_files.is_empty() {
        return Some(scope_refused(
            platform,
            "--changed cannot be combined with --file or --uuid",
            ExitCode::Usage,
        ));
    }
    let missing: Vec<String> = query_files
        .iter()
        .filter(|target| !cx.cwd.join(target).is_file())
        .map(|target| (*target).clone())
        .collect();
    if !missing.is_empty() {
        let mut report = scope_refused(
            platform,
            &format!("No such query file: {}", missing.join(", ")),
            ExitCode::Usage,
        );
        report.outcome.data.insert(
            "unmatched".to_owned(),
            Json::Array(missing.iter().map(Json::str).collect()),
        );
        return Some(report);
    }
    let name = platform?;
    let languages = offline_languages(name).unwrap_or_default();
    let other: Vec<String> = query_files
        .iter()
        .filter_map(|target| {
            let language = query_file_language_on(target, platform)?.as_str();
            (!languages.contains(&language)).then(|| format!("{target} ({language})"))
        })
        .collect();
    if other.is_empty() {
        return None;
    }
    let mut report = scope_refused(
        platform,
        &format!(
            "--platform {name} checks {}: not {}",
            languages.join(", "),
            other.join(", ")
        ),
        ExitCode::Usage,
    );
    if let Some(failure) = &mut report.outcome.failure {
        failure.argument = Some("--file".into());
    }
    Some(report)
}

/// The rule files whose queries a run checks, and how it says so.
struct RuleScope {
    files: Vec<PathBuf>,
    label: Option<&'static str>,
    warnings: Vec<String>,
}

/// The scope: every rule file directly in the rules folder, or those the
/// flags select. Reading the rules folder reads the workspace, whose files
/// that do not load are logged.
fn rule_scope(
    args: &Args,
    cx: &Context<'_>,
    platform: Option<&str>,
    ws: &Workspace,
    rule_targets: &[String],
) -> Result<RuleScope, Box<Report>> {
    let root = ws.root().to_path_buf();
    let fs = ws.fs().as_ref();
    let mut scope = RuleScope {
        files: Vec::new(),
        label: Some("selected"),
        warnings: Vec::new(),
    };
    if args.changed && (!rule_targets.is_empty() || !args.uuids.is_empty()) {
        return Err(Box::new(scope_refused(
            platform,
            "--changed cannot be combined with --file or --uuid",
            ExitCode::Usage,
        )));
    }
    log_load_errors(ws, cx.cwd);
    let (rules_dir, folder) = opentide_compile::dry_run::rules_folder(ws);
    let local = opentide_compile::plan::local_scope(fs, &rules_dir, &folder);
    if args.changed {
        match changed_scope(&root, &rules_dir, &folder, cx.cwd, cx.env) {
            Ok((selected, warning)) => {
                scope.files = selected.files;
                scope.label = Some("changed");
                scope.warnings.extend(warning);
            }
            Err(error) => {
                return Err(Box::new(scope_refused(
                    platform,
                    &error.message,
                    ExitCode::of_service(error.exit_code),
                )));
            }
        }
    } else if !rule_targets.is_empty() || !args.uuids.is_empty() {
        let request = opentide_compile::dry_run::Request {
            files: rule_targets.to_vec(),
            uuids: args.uuids.clone(),
            cwd: cx.cwd.to_path_buf(),
            ..Default::default()
        };
        let (selected, unmatched) =
            opentide_compile::dry_run::selected_scope(fs, ws, &local, &request, cx.cwd);
        if !unmatched.is_empty() {
            let mut report = scope_refused(
                platform,
                &format!(
                    "No rule file directly in {folder} matched: {}",
                    unmatched.join(", ")
                ),
                ExitCode::Failure,
            );
            report.outcome.data.insert(
                "unmatched".to_owned(),
                Json::Array(unmatched.iter().map(Json::str).collect()),
            );
            return Err(Box::new(report));
        }
        scope.files = selected.files;
    } else {
        scope.files = local.files;
        scope.label = None;
    }
    Ok(scope)
}

/// The queries the engine checks in rule files, and the files it cannot
/// read.
struct RuleChecks {
    checks: Vec<Check>,
    unreadable: Vec<Diagnostic>,
}

/// Each rule file's queries of the `wanted` platforms, its blocks' and its hunts'
/// (`response.procedure.searches[]`), checked.
fn check_rule_files(
    fs: &dyn opentide_workspace::FileSystem,
    profiles: &Profiles,
    rule_files: &[PathBuf],
    root: &Path,
    wanted: &[&str],
) -> RuleChecks {
    let mut checks: Vec<Check> = Vec::new();
    let mut unreadable: Vec<Diagnostic> = Vec::new();
    // The engines analyse the files on every core, as `validate` has them do;
    // what they found is then gathered in the files' order.
    let checked: Vec<_> = rule_files
        .par_iter()
        .map(|file| {
            crate::app::catch_panic(|| {
                let bytes = fs.read(file).map_err(|error| os_problem(&error));
                let found = bytes
                    .as_ref()
                    .ok()
                    .and_then(|bytes| crate::queries::decode(bytes).ok())
                    .map(|text| profiles.check_object_alone(&text))
                    .unwrap_or_default();
                // The bytes only say why a file has no query: not kept for the rest.
                let bytes = found.is_empty().then_some(bytes);
                (bytes, found)
            })
        })
        .collect();
    for (file, checked) in rule_files.iter().zip(checked) {
        // A panic is the first file's, as if they were read one by one, and
        // the crash report says where it was.
        let (bytes, found) = checked.unwrap_or_else(|caught| caught.resume());
        let path = relative_path(file, Some(root));
        if let Some(bytes) = bytes {
            // The engine finds no query in a file it cannot parse: say which.
            if let Some((problem, line, column)) = unreadable_rule(bytes) {
                let mut item = Diagnostic::new(
                    "yaml_parse",
                    Severity::Error,
                    &format!("cannot check this file's queries: {problem}"),
                );
                item.path = Some(path.clone());
                item.file_path = Some(file.clone());
                item.line = line;
                item.column = column;
                item.end_column = column.map(|column| column + 1);
                item.help = Some(UNREADABLE_HELP.to_owned());
                unreadable.push(item);
            }
            continue;
        }
        for query in found {
            // `platform` is the block's key or a hunt's `system`; the engine reads a hunt only
            // when its `system` is one of those keys.
            if query.placeholder || !wanted.contains(&query.platform.as_str()) {
                continue;
            }
            checks.push(Check {
                file_path: file.clone(),
                path: path.clone(),
                query,
            });
        }
    }
    RuleChecks { checks, unreadable }
}

/// Each `--file` query file checked as `args` say, its check pushed to
/// `checks`; what could not be read, one line each.
fn check_query_files(
    args: &Args,
    cx: &Context<'_>,
    platform: Option<&str>,
    query_files: &[&String],
    profiles: &Profiles,
    checks: &mut Vec<Check>,
    root: &Path,
) -> Vec<String> {
    let mut cannot_read = Vec::new();
    for target in query_files {
        let file_path = cx.cwd.join(target);
        let shown = {
            let inside = std::fs::canonicalize(&file_path)
                .ok()
                .zip(std::fs::canonicalize(root).ok())
                .is_some_and(|(file, root)| file.starts_with(root));
            if inside {
                relative_path(&file_path, Some(root))
            } else {
                target.replace('\\', "/")
            }
        };
        let problem = match opentide_workspace::read_bounded(&file_path) {
            Err(error) => Some(os_problem(&error)),
            Ok(bytes) => match crate::queries::decode(&bytes) {
                Err(error) => {
                    let body = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&bytes);
                    Some(opentide_workspace::load::not_utf8_problem(
                        body,
                        error.valid_up_to(),
                    ))
                }
                Ok(text) if text.trim().is_empty() => Some("it holds no query".to_owned()),
                Ok(text) => {
                    let Some(language) = query_file_language_on(target, platform) else {
                        continue;
                    };
                    let platform = platform.filter(|name| {
                        offline_languages(name)
                            .is_some_and(|languages| languages.contains(&language.as_str()))
                    });
                    let findings = profiles.check_query(
                        &text,
                        language,
                        platform,
                        None,
                        args.position.unwrap_or_default(),
                    );
                    checks.push(Check {
                        file_path: file_path.clone(),
                        path: shown.clone(),
                        query: CheckedQuery {
                            platform: platform.unwrap_or_default().to_owned(),
                            language: language.as_str().to_owned(),
                            field_path: Vec::new(),
                            line: 1,
                            column: 1,
                            placeholder: false,
                            findings,
                        },
                    });
                    None
                }
            },
        };
        if let Some(problem) = problem {
            cannot_read.push(format!("{target}: {problem}"));
        }
    }
    cannot_read
}

/// The data every offline report starts with.
fn offline_base(platform: Option<&str>) -> Object {
    Object::from([
        (
            "platform".into(),
            Json::opt_str(platform.map(str::to_owned)),
        ),
        ("mode".into(), Json::str("offline")),
        ("supported".into(), Json::Bool(true)),
    ])
}

/// `scope` in a report's data, when the run was scoped.
fn scoped(data: &mut Object, label: Option<&str>) {
    if let Some(label) = label {
        data.insert("scope".into(), Json::str(label));
    }
}

/// What a run checked, before its report.
struct Checked {
    checks: Vec<Check>,
    unreadable: Vec<Diagnostic>,
    warnings: Vec<String>,
    scope_label: Option<&'static str>,
    stderr_first: String,
}

/// The report of a run that found no query to check.
fn nothing_checked(platform: Option<&str>, checked: Checked) -> Report {
    let target = platform.map_or_else(String::new, |name| format!("{name} "));
    let place = match checked.scope_label {
        None => "",
        Some("changed") => "changed ",
        Some(_) => "selected ",
    };
    let message = format!("No {place}rule has a {target}query the engine checks");
    let mut data = offline_base(platform);
    data.insert("queries_validated".into(), Json::from(0usize));
    scoped(&mut data, checked.scope_label);
    let mut report = Report::completed(COMMAND, data);
    report.outcome.status = Status::Skipped;
    report.outcome.message = message;
    report.outcome.summary = Object::from([
        ("queries".into(), Json::from(0usize)),
        ("files".into(), Json::from(0usize)),
    ]);
    report.warnings = checked.warnings;
    report.stderr_first = checked.stderr_first;
    report
}

/// The findings of a run, counted.
struct Tally {
    errors: usize,
    warnings: usize,
    notes: usize,
    error_files: usize,
    warning_files: usize,
}

impl Tally {
    /// Counts `diagnostics` by severity, and the files with an error or a
    /// warning.
    fn of(diagnostics: &[Diagnostic]) -> Self {
        let count_of = |severity: Severity| {
            diagnostics
                .iter()
                .filter(|item| item.severity == severity)
                .count()
        };
        let files_with = |severity: Severity| {
            diagnostics
                .iter()
                .filter(|item| item.severity == severity)
                .filter_map(|item| item.path.as_deref())
                .filter(|path| !path.is_empty())
                .collect::<std::collections::BTreeSet<_>>()
                .len()
        };
        Self {
            errors: count_of(Severity::Error),
            warnings: count_of(Severity::Warning),
            notes: count_of(Severity::Note),
            error_files: files_with(Severity::Error),
            warning_files: files_with(Severity::Warning),
        }
    }
}

/// The data of a report that checked `checks`.
fn queries_data(
    platform: Option<&str>,
    checks: &[Check],
    diagnostics: &[Diagnostic],
    scope_label: Option<&str>,
) -> Object {
    let mut platforms: Vec<&str> = checks
        .iter()
        .map(|check| check.query.platform.as_str())
        .filter(|name| !name.is_empty())
        .collect();
    platforms.sort_unstable();
    platforms.dedup();
    let mut data = offline_base(platform);
    data.insert(
        "platforms".into(),
        Json::Array(platforms.iter().map(|name| Json::str(*name)).collect()),
    );
    data.insert("queries_validated".into(), Json::from(checks.len()));
    data.insert(
        "queries".into(),
        Json::Array(
            checks
                .iter()
                .map(|check| {
                    Json::object([
                        ("path", Json::str(&check.path)),
                        (
                            "platform",
                            Json::opt_str(
                                Some(check.query.platform.clone()).filter(|name| !name.is_empty()),
                            ),
                        ),
                        ("language", Json::str(&check.query.language)),
                        (
                            "field_path",
                            Json::Array(check.query.field_path.iter().map(Json::str).collect()),
                        ),
                        ("line", Json::from(check.query.line)),
                        ("column", Json::from(check.query.column)),
                        ("errors", Json::from(check.query.errors())),
                    ])
                })
                .collect(),
        ),
    );
    data.insert(
        "diagnostics".into(),
        Json::Array(diagnostics.iter().map(diagnostic_json).collect()),
    );
    data.insert(
        "engine".into(),
        Json::object([("engine", Json::str(opentide_analysis::VERSION))]),
    );
    scoped(&mut data, scope_label);
    data
}

/// The failing run's next steps: what to read, and the same check again.
fn rerun_actions(args: &Args, queries: QueriesMode, diagnostics: &[Diagnostic]) -> Vec<NextAction> {
    let mut next = Vec::new();
    let first = diagnostics
        .iter()
        .find(|item| item.severity == Severity::Error)
        .or_else(|| diagnostics.first());
    if let Some(first) = first {
        next.push(NextAction::new(first.explain(), "how to fix it"));
    }
    next.push(NextAction::new(rerun(args, queries), "check again"));
    next
}

/// The report of a run that checked queries: its findings, as data and, in
/// the text modes, as frames.
fn findings_report(
    args: &Args,
    cx: &Context<'_>,
    platform: Option<&str>,
    queries: QueriesMode,
    checked: Checked,
) -> Report {
    let Checked {
        checks,
        unreadable,
        warnings,
        scope_label,
        stderr_first,
    } = checked;
    let rejected: Vec<Diagnostic> = checks
        .iter()
        .flat_map(|check| {
            check
                .query
                .findings
                .iter()
                .filter(|finding| {
                    finding.severity == EngineSeverity::Error || finding.is_validate_warning()
                })
                .map(|finding| engine_diagnostic(finding, &check.file_path, &check.path, queries))
        })
        .collect();
    let mut diagnostics = unreadable;
    diagnostics.extend(rejected);
    let tally = Tally::of(&diagnostics);
    let files: std::collections::BTreeSet<&Path> = checks
        .iter()
        .map(|check| check.file_path.as_path())
        .collect();
    let summary = Object::from([
        ("queries".into(), Json::from(checks.len())),
        ("files".into(), Json::from(files.len())),
        ("errors".into(), Json::from(tally.errors)),
        ("warnings".into(), Json::from(tally.warnings)),
        ("notes".into(), Json::from(tally.notes)),
        ("error_files".into(), Json::from(tally.error_files)),
        ("warning_files".into(), Json::from(tally.warning_files)),
    ]);
    let failed = tally.errors > 0 || (args.strict && tally.warnings > 0);
    let count = checks.len();
    let counted = format!("{count} {}", if count == 1 { "query" } else { "queries" });
    let (outcome_line, outcome_kind) = findings_outcome(
        tally.errors,
        tally.warnings,
        tally.notes,
        (tally.error_files, tally.warning_files),
        &counted,
        failed,
    );
    let data = queries_data(platform, &checks, &diagnostics, scope_label);
    let mut report = Report::completed(COMMAND, data);
    report.outcome.status = if failed {
        Status::Failed
    } else {
        Status::Passed
    };
    report.outcome.message = if failed {
        "Queries rejected offline".to_owned()
    } else {
        format!("{counted} valid")
    };
    report.outcome.summary = summary;
    if failed {
        report.outcome.exit_code = ExitCode::Failure;
        report.outcome.failure = Some(Failure::new(ISSUES_FOUND, report.outcome.message.clone()));
        report.outcome.next_actions = rerun_actions(args, queries, &diagnostics);
    }
    report.warnings = warnings;
    report.outcome_line = Some(outcome_line.clone());
    report.outcome_kind = outcome_kind;
    report.stderr_first = stderr_first;
    let terminal = cx.terminal;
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
    let mut body = vec![Block::Raw(text)];
    let kind = match outcome_kind {
        Some(OutcomeKind::Warning) => "warning",
        _ => findings::kind_name(report.outcome.status.as_str(), !failed),
    };
    let published = findings::publish(
        &diagnostics,
        COMMAND,
        &outcome_line,
        kind,
        terminal.mode,
        cx.env,
        cx.cwd,
    );
    if !published.is_empty() {
        body.push(Block::Raw(published));
    }
    report.body = body;
    terminal.hidden_notes_step(&mut report.outcome.next_actions, hidden);
    report
}

/// `opentide validate query`, offline. A `--live` run never reaches it: the
/// command line runs it (`App::validate_query_live`, or [`plugin_live`] on
/// a platform plugin).
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    if let Some(report) = refuse(args) {
        return report;
    }
    let platform = args.platform.as_deref();
    let queries = args.queries.unwrap_or_default();
    if let Some(report) = refuse_platform(args, platform) {
        return report;
    }
    let query_files: Vec<&String> = args
        .files
        .iter()
        .filter(|target| reads_as_query_file(target, platform, cx.cwd))
        .collect();
    let rule_targets: Vec<String> = args
        .files
        .iter()
        .filter(|target| !reads_as_query_file(target, platform, cx.cwd))
        .cloned()
        .collect();
    if let Some(report) = refuse_query_files(args, cx, platform, &query_files) {
        return report;
    }
    let (_, root_options) = placement(cx.repo, cx.env, cx.cwd);
    let ws = match super::open_for(COMMAND, root_options) {
        Ok(ws) => ws,
        Err(report) => return *report,
    };
    let root = ws.root().to_path_buf();
    let fs = ws.fs().as_ref();
    let wanted: Vec<&str> = match platform {
        Some(name) => vec![name],
        None => offline_query_languages()
            .into_iter()
            .map(|(name, _)| name)
            .collect(),
    };
    let mut scope = RuleScope {
        files: Vec::new(),
        label: Some("selected"),
        warnings: Vec::new(),
    };
    if !rule_targets.is_empty() || !args.uuids.is_empty() || args.changed || query_files.is_empty()
    {
        scope = match rule_scope(args, cx, platform, &ws, &rule_targets) {
            Ok(scope) => scope,
            Err(report) => return *report,
        };
    }
    // The workspace's datasets apply to the rules' queries and to the query
    // files'.
    let profiles = Profiles::install(fs, Some(&root));
    let RuleChecks {
        mut checks,
        unreadable,
    } = check_rule_files(fs, &profiles, &scope.files, &root, &wanted);
    let cannot_read = check_query_files(
        args,
        cx,
        platform,
        &query_files,
        &profiles,
        &mut checks,
        &root,
    );
    if !cannot_read.is_empty() {
        let message = format!("Cannot check {}", cannot_read.join("; "));
        let mut report = Report::error(COMMAND, message);
        report.outcome.data = offline_base(platform);
        return report;
    }
    let progress = crate::render::progress::Progress::from_env(cx.env);
    let stderr_first = if progress.enabled() {
        crate::render::progress::event_line(&crate::render::progress::progress_event(
            "queries",
            checks.len(),
            Some(checks.len()),
        ))
    } else {
        String::new()
    };
    let empty = checks.is_empty() && unreadable.is_empty();
    let checked = Checked {
        checks,
        unreadable,
        warnings: scope.warnings,
        scope_label: scope.label,
        stderr_first,
    };
    if empty {
        return nothing_checked(platform, checked);
    }
    findings_report(args, cx, platform, queries, checked)
}

/// The command line that checks the same queries again, quoted as a shell
/// reads it.
fn rerun(args: &Args, queries: QueriesMode) -> String {
    let mut words: Vec<String> = vec!["opentide".into(), "validate".into(), "query".into()];
    if let Some(platform) = &args.platform {
        words.extend(["--platform".into(), platform.clone()]);
    }
    if args.changed {
        words.push("--changed".into());
    }
    for target in &args.files {
        words.extend(["--file".into(), target.clone()]);
    }
    for target in &args.uuids {
        words.extend(["--uuid".into(), target.clone()]);
    }
    if queries != QueriesMode::Error {
        words.extend([
            "--queries".into(),
            super::validate::queries_name(queries).to_owned(),
        ]);
    }
    if args.strict {
        words.push("--strict".into());
    }
    opentide_core::text::shell_line(words.iter().map(String::as_str))
}

#[cfg(test)]
mod tests {
    use opentide_workspace::fs::{DirEntry, EntryKind};

    use super::*;

    #[test]
    fn query_files_are_known_by_their_extension_in_any_case() {
        assert_eq!(query_file_language("a/b.KQL"), Some(LanguageId::Kql));
        assert_eq!(query_file_language("x.kuery"), Some(LanguageId::Kuery));
        assert_eq!(query_file_language("x.cql"), Some(LanguageId::Cql));
        assert!(!is_query_file("rule.yaml"));
        assert!(!is_query_file("kql"));
        assert!(!is_query_file("x.sql"));
    }

    #[test]
    fn a_yaml_file_is_a_query_file_only_when_it_reads_as_sigma() {
        let dir = tempfile::tempdir().unwrap();
        let sigma = "title: t\nlogsource:\n  a: b\ndetection:\n  c: d\n";
        let reads = |text: &str| {
            std::fs::write(dir.path().join("q.yaml"), text).unwrap();
            reads_as_query_file("q.yaml", Some("harfanglab"), dir.path())
        };
        assert!(reads(sigma));
        // Neither Sigma nor a Tide object.
        assert!(!reads("title: t\n"));
        // A Tide object, whatever keys it has.
        assert!(!reads(&format!("metadata:\n  schema: rule::1.0\n{sigma}")));
    }

    #[test]
    fn offline_options_that_choose_tenants_are_refused() {
        let failure = |args: &Args| {
            let report = refuse(args).unwrap();
            assert_eq!(report.outcome.exit_code, ExitCode::Usage);
            report.outcome.failure.unwrap()
        };
        let strategy = Args {
            strategies: vec!["PREVIEW".into()],
            ..Args::default()
        };
        assert_eq!(failure(&strategy).argument.as_deref(), Some("--strategy"));
        let wide = Args {
            wide: true,
            ..Args::default()
        };
        assert_eq!(failure(&wide).argument.as_deref(), Some("--wide"));
        let timeout = Args {
            check_timeout: Some("3".into()),
            ..Args::default()
        };
        assert_eq!(
            failure(&timeout).argument.as_deref(),
            Some("--check-timeout")
        );
        let off = Args {
            queries: Some(QueriesMode::Off),
            ..Args::default()
        };
        assert_eq!(failure(&off).code, code::USAGE_ERROR);
        let plan = Args {
            plan: Some("x".into()),
            ..Args::default()
        };
        assert_eq!(failure(&plan).code, code::USAGE_INVALID_VALUE);
        assert!(refuse(&Args::default()).is_none());
    }

    /// A plugin's live check refuses a usage error first, as every `--live`
    /// run does, before any plugin is called.
    #[test]
    fn a_plugin_live_run_refuses_a_usage_error_first() {
        let report = plugin_live(
            &Args {
                live: true,
                strict: true,
                ..Args::default()
            },
            "acme_plugin",
            &Context {
                repo: None,
                env: &Env::default(),
                cwd: Path::new("/nonexistent"),
                terminal: &Terminal::plain(crate::mode::Mode::Json),
                proxy: None,
                interrupted: &|| false,
            },
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        let failure = report.outcome.failure.unwrap();
        assert_eq!(failure.code, code::USAGE_ERROR);
        assert_eq!(failure.argument.as_deref(), Some("--strict"));
    }

    /// `--live` takes `.datadog` files on their own with `--platform
    /// datadog`: Logs Search checks them (#3416). Any other query file, or
    /// one mixed with a rule's scope, is checked offline.
    #[test]
    fn only_datadog_files_alone_are_checked_live() {
        let live = |platform: &str, files: &[&str], uuids: &[&str], changed: bool| Args {
            platform: Some(platform.to_owned()),
            live: true,
            files: files.iter().map(|file| (*file).to_owned()).collect(),
            uuids: uuids.iter().map(|uuid| (*uuid).to_owned()).collect(),
            changed,
            ..Args::default()
        };
        let env = Env::default();
        let message = |args: &Args| {
            live_usage(args, &env).map(|report| {
                let failure = report.outcome.failure.unwrap();
                assert_eq!(failure.argument.as_deref(), Some("--file"));
                failure.message
            })
        };
        for args in [
            live("datadog", &["a.datadog"], &[], false),
            live("datadog", &["a.DATADOG", "b/c.datadog"], &[], false),
        ] {
            assert!(live_searches(&args));
            assert_eq!(message(&args), None);
        }
        let mixed = "a query file is checked offline: --live sends the queries of rules to \
                     tenants, and a Datadog tenant's Logs Search checks .datadog files on their \
                     own (no rule file, --uuid or --changed with them)";
        for args in [
            live("datadog", &["a.datadog", "rule.yaml"], &[], false),
            live("datadog", &["a.datadog"], &["u"], false),
            live("datadog", &["a.datadog"], &[], true),
            live("datadog", &["a.kql"], &[], false),
        ] {
            assert!(!live_searches(&args));
            assert_eq!(message(&args).as_deref(), Some(mixed));
        }
        let elsewhere = live("splunk", &["a.datadog"], &[], false);
        assert!(!live_searches(&elsewhere));
        assert_eq!(
            message(&elsewhere).as_deref(),
            Some("a query file is checked offline: --live sends the queries of rules to tenants")
        );
        // Rules alone are not searches.
        assert!(!live_searches(&live("datadog", &["rule.yaml"], &[], false)));
        assert!(!live_searches(&live("datadog", &[], &[], false)));
    }

    #[test]
    fn outcome_lines_count_what_was_found() {
        assert_eq!(
            findings_outcome(0, 0, 0, (0, 0), "7 queries", false),
            ("7 queries valid".to_owned(), None)
        );
        assert_eq!(
            findings_outcome(0, 0, 2, (0, 0), "1 query", false),
            ("1 query valid · 2 notes".to_owned(), None)
        );
        assert_eq!(
            findings_outcome(3, 1, 0, (2, 1), "9 queries", true),
            ("3 errors in 2 files · 9 queries checked".to_owned(), None)
        );
        assert_eq!(
            findings_outcome(0, 1, 0, (0, 1), "9 queries", false),
            (
                "1 warning in 1 file · 9 queries checked".to_owned(),
                Some(OutcomeKind::Warning)
            )
        );
        assert_eq!(findings_outcome(0, 1, 0, (0, 0), "9 queries", true).1, None);
    }

    #[test]
    fn the_rerun_keeps_the_scope_and_quotes_it() {
        let args = Args {
            platform: Some("splunk".into()),
            files: vec!["my rules/a.yaml".into()],
            uuids: vec!["u".into()],
            strict: true,
            ..Args::default()
        };
        assert_eq!(
            rerun(&args, QueriesMode::Warn),
            "opentide validate query --platform splunk --file 'my rules/a.yaml' --uuid u \
             --queries warn --strict"
        );
        assert_eq!(
            rerun(&Args::default(), QueriesMode::Error),
            "opentide validate query"
        );
        let changed = Args {
            changed: true,
            ..Args::default()
        };
        assert_eq!(
            rerun(&changed, QueriesMode::Error),
            "opentide validate query --changed"
        );
    }

    #[test]
    fn unreadable_rule_files_say_why() {
        assert_eq!(unreadable_rule(Ok(b"a: 1\n".to_vec())), None);
        let (problem, line, column) = unreadable_rule(Ok(b"a: [1\n".to_vec())).unwrap();
        assert!(!problem.is_empty());
        assert!(line.is_some() && column.is_some());
        let (problem, line, _) = unreadable_rule(Ok(b"a: \xff\n".to_vec())).unwrap();
        assert!(problem.contains("not UTF-8"), "{problem}");
        assert_eq!(line, None);
        assert_eq!(
            unreadable_rule(Err("gone".into())),
            Some(("gone".into(), None, None))
        );
        // The OS's own words, which differ by platform: only the
        // `(os error N)` suffix Rust appends is dropped.
        let dir = tempfile::tempdir().unwrap();
        let error = opentide_workspace::read_bounded(dir.path().join("missing.yaml")).unwrap_err();
        let code = error.raw_os_error().unwrap();
        let problem = os_problem(&error);
        assert!(!problem.is_empty());
        assert_eq!(format!("{problem} (os error {code})"), error.to_string());
        assert_eq!(os_problem(&std::io::Error::other("gone")), "gone");
        // The live check of a query file says it in the same words.
        assert_eq!(
            read_problem(&std::io::Error::other("fichier absent (os error 2)")),
            "fichier absent"
        );
        // #1946: words in any script before the suffix.
        assert_eq!(
            os_problem(&std::io::Error::other("fichier é😀 absent (os error 2)")),
            "fichier é😀 absent"
        );
        assert_eq!(
            os_problem(&std::io::Error::other("é (os error 2) 😀")),
            "é (os error 2) 😀"
        );
    }

    #[test]
    fn a_warned_rejection_carries_its_note() {
        let finding = Finding {
            code: "kql_parse_error".into(),
            severity: EngineSeverity::Error,
            message: "KQL syntax error".into(),
            line: 3,
            column: 2,
            end_line: 3,
            end_column: 5,
            field_path: vec!["configurations".into()],
            suggestion: None,
            shown_suggestion: None,
            undeclared: None,
        };
        let error = engine_diagnostic(
            &finding,
            Path::new("/w/a.yaml"),
            "a.yaml",
            QueriesMode::Error,
        );
        assert_eq!(error.severity, Severity::Error);
        assert!(error.notes.is_empty());
        assert_eq!(error.end_line, None);
        let warned = engine_diagnostic(
            &finding,
            Path::new("/w/a.yaml"),
            "a.yaml",
            QueriesMode::Warn,
        );
        assert_eq!(warned.severity, Severity::Warning);
        assert_eq!(warned.notes[0].1, REPORTED_AS_WARNING_NOTE);
        let json = diagnostic_json(&warned);
        assert_eq!(json.get("end_line"), Some(&Json::from(3usize)));
        assert_eq!(
            json.get("explain"),
            Some(&Json::str("opentide explain kql_parse_error"))
        );
    }

    /// A disk whose rules named `boom-*` panic when they are read.
    struct Boom(opentide_workspace::MemoryFs);

    impl opentide_workspace::FileSystem for Boom {
        fn read(&self, path: &Path) -> std::io::Result<Vec<u8>> {
            let name = path.file_name().unwrap().to_string_lossy();
            assert!(!name.starts_with("boom-"), "{name}");
            self.0.read(path)
        }

        fn kind(&self, path: &Path) -> std::io::Result<EntryKind> {
            self.0.kind(path)
        }

        fn read_dir(&self, path: &Path) -> std::io::Result<Vec<DirEntry>> {
            self.0.read_dir(path)
        }

        fn resolve(&self, path: &Path) -> PathBuf {
            self.0.resolve(path)
        }
    }

    /// The files are checked on every core, and reported in their order: the
    /// queries, the files that cannot be read, and the first file's panic.
    #[test]
    fn the_rule_files_checked_at_once_are_reported_in_their_order() {
        let fs = Boom(opentide_workspace::MemoryFs::new());
        let root = Path::new("/ws");
        let name = |at: usize| root.join(format!("{at:03}.yaml"));
        for at in 0..200 {
            let text = if at % 3 == 0 {
                "name: [unclosed\n".to_owned()
            } else {
                format!("configurations:\n  graylog:\n    query: 'a{at}:b'\n")
            };
            fs.0.write(name(at), text);
        }
        let profiles = Profiles::install(&fs, None);
        let run = |files: &[PathBuf]| check_rule_files(&fs, &profiles, files, root, &["graylog"]);
        let files: Vec<PathBuf> = (0..200).map(name).collect();
        let found = run(&files);
        let (broken, whole): (Vec<usize>, Vec<usize>) = (0..200).partition(|at| at % 3 == 0);
        let checked: Vec<PathBuf> = found.checks.into_iter().map(|c| c.file_path).collect();
        assert_eq!(checked, whole.into_iter().map(name).collect::<Vec<_>>());
        let unreadable: Vec<PathBuf> = found
            .unreadable
            .into_iter()
            .filter_map(|item| item.file_path)
            .collect();
        assert_eq!(unreadable, broken.into_iter().map(name).collect::<Vec<_>>());

        let files: Vec<PathBuf> = (0..200)
            .map(|at| root.join(format!("boom-{at:03}.yaml")))
            .collect();
        let caught = crate::app::catch_panic(|| run(&files)).err().unwrap();
        assert!(format!("{caught:?}").contains("boom-000"), "{caught:?}");
    }

    /// A workspace of `files` (path, text).
    fn workspace(files: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        for (path, text) in files {
            let path = dir.path().join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        dir
    }

    /// `validate query` of `args` on the workspace `root`, run from `cwd`.
    fn run_from(args: &Args, root: &Path, cwd: &Path, env: &Env) -> Report {
        let terminal = Terminal::plain(crate::mode::Mode::Plain);
        let never = || false;
        run(
            args,
            &Context {
                repo: Some(root.to_str().unwrap()),
                env,
                cwd,
                terminal: &terminal,
                proxy: None,
                interrupted: &never,
            },
        )
    }

    fn splunk() -> Args {
        Args {
            platform: Some("splunk".into()),
            ..Args::default()
        }
    }

    const SPLUNK_RULE: &str = "name: R\nmetadata:\n  uuid: \
                               00000000-0000-4000-8000-000000000001\n  schema: rule::1.0\n\
                               configurations:\n  splunk:\n    query: index=main\n";

    #[test]
    fn live_options_that_cannot_work_are_usage_errors_that_say_why() {
        let env = Env::from_pairs([(CHECK_TIMEOUT_ENV, "soon")]);
        let timeout = |value: &str| Args {
            check_timeout: Some(value.into()),
            ..Args::default()
        };
        let plan = Args {
            plan: Some("PRODUCTION".into()),
            ..Args::default()
        };
        let off = Args {
            queries: Some(QueriesMode::Off),
            ..Args::default()
        };
        let removed = opentide_compile::strategy::removed_plan_message(Some("PRODUCTION"), true);
        for (args, argument, failure_code, message) in [
            (plan, "--plan", code::USAGE_INVALID_VALUE, removed.as_str()),
            (
                off,
                "--queries",
                code::USAGE_ERROR,
                "--queries off skips the queries check, which is all validate query runs",
            ),
            (
                timeout("0"),
                "--check-timeout",
                code::USAGE_INVALID_VALUE,
                "--check-timeout must be a positive number of seconds, got \"0\"",
            ),
            (
                timeout("inf"),
                "--check-timeout",
                code::USAGE_INVALID_VALUE,
                "--check-timeout must be a positive number of seconds, got \"inf\"",
            ),
            (
                Args::default(),
                CHECK_TIMEOUT_ENV,
                code::USAGE_INVALID_VALUE,
                "OPENTIDE_QUERY_CHECK_TIMEOUT must be a positive number of seconds, got \"soon\"",
            ),
        ] {
            let report = live_usage(&args, &env).unwrap();
            assert_eq!(report.outcome.exit_code, ExitCode::Usage, "{message}");
            let failure = report.outcome.failure.unwrap();
            assert_eq!(
                (
                    failure.code.as_str(),
                    failure.argument.as_deref(),
                    failure.message.as_str()
                ),
                (failure_code, Some(argument), message)
            );
        }
        assert!(live_usage(&timeout(" 2.5 "), &env).is_none());
        assert!(live_usage(&Args::default(), &Env::default()).is_none());
    }

    #[test]
    fn a_platform_the_registry_does_not_hold_has_no_query_check() {
        let dir = workspace(&[]);
        let args = Args {
            platform: Some("acme_siem".into()),
            ..Args::default()
        };
        let report = run_from(&args, dir.path(), dir.path(), &Env::default());
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(
            report.outcome.message,
            "query validation not supported for acme_siem"
        );
        assert_eq!(
            Json::Object(report.outcome.data),
            Json::object([
                ("platform", Json::str("acme_siem")),
                ("valid", Json::Null),
                ("supported", Json::Bool(false)),
            ])
        );
    }

    #[test]
    fn a_workspace_with_no_rule_is_skipped_and_says_so() {
        let dir = workspace(&[]);
        let report = run_from(&splunk(), dir.path(), dir.path(), &Env::default());
        assert_eq!(report.outcome.status, Status::Skipped);
        assert_eq!(
            report.outcome.message,
            "No rule has a splunk query the engine checks"
        );
    }

    #[test]
    fn progress_events_count_the_queries_when_asked_for() {
        let dir = workspace(&[("objects/rules/r.yaml", SPLUNK_RULE)]);
        let env = Env::from_pairs([("OPENTIDE_PROGRESS", "json")]);
        let report = run_from(&splunk(), dir.path(), dir.path(), &env);
        assert_eq!(
            report.stderr_first,
            crate::render::progress::event_line(&crate::render::progress::progress_event(
                "queries",
                1,
                Some(1)
            ))
        );
        let report = run_from(&splunk(), dir.path(), dir.path(), &Env::default());
        assert_eq!(report.stderr_first, "");
    }

    /// `--changed` in CI on a checkout with no commit checks nothing: it fails.
    #[test]
    fn a_changed_run_in_ci_with_no_commit_fails_with_gits_reason() {
        let dir = workspace(&[("objects/rules/r.yaml", SPLUNK_RULE)]);
        // macOS links the temp folder; git names the folder the link leads to.
        let root = dunce::canonicalize(dir.path()).unwrap();
        let init = std::process::Command::new("git")
            .args(["init", "-q"])
            .arg(&root)
            .status()
            .unwrap();
        assert!(init.success());
        let checkout = root.to_str().unwrap().to_owned();
        let env = Env::from_pairs([
            ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
            ("GITHUB_EVENT_NAME".to_owned(), "push".to_owned()),
            ("GITHUB_WORKSPACE".to_owned(), checkout),
        ]);
        let args = Args {
            changed: true,
            ..splunk()
        };
        let report = run_from(&args, &root, &root, &env);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(
            report.outcome.message,
            format!(
                "The git repository at {} has no commits yet",
                root.display()
            )
        );
    }

    /// The load errors logged for `root`, read from `cwd`.
    #[cfg(unix)]
    fn load_log(root: &Path, cwd: &Path) -> Vec<(String, String)> {
        use std::io::Write;
        use std::sync::{Arc, Mutex};
        #[derive(Clone, Default)]
        struct Buffer(Arc<Mutex<Vec<u8>>>);
        impl Write for Buffer {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0.lock().unwrap().extend_from_slice(bytes);
                Ok(bytes.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let env = Env::default();
        let (_, options) = placement(Some(root.to_str().unwrap()), &env, root);
        let ws = super::super::open(options).unwrap();
        crate::logging::keep_callsites_enabled();
        let buffer = Buffer::default();
        let sink: crate::logging::Sink = Arc::new(Mutex::new(buffer.clone()));
        let layer = crate::logging::LogLayer::new(
            crate::logging::Config {
                debug: false,
                quiet: false,
                json_lines: true,
                colour: crate::render::text::Colour::None,
            },
            sink,
            crate::redact::Redactor::new(Vec::new(), Vec::new()),
            String::new,
        );
        tracing::subscriber::with_default(crate::logging::subscriber(layer), || {
            log_load_errors(&ws, cwd);
        });
        let text = String::from_utf8(buffer.0.lock().unwrap().clone()).unwrap();
        text.lines()
            .map(|line| {
                let event: serde_json::Value = serde_json::from_str(line).unwrap();
                let text = |key: &str| event[key].as_str().unwrap().to_owned();
                (text("event"), text("path"))
            })
            .collect()
    }

    /// A rule file that cannot be read is logged apart from one that does not
    /// parse, by its path in the working directory or else in full.
    #[cfg(unix)]
    #[test]
    fn rule_files_that_cannot_be_loaded_are_logged_by_where_they_are() {
        let dir = workspace(&[("objects/rules/broken.yaml", "name: [unclosed\n")]);
        std::os::unix::fs::symlink("loop.yaml", dir.path().join("objects/rules/loop.yaml"))
            .unwrap();
        let elsewhere = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        for (cwd, shown) in [
            (root.clone(), PathBuf::new()),
            (elsewhere.path().to_path_buf(), root.clone()),
        ] {
            let path = |name: &str| {
                shown
                    .join("objects/rules")
                    .join(name)
                    .to_string_lossy()
                    .into_owned()
            };
            let mut logged = load_log(&root, &cwd);
            logged.sort();
            assert_eq!(
                logged,
                [
                    ("malformed_object_yaml".to_owned(), path("broken.yaml")),
                    ("unreadable_object_file".to_owned(), path("loop.yaml")),
                ]
            );
        }
    }

    #[test]
    fn a_diagnostics_fix_is_listed_edit_by_edit() {
        let diagnostic: Diagnostic = serde_json::from_value(serde_json::json!({
            "code": "kql_parse_error",
            "severity": "error",
            "message": "m",
            "field_path": [],
            "notes": [],
            "fix": {"safe": false, "edits": [
                {"line": 2, "column": 3, "end_column": 4, "replacement": "a"},
                {"line": 5, "column": 6, "end_column": 7, "end_line": 8, "replacement": "b"},
            ]},
        }))
        .unwrap();
        let edit = |line: usize, column: usize, end_line: usize, end_column: usize, new: &str| {
            Json::object([
                ("line", Json::from(line)),
                ("column", Json::from(column)),
                ("end_line", Json::from(end_line)),
                ("end_column", Json::from(end_column)),
                ("replacement", Json::str(new)),
            ])
        };
        assert_eq!(
            diagnostic_json(&diagnostic).get("fix"),
            Some(&Json::object([
                ("safe", Json::Bool(false)),
                (
                    "edits",
                    Json::Array(vec![edit(2, 3, 2, 4, "a"), edit(5, 6, 8, 7, "b")])
                ),
            ]))
        );
    }
}

#[cfg(test)]
mod from_cli_tests {
    use clap::Parser as _;
    use opentide_workspace::validate::QueriesMode;

    use super::{Args, refusal};
    use crate::tree::{Cli, RootCommand, ValidateCommand};

    /// `validate … query …`: its refusal, else its run.
    fn parse(words: &[&str]) -> Result<Args, String> {
        let words = std::iter::once("opentide").chain(words.iter().copied());
        match Cli::try_parse_from(words).map(|cli| cli.command) {
            Ok(Some(RootCommand::Validate(validate))) => match &validate.command {
                Some(ValidateCommand::Query(query)) => match refusal(&validate, query) {
                    Some(problem) => Err(problem),
                    None => Ok(Args::from_cli(&validate, query)),
                },
                None => panic!("not validate query"),
            },
            other => panic!("not a validate command: {other:?}"),
        }
    }

    #[test]
    fn a_position_is_read_as_the_place_the_query_is_checked_as() {
        for (word, position) in [
            ("rule", super::QueryPosition::Rule),
            ("search", super::QueryPosition::Search),
        ] {
            let args = parse(&["validate", "query", "--position", word])
                .unwrap_or_else(|problem| panic!("{problem}"));
            assert_eq!(args.position, Some(position), "{word}");
        }
    }

    #[test]
    fn an_option_typed_before_query_is_querys() {
        let args = parse(&[
            "validate",
            "--strict",
            "--queries",
            "warn",
            "--file",
            "a.kql",
            "query",
        ])
        .unwrap_or_else(|problem| panic!("{problem}"));
        assert!(args.strict);
        assert_eq!(args.queries, Some(QueriesMode::Warn));
        assert_eq!(args.files, ["a.kql"]);
    }

    #[test]
    fn query_takes_its_own_options_when_the_group_was_not_given_them() {
        let args = parse(&[
            "validate",
            "query",
            "--strict",
            "--uuid",
            "u",
            "--platform",
            "splunk",
            "--live",
            "--check-timeout",
            "9",
        ])
        .unwrap_or_else(|problem| panic!("{problem}"));
        assert!(args.strict && args.live);
        assert_eq!(args.uuids, ["u"]);
        assert_eq!(args.platform.as_deref(), Some("splunk"));
        assert_eq!(args.check_timeout.as_deref(), Some("9"));
        assert_eq!(args.queries, None);
    }

    #[test]
    fn validates_own_options_are_refused_in_its_order() {
        let problem = parse(&[
            "validate", "--output", "x", "--fix", "--check", "cve", "query",
        ])
        .err()
        .unwrap_or_default();
        assert_eq!(
            problem,
            "--check, --fix, --output configure `opentide validate` itself and would be \
             ignored by `opentide validate query`."
        );
    }

    /// `--allow-empty` relaxes `validate`'s own empty-run check, which
    /// `validate query` does not have: refused, not dropped.
    #[test]
    fn allow_empty_before_query_is_refused() {
        let problem = parse(&["validate", "--strict", "--allow-empty", "query"])
            .err()
            .unwrap_or_default();
        assert_eq!(
            problem,
            "--allow-empty configures `opentide validate` itself and would be ignored by \
             `opentide validate query`."
        );
    }

    /// `--format` has a default: a report format other than it is refused,
    /// the default itself asks for nothing.
    #[test]
    fn a_format_before_query_is_refused_unless_it_is_the_default() {
        let problem = parse(&["validate", "--format", "sarif", "query"])
            .err()
            .unwrap_or_default();
        assert!(problem.starts_with("--format configures"), "{problem}");
        assert!(parse(&["validate", "--format", "text", "query"]).is_ok());
    }

    #[test]
    fn a_shared_option_on_both_sides_is_refused() {
        let problem = parse(&[
            "validate", "--strict", "--uuid", "a", "query", "--uuid", "b", "--strict",
        ])
        .err()
        .unwrap_or_default();
        assert!(
            problem.starts_with("Pass --uuid, --strict once, before or after `query`"),
            "{problem}"
        );
    }

    /// A global option is the root's, wherever it is typed: never refused.
    #[test]
    fn a_global_option_typed_between_validate_and_query_is_not_refused() {
        assert!(parse(&["validate", "--json", "query"]).is_ok());
        assert!(parse(&["validate", "--quiet", "query", "--strict"]).is_ok());
    }
}
