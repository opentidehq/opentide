//! `opentide validate query --live` on the connectors (UC-4.6, #979): each
//! rule's queries checked on the tenants a deploy sends it to.
//!
//! The rules are the deploy plan's (`opentide_compile::plan::select`, with
//! the warnings the plan logs), each sent to the tenants the plan
//! resolves for it (`rule_tenants`), with the platform's `[[modifiers]]`
//! applied for that tenant (`opentide_compile::modifiers`). Each query is
//! checked through the platform's [`LiveValidator`](opentide_connectors::connector::LiveValidator); an Elastic rule is
//! checked as a whole: its advisories, its Elasticsearch checks and a preview
//! of the rule deploy would create. A refusal fails that query, a query that
//! gets no answer in time fails itself, and three in a row (or a tenant that
//! answers nothing) report the tenant unreachable. An answer that says
//! nothing about the query (a server error, or a rate limit still there after
//! the retries) leaves it unverified: a run with no other failure exits 2,
//! as a check that could not run (#3425).
//!
//! Nothing here writes to the workspace. The run's result is a
//! [`CommandResult`] ([`Live::result`]): its own keys in a fixed order,
//! and the status, exit code and failure the envelope takes from it.
//!
//! `.datadog` query files are checked as searches on the Datadog tenants'
//! Logs Search (`searches`, #3416).

use std::path::Path;
use std::time::{Duration, Instant};

mod harfanglab;
mod hunts;
mod searches;

use super::interrupt::watched;
use indexmap::IndexMap;
use opentide_compile::Json as CJson;
use opentide_compile::plan::{SelectOptions, Tenant as PlanTenant};
use opentide_compile::rule_query::rule_queries;
use opentide_compile::strategy::{self, RunStrategies, StatusStrategy};
use opentide_connectors::connector::{
    Completeness, LiveCheck, QueryOutcome, QueryRequest, TenantContext, TimeWindow,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::elastic::{Elastic, ElasticError};
use opentide_connectors::{ConnectorError, Environment, HttpClient, Registry, Tenant};
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem as _, OsFs, Workspace};
use tokio_util::sync::CancellationToken;

use super::query::{Configured, http_settings, log_unset, unset_credentials};
use super::result::{CommandResult, ExitCode, Status};
use super::slow_query::{self, Measured, SlowQuery};
use super::validate_query::{Args, COMMAND};
use super::{Report, placement};
use crate::env::Env;
use crate::envelope::code;
use crate::json::{Json, Object};
use crate::render::diagnostic::{Diagnostic, Severity};
use crate::render::progress::{Progress, Step, StepStatus};

/// Queries in a row on one tenant that get no answer in time before the
/// tenant is reported unreachable (`UNREACHABLE_AFTER_TIMEOUTS`).
pub const UNREACHABLE_AFTER_TIMEOUTS: usize = 3;
/// The code of a check that got no answer within the check timeout.
pub const QUERY_CHECK_TIMEOUT: &str = "query_check_timeout";
/// The code of a query a tenant refused as invalid.
pub const QUERY_REJECTED: &str = "query_rejected";
/// The code of a check whose answer says nothing about the query: a server
/// error, or a 408 or 429 still there after the retries (#3425).
pub const QUERY_UNVERIFIED: &str = "query_unverified";
/// The code of a setup whose credentials are unset (the connectors').
pub const CREDENTIAL_UNSET: &str = "credential_unset";
/// The code of a tenant that cannot be reached (the connectors').
pub const TENANT_UNREACHABLE: &str = "tenant_unreachable";
/// The code of a tenant that refused the check itself: its credential or the
/// account's rights (the connectors').
pub const AUTHENTICATION_FAILED: &str = "authentication_failed";
/// `OPENTIDE_QUERY_CHECK_TIMEOUT`.
const CHECK_TIMEOUT_ENV: &str = super::validate_query::CHECK_TIMEOUT_ENV;
/// What a run that sent no query advises.
const NO_TENANT_ADVICE: &str = "a tenant takes a rule only when its 'strategies' accept the run \
     strategy that deploys the rule's status; a 'manual' tenant only when the rule lists it under \
     tenants; and a rule's tenants list must name a tenant configured for this platform";
/// Where Microsoft documents a custom detection's columns.
const DEFENDER_COLUMNS_DOCS: &str = "Per Microsoft documentation, Defender XDR custom detection \
     queries must include Timestamp or TimeGenerated, event identity columns for the queried \
     table family, and a supported impacted asset identifier in the output. See: \
     https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules";

/// What a run reads besides its options.
#[derive(Clone, Copy)]
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// `--proxy`.
    pub proxy: Option<&'a str>,
    /// Whether Ctrl-C was pressed.
    pub interrupted: &'a (dyn Fn() -> bool + Sync),
    /// The current time: the end of each check's window.
    pub now: jiff::Timestamp,
    /// The platforms' connectors.
    pub registry: &'a Registry,
    /// `--debug` or `OPENTIDE_DEBUG`: a push's deploy promotes every rule
    /// file of the rules folder, and the gate previews that promotion.
    pub debug: bool,
}

impl std::fmt::Debug for Context<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Context")
            .field("repo", &self.repo)
            .field("cwd", &self.cwd)
            .finish_non_exhaustive()
    }
}

/// A live run's outcome: its result and its checklist step.
#[derive(Clone, Debug)]
pub struct Live {
    /// The result; its own keys in a fixed order.
    pub result: CommandResult,
    /// The checklist's step, when the run reached the tenants.
    pub step: Option<Step>,
    /// A `query_rejected` finding for each query a tenant refused, and each
    /// slow query, where the rule is written, for the CI annotations.
    pub findings: Vec<Diagnostic>,
}

impl Live {
    fn of(result: CommandResult) -> Self {
        Self {
            result,
            step: None,
            findings: Vec::new(),
        }
    }

    /// The result as one JSON object (the CI job summary reads it).
    pub fn result_json(&self) -> Json {
        self.result.to_json()
    }

    /// The report the command prints in *env*: the step's progress event
    /// (`OPENTIDE_PROGRESS=json`) first, written when the step ends, before
    /// its checklist row.
    pub fn report(&self, env: &Env) -> Report {
        let mut report = self.result.clone().report(COMMAND);
        report.steps = self.step.iter().cloned().collect();
        if let Some(step) = &self.step
            && Progress::from_env(env).enabled()
        {
            report.stderr_first = crate::render::progress::event_line(
                &crate::render::progress::progress_event(&step.name, 1, Some(1)),
            );
        }
        report
    }
}

/// The keys every live result starts with (its `status` aside).
fn head(platform: Option<&str>) -> Object {
    Object::from([
        ("platform".into(), Json::opt_str(platform)),
        ("mode".into(), Json::str("live")),
        ("supported".into(), Json::Bool(true)),
    ])
}

/// A failed result with `message`, exiting `exit`.
fn failed(platform: Option<&str>, message: &str, exit: ExitCode) -> CommandResult {
    let mut result = CommandResult::failed(message, exit);
    result.data = head(platform);
    result
}

/// `1 rule`, `2 queries` (`plural`).
fn plural(count: usize, noun: &str, plural_noun: &str) -> String {
    if count == 1 {
        format!("{count} {noun}")
    } else {
        format!("{count} {plural_noun}")
    }
}

/// The strategies' names, as a JSON list.
fn names(runs: &[StatusStrategy]) -> Json {
    Json::Array(runs.iter().map(|run| Json::str(run.name())).collect())
}

/// The skip message when no rule is checked, by scope label.
fn no_rules_message(label: Option<&str>) -> &'static str {
    match label {
        Some("changed") => {
            "No changed rule for this platform has a status that maps to the run's strategies"
        }
        Some(_) => {
            "None of the selected rules has a status for this platform that maps to the run's \
             strategies"
        }
        None => "No rule for this platform has a status that maps to the run's strategies",
    }
}

/// `.opentide/configurations/platforms/<platform>.toml`, as advice names it.
fn config_path(platform: &str) -> String {
    format!(".opentide/configurations/platforms/{platform}.toml")
}

/// The check timeout `--check-timeout` or `OPENTIDE_QUERY_CHECK_TIMEOUT` names,
/// else 120 (`check_timeout`); `validate_query::live_usage` refused a value
/// that is not a positive number.
fn check_timeout(args: &Args, env: &Env) -> f64 {
    let raw = args.check_timeout.as_deref().or_else(|| {
        env.get(CHECK_TIMEOUT_ENV)
            .filter(|value| !value.trim().is_empty())
    });
    raw.and_then(|raw| raw.trim().parse::<f64>().ok())
        .filter(|seconds| seconds.is_finite() && *seconds > 0.0)
        .unwrap_or(120.0)
}

/// Runs `validate query --live` on one of the platforms whose tenants check
/// queries (`validate_query::LIVE_QUERY_PLATFORMS`), after the usage checks
/// (`validate_query::live`).
pub fn run(args: &Args, cx: &Context<'_>) -> Live {
    let platform = args.platform.as_deref();
    let Some(platform) = platform else {
        return Live::of(super::validate_query::live_without_platform());
    };
    let mut live = live_platform(args, platform, cx);
    if args.changed && live.result.status != Status::Failed {
        let lookup = |name: &str| cx.env.get(name).map(str::to_owned);
        let (_, options) = placement(cx.repo, cx.env, cx.cwd);
        if let Ok(workspace) = super::open(options) {
            let root = OsFs.resolve(workspace.root());
            let (rules_dir, folder) = opentide_compile::dry_run::rules_folder(&workspace);
            if let Some(note) = opentide_compile::git::no_commits_warning(
                &root,
                &lookup,
                "commit the rules, or drop --changed to check every rule",
            )
            .or_else(|| {
                // The scope's own warning: a push that read only its last
                // commit, or uncommitted rules it leaves out.
                opentide_compile::dry_run::git_scope(&root, cx.cwd, &lookup, &rules_dir, &folder)
                    .ok()
                    .and_then(|(_, warning)| warning)
            }) {
                live.result.warnings.insert(0, note);
            }
            crate::app::release(workspace);
        }
    }
    live
}

/// The rule files a run reads (`None`: every one) and its scope's label.
type RuleScope = (Option<Vec<std::path::PathBuf>>, Option<&'static str>);

/// The rule scope `--changed`, `--file` and `--uuid` name:
/// the files and the scope's label, or the refusal.
fn rule_scope(
    args: &Args,
    platform: &str,
    workspace: &Workspace,
    cx: &Context<'_>,
) -> Result<RuleScope, Box<CommandResult>> {
    if !(args.changed || !args.files.is_empty() || !args.uuids.is_empty()) {
        return Ok((None, None));
    }
    let refused = |message: &str, exit: ExitCode| {
        let result = failed(Some(platform), message, exit);
        if exit == ExitCode::Usage {
            result.with_code(code::USAGE_ERROR)
        } else {
            result
        }
    };
    if args.changed && (!args.files.is_empty() || !args.uuids.is_empty()) {
        return Err(Box::new(refused(
            "--changed cannot be combined with --file or --uuid",
            ExitCode::Usage,
        )));
    }
    let fs = workspace.fs().as_ref();
    let (rules_dir, folder) = opentide_compile::dry_run::rules_folder(workspace);
    if args.changed {
        let lookup = |name: &str| cx.env.get(name).map(str::to_owned);
        let root = OsFs.resolve(workspace.root());
        let source = opentide_compile::git::diff_source(&lookup);
        let changed = opentide_compile::git::changed_paths(&root, cx.cwd, &lookup, source)
            .map_err(|error| {
                let code =
                    ExitCode::from_code(i64::from(error.exit_code())).unwrap_or(ExitCode::Failure);
                match error {
                    opentide_compile::git::GitError::MissingCheckout(searched) => refused(
                        &format!(
                            "--changed needs a git checkout; no .git was found from {}",
                            searched.display()
                        ),
                        code,
                    ),
                    opentide_compile::git::GitError::Failed(message)
                    | opentide_compile::git::GitError::PushBase(message)
                    | opentide_compile::git::GitError::Refused(message) => refused(&message, code),
                }
            })?;
        let folder =
            opentide_compile::git::folder_in_checkout(&root, cx.cwd, &lookup, &rules_dir, &folder);
        let (top, _) = opentide_compile::git::split_rule_paths(&changed, &folder);
        let files: Vec<std::path::PathBuf> = top
            .iter()
            .filter_map(|path| Path::new(path).file_name().map(|name| rules_dir.join(name)))
            .collect();
        tracing::info!(rules = files.len(), "query_scope_changed");
        return Ok((Some(files), Some("changed")));
    }
    let local = opentide_compile::plan::local_scope(fs, &rules_dir, &folder);
    let request = opentide_compile::dry_run::Request {
        files: args.files.clone(),
        uuids: args.uuids.clone(),
        cwd: cx.cwd.to_path_buf(),
        ..Default::default()
    };
    let (scope, unmatched) =
        opentide_compile::dry_run::selected_scope(fs, workspace, &local, &request, cx.cwd);
    if !unmatched.is_empty() {
        let mut result = refused(
            &format!(
                "No rule file directly in {folder} matched: {}",
                unmatched.join(", ")
            ),
            ExitCode::Failure,
        );
        result.data.insert(
            "unmatched".into(),
            Json::Array(unmatched.iter().map(Json::str).collect()),
        );
        return Err(Box::new(result));
    }
    Ok((Some(scope.files), Some("selected")))
}

/// Names the narrowed scope in *result*.
fn scoped(mut live: Live, label: Option<&str>) -> Live {
    if let Some(label) = label {
        live.result
            .data
            .insert("scope".to_owned(), Json::str(label));
    }
    live
}

/// One rule as one tenant receives it: the platform's modifiers applied.
#[derive(Clone, Debug)]
pub(crate) struct Sent {
    pub(crate) rule: opentide_compile::Rule,
}

/// The rules of one tenant.
#[derive(Debug)]
pub(crate) struct Batch {
    pub(crate) tenant: Configured,
    pub(crate) table: opentide_compile::config::Tenant,
    pub(crate) rules: Vec<Sent>,
}

fn live_platform(args: &Args, platform: &str, cx: &Context<'_>) -> Live {
    if let Some(value) = cx
        .env
        .get(strategy::REMOVED_PLAN_ENV)
        .filter(|value| !value.trim().is_empty())
    {
        return Live::of(
            failed(
                Some(platform),
                &strategy::removed_plan_message(Some(value), false),
                ExitCode::Usage,
            )
            .with_code(code::USAGE_INVALID_VALUE),
        );
    }
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = match super::open_for("validate query", options.clone()) {
        Ok(workspace) => workspace,
        Err(refused) => {
            // A TOML file that does not parse keeps `config_parse`.
            let (code, message, _) = super::refusal_parts(&refused);
            return Live::of(failed(Some(platform), &message, ExitCode::Failure).with_code(code));
        }
    };
    // A push that the deploy will promote is checked as the deploy sends
    // it: the promoted status, on the tenants that take it (#1653, smoke
    // E15).
    let workspace = match promoted(args, platform, &workspace, cx, options) {
        Ok(Some(promoted)) => {
            crate::app::release(workspace);
            promoted
        }
        Ok(None) => workspace,
        Err(message) => return Live::of(failed(Some(platform), &message, ExitCode::Failure)),
    };
    let live = with_workspace(args, platform, &workspace, cx);
    crate::app::release(workspace);
    live
}

/// The workspace as the push's deploy reads it after its status promotion,
/// for a `--changed` run on a push that the deploy will promote and whose
/// promotion rewrites a changed rule file; the check then sees the promoted
/// status and the tenants it routes the rule to.
fn promoted(
    args: &Args,
    platform: &str,
    workspace: &Workspace,
    cx: &Context<'_>,
    options: opentide_workspace::RootOptions,
) -> Result<Option<Workspace>, String> {
    if !args.changed {
        return Ok(None);
    }
    let owned = opentide_compile::Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .map_err(|error| error.to_string())?;
    let Ok(runs) = run_strategies(args, platform, &owned) else {
        return Ok(None);
    };
    if !super::promotion_preview::applies(&runs, true, cx.env) {
        return Ok(None);
    }
    let lookup = |name: &str| cx.env.get(name).map(str::to_owned);
    let root = OsFs.resolve(workspace.root());
    let source = opentide_compile::git::diff_source(&lookup);
    // The scope's own read reports a diff it cannot compute.
    let Ok(changed) = opentide_compile::git::changed_paths(&root, cx.cwd, &lookup, source) else {
        return Ok(None);
    };
    let (rules_dir, folder) = opentide_compile::dry_run::rules_folder(workspace);
    let placed =
        opentide_compile::git::folder_in_checkout(&root, cx.cwd, &lookup, &rules_dir, &folder);
    let (top, _) = opentide_compile::git::split_rule_paths(&changed, &placed);
    let files: Vec<std::path::PathBuf> = top
        .iter()
        .filter_map(|path| Path::new(path).file_name().map(|name| rules_dir.join(name)))
        .collect();
    // `--debug` or `OPENTIDE_DEBUG`: the push's deploy promotes every rule
    // file; the gate checks the changed ones, as promoted.
    let debug = cx.debug || cx.env.opentide_debug();
    let local = if debug {
        opentide_compile::plan::local_scope(workspace.fs().as_ref(), &rules_dir, &folder).files
    } else {
        Vec::new()
    };
    match super::promotion_preview::promoted_workspace(&owned, options, &files, &local, debug)? {
        super::promotion_preview::Preview::Promoted {
            workspace,
            files,
            target,
            ..
        } => {
            tracing::info!(
                rules = files.len(),
                target = target.as_str(),
                "promotion_previewed"
            );
            Ok(Some(*workspace))
        }
        super::promotion_preview::Preview::Stops(message) => {
            tracing::warn!(detail = message.as_str(), "promotion_would_stop");
            Ok(None)
        }
        super::promotion_preview::Preview::Nothing => Ok(None),
    }
}

/// The compile context's owner, or the failed check of a configuration that
/// does not load, naming the file and the key.
fn owned_of(
    platform: &str,
    workspace: &Workspace,
) -> Result<opentide_compile::Owned, Box<CommandResult>> {
    opentide_compile::Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .map_err(|error| {
        Box::new(
            failed(Some(platform), &error.to_string(), ExitCode::Failure).with_code(error.code()),
        )
    })
}

/// A platform's check with a workspace: the strategies, the rules
/// selected, their tenants, then the check and its result.
// unproved(pending #5282)
fn with_workspace(args: &Args, platform: &str, workspace: &Workspace, cx: &Context<'_>) -> Live {
    let owned = match owned_of(platform, workspace) {
        Ok(owned) => owned,
        Err(result) => return Live::of(*result),
    };
    if super::validate_query::live_searches(args) {
        return searches::run(args, &owned.config, workspace, cx);
    }
    let runs = match run_strategies(args, platform, &owned) {
        Ok(runs) => runs,
        Err(result) => return Live::of(*result),
    };
    let (files, label) = match rule_scope(args, platform, workspace, cx) {
        Ok(scope) => scope,
        Err(result) => return Live::of(*result),
    };
    let config = &owned.config;
    let enabled = opentide_compile::plan::enabled(config);
    let selection = match select_rules(args, platform, workspace, files, &owned, &runs, &enabled) {
        Ok(selection) => selection,
        Err(result) => return Live::of(*result),
    };
    let Some(uuids) = selection.platforms.get(platform) else {
        return Live::of(nothing_selected(platform, &enabled, &runs, label));
    };
    let tables: Vec<&opentide_compile::config::Tenant> =
        opentide_compile::plan::tenants(config, &PlatformKey::new(platform))
            .iter()
            .collect();
    if tables.is_empty() {
        return Live::of(no_tenants(platform));
    }
    log_unset(&configured_tenants(&tables), cx.env, "a live check");
    let compile_cx = owned.context(workspace.index());
    let mut batches = match batches(
        platform,
        uuids,
        &tables,
        &runs,
        args.wide,
        workspace,
        &compile_cx,
    ) {
        Ok(batches) => batches,
        Err(message) => return Live::of(failed(Some(platform), &message, ExitCode::Failure)),
    };
    let reach = Reach::of(&runs, platform, &batches);
    if reach.tenants.is_empty() {
        let reaches_any = runs != strategy::DEPLOYABLE.to_vec()
            && batches_reach_any(platform, uuids, &tables, args.wide, workspace, &compile_cx);
        return scoped(
            Live::of(no_tenant_reached(platform, uuids.len(), &runs, reaches_any)),
            label,
        );
    }
    // HarfangLab checks no YARA file: those rules are left out, and said (#4608).
    let yara = harfanglab::leave_out_yara(platform, &mut batches);
    let reach = Reach::of(&runs, platform, &batches);
    if reach.tenants.is_empty() {
        return scoped(Live::of(harfanglab::only_yara(&runs, yara)), label);
    }
    let timeout = check_timeout(args, cx.env);
    let mut step = Step::new(&format!("{} queries", system_name(config, platform)));
    step.unit = "rule".into();
    step.count = Some(uuids.len().saturating_sub(yara));
    let started = Instant::now();
    let root = workspace.root();
    let (mut report, checked, refused) =
        check_batches(platform, &batches, timeout, cx, &compile_cx, root);
    step.seconds = started.elapsed().as_secs_f64();
    let mut findings = rejections(&report, workspace, cx.env);
    let mut result = match checked {
        Err(early) => {
            step.status = StepStatus::Failed;
            stopped_result(platform, early, &report, &reach, &refused)
        }
        Ok(()) => {
            report.refused = refused;
            // A run that rejected a query, or that a tenant refused, is no
            // tick (#1658, E8).
            step.status = if !report.refused.is_empty()
                || report.checks.iter().any(|check| !check.errors.is_empty())
            {
                StepStatus::Failed
            } else {
                StepStatus::Ok
            };
            match report.refused.first() {
                Some(refused) => refused_result(platform, refused, &report, timeout),
                None => checked_result(platform, &report, &reach, timeout),
            }
        }
    };
    let slow = slow_queries(platform, &report, workspace);
    findings.extend(report_slow(&mut result, &slow, root, root, cx.env));
    harfanglab::say_unchecked(&mut result, yara);
    scoped(
        Live {
            result,
            step: Some(step),
            findings,
        },
        label,
    )
}

/// The strategies `--strategy` names (every deployable one without it), or
/// the usage refusal.
fn run_strategies(
    args: &Args,
    platform: &str,
    owned: &opentide_compile::Owned,
) -> Result<RunStrategies, Box<CommandResult>> {
    if args.strategies.is_empty() {
        return Ok(strategy::DEPLOYABLE.to_vec());
    }
    strategy::parse_strategies(&args.strategies, &owned.statuses, "--strategy").map_err(|error| {
        Box::new(
            failed(Some(platform), &error.to_string(), ExitCode::Usage)
                .with_code(code::USAGE_INVALID_CHOICE),
        )
    })
}

/// The rules of the scope the run strategies deploy, per platform, or the
/// failure to read them.
fn select_rules(
    args: &Args,
    platform: &str,
    workspace: &Workspace,
    files: Option<Vec<std::path::PathBuf>>,
    owned: &opentide_compile::Owned,
    runs: &RunStrategies,
    enabled: &[String],
) -> Result<opentide_compile::plan::Selection, Box<CommandResult>> {
    let fs = workspace.fs().as_ref();
    let (rules_dir, folder) = opentide_compile::dry_run::rules_folder(workspace);
    let scope = match files {
        Some(files) => opentide_compile::plan::Scope {
            files,
            nested: Vec::new(),
        },
        None => opentide_compile::plan::local_scope(fs, &rules_dir, &folder),
    };
    let read = |path: &Path| opentide_compile::plan::read_object_file(fs, path);
    opentide_compile::plan::select(
        &owned.statuses,
        &scope,
        &read,
        &SelectOptions {
            runs,
            wide: args.wide,
            keep_deprecated: false,
            enabled,
            folder: &folder,
            log: true,
        },
    )
    .map_err(|error| {
        let message = match error {
            opentide_compile::plan::PlanError::ObjectFile { path, problem } => {
                // The `yaml_parse` finding `validate` reports for the file,
                // with its place, as `deploy` reports it (#1659).
                let (message, diagnostic) =
                    opentide_compile::dry_run::object_file_refusal(workspace, &path, &problem);
                let mut result = failed(Some(platform), &message, ExitCode::Failure);
                if let Some(found) = diagnostic {
                    result = result.with_code(super::YAML_PARSE);
                    result
                        .data
                        .insert("diagnostics".into(), Json::Array(vec![found]));
                }
                return Box::new(result);
            }
            opentide_compile::plan::PlanError::Failed(message) => message,
        };
        Box::new(failed(Some(platform), &message, ExitCode::Failure))
    })
}

/// No rule selected for the platform: it is disabled, or no rule of the
/// scope and strategies names it.
fn nothing_selected(
    platform: &str,
    enabled: &[String],
    runs: &RunStrategies,
    label: Option<&str>,
) -> CommandResult {
    let skipped = |message: String, data: Object| CommandResult {
        status: Status::Skipped,
        message: Some(message),
        data,
        ..CommandResult::default()
    };
    if !enabled.iter().any(|known| known == platform) {
        return skipped(
            format!(
                "Platform {platform} is disabled in configurations, so no rule is checked for it"
            ),
            Object::from([
                ("platform".into(), Json::str(platform)),
                ("mode".into(), Json::str("live")),
                ("platform_enabled".into(), Json::Bool(false)),
                (
                    "advice".into(),
                    Json::str(format!(
                        "enable it with 'opentide setup platforms --{}'",
                        platform.replace('_', "-")
                    )),
                ),
            ]),
        );
    }
    let mut data = Object::from([
        ("platform".into(), Json::str(platform)),
        ("mode".into(), Json::str("live")),
        ("strategies".into(), names(runs)),
    ]);
    if let Some(label) = label {
        data.insert("scope".into(), Json::str(label));
    }
    skipped(no_rules_message(label).to_owned(), data)
}

/// The platform has no `[[tenants]]` entry.
fn no_tenants(platform: &str) -> CommandResult {
    let path = config_path(platform);
    let mut result = failed(
        Some(platform),
        &format!(
            "Cannot run live query validation: {platform} has no tenants configured in {path}"
        ),
        ExitCode::Failure,
    );
    result.data.insert(
        "advice".into(),
        Json::str(format!("add (or uncomment) a [[tenants]] entry in {path}")),
    );
    result.data.insert(
        "missing_tenants".into(),
        Json::object([(platform, Json::str(&path))]),
    );
    result
}

/// Each tenant table's name and setup.
fn configured_tenants(tables: &[&opentide_compile::config::Tenant]) -> Vec<Configured> {
    tables
        .iter()
        .map(|table| Configured {
            name: table.name.clone(),
            setup: table.setup.as_object().cloned().unwrap_or_default(),
        })
        .collect()
}

/// No selected rule goes to a tenant: one goes there under another strategy
/// (`reaches_any`), or none goes to any tenant at all (exit 2).
fn no_tenant_reached(
    platform: &str,
    rules: usize,
    runs: &RunStrategies,
    reaches_any: bool,
) -> CommandResult {
    let mut result = CommandResult {
        status: Status::Skipped,
        data: head(Some(platform)),
        ..CommandResult::default()
    };
    result.data.insert("strategies".into(), names(runs));
    result.data.insert("queries_validated".into(), Json::Int(0));
    result
        .data
        .insert("queries_per_tenant".into(), Json::Object(Object::new()));
    if reaches_any {
        let joined: Vec<&str> = runs.iter().map(|run| run.name()).collect();
        result.message = Some(format!(
            "None of the {rules} {platform} rule(s) goes to a tenant accepting {}; they are \
             checked by a run with the strategy that deploys them, or without --strategy",
            joined.join(" and ")
        ));
    } else {
        result.message = Some(format!(
            "No query was sent: none of the {rules} {platform} rule(s) goes to a tenant in {}",
            config_path(platform)
        ));
        result
            .data
            .insert("advice".into(), Json::str(NO_TENANT_ADVICE));
        result.exit = ExitCode::Usage;
        result.failure.code = Some("no_tenant_reached".to_owned());
    }
    result
}

/// The platform's configured display name (`[platforms.<p>.platform] name`),
/// or its key.
fn system_name(config: &opentide_compile::config::Config, platform: &str) -> String {
    config
        .platform_name(platform)
        .unwrap_or(platform)
        .to_owned()
}

/// The strategies a run checked with and the queries it sends each tenant.
struct Reach<'a> {
    runs: &'a RunStrategies,
    tenants: Vec<(String, usize)>,
}

impl<'a> Reach<'a> {
    /// The tenants of `batches`, each with the queries its check sends
    /// ([`queries_sent`]).
    fn of(runs: &'a RunStrategies, platform: &str, batches: &[Batch]) -> Self {
        Self {
            runs,
            tenants: batches
                .iter()
                .map(|batch| {
                    (
                        batch.tenant.name.clone(),
                        queries_sent(platform, &batch.rules),
                    )
                })
                .collect(),
        }
    }

    /// The queries sent, over every tenant.
    fn queries(&self) -> usize {
        self.tenants.iter().map(|(_, count)| count).sum()
    }

    /// `strategies`, `queries_validated` and `queries_per_tenant`.
    fn push_counts(&self, result: &mut Object) {
        result.insert("strategies".into(), names(self.runs));
        result.insert("queries_validated".into(), Json::from(self.queries()));
        result.insert(
            "queries_per_tenant".into(),
            Json::Object(
                self.tenants
                    .iter()
                    .map(|(tenant, count)| (tenant.clone(), Json::from(*count)))
                    .collect(),
            ),
        );
    }
}

/// The result of a check that did not finish: a setup that cannot be used,
/// an unreachable tenant, or a crash.
fn stopped_early(platform: &str, early: Early, reach: &Reach<'_>) -> CommandResult {
    match early {
        Early::Failed(message, code) => {
            let result = failed(Some(platform), &message, ExitCode::Failure);
            match code {
                Some(code) => result.with_code(code),
                None => result,
            }
        }
        Early::Unreachable(unreachable) => unreachable.result(platform),
        Early::Refused(refused) => refused.result(platform),
        Early::Crashed(error) => {
            tracing::error!(
                system = platform,
                detail = error.as_str(),
                "query_validation_failed"
            );
            let mut result = failed(
                Some(platform),
                &format!("Query validation for {platform} failed: {error}"),
                ExitCode::Failure,
            );
            reach.push_counts(&mut result.data);
            result
        }
    }
}

/// The result of a check that stopped early, with what came before: the
/// queries already rejected, which a later tenant's failure never hides, and
/// the tenants that refused first (#1658, E8).
fn stopped_result(
    platform: &str,
    early: Early,
    report: &CheckReport,
    reach: &Reach<'_>,
    refused: &[Refused],
) -> CommandResult {
    let mut result = stopped_early(platform, early, reach);
    if let Some(rejected) = rejected_json(platform, report) {
        result.data.insert("rejected".into(), rejected);
    }
    push_unverified(&mut result, report);
    if !refused.is_empty() {
        result
            .data
            .insert("refused_tenants".into(), refused_names(refused));
    }
    result
}

/// The tenants' names, as a JSON list.
fn refused_names(refused: &[Refused]) -> Json {
    Json::Array(
        refused
            .iter()
            .map(|refused| Json::str(&refused.tenant))
            .collect(),
    )
}

/// The result of a check a tenant refused: the first refusal's tenant, host,
/// message and advice; every tenant refused named when there are several;
/// the queries checked (on every tenant, the refused ones' before their
/// refusal) counted, their rejections having been logged as they came; and
/// the checks that timed out and the warnings, as a check every tenant
/// answered reports them.
fn refused_result(
    platform: &str,
    refused: &Refused,
    report: &CheckReport,
    timeout: f64,
) -> CommandResult {
    let mut result = refused.result(platform);
    let extra = &mut result.data;
    if report.refused.len() > 1 {
        extra.insert("refused_tenants".into(), refused_names(&report.refused));
    }
    if !report.checks.is_empty() {
        extra.insert("queries_validated".into(), Json::from(report.checks.len()));
        let rejected = report.checks.iter().filter(|check| check.fails()).count();
        extra.insert("queries_rejected".into(), Json::from(rejected));
    }
    if let Some(rejected) = rejected_json(platform, report) {
        extra.insert("rejected".into(), rejected);
    }
    let timed_out: Vec<&RuleCheck> = report
        .checks
        .iter()
        .filter(|check| check.code == Some(QUERY_CHECK_TIMEOUT))
        .collect();
    if !timed_out.is_empty() {
        extra.insert("check_timeout".into(), Json::Float(timeout));
        extra.insert(
            "timed_out".into(),
            Json::Array(timed_out.iter().map(|check| check.to_json()).collect()),
        );
    }
    push_unverified(&mut result, report);
    if report.checks.iter().any(|check| !check.warnings.is_empty()) {
        result.warnings = vec![format!("Query validation reported warnings for {platform}")];
    }
    result
}

/// The result of a check every tenant answered: passed, or failed with the
/// rejected queries; the checks that timed out, and the warnings. A run
/// whose only failures are unverified checks exits 2 (`query_unverified`):
/// it could not tell whether those queries run; a rejection or a timeout
/// still exits 1 (#3425).
fn checked_result(
    platform: &str,
    report: &CheckReport,
    reach: &Reach<'_>,
    timeout: f64,
) -> CommandResult {
    let failed_any = report.checks.iter().any(RuleCheck::fails);
    let unverified = report
        .checks
        .iter()
        .filter(|check| check.is_unverified())
        .count();
    let warned = report.checks.iter().any(|check| !check.warnings.is_empty());
    let queries = reach.queries();
    let tenants = plural(reach.tenants.len(), "tenant", "tenants");
    let mut message = if failed_any {
        format!("Queries rejected on {platform} · {queries} checked on {tenants}")
    } else if unverified > 0 {
        format!("Queries unverified on {platform} · {queries} checked on {tenants}")
    } else {
        format!("{} valid on {tenants}", plural(queries, "query", "queries"))
    };
    let timed_out: Vec<&RuleCheck> = report
        .checks
        .iter()
        .filter(|check| check.code == Some(QUERY_CHECK_TIMEOUT))
        .collect();
    if !timed_out.is_empty() {
        message.push_str(&format!(
            " · {} with no answer within {}s",
            timed_out.len(),
            timeout
        ));
    }
    if unverified > 0 {
        message.push_str(&format!(" · {unverified} unverified"));
    }
    let (status, exit) = if failed_any {
        (Status::Failed, ExitCode::Failure)
    } else if unverified > 0 {
        (Status::Failed, ExitCode::Usage)
    } else {
        (Status::Passed, ExitCode::Success)
    };
    let mut result = CommandResult {
        status,
        exit,
        summary: Object::from([
            ("queries".into(), Json::from(queries)),
            ("tenants".into(), Json::from(reach.tenants.len())),
        ]),
        data: head(Some(platform)),
        ..CommandResult::default()
    };
    reach.push_counts(&mut result.data);
    if !timed_out.is_empty() {
        push_timed_out(&mut result, report, &timed_out, timeout);
    }
    if let Some(rejected) = rejected_json(platform, report) {
        result.data.insert("rejected".into(), rejected);
        result
            .failure
            .code
            .get_or_insert_with(|| QUERY_REJECTED.to_owned());
    }
    if push_unverified(&mut result, report) {
        result
            .failure
            .code
            .get_or_insert_with(|| QUERY_UNVERIFIED.to_owned());
    }
    if failed_any || unverified > 0 {
        result.data.insert("error".into(), Json::str(&message));
    }
    if warned {
        result.warnings = vec![format!("Query validation reported warnings for {platform}")];
    }
    result.message = Some(message);
    result
}

/// `unverified`, the checks whose answer said nothing about the query, and
/// the advice, unless the result already gives one; whether there were any.
fn push_unverified(result: &mut CommandResult, report: &CheckReport) -> bool {
    let unverified: Vec<Json> = report
        .checks
        .iter()
        .filter(|check| check.is_unverified())
        .map(RuleCheck::to_json)
        .collect();
    if unverified.is_empty() {
        return false;
    }
    result
        .data
        .insert("unverified".into(), Json::Array(unverified));
    if !result.data.contains_key("advice") {
        result.data.insert(
            "advice".into(),
            Json::str(
                "the tenant answered with a server error or a rate limit, which says nothing \
                 about the query: run the check again",
            ),
        );
    }
    true
}

/// A `query_rejected` finding for each query a tenant refused, on the rule's
/// file and the line of its query. The message is the rule's name and the
/// platform's own, redacted as the log lines are; the tenant is named in
/// `rejected`, not in a line a pull request shows.
fn rejections(report: &CheckReport, workspace: &Workspace, env: &Env) -> Vec<Diagnostic> {
    // What the log lines hide (tenant names, hosts, ids, secrets) is hidden
    // in a line a pull request shows.
    let redactor = crate::redact::workspace_redactor(&[workspace.root().to_path_buf()], env);
    report
        .checks
        .iter()
        .filter(|check| check.is_rejected())
        .map(|check| {
            let mut finding = Diagnostic::new(
                QUERY_REJECTED,
                Severity::Error,
                &redactor.redact(&format!("{}: {}", check.name, check.errors.join("; "))),
            );
            finding.path.clone_from(&check.place.file);
            finding.file_path = check
                .place
                .file
                .as_ref()
                .map(|file| workspace.root().join(file));
            finding.line = check.place.line;
            finding.object_uuid = Some(check.rule.clone());
            finding.label.clone_from(&check.label);
            finding
        })
        .collect()
}

/// A `query_slow_measured` finding for each query that the platform says ran
/// longer than the team's `max_runtime`, logged as it is found.
// unproved(pending #5282)
fn slow_queries(platform: &str, report: &CheckReport, workspace: &Workspace) -> Vec<SlowQuery> {
    let Some(budget) = slow_query::budget(workspace) else {
        return Vec::new();
    };
    let measured = report.checks.iter().filter_map(|check| {
        let ran = check.ran?;
        Some(Measured {
            path: check.place.file.clone()?,
            line: check.place.line,
            uuid: ran.of_rule.then(|| check.rule.clone()),
            name: check.name.clone(),
            platform: platform.to_owned(),
            in_block: ran.in_block,
            tenant: check.tenant.clone(),
            run_time: ran.time,
        })
    });
    let found: Vec<SlowQuery> = measured
        .filter_map(|measured| budget.finding(&measured))
        .collect();
    for lint in &found {
        tracing::warn!(
            detail = format!("{} on {}", lint.name, lint.tenant).as_str(),
            warning = lint.finding.diagnostic.message.as_str(),
            "query_slow_measured"
        );
    }
    found
}

/// Puts the slow queries in `result`, and gives them as annotations of their
/// files under `base`, redacted as [`rejections`] are.
// unproved(pending #5282)
fn report_slow(
    result: &mut CommandResult,
    slow: &[SlowQuery],
    base: &Path,
    root: &Path,
    env: &Env,
) -> Vec<Diagnostic> {
    slow_query::insert(&mut result.data, slow);
    let redactor = crate::redact::workspace_redactor(&[root.to_path_buf()], env);
    slow.iter()
        .map(|lint| slow_query::annotation(lint, base, &redactor.redact(&lint.name)))
        .collect()
}

/// The checks a tenant rejected, each with its rule's file and line, as
/// `rejected`; `None` when no query was rejected.
fn rejected_json(platform: &str, report: &CheckReport) -> Option<Json> {
    let items: Vec<Json> = report
        .checks
        .iter()
        .filter(|check| check.is_rejected())
        .map(|check| check.rejection_json(platform))
        .collect();
    (!items.is_empty()).then(|| Json::Array(items))
}

/// `check_timeout`, `timed_out` and the advice; `query_check_timeout` when
/// every rejection is a timeout.
fn push_timed_out(
    result: &mut CommandResult,
    report: &CheckReport,
    timed_out: &[&RuleCheck],
    timeout: f64,
) {
    result
        .data
        .insert("check_timeout".into(), Json::Float(timeout));
    result.data.insert(
        "timed_out".into(),
        Json::Array(timed_out.iter().map(|check| check.to_json()).collect()),
    );
    result.data.insert(
        "advice".into(),
        Json::str(format!(
            "raise the check timeout with --check-timeout or {CHECK_TIMEOUT_ENV}, or make the \
             queries cheaper"
        )),
    );
    let failed = report.checks.iter().filter(|check| check.fails()).count();
    if timed_out.len() == failed {
        result.failure.code = Some(QUERY_CHECK_TIMEOUT.to_owned());
    }
}

/// The rule *uuid* as the index holds it, with its file.
pub(crate) fn rule_of(workspace: &Workspace, uuid: &str) -> Option<opentide_compile::Rule> {
    let object = workspace.index().get("rule", uuid)?;
    let root = object.root()?;
    let file = object
        .path
        .strip_prefix(workspace.root())
        .map(opentide_workspace::index::posix)
        .ok();
    Some(opentide_compile::Rule::new(root, file))
}

/// The rule's block on *platform*, its status and the strategy that maps to.
pub(crate) fn block_strategy(
    rule: &opentide_compile::Rule,
    platform: &str,
    cx: &opentide_compile::Context<'_>,
) -> Result<(CJson, StatusStrategy), String> {
    let block = rule.block(platform).cloned().unwrap_or(CJson::Null);
    let status = opentide_compile::deploy::status(&block).unwrap_or_default();
    let strategy = cx.statuses.strategy(&status).map_err(|error| match error {
        strategy::StatusError::Invalid(message) => message,
        other @ strategy::StatusError::Unknown(_) => other.to_string(),
    })?;
    Ok((block, strategy))
}

/// The tenants' batches: each rule, in plan order, added to every tenant it
/// reaches, the platform's modifiers applied for that tenant.
/// Tenants come in the order a rule
/// first reaches them.
pub(crate) fn batches(
    platform: &str,
    uuids: &[String],
    tables: &[&opentide_compile::config::Tenant],
    runs: &[StatusStrategy],
    wide: bool,
    workspace: &Workspace,
    cx: &opentide_compile::Context<'_>,
) -> Result<Vec<Batch>, String> {
    let tenants: Vec<PlanTenant> = tables
        .iter()
        .map(|table| PlanTenant::from_config(table))
        .collect();
    let key = PlatformKey::new(platform);
    let modifiers = opentide_compile::modifiers::of_platform(cx.config, &key);
    let mut out: IndexMap<String, Batch> = IndexMap::new();
    for uuid in uuids {
        let Some(rule) = rule_of(workspace, uuid) else {
            return Err(format!("rule {uuid} is not in the workspace"));
        };
        let (block, strategy) = block_strategy(&rule, platform, cx)?;
        for tenant in opentide_compile::plan::rule_tenants(&tenants, &block, strategy, runs, wide) {
            let sent =
                opentide_compile::modifiers::rule_for_tenant(modifiers, &key, &rule, &tenant.name)
                    .map_err(|error| {
                        format!("rule {uuid} on tenant '{}': {}", tenant.name, error.reason)
                    })?
                    .into_owned();
            let entry = out.entry(tenant.name.clone()).or_insert_with(|| {
                let position = tenants
                    .iter()
                    .position(|known| known.name == tenant.name)
                    .unwrap_or(0);
                let table = tables
                    .get(position)
                    .map_or_else(Default::default, |table| (*table).clone());
                Batch {
                    tenant: Configured {
                        name: tenant.name.clone(),
                        setup: table.setup.as_object().cloned().unwrap_or_default(),
                    },
                    table,
                    rules: Vec::new(),
                }
            });
            entry.rules.push(Sent { rule: sent });
        }
    }
    Ok(out.into_values().collect())
}

/// Whether any rule reaches a tenant under every deployable strategy.
fn batches_reach_any(
    platform: &str,
    uuids: &[String],
    tables: &[&opentide_compile::config::Tenant],
    wide: bool,
    workspace: &Workspace,
    cx: &opentide_compile::Context<'_>,
) -> bool {
    batches(
        platform,
        uuids,
        tables,
        &strategy::DEPLOYABLE,
        wide,
        workspace,
        cx,
    )
    .is_ok_and(|batches| !batches.is_empty())
}

// ---------------------------------------------------------------- the checks

/// The queries a tenant's check sends: one a rule, and on Datadog one more
/// for each of its rules' `system: datadog` hunts (#3416).
fn queries_sent(platform: &str, rules: &[Sent]) -> usize {
    let hunts: usize = if platform == hunts::PLATFORM {
        rules
            .iter()
            .filter(|sent| sent.rule.block(platform).is_some())
            .map(|sent| hunts::of(&sent.rule).len())
            .sum()
    } else {
        0
    };
    rules.len() + hunts
}

/// Where a rule is written: its file, and the line of its query's key.
#[derive(Clone, Debug, Default)]
struct Place {
    file: Option<String>,
    line: Option<usize>,
}

impl Place {
    /// The rule's file and the 1-based line of its *platform* block's
    /// `query` key (the block's own key when it has none, as SentinelOne's
    /// and Exabeam's queries sit deeper).
    fn of(rule: &opentide_compile::Rule, platform: &str) -> Self {
        use opentide_schema::tree::Node;
        fn key_line<'n>(node: Node<'n>, key: &str) -> Option<(usize, Node<'n>)> {
            node.entry(key)
                .map(|entry| (entry.key.start().line(), entry.value))
        }
        let line = key_line(rule.node.node(), "configurations")
            .and_then(|(_, configurations)| key_line(configurations, platform))
            .map(|(block_line, block)| {
                key_line(block, "query").map_or(block_line, |(line, _)| line)
            });
        // A line means nothing without its file.
        Self {
            file: rule.file.clone(),
            line: line.filter(|_| rule.file.is_some()),
        }
    }
}

/// The line of the query of `rule` on `platform`, from 1.
pub(crate) fn query_line(rule: &opentide_compile::Rule, platform: &str) -> Option<usize> {
    Place::of(rule, platform).line
}

/// One rule's query, checked on one tenant (`RuleCheck`).
#[derive(Clone, Debug)]
struct RuleCheck {
    rule: String,
    /// Where the rule is: its file and the line of its query.
    place: Place,
    name: String,
    tenant: String,
    label: Option<String>,
    errors: Vec<String>,
    warnings: Vec<String>,
    code: Option<&'static str>,
    /// How long the platform says the query ran.
    ran: Option<Ran>,
}

/// A query's run on the tenant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ran {
    time: Duration,
    /// Whether the query is a rule's, not a query file's.
    of_rule: bool,
    /// Whether it is the query of the rule's block, not of one of its hunts.
    in_block: bool,
}

impl Ran {
    /// The run of a block's query.
    const fn block(time: Duration) -> Self {
        Self {
            time,
            of_rule: true,
            in_block: true,
        }
    }
}

impl RuleCheck {
    fn to_json(&self) -> Json {
        Json::Object(self.members())
    }

    fn members(&self) -> Object {
        let mut members = Object::from([
            ("rule".to_owned(), Json::str(&self.rule)),
            ("name".to_owned(), Json::str(&self.name)),
            ("tenant".to_owned(), Json::str(&self.tenant)),
            (
                "status".to_owned(),
                Json::str(if self.errors.is_empty() {
                    "passed"
                } else if self.is_unverified() {
                    "unverified"
                } else {
                    "failed"
                }),
            ),
            (
                "errors".to_owned(),
                Json::Array(self.errors.iter().map(Json::str).collect()),
            ),
            (
                "warnings".to_owned(),
                Json::Array(self.warnings.iter().map(Json::str).collect()),
            ),
        ]);
        if let Some(label) = &self.label {
            members.insert("label".to_owned(), Json::str(label));
        }
        if let Some(code) = self.code {
            members.insert("code".to_owned(), Json::str(code));
        }
        members
    }

    /// Whether the tenant refused the query itself: it failed, and not for
    /// want of an answer.
    fn is_rejected(&self) -> bool {
        !self.errors.is_empty() && self.code.is_none()
    }

    /// Whether the tenant's answer said nothing about the query (#3425).
    fn is_unverified(&self) -> bool {
        self.code == Some(QUERY_UNVERIFIED)
    }

    /// Whether the check failed the run (exit 1): the query was rejected or
    /// got no answer in time. An unverified check does not.
    fn fails(&self) -> bool {
        !self.errors.is_empty() && !self.is_unverified()
    }

    /// The entry of `rejected`: the check, with where the rule is, on which
    /// platform, and what the platform said.
    fn rejection_json(&self, platform: &str) -> Json {
        let mut members = self.members();
        members.insert("platform".to_owned(), Json::str(platform));
        members.insert("file".to_owned(), Json::opt_str(self.place.file.as_deref()));
        members.insert(
            "line".to_owned(),
            self.place.line.map_or(Json::Null, Json::from),
        );
        members.insert("message".to_owned(), Json::str(self.errors.join("; ")));
        Json::Object(members)
    }
}

/// Every check one platform's live validation ran.
#[derive(Debug, Default)]
struct CheckReport {
    checks: Vec<RuleCheck>,
    /// The tenants that refused the check itself, in order: their other
    /// rules were not sent, and the next tenant was checked (#1658, E8).
    refused: Vec<Refused>,
}

/// A tenant reported unreachable.
#[derive(Debug)]
struct Unreachable {
    tenant: String,
    host: String,
    message: String,
    timeouts: usize,
}

impl Unreachable {
    /// The result of a run whose tenant did not answer, with the advice.
    fn result(&self, platform: &str) -> CommandResult {
        let mut advice = format!(
            "check the '{}' tenant in {} and the network path to {}; behind a proxy, pass \
             opentide --proxy",
            self.tenant,
            config_path(platform),
            self.host
        );
        if self.timeouts > 0 {
            advice = format!(
                "if the tenant is up and only slow, raise the check timeout with --check-timeout \
                 or {CHECK_TIMEOUT_ENV}; otherwise {advice}"
            );
        }
        let mut result =
            failed(Some(platform), &self.message, ExitCode::Failure).with_code(TENANT_UNREACHABLE);
        result.data.insert("tenant".into(), Json::str(&self.tenant));
        result.data.insert("host".into(), Json::str(&self.host));
        result.data.insert("advice".into(), Json::str(advice));
        result
    }
}

/// A tenant that refused the check itself, not a query: the credential or
/// the account's rights (#1658, E8).
#[derive(Debug)]
struct Refused {
    tenant: String,
    host: String,
    message: String,
}

impl Refused {
    fn new(platform: &str, tenant: &str, host: &str, reason: &str) -> Self {
        Self::with_message(
            tenant,
            host,
            format!("{platform} tenant '{tenant}' refused the check: {reason}"),
        )
    }

    fn with_message(tenant: &str, host: &str, message: String) -> Self {
        Self {
            tenant: tenant.to_owned(),
            host: host.to_owned(),
            message,
        }
    }

    /// The failed result: the tenant, its host, why, and what to check.
    fn result(&self, platform: &str) -> CommandResult {
        let mut result = failed(Some(platform), &self.message, ExitCode::Failure)
            .with_code(AUTHENTICATION_FAILED);
        result.data.insert("tenant".into(), Json::str(&self.tenant));
        result.data.insert("host".into(), Json::str(&self.host));
        result.data.insert(
            "advice".into(),
            Json::str(refused_advice(platform, &self.tenant)),
        );
        result
    }
}

/// What to check on a tenant that refused the check: on Datadog, what a
/// `403` means with valid keys (#3415); elsewhere the credentials and the
/// account's rights.
fn refused_advice(platform: &str, tenant: &str) -> String {
    if platform == opentide_connectors::datadog::PLATFORM {
        return format!(
            "{} ('{tenant}' in {})",
            super::doctor::DATADOG_KEYS_FIX,
            config_path(platform)
        );
    }
    format!(
        "check the credentials of the '{tenant}' tenant in {} (the environment variables its \
         setup names) and the account's rights on the tenant",
        config_path(platform)
    )
}

/// Why the check stopped before it finished.
#[derive(Debug)]
enum Early {
    /// Credentials still `$NAME`, a setup that cannot be used, with the
    /// `failure.code` that names the cause, if any.
    Failed(String, Option<&'static str>),
    /// A tenant that cannot be reached.
    Unreachable(Unreachable),
    /// A tenant that refused the credential (or the account's rights): no
    /// query was checked there.
    Refused(Refused),
    /// Anything else, as `Type: detail`.
    Crashed(String),
}

/// The queries in a row that got no answer on one tenant.
#[derive(Debug)]
struct Streak {
    platform: String,
    tenant: String,
    host: String,
    timeout: f64,
    count: usize,
    ever_answered: bool,
    last_error: Option<String>,
}

impl Streak {
    fn new(platform: &str, tenant: &str, host: &str, timeout: f64) -> Self {
        Self {
            platform: platform.to_owned(),
            tenant: tenant.to_owned(),
            host: host.to_owned(),
            timeout,
            count: 0,
            ever_answered: false,
            last_error: None,
        }
    }

    fn answered(&mut self) {
        self.count = 0;
        self.ever_answered = true;
    }

    fn unreachable(&self, reason: String) -> Unreachable {
        Unreachable {
            tenant: self.tenant.clone(),
            host: self.host.clone(),
            message: format!(
                "Cannot reach {} tenant '{}' at {}: {reason}",
                self.platform, self.tenant, self.host
            ),
            timeouts: self.count,
        }
    }

    /// A query got no answer in time; *stalled* when the timeout may be a
    /// TLS handshake that never completed (a read timeout, not a gateway's
    /// answer).
    fn timed_out(&mut self, error: &str, stalled: bool) -> Result<(), Unreachable> {
        self.last_error = Some(error.to_owned());
        if !stalled {
            self.ever_answered = true;
        }
        self.count += 1;
        if self.count >= UNREACHABLE_AFTER_TIMEOUTS {
            return Err(self.unreachable(format!(
                "{} queries in a row got no answer within the {}s check timeout (the last: \
                 {error}); a tenant is reported unreachable after {UNREACHABLE_AFTER_TIMEOUTS} \
                 in a row",
                self.count, self.timeout
            )));
        }
        Ok(())
    }

    /// The streak after *found*, what a query of the tenant got, and whether
    /// it stops the tenant's check: a gateway or a read that timed out
    /// counts toward the streak, an answer (a refusal, an inconclusive
    /// answer or a search that ran out of time included) ends it, and any
    /// other connector error stops the check. Logs nothing: [`Asked::outcome`] reports the query.
    fn step(
        &mut self,
        found: &Result<LiveCheck, ConnectorError>,
        platform: &str,
        tenant: &str,
    ) -> Result<(), Early> {
        match found {
            Ok(_)
            | Err(
                ConnectorError::QueryTimedOut { .. }
                | ConnectorError::Refused { .. }
                | ConnectorError::Inconclusive { .. },
            ) => {
                self.answered();
                Ok(())
            }
            Err(ConnectorError::Gateway { message, .. }) => {
                self.timed_out(message, false).map_err(Early::Unreachable)
            }
            Err(ConnectorError::Timeout {
                address, seconds, ..
            }) => self
                .timed_out(&read_timeout_text(address, *seconds), true)
                .map_err(Early::Unreachable),
            Err(error) => Err(early(platform, tenant, &self.host, error)),
        }
    }

    /// The end of the tenant's batch: one that only ever timed out is unreachable.
    fn finish(&self) -> Result<(), Unreachable> {
        match (&self.last_error, self.ever_answered) {
            (Some(last), false) => Err(self.unreachable(format!(
                "it answered no request: {} timed out after {}s (the last: {last}). A \
                 connection that opens but never completes its TLS handshake, behind a proxy \
                 or a load balancer, looks like this",
                self.count, self.timeout
            ))),
            _ => Ok(()),
        }
    }
}

/// *timeout* seconds as a duration; a value too large for one waits forever
/// in effect (`--check-timeout 1e300` is a positive number).
fn seconds(timeout: f64) -> Duration {
    Duration::try_from_secs_f64(timeout).unwrap_or(Duration::MAX)
}

/// The text of a check that got no answer within *timeout* (`timeout_text`).
fn timeout_text(reason: &str, timeout: f64) -> String {
    format!(
        "no answer within the {timeout}s check timeout ({reason}). Raise it with \
         --check-timeout or {CHECK_TIMEOUT_ENV}, or make the query cheaper"
    )
}

/// The address an unreachable tenant is reported at.
fn tenant_host(platform: &str, tenant: &Configured) -> String {
    let text = |key: &str| tenant.setup.get(key).map(Json::to_text);
    let built_in = PlatformId::parse(platform);
    if built_in == Some(PlatformId::Splunk) {
        let url = text("url").unwrap_or_default();
        return match text("port") {
            Some(port) => format!("{url}:{port}"),
            None => url,
        };
    }
    if built_in == Some(PlatformId::GoogleSecops) {
        // The instance's endpoint, else its location's.
        return text("endpoint")
            .filter(|endpoint| !endpoint.is_empty())
            .or_else(|| {
                text("location")
                    .filter(|location| !location.is_empty())
                    .map(|location| opentide_compile::google_secops::default_endpoint(&location))
            })
            .unwrap_or_default();
    }
    if built_in == Some(PlatformId::Datadog) {
        // `api_url`, else the site's API host.
        return opentide_schema::configuration::models::datadog_base_url(
            text("site").as_deref(),
            text("api_url").as_deref(),
        )
        .unwrap_or_default();
    }
    text("url")
        .filter(|url| !url.is_empty())
        .unwrap_or_else(|| {
            built_in
                .and_then(opentide_connectors::tenant::default_host)
                .unwrap_or_default()
                .to_owned()
        })
}

/// A tenant's connection, made once per batch.
struct Connection {
    tenant: Tenant,
    http: HttpClient,
}

/// Why a tenant's connection cannot be made, with the `failure.code` that
/// says so when one does (`credential_unset`).
#[derive(Clone, Debug)]
struct Unusable {
    message: String,
    code: Option<&'static str>,
}

impl Unusable {
    fn plain(message: String) -> Self {
        Self {
            message,
            code: None,
        }
    }
}

impl From<Unusable> for Early {
    fn from(unusable: Unusable) -> Self {
        Early::Failed(unusable.message, unusable.code)
    }
}

/// The tenant's connection, or why it cannot be made.
fn connect(
    platform: &str,
    configured: &Configured,
    timeout: f64,
    cx: &Context<'_>,
    environment: &Environment,
) -> Result<Connection, Unusable> {
    if let Some(message) = unset_credentials(platform, configured, cx.env) {
        return Err(Unusable {
            message,
            code: Some(CREDENTIAL_UNSET),
        });
    }
    let settings = http_settings(platform, seconds(timeout));
    let (tenant, http) = opentide_connectors::connect(
        platform,
        &configured.name,
        &configured.setup,
        environment,
        Resolve::Counting,
        &settings,
        cx.proxy,
    )
    .map_err(|error| Unusable::plain(error.to_string()))?;
    Ok(Connection { tenant, http })
}

/// A timeout: the request was sent to *address* and got no complete answer
/// in *seconds* (nothing, a body that stalled, or one still coming at the
/// transport's deadline), worded as the connector's `ConnectorError::Timeout`.
fn read_timeout_text(address: &str, seconds: u64) -> String {
    format!("no complete answer from {address} within {seconds}s")
}

/// Runs the checks on every batch on the process's runtime: here, or on a
/// thread of its own with this thread's log subscriber when a host runs a
/// runtime here (`sync_call`).
fn check_batches(
    platform: &str,
    batches: &[Batch],
    timeout: f64,
    cx: &Context<'_>,
    compile: &opentide_compile::Context<'_>,
    root: &Path,
) -> (CheckReport, Result<(), Early>, Vec<Refused>) {
    let dispatch = tracing::dispatcher::get_default(Clone::clone);
    // The tenants that refused the check, kept outside the report so that a
    // later tenant's failure never hides them (#1658, E8).
    let refusals: Refusals = std::sync::Mutex::new(Vec::new());
    // The checks made so far, kept outside the run so that a tenant that
    // stops it never hides the queries already rejected.
    let mut report = CheckReport::default();
    let ran = opentide_connectors::runtime::sync_call(|| {
        tracing::dispatcher::with_default(&dispatch, || {
            opentide_connectors::runtime::block_on(async {
                let built_in = PlatformId::parse(platform);
                if built_in == Some(PlatformId::Elastic) {
                    elastic(batches, timeout, cx, compile, &refusals, &mut report).await
                } else if built_in == Some(PlatformId::GoogleSecops) {
                    google_secops(batches, timeout, cx, compile, &refusals, &mut report).await
                } else if built_in == Some(PlatformId::Datadog) {
                    datadog(batches, timeout, cx, compile, root, &refusals, &mut report).await
                } else if platform == harfanglab::PLATFORM {
                    harfanglab::check(batches, timeout, cx, compile, &refusals, &mut report).await
                } else {
                    generic(
                        platform,
                        batches,
                        timeout,
                        cx,
                        compile,
                        &refusals,
                        &mut report,
                    )
                    .await
                }
            })
        })
    });
    let refused = refusals
        .into_inner()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let checked = match ran {
        Ok(Ok(result)) => result,
        Ok(Err(message)) => Err(Early::Crashed(message.to_string())),
        Err(_) => Err(Early::Crashed("the check stopped unexpectedly".to_owned())),
    };
    (report, checked, refused)
}

/// The tenants that refused the check, in order.
type Refusals = std::sync::Mutex<Vec<Refused>>;

/// Keeps *refused*, logged as `tenant_check_refused` unless the platform
/// logged it in its own words (`logged`).
fn refuse(refusals: &Refusals, platform: &str, refused: Refused, logged: bool) {
    if !logged {
        tracing::error!(
            platform,
            tenant = refused.tenant.as_str(),
            error = refused.message.as_str(),
            critical = true,
            "tenant_check_refused"
        );
    }
    refusals
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .push(refused);
}

/// How many tenants of a platform `validate query --live` checks at once
/// (#1941). A tenant's own queries are asked one after another, so its
/// streak of timeouts counts them in the order a serial run does.
const TENANTS_AT_ONCE: usize = 4;

/// What a tenant's check met, in order: [`generic`] replays it.
enum Met<'b> {
    /// A rule whose queries could not be read.
    Unreadable {
        rule: &'b opentide_compile::Rule,
        error: String,
    },
    /// A rule's query, which found the tenant's connection cannot be made.
    Unusable {
        rule: &'b opentide_compile::Rule,
        unusable: Unusable,
    },
    /// A rule's query asked of the tenant, and what it got.
    Asked {
        rule: &'b opentide_compile::Rule,
        label: Option<String>,
        text: String,
        found: Box<Result<LiveCheck, ConnectorError>>,
        /// How long the platform says the query ran.
        run_time: Option<Duration>,
    },
}

/// How a tenant's check ended: every query asked, the tenant refused the
/// check (the next tenant is checked), or the check stops at this tenant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Ended {
    Done,
    Refused,
    Stopped,
}

/// What every tenant's queries are asked with.
struct Asking<'a> {
    platform: &'a str,
    timeout: f64,
    cx: &'a Context<'a>,
    environment: Environment,
    validator: &'a dyn opentide_connectors::connector::LiveValidator,
    window: TimeWindow,
    cancel: CancellationToken,
    /// `exclusions.toml`, whose entries the checked queries hold.
    exclusions: std::sync::Arc<opentide_schema::configuration::exclusions::WorkspaceExclusions>,
}

impl Asking<'_> {
    /// The queries of one tenant's batch, asked one after another, and what
    /// each got: until the last, or until the tenant's answers stop its
    /// check (refused, unreachable, a failure), as [`Asked::outcome`]
    /// decides. Nothing is logged or reported here: [`generic`] replays
    /// what it met, tenant by tenant.
    // unproved(pending #5282)
    async fn tenant<'b>(&self, batch: &'b Batch) -> (Vec<Met<'b>>, Ended) {
        let platform = self.platform;
        let tenant = &batch.tenant;
        let host = tenant_host(platform, tenant);
        let mut streak = Streak::new(platform, &tenant.name, &host, self.timeout);
        let mut connection: Option<Result<Connection, Unusable>> = None;
        let mut met = Vec::new();
        for sent in &batch.rules {
            let rule = &sent.rule;
            if rule.block(platform).is_none() {
                continue;
            }
            let queries = match rule_queries(rule, platform) {
                Ok(queries) => queries,
                Err(error) => {
                    met.push(Met::Unreadable {
                        rule,
                        error: error.to_string(),
                    });
                    continue;
                }
            };
            for mut item in queries {
                item.share(&self.exclusions, rule, platform);
                let today = opentide_compile::exclusions::day(self.cx.now);
                let text = match item.text_for(&tenant.name, today) {
                    Ok(text) => text,
                    Err(findings) => {
                        met.push(Met::Unreadable {
                            rule,
                            error: opentide_compile::exclusions::described(&findings),
                        });
                        continue;
                    }
                };
                let mut request = QueryRequest::new(
                    text,
                    item.language.as_deref().unwrap_or_default(),
                    self.window,
                );
                request.limit = 1;
                request.timeout = seconds(self.timeout);
                request.index = item.index.clone();
                let conn = connection.get_or_insert_with(|| {
                    connect(platform, tenant, self.timeout, self.cx, &self.environment)
                });
                let conn = match conn {
                    Ok(conn) => &*conn,
                    Err(unusable) => {
                        met.push(Met::Unusable {
                            rule,
                            unusable: unusable.clone(),
                        });
                        return (met, Ended::Stopped);
                    }
                };
                let context = TenantContext {
                    tenant: &conn.tenant,
                    http: &conn.http,
                    cancel: &self.cancel,
                };
                let found = watched(
                    self.validator.validate_timed(context, &request),
                    &self.cancel,
                    self.cx.interrupted,
                )
                .await;
                let (found, run_time) = match found {
                    Ok((check, run_time)) => (Ok(check), run_time),
                    Err(error) => (Err(error), None),
                };
                let step = streak.step(&found, platform, &tenant.name);
                met.push(Met::Asked {
                    rule,
                    label: item.label.clone(),
                    text: request.text,
                    found: Box::new(found),
                    run_time,
                });
                match step {
                    Ok(()) => {}
                    Err(Early::Refused(_)) => return (met, Ended::Refused),
                    Err(_) => return (met, Ended::Stopped),
                }
            }
        }
        // A tenant that only ever timed out, on fewer queries than the
        // streak needs, is unreachable too: the check stops here, and the
        // tenants after it are not started.
        if streak.finish().is_err() {
            return (met, Ended::Stopped);
        }
        (met, Ended::Done)
    }
}

/// Each rule's queries on each tenant, the
/// tenants [`TENANTS_AT_ONCE`] at a time (#1941). What each tenant met is
/// then logged and reported tenant by tenant, in the configuration's order,
/// as a serial run does: the same checks, log lines, refusals and failure,
/// whichever tenant answered first. A tenant's are replayed as soon as it
/// and every tenant before it have finished. A tenant that stops the check
/// stops it there: the tenants after it are not started, those running are
/// dropped, and nothing of theirs is reported.
async fn generic(
    platform: &str,
    batches: &[Batch],
    timeout: f64,
    cx: &Context<'_>,
    compile: &opentide_compile::Context<'_>,
    refusals: &Refusals,
    report: &mut CheckReport,
) -> Result<(), Early> {
    let validator = cx
        .registry
        .get(platform)
        .and_then(opentide_connectors::Platform::live_validator)
        .ok_or_else(|| Early::Crashed(format!("{platform} has no live validator")))?;
    let asking = Asking {
        platform,
        timeout,
        cx,
        environment: Environment::from_pairs(cx.env.iter()),
        validator,
        window: check_window(platform, cx.now),
        cancel: CancellationToken::new(),
        exclusions: std::sync::Arc::clone(&compile.config.exclusions),
    };
    let asking = &asking;
    let tenants = batches
        .iter()
        .map(|batch| async move {
            let (met, ended) = asking.tenant(batch).await;
            (batch, met, ended)
        })
        .collect();
    let mut checked = Ok(());
    in_order(
        tenants,
        TENANTS_AT_ONCE,
        |(_, _, ended)| *ended == Ended::Stopped,
        |(batch, met, _)| {
            if checked.is_ok() {
                checked = replay(platform, batch, met, timeout, refusals, report);
            }
        },
    )
    .await;
    checked
}

/// Logs and reports what one tenant's check met, as a serial run does:
/// `Ok` when the next tenant is checked (every query asked, or the tenant
/// refused the check), the failure that stops the check otherwise.
// unproved(pending #5282)
fn replay(
    platform: &str,
    batch: &Batch,
    met: Vec<Met<'_>>,
    timeout: f64,
    refusals: &Refusals,
    report: &mut CheckReport,
) -> Result<(), Early> {
    let tenant = &batch.tenant;
    let host = tenant_host(platform, tenant);
    let mut streak = Streak::new(platform, &tenant.name, &host, timeout);
    for met in met {
        let (rule, label, text, found, run_time) = match met {
            Met::Unreadable { rule, error } => {
                report
                    .checks
                    .push(rejected(platform, rule, &tenant.name, None, &error));
                continue;
            }
            Met::Unusable { rule, unusable } => {
                validating(rule, &tenant.name);
                return Err(unusable.into());
            }
            Met::Asked {
                rule,
                label,
                text,
                found,
                run_time,
            } => (rule, label, text, found, run_time),
        };
        validating(rule, &tenant.name);
        let asked = Asked {
            platform,
            rule,
            tenant: &tenant.name,
            label,
            timeout,
        };
        match asked.outcome(*found, &text, &mut streak) {
            Ok(check) => report.checks.push(RuleCheck {
                ran: run_time.map(Ran::block),
                ..check
            }),
            // The tenant refused the check itself: its other rules
            // were not sent, the next tenant is checked (#1658, E8).
            Err(Early::Refused(refused)) => {
                refuse(refusals, platform, refused, false);
                return Ok(());
            }
            Err(early) => return Err(early),
        }
    }
    streak.finish().map_err(Early::Unreachable)
}

/// The `validating_query` event of a rule's query on a tenant.
fn validating(rule: &opentide_compile::Rule, tenant: &str) {
    tracing::info!(
        rule_name = rule.name.as_str(),
        uuid = rule.uuid.as_str(),
        tenant,
        "validating_query"
    );
}

/// Runs *work*, at most *limit* at once, in the order given: a future
/// starts once every one before it has started. A *limit* of 0 counts as
/// 1: the work is run, one future at a time. Each result is handed to
/// *emit* in that order, as soon as it and every one before it are ready,
/// so a caller can report the first while the others run. Once a result
/// *stops* the run, the futures after it are dropped, started or not, and
/// *emit* gets nothing after it.
///
/// The work may borrow the command's context: the futures are polled here, in
/// this task, not spawned, so they need be neither `'static` nor `Send`.
async fn in_order<T, F: std::future::Future<Output = T>>(
    work: Vec<F>,
    limit: usize,
    stops: impl Fn(&T) -> bool,
    mut emit: impl FnMut(T),
) {
    use std::task::Poll;
    let limit = limit.max(1);
    let mut running: Vec<Option<std::pin::Pin<Box<F>>>> = work
        .into_iter()
        .map(|future| Some(Box::pin(future)))
        .collect();
    let mut done: Vec<Option<T>> = running.iter().map(|_| None).collect();
    // The results before `next` were emitted; those from `end` on never are.
    let mut end = running.len();
    let mut next = 0;
    std::future::poll_fn(|context| {
        let mut started = 0;
        let mut at = next;
        while at < end && started < limit {
            if let Some(future) = running[at].as_mut() {
                if let Poll::Ready(result) = future.as_mut().poll(context) {
                    running[at] = None;
                    if stops(&result) {
                        end = at + 1;
                        // Dropped now: a request in flight is aborted.
                        running.truncate(end);
                    }
                    done[at] = Some(result);
                } else {
                    started += 1;
                }
            }
            at += 1;
        }
        while next < end {
            let Some(result) = done[next].take() else {
                break;
            };
            emit(result);
            next += 1;
        }
        if next >= end {
            Poll::Ready(())
        } else {
            Poll::Pending
        }
    })
    .await;
}

/// The window a rule's query is checked over: Exabeam searches the 15
/// minutes before its end, the console's "Test Last 15 mins".
fn check_window(platform: &str, now: jiff::Timestamp) -> TimeWindow {
    let window = TimeWindow::check(now);
    if platform == opentide_compile::exabeam::PLATFORM {
        opentide_connectors::exabeam::rule_check_window(window.end)
    } else {
        window
    }
}

/// One query of a rule asked of a tenant (`check_rule`).
struct Asked<'a> {
    platform: &'a str,
    rule: &'a opentide_compile::Rule,
    tenant: &'a str,
    label: Option<String>,
    timeout: f64,
}

impl Asked<'_> {
    /// The query's check from what the tenant answered: a gateway or a
    /// read that timed out counts toward the tenant's streak of timeouts,
    /// and any other connector error stops the check.
    fn outcome(
        self,
        found: Result<LiveCheck, ConnectorError>,
        text: &str,
        streak: &mut Streak,
    ) -> Result<RuleCheck, Early> {
        let Self {
            platform,
            rule,
            tenant,
            label,
            timeout,
        } = self;
        let timed_out = |reason: &str| {
            timed_out(
                platform,
                rule,
                tenant,
                label.clone(),
                reason,
                timeout,
                Vec::new(),
            )
        };
        streak.step(&found, platform, tenant)?;
        Ok(match found {
            Ok(found) => answered(platform, rule, tenant, label.clone(), text, found),
            Err(
                ConnectorError::QueryTimedOut { message, .. }
                | ConnectorError::Gateway { message, .. },
            ) => timed_out(&message),
            Err(refused @ ConnectorError::Refused { .. }) => {
                rejected(platform, rule, tenant, label.clone(), &refused.text())
            }
            Err(answer @ ConnectorError::Inconclusive { .. }) => {
                unverified(platform, rule, tenant, label.clone(), &answer.text())
            }
            Err(ConnectorError::Timeout {
                address, seconds, ..
            }) => timed_out(&read_timeout_text(&address, seconds)),
            // [`Streak::step`] stopped the check on any other failure.
            Err(error) => return Err(early(platform, tenant, &streak.host, &error)),
        })
    }
}

/// A check's *warnings*, with why its search was partial: a query that "runs"
/// on part of the data says so.
fn live_warnings(mut warnings: Vec<String>, result: Option<&QueryOutcome>) -> Vec<String> {
    if let Some(Completeness::Partial(why)) = result.map(|result| &result.completeness)
        && !warnings.contains(why)
    {
        warnings.push(why.clone());
    }
    warnings
}

/// A query the tenant answered: its errors and warnings logged, and on
/// Defender a rejected query's XDR tables named.
// unproved(pending #5282)
fn answered(
    platform: &str,
    rule: &opentide_compile::Rule,
    tenant: &str,
    label: Option<String>,
    text: &str,
    mut found: LiveCheck,
) -> RuleCheck {
    found.warnings = live_warnings(found.warnings, found.result.as_ref());
    if PlatformId::parse(platform) == Some(PlatformId::MicrosoftDefender)
        && !found.errors.is_empty()
    {
        let mut tables =
            opentide_connectors::microsoft_defender::defender_xdr_tables_in_query(text);
        tables.sort();
        tables.dedup();
        let tables = if tables.is_empty() {
            "none".to_owned()
        } else {
            tables.join(", ")
        };
        let detail = format!(
            "{} ({}) | Detected Defender XDR tables: {tables} | {DEFENDER_COLUMNS_DOCS}",
            rule.name, rule.uuid
        );
        tracing::error!(
            detail = detail.as_str(),
            critical = true,
            "defender_xdr_custom_detection_query_is_missing_required_columns"
        );
    }
    for error in &found.errors {
        log_rejected(platform, rule, tenant, error);
    }
    for warning in &found.warnings {
        tracing::warn!(
            detail = format!("{} ({}) on {tenant}", rule.name, rule.uuid).as_str(),
            warning = warning.as_str(),
            "query_validation_warning"
        );
    }
    if found.errors.is_empty() {
        tracing::info!(rule_name = rule.name.as_str(), tenant, "valid_query");
    }
    RuleCheck {
        rule: rule.uuid.clone(),
        place: Place::of(rule, platform),
        name: rule.name.clone(),
        tenant: tenant.to_owned(),
        label,
        errors: found.errors,
        warnings: found.warnings,
        code: None,
        ran: None,
    }
}

/// A tenant's rules being checked one by one: what an answer, a refusal or a
/// timeout is recorded against.
struct TenantRun<'a> {
    platform: &'static str,
    tenant: &'a str,
    host: &'a str,
    timeout: f64,
    refusals: &'a Refusals,
    streak: Streak,
}

/// Whether a tenant's remaining rules are still checked.
enum Next {
    /// The next rule is checked.
    Rule,
    /// The tenant failed as a whole: the next tenant is checked.
    Tenant,
}

/// The rules of *batch* that have a block for *platform*.
fn rules_with_block<'a>(batch: &'a Batch, platform: &str) -> Vec<&'a opentide_compile::Rule> {
    batch
        .rules
        .iter()
        .map(|sent| &sent.rule)
        .filter(|rule| rule.block(platform).is_some())
        .collect()
}

/// What Google's answer for one rule came to: a verdict, a refusal of the
/// tenant, a timeout, or a failure that stops the check.
// unproved(pending #5282)
fn google_secops_outcome(
    run: &mut TenantRun<'_>,
    rule: &opentide_compile::Rule,
    found: Result<opentide_connectors::google_secops::RuleCheck, ConnectorError>,
    report: &mut CheckReport,
) -> Result<Next, Early> {
    let platform = run.platform;
    match found {
        Ok(check) => {
            run.streak.answered();
            for error in &check.errors {
                log_rejected(platform, rule, run.tenant, error);
            }
            for warning in &check.warnings {
                tracing::warn!(
                    detail = format!("{} ({}) on {}", rule.name, rule.uuid, run.tenant).as_str(),
                    warning = warning.as_str(),
                    "query_validation_warning"
                );
            }
            if check.errors.is_empty() {
                tracing::info!(
                    rule_name = rule.name.as_str(),
                    tenant = run.tenant,
                    "valid_query"
                );
            }
            report.checks.push(RuleCheck {
                rule: rule.uuid.clone(),
                place: Place::of(rule, platform),
                name: rule.name.clone(),
                tenant: run.tenant.to_owned(),
                label: None,
                errors: check.errors,
                warnings: check.warnings,
                code: None,
                ran: None,
            });
        }
        Err(refused @ ConnectorError::Authentication { .. }) => {
            // The instance refuses every rule alike: the tenant fails,
            // and no query of it counts as rejected (#1658, D4).
            let text = refused.text();
            tracing::error!(
                tenant = run.tenant,
                error = text.as_str(),
                critical = true,
                "google_secops_tenant_validation_failed"
            );
            // An answer: a refusal after timeouts is not an
            // unreachable tenant.
            run.streak.answered();
            refuse(
                run.refusals,
                platform,
                Refused::with_message(
                    run.tenant,
                    run.host,
                    format!("{platform} tenant '{}': {text}", run.tenant),
                ),
                true,
            );
            return Ok(Next::Tenant);
        }
        Err(ConnectorError::Timeout {
            address, seconds, ..
        }) => {
            let error = read_timeout_text(&address, seconds);
            run.streak
                .timed_out(&error, true)
                .map_err(Early::Unreachable)?;
            report.checks.push(timed_out(
                platform,
                rule,
                run.tenant,
                None,
                &error,
                run.timeout,
                Vec::new(),
            ));
        }
        Err(error) => return Err(early(platform, run.tenant, run.host, &error)),
    }
    Ok(Next::Rule)
}

/// Each rule's assembled YARA-L text,
/// compiled by `verifyRuleText` on every instance deploy would send it to.
/// Google's `ERROR` diagnostics fail the rule (`google_secops_compile_error`)
/// and its `WARNING` ones are warnings, each placed on the section key and
/// line it falls in; a `run_frequency` Google does not allow fails it too.
/// Credentials that cannot be loaded, or that the instance refuses, fail
/// the tenant: the check stops there, and no query counts as rejected.
async fn google_secops(
    batches: &[Batch],
    timeout: f64,
    cx: &Context<'_>,
    compile: &opentide_compile::Context<'_>,
    refusals: &Refusals,
    report: &mut CheckReport,
) -> Result<(), Early> {
    use opentide_connectors::google_secops::client::Client;
    use opentide_connectors::google_secops::{GoogleSecops, Instance, check_rule};
    let platform = "google_secops";
    let environment = Environment::from_pairs(cx.env.iter());
    let connector = GoogleSecops::new(environment.clone());
    let cancel = CancellationToken::new();
    for batch in batches {
        let tenant = &batch.tenant;
        let rules = rules_with_block(batch, platform);
        if rules.is_empty() {
            continue;
        }
        let host = tenant_host(platform, tenant);
        let conn = connect(platform, tenant, timeout, cx, &environment).map_err(Early::from)?;
        let ready = Instance::of(&conn.tenant).and_then(|instance| {
            connector
                .authorizer(&conn.tenant)
                .map(|authorizer| (instance, authorizer))
                .map_err(ConnectorError::from)
        });
        let (instance, authorizer) = match ready {
            Ok(ready) => ready,
            // Credentials that cannot be loaded: no rule can be checked on
            // the instance, so the tenant fails, not each query (#1658, D4).
            Err(error) => {
                refuse(
                    refusals,
                    platform,
                    Refused::with_message(
                        &tenant.name,
                        &host,
                        format!("{platform} tenant '{}': {}", tenant.name, error.text()),
                    ),
                    false,
                );
                continue;
            }
        };
        let context = TenantContext {
            tenant: &conn.tenant,
            http: &conn.http,
            cancel: &cancel,
        };
        let client = Client::new(context, &authorizer, &instance.endpoint, &instance.resource);
        let mut run = TenantRun {
            platform,
            tenant: &tenant.name,
            host: &host,
            timeout,
            refusals,
            streak: Streak::new(platform, &tenant.name, &host, timeout),
        };
        for rule in rules {
            tracing::info!(
                rule_name = rule.name.as_str(),
                uuid = rule.uuid.as_str(),
                tenant = tenant.name.as_str(),
                "validating_query"
            );
            let assembled =
                match opentide_compile::google_secops::assemble(compile, rule, &tenant.name) {
                    Ok(assembled) => assembled,
                    Err(error) => {
                        report.checks.push(rejected(
                            platform,
                            rule,
                            &tenant.name,
                            None,
                            &error.reason,
                        ));
                        continue;
                    }
                };
            let frequency = rule
                .block(platform)
                .and_then(|block| block.get("run_frequency"))
                .and_then(CJson::as_str);
            let found = watched(
                check_rule(&client, &assembled, frequency),
                &cancel,
                cx.interrupted,
            )
            .await;
            if let Next::Tenant = google_secops_outcome(&mut run, rule, found, report)? {
                break;
            }
        }
        run.streak.finish().map_err(Early::Unreachable)?;
    }
    Ok(())
}

/// What Datadog's answer for one rule came to: a verdict, a refusal of the
/// tenant, a timeout, or a failure that stops the check.
// unproved(pending #5282)
fn datadog_outcome(
    run: &mut TenantRun<'_>,
    rule: &opentide_compile::Rule,
    found: Result<LiveCheck, ConnectorError>,
    report: &mut CheckReport,
) -> Result<Next, Early> {
    let platform = run.platform;
    match found {
        Ok(check) => {
            run.streak.answered();
            for error in &check.errors {
                log_rejected(platform, rule, run.tenant, error);
            }
            if check.errors.is_empty() {
                tracing::info!(
                    rule_name = rule.name.as_str(),
                    tenant = run.tenant,
                    "valid_query"
                );
            }
            report.checks.push(RuleCheck {
                rule: rule.uuid.clone(),
                place: Place::of(rule, platform),
                name: rule.name.clone(),
                tenant: run.tenant.to_owned(),
                label: None,
                errors: check.errors,
                warnings: check.warnings,
                code: None,
                ran: None,
            });
        }
        Err(refused @ ConnectorError::Authentication { .. }) => {
            let text = refused.text();
            tracing::error!(
                tenant = run.tenant,
                error = text.as_str(),
                critical = true,
                "datadog_tenant_validation_failed"
            );
            run.streak.answered();
            refuse(
                run.refusals,
                platform,
                Refused::with_message(
                    run.tenant,
                    run.host,
                    format!("{platform} tenant '{}': {text}", run.tenant),
                ),
                true,
            );
            return Ok(Next::Tenant);
        }
        Err(ConnectorError::Timeout {
            address, seconds, ..
        }) => {
            let error = read_timeout_text(&address, seconds);
            run.streak
                .timed_out(&error, true)
                .map_err(Early::Unreachable)?;
            report.checks.push(timed_out(
                platform,
                rule,
                run.tenant,
                None,
                &error,
                run.timeout,
                Vec::new(),
            ));
        }
        Err(error) => return Err(early(platform, run.tenant, run.host, &error)),
    }
    Ok(Next::Rule)
}

/// A Datadog rule checked whole (RFC rfc-datadog-cloud-siem §8.2): each
/// rule compiled for every tenant deploy would send it to, then
/// `POST /security_monitoring/rules/validation`. Datadog's `errors[]` fail
/// the rule (`datadog_rule_invalid`); a rule that does not compile for the
/// tenant (an alias it lacks) fails with the compiler's reason. A refused
/// key fails the tenant: the check stops there, and no query counts as
/// rejected. A rule's `rules` resolve to the ids the deployment state
/// records on the tenant; one not deployed there fails the rule.
async fn datadog(
    batches: &[Batch],
    timeout: f64,
    cx: &Context<'_>,
    compile: &opentide_compile::Context<'_>,
    root: &Path,
    refusals: &Refusals,
    report: &mut CheckReport,
) -> Result<(), Early> {
    use opentide_connectors::datadog::{Datadog, check_rule};
    let platform = "datadog";
    let environment = Environment::from_pairs(cx.env.iter());
    let connector = Datadog::new();
    let cancel = CancellationToken::new();
    for batch in batches {
        let tenant = &batch.tenant;
        let rules = rules_with_block(batch, platform);
        if rules.is_empty() {
            continue;
        }
        let host = tenant_host(platform, tenant);
        let conn = connect(platform, tenant, timeout, cx, &environment).map_err(Early::from)?;
        let context = TenantContext {
            tenant: &conn.tenant,
            http: &conn.http,
            cancel: &cancel,
        };
        let session = match connector.session(context) {
            Ok(session) => session,
            Err(failure) => {
                let text = match failure {
                    opentide_connectors::datadog::Failure::Tenant(error) => error.to_string(),
                    opentide_connectors::datadog::Failure::NoAnswer(error) => error.text(),
                    other => format!("{other:?}"),
                };
                refuse(
                    refusals,
                    platform,
                    Refused::with_message(
                        &tenant.name,
                        &host,
                        format!("{platform} tenant '{}': {text}", tenant.name),
                    ),
                    false,
                );
                continue;
            }
        };
        let mut run = TenantRun {
            platform,
            tenant: &tenant.name,
            host: &host,
            timeout,
            refusals,
            streak: Streak::new(platform, &tenant.name, &host, timeout),
        };
        for rule in rules {
            tracing::info!(
                rule_name = rule.name.as_str(),
                uuid = rule.uuid.as_str(),
                tenant = tenant.name.as_str(),
                "validating_query"
            );
            let ids =
                opentide_compile::datadog::recorded_ids(&OsFs, root, &tenant.name, rule, false);
            let references = opentide_compile::datadog::References::Tenant {
                tenant: &tenant.name,
                ids: &ids,
            };
            match opentide_compile::datadog::compile_deployment_with(
                compile,
                rule,
                Some(&batch.table),
                references,
            ) {
                Ok(compiled) => {
                    let found = watched(
                        check_rule(&session, &compiled.body),
                        &cancel,
                        cx.interrupted,
                    )
                    .await;
                    if let Next::Tenant = datadog_outcome(&mut run, rule, found, report)? {
                        break;
                    }
                }
                Err(error) => {
                    // The compiler's code (an alias the tenant lacks, a named
                    // rule with no id there) leads the reason.
                    let reason = format!("{}: {}", error.code, error.reason);
                    report
                        .checks
                        .push(rejected(platform, rule, &tenant.name, None, &reason));
                }
            }
            // Its hunts after it, on Logs Search (#3416).
            if let Next::Tenant =
                hunts::check(&session, &mut run, rule, cx, &cancel, report).await?
            {
                break;
            }
        }
        run.streak.finish().map_err(Early::Unreachable)?;
    }
    Ok(())
}

/// A failure that stops the check.
fn early(platform: &str, tenant: &str, host: &str, error: &ConnectorError) -> Early {
    match error {
        ConnectorError::Unreachable {
            address, reason, ..
        } => Early::Unreachable(Unreachable {
            tenant: tenant.to_owned(),
            message: format!("Cannot reach {platform} tenant '{tenant}' at {address}: {reason}"),
            host: address.clone(),
            timeouts: 0,
        }),
        ConnectorError::Setup { message, .. } => Early::Failed(message.clone(), None),
        ConnectorError::Cancelled => Early::Failed("interrupted".to_owned(), None),
        ConnectorError::Authentication { message, .. } => {
            Early::Refused(Refused::new(platform, tenant, host, message))
        }
        other => Early::Crashed(other.to_string()),
    }
}

/// Logs a refusal.
fn log_rejected(platform: &str, rule: &opentide_compile::Rule, tenant: &str, error: &str) {
    tracing::error!(
        detail = format!(
            "{} ({}) on {platform} tenant {tenant}",
            rule.name, rule.uuid
        )
        .as_str(),
        reason = error,
        critical = true,
        "query_rejected"
    );
}

/// A refused check.
// unproved(pending #5282)
fn rejected(
    platform: &str,
    rule: &opentide_compile::Rule,
    tenant: &str,
    label: Option<String>,
    error: &str,
) -> RuleCheck {
    log_rejected(platform, rule, tenant, error);
    RuleCheck {
        rule: rule.uuid.clone(),
        place: Place::of(rule, platform),
        name: rule.name.clone(),
        tenant: tenant.to_owned(),
        label,
        errors: vec![error.to_owned()],
        warnings: Vec::new(),
        code: None,
        ran: None,
    }
}

/// A check the tenant answered with what says nothing about the query
/// (`unverified`, #3425): logged as a warning, not a rejection.
// unproved(pending #5282)
fn unverified(
    platform: &str,
    rule: &opentide_compile::Rule,
    tenant: &str,
    label: Option<String>,
    error: &str,
) -> RuleCheck {
    tracing::warn!(
        detail = format!(
            "{} ({}) on {platform} tenant {tenant}",
            rule.name, rule.uuid
        )
        .as_str(),
        reason = error,
        "query_unverified"
    );
    RuleCheck {
        rule: rule.uuid.clone(),
        place: Place::of(rule, platform),
        name: rule.name.clone(),
        tenant: tenant.to_owned(),
        label,
        errors: vec![error.to_owned()],
        warnings: Vec::new(),
        code: Some(QUERY_UNVERIFIED),
        ran: None,
    }
}

/// A check that got no answer within *timeout* (`timed_out`).
// unproved(pending #5282)
fn timed_out(
    platform: &str,
    rule: &opentide_compile::Rule,
    tenant: &str,
    label: Option<String>,
    reason: &str,
    timeout: f64,
    warnings: Vec<String>,
) -> RuleCheck {
    let error = timeout_text(reason, timeout);
    tracing::error!(
        detail = format!(
            "{} ({}) on {platform} tenant {tenant}",
            rule.name, rule.uuid
        )
        .as_str(),
        reason = error.as_str(),
        critical = true,
        "query_check_timed_out"
    );
    RuleCheck {
        rule: rule.uuid.clone(),
        place: Place::of(rule, platform),
        name: rule.name.clone(),
        tenant: tenant.to_owned(),
        label,
        errors: vec![error],
        warnings,
        code: Some(QUERY_CHECK_TIMEOUT),
        ran: None,
    }
}

// ---------------------------------------------------------------- Elastic

/// The `risk_band` advisory's log line.
fn log_risk_band(code: &str, legacy: &str, rule: &str, block: &CJson, severity: &str) {
    let score = match block.get("risk") {
        Some(CJson::Int(score)) => *score,
        Some(risk) => match risk.get("score") {
            Some(CJson::Int(score)) => *score,
            _ => 0,
        },
        None => 0,
    };
    let (low, high) = opentide_connectors::elastic::risk_band(severity).unwrap_or((0, 0));
    tracing::warn!(
        code,
        legacy_event = legacy,
        rule,
        severity,
        risk_score = score,
        expected_band = format!("{low}-{high}").as_str(),
        advice = format!(
            "risk score {score} is outside the RFC 0007 band ({low}-{high}) for severity \
             '{severity}'"
        )
        .as_str(),
        "risk_band"
    );
}

/// The EQL `maxspan` advisories' log line (`eql_maxspan_window` or
/// `eql_maxspan_lookback`).
fn log_eql_maxspan(
    code: &str,
    legacy: &str,
    rule: &str,
    block: &CJson,
    interval: &str,
    lookback: &str,
) {
    let query = block.get("query").map(Json::to_text).unwrap_or_default();
    let maxspan = opentide_connectors::elastic::eql_maxspan(&query)
        .map(|(text, _)| text)
        .unwrap_or_default();
    if code == "eql_maxspan_window" {
        tracing::warn!(
            code,
            legacy_event = legacy,
            rule,
            maxspan = maxspan.as_str(),
            interval,
            lookback,
            advice = format!(
                "EQL sequence maxspan ({maxspan}) exceeds the total search window \
                 interval + lookback ({interval} + {lookback}); sequences spanning the \
                 full maxspan cannot match"
            )
            .as_str(),
            "eql_maxspan_window"
        );
    } else {
        tracing::warn!(
            code,
            legacy_event = legacy,
            rule,
            maxspan = maxspan.as_str(),
            interval,
            lookback,
            advice = format!(
                "EQL sequence maxspan ({maxspan}) exceeds scheduling.lookback \
                 ({lookback}); sequences straddling two runs can be missed"
            )
            .as_str(),
            "eql_maxspan_lookback"
        );
    }
}

/// One advisory's log line.
fn log_advisory(code: &str, rule: &str, block: &CJson, tenant: &str, uuid: &str, severity: &str) {
    let scheduling = block.get("scheduling").filter(|s| s.is_filled());
    let text = |key: &str, default: &str| {
        scheduling
            .and_then(|s| s.get(key))
            .filter(|value| !value.is_null())
            .map_or_else(|| default.to_owned(), Json::to_text)
    };
    let interval = text("interval", "5m");
    let lookback = text("lookback", "1m");
    let legacy = opentide_connectors::elastic::legacy_event(code);
    match code {
        "lookback_zero" => tracing::warn!(
            code,
            legacy_event = legacy,
            rule,
            lookback = lookback.as_str(),
            advice = "scheduling.lookback is 0m; Elastic recommends at least 1m overlap",
            "lookback_zero"
        ),
        "lookback_long" => tracing::warn!(
            code,
            legacy_event = legacy,
            rule,
            lookback = lookback.as_str(),
            interval = interval.as_str(),
            advice = "scheduling.lookback exceeds 1h; in Elastic, lookback is additional overlap \
                      added to interval (from = now-(interval+lookback)), not the total query \
                      window",
            "lookback_long"
        ),
        "threshold_lookback" => tracing::warn!(
            code,
            legacy_event = legacy,
            rule,
            lookback = lookback.as_str(),
            interval = interval.as_str(),
            advice = "threshold rule has scheduling.lookback > scheduling.interval; threshold \
                      rules count across interval + lookback and do not deduplicate alerts \
                      across overlapping runs",
            "threshold_lookback"
        ),
        "esql_metadata_id" => tracing::warn!(
            code,
            legacy_event = legacy,
            rule,
            advice = "Non-aggregating ES|QL query lacks METADATA _id; alerts will not be \
                      deduplicated",
            "esql_metadata_id"
        ),
        "risk_band" => log_risk_band(code, legacy, rule, block, severity),
        "eql_maxspan_window" | "eql_maxspan_lookback" => {
            log_eql_maxspan(code, legacy, rule, block, &interval, &lookback);
        }
        "suppression_omitted_basic_license" => tracing::warn!(
            rule,
            rule_id = uuid,
            tenant,
            advice = "Tenant setup.suppression is false; alert_suppression will be omitted",
            "suppression_omitted_basic_license"
        ),
        _ => {}
    }
}

/// Why an Elastic rule's check failed.
enum RuleFailure {
    /// The tenant refused the rule.
    Rule(String),
    /// The tenant cannot check any rule.
    Tenant(String),
    /// The tenant could not be reached, or did not answer in time.
    Connector(ConnectorError),
    /// Anything else (a setup that cannot be used, a rule that does not compile).
    Other(Early),
}

/// One Elastic rule: the advisories, the Elasticsearch
/// checks, then a preview of the rule deploy would create.
// unproved(pending #5282)
async fn elastic_rule(
    connector: &Elastic,
    context: TenantContext<'_>,
    rule: &opentide_compile::Rule,
    batch: &Batch,
    compile: &opentide_compile::Context<'_>,
    now: jiff::Timestamp,
    warnings: &mut Vec<String>,
) -> Result<Option<Duration>, RuleFailure> {
    let Some(raw) = rule.block("elastic") else {
        return Ok(None);
    };
    let block = opentide_compile::preview::config_dump(
        opentide_schema::platforms::PlatformId::Elastic,
        raw,
    );
    let setup = opentide_compile::elastic::Setup::from_tenant(&batch.table);
    let payload = opentide_compile::elastic::compile(compile, rule, &setup)
        .map_err(|error| RuleFailure::Other(Early::Crashed(format!("CompileError: {error}"))))?;
    let severity = payload
        .get("severity")
        .and_then(CJson::as_str)
        .unwrap_or("low")
        .to_owned();
    let non_enterprise = opentide_compile::elastic::rule_techniques(compile, rule)
        .iter()
        .any(|id| {
            compile
                .attack
                .name(id)
                .is_some_and(opentide_compile::attack::non_enterprise)
        });
    let codes = opentide_connectors::elastic::advisories(
        &block,
        &severity,
        setup.suppression,
        non_enterprise,
    )
    .map_err(|error| RuleFailure::Other(Early::Failed(error.to_string(), None)))?;
    for code in &codes {
        log_advisory(
            code,
            &rule.name,
            &block,
            &batch.tenant.name,
            &rule.uuid,
            &severity,
        );
    }
    warnings.extend(codes);
    let index: Vec<String> = setup.index.clone().unwrap_or_default();
    match connector.live_checks(context, &block, &index).await {
        Ok(found) => {
            for warning in found {
                tracing::warn!(
                    rule = rule.name.as_str(),
                    warning = warning.as_str(),
                    "elasticsearch_check_warning"
                );
                warnings.push(warning);
            }
        }
        Err(ElasticError::Rule(message)) => return Err(RuleFailure::Rule(message)),
        Err(ElasticError::Tenant(message)) => return Err(RuleFailure::Tenant(message)),
        Err(ElasticError::Connector(error)) => return Err(RuleFailure::Connector(error)),
    }
    let preview = match connector.preview_rule(context, &payload, now).await {
        Ok(preview) => preview,
        Err(ConnectorError::Authentication { message, .. }) => {
            return Err(RuleFailure::Tenant(message));
        }
        Err(refused @ (ConnectorError::Refused { .. } | ConnectorError::QueryTimedOut { .. })) => {
            return Err(RuleFailure::Rule(refused.text()));
        }
        Err(error) => return Err(RuleFailure::Connector(error)),
    };
    if preview.is_aborted() {
        tracing::warn!(rule = rule.name.as_str(), "preview_inconclusive_aborted");
        warnings.push("Kibana aborted the preview before it finished".into());
    }
    let mut errors: Vec<String> = Vec::new();
    for log in preview.logs() {
        for warning in log.warnings() {
            tracing::warn!(
                rule = rule.name.as_str(),
                warning = warning.as_str(),
                "preview_log_warning"
            );
            warnings.push(warning);
        }
        for error in log.errors() {
            if error.contains("preview-index") || error.contains("preview.alerts") {
                return Err(RuleFailure::Tenant(format!(
                    "Tenant configuration error: missing preview-index privilege ({error})"
                )));
            }
            errors.push(error);
        }
    }
    if !errors.is_empty() {
        return Err(RuleFailure::Rule(format!(
            "Preview validation failed for rule '{}': {}",
            rule.name,
            errors.join("; ")
        )));
    }
    Ok(preview.slowest_run())
}

/// What one Elastic rule's check came to: an answer, a refusal of the
/// tenant or of the rule, a timeout, or a failure that stops the check.
// unproved(pending #5282)
fn elastic_outcome(
    run: &mut TenantRun<'_>,
    rule: &opentide_compile::Rule,
    outcome: Result<Option<Duration>, RuleFailure>,
    warnings: Vec<String>,
    report: &mut CheckReport,
) -> Result<Next, Early> {
    match outcome {
        Ok(run_time) => {
            run.streak.answered();
            if rule.block("elastic").is_some() {
                report.checks.push(RuleCheck {
                    rule: rule.uuid.clone(),
                    place: Place::of(rule, "elastic"),
                    name: rule.name.clone(),
                    tenant: run.tenant.to_owned(),
                    label: None,
                    errors: Vec::new(),
                    warnings,
                    code: None,
                    ran: run_time.map(Ran::block),
                });
            }
        }
        Err(RuleFailure::Tenant(error)) => {
            tracing::error!(
                rule = rule.name.as_str(),
                uuid = rule.uuid.as_str(),
                error = error.as_str(),
                critical = true,
                "elastic_tenant_validation_failed"
            );
            // The tenant refused the check itself (a key, a
            // privilege): its other rules are not sent, the next
            // tenant is checked (#1658, E8).
            // An answer: a refusal after timeouts is not an
            // unreachable tenant.
            run.streak.answered();
            refuse(
                run.refusals,
                "elastic",
                Refused::new("elastic", run.tenant, run.host, &error),
                true,
            );
            return Ok(Next::Tenant);
        }
        Err(RuleFailure::Rule(error)) => {
            run.streak.answered();
            report.checks.push(RuleCheck {
                rule: rule.uuid.clone(),
                place: Place::of(rule, "elastic"),
                name: rule.name.clone(),
                tenant: run.tenant.to_owned(),
                label: None,
                errors: vec![error.clone()],
                warnings,
                code: None,
                ran: None,
            });
            tracing::error!(
                rule = rule.name.as_str(),
                uuid = rule.uuid.as_str(),
                error = error.as_str(),
                critical = true,
                "elastic_rule_validation_failed"
            );
        }
        Err(RuleFailure::Connector(ConnectorError::Timeout {
            address, seconds, ..
        })) => {
            let error = read_timeout_text(&address, seconds);
            run.streak
                .timed_out(&error, true)
                .map_err(Early::Unreachable)?;
            report.checks.push(timed_out(
                "elastic",
                rule,
                run.tenant,
                None,
                &error,
                run.timeout,
                warnings,
            ));
        }
        Err(RuleFailure::Connector(ConnectorError::Gateway { message, .. })) => {
            run.streak
                .timed_out(&message, false)
                .map_err(Early::Unreachable)?;
            report.checks.push(timed_out(
                "elastic",
                rule,
                run.tenant,
                None,
                &message,
                run.timeout,
                warnings,
            ));
        }
        Err(RuleFailure::Connector(error)) => {
            return Err(early("elastic", run.tenant, run.host, &error));
        }
        Err(RuleFailure::Other(early)) => return Err(early),
    }
    Ok(Next::Rule)
}

/// Each rule checked as a whole on each tenant.
async fn elastic(
    batches: &[Batch],
    timeout: f64,
    cx: &Context<'_>,
    compile: &opentide_compile::Context<'_>,
    refusals: &Refusals,
    report: &mut CheckReport,
) -> Result<(), Early> {
    let environment = Environment::from_pairs(cx.env.iter());
    let connector = Elastic;
    let cancel = CancellationToken::new();
    for batch in batches {
        let tenant = &batch.tenant;
        let conn = connect("elastic", tenant, timeout, cx, &environment).map_err(Early::from)?;
        let host = tenant_host("elastic", tenant);
        let mut run = TenantRun {
            platform: "elastic",
            tenant: &tenant.name,
            host: &host,
            timeout,
            refusals,
            streak: Streak::new("elastic", &tenant.name, &host, timeout),
        };
        let context = TenantContext {
            tenant: &conn.tenant,
            http: &conn.http,
            cancel: &cancel,
        };
        for sent in &batch.rules {
            let rule = &sent.rule;
            let mut warnings = Vec::new();
            let outcome = watched(
                async {
                    Ok(elastic_rule(
                        &connector,
                        context,
                        rule,
                        batch,
                        compile,
                        cx.now,
                        &mut warnings,
                    )
                    .await)
                },
                &cancel,
                cx.interrupted,
            )
            .await;
            let outcome = match outcome {
                Ok(outcome) => outcome,
                Err(error) => Err(RuleFailure::Connector(error)),
            };
            if let Next::Tenant = elastic_outcome(&mut run, rule, outcome, warnings, report)? {
                break;
            }
        }
        run.streak.finish().map_err(Early::Unreachable)?;
    }
    Ok(())
}

/// The tenants' names, for tests.
#[cfg(test)]
fn tenant_names(batches: &[Batch]) -> Vec<String> {
    batches
        .iter()
        .map(|batch| batch.tenant.name.clone())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_check_whose_search_was_partial_warns_of_it() {
        let mut result = QueryOutcome {
            columns: Vec::new(),
            rows: Vec::new(),
            truncated: false,
            completeness: Completeness::Partial("the search timed out".into()),
            warnings: Vec::new(),
            vendor_query_id: None,
            sent: None,
            language: None,
        };
        let said = vec!["kept".to_owned()];
        assert_eq!(
            live_warnings(said.clone(), Some(&result)),
            ["kept", "the search timed out"]
        );
        result.completeness = Completeness::Complete;
        assert_eq!(live_warnings(said.clone(), Some(&result)), ["kept"]);
        assert_eq!(live_warnings(said, None), ["kept"]);
    }

    #[test]
    fn a_refused_datadog_tenant_is_advised_on_its_scopes_and_cloud_siem() {
        let advice = refused_advice("datadog", "eu");
        assert!(
            advice.contains("security_monitoring_rules_write"),
            "{advice}"
        );
        assert!(advice.contains("Cloud SIEM is activated"), "{advice}");
        assert!(
            advice.ends_with("('eu' in .opentide/configurations/platforms/datadog.toml)"),
            "{advice}"
        );
        assert_eq!(
            refused_advice("splunk", "eu"),
            "check the credentials of the 'eu' tenant in \
             .opentide/configurations/platforms/splunk.toml (the environment variables its setup \
             names) and the account's rights on the tenant"
        );
    }

    fn rule(yaml: &str) -> opentide_compile::Rule {
        let document = opentide_schema::node::load(yaml).unwrap();
        opentide_compile::Rule::new(document.root_node().unwrap(), None)
    }

    /// #3416: a tenant's Datadog check sends one query a rule and one a
    /// `system: datadog` hunt of its rules with a block; another platform's
    /// sends one a rule, whatever hunts its rules carry.
    #[test]
    fn a_datadog_check_counts_each_rules_datadog_hunts() {
        let hunts = "response:\n  procedure:\n    searches:\n      - system: datadog\n        \
                     query: a\n      - system: datadog\n        query: b\n";
        let sent = |yaml: String| Sent { rule: rule(&yaml) };
        let rules = [
            sent(format!(
                "name: A\nconfigurations:\n  datadog: {{}}\n  splunk: {{}}\n{hunts}"
            )),
            sent("name: B\nconfigurations:\n  datadog: {}\n".to_owned()),
            sent(format!("name: C\nconfigurations:\n  splunk: {{}}\n{hunts}")),
        ];
        assert_eq!(queries_sent("datadog", &rules), 5);
        assert_eq!(queries_sent("splunk", &rules), 3);
        assert_eq!(queries_sent("datadog", &[]), 0);
    }

    fn rejected_check(file: Option<&str>) -> RuleCheck {
        RuleCheck {
            rule: "00000000-0000-4000-8000-000000000001".into(),
            place: Place {
                file: file.map(str::to_owned),
                line: Some(9),
            },
            name: "R".into(),
            tenant: "lab".into(),
            label: None,
            errors: vec!["bad command".into()],
            warnings: Vec::new(),
            code: None,
            ran: None,
        }
    }

    fn failure_code(result: &CommandResult) -> Option<&str> {
        result.failure.code.as_deref()
    }

    #[test]
    fn a_tenant_that_refuses_the_credential_is_authentication_failed() {
        let early = early(
            "splunk",
            "lab",
            "host",
            &ConnectorError::authentication("splunk", "lab", None, "401"),
        );
        let runs = Vec::new();
        let reach = Reach {
            runs: &runs,
            tenants: Vec::new(),
        };
        let result = stopped_early("splunk", early, &reach);
        assert_eq!(failure_code(&result), Some(AUTHENTICATION_FAILED));
    }

    #[test]
    fn a_check_that_stops_early_keeps_the_queries_it_rejected() {
        let report = CheckReport {
            checks: vec![rejected_check(Some("rules/a.yaml"))],
            refused: Vec::new(),
        };
        let runs = Vec::new();
        let reach = Reach {
            runs: &runs,
            tenants: Vec::new(),
        };
        let unreachable = Early::Unreachable(Unreachable {
            tenant: "lab".into(),
            host: "h".into(),
            message: "down".into(),
            timeouts: 0,
        });
        let result = stopped_result("splunk", unreachable, &report, &reach, &[]);
        assert_eq!(failure_code(&result), Some(TENANT_UNREACHABLE));
        let rejected = result
            .data
            .get("rejected")
            .cloned()
            .expect("the rejected query is reported");
        let entry = rejected
            .as_array()
            .and_then(|items| items.first())
            .expect("one entry");
        assert_eq!(
            entry.get("file").and_then(Json::as_str),
            Some("rules/a.yaml")
        );
        assert_eq!(entry.get("line").and_then(Json::as_u64), Some(9));
        // A check that was rejected for want of an answer is not one.
        let mut slow = rejected_check(None);
        slow.code = Some(QUERY_CHECK_TIMEOUT);
        assert!(
            rejected_json(
                "splunk",
                &CheckReport {
                    checks: vec![slow],
                    refused: Vec::new(),
                }
            )
            .is_none()
        );
    }

    #[test]
    fn a_line_needs_its_file_and_falls_back_to_the_block() {
        let document = opentide_schema::node::load(
            "name: R\nconfigurations:\n  splunk:\n    status: STAGING\n  sentinel:\n    query: q\n",
        )
        .unwrap();
        let root = document.root_node().unwrap();
        let in_file = opentide_compile::Rule::new(root, Some("rules/r.yaml".into()));
        // A block with no `query` key: the block's own line.
        assert_eq!(Place::of(&in_file, "splunk").line, Some(3));
        assert_eq!(Place::of(&in_file, "sentinel").line, Some(6));
        assert_eq!(Place::of(&in_file, "elastic").line, None);
        let loose = opentide_compile::Rule::new(root, None);
        assert_eq!(Place::of(&loose, "sentinel").line, None);
    }

    #[test]
    fn rule_queries_follow_each_platform() {
        let r = rule(
            "name: R\nmetadata: {uuid: 00000000-0000-4000-8000-000000000001}\nconfigurations:\n  \
             carbon_black_cloud: {query: \"a\n  b   c \"}\n  sentinel_one:\n    condition:\n      \
             type: Correlation\n      correlation:\n        sub_queries: [{query: x}, {query: ' y '}]\n  \
             sentinel: {query: '  '}\n  microsoft_defender:\n    query: T\n    exclusions: [{name: a, owner: o, reason: r, raw: '| where a', tenants: [lab], expires: 2999-01-01}]\n",
        );
        let cb = rule_queries(&r, "carbon_black_cloud").unwrap();
        assert_eq!(cb[0].text, "a b c");
        let s1 = rule_queries(&r, "sentinel_one").unwrap();
        assert_eq!(s1.len(), 2);
        assert_eq!(s1[1].text, "y");
        assert_eq!(s1[1].label.as_deref(), Some("sub-query 2"));
        assert_eq!(
            rule_queries(&r, "sentinel").unwrap_err().to_string(),
            "rule \"R\" has an empty sentinel query"
        );
        assert_eq!(
            rule_queries(&r, "splunk").unwrap_err().to_string(),
            "rule \"R\" has no splunk configuration"
        );
        let defender = rule_queries(&r, "microsoft_defender").unwrap();
        let day = jiff::civil::date(2026, 1, 1);
        assert_eq!(defender[0].text_for("lab", day).unwrap(), "T\n| where a");
        assert_eq!(defender[0].text_for("prod", day).unwrap(), "T");
        let graylog = rule(
            "name: G\nmetadata: {uuid: 00000000-0000-4000-8000-000000000002}\nconfigurations:\n  \
             graylog: {query: 'source:host', streams: [sysmon, dns]}\n",
        );
        let gl = rule_queries(&graylog, "graylog").unwrap();
        assert_eq!(gl[0].text, "source:host");
        assert_eq!(gl[0].language.as_deref(), Some("lucene"));
        assert_eq!(gl[0].index, ["sysmon", "dns"]);
        let exabeam = rule(
            "name: R\nmetadata: {uuid: 00000000-0000-4000-8000-000000000001}\nconfigurations:\n  \
             exabeam:\n    sequences: [{query: ' a '}, {query: b}]\n",
        );
        let sequences = rule_queries(&exabeam, "exabeam").unwrap();
        let shown: Vec<(&str, &str, Option<&str>)> = sequences
            .iter()
            .map(|query| {
                (
                    query.text.as_str(),
                    query.language.as_deref().unwrap_or_default(),
                    query.label.as_deref(),
                )
            })
            .collect();
        assert_eq!(
            shown,
            [
                ("a", "exabeam", Some("sequence 1")),
                ("b", "exabeam", Some("sequence 2"))
            ]
        );
    }

    #[test]
    fn a_streak_reports_the_tenant_after_three_or_when_nothing_answered() {
        let mut streak = Streak::new("splunk", "lab", "splunk.invalid:8089", 5.0);
        assert!(streak.timed_out("timed out", false).is_ok());
        assert!(streak.finish().is_ok());
        let mut stalled = Streak::new("sentinel", "lab", "https://x", 5.0);
        stalled.timed_out("read", true).unwrap();
        let unreachable = stalled.finish().unwrap_err();
        assert!(unreachable.message.starts_with(
            "Cannot reach sentinel tenant 'lab' at https://x: it answered no request: 1 timed out after 5s"
        ));
        stalled.timed_out("read", true).unwrap();
        let third = stalled.timed_out("read", true).unwrap_err();
        assert_eq!(third.timeouts, 3);
        assert!(
            third
                .result("sentinel")
                .data
                .get("advice")
                .and_then(Json::as_str)
                .unwrap()
                .starts_with("if the tenant")
        );
        stalled.answered();
        assert!(stalled.finish().is_ok());
    }

    /// The keys of a result's data, in order.
    fn data_keys(result: &CommandResult) -> Vec<&str> {
        result.data.keys().map(String::as_str).collect()
    }

    #[test]
    fn a_typed_check_holds_the_keys_the_run_reports() {
        // The final result (#1949): a rejected query, one that got no answer
        // in time, a warning.
        let rejected = rejected_check(Some("rules/é.yaml"));
        let mut slow = rejected_check(None);
        slow.code = Some(QUERY_CHECK_TIMEOUT);
        slow.warnings = vec!["lent 😀".into()];
        let report = CheckReport {
            checks: vec![rejected, slow],
            refused: Vec::new(),
        };
        let runs = vec![StatusStrategy::Preview];
        let reach = Reach {
            runs: &runs,
            tenants: vec![("lé😀".into(), 2)],
        };
        let message = "Queries rejected on splunk · 2 checked on 1 tenant · 1 with no answer \
                       within 5s";
        let result = checked_result("splunk", &report, &reach, 5.0);
        assert_eq!(result.status, Status::Failed);
        assert_eq!(result.exit, ExitCode::Failure);
        assert_eq!(result.message.as_deref(), Some(message));
        assert_eq!(result.failure.code.as_deref(), Some(QUERY_REJECTED));
        assert_eq!(
            result.warnings,
            ["Query validation reported warnings for splunk"]
        );
        assert_eq!(
            result.summary,
            Object::from([
                ("queries".to_owned(), Json::Int(2)),
                ("tenants".to_owned(), Json::Int(1)),
            ])
        );
        assert_eq!(
            data_keys(&result),
            [
                "platform",
                "mode",
                "supported",
                "strategies",
                "queries_validated",
                "queries_per_tenant",
                "check_timeout",
                "timed_out",
                "advice",
                "rejected",
                "error",
            ]
        );
        let expected = Object::from([
            ("platform".to_owned(), Json::str("splunk")),
            ("mode".to_owned(), Json::str("live")),
            ("supported".to_owned(), Json::Bool(true)),
            ("strategies".to_owned(), names(&runs)),
            ("queries_validated".to_owned(), Json::Int(2)),
            (
                "queries_per_tenant".to_owned(),
                Json::object([("lé😀", Json::Int(2))]),
            ),
            ("check_timeout".to_owned(), Json::Float(5.0)),
            (
                "timed_out".to_owned(),
                Json::Array(vec![report.checks[1].to_json()]),
            ),
            (
                "advice".to_owned(),
                Json::str(format!(
                    "raise the check timeout with --check-timeout or {CHECK_TIMEOUT_ENV}, or \
                     make the queries cheaper"
                )),
            ),
            (
                "rejected".to_owned(),
                Json::Array(vec![report.checks[0].rejection_json("splunk")]),
            ),
            ("error".to_owned(), Json::str(message)),
        ]);
        assert_eq!(result.data, expected);
        let document = result.report(COMMAND).outcome;
        assert_eq!(document.exit_code, ExitCode::Failure);
        assert_eq!(document.message, message);
    }

    #[test]
    fn a_run_that_sent_nothing_exits_2_with_no_tenant_reached() {
        let runs = vec![StatusStrategy::Preview];
        let result = no_tenant_reached("é", 3, &runs, false);
        assert_eq!(result.status, Status::Skipped);
        assert_eq!(result.exit, ExitCode::Usage);
        assert_eq!(result.failure.code.as_deref(), Some("no_tenant_reached"));
        assert_eq!(
            result.message,
            Some(format!(
                "No query was sent: none of the 3 é rule(s) goes to a tenant in {}",
                config_path("é")
            ))
        );
        assert_eq!(
            data_keys(&result),
            [
                "platform",
                "mode",
                "supported",
                "strategies",
                "queries_validated",
                "queries_per_tenant",
                "advice",
            ]
        );
        assert_eq!(result.get("platform"), Some(&Json::str("é")));
        assert_eq!(result.get("queries_validated"), Some(&Json::Int(0)));
        assert_eq!(
            result.get("queries_per_tenant"),
            Some(&Json::Object(Object::new()))
        );
        assert_eq!(result.get("advice"), Some(&Json::str(NO_TENANT_ADVICE)));
        assert_eq!(result.report(COMMAND).outcome.exit_code, ExitCode::Usage);
    }

    #[test]
    fn a_typed_failure_holds_the_keys_the_tenants_refusal_reports() {
        // The tenant's failure, typed (#1949): its keys in order, its code
        // and its exit code.
        let refused = Refused::new("splunk", "lé😀", "h", "401");
        let advice = "check the credentials of the 'lé😀' tenant in \
             .opentide/configurations/platforms/splunk.toml (the environment variables its \
             setup names) and the account's rights on the tenant";
        let result = refused.result("splunk");
        assert_eq!(result.status, Status::Failed);
        assert_eq!(result.exit, ExitCode::Failure);
        assert_eq!(result.failure.code.as_deref(), Some(AUTHENTICATION_FAILED));
        assert_eq!(result.message.as_deref(), Some(refused.message.as_str()));
        assert_eq!(
            data_keys(&result),
            ["platform", "mode", "supported", "tenant", "host", "advice"]
        );
        assert_eq!(result.get("platform"), Some(&Json::str("splunk")));
        assert_eq!(result.get("tenant"), Some(&Json::str("lé😀")));
        assert_eq!(result.get("host"), Some(&Json::str("h")));
        assert_eq!(result.get("advice"), Some(&Json::str(advice)));
        let report = result.report(COMMAND);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(
            report.outcome.failure.map(|failure| failure.code),
            Some(AUTHENTICATION_FAILED.to_owned())
        );
    }

    #[test]
    fn results_read_into_the_envelope_with_their_failure_code_and_warnings() {
        let mut result = failed(Some("splunk"), "nope", ExitCode::Usage).with_code("usage_error");
        result.warnings.push("w".to_owned());
        let report = result.report(COMMAND);
        assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        assert_eq!(report.outcome.status, Status::Failed);
        assert_eq!(report.warnings, ["w"]);
        let failure = report.outcome.failure.unwrap();
        assert_eq!(failure.code, "usage_error");
        assert_eq!(failure.message, "nope");
        let keys: Vec<&str> = report
            .outcome
            .data
            .iter()
            .map(|(k, _)| k.as_str())
            .collect();
        assert_eq!(keys, ["platform", "mode", "supported"]);
        let skipped = CommandResult {
            status: Status::Skipped,
            exit: ExitCode::Usage,
            ..CommandResult::default()
        }
        .report(COMMAND);
        assert_eq!(skipped.outcome.failure.unwrap().code, "not_run");
        let passed = CommandResult {
            status: Status::Passed,
            ..CommandResult::default()
        }
        .report(COMMAND);
        assert!(passed.outcome.failure.is_none());
        assert!(tenant_names(&[]).is_empty());
    }

    #[test]
    fn hosts_and_timeouts_read_from_the_tenant_setup() {
        let tenant = |pairs: &[(&str, CJson)]| Configured {
            name: "lab".into(),
            setup: pairs
                .iter()
                .map(|(key, value)| ((*key).to_owned(), value.clone()))
                .collect(),
        };
        assert_eq!(
            tenant_host(
                "splunk",
                &tenant(&[
                    ("url", CJson::Str("s.invalid".into())),
                    ("port", CJson::Int(8089))
                ])
            ),
            "s.invalid:8089"
        );
        assert_eq!(
            tenant_host("sentinel", &tenant(&[])),
            "https://api.loganalytics.io"
        );
        assert_eq!(
            tenant_host(
                "google_secops",
                &tenant(&[("location", CJson::Str("eu".into()))])
            ),
            "https://eu-chronicle.googleapis.com"
        );
        assert_eq!(
            tenant_host(
                "google_secops",
                &tenant(&[
                    ("location", CJson::Str("eu".into())),
                    ("endpoint", CJson::Str("https://proxy.invalid".into()))
                ])
            ),
            "https://proxy.invalid"
        );
        assert_eq!(tenant_host("google_secops", &tenant(&[])), "");
        assert_eq!(
            read_timeout_text("https://s1.invalid", 5),
            "no complete answer from https://s1.invalid within 5s"
        );
        assert_eq!(seconds(1e300), Duration::MAX);
        assert_eq!(seconds(2.5), Duration::from_millis(2500));
        assert!(timeout_text("r", 2.5).starts_with("no answer within the 2.5s check timeout (r)."));
    }
}

#[cfg(test)]
mod in_order_tests {
    use super::in_order;
    use std::cell::RefCell;
    use std::future::Future;
    use std::pin::{Pin, pin};
    use std::rc::Rc;
    use std::task::{Context, Poll, Waker};

    /// What the gates saw.
    #[derive(Default)]
    struct Seen {
        /// The gates opened so far, by index.
        open: Vec<bool>,
        /// Every poll, by the polled gate's index.
        polled: Vec<usize>,
        /// The gates polled and pending now.
        running: Vec<usize>,
        /// The most gates pending at once.
        most: usize,
        /// The gates dropped before they finished.
        dropped: Vec<usize>,
    }

    /// Pending until its gate opens, then its index.
    struct Gate {
        id: usize,
        done: bool,
        seen: Rc<RefCell<Seen>>,
    }

    impl Future for Gate {
        type Output = usize;

        fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<usize> {
            assert!(!self.done, "gate {} polled after it finished", self.id);
            let id = self.id;
            let ready = {
                let mut seen = self.seen.borrow_mut();
                seen.polled.push(id);
                if seen.open[id] {
                    seen.running.retain(|&running| running != id);
                    true
                } else {
                    if !seen.running.contains(&id) {
                        seen.running.push(id);
                    }
                    seen.most = seen.most.max(seen.running.len());
                    false
                }
            };
            if ready {
                self.done = true;
                Poll::Ready(id)
            } else {
                Poll::Pending
            }
        }
    }

    impl Drop for Gate {
        fn drop(&mut self) {
            if !self.done {
                self.seen.borrow_mut().dropped.push(self.id);
            }
        }
    }

    /// A run of `in_order` over gates.
    struct Trace {
        seen: Seen,
        /// What was emitted after each step: the first poll, then each
        /// gate of `opens` opened and the run polled again.
        emitted: Vec<Vec<usize>>,
        /// The step after which the run finished.
        finished: Option<usize>,
    }

    /// `in_order` over `n` gates, at most `limit` at once, a gate in `stop`
    /// stopping it; the gates of `opens` opened one by one.
    fn drive(n: usize, limit: usize, stop: &[usize], opens: &[usize]) -> Trace {
        let seen = Rc::new(RefCell::new(Seen {
            open: vec![false; n],
            ..Seen::default()
        }));
        let gates = (0..n)
            .map(|id| Gate {
                id,
                done: false,
                seen: Rc::clone(&seen),
            })
            .collect();
        let out = RefCell::new(Vec::new());
        let mut emitted = Vec::new();
        let mut finished = None;
        {
            let mut run = pin!(in_order(
                gates,
                limit,
                |id| stop.contains(id),
                |id| out.borrow_mut().push(id),
            ));
            let mut context = Context::from_waker(Waker::noop());
            for step in 0..=opens.len() {
                if step > 0 {
                    seen.borrow_mut().open[opens[step - 1]] = true;
                }
                let ready = run.as_mut().poll(&mut context).is_ready();
                emitted.push(out.borrow().clone());
                if ready {
                    finished = Some(step);
                    break;
                }
            }
        }
        let seen = std::mem::take(&mut *seen.borrow_mut());
        Trace {
            seen,
            emitted,
            finished,
        }
    }

    #[test]
    fn results_keep_the_order_given_when_later_work_finishes_first() {
        let trace = drive(4, 4, &[], &[3, 2, 1, 0]);
        assert_eq!(trace.emitted[1..4], [Vec::<usize>::new(), vec![], vec![]]);
        assert_eq!(trace.emitted[4], [0, 1, 2, 3]);
        assert_eq!(trace.finished, Some(4));
    }

    #[test]
    fn the_head_is_emitted_as_soon_as_it_is_ready() {
        let trace = drive(3, 3, &[], &[0, 2, 1]);
        assert_eq!(trace.emitted, [vec![], vec![0], vec![0], vec![0, 1, 2]]);
    }

    #[test]
    fn never_more_than_limit_run_at_once() {
        let trace = drive(6, 2, &[], &[1, 3, 0, 2, 5, 4]);
        assert_eq!(trace.seen.most, 2);
        assert_eq!(trace.finished, Some(6));
        assert_eq!(trace.emitted[6], [0, 1, 2, 3, 4, 5]);
        // The first poll starts the first two, no more.
        assert_eq!(trace.seen.polled[..2], [0, 1]);
        assert_eq!(
            trace.seen.polled[2], 0,
            "the second poll starts at the head"
        );
    }

    #[test]
    fn a_stop_cuts_the_end_and_an_earlier_stop_cuts_it_further() {
        let trace = drive(6, 6, &[1, 3], &[3, 1, 0]);
        // Gate 3 stops the run: 4 and 5 are dropped at once.
        assert_eq!(trace.seen.dropped[..2], [4, 5]);
        assert_eq!(trace.emitted[1], Vec::<usize>::new());
        // Gate 1 stops it earlier: 2 is dropped too, 3 is never emitted.
        assert_eq!(trace.seen.dropped[2..], [2]);
        assert_eq!(trace.emitted[2], Vec::<usize>::new());
        assert_eq!(trace.emitted[3], [0, 1]);
        assert_eq!(trace.finished, Some(3));
    }

    #[test]
    fn work_past_a_stop_is_never_polled() {
        let trace = drive(6, 2, &[0], &[0]);
        assert_eq!(trace.finished, Some(1));
        assert_eq!(trace.emitted[1], [0]);
        for later in 2..6 {
            assert!(!trace.seen.polled.contains(&later), "{later} was polled");
        }
        assert_eq!(trace.seen.dropped, [1, 2, 3, 4, 5]);
    }

    #[test]
    fn empty_work_finishes_at_once() {
        let trace = drive(0, 4, &[], &[]);
        assert_eq!(trace.finished, Some(0));
        assert_eq!(trace.emitted, [Vec::<usize>::new()]);
    }

    #[test]
    fn a_limit_of_zero_runs_one_at_a_time() {
        let trace = drive(3, 0, &[], &[0, 1, 2]);
        assert_eq!(trace.seen.most, 1);
        assert_eq!(trace.finished, Some(3));
        assert_eq!(trace.emitted[3], [0, 1, 2]);
    }
}

#[cfg(test)]
mod outcome_tests {
    use std::sync::{Arc, Mutex};

    use opentide_connectors::google_secops::RuleCheck as GoogleCheck;
    use serde_json::{Value, json};

    use super::*;
    use crate::logging::{Config, LogLayer, Sink, subscriber};
    use crate::redact::Redactor;

    /// The log of one test, each line an event.
    #[derive(Clone, Default)]
    struct Buffer(Arc<Mutex<Vec<u8>>>);

    impl std::io::Write for Buffer {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0.lock().unwrap().extend_from_slice(bytes);
            Ok(bytes.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    /// What `work` returns and the events it logs, without their times.
    pub(super) fn logged<T>(work: impl FnOnce() -> T) -> (T, Vec<Value>) {
        crate::logging::keep_callsites_enabled();
        let buffer = Buffer::default();
        let sink: Sink = Arc::new(Mutex::new(buffer.clone()));
        let layer = LogLayer::new(
            Config {
                debug: true,
                quiet: false,
                json_lines: true,
                colour: crate::render::text::Colour::None,
            },
            sink,
            Redactor::new(Vec::new(), Vec::new()),
            String::new,
        );
        let out = tracing::subscriber::with_default(subscriber(layer), work);
        let text = String::from_utf8(buffer.0.lock().unwrap().clone()).unwrap();
        let events = text
            .lines()
            .map(|line| {
                let mut event: Value = serde_json::from_str(line).unwrap();
                event.as_object_mut().unwrap().remove("timestamp");
                event
            })
            .collect();
        (out, events)
    }

    /// The rule `R` of `yaml`'s blocks, in `rules/r.yaml`.
    fn filed(configurations: &str) -> opentide_compile::Rule {
        let yaml = format!("name: R\nmetadata:\n  uuid: u-1\nconfigurations:\n{configurations}");
        let document = opentide_schema::node::load(&yaml).unwrap();
        opentide_compile::Rule::new(document.root_node().unwrap(), Some("rules/r.yaml".into()))
    }

    /// Every field of the checks.
    fn shown(report: &CheckReport) -> Vec<Value> {
        report
            .checks
            .iter()
            .map(|check| {
                json!({
                    "rule": check.rule, "name": check.name, "tenant": check.tenant,
                    "label": check.label, "errors": check.errors, "warnings": check.warnings,
                    "code": check.code, "file": check.place.file, "line": check.place.line,
                })
            })
            .collect()
    }

    fn tenant_run<'a>(platform: &'static str, refusals: &'a Refusals) -> TenantRun<'a> {
        TenantRun {
            platform,
            tenant: "lab",
            host: "https://h.invalid",
            timeout: 5.0,
            refusals,
            streak: Streak::new(platform, "lab", "https://h.invalid", 5.0),
        }
    }

    /// Each refusal's tenant, host and message.
    fn refused_of(refusals: &Refusals) -> Vec<(String, String, String)> {
        refusals
            .lock()
            .unwrap()
            .iter()
            .map(|refused| {
                (
                    refused.tenant.clone(),
                    refused.host.clone(),
                    refused.message.clone(),
                )
            })
            .collect()
    }

    fn no_answer(platform: &str) -> ConnectorError {
        ConnectorError::Timeout {
            platform: platform.into(),
            tenant: "lab".into(),
            address: "https://h.invalid".into(),
            seconds: 5,
        }
    }

    const NO_ANSWER: &str = "no answer within the 5s check timeout (no complete answer from \
                             https://h.invalid within 5s). Raise it with --check-timeout or \
                             OPENTIDE_QUERY_CHECK_TIMEOUT, or make the query cheaper";

    /// One rule's answer on a tenant of Google `SecOps` or Datadog.
    fn answer(
        platform: &str,
        run: &mut TenantRun<'_>,
        rule: &opentide_compile::Rule,
        found: Result<(Vec<String>, Vec<String>), ConnectorError>,
        report: &mut CheckReport,
    ) -> Result<Next, Early> {
        if platform == "datadog" {
            let found = found.map(|(errors, warnings)| LiveCheck {
                errors,
                warnings,
                ..LiveCheck::default()
            });
            datadog_outcome(run, rule, found, report)
        } else {
            let found = found.map(|(errors, warnings)| GoogleCheck { errors, warnings });
            google_secops_outcome(run, rule, found, report)
        }
    }

    const PLATFORMS: [&str; 2] = ["google_secops", "datadog"];

    #[test]
    fn a_verdict_is_recorded_for_the_rule_and_said_in_the_log() {
        for platform in PLATFORMS {
            let rule = filed(&format!("  {platform}:\n    query: q\n"));
            let refusals = Refusals::default();
            let mut run = tenant_run(platform, &refusals);
            run.streak.count = 2;
            let mut report = CheckReport::default();
            let (next, events) = logged(|| {
                let refused = answer(
                    platform,
                    &mut run,
                    &rule,
                    Ok((vec!["bad match".into()], vec!["slow".into()])),
                    &mut report,
                );
                let passed = answer(
                    platform,
                    &mut run,
                    &rule,
                    Ok((Vec::new(), Vec::new())),
                    &mut report,
                );
                (refused, passed)
            });
            assert!(matches!(next, (Ok(Next::Rule), Ok(Next::Rule))));
            assert_eq!((run.streak.count, run.streak.ever_answered), (0, true));
            let check = |errors: Value, warnings: Value| {
                json!({
                    "rule": "u-1", "name": "R", "tenant": "lab", "label": null,
                    "errors": errors, "warnings": warnings, "code": null,
                    "file": "rules/r.yaml", "line": 6,
                })
            };
            assert_eq!(
                shown(&report),
                [
                    check(json!(["bad match"]), json!(["slow"])),
                    check(json!([]), json!([])),
                ]
            );
            let mut expected = vec![json!({
                "detail": format!("R (u-1) on {platform} tenant lab"),
                "reason": "bad match", "event": "query_rejected", "level": "critical",
            })];
            // Datadog's validation answers no warnings, so none is logged.
            if platform == "google_secops" {
                expected.push(json!({
                    "detail": "R (u-1) on lab", "warning": "slow",
                    "event": "query_validation_warning", "level": "warning",
                }));
            }
            expected.push(json!({
                "rule_name": "R", "tenant": "lab", "event": "valid_query", "level": "info",
            }));
            assert_eq!(events, expected, "{platform}");
            assert!(refused_of(&refusals).is_empty());
        }
    }

    /// A refused key judges no rule: the tenant fails, once, in its own
    /// event, and a streak of timeouts before it is forgotten.
    #[test]
    fn a_refused_key_fails_the_tenant_and_judges_no_rule() {
        for platform in PLATFORMS {
            let rule = filed(&format!("  {platform}:\n    query: q\n"));
            let refusals = Refusals::default();
            let mut run = tenant_run(platform, &refusals);
            run.streak.count = 2;
            let mut report = CheckReport::default();
            let refused = ConnectorError::authentication(platform, "lab", Some(401), "key revoked");
            let text = refused.text();
            assert!(text.contains("key revoked"), "{text}");
            let (next, events) =
                logged(|| answer(platform, &mut run, &rule, Err(refused), &mut report));
            assert!(matches!(next, Ok(Next::Tenant)));
            assert!(report.checks.is_empty());
            assert_eq!((run.streak.count, run.streak.ever_answered), (0, true));
            assert_eq!(
                refused_of(&refusals),
                [(
                    "lab".to_owned(),
                    "https://h.invalid".to_owned(),
                    format!("{platform} tenant 'lab': {text}"),
                )]
            );
            assert_eq!(
                events,
                [json!({
                    "tenant": "lab", "error": text, "level": "critical",
                    "event": format!("{platform}_tenant_validation_failed"),
                })]
            );
        }
    }

    #[test]
    fn a_rule_with_no_answer_fails_and_the_third_in_a_row_is_the_tenants_failure() {
        for platform in PLATFORMS {
            let rule = filed(&format!("  {platform}:\n    query: q\n"));
            let refusals = Refusals::default();
            let mut run = tenant_run(platform, &refusals);
            let mut report = CheckReport::default();
            let mut ask = || {
                answer(
                    platform,
                    &mut run,
                    &rule,
                    Err(no_answer(platform)),
                    &mut report,
                )
            };
            assert!(matches!(ask(), Ok(Next::Rule)));
            assert!(matches!(ask(), Ok(Next::Rule)));
            let Err(Early::Unreachable(unreachable)) = ask() else {
                panic!("the third timeout stops the check")
            };
            assert_eq!(unreachable.timeouts, 3);
            assert_eq!(unreachable.tenant, "lab");
            let check = json!({
                "rule": "u-1", "name": "R", "tenant": "lab", "label": null,
                "errors": [NO_ANSWER], "warnings": [], "code": "query_check_timeout",
                "file": "rules/r.yaml", "line": 6,
            });
            assert_eq!(shown(&report), [check.clone(), check]);
            // A tenant whose only rule got no answer was never heard from.
            let mut run = tenant_run(platform, &refusals);
            let found = Err(no_answer(platform));
            let next = answer(platform, &mut run, &rule, found, &mut report);
            assert!(matches!(next, Ok(Next::Rule)));
            let Err(unheard) = run.streak.finish() else {
                panic!("{platform}: unreachable")
            };
            assert!(
                unheard
                    .message
                    .contains(": it answered no request: 1 timed out after "),
                "{}",
                unheard.message
            );
        }
    }

    /// Any other failure judges nothing and stops the check.
    #[test]
    fn a_cancelled_check_records_no_verdict() {
        for platform in PLATFORMS {
            let rule = filed(&format!("  {platform}:\n    query: q\n"));
            let refusals = Refusals::default();
            let mut run = tenant_run(platform, &refusals);
            let mut report = CheckReport::default();
            let next = answer(
                platform,
                &mut run,
                &rule,
                Err(ConnectorError::Cancelled),
                &mut report,
            );
            assert!(matches!(
                next,
                Err(Early::Failed(message, None)) if message == "interrupted"
            ));
            assert!(report.checks.is_empty());
        }
    }

    /// Defender XDR's columns are named with the tables the query reads, each
    /// once and in order, or `none`.
    #[test]
    fn a_refused_defender_query_names_the_xdr_tables_it_reads() {
        let rule = filed("  microsoft_defender:\n    query: q\n");
        for (query, tables) in [
            (
                "union EmailEvents, DeviceProcessEvents, EmailEvents",
                "DeviceProcessEvents, EmailEvents",
            ),
            ("SecurityEvent | take 1", "none"),
        ] {
            let found = LiveCheck {
                errors: vec!["no ReportId".into()],
                ..LiveCheck::default()
            };
            let (check, events) =
                logged(|| answered("microsoft_defender", &rule, "lab", None, query, found));
            assert_eq!(check.errors, ["no ReportId"]);
            assert_eq!(
                events[0],
                json!({
                    "detail": format!(
                        "R (u-1) | Detected Defender XDR tables: {tables} | \
                         {DEFENDER_COLUMNS_DOCS}"
                    ),
                    "event": "defender_xdr_custom_detection_query_is_missing_required_columns",
                    "level": "critical",
                })
            );
            assert_eq!(events.len(), 2);
        }
    }

    /// An Elastic advisory's line carries what the rule set, else Elastic's
    /// own defaults (`interval` 5m, `lookback` 1m).
    #[test]
    fn each_elastic_advisory_is_logged_with_what_it_read() {
        let zero = filed("  elastic:\n    scheduling:\n      lookback: 0m\n");
        let long = filed("  elastic:\n    scheduling:\n      lookback: 2h\n");
        let often = filed("  elastic:\n    scheduling:\n      interval: 30s\n");
        let unset = filed("  elastic:\n    query: q\n");
        let cases: [(&str, &opentide_compile::Rule, Value); 4] = [
            (
                "lookback_zero",
                &zero,
                json!({
                    "lookback": "0m",
                    "advice": "scheduling.lookback is 0m; Elastic recommends at least 1m overlap",
                }),
            ),
            (
                "lookback_long",
                &long,
                json!({
                    "lookback": "2h", "interval": "5m",
                    "advice": "scheduling.lookback exceeds 1h; in Elastic, lookback is \
                               additional overlap added to interval (from = \
                               now-(interval+lookback)), not the total query window",
                }),
            ),
            (
                "threshold_lookback",
                &often,
                json!({
                    "lookback": "1m", "interval": "30s",
                    "advice": "threshold rule has scheduling.lookback > scheduling.interval; \
                               threshold rules count across interval + lookback and do not \
                               deduplicate alerts across overlapping runs",
                }),
            ),
            (
                "esql_metadata_id",
                &unset,
                json!({
                    "advice": "Non-aggregating ES|QL query lacks METADATA _id; alerts will not \
                               be deduplicated",
                }),
            ),
        ];
        for (code, rule, fields) in cases {
            let block = rule.block("elastic").unwrap();
            let ((), events) = logged(|| log_advisory(code, "R", block, "lab", "u-1", "low"));
            let mut expected = json!({
                "code": code,
                "legacy_event": opentide_connectors::elastic::legacy_event(code),
                "rule": "R", "event": code, "level": "warning",
            });
            expected
                .as_object_mut()
                .unwrap()
                .extend(fields.as_object().unwrap().clone());
            assert_eq!(events, [expected], "{code}");
        }
    }

    #[test]
    fn a_risk_score_outside_its_band_is_logged_with_the_band() {
        for (risk, severity, score, band) in [
            ("80", "low", 80, "0-21"),
            ("{score: 70}", "medium", 70, "22-47"),
            ("{score: high}", "high", 0, "48-73"),
            ("{}", "critical", 0, "74-100"),
            ("null", "low", 0, "0-21"),
            ("30", "unknown", 30, "0-0"),
        ] {
            let rule = filed(&format!("  elastic:\n    risk: {risk}\n"));
            let block = rule.block("elastic").unwrap();
            let ((), events) =
                logged(|| log_advisory("risk_band", "R", block, "lab", "u-1", severity));
            assert_eq!(
                events,
                [json!({
                    "code": "risk_band", "legacy_event": "elastic_risk_score_band_warning",
                    "rule": "R", "severity": severity, "risk_score": score,
                    "expected_band": band,
                    "advice": format!(
                        "risk score {score} is outside the RFC 0007 band ({band}) for severity \
                         '{severity}'"
                    ),
                    "event": "risk_band", "level": "warning",
                })],
                "{risk}"
            );
        }
        let none = filed("  elastic:\n    query: q\n");
        let block = none.block("elastic").unwrap();
        let ((), events) = logged(|| log_advisory("risk_band", "R", block, "lab", "u-1", "low"));
        assert_eq!(events[0]["risk_score"], 0);
    }

    #[test]
    fn an_eql_sequences_maxspan_is_logged_against_the_window_it_outlives() {
        let rule = filed(
            "  elastic:\n    query: sequence with maxspan=2h [any where true] [any where true]\n    \
             scheduling:\n      interval: 10m\n      lookback: 3m\n",
        );
        let block = rule.block("elastic").unwrap();
        for (code, advice) in [
            (
                "eql_maxspan_window",
                "EQL sequence maxspan (2h) exceeds the total search window interval + lookback \
                 (10m + 3m); sequences spanning the full maxspan cannot match",
            ),
            (
                "eql_maxspan_lookback",
                "EQL sequence maxspan (2h) exceeds scheduling.lookback (3m); sequences \
                 straddling two runs can be missed",
            ),
        ] {
            let ((), events) = logged(|| log_advisory(code, "R", block, "lab", "u-1", "low"));
            assert_eq!(
                events,
                [json!({
                    "code": code, "legacy_event": "elastic_eql_maxspan_window_warning",
                    "rule": "R", "maxspan": "2h", "interval": "10m", "lookback": "3m",
                    "advice": advice, "event": code, "level": "warning",
                })]
            );
        }
    }

    #[test]
    fn an_omitted_suppression_is_logged_for_its_tenant_and_another_code_says_nothing() {
        let rule = filed("  elastic:\n    query: q\n");
        let block = rule.block("elastic").unwrap();
        let ((), events) = logged(|| {
            log_advisory(
                "suppression_omitted_basic_license",
                "R",
                block,
                "lab",
                "u-1",
                "low",
            );
            log_advisory("no_such_advisory", "R", block, "lab", "u-1", "low");
        });
        assert_eq!(
            events,
            [json!({
                "rule": "R", "rule_id": "u-1", "tenant": "lab",
                "advice": "Tenant setup.suppression is false; alert_suppression will be omitted",
                "event": "suppression_omitted_basic_license", "level": "warning",
            })]
        );
    }

    #[test]
    fn exabeam_is_checked_over_the_last_fifteen_minutes() {
        let now: jiff::Timestamp = "2026-10-27T08:00:00Z".parse().unwrap();
        let window = check_window("exabeam", now);
        assert_eq!(window.start.to_string(), "2026-10-27T07:45:00Z");
        assert_eq!(window.end, now);
        assert_eq!(check_window("splunk", now), TimeWindow::check(now));
    }

    #[test]
    fn a_splunk_tenant_with_no_port_is_reported_at_its_url() {
        let tenant = Configured {
            name: "lab".into(),
            setup: [("url".to_owned(), CJson::Str("s.invalid".into()))]
                .into_iter()
                .collect(),
        };
        assert_eq!(tenant_host("splunk", &tenant), "s.invalid");
    }

    /// A workspace with a Splunk rule of each status in `rules`.
    fn statuses_workspace(files: &[(&str, &str)]) -> (tempfile::TempDir, Workspace) {
        let dir = tempfile::tempdir().unwrap();
        for (path, text) in files {
            let path = dir.path().join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        let env = Env::default();
        let (_, options) = placement(Some(dir.path().to_str().unwrap()), &env, dir.path());
        let workspace = super::super::open(options).unwrap();
        (dir, workspace)
    }

    const RULE_FILE: &str = "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8046-000000000901\n  \
                             schema: rule::1.0\nconfigurations:\n  splunk:\n    status: NOPE\n    \
                             query: q\n";

    #[test]
    fn a_rule_the_workspace_does_not_hold_is_refused_by_name() {
        let (_dir, workspace) = statuses_workspace(&[]);
        let owned = owned_of("splunk", &workspace).unwrap();
        let cx = owned.context(workspace.index());
        let missing = batches(
            "splunk",
            &["00000000-0000-4000-8046-000000000999".to_owned()],
            &[],
            &strategy::DEPLOYABLE,
            false,
            &workspace,
            &cx,
        );
        assert_eq!(
            missing.unwrap_err(),
            "rule 00000000-0000-4000-8046-000000000999 is not in the workspace"
        );
    }

    #[test]
    fn a_status_with_no_strategy_is_refused_with_the_statuses_there_are() {
        let (_dir, workspace) = statuses_workspace(&[("objects/rules/r.yaml", RULE_FILE)]);
        let owned = owned_of("splunk", &workspace).unwrap();
        let cx = owned.context(workspace.index());
        let rule = rule_of(&workspace, "00000000-0000-4000-8046-000000000901").unwrap();
        let message = block_strategy(&rule, "splunk", &cx).unwrap_err();
        assert!(
            message.starts_with(
                "Status \"NOPE\" is not defined in deployment configuration. Available statuses: "
            ),
            "{message}"
        );
        assert!(message.ends_with('.'), "{message}");
    }

    #[test]
    fn a_block_under_a_deployment_configuration_that_does_not_read_is_refused_with_why() {
        let (_dir, workspace) = statuses_workspace(&[
            ("objects/rules/r.yaml", RULE_FILE),
            (
                ".opentide/configurations/deployment.toml",
                "[[statuses]]\nname = \"NOPE\"\nstrategy = \"PREVIEW\"\n",
            ),
        ]);
        let owned = owned_of("splunk", &workspace).unwrap();
        let cx = owned.context(workspace.index());
        let rule = rule_of(&workspace, "00000000-0000-4000-8046-000000000901").unwrap();
        assert_eq!(
            block_strategy(&rule, "splunk", &cx).unwrap_err(),
            "deployment.toml is invalid: statuses.0.description: required key is missing"
        );
    }
}
