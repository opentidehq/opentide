//! `deploy --dry-run`'s result: the plan, every planned change, the tenants
//! each rule reaches, and each rule's payload, with the warnings a real run
//! would hit.
//!
//! The keys are the command's result payload, in a fixed order that the
//! `--json` snapshot cases hold; the CLI wraps them in its envelope. Nothing
//! is sent and nothing is written.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::{FileSystem, Workspace};

use crate::config::Config;
use crate::exclusions::select::Reselection;
use crate::json::{Json, Object};
use crate::plan::{self, Change, PlanError, Scope, SelectOptions};
use crate::preview;
use crate::rule::{CompileError, Rule};
use crate::strategy::{self, RunStrategies, StatusStrategy};
use crate::{Context, Owned};

/// What the run was asked.
#[derive(Debug, Clone, Default)]
pub struct Request {
    /// Whether the run reads the inflight id record after the shard, as a
    /// pull or merge request run's deploy does
    /// ([`crate::state_plan::Settings::records_inflight`]): a rule the record
    /// binds is planned an update or a delete by that id, never `adopt`.
    pub records_inflight: bool,
    /// The rules the run refuses on every platform that keeps state, by
    /// UUID, with why: those whose inflight record a `RELEASE` push's deploy
    /// could not fold (deployment-state 1.23, "On merge (fold)"). Each fails
    /// its preview there, as the deploy fails it.
    pub refused: BTreeMap<String, opentide_workspace::state::shard::StateError>,
    /// `--strategy` values, as typed.
    pub strategies: Vec<String>,
    /// `--all`: every rule file under the rules folder, not only the changed
    /// ones. Unless `keep_deprecated` says otherwise, it also leaves out the
    /// blocks whose status maps to `DISABLEMENT` or `DELETION`.
    pub all: bool,
    /// `--uuid` values.
    pub uuids: Vec<String>,
    /// `--file` values.
    pub files: Vec<String>,
    /// `--platform`: only this platform's blocks are planned.
    pub platform: Option<String>,
    /// More platforms to plan beside `platform`: the run plans the union of
    /// both, every platform when both are empty (`opentide drift --platform
    /// a --platform b`).
    pub platforms: Vec<String>,
    /// `--wide`: blocks whose status no `--strategy` run deploys are planned
    /// too. Blocks of platforms that are not enabled, and the blocks
    /// `keep_deprecated` leaves out, are still skipped.
    pub wide: bool,
    /// `--keep-deprecated` / `--drop-deprecated`; `None` when neither.
    pub keep_deprecated: Option<bool>,
    /// `DEPLOYMENT_PLAN`, when set.
    pub removed_plan: Option<String>,
    /// The working directory: where relative `--file` values start and
    /// paths are shown from.
    pub cwd: PathBuf,
    /// The platform plugins the run can reach (UC-4.5b, #835): planned as a
    /// built-in platform is when the configuration enables them, each change
    /// a create or an update from deployment state.
    pub plugins: Vec<String>,
}

impl Request {
    /// The platforms the run is narrowed to, each once; empty for every
    /// platform.
    #[must_use]
    pub fn narrowed_to(&self) -> Vec<&str> {
        let mut named: Vec<&str> = Vec::new();
        for platform in self.platform.iter().chain(&self.platforms) {
            if !named.contains(&platform.as_str()) {
                named.push(platform);
            }
        }
        named
    }
}

/// The rule files the run changed, when it reads neither `--all` nor a
/// selection: the git baseline's answer, with the
/// warning a checkout without commits gives. `rules` is the rules folder,
/// `folder` as the workspace spells it.
pub type ChangedScope<'a> = &'a dyn Fn(&Path, &str) -> Result<(Scope, Option<String>), ScopeError>;

/// Reads the rules a change of `exclusions.toml` selects
/// ([`crate::exclusions::select::reselected`]), for a run that reads the
/// changes.
pub type Reselect<'a> = &'a dyn Fn() -> Result<Reselection, ScopeError>;

/// Why the changed rule files could not be read, and the exit code of the
/// run that stops for it: `1`, or `2` for a usage error (a wrong
/// `OPENTIDE_PUSH_BASE`). A message converts to the exit code `1`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScopeError {
    /// The message the run reports.
    pub message: String,
    /// The process exit code.
    pub exit_code: i32,
}

impl From<String> for ScopeError {
    fn from(message: String) -> Self {
        Self {
            message,
            exit_code: 1,
        }
    }
}

impl From<crate::git::GitError> for ScopeError {
    fn from(error: crate::git::GitError) -> Self {
        Self {
            message: error.message(),
            exit_code: error.exit_code(),
        }
    }
}

/// The changed rule files from the git baseline ([`crate::git`]), for the
/// environment `env`. Outside CI, the warning says when rule files directly
/// in `rules` are uncommitted and the scope leaves them out (F-05).
pub fn git_scope(
    workspace: &Path,
    cwd: &Path,
    env: crate::git::Env<'_>,
    rules: &Path,
    folder: &str,
) -> Result<(Scope, Option<String>), ScopeError> {
    git_scope_also(workspace, cwd, env, rules, folder, &[])
}

/// [`git_scope`] for a run that reads `also_read` besides the changed files
/// (the rules a status promotion rewrote): they are not left out of the
/// warning about uncommitted rules.
pub fn git_scope_also(
    workspace: &Path,
    cwd: &Path,
    env: crate::git::Env<'_>,
    rules: &Path,
    folder: &str,
    also_read: &[PathBuf],
) -> Result<(Scope, Option<String>), ScopeError> {
    let source = crate::git::diff_source(env);
    let (changed, note) = crate::git::changed_paths_noted(workspace, cwd, env, source)?;
    let folder = crate::git::folder_in_checkout(workspace, cwd, env, rules, folder);
    let (top, nested) = crate::git::split_rule_paths(&changed, &folder);
    let files = top
        .iter()
        .filter_map(|path| Path::new(path).file_name().map(|name| rules.join(name)))
        .collect();
    let scope = Scope { files, nested };
    let warning = if scope.files.is_empty() && scope.nested.is_empty() {
        crate::git::no_commits_warning(
            workspace,
            env,
            "commit the rules, or pass --all to read every rule file",
        )
    } else {
        None
    };
    // The note is CI's and the uncommitted files' is a local run's: one at
    // most, and the check reads the work tree only when nothing else says.
    Ok((
        scope.clone(),
        warning.or(note).or_else(|| {
            let read: Vec<PathBuf> = scope.files.iter().chain(also_read).cloned().collect();
            crate::git::uncommitted_warning(workspace, env, &[rules.to_path_buf()], false, &read)
        }),
    ))
}

/// The code of a usage failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum UsageCode {
    /// `usage_invalid_value`: the removed plan variable is set.
    InvalidValue,
    /// `usage_missing_option`: no `--strategy`.
    MissingOption,
    /// `usage_invalid_choice`: a `--strategy` that names no strategy.
    InvalidChoice,
}

impl UsageCode {
    /// The code as the CLI's `failure.code` carries it.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InvalidValue => "usage_invalid_value",
            Self::MissingOption => "usage_missing_option",
            Self::InvalidChoice => "usage_invalid_choice",
        }
    }
}

impl std::fmt::Display for UsageCode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A failure the CLI reports with a code and an exit status.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Usage {
    /// `failure.code`.
    pub code: UsageCode,
    /// The option at fault.
    pub argument: Option<&'static str>,
    /// The closest valid value.
    pub suggestion: Option<String>,
}

/// The run's result.
#[derive(Debug, Clone, PartialEq)]
pub struct Outcome {
    /// The payload's keys, in order (`deployed`, `dry_run`, `plan`, ...).
    pub payload: Object,
    /// The process exit code.
    pub exit_code: i32,
    /// The counts behind the outcome.
    pub summary: Option<Json>,
    /// The outcome's kind: `plan` for a plan.
    pub outcome_kind: Option<&'static str>,
    /// The outcome line, when the run sets it.
    pub outcome_line: Option<String>,
    /// A usage failure (exit 2).
    pub usage: Option<Usage>,
    /// The rules refused before they were planned (`external_id_in_rule`), by uuid: the run
    /// fails, and they have no change, so a reader of the plan that goes on past a failed run
    /// (`opentide drift`, #4223) must not.
    pub refused: Vec<String>,
}

impl Outcome {
    fn failed(message: impl Into<String>, exit_code: i32) -> Self {
        let mut payload = Object::new();
        payload.insert("status".into(), "failed".into());
        payload.insert("message".into(), message.into().into());
        Self {
            payload,
            exit_code,
            summary: None,
            outcome_kind: None,
            outcome_line: None,
            usage: None,
            refused: Vec::new(),
        }
    }

    fn usage(message: String, usage: Usage) -> Self {
        let mut outcome = Self::failed(message, 2);
        outcome.usage = Some(usage);
        outcome
    }
}

/// The CLI's answer when `--strategy` is missing.
pub const STRATEGY_REQUIRED: &str = "Pass --strategy: PREVIEW deploys the rules whose status maps \
     to PREVIEW (the pull or merge request job), RELEASE deploys and retires the rules whose \
     status maps to RELEASE, DISABLEMENT or DELETION (the default-branch job). Rules whose status \
     maps to UNIVERSAL are deployed by both. See 'opentide deploy --help'.";

/// Nothing matched the run's strategies.
pub const NO_RULES_MATCHED: &str = "No rule this run read has a status that maps to its strategies";

/// The message of a run without `--all` or a selection whose commits changed
/// no rule file: nothing was read, so no status is at fault.
pub const NO_RULE_FILE_CHANGED: &str =
    "No rule file changed in this run's commits; pass --all to deploy every rule file";

/// The deployable strategy closest to the first `--strategy` value that is
/// not one (`strategy_suggestion`).
pub fn strategy_suggestion(values: &[String]) -> Option<String> {
    let names: Vec<&str> = strategy::DEPLOYABLE.iter().map(|s| s.name()).collect();
    for raw in values {
        for part in raw.split(',') {
            let value = part.trim();
            if !value.is_empty() && !names.contains(&value.to_uppercase().as_str()) {
                return opentide_core::suggest::closest(value, names.iter().copied())
                    .map(str::to_owned);
            }
        }
    }
    None
}

/// The rules folder, and as the workspace spells it.
pub fn rules_folder(workspace: &Workspace) -> (PathBuf, String) {
    let folder = workspace
        .configuration()
        .folder("rule")
        .map(Path::to_path_buf)
        .unwrap_or_else(|| workspace.root().join("objects/rules"));
    let spelled = folder
        .strip_prefix(workspace.root())
        .map(opentide_workspace::index::posix)
        .unwrap_or_else(|_| opentide_workspace::index::posix(&folder));
    (folder, spelled)
}

/// The rule files `--file` and `--uuid` (`request.files`, `request.uuids`)
/// select among `local`'s, and each value that selects none; `deploy` and
/// `validate query` share it.
pub fn selected_scope(
    fs: &dyn FileSystem,
    workspace: &Workspace,
    local: &Scope,
    request: &Request,
    cwd: &Path,
) -> (Scope, Vec<String>) {
    let mut targets: Vec<(String, String, Vec<PathBuf>)> = Vec::new();
    let mut sorted_files = request.files.clone();
    sorted_files.sort();
    for target in &sorted_files {
        let raw = target.trim();
        let as_path = Path::new(raw);
        let name = as_path
            .file_name()
            .map(|name| name.to_string_lossy().into_owned())
            .unwrap_or_default();
        let bare = raw.is_empty() || raw == "." || (name == raw && !as_path.is_absolute());
        let resolved = if bare {
            Vec::new()
        } else if as_path.is_absolute() {
            vec![fs.resolve(as_path)]
        } else {
            vec![
                fs.resolve(&cwd.join(as_path)),
                fs.resolve(&workspace.root().join(as_path)),
            ]
        };
        targets.push((
            target.clone(),
            if bare { raw.to_owned() } else { name },
            resolved,
        ));
    }
    let wanted: IndexMap<String, String> = request
        .uuids
        .iter()
        // A `--uuid` is typed, so its blanks go; ASCII letters fold, as in `validate`'s scope.
        .map(|uuid| {
            (
                opentide_core::ids::fold_case(uuid.trim()).into_owned(),
                uuid.clone(),
            )
        })
        .collect();
    let file_names: Vec<&str> = targets
        .iter()
        .filter(|(_, _, resolved)| resolved.is_empty())
        .map(|(_, name, _)| name.as_str())
        .collect();
    let file_paths: Vec<&PathBuf> = targets.iter().flat_map(|(_, _, paths)| paths).collect();
    let mut found: Vec<String> = Vec::new();
    let mut selected = Scope::default();
    for path in &local.files {
        let name = path
            .file_name()
            .map(|name| name.to_string_lossy().into_owned())
            .unwrap_or_default();
        let mut chosen = !request.files.is_empty()
            && (file_paths.contains(&&fs.resolve(path)) || file_names.contains(&name.as_str()));
        if !wanted.is_empty() {
            let uuid = fs
                .read(path)
                .ok()
                .and_then(|bytes| opentide_schema::node::load_bytes(&bytes).ok())
                .and_then(|document| document.root_node().map(Json::from_node))
                .and_then(|data| {
                    data.get("uuid")
                        .filter(|value| value.is_name())
                        .or_else(|| data.get("metadata").and_then(|m| m.get("uuid")))
                        .and_then(Json::as_str)
                        // The file's own UUID is compared as written: blanks around it are part
                        // of it (RFC 0011).
                        .map(|uuid| opentide_core::ids::fold_case(uuid).into_owned())
                })
                .unwrap_or_default();
            if wanted.contains_key(&uuid) {
                found.push(uuid);
                chosen = true;
            }
        }
        if chosen {
            selected.files.push(path.clone());
        }
    }
    let mut unmatched: Vec<String> = targets
        .iter()
        .filter(|(_, name, resolved)| {
            !local.files.iter().any(|path| {
                if resolved.is_empty() {
                    path.file_name()
                        .is_some_and(|own| own.to_string_lossy() == name.as_str())
                } else {
                    resolved.contains(&fs.resolve(path))
                }
            })
        })
        .map(|(raw, _, _)| raw.clone())
        .collect();
    unmatched.extend(
        wanted
            .iter()
            .filter(|(key, _)| !found.contains(key))
            .map(|(_, raw)| raw.clone()),
    );
    (selected, unmatched)
}

/// A platform's configuration path, as the advice names it.
fn config_path(fs: &dyn FileSystem, workspace: &Workspace, platform: &str) -> String {
    let candidate = workspace
        .root()
        .join(".opentide/configurations/platforms")
        .join(format!("{platform}.toml"));
    if fs.is_file(&candidate) {
        return format!(".opentide/configurations/platforms/{platform}.toml");
    }
    format!(".opentide/configurations/platforms/{platform}.toml")
}

/// Runs a dry run. `changed` answers the rule files the run changed;
/// `is_set` whether an environment variable is set.
pub fn run(
    workspace: &Workspace,
    owned: &Owned,
    request: &Request,
    changed: ChangedScope<'_>,
    is_set: &dyn Fn(&str) -> bool,
) -> Outcome {
    run_cached(
        workspace,
        owned,
        request,
        (changed, &|| Ok(Reselection::default())),
        is_set,
        &plan::ReadCache::default(),
    )
}

/// [`run`], reading each rule file through `reads`, so that a caller that
/// plans the same files again (the note on what `--all` leaves out) parses
/// them once (#3489).
pub fn run_cached(
    workspace: &Workspace,
    owned: &Owned,
    request: &Request,
    (changed, reselect): (ChangedScope<'_>, Reselect<'_>),
    is_set: &dyn Fn(&str) -> bool,
    reads: &plan::ReadCache,
) -> Outcome {
    let runs = match run_strategies(request, owned) {
        Ok(runs) => runs,
        Err(outcome) => return *outcome,
    };
    let (rules_dir, folder) = rules_folder(workspace);
    let selecting = !request.uuids.is_empty() || !request.files.is_empty();
    let reads_changes = !selecting && !request.all;
    let diff = (changed, reselect);
    let (scope, no_commits, reselected) =
        match run_scope(workspace, request, diff, &rules_dir, &folder, selecting) {
            Ok(read) => read,
            Err(outcome) => return *outcome,
        };
    // The commits changed no rule file: say so, rather than blame a status.
    let unchanged = reads_changes && scope.files.is_empty() && scope.nested.is_empty();
    let selection = select_rules(
        workspace,
        owned,
        request,
        &runs,
        (&scope, no_commits),
        (&folder, selecting),
        reads,
    );
    let mut selection = match selection {
        Ok(selection) => selection,
        Err(outcome) => return *outcome,
    };
    reselected.narrow_platforms(&mut selection.platforms);
    let config = &owned.config;
    let run_names: Vec<String> = runs.iter().map(|run| run.name().to_owned()).collect();
    let mut warnings = selection.warnings.clone();
    let failed_before = !selection.refused.is_empty();
    let deployment = match narrowed_deployment(&selection, request) {
        Ok(deployment) => deployment,
        Err(empty) => {
            let (message, field) = match empty {
                Empty::Platform(platform) => (
                    if unchanged {
                        NO_RULE_FILE_CHANGED
                    } else {
                        "No rules to deploy for this platform"
                    },
                    ("platform", Json::from(platform.as_str())),
                ),
                Empty::Strategies => (
                    if unchanged {
                        NO_RULE_FILE_CHANGED
                    } else {
                        NO_RULES_MATCHED
                    },
                    ("strategies", Json::from(run_names.clone())),
                ),
            };
            return nothing(
                message,
                failed_before,
                Some(field),
                &selection,
                &mut warnings,
                &runs,
                &owned.statuses,
                workspace,
                config,
                is_set,
                &request.cwd,
            );
        }
    };
    let plan_run = PlanRun {
        workspace,
        owned,
        request,
        runs: &runs,
        selection: &selection,
        selecting,
        failed_before,
        reselected: &reselected,
    };
    plan_outcome(&plan_run, deployment, warnings, is_set)
}

/// What the plan of a run reads.
struct PlanRun<'a> {
    workspace: &'a Workspace,
    owned: &'a Owned,
    request: &'a Request,
    runs: &'a RunStrategies,
    selection: &'a plan::Selection,
    selecting: bool,
    failed_before: bool,
    reselected: &'a Reselection,
}

/// The outcome of a run with rules to plan: what each platform's rules
/// preview as, on which tenants.
fn plan_outcome(
    run: &PlanRun<'_>,
    deployment: IndexMap<String, Vec<String>>,
    mut warnings: Vec<String>,
    is_set: &dyn Fn(&str) -> bool,
) -> Outcome {
    let PlanRun {
        workspace,
        owned,
        request,
        runs,
        selection,
        selecting,
        failed_before,
        reselected,
    } = *run;
    let config = &owned.config;
    let run_names: Vec<String> = runs.iter().map(|run| run.name().to_owned()).collect();
    let plan_payload: Object = deployment
        .iter()
        .map(|(platform, uuids)| (platform.clone(), Json::from(uuids.clone())))
        .collect();
    let tenantless = tenantless_report(workspace, config, &deployment);
    let (mut targets, unrouted) = plan::targets(
        workspace,
        owned,
        &deployment,
        &tenantless.platforms,
        runs,
        request.wide,
    );
    reselected.narrow_targets(&mut targets);
    let mut planned = planned_changes(
        workspace,
        owned,
        &deployment,
        &targets,
        request.records_inflight,
    );
    let tenant_count: usize = targets.values().map(IndexMap::len).sum();
    let Previews {
        payloads,
        deployed,
        failing,
        diagnostics,
    } = preview_deployment(
        workspace,
        owned,
        &deployment,
        &targets,
        &tenantless.platforms,
        (request.records_inflight, &request.refused),
    );
    mark_failing(&mut planned, &failing);
    let failed = failed_before || !diagnostics.is_empty();
    let mut payload = base_payload(failed, &planned, deployed, plan_payload, diagnostics);
    if let Some(Json::Array(rows)) = payload.get_mut("changes") {
        let index = workspace.index();
        crate::exclusions::annotate(rows, owned.today, &owned.config.exclusions, &|uuid| {
            index
                .get("rule", uuid)
                .and_then(|object| object.root())
                .map(Json::from_node)
        });
    }
    let mut own_warnings = tenantless_warnings(workspace, &tenantless.platforms);
    own_warnings.extend(unrouted_warnings(workspace, &unrouted));
    if !unrouted.is_empty() {
        payload.insert("unrouted".into(), unrouted_json(&unrouted));
    }
    if !own_warnings.is_empty() {
        payload.insert("warnings".into(), own_warnings.clone().into());
    }
    payload.insert("strategies".into(), run_names.into());
    payload.insert("payloads".into(), Json::Object(payloads));
    payload.insert("tenants".into(), tenants_json(&targets));
    if !tenantless.missing.is_empty() {
        payload.insert("missing_tenants".into(), Json::Object(tenantless.missing));
        payload.insert("advice".into(), tenantless.advice.into());
    }
    let mut outcome = Outcome {
        payload,
        exit_code: i32::from(failed),
        summary: Some(plan::summary(&planned, deployment.len(), tenant_count)),
        outcome_kind: Some("plan"),
        outcome_line: None,
        usage: None,
        refused: selection.refused.clone(),
    };
    finish(
        &mut outcome,
        selecting,
        &mut warnings,
        &mut own_warnings,
        selection,
        runs,
        &owned.statuses,
        workspace,
        config,
        &tenant_pairs(&targets),
        is_set,
        &request.cwd,
    );
    note_splunk_renames(&planned, &mut outcome);
    outcome
}

/// Why a run has nothing to deploy.
enum Empty {
    /// `--platform` names a platform none of the selected rules is on.
    Platform(String),
    /// No platform has a rule.
    Strategies,
}

/// The selection's platforms, narrowed to the one `--platform` names.
fn narrowed_deployment(
    selection: &plan::Selection,
    request: &Request,
) -> Result<IndexMap<String, Vec<String>>, Empty> {
    let mut deployment = selection.platforms.clone();
    let named = request.narrowed_to();
    if !named.is_empty() {
        deployment.retain(|platform, _| named.contains(&platform.as_str()));
        if deployment.is_empty() {
            return Err(Empty::Platform(named.join(", ")));
        }
    }
    if deployment.is_empty() {
        return Err(Empty::Strategies);
    }
    Ok(deployment)
}

/// The rules the run selects from `scope`, or the outcome of a plan that
/// failed: a rule file that cannot be read, or a selection that fails.
fn select_rules(
    workspace: &Workspace,
    owned: &Owned,
    request: &Request,
    runs: &RunStrategies,
    (scope, no_commits): (&Scope, Option<String>),
    (folder, selecting): (&str, bool),
    reads: &plan::ReadCache,
) -> Result<plan::Selection, Box<Outcome>> {
    let fs = workspace.fs().as_ref();
    let enabled = plan::enabled_with(&owned.config, &request.plugins);
    let read = |path: &Path| reads.read(fs, path);
    let keep_deprecated = request.keep_deprecated.unwrap_or(!request.all);
    let selection = plan::select(
        &owned.statuses,
        scope,
        &read,
        &SelectOptions {
            runs,
            wide: request.wide,
            keep_deprecated,
            enabled: &enabled,
            folder,
            log: false,
        },
    );
    let mut selection = match selection {
        Ok(selection) => selection,
        Err(PlanError::ObjectFile { path, problem }) => {
            return Err(Box::new(object_file_failed(workspace, &path, &problem)));
        }
        Err(PlanError::Failed(message)) => {
            let mut outcome = Outcome::failed(message, 1);
            if selecting {
                // A selection's scope is named on a failed plan too.
                outcome.payload.insert("scope".into(), "selected".into());
            }
            let mut warnings: Vec<String> = no_commits.into_iter().collect();
            if !scope.nested.is_empty() {
                warnings.push(plan::nested_warning(&scope.nested, folder));
            }
            finish_failure(
                &mut outcome,
                workspace,
                &request.cwd,
                &mut warnings,
                &mut Vec::new(),
            );
            return Err(Box::new(outcome));
        }
    };
    if let Some(warning) = no_commits {
        selection.warnings.insert(0, warning);
    }
    let named = request.narrowed_to();
    if !named.is_empty() {
        // `--platform`: another platform's blocks are not this run's to
        // count as left out (#1662, D11).
        selection
            .skipped
            .retain(|entry| named.contains(&entry.platform.as_str()));
    }
    Ok(selection)
}

/// The platforms of a deployment that have no tenant configured, where the
/// configuration of each is, and the advice to add one.
struct Tenantless<'a> {
    platforms: Vec<&'a String>,
    missing: Object,
    advice: String,
}

/// The platforms of `deployment` with no tenant in `config`.
fn tenantless_report<'a>(
    workspace: &Workspace,
    config: &Config,
    deployment: &'a IndexMap<String, Vec<String>>,
) -> Tenantless<'a> {
    let fs = workspace.fs().as_ref();
    let platforms: Vec<&String> = deployment
        .keys()
        .filter(|platform| plan::tenants(config, &PlatformKey::new(platform)).is_empty())
        .collect();
    let missing: Object = platforms
        .iter()
        .map(|platform| {
            (
                (*platform).clone(),
                Json::from(config_path(fs, workspace, platform)),
            )
        })
        .collect();
    let advice = platforms
        .iter()
        .map(|platform| {
            format!(
                "add (or uncomment) a [[tenants]] entry in {}",
                config_path(fs, workspace, platform)
            )
        })
        .collect::<Vec<_>>()
        .join("; ");
    Tenantless {
        platforms,
        missing,
        advice,
    }
}

/// What each platform's rules preview as.
struct Previews {
    payloads: Object,
    deployed: Vec<String>,
    failing: Vec<(String, String)>,
    diagnostics: Vec<Json>,
}

/// Previews every rule of `deployment` on the tenants that take it.
fn preview_deployment(
    workspace: &Workspace,
    owned: &Owned,
    deployment: &IndexMap<String, Vec<String>>,
    targets: &IndexMap<String, IndexMap<String, Vec<String>>>,
    tenantless: &[&String],
    (records, refused): (
        bool,
        &BTreeMap<String, opentide_workspace::state::shard::StateError>,
    ),
) -> Previews {
    let fs = workspace.fs().as_ref();
    let index = workspace.index();
    let cx: Context<'_> = owned.context(index);
    let workspace_root = workspace.root().to_path_buf();
    let mut payloads = Object::new();
    let mut deployed: Vec<String> = Vec::new();
    let mut failing: Vec<(String, String)> = Vec::new();
    let mut diagnostics: Vec<Json> = Vec::new();
    for (platform, uuids) in deployment {
        let key = PlatformKey::new(platform);
        let clashes = if platform == crate::harfanglab::PLATFORM {
            harfanglab_clashes(&cx, targets.get(platform))
        } else {
            HashMap::new()
        };
        let mut entries = Vec::new();
        for uuid in uuids {
            let Some(object) = index.get("rule", uuid) else {
                continue;
            };
            let Some(root) = object.root() else {
                continue;
            };
            let rule = Rule::new(root, Some(object.path.to_string_lossy().into_owned()));
            let canonical = crate::rule::canonical_uuid(uuid);
            let tenants: Vec<String> = targets
                .get(platform)
                .map(|per_tenant| {
                    per_tenant
                        .iter()
                        .filter(|(_, ids)| ids.contains(&canonical))
                        .map(|(tenant, _)| tenant.clone())
                        .collect()
                })
                .unwrap_or_default();
            // The id each tenant's deployment state records: what a deploy
            // updates or deletes on the platforms that keep one.
            // A pull or merge request run's (*records*) is the binding it
            // sees: the inflight id record's when the shard has none.
            let known = |tenant: &str| {
                plan::bound_id(fs, &workspace_root, &canonical, platform, tenant, records)
            };
            // A platform that compiles no exclusion refuses the rule where
            // one applies, as its deploy does: a rule to delete is not sent.
            let deletes = rule
                .block(platform)
                .and_then(crate::deploy::status)
                .is_some_and(|status| {
                    matches!(cx.statuses.strategy(&status), Ok(StatusStrategy::Deletion))
                });
            let dropped = tenants
                .iter()
                .filter(|_| !deletes)
                .find_map(|tenant| crate::exclusions::unsupported(&cx, &rule, platform, tenant));
            // A rule addressed by its uuid (a HarfangLab Sigma rule) reads no
            // state: its deploy never reads the record either.
            let reads_state = !plan::keeps_no_id(platform, rule.block(platform));
            let refusal = reads_state
                .then(|| unreadable_record(fs, &workspace_root, &canonical, platform, records))
                .flatten()
                .or_else(|| {
                    opentide_workspace::state::stores_ids(platform)
                        .then(|| refused.get(&canonical).cloned())
                        .flatten()
                });
            let entry = match refusal {
                Some(error) => state_failure(&rule, &error),
                None => match dropped {
                    Some(finding) => preview::failure(
                        &rule,
                        &CompileError::new(
                            crate::rule::CompileCode::Failed,
                            finding.to_string(),
                            None,
                        ),
                    ),
                    None => preview::preview_planned(&cx, &key, &rule, &tenants, &known),
                },
            };
            // Two rules of one YARA name on a tenant refuse together (#3267).
            let entry = clashes
                .get(&rule.uuid)
                .map_or(entry, |error| preview::failure(&rule, error));
            if entry.get("status").and_then(Json::as_str) == Some("failed") {
                failing.push((platform.clone(), rule.uuid.clone()));
                diagnostics.push(diagnostic(platform, &entry, workspace.root()));
            }
            entries.push(entry);
        }
        payloads.insert(platform.clone(), Json::Array(entries));
        if !tenantless.contains(&platform) {
            deployed.push(platform.clone());
        }
    }
    Previews {
        payloads,
        deployed,
        failing,
        diagnostics,
    }
}

/// Each rule of a tenant's HarfangLab rules that shares a YARA name with
/// another of that tenant's (#3267), by uuid, with its error: one pass per
/// tenant over the rules it receives.
fn harfanglab_clashes(
    cx: &Context<'_>,
    tenants: Option<&IndexMap<String, Vec<String>>>,
) -> HashMap<String, CompileError> {
    let mut clashes = HashMap::new();
    for ids in tenants.into_iter().flat_map(IndexMap::values) {
        let rules: Vec<Rule> = ids
            .iter()
            .filter_map(|id| {
                let object = cx.index.get("rule", id)?;
                Some(Rule::new(
                    object.root()?,
                    Some(object.path.to_string_lossy().into_owned()),
                ))
            })
            .collect();
        clashes.extend(crate::harfanglab::yara_name_clashes(cx, &rules));
    }
    clashes
}

/// Each (platform, tenant) the rules are routed to.
fn tenant_pairs(targets: &IndexMap<String, IndexMap<String, Vec<String>>>) -> Vec<(&str, &str)> {
    targets
        .iter()
        .flat_map(|(platform, tenants)| {
            tenants
                .keys()
                .map(move |tenant| (platform.as_str(), tenant.as_str()))
        })
        .collect()
}

/// Why a run that *records* cannot read the rule's inflight id record, on a
/// *platform* that keeps state, if it cannot: its deploy refuses the rule
/// there (row 2), so its dry run fails the rule too.
fn unreadable_record(
    fs: &dyn opentide_workspace::FileSystem,
    root: &Path,
    uuid: &str,
    platform: &str,
    records: bool,
) -> Option<opentide_workspace::state::shard::StateError> {
    if !records || !opentide_workspace::state::stores_ids(platform) {
        return None;
    }
    opentide_workspace::state::inflight::DeploymentRecord::load(fs, root, uuid).err()
}

/// A rule's preview failed for a deployment state *error*, with its code.
fn state_failure(rule: &Rule, error: &opentide_workspace::state::shard::StateError) -> Json {
    let mut entry = preview::failure(
        rule,
        &crate::rule::CompileError::new(
            crate::rule::CompileCode::Failed,
            error.message.clone(),
            None,
        ),
    );
    if let Json::Object(members) = &mut entry {
        members.insert("code".into(), error.code.into());
    }
    entry
}

/// Marks the changes whose rules failed their preview.
fn mark_failing(planned: &mut [Change], failing: &[(String, String)]) {
    for change in planned {
        if failing
            .iter()
            .any(|(platform, uuid)| *platform == change.platform && *uuid == change.uuid)
        {
            change.fails = true;
        }
    }
}

/// The payload's leading keys, in the order it is written.
fn base_payload(
    failed: bool,
    planned: &[Change],
    deployed: Vec<String>,
    plan_payload: Object,
    diagnostics: Vec<Json>,
) -> Object {
    let mut payload = Object::new();
    payload.insert("message".into(), plan::message(planned).into());
    payload.insert(
        "status".into(),
        if failed { "failed" } else { "completed" }.into(),
    );
    payload.insert("deployed".into(), deployed.into());
    payload.insert("dry_run".into(), Json::Bool(true));
    payload.insert("plan".into(), Json::Object(plan_payload));
    payload.insert(
        "changes".into(),
        Json::Array(planned.iter().map(Change::to_json).collect()),
    );
    if !diagnostics.is_empty() {
        let count = diagnostics.len();
        payload.insert("diagnostics".into(), Json::Array(diagnostics));
        payload.insert(
            "error".into(),
            format!("{} would fail to deploy", plan::plural(count, "rule")).into(),
        );
    }
    payload
}

/// The warnings for platforms with no tenant, which a real deploy would stop
/// on.
fn tenantless_warnings(workspace: &Workspace, tenantless: &[&String]) -> Vec<String> {
    let fs = workspace.fs().as_ref();
    tenantless
        .iter()
        .map(|platform| {
            format!(
                "{platform} has no tenants configured in {}, so a real deploy would stop",
                config_path(fs, workspace, platform)
            )
        })
        .collect()
}

/// The warnings for rules no tenant of their platform takes.
fn unrouted_warnings(workspace: &Workspace, unrouted: &[(String, String, String)]) -> Vec<String> {
    let index = workspace.index();
    unrouted
        .iter()
        .map(|(platform, uuid, reason)| {
            let name = index
                .get("rule", uuid)
                .and_then(|object| object.root())
                .map(Json::from_node)
                .and_then(|data| data.get("name").and_then(Json::as_str).map(str::to_owned))
                .unwrap_or_else(|| uuid.clone());
            format!("{name} ({uuid}) is skipped on {platform}: {reason}")
        })
        .collect()
}

/// A Splunk saved search is named after its rule: writing or retiring
/// one deletes the ones an earlier name of the rule left, which the
/// tenant alone knows (#1657).
fn note_splunk_renames(planned: &[Change], outcome: &mut Outcome) {
    if planned.iter().any(|change| {
        change.platform == crate::splunk::PLATFORM && matches!(change.action, "upsert" | "delete")
    }) {
        let note = SPLUNK_RENAMED_NOTE.to_owned();
        let detail = match outcome.payload.get("detail").and_then(Json::as_str) {
            Some(detail) => format!("{detail}; {note}"),
            None => note,
        };
        outcome.payload.insert("detail".into(), detail.into());
    }
}

/// The rule files the run reads, and the warning of a change range that has
/// no commits: the selected files (`--uuid`, `--file`), every rule file
/// (`--all`), or the files the commits changed. A selection that matches no
/// file, or changes that cannot be read, is the run's failed outcome.
fn run_scope(
    workspace: &Workspace,
    request: &Request,
    (changed, reselect): (ChangedScope<'_>, Reselect<'_>),
    rules_dir: &Path,
    folder: &str,
    selecting: bool,
) -> Result<(Scope, Option<String>, Reselection), Box<Outcome>> {
    let fs = workspace.fs().as_ref();
    let local = plan::local_scope(fs, rules_dir, folder);
    let mut no_commits: Option<String> = None;
    let mut reselected = Reselection::default();
    let scope = if selecting {
        let (scope, unmatched) = selected_scope(fs, workspace, &local, request, &request.cwd);
        if !unmatched.is_empty() {
            let mut outcome = Outcome::failed(
                format!(
                    "No rule file directly in {folder} matched: {}",
                    unmatched.join(", ")
                ),
                1,
            );
            outcome.payload.insert("scope".into(), "selected".into());
            outcome.payload.insert("unmatched".into(), unmatched.into());
            outcome.payload.insert("dry_run".into(), Json::Bool(true));
            return Err(Box::new(outcome));
        }
        scope
    } else if request.all {
        local
    } else {
        // The rules a change of `exclusions.toml` reaches join the changed
        // ones, on the tenants where it reaches them.
        match changed(rules_dir, folder).and_then(|read| Ok((read, reselect()?))) {
            Ok(((mut scope, warning), found)) => {
                no_commits = warning;
                reselected = found;
                reselected.add_to(&mut scope, rules_dir);
                scope
            }
            Err(ScopeError { message, exit_code }) => {
                let mut outcome = Outcome::failed(message, exit_code);
                let mut own = Vec::new();
                let mut warnings = Vec::new();
                finish_failure(
                    &mut outcome,
                    workspace,
                    &request.cwd,
                    &mut warnings,
                    &mut own,
                );
                return Err(Box::new(outcome));
            }
        }
    };
    Ok((scope, no_commits, reselected))
}

/// The run's strategies, or the usage error that refuses the request: the
/// removed plan variable set, no `--strategy`, or a `--strategy` that names
/// no strategy.
fn run_strategies(request: &Request, owned: &Owned) -> Result<RunStrategies, Box<Outcome>> {
    if let Some(value) = request
        .removed_plan
        .as_deref()
        .filter(|value| !value.trim().is_empty())
    {
        return Err(Box::new(Outcome::usage(
            strategy::removed_plan_message(Some(value), false),
            Usage {
                code: UsageCode::InvalidValue,
                argument: None,
                suggestion: None,
            },
        )));
    }
    if strategy::names_none(&request.strategies) {
        return Err(Box::new(Outcome::usage(
            STRATEGY_REQUIRED.to_owned(),
            Usage {
                code: UsageCode::MissingOption,
                argument: Some("--strategy"),
                suggestion: None,
            },
        )));
    }
    strategy::parse_strategies(&request.strategies, &owned.statuses, "--strategy").map_err(
        |error| {
            Box::new(Outcome::usage(
                error.to_string(),
                Usage {
                    code: UsageCode::InvalidChoice,
                    argument: Some("--strategy"),
                    suggestion: strategy_suggestion(&request.strategies),
                },
            ))
        },
    )
}

/// The change each rule makes on each tenant its platform reaches (`targets`),
/// or on its platform alone when the platform has no tenants: the action read
/// from its status and the id deployment state records.
fn planned_changes(
    workspace: &Workspace,
    owned: &Owned,
    deployment: &IndexMap<String, Vec<String>>,
    targets: &IndexMap<String, IndexMap<String, Vec<String>>>,
    records: bool,
) -> Vec<Change> {
    let fs = workspace.fs().as_ref();
    let index = workspace.index();
    let workspace_root = workspace.root().to_path_buf();
    let mut planned: Vec<Change> = Vec::new();
    for (platform, uuids) in deployment {
        // A platform whose tenants were resolved plans what they take; a
        // rule none takes is reported as the deploy skips it (#1653).
        let pairs: Vec<(Option<String>, String)> = match targets.get(platform) {
            Some(tenants) => tenants
                .iter()
                .flat_map(|(tenant, ids)| ids.iter().map(|id| (Some(tenant.clone()), id.clone())))
                .collect(),
            None => uuids.iter().map(|uuid| (None, uuid.clone())).collect(),
        };
        for (tenant, uuid) in pairs {
            let data = index
                .get("rule", &uuid)
                .and_then(|object| object.root())
                .map(Json::from_node);
            let name = data
                .as_ref()
                .and_then(|data| data.get("name"))
                .and_then(Json::as_str)
                .unwrap_or(&uuid)
                .to_owned();
            let block = data
                .as_ref()
                .and_then(|data| data.get("configurations"))
                .and_then(|configurations| configurations.get(platform));
            let status = block.and_then(crate::deploy::status).unwrap_or_default();
            let known = || match &tenant {
                Some(tenant) => {
                    plan::bound_id(fs, &workspace_root, &uuid, platform, tenant, records)
                }
                None => None,
            };
            // A rule addressed by its uuid reads no state and never adopts.
            let action = if plan::keeps_no_id(platform, block) {
                plan::action_by_uuid(&owned.statuses, tenant.is_some(), &status)
            } else {
                let action =
                    plan::action(&owned.statuses, platform, tenant.is_some(), &status, &known);
                // The registry row: what `opentide_connectors::connector::adopts`
                // answers for a built-in platform (a connectors test pairs each
                // row with its connector's lookup), and `false` for a plugin,
                // which has no row. This crate sits below the connectors.
                plan::adopting(
                    action,
                    opentide_schema::platforms::adopts_by_marker(platform),
                    tenant.is_some(),
                    &known,
                )
            };
            planned.push(Change {
                platform: platform.clone(),
                tenant,
                uuid,
                name,
                status,
                action,
                fails: false,
                retired: false,
                deselected: false,
            });
        }
    }
    planned
}

/// The payload's `unrouted`: each rule no tenant of its platform takes, with
/// why.
fn unrouted_json(unrouted: &[(String, String, String)]) -> Json {
    Json::Array(
        unrouted
            .iter()
            .map(|(platform, uuid, reason)| {
                let mut entry = Object::new();
                entry.insert("platform".into(), platform.clone().into());
                entry.insert("uuid".into(), uuid.clone().into());
                entry.insert("reason".into(), reason.clone().into());
                Json::Object(entry)
            })
            .collect(),
    )
}

/// The payload's `tenants`: per platform, the rules each tenant takes.
fn tenants_json(targets: &IndexMap<String, IndexMap<String, Vec<String>>>) -> Json {
    Json::Object(
        targets
            .iter()
            .map(|(platform, tenants)| {
                (
                    platform.clone(),
                    Json::Object(
                        tenants
                            .iter()
                            .map(|(tenant, ids)| (tenant.clone(), Json::from(ids.clone())))
                            .collect(),
                    ),
                )
            })
            .collect(),
    )
}

/// What a dry run says of the Splunk saved searches it cannot see.
pub const SPLUNK_RENAMED_NOTE: &str = "splunk: once a rule's saved search is written or deleted, \
    any other saved search in the tenant's app whose description ends with the line `opentide \
    rule <uuid>` for the rule (one an earlier name of the rule left) is deleted";

/// A rule file that is not one mapping stops the run (D9): the message names
/// the file, line and column (`objects/rules/a.yaml:2:1: problem`), and the
/// finding is the `yaml_parse` diagnostic `validate` reports for the file,
/// whose `code` a command takes for the failure's. Without a finding (the file
/// cannot be read again) the message is the file and the `problem`.
pub fn object_file_refusal(
    workspace: &Workspace,
    path: &Path,
    problem: &plan::ObjectFileProblem,
) -> (String, Option<Json>) {
    let found = opentide_workspace::validate::annotate::object_file_diagnostic(
        workspace.fs().as_ref(),
        workspace.root(),
        path,
    );
    let Some((diagnostic, problem)) = found else {
        return (format!("{}: {problem}", path.display()), None);
    };
    let shown = diagnostic
        .path
        .clone()
        .unwrap_or_else(|| path.display().to_string());
    let place = match (diagnostic.line, diagnostic.column) {
        (Some(line), Some(column)) => format!("{shown}:{line}:{column}"),
        (Some(line), None) => format!("{shown}:{line}"),
        _ => shown,
    };
    let found = Json::from_serialize(&diagnostic).ok();
    (format!("{place}: {problem}"), found)
}

fn object_file_failed(
    workspace: &Workspace,
    path: &Path,
    problem: &plan::ObjectFileProblem,
) -> Outcome {
    let (message, diagnostic) = object_file_refusal(workspace, path, problem);
    let mut outcome = Outcome::failed(message, 1);
    if let Some(diagnostic) = diagnostic {
        outcome
            .payload
            .insert("diagnostics".into(), Json::Array(vec![diagnostic]));
    }
    outcome
}

/// A compile failure as the plan's diagnostic.
fn diagnostic(platform: &str, entry: &Json, root: &Path) -> Json {
    let file = entry.get("file").cloned().unwrap_or(Json::Null);
    let path = file
        .as_str()
        .and_then(|file| {
            Path::new(file)
                .strip_prefix(root)
                .ok()
                .map(opentide_workspace::index::posix)
        })
        .map_or(Json::Null, Json::Str);
    let mut out = Object::new();
    out.insert(
        "code".into(),
        entry
            .get("code")
            .filter(|code| code.is_filled())
            .cloned()
            .unwrap_or_else(|| crate::rule::CompileCode::Failed.as_str().into()),
    );
    out.insert("severity".into(), "error".into());
    out.insert(
        "message".into(),
        entry.get("error").cloned().unwrap_or(Json::Null),
    );
    out.insert(
        "help".into(),
        entry.get("help").cloned().unwrap_or(Json::Null),
    );
    out.insert("path".into(), path);
    out.insert("file_path".into(), file);
    out.insert("platform".into(), platform.into());
    out.insert(
        "uuid".into(),
        entry.get("uuid").cloned().unwrap_or(Json::Null),
    );
    out.insert(
        "name".into(),
        entry.get("name").cloned().unwrap_or(Json::Null),
    );
    Json::Object(out)
}

/// A run that planned nothing: `skipped`, or `failed` when planning reported
/// rule errors, with an empty plan and the warnings [`finish`] adds.
#[expect(
    clippy::too_many_arguments,
    reason = "the run's state, passed through once"
)]
fn nothing(
    message: &str,
    failed: bool,
    field: Option<(&str, Json)>,
    selection: &plan::Selection,
    warnings: &mut Vec<String>,
    runs: &[StatusStrategy],
    statuses: &strategy::Statuses,
    workspace: &Workspace,
    config: &Config,
    is_set: &dyn Fn(&str) -> bool,
    cwd: &Path,
) -> Outcome {
    let mut payload = Object::new();
    if let Some((key, value)) = field {
        payload.insert(key.into(), value);
    }
    payload.insert(
        "status".into(),
        if failed { "failed" } else { "skipped" }.into(),
    );
    payload.insert(
        "message".into(),
        if failed {
            format!("{message}; planning reported rule errors")
        } else {
            message.to_owned()
        }
        .into(),
    );
    payload.insert("deployed".into(), Json::Array(Vec::new()));
    payload.insert("dry_run".into(), Json::Bool(true));
    payload.insert("plan".into(), Json::Object(Object::new()));
    payload.insert("payloads".into(), Json::Object(Object::new()));
    let mut outcome = Outcome {
        payload,
        exit_code: i32::from(failed),
        summary: None,
        outcome_kind: None,
        outcome_line: None,
        usage: None,
        refused: selection.refused.clone(),
    };
    let mut own = Vec::new();
    finish(
        &mut outcome,
        false,
        warnings,
        &mut own,
        selection,
        runs,
        statuses,
        workspace,
        config,
        &[],
        is_set,
        cwd,
    );
    outcome
}

/// What a run adds after the plan: the selection's scope, the
/// warnings before the plan's own, and the blocks a status kept out.
#[expect(
    clippy::too_many_arguments,
    reason = "the run's state, passed through once"
)]
fn finish(
    outcome: &mut Outcome,
    selecting: bool,
    plan_warnings: &mut Vec<String>,
    own_warnings: &mut Vec<String>,
    selection: &plan::Selection,
    runs: &[StatusStrategy],
    statuses: &strategy::Statuses,
    workspace: &Workspace,
    config: &Config,
    planned: &[(&str, &str)],
    is_set: &dyn Fn(&str) -> bool,
    cwd: &Path,
) {
    if selecting && !outcome.payload.contains_key("scope") {
        outcome.payload.insert("scope".into(), "selected".into());
    }
    let unread = unread_files(workspace, cwd);
    if !unread.is_empty() {
        plan_warnings.push(format!(
            "{} could not be read: {}; opentide validate shows where",
            plan::plural(unread.len(), "object file"),
            unread.join(", ")
        ));
    }
    let unset = plan::unset_variables(config, planned, is_set);
    if !unset.is_empty() {
        plan_warnings.push(plan::unset_warning(&unset));
    }
    if !plan_warnings.is_empty() {
        let mut all = plan_warnings.clone();
        all.append(own_warnings);
        outcome.payload.insert("warnings".into(), all.into());
    }
    if !selection.skipped.is_empty() {
        report_skipped(outcome, &selection.skipped, runs, statuses);
    }
}

/// The warnings a failed plan still reports.
fn finish_failure(
    outcome: &mut Outcome,
    workspace: &Workspace,
    cwd: &Path,
    plan_warnings: &mut Vec<String>,
    own: &mut Vec<String>,
) {
    let unread = unread_files(workspace, cwd);
    if !unread.is_empty() {
        plan_warnings.push(format!(
            "{} could not be read: {}; opentide validate shows where",
            plan::plural(unread.len(), "object file"),
            unread.join(", ")
        ));
    }
    if !plan_warnings.is_empty() {
        let mut all = plan_warnings.clone();
        all.append(own);
        outcome.payload.insert("warnings".into(), all.into());
    }
}

/// Object files the index could not read, shown from the working directory
/// when inside it, else from the workspace.
pub fn unread_files(workspace: &Workspace, cwd: &Path) -> Vec<String> {
    let root = workspace.root().to_path_buf();
    workspace
        .index()
        .load_errors
        .iter()
        .map(|error| {
            let path = &error.path;
            path.strip_prefix(cwd)
                .or_else(|_| path.strip_prefix(&root))
                .map(opentide_workspace::index::posix)
                .unwrap_or_else(|_| path.display().to_string())
        })
        .collect()
}

/// Counts the blocks a status kept out of the plan.
fn report_skipped(
    outcome: &mut Outcome,
    skipped: &[plan::Skipped],
    runs: &[StatusStrategy],
    statuses: &strategy::Statuses,
) {
    let mut rules: Vec<&str> = Vec::new();
    for entry in skipped {
        if !rules.contains(&entry.uuid.as_str()) {
            rules.push(&entry.uuid);
        }
    }
    let mut counts: IndexMap<&str, usize> = IndexMap::new();
    for entry in skipped {
        *counts.entry(entry.status.as_str()).or_default() += 1;
    }
    let in_status = if counts.len() == 1 {
        format!(
            "{} in {}",
            plan::plural(rules.len(), "rule"),
            counts.keys().next().copied().unwrap_or_default()
        )
    } else {
        // Counter.most_common: by count, ties in first-seen order.
        let mut ordered: Vec<(&str, usize)> = counts.into_iter().collect();
        ordered.sort_by_key(|entry| std::cmp::Reverse(entry.1));
        let listed: Vec<String> = ordered
            .iter()
            .map(|(status, count)| format!("{count} in {status}"))
            .collect();
        format!(
            "{} left out: {}",
            plan::plural(rules.len(), "rule"),
            listed.join(", ")
        )
    };
    let run_names = if runs.is_empty() {
        "this run".to_owned()
    } else {
        runs.iter()
            .map(|run| run.name())
            .collect::<Vec<_>>()
            .join(" or ")
    };
    outcome.payload.insert(
        "skipped".into(),
        Json::Array(skipped.iter().map(plan::Skipped::to_json).collect()),
    );
    let mut summary = outcome
        .summary
        .as_ref()
        .and_then(Json::as_object)
        .cloned()
        .unwrap_or_default();
    summary.insert(
        "skipped".into(),
        Json::Int(i64::try_from(rules.len()).unwrap_or(i64::MAX)),
    );
    outcome.summary = Some(Json::Object(summary));
    let deployable = statuses.deployed_by(runs);
    let listed = match deployable.as_slice() {
        [] => String::new(),
        [one] => (*one).to_owned(),
        [rest @ .., last] => format!("{} or {last}", rest.join(", ")),
    };
    let advice = if listed.is_empty() {
        format!("no configured status deploys with {run_names}")
    } else {
        format!("set a platform block's status to {listed} for {run_names} to deploy it")
    };
    let skipped_run = outcome.payload.get("status").and_then(Json::as_str) == Some("skipped");
    let planned = outcome.payload.get("plan").is_some_and(Json::is_filled);
    if skipped_run && !planned {
        outcome.outcome_line = Some(format!(
            "No rule has a status {run_names} deploys · {in_status}"
        ));
        outcome
            .payload
            .entry("advice".to_owned())
            .or_insert_with(|| advice.into());
    } else {
        outcome
            .payload
            .entry("detail".to_owned())
            .or_insert_with(|| format!("not in the plan: {in_status}; {advice}").into());
    }
}
