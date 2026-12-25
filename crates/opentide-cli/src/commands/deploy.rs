//! `opentide deploy --dry-run` (UC-3.1c, #896): the plan `opentide-compile`
//! makes, as the envelope, the plan view, the compile failures' frames,
//! the CI job summary and the progress events.
//!
//! A deploy that sends (no `--dry-run`) is `deploy_send`'s (UC-4.6).

use opentide_workspace::state::fold::{ChangeStates, Merged};
use std::path::Path;

use opentide_compile::Owned;
use opentide_compile::dry_run::{self, Request};
use opentide_compile::plan::Scope;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{OsFs, Scratch, root};

use super::deploy_send::{FOLD_FAILED, Guard, Kept};
use super::result::{ExitCode, Status};
use super::{COMMAND_FAILED, placement};
use crate::env::Env;
use crate::envelope::{Failure, NextAction, Outcome, code};
use crate::json::{Json, Object};
use crate::render::diagnostic::{Diagnostic, Severity};
use crate::render::glyphs;
use crate::render::progress::{columns, plural};
use crate::render::text::Text;
use anstyle::{AnsiColor, Style};

/// The command path.
pub const COMMAND: &str = "deploy";

/// `--strategy`'s values, which the command checks itself
/// (`opentide_compile::strategy::parse_strategies`) with its own message and
/// suggestion; the catalogue lists them.
pub const STRATEGIES: [&str; 2] = ["PREVIEW", "RELEASE"];

/// The last line of a dry run in the text modes: the plan above it is all
/// that happened.
pub const DRY_RUN_NOTE: &str = "dry run, nothing sent";

/// `failure.code` of a run that skipped (`not_run`).
const NOT_RUN: &str = "not_run";
/// `failure.code` of a run with findings.
const ISSUES_FOUND: &str = "issues_found";

/// The next step of a run outside any workspace (`NO_WORKSPACE_STEP`).
const NO_WORKSPACE_STEP: (&str, &str) = ("opentide setup", "no workspace here: create one");

/// The command's arguments.
#[derive(Clone, Debug, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the command's flags, each its own option"
)]
pub struct Args {
    /// `--strategy` values, as typed.
    pub strategies: Vec<String>,
    /// `--all`.
    pub all: bool,
    /// `--uuid` values.
    pub uuids: Vec<String>,
    /// `--file` values.
    pub files: Vec<String>,
    /// `--platform`.
    pub platform: Option<String>,
    /// `--plan` (removed in 0.17.0, refused by name).
    pub plan: Option<String>,
    /// `--wide`.
    pub wide: bool,
    /// `--keep-deprecated` / `--drop-deprecated`.
    pub keep_deprecated: Option<bool>,
    /// `--skip-promotion`: the push's deploy does not promote, so the dry
    /// run previews no promotion either.
    pub skip_promotion: bool,
    /// `--prune`: the plan shows the rules whose file is gone, retired
    /// (#1713).
    pub prune: bool,
    /// `--retire-definitions`: the plan shows the Falco bases it would
    /// delete (#3457).
    pub retire_definitions: bool,
    /// `--allow-bulk`.
    pub allow_bulk: bool,
    /// `--change-states`: what the forge says of each change, read once. A
    /// `RELEASE` push's dry run folds the inflight records with it, in
    /// memory, as the deploy folds them, and refuses a file the deploy would
    /// refuse (`change_states_invalid`).
    pub change_states: Option<String>,
    /// `--persist-state-externally`: the run writes the shard, so it neither
    /// reads nor writes the inflight id record.
    pub persist_state_externally: bool,
}

impl From<&crate::tree::DeployArgs> for Args {
    fn from(args: &crate::tree::DeployArgs) -> Self {
        Self {
            strategies: args.strategy.clone(),
            all: args.all_files,
            uuids: args.uuids.clone(),
            files: args.files.clone(),
            platform: args.platform.as_ref().map(|platform| platform.0.clone()),
            plan: args.plan.clone(),
            skip_promotion: args.skip_promotion,
            prune: args.prune,
            retire_definitions: args.retire_definitions,
            allow_bulk: args.allow_bulk,
            change_states: args.change_states.clone(),
            persist_state_externally: args.persist_state_externally,
            wide: args.wide,
            keep_deprecated: args.keep_deprecated.get(),
        }
    }
}

impl Args {
    /// Whether `--uuid` or `--file` narrowed the run to the rules they name.
    fn selecting(&self) -> bool {
        !self.uuids.is_empty() || !self.files.is_empty()
    }
}

/// The changes the bulk guard counts. `--allow-bulk`, or `OPENTIDE_ALLOW_BULK`
/// read as a boolean, lets the run change as many as it plans. `--all` asks
/// for every rule file by itself, so it exempts the rules it reads but not the
/// retirements of `--prune`: a rule whose file is gone was never asked for. A
/// rule its own status already deleted was: its retirement only sends that
/// delete again, in case it failed (#4719).
pub fn bulk_counted(
    (allow_bulk, all): (bool, bool),
    owned: &Owned,
    env: &Env,
    changes: &[opentide_compile::plan::Change],
) -> Vec<opentide_compile::plan::Change> {
    if allow_bulk || env.boolean(opentide_compile::plan::ALLOW_BULK_ENV) == Some(true) {
        return Vec::new();
    }
    let sent_again = |change: &opentide_compile::plan::Change| {
        change.retired
            && owned.statuses.strategy(&change.status)
                == Ok(opentide_compile::strategy::StatusStrategy::Deletion)
    };
    changes
        .iter()
        .filter(|change| (!all || change.retired) && !sent_again(change))
        .cloned()
        .collect()
}

/// What the run knows about where it is.
pub struct Context<'a> {
    /// `--repo`, as typed.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// `--debug` or `OPENTIDE_DEBUG`: the push's deploy promotes every rule
    /// file, and so does the preview.
    pub debug: bool,
    /// `--proxy`: the reads of a dry run with credentials go through it
    /// (`deploy_read`).
    pub proxy: Option<&'a str>,
    /// The current time: the run's date, which the exclusions' `expires` are
    /// compared with.
    pub now: jiff::Timestamp,
}

/// The names the snapshots give policies, by tenant and policy id
/// ([`DryRun::policy_names`]).
pub(crate) type Names = std::collections::BTreeMap<(String, i64), String>;

/// A dry run's result, as every mode prints it.
#[derive(Clone, Debug)]
pub struct DryRun {
    /// The envelope's parts; `data` holds the command's keys in order.
    pub outcome: Outcome,
    /// `warning:` lines, and the document's `warnings`.
    pub warnings: Vec<String>,
    /// The outcome line, when it is not the message.
    pub outcome_line: Option<String>,
    /// Whether the outcome line is a plan's tally.
    pub plan_kind: bool,
    /// The service's result as the CI job summary reads it: the command's
    /// keys with `message`, `status` and `warnings`.
    pub result: Json,
    /// The rules that would fail to deploy, as code frames.
    pub diagnostics: Vec<Diagnostic>,
    /// The platforms compiled, in order: one progress event each.
    pub compiled: Vec<String>,
    /// Whether the run was refused before it started: no plan, no summary,
    /// no closing note.
    pub refused: bool,
    /// The names the tenants' snapshots give the policies a rule's row binds
    /// to (#3548), by tenant and policy id: what the human plan shows beside
    /// the ids.
    pub policy_names: Names,
}

impl DryRun {
    /// `detail` (a `note:`) from the command's keys.
    pub fn detail(&self) -> Option<String> {
        self.data_str("detail")
    }

    /// `advice` (a `help:`) from the command's keys.
    pub fn advice(&self) -> Option<String> {
        self.data_str("advice")
    }

    fn data_str(&self, key: &str) -> Option<String> {
        self.outcome.data.get(key).and_then(|value| match value {
            Json::Str(text) if !text.is_empty() => Some(text.clone()),
            _ => None,
        })
    }

    /// The JSON document, `duration_ms` as given: the command's keys, then
    /// `ok`, `status`, `message`, `warnings` (the run's, with the command's
    /// own merged in by `put_warnings`), then `error` when the run
    /// exits non-zero and its keys hold none, then the envelope's keys.
    pub fn document(&self, duration_ms: i64) -> Json {
        let had_error = self.outcome.data.iter().any(|(key, _)| key == "error");
        let Json::Object(mut members) = self.outcome.document(duration_ms) else {
            return Json::Null;
        };
        let error = if had_error {
            None
        } else {
            members.shift_remove("error")
        };
        crate::envelope::put_warnings(&mut members, &self.warnings);
        if let Some(error) = error {
            let at = members
                .get_index_of(if self.warnings.is_empty() {
                    "message"
                } else {
                    "warnings"
                })
                .map_or(members.len(), |at| at + 1);
            members.shift_insert(at, "error".into(), error);
        }
        Json::Object(members)
    }

    /// The plan view (`render_plan`): a header, then the rows of each
    /// platform and tenant, each line with the indent it continues at when
    /// a terminal wraps it (`None`: never wrapped). Empty when the run
    /// planned nothing.
    pub fn plan_lines(&self) -> Vec<(Text, Option<usize>)> {
        plan_view(&self.result, &self.outcome.summary, &self.policy_names)
    }
}

/// The usage refusal of a run, dry or not, before it starts: the removed
/// `--plan`, or `--all` with a selection.
pub fn refusal(args: &Args) -> Option<DryRun> {
    if let Some(plan) = &args.plan {
        return Some(refused(
            opentide_compile::strategy::removed_plan_message(Some(plan), true),
            code::USAGE_INVALID_VALUE,
            "--plan",
        ));
    }
    if args.all && (!args.uuids.is_empty() || !args.files.is_empty()) {
        return Some(refused(
            "--all reads every rule file; --uuid and --file select rules instead. Pass one or \
             the other"
                .to_owned(),
            code::USAGE_ERROR,
            if args.uuids.is_empty() {
                "--file"
            } else {
                "--uuid"
            },
        ));
    }
    None
}

/// The compile context's owner, or the run `failed` on a configuration that
/// does not load, naming the file and the key.
fn owned_of(workspace: &opentide_workspace::Workspace) -> Result<Owned, Box<DryRun>> {
    Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    // A dry run resolves a Sysdig rule's policies from the tenants'
    // snapshots (`opentide sync sysdig`): it reads no tenant.
    .map(|owned| {
        owned.with_sysdig_policy_types(opentide_workspace::catalogs::sysdig::policy_types(
            workspace.fs().as_ref(),
            workspace.root(),
        ))
    })
    .map_err(|error| Box::new(failed_with(error.code(), error.to_string())))
}

/// The note of a dry run with `--all` on the platform blocks it leaves out
/// whose status maps to `DISABLEMENT` or `DELETION` (#3415), as the deploy's
/// own note; none after a failure.
fn deprecated_note(
    mut result: DryRun,
    workspace: &opentide_workspace::Workspace,
    owned: &opentide_compile::Owned,
    args: &Args,
    reads: &opentide_compile::plan::ReadCache,
) -> DryRun {
    if result.outcome.status != Status::Failed {
        result
            .warnings
            .extend(super::deploy_send::dry_run_deprecated_note(
                workspace, owned, args, reads,
            ));
    }
    result
}

/// The dry run of `request`, with the note on what `--all` leaves out. The
/// note plans the rule files again, so both read each file once (#3489).
/// A run that reads the changes also reads `also_read`, the files a
/// whole-folder promotion rewrote.
fn planned(
    workspace: &opentide_workspace::Workspace,
    owned: &opentide_compile::Owned,
    request: &Request,
    args: &Args,
    cx: &Context<'_>,
    also_read: &[std::path::PathBuf],
) -> DryRun {
    let env = |name: &str| cx.env.get(name).map(str::to_owned);
    let root_dir = workspace.root().to_path_buf();
    let changed =
        |rules: &Path, folder: &str| -> Result<(Scope, Option<String>), dry_run::ScopeError> {
            let (mut scope, warning) =
                dry_run::git_scope_also(&root_dir, cx.cwd, &env, rules, folder, also_read)?;
            for file in also_read {
                if !scope.files.contains(file) {
                    scope.files.push(file.clone());
                }
            }
            Ok((scope, warning))
        };
    let reselect = || {
        opentide_compile::exclusions::select::reselected(workspace, owned, cx.cwd, &env)
            .map_err(dry_run::ScopeError::from)
    };
    let is_set = |name: &str| cx.env.get(name).is_some();
    let reads = opentide_compile::plan::ReadCache::default();
    let outcome = dry_run::run_cached(
        workspace,
        owned,
        request,
        (&changed, &reselect),
        &is_set,
        &reads,
    );
    let at_root = root::is_workspace_root(&OsFs, workspace.root());
    deprecated_note(
        from_outcome(outcome, at_root),
        workspace,
        owned,
        args,
        &reads,
    )
}

/// `--change-states`, read once: the fold and the name-keyed records'
/// ownership both take this answer, so a file that reads only once (a pipe,
/// `/dev/stdin`) gives both the same. A file the deploy would refuse fails
/// the dry run as it fails the deploy: exit 1 and `change_states_invalid`.
///
/// # Errors
///
/// The dry run's failure, when the file does not read or parse.
fn change_states_of(args: &Args, cwd: &Path) -> Result<ChangeStates, Box<DryRun>> {
    super::deploy_send::change_states(args.change_states.as_deref(), cwd)
        .map_err(|message| Box::new(failed_with("change_states_invalid", message)))
}

/// Whether the dry run reads the inflight id record after the shard: a pull
/// or merge request run does, as its deploy does; the strategies do not
/// change that.
fn records_inflight(
    workspace: &opentide_workspace::Workspace,
    cx: &Context<'_>,
    args: &Args,
) -> bool {
    super::deploy_send::records_inflight(
        workspace.root(),
        &[],
        args.persist_state_externally,
        cx.env,
    )
}

/// Runs `deploy --dry-run`.
pub fn run(args: &Args, cx: &Context<'_>) -> DryRun {
    if let Some(refused) = refusal(args) {
        return refused;
    }
    let states = match change_states_of(args, cx.cwd) {
        Ok(states) => states,
        Err(refused) => return *refused,
    };
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = match super::open_for(COMMAND, options.clone()) {
        Ok(workspace) => workspace,
        Err(refused) => {
            // A TOML file that does not parse keeps `config_parse`, its place
            // and its diagnostic.
            let mut dry = failed(refused.outcome.message.clone());
            dry.outcome = refused.outcome;
            return dry;
        }
    };
    let owned = match owned_of(&workspace) {
        // The date is read once, as the deploy's run reads it.
        Ok(owned) => owned.with_today(opentide_compile::exclusions::day(cx.now)),
        Err(refused) => return *refused,
    };
    if let Some(refusal) = prune_refused(args, &owned) {
        return refusal;
    }
    // A RELEASE push folds the inflight records into the deployment state
    // before it plans: fold them in memory, so the plan reads the state the
    // deploy will (#4359). Nothing is written.
    let (scratch, folds) = fold_in_memory(args, cx, &workspace, &owned, &states);
    // A RELEASE push promotes before it deploys: plan the promoted rules,
    // as the push's deploy will (#1653, smoke E13).
    let preview = match preview(args, cx, &workspace, &owned, options) {
        Ok(preview) => preview,
        Err(message) => return stopped(message, &folds),
    };
    let (workspace, promoted, stops) = match preview {
        Some(super::promotion_preview::Preview::Promoted {
            workspace: promoted,
            files,
            uuids,
            target,
        }) => {
            crate::app::release(workspace);
            (*promoted, Some((files, uuids, target)), None)
        }
        Some(super::promotion_preview::Preview::Stops(message)) => (workspace, None, Some(message)),
        Some(super::promotion_preview::Preview::Nothing) | None => (workspace, None, None),
    };
    let workspace = match folded_workspace(workspace, scratch, cx) {
        Ok(workspace) => workspace,
        Err(message) => return stopped(message, &folds),
    };
    let request = request_of(args, cx, &workspace, &folds);
    // The push's deploy also sends what a whole-folder promotion rewrote.
    let promoted_files: Vec<std::path::PathBuf> = promoted
        .as_ref()
        .map(|(files, _, _)| files.clone())
        .unwrap_or_default();
    let mut result = planned(&workspace, &owned, &request, args, cx, &promoted_files);
    if let Some(message) = stops {
        result.warnings.insert(
            0,
            format!("the push's deploy would stop at its status promotion: {message}"),
        );
    }
    for warning in promotion_warnings(args, cx, &owned).into_iter().rev() {
        result.warnings.insert(0, warning);
    }
    if let Some((_, uuids, target)) = promoted {
        // Only the promoted rules a tenant receives keep their promotion:
        // the deploy puts the others back.
        let planned = planned_uuids(&result.result);
        let count = uuids.iter().filter(|uuid| planned.contains(*uuid)).count();
        if count > 0 {
            result.warnings.insert(
                0,
                format!(
                    "the push's deploy promotes {} to {target} first (status promotion): the \
                     plan shows {} promoted, and nothing is written",
                    plural(count, "rule", None),
                    if count == 1 { "it" } else { "them" }
                ),
            );
        }
    }
    finish(&mut result, args, cx, &workspace, &owned, &states);
    fold_failures(&mut result, &folds);
    // The index is large on a heavy workspace (see `app::release`).
    crate::app::release(workspace);
    result
}

/// What the dry run asks the plan for.
fn request_of(
    args: &Args,
    cx: &Context<'_>,
    workspace: &opentide_workspace::Workspace,
    folds: &super::deploy_send::Folds,
) -> Request {
    Request {
        records_inflight: records_inflight(workspace, cx, args),
        refused: folds.refusals(),
        strategies: args.strategies.clone(),
        all: args.all,
        uuids: args.uuids.clone(),
        files: args.files.clone(),
        platform: args.platform.clone(),
        platforms: Vec::new(),
        wide: args.wide,
        keep_deprecated: args.keep_deprecated,
        removed_plan: cx
            .env
            .get(opentide_compile::strategy::REMOVED_PLAN_ENV)
            .map(str::to_owned),
        cwd: cx.cwd.to_path_buf(),
        plugins: crate::plugins::plugin_ids(),
    }
}

/// The fold a `RELEASE` push's deploy makes before it plans
/// ([`super::deploy_send::fold_before_planning`]), made into memory over
/// *workspace*'s files: the scratch it wrote, and the records it could not
/// fold, with *states*, `--change-states` as [`change_states_of`] read it.
fn fold_in_memory(
    args: &Args,
    cx: &Context<'_>,
    workspace: &opentide_workspace::Workspace,
    owned: &Owned,
    states: &ChangeStates,
) -> (Scratch, super::deploy_send::Folds) {
    let scratch = Scratch::new(workspace.fs().clone());
    let Ok(runs) = opentide_compile::strategy::parse_strategies(
        &args.strategies,
        &owned.statuses,
        "--strategy",
    ) else {
        // The plan reports the strategies; there is nothing to fold for.
        return (scratch, super::deploy_send::Folds::default());
    };
    let folds = super::deploy_send::fold_before_planning(
        &scratch,
        workspace,
        owned,
        &runs,
        states,
        cx.env,
        super::deploy_send::Events::WOULD,
    );
    (scratch, folds)
}

/// *workspace* read through *scratch*'s writes, when the fold wrote any:
/// reopened over the files *workspace* reads (the disk, or the promotion
/// preview's overlay). *workspace* itself when nothing was folded.
///
/// # Errors
///
/// The workspace no longer opens.
fn folded_workspace(
    workspace: opentide_workspace::Workspace,
    scratch: Scratch,
    cx: &Context<'_>,
) -> Result<opentide_workspace::Workspace, String> {
    if scratch.is_empty() {
        return Ok(workspace);
    }
    let scratch = scratch.rebase(workspace.fs().clone());
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let reopened = opentide_workspace::Workspace::open(
        std::sync::Arc::new(scratch),
        opentide_workspace::Options { roots: options },
    )
    .map_err(|error| error.to_string());
    crate::app::release(workspace);
    reopened
}

/// A dry run that stopped before it planned, on *message*: it still reports
/// the records the fold could not fold (`inflight_fold_failed`), as the
/// deploy's `fail_run` does for a run that stops.
fn stopped(message: String, folds: &super::deploy_send::Folds) -> DryRun {
    let mut dry = failed(message);
    fold_failures(&mut dry, folds);
    dry
}

/// A record the fold could not fold fails the dry run as it fails the
/// deploy: the records in `inflight_fold_failed`, and a plan that otherwise
/// passed exits 1 with the code and the message the deploy carries. A
/// rule's own record also fails that rule's preview ([`Request::refused`]).
fn fold_failures(dry: &mut DryRun, folds: &super::deploy_send::Folds) {
    let Some((records, message)) = folds.report() else {
        return;
    };
    let records = Json::Array(records);
    dry.outcome
        .data
        .insert(FOLD_FAILED.to_owned(), records.clone());
    let mut members = match std::mem::replace(&mut dry.result, Json::Null) {
        Json::Object(members) => members,
        _ => Object::new(),
    };
    members.insert(FOLD_FAILED.to_owned(), records);
    if dry.outcome.status != Status::Failed {
        dry.outcome.status = Status::Failed;
        dry.outcome.exit_code = ExitCode::Failure;
        dry.outcome.failure = Some(Failure::new(FOLD_FAILED, message.clone()));
        dry.outcome
            .data
            .insert("error".to_owned(), Json::Str(message.clone()));
        members.insert("status".to_owned(), Json::str("failed"));
        members.insert("error".to_owned(), Json::Str(message));
    }
    dry.result = Json::Object(members);
}

/// The plan's last steps: the retirements (#1713), the bulk guard, and,
/// with a Microsoft Defender tenant's credentials, what each Defender rule's
/// write would do, read and never written (#3437).
fn finish(
    dry: &mut DryRun,
    args: &Args,
    cx: &Context<'_>,
    workspace: &opentide_workspace::Workspace,
    owned: &Owned,
    states: &ChangeStates,
) {
    let tip = super::deploy_send::Tip::default();
    let runs = opentide_compile::strategy::parse_strategies(
        &args.strategies,
        &owned.statuses,
        "--strategy",
    );
    let guard = Guard {
        fs: workspace.fs().as_ref(),
        workspace,
        owned,
        runs: runs.as_deref().unwrap_or_default(),
        persist: args.persist_state_externally,
        env: cx.env,
        tip: &tip,
    };
    let refused = with_retirements(dry, args, cx, &guard);
    with_definitions(dry, args, cx, workspace, owned, states);
    with_macros(dry, args, cx, workspace, owned, states);
    let records = records_inflight(workspace, cx, args);
    super::deploy_replace::with_replacements(dry, workspace, records);
    super::deploy_bindings::with_policies(dry, workspace, owned, records);
    if runs.is_ok() {
        with_kept(dry, args, cx, &guard);
    }
    with_bulk(dry, args, cx, owned);
    super::deploy_read::with_stored(dry, cx, owned);
    // Row 2: the real run fails a retirement whose state does not read, after
    // it deploys everything else, and so exits 1. Last, so the definitions and
    // macros are planned as the run sends them.
    if let Some(error) = refused.filter(|_| dry.outcome.ok()) {
        dry.outcome.status = Status::Failed;
        dry.outcome.exit_code = ExitCode::Failure;
        dry.outcome.failure = Some(Failure::new(error.code, error.message));
        if let Json::Object(members) = &mut dry.result {
            members.insert("status".to_owned(), Json::str("failed"));
        }
    }
}

/// Row 3c (deployment-state 1.22): each planned delete a real run would
/// keep, because deployment state binds the rule on a tenant that accepts
/// `RELEASE` and the run cannot persist state, is marked `kept: true` with
/// the warning's message as its `reason`. Its `action` stays `delete`. It
/// renders as kept, and the bulk guard does not count it
/// ([`counts_toward_bulk`]). A retirement's row was marked by
/// [`with_retirements`], which knows the binding it deletes by.
///
/// So is each Sysdig disable of a rule under a new name or kind that the run
/// would keep ([`kept_disable`]), which loses its `replaces`,
/// `replaces_name` and `policies` and is not counted under `disable`.
fn with_kept(dry: &mut DryRun, args: &Args, cx: &Context<'_>, guard: &Guard<'_>) {
    let (workspace, owned) = (guard.workspace, guard.owned);
    let Some(Json::Array(rows)) = dry.result.get("changes") else {
        return;
    };
    // The registry row the plan's `adopt` reads (`dry_run::plan_changes`).
    let adopts = opentide_schema::platforms::adopts_by_marker;
    let mut touched = false;
    let mut uncounted = 0;
    let rows: Vec<Json> = rows
        .iter()
        .map(|row| {
            // A row that fails is never kept: the run fails the rule.
            let Some(change) = change_of(row).filter(|change| !change.retired && !change.fails)
            else {
                return row.clone();
            };
            // The run's own flag: a run that commits the shards itself deletes.
            let deleted = super::deploy_send::kept_delete(guard, &change, &adopts)
                // A Splunk rename another open change's copy holds back
                // (splunk-1.0 1.10, #4587).
                .or_else(|| {
                    super::deploy_send::kept_rename(
                        workspace,
                        owned,
                        &change,
                        (guard.runs, guard.persist),
                        cx.env,
                    )
                })
                .map(|kept| kept.message);
            let disabled =
                kept_disable(row, &change, (args, cx, guard), dry.result.get("payloads"));
            let Json::Object(members) = row else {
                return row.clone();
            };
            let mut members = members.clone();
            if disabled.is_some() {
                uncounted += 1;
                for key in ["replaces", "replaces_name", "policies"] {
                    members.shift_remove(key);
                }
            }
            let Some(reason) = deleted.or(disabled) else {
                return row.clone();
            };
            touched = true;
            members.insert("kept".to_owned(), Json::Bool(true));
            members.insert("reason".to_owned(), Json::Str(reason));
            Json::Object(members)
        })
        .collect();
    if !touched {
        return;
    }
    let changes = Json::Array(rows);
    dry.outcome
        .data
        .insert("changes".to_owned(), changes.clone());
    if let Json::Object(members) = &mut dry.result {
        members.insert("changes".to_owned(), changes);
    }
    uncount_disables(dry, uncounted);
}

/// Why a real run would keep the Sysdig disable of plan row *row* (*change*)
/// and write nothing for it (#4549; sysdig-1.1, deployment-state row 3c):
/// the shard binds the rule on a tenant that accepts `RELEASE`, the run
/// cannot persist state, and either
/// - the row replaces a rule (the block is under a new name or kind), and
///   the rule replaced is the shard's, or the change's own rule is a tuning
///   (any other rule replaced is one an earlier run of the change made, which
///   the run disables); or
/// - the block is a tuning, which the run never disables (a tuning's disable
///   is its removal, a `DELETION` of a binding the shard holds).
///
/// Neither when the block is back under the name (and kind) of the rule the
/// binding's pending replacement names: the run takes that rule again
/// (sysdig-1.1 1.28), disabling it, or for a tuning retiring the change's
/// own; a tuning only when that rule is the shard's.
///
/// An approximation: a dry run reads nothing on the tenant. A rule there
/// under the new name that carries the rule's marker is one the real run
/// takes and disables, a name another rule holds fails it, and a bound rule
/// the tenant lost is created again.
fn kept_disable(
    row: &Json,
    change: &opentide_compile::plan::Change,
    (args, cx, guard): (&Args, &Context<'_>, &Guard<'_>),
    payloads: Option<&Json>,
) -> Option<String> {
    let (workspace, owned) = (guard.workspace, guard.owned);
    if change.action != "disable" {
        return None;
    }
    // Carbon Black Cloud has no disabled state: the run sends a delete, kept
    // as a `DELETION`'s is.
    if change.platform == opentide_connectors::carbon_black::PLATFORM {
        let delete = opentide_compile::plan::Change {
            action: "delete",
            ..change.clone()
        };
        let adopts = opentide_schema::platforms::adopts_by_marker;
        return super::deploy_send::kept_delete(guard, &delete, &adopts).map(|kept| kept.message);
    }
    if change.platform != opentide_connectors::sysdig::PLATFORM {
        return None;
    }
    super::deploy_send::kept_binding(guard, change)?;
    let tenant = change.tenant.as_deref()?;
    let shard = opentide_workspace::state::shard::Shard::load(
        workspace.fs().as_ref(),
        workspace.root(),
        &change.uuid,
    )
    .ok()?;
    let records = records_inflight(workspace, cx, args);
    let shard = super::deploy_send::reached_shard(
        shard,
        workspace,
        (&owned.config, cx.env),
        (&change.platform, tenant),
        records,
    );
    let bound = shard.get(&change.platform, tenant)?;
    let (name, tuning) = super::deploy_replace::compiled(payloads, &change.uuid, tenant)?;
    let seen = opentide_workspace::state::inflight::seen_sysdig(
        workspace.fs().as_ref(),
        workspace.root(),
        &change.uuid,
        tenant,
        records,
    )
    .ok()
    .flatten();
    let pending = seen
        .as_ref()
        .and_then(|held| held.recorded.replaces.as_ref());
    if pending.is_some_and(|back| {
        back.name == name && back.tuning == tuning && (!tuning || back.id == bound)
    }) {
        return None;
    }
    let kept = match row.get("replaces").and_then(Json::as_str) {
        Some(replaces) => {
            replaces == bound || seen.as_ref().is_some_and(|held| held.recorded.tuning)
        }
        None => tuning,
    };
    kept.then(|| {
        format!(
            "the rule is disabled, and this run cannot persist state, so it keeps rule {bound}, \
             which deployment state binds: nothing is written, and the production run retires \
             it after merge"
        )
    })
}

/// *kept* disables out of the plan's tally: its summary and its message.
fn uncount_disables(dry: &mut DryRun, kept: i64) {
    let Some(planned) = dry.outcome.summary.get("disable").and_then(Json::as_i64) else {
        return;
    };
    if kept == 0 {
        return;
    }
    dry.outcome
        .summary
        .insert("disable".to_owned(), Json::Int(planned - kept));
    let (was, now) = (
        format!(" {planned} to disable"),
        format!(" {} to disable", planned - kept),
    );
    let message = dry.outcome.message.replace(&was, &now);
    dry.outcome.message.clone_from(&message);
    if let Some(line) = &mut dry.outcome_line {
        *line = line.replace(&was, &now);
    }
    if let Json::Object(members) = &mut dry.result {
        members.insert("message".to_owned(), Json::Str(message));
    }
}

/// The tenants the plan changes more rules on than `max_changed_rules`
/// allows: a real deploy would stop at them (`deploy_bulk_refused`), so the
/// dry run says so, as a warning and under `bulk`, and still plans. Nothing
/// when the run is allowed to ([`bulk_counted`]).
fn with_bulk(dry: &mut DryRun, args: &Args, cx: &Context<'_>, owned: &Owned) {
    let planned: Vec<opentide_compile::plan::Change> = match dry.result.get("changes") {
        // A definition's `update` is every recorded entry on every run, whether
        // or not it differs: the bulk guard counts creates and deletes only.
        Some(Json::Array(rows)) => rows
            .iter()
            .filter(|row| counts_toward_bulk(row))
            .filter_map(change_of)
            .collect(),
        _ => return,
    };
    let counted = bulk_counted((args.allow_bulk, args.all), owned, cx.env, &planned);
    let limit = opentide_compile::plan::max_changed_rules(&owned.config);
    let over = opentide_compile::plan::bulk(&counted, limit);
    if over.is_empty() {
        return;
    }
    dry.warnings.push(format!(
        "a real deploy would stop: {}",
        opentide_compile::plan::bulk_message(&over, limit)
    ));
    let found = opentide_compile::plan::bulk_json(&over, limit);
    dry.outcome.data.insert("bulk".to_owned(), found.clone());
    if let Json::Object(members) = &mut dry.result {
        members.insert("bulk".to_owned(), found);
    }
}

/// Whether a plan row counts toward the bulk guard: a Falco definition's
/// `update` does not (every recorded entry is one on every run, whether or
/// not it differs), nor a kept delete, nor a retirement that sends nothing
/// (one whose state does not read, or that the platform cannot send: a
/// retired row with a `reason`), as the real run counts what it sends.
fn counts_toward_bulk(row: &Json) -> bool {
    let action = row.get("action").and_then(Json::as_str);
    if row.get("kind").is_some() && action == Some("update") {
        return false;
    }
    // A kept disable counts, as in the real run: it may find a rule to disable
    // on the tenant.
    if row.get("kept") == Some(&Json::Bool(true)) && matches!(action, Some("delete" | "retire")) {
        return false;
    }
    !(row.get("retired") == Some(&Json::Bool(true)) && row.get("reason").is_some())
}

/// `--prune` needs a RELEASE run and no selection; an unknown strategy is
/// the plan's own usage error.
fn prune_refused(args: &Args, owned: &Owned) -> Option<DryRun> {
    let runs = opentide_compile::strategy::parse_strategies(
        &args.strategies,
        &owned.statuses,
        "--strategy",
    )
    .ok()?;
    if let Some(message) =
        super::deploy_send::prune_refusal(args.prune, &runs, &args.uuids, &args.files)
    {
        return Some(refused(message.to_owned(), code::USAGE_ERROR, "--prune"));
    }
    let message = super::deploy_send::retire_definitions_refusal(
        args.retire_definitions,
        &runs,
        &args.uuids,
        &args.files,
    )?;
    Some(refused(
        message.to_owned(),
        code::USAGE_ERROR,
        "--retire-definitions",
    ))
}

/// The rules deployed earlier whose file is gone (#1713).
fn retirements(
    args: &Args,
    cx: &Context<'_>,
    workspace: &opentide_workspace::Workspace,
    owned: &Owned,
) -> super::deploy_retire::Found {
    super::deploy_retire::find(&super::deploy_retire::Search {
        workspace,
        owned,
        env: cx.env,
        cwd: cx.cwd,
        mode: if !args.uuids.is_empty() || !args.files.is_empty() {
            super::deploy_retire::Mode::Selected
        } else if args.all {
            super::deploy_retire::Mode::All
        } else {
            super::deploy_retire::Mode::Changes
        },
        platform: args.platform.as_deref(),
        prune: args.prune,
        records: records_inflight(workspace, cx, args),
    })
}

/// The rules whose file is gone, in the plan (#1713): what the search says
/// among the warnings, and with `--prune` each retirement a `delete` row of
/// `changes`, counted in the tally. A plan of retirements alone is a plan,
/// not a skipped run. The first retirement whose state does not read, which
/// fails the plan once the rest is planned ([`finish`]).
fn with_retirements(
    dry: &mut DryRun,
    args: &Args,
    cx: &Context<'_>,
    guard: &Guard<'_>,
) -> Option<opentide_workspace::state::shard::StateError> {
    if !dry.outcome.ok() {
        return None;
    }
    let found = &retirements(args, cx, guard.workspace, guard.owned);
    dry.warnings.extend(found.warnings.iter().cloned());
    // What `--prune` would retire, sent nowhere.
    if let Some(retirable) = found.retirable_json() {
        dry.outcome
            .data
            .insert("retirable".to_owned(), retirable.clone());
        if let Json::Object(members) = &mut dry.result {
            members.insert("retirable".to_owned(), retirable);
        }
    }
    if found.retirements.is_empty() {
        return None;
    }
    let rows: Vec<Json> = (found.retirements.iter())
        .map(|retirement| retirement_row(retirement, guard, &mut dry.warnings))
        .collect();
    let counted = found
        .retirements
        .iter()
        .map(super::deploy_retire::Retirement::change)
        .collect();
    append_changes(dry, rows, counted);
    found
        .retirements
        .iter()
        .find_map(|retirement| match &retirement.request {
            super::deploy_retire::Request::Refused(error) => Some(error.clone()),
            _ => None,
        })
}

/// *retirement*'s plan row, as the real run of *guard* would send it: one the
/// run keeps ([`Guard::kept_retirement`]) is marked `kept: true` with the
/// warning as `reason`; a record binding whose Sysdig `replaces` is kept is a
/// delete, and *warnings* gets why that rule stays; one
/// whose state does not read `fails`, with the state's `code` and `reason`;
/// one the platform cannot send has the reason as `reason`. A retired row
/// with a `reason` sends nothing, and the bulk guard does not count it.
fn retirement_row(
    retirement: &super::deploy_retire::Retirement,
    guard: &Guard<'_>,
    warnings: &mut Vec<String>,
) -> Json {
    use super::deploy_retire::Request;
    let mut row = retirement.change().to_json();
    let Json::Object(members) = &mut row else {
        return row;
    };
    match &retirement.request {
        Request::Refused(error) => {
            members.insert("code".to_owned(), Json::str(error.code));
            members.insert("reason".to_owned(), Json::str(&error.message));
        }
        Request::Delete { .. } => match guard.kept_retirement(retirement) {
            Some(Kept::Rule(kept)) => {
                members.insert("kept".to_owned(), Json::Bool(true));
                members.insert("reason".to_owned(), Json::str(&kept.message));
            }
            Some(Kept::Replaced(kept)) => warnings.push(kept.message),
            None => {}
        },
        Request::Unsupported(reason) => {
            members.insert("reason".to_owned(), Json::str(reason));
        }
    }
    row
}

/// The forge's answers the run would read the name-keyed records for
/// ownership with, when it can persist state (deployment-state 1.33):
/// *states*, `--change-states` as [`change_states_of`] read it, or
/// none. `None` when the run cannot persist state, as the run would not read
/// the records.
fn owning_states<'a>(
    args: &Args,
    cx: &Context<'_>,
    workspace: &opentide_workspace::Workspace,
    runs: &[opentide_compile::strategy::StatusStrategy],
    states: &'a ChangeStates,
) -> Option<&'a ChangeStates> {
    super::deploy_send::persists(
        workspace.root(),
        runs,
        args.persist_state_externally,
        cx.env,
    )
    .then_some(states)
}

/// The `[[macros]]` and `[[lists]]` of `sysdig.toml` in the plan (#3457): one row per entry
/// and tenant in `changes`, the ones a run writes or deletes counted in the
/// tally. A file that breaks a constraint fails the plan, as a run would stop.
fn with_definitions(
    dry: &mut DryRun,
    args: &Args,
    cx: &Context<'_>,
    workspace: &opentide_workspace::Workspace,
    owned: &Owned,
    states: &ChangeStates,
) {
    if !dry.outcome.ok() {
        return;
    }
    let Ok(runs) = opentide_compile::strategy::parse_strategies(
        &args.strategies,
        &owned.statuses,
        "--strategy",
    ) else {
        return;
    };
    // The rules the plan sends to each Sysdig tenant: what a narrowed run's
    // entries are named by.
    let mut rules: indexmap::IndexMap<String, Vec<String>> = indexmap::IndexMap::new();
    if let Some(Json::Object(tenants)) = dry
        .result
        .get("tenants")
        .and_then(|platforms| platforms.get(super::deploy_definitions::PLATFORM))
    {
        for (tenant, uuids) in tenants {
            if let Json::Array(uuids) = uuids {
                rules.insert(
                    tenant.clone(),
                    uuids
                        .iter()
                        .filter_map(Json::as_str)
                        .map(str::to_owned)
                        .collect(),
                );
            }
        }
    }
    let states = owning_states(args, cx, workspace, &runs, states);
    let ask = |change: &opentide_workspace::state::inflight::Change| {
        states
            .as_ref()
            .map_or(Merged::Unknown, |states| states.ask(change))
    };
    let run = super::deploy_definitions::plan(&super::deploy_definitions::Search {
        workspace,
        owned,
        runs: &runs,
        platform: args.platform.as_deref(),
        retire: args.retire_definitions,
        selecting: args.selecting(),
        keys: &[],
        rules: &rules,
        env: cx.env,
        ownership: super::deploy_send::Ownership::of(
            states.is_some(),
            &ask,
            records_inflight(workspace, cx, args),
        ),
    });
    if let Some(issue) = run.issues.first() {
        let message = run
            .issues
            .iter()
            .map(|issue| format!("{}: {}", issue.code, issue.message))
            .collect::<Vec<_>>()
            .join("; ");
        *dry = failed_with(issue.code, message);
        return;
    }
    if run.is_empty() {
        return;
    }
    let rows = super::deploy_definitions::rows(&run, workspace);
    if rows.is_empty() {
        return;
    }
    append_changes(dry, rows, run.changes());
}

/// The Splunk search macros of `splunk.toml` the run would write, each a row
/// of the plan (splunk-macros-1.0, "Plan, dry run, and `--json`"): a file
/// that breaks a constraint, or a create its tenant's snapshot shows taken
/// (`splunk_macro_name_taken`), fails the dry run as it refuses the run.
fn with_macros(
    dry: &mut DryRun,
    args: &Args,
    cx: &Context<'_>,
    workspace: &opentide_workspace::Workspace,
    owned: &Owned,
    states: &ChangeStates,
) {
    if !dry.outcome.ok() {
        return;
    }
    let Ok(runs) = opentide_compile::strategy::parse_strategies(
        &args.strategies,
        &owned.statuses,
        "--strategy",
    ) else {
        return;
    };
    let rules = planned_rules(dry, super::deploy_macros::PLATFORM);
    let states = owning_states(args, cx, workspace, &runs, states);
    let ask = |change: &opentide_workspace::state::inflight::Change| {
        states
            .as_ref()
            .map_or(Merged::Unknown, |states| states.ask(change))
    };
    let run = super::deploy_macros::plan(&super::deploy_macros::Search {
        workspace,
        owned,
        runs: &runs,
        platform: args.platform.as_deref(),
        retire: args.retire_definitions,
        selecting: args.selecting(),
        keys: &[],
        rules: &rules,
        env: cx.env,
        ownership: super::deploy_send::Ownership::of(
            states.is_some(),
            &ask,
            records_inflight(workspace, cx, args),
        ),
    });
    let mut issues = run.issues.clone();
    if issues.is_empty() {
        issues = super::deploy_macros::names_taken(&run, workspace);
    }
    if let Some(issue) = issues.first() {
        let message = issues
            .iter()
            .map(|issue| format!("{}: {}", issue.code, issue.message))
            .collect::<Vec<_>>()
            .join("; ");
        *dry = failed_with(issue.code, message);
        return;
    }
    let rows = super::deploy_macros::rows(&run, workspace);
    if rows.is_empty() {
        return;
    }
    append_changes(dry, rows, run.changes());
}

/// The rules the plan sends to each tenant of *platform*: what a narrowed
/// run's definitions and macros are named by.
fn planned_rules(dry: &DryRun, platform: &str) -> indexmap::IndexMap<String, Vec<String>> {
    let mut rules: indexmap::IndexMap<String, Vec<String>> = indexmap::IndexMap::new();
    if let Some(Json::Object(tenants)) = dry
        .result
        .get("tenants")
        .and_then(|platforms| platforms.get(platform))
    {
        for (tenant, uuids) in tenants {
            if let Json::Array(uuids) = uuids {
                rules.insert(
                    tenant.clone(),
                    uuids
                        .iter()
                        .filter_map(Json::as_str)
                        .map(str::to_owned)
                        .collect(),
                );
            }
        }
    }
    rules
}

/// *rows* added to the plan's `changes`, *counted* added to its tally: the
/// message, the summary and a plan of these rows alone, not a skipped run.
fn append_changes(dry: &mut DryRun, rows: Vec<Json>, counted: Vec<opentide_compile::plan::Change>) {
    let mut changes: Vec<Json> = match dry.result.get("changes") {
        Some(Json::Array(items)) => items.clone(),
        _ => Vec::new(),
    };
    let mut planned: Vec<opentide_compile::plan::Change> =
        changes.iter().filter_map(change_of).collect();
    super::deploy_bindings::place(&mut changes, rows);
    planned.extend(counted);
    let mut platforms: Vec<&str> = planned.iter().map(|c| c.platform.as_str()).collect();
    platforms.sort_unstable();
    platforms.dedup();
    let mut tenants: Vec<(&str, &str)> = planned
        .iter()
        .filter_map(|c| c.tenant.as_deref().map(|t| (c.platform.as_str(), t)))
        .collect();
    tenants.sort_unstable();
    tenants.dedup();
    let message = opentide_compile::plan::message(&planned);
    let summary = opentide_compile::plan::summary(&planned, platforms.len(), tenants.len());
    let changes = Json::Array(changes);
    let was_skipped = dry.outcome.status == Status::Skipped;
    if was_skipped {
        // Nothing else to deploy: the retirements are the plan.
        dry.outcome.status = Status::Completed;
        dry.outcome.exit_code = ExitCode::Success;
        dry.outcome.failure = None;
        dry.outcome.next_actions.clear();
        dry.outcome
            .data
            .retain(|key, _| !matches!(key.as_str(), "advice" | "detail"));
        dry.plan_kind = true;
    }
    dry.outcome
        .data
        .insert("changes".to_owned(), changes.clone());
    dry.outcome.message.clone_from(&message);
    dry.outcome_line = Some(message.clone());
    // The plan's counts again, the rest of the summary (`skipped`) kept.
    if let Json::Object(members) = summary {
        for (key, count) in members {
            dry.outcome.summary.insert(key, count);
        }
    }
    if let Json::Object(members) = &mut dry.result {
        members.insert("changes".to_owned(), changes);
        members.insert("message".to_owned(), Json::str(message));
        members.insert("status".to_owned(), Json::str(dry.outcome.status.as_str()));
        if was_skipped {
            members.retain(|key, _| !matches!(key.as_str(), "advice" | "detail"));
        }
    }
}

/// A row of a dry run's `changes`, read back into the plan's change.
fn change_of(row: &Json) -> Option<opentide_compile::plan::Change> {
    let text = |key: &str| row.get(key).and_then(Json::as_str).map(str::to_owned);
    let action = text("action")?;
    let action = opentide_compile::plan::ACTIONS
        .iter()
        .find(|(name, _)| *name == action)
        .map(|(name, _)| *name)?;
    Some(opentide_compile::plan::Change {
        platform: text("platform")?,
        tenant: text("tenant"),
        uuid: text("uuid").unwrap_or_default(),
        name: text("name").unwrap_or_default(),
        status: text("status").unwrap_or_default(),
        action,
        fails: row.get("fails") == Some(&Json::Bool(true)),
        retired: row.get("retired") == Some(&Json::Bool(true)),
        deselected: row.get("deselected") == Some(&Json::Bool(true)),
    })
}

/// The canonical UUIDs of the rules a dry run's `changes` send to a tenant.
fn planned_uuids(result: &Json) -> Vec<String> {
    match result.get("changes") {
        Some(Json::Array(changes)) => changes
            .iter()
            .filter(|change| change.get("tenant").is_some_and(|tenant| !tenant.is_null()))
            .filter_map(|change| change.get("uuid").and_then(Json::as_str))
            .map(opentide_compile::rule::canonical_uuid)
            .collect(),
        _ => Vec::new(),
    }
}

/// What the push's deploy does at its status promotion, when the run is one
/// that promotes.
fn preview(
    args: &Args,
    cx: &Context<'_>,
    workspace: &opentide_workspace::Workspace,
    owned: &Owned,
    options: opentide_workspace::RootOptions,
) -> Result<Option<super::promotion_preview::Preview>, String> {
    let reads_changes = !args.all && args.uuids.is_empty() && args.files.is_empty();
    if args.skip_promotion || !reads_changes {
        return Ok(None);
    }
    let Ok(runs) = opentide_compile::strategy::parse_strategies(
        &args.strategies,
        &owned.statuses,
        "--strategy",
    ) else {
        return Ok(None);
    };
    if !super::promotion_preview::applies(&runs, reads_changes, cx.env) {
        return Ok(None);
    }
    let (rules_dir, folder) = dry_run::rules_folder(workspace);
    let env = |name: &str| cx.env.get(name).map(str::to_owned);
    // The dry run reports a diff it cannot read itself.
    let Ok((scope, _)) = dry_run::git_scope(workspace.root(), cx.cwd, &env, &rules_dir, &folder)
    else {
        return Ok(None);
    };
    let local = if cx.debug {
        opentide_compile::plan::local_scope(workspace.fs().as_ref(), &rules_dir, &folder).files
    } else {
        Vec::new()
    };
    super::promotion_preview::promoted_workspace(owned, options, &scope.files, &local, cx.debug)
        .map(Some)
}

/// The warnings of a push that could promote: a branch the CI environment
/// does not say, and a stale `OPENTIDE_DEFAULT_BRANCH`.
fn promotion_warnings(args: &Args, cx: &Context, owned: &Owned) -> Vec<String> {
    let reads_changes = !args.all && args.uuids.is_empty() && args.files.is_empty();
    if args.skip_promotion || !reads_changes {
        return Vec::new();
    }
    let Ok(runs) = opentide_compile::strategy::parse_strategies(
        &args.strategies,
        &owned.statuses,
        "--strategy",
    ) else {
        return Vec::new();
    };
    let enabled =
        opentide_compile::promotion::Settings::new(&owned.config, &owned.statuses).enabled;
    super::promotion_preview::warnings(&runs, reads_changes, cx.env, enabled)
}

/// A run refused before it started: a usage error, exit 2.
fn refused(message: String, failure_code: &str, argument: &str) -> DryRun {
    let mut failure = Failure::new(failure_code, message);
    failure.argument = Some(argument.to_owned());
    let outcome = Outcome::failed(COMMAND, ExitCode::Usage, failure);
    DryRun {
        result: Json::Null,
        outcome,
        warnings: Vec::new(),
        outcome_line: None,
        plan_kind: false,
        diagnostics: Vec::new(),
        compiled: Vec::new(),
        refused: true,
        policy_names: Names::new(),
    }
}

/// A run that stopped on an error of its own (the workspace did not open).
fn failed(message: String) -> DryRun {
    failed_with(COMMAND_FAILED, message)
}

/// A run that stopped on an error of its own, under `code`.
fn failed_with(code: &str, message: String) -> DryRun {
    let outcome = Outcome::failed(
        COMMAND,
        ExitCode::Failure,
        Failure::new(code, message.clone()),
    );
    DryRun {
        result: Json::object([
            ("status", Json::str("failed")),
            ("message", Json::Str(message)),
        ]),
        outcome,
        warnings: Vec::new(),
        outcome_line: None,
        plan_kind: false,
        diagnostics: Vec::new(),
        compiled: Vec::new(),
        refused: false,
        policy_names: Names::new(),
    }
}

/// The envelope's parts of a service result:
/// `message`, `status` and `warnings` leave the command's keys, the usage
/// failure or the status names `failure.code`.
fn from_outcome(outcome: dry_run::Outcome, at_root: bool) -> DryRun {
    let result = Json::Object(outcome.payload.clone());
    let mut data = Object::new();
    let mut message = "Deployment completed".to_owned();
    let mut status = "completed".to_owned();
    let mut warnings: Vec<String> = Vec::new();
    if let Json::Object(members) = &result {
        for (key, value) in members {
            match (key.as_str(), value) {
                ("message", Json::Str(text)) => text.clone_into(&mut message),
                ("status", Json::Str(text)) => text.clone_into(&mut status),
                ("warnings", Json::Array(items)) => {
                    warnings = items
                        .iter()
                        .map(|item| match item {
                            Json::Str(text) => text.clone(),
                            other => crate::json::document_text(other, false)
                                .trim_end()
                                .to_owned(),
                        })
                        .collect();
                }
                _ => {
                    data.insert(key.clone(), value.clone());
                }
            }
        }
    }
    let exit_code = outcome.exit_code;
    let ok = status != "failed";
    let failure = if let Some(usage) = &outcome.usage {
        let mut failure = Failure::new(usage.code.as_str(), message.clone());
        failure.argument = usage.argument.map(str::to_owned);
        failure.suggestion.clone_from(&usage.suggestion);
        Some(failure)
    } else if !ok || exit_code != 0 {
        // A rule file that is not one mapping carries its `yaml_parse`
        // finding (D9); a rule that does not compile carries its own codes in
        // the same list, and the run's code stays `command_failed`.
        let unreadable = matches!(
            result.get("diagnostics"),
            Some(Json::Array(items)) if !items.is_empty()
                && items.iter().all(|item| item.get("code").and_then(Json::as_str) == Some(super::YAML_PARSE))
        );
        let failure_code = match status.as_str() {
            "issues" => ISSUES_FOUND,
            "skipped" => NOT_RUN,
            _ if unreadable => super::YAML_PARSE,
            _ => COMMAND_FAILED,
        };
        let error = data
            .get("error")
            .and_then(|value| match value {
                Json::Str(text) if !text.is_empty() => Some(text.clone()),
                _ => None,
            })
            .unwrap_or_else(|| message.clone());
        Some(Failure::new(failure_code, error))
    } else {
        None
    };
    let mut next_actions = Vec::new();
    if status == "skipped" && !at_root {
        next_actions.push(NextAction::new(NO_WORKSPACE_STEP.0, NO_WORKSPACE_STEP.1));
    }
    let summary = match outcome.summary.clone() {
        Some(Json::Object(members)) => members,
        _ => Object::new(),
    };
    let diagnostics = result
        .get("diagnostics")
        .map(|items| match items {
            Json::Array(items) => items.iter().map(plan_diagnostic).collect(),
            _ => Vec::new(),
        })
        .unwrap_or_default();
    let compiled = match result.get("payloads") {
        Some(Json::Object(members)) => members.iter().map(|(key, _)| key.clone()).collect(),
        _ => Vec::new(),
    };
    DryRun {
        outcome: Outcome {
            command: COMMAND.to_owned(),
            status: Status::from_text(&status),
            message,
            data: Object::from_iter(data),
            exit_code: ExitCode::of_service(exit_code),
            summary: Object::from_iter(summary),
            next_actions,
            failure,
        },
        warnings,
        outcome_line: outcome.outcome_line,
        plan_kind: outcome.outcome_kind == Some("plan"),
        result,
        diagnostics,
        compiled,
        refused: false,
        policy_names: Names::new(),
    }
}

/// Markdown code spans (`` `response` ``) quoted as every other frame
/// quotes a name (`'response'`).
fn quoted(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some((head, after)) = rest.split_once('`') {
        out.push_str(head);
        match after.split_once('`') {
            Some((code, tail)) if !code.is_empty() => {
                out.push('\'');
                out.push_str(code);
                out.push('\'');
                rest = tail;
            }
            _ => {
                out.push('`');
                rest = after;
            }
        }
    }
    out.push_str(rest);
    out
}

/// One rule a dry run could not compile, as a code frame (`plan_diagnostic`):
/// the frame's location names the rule's file, so a rule with no file is
/// named in a note instead.
fn plan_diagnostic(item: &Json) -> Diagnostic {
    let text = |key: &str| match item.get(key) {
        Some(Json::Str(text)) if !text.is_empty() => Some(text.clone()),
        _ => None,
    };
    let severity = if text("severity").as_deref() == Some("warning") {
        Severity::Warning
    } else {
        Severity::Error
    };
    let mut diagnostic = Diagnostic::new(
        &text("code").unwrap_or_else(|| "compile_failed".to_owned()),
        severity,
        &quoted(&text("message").unwrap_or_default()),
    );
    let source = text("file_path");
    let path = text("path");
    if source.is_none() && path.is_none() {
        diagnostic.notes = vec![(
            "rule".to_owned(),
            text("name").or_else(|| text("uuid")).unwrap_or_default(),
        )];
    }
    diagnostic.path = path;
    diagnostic.file_path = source.map(Into::into);
    // A finding with a place (`yaml_parse`) is framed at it.
    let number = |key: &str| {
        item.get(key)
            .and_then(Json::as_u64)
            .and_then(|n| usize::try_from(n).ok())
    };
    diagnostic.line = number("line");
    diagnostic.column = number("column");
    diagnostic.end_line = number("end_line");
    diagnostic.end_column = number("end_column");
    diagnostic.help = text("help").map(|help| quoted(&help));
    diagnostic.object_uuid = text("uuid");
    diagnostic
}

/// The UUID's tail after `…` (`short_uuid`).
pub fn short_uuid(uuid: &str) -> String {
    let count = uuid.chars().count();
    if count <= 12 {
        return uuid.to_owned();
    }
    let tail: String = uuid.chars().skip(count - 12).collect();
    format!("…{tail}")
}

/// A row's glyph, label and style by action; an unknown action is
/// a create or update.
fn row_style(action: &str) -> (&'static str, &'static str, Style) {
    match action {
        "create" => ("+", "create", AnsiColor::Green.on_default().bold()),
        "update" => ("~", "update", AnsiColor::Yellow.on_default().bold()),
        "disable" => (
            glyphs::DISABLE,
            "disable",
            AnsiColor::Magenta.on_default().bold(),
        ),
        "delete" => ("×", "delete", AnsiColor::Red.on_default().bold()),
        // Looked up by its marker at deploy time (#4228).
        "adopt" => ("+", "create or adopt", AnsiColor::Green.on_default().bold()),
        // A Falco definition's own actions (#3457).
        "replace" => ("~", "replace", AnsiColor::Yellow.on_default().bold()),
        "retire" => ("×", "retire", AnsiColor::Red.on_default().bold()),
        "retirable" => (glyphs::SKIP, "retirable", Style::new().dimmed()),
        // A dry run that read the tenant (#3437).
        "unchanged" => (glyphs::OK, "unchanged", Style::new().dimmed()),
        "absent" => (glyphs::SKIP, "absent", Style::new().dimmed()),
        _ => (
            "+",
            "create or update",
            AnsiColor::Green.on_default().bold(),
        ),
    }
}

fn json_text(value: Option<&Json>) -> String {
    match value {
        Some(Json::Str(text)) => text.clone(),
        Some(Json::Null) | None => String::new(),
        Some(other) => crate::json::document_text(other, false)
            .trim_end()
            .to_owned(),
    }
}

/// The plan's header line: strategy, scope and the dry run.
fn plan_header(result: &Json, summary: &Object) -> Text {
    let count = |key: &str| {
        summary.get(key).and_then(|value| match value {
            Json::Int(number) => usize::try_from(*number).ok(),
            _ => None,
        })
    };
    let scope = match (count("platforms"), count("tenants")) {
        (Some(platforms), Some(tenants)) => Some(format!(
            "{}, {}",
            plural(platforms, "platform", None),
            plural(tenants, "tenant", None)
        )),
        _ => None,
    };
    let separator = format!(" {} ", glyphs::SEPARATOR);
    let bold = Style::new().bold();
    // The header is bold throughout, its labels bold and dim.
    let bold_dim = bold.dimmed();
    let mut header = Text::styled("Deploy plan", &bold);
    let strategies: Vec<String> = match result.get("strategies") {
        Some(Json::Array(items)) => items.iter().map(|item| json_text(Some(item))).collect(),
        _ => Vec::new(),
    };
    if !strategies.is_empty() {
        header.append(&format!("{separator}strategy "), &bold_dim);
        header.append(&strategies.join(" "), &bold);
    }
    if let Some(scope) = scope {
        header.append(&format!("{separator}{scope}"), &bold_dim);
    }
    header.append(&format!("{separator}dry run, nothing is sent"), &bold_dim);
    header
}

/// One change as the cells of its row: action, name, short UUID, status;
/// *payloads* name a replaced Sysdig rule's new name (#3509).
fn plan_row(row: &Json, payloads: Option<&Json>, names: &Names) -> Vec<Text> {
    let (bold, dim) = (Style::new().bold(), Style::new().dimmed());
    // A rule a dry run read (#3437) shows what a real run would do.
    let action = json_text(row.get("outcome").or_else(|| row.get("action")));
    let replace = super::deploy_replace::replace_shown(row, payloads);
    let (mut glyph, mut label, mut style) = row_style(&action);
    // A Sysdig update that replaces its rule (#3509).
    if let Some((replacing, _)) = replace.as_ref().filter(|_| action == "update") {
        label = replacing;
    }
    // A delete or a disable row 3c leaves to the production run.
    if row.get("kept") == Some(&Json::Bool(true)) {
        (glyph, label, style) = (glyphs::SKIP, "kept", Style::new().dimmed());
    }
    if row.get("fails") == Some(&Json::Bool(true)) {
        // Its frame prints below; the row must not promise a create.
        (glyph, label, style) = (
            glyphs::FAILED,
            "would fail",
            AnsiColor::Red.on_default().bold(),
        );
    }
    let uuid = json_text(row.get("uuid"));
    let name = match row.get("name") {
        Some(Json::Str(name)) if !name.is_empty() => name.clone(),
        _ => uuid.clone(),
    };
    let mut status = match row.get("status") {
        // A rule whose file is gone (#1713).
        _ if row.get("retired") == Some(&Json::Bool(true)) && row.get("kind").is_some() => {
            "definition file deleted".to_owned()
        }
        // One whose file no longer selects the tenant (#4719).
        _ if row.get("deselected") == Some(&Json::Bool(true)) => {
            "tenant removed from the rule file".to_owned()
        }
        _ if row.get("retired") == Some(&Json::Bool(true)) => "rule file deleted".to_owned(),
        Some(Json::Str(status)) if !status.is_empty() => {
            format!("status {status}")
        }
        _ => String::new(),
    };
    // Row 3c: the production run deletes or retires it after merge.
    if row.get("kept") == Some(&Json::Bool(true)) {
        if !status.is_empty() {
            status.push_str(&format!(" {} ", glyphs::SEPARATOR));
        }
        status.push_str("bound in deployment state, left to the production run");
    }
    // What a write would replace on the tenant (#3437).
    if let Some(Json::Array(paths)) = row.get("changed") {
        let paths: Vec<String> = paths.iter().map(|path| json_text(Some(path))).collect();
        if !status.is_empty() {
            status.push_str(&format!(" {} ", glyphs::SEPARATOR));
        }
        status.push_str(&format!("changes {}", paths.join(", ")));
    }
    // The rule a Sysdig replacement retires (#3509).
    if let Some((_, replace)) = replace {
        if !status.is_empty() {
            status.push_str(&format!(" {} ", glyphs::SEPARATOR));
        }
        status.push_str(&replace);
    }
    // The policies a Sysdig rule binds to (#3548), with the snapshot's names.
    if let Some(bound) = super::deploy_bindings::policies_shown(row, names) {
        if !status.is_empty() {
            status.push_str(&format!(" {} ", glyphs::SEPARATOR));
        }
        status.push_str(&bound);
    }
    // The exclusions the row's rule carries on its tenant (exclusions 1.0).
    for excluded in exclusions_shown(row) {
        if !status.is_empty() {
            status.push_str(&format!(" {} ", glyphs::SEPARATOR));
        }
        status.push_str(&excluded);
    }
    vec![
        Text::styled(&format!("{glyph} {label}"), &style),
        Text::styled(&name, &bold),
        Text::styled(&short_uuid(&uuid), &dim),
        Text::styled(&status, &dim),
    ]
}

/// What a row says of each of its `exclusions`: the entry, the home it is
/// from, and until when it applies, or why it does not.
fn exclusions_shown(row: &Json) -> Vec<String> {
    let Some(Json::Array(entries)) = row.get("exclusions") else {
        return Vec::new();
    };
    entries
        .iter()
        .map(|entry| {
            let name = json_text(entry.get("name"));
            let source = json_text(entry.get("source"));
            let expires = match entry.get("expires") {
                Some(Json::Str(date)) => Some(date.as_str()),
                _ => None,
            };
            match (json_text(entry.get("status")).as_str(), expires) {
                ("applied", Some(date)) => format!("excludes {name} ({source}, until {date})"),
                ("applied", None) => format!("excludes {name} ({source})"),
                ("expired", Some(date)) => format!("{name} expired {date} ({source})"),
                (other, _) => format!("{name} {other} ({source})"),
            }
        })
        .collect()
}

/// One platform's lines: its title, then its rows under each tenant.
fn plan_platform(
    platform: &str,
    rows: &[&Json],
    (result, names): (&Json, &Names),
    lines: &mut Vec<(Text, Option<usize>)>,
) {
    let tenants = result.get("tenants");
    let (bold, dim) = (Style::new().bold(), Style::new().dimmed());
    let separator = format!(" {} ", glyphs::SEPARATOR);
    let mut tenant_names: Vec<String> = rows
        .iter()
        .filter_map(|row| match row.get("tenant") {
            Some(Json::Str(tenant)) if !tenant.is_empty() => Some(tenant.clone()),
            _ => None,
        })
        .collect();
    tenant_names.sort();
    tenant_names.dedup();
    let configured = match tenants.and_then(|tenants| tenants.get(platform)) {
        Some(Json::Object(members)) if !members.is_empty() => members.len(),
        _ => tenant_names.len(),
    };
    lines.push((Text::default(), Some(4)));
    let mut title = Text::styled(platform, &bold);
    title.append(
        &format!("{separator}{}", plural(configured, "tenant", None)),
        &dim,
    );
    lines.push((title, Some(4)));
    let mut groups: Vec<(Option<String>, Vec<&Json>)> = Vec::new();
    for row in rows {
        let tenant = match row.get("tenant") {
            Some(Json::Null) | None => None,
            Some(other) => Some(json_text(Some(other))),
        };
        match groups.iter_mut().find(|(name, _)| *name == tenant) {
            Some((_, members)) => members.push(row),
            None => groups.push((tenant, vec![row])),
        }
    }
    for (tenant, members) in &groups {
        if let Some(tenant) = tenant {
            let mut line = Text::plain("  ");
            line.append(tenant, &bold);
            lines.push((line, Some(6)));
        }
        let payloads = result.get("payloads");
        let cells: Vec<Vec<Text>> = members
            .iter()
            .map(|row| plan_row(row, payloads, names))
            .collect();
        let indent = if tenant.is_some() { 4 } else { 2 };
        for line in columns(&cells, 2, indent, &[]) {
            lines.push((line, None));
        }
    }
}

/// The plan grouped by platform, then tenant (`plan_view`).
fn plan_view(result: &Json, summary: &Object, names: &Names) -> Vec<(Text, Option<usize>)> {
    let Some(Json::Array(changes)) = result.get("changes") else {
        return Vec::new();
    };
    if changes.is_empty() {
        return Vec::new();
    }
    let mut lines: Vec<(Text, Option<usize>)> = vec![(plan_header(result, summary), Some(4))];
    let mut platforms: Vec<(String, Vec<&Json>)> = Vec::new();
    for change in changes {
        let platform = json_text(change.get("platform"));
        match platforms.iter_mut().find(|(name, _)| *name == platform) {
            Some((_, rows)) => rows.push(change),
            None => platforms.push((platform, vec![change])),
        }
    }
    for (platform, rows) in &platforms {
        plan_platform(platform, rows, (result, names), &mut lines);
    }
    lines.push((Text::default(), Some(4)));
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #4359: a dry run that stops before it plans (the promotion preview,
    /// or the workspace reopened over the fold's writes) keeps its own
    /// failure and still reports the records the fold could not fold.
    #[test]
    fn a_dry_run_that_stops_still_reports_the_records_it_could_not_fold() {
        let folds = super::super::deploy_send::Folds::failing(
            "u-1",
            opentide_workspace::state::shard::StateError::new("deployment_state_shape", "bad"),
        );
        let dry = stopped("the workspace no longer opens".to_owned(), &folds);
        let records = Json::Array(vec![Json::object([
            ("object_uuid", Json::str("u-1")),
            ("code", Json::str("deployment_state_shape")),
            ("message", Json::str("bad")),
        ])]);
        assert_eq!(dry.outcome.data.get(FOLD_FAILED), Some(&records));
        assert_eq!(dry.result.get(FOLD_FAILED), Some(&records));
        assert_eq!(dry.outcome.exit_code, ExitCode::Failure);
        let failure = dry.outcome.failure.as_ref().expect("a failure");
        assert_eq!(failure.code, COMMAND_FAILED);
        assert_eq!(failure.message, "the workspace no longer opens");
    }

    /// The rules the plan sends to each tenant of a platform, in the plan's
    /// order: a tenant whose entry is no list is left out, and so is an entry
    /// of a list that is no UUID.
    #[test]
    fn the_planned_rules_are_the_plans_uuids_by_tenant_of_the_platform() {
        let mut dry = failed("planned".to_owned());
        dry.result = serde_json::from_str(
            r#"{"tenants": {
                "splunk": {"prod": ["b", "a", 7], "dr": [], "odd": "c"},
                "sentinel": {"eu": ["x"]}}}"#,
        )
        .expect("the test's JSON");
        let rules = planned_rules(&dry, "splunk");
        let rules: Vec<(&str, Vec<&str>)> = rules
            .iter()
            .map(|(tenant, uuids)| (tenant.as_str(), uuids.iter().map(String::as_str).collect()))
            .collect();
        assert_eq!(rules, [("prod", vec!["b", "a"]), ("dr", vec![])]);
        assert!(planned_rules(&dry, "datadog").is_empty());
    }

    /// A `--uuid` or a `--file` alone narrows the run.
    #[test]
    fn a_uuid_or_a_file_alone_selects() {
        let with = |uuids: &[&str], files: &[&str]| {
            Args {
                uuids: uuids.iter().map(|u| (*u).to_owned()).collect(),
                files: files.iter().map(|f| (*f).to_owned()).collect(),
                ..Args::default()
            }
            .selecting()
        };
        assert!(!with(&[], &[]));
        assert!(with(&["u"], &[]));
        assert!(with(&[], &["f.yml"]));
        assert!(with(&["u"], &["f.yml"]));
    }

    #[test]
    fn code_spans_are_quoted_as_frames_quote_names() {
        assert_eq!(quoted("set `response` and `x`"), "set 'response' and 'x'");
        assert_eq!(quoted("a lone ` stays"), "a lone ` stays");
        assert_eq!(quoted("``"), "``");
        // #1946: code spans among multi-byte text.
        assert_eq!(quoted("é `réponse😀` et `x` 😀"), "é 'réponse😀' et 'x' 😀");
        assert_eq!(quoted("😀`é"), "😀`é");
        assert_eq!(quoted("é``😀`x`"), "é`'😀'x`");
    }

    #[test]
    fn a_uuid_shows_its_last_twelve_characters() {
        assert_eq!(
            short_uuid("00000000-0000-4000-8003-000000000001"),
            "…000000000001"
        );
        assert_eq!(short_uuid("short"), "short");
        assert_eq!(short_uuid("123456789012"), "123456789012");
    }

    #[test]
    fn a_failure_without_a_file_names_its_rule_in_a_note() {
        let item = Json::object([
            ("code", Json::str("compile_invalid_rule")),
            ("severity", Json::str("error")),
            ("message", Json::str("bad `query`")),
            ("help", Json::str("fix `it`")),
            ("path", Json::Null),
            ("file_path", Json::Null),
            ("uuid", Json::str("u")),
            ("name", Json::str("Rule")),
        ]);
        let diagnostic = plan_diagnostic(&item);
        assert_eq!(diagnostic.code, "compile_invalid_rule");
        assert_eq!(diagnostic.message, "bad 'query'");
        assert_eq!(diagnostic.help.as_deref(), Some("fix 'it'"));
        assert_eq!(diagnostic.notes, [("rule".to_owned(), "Rule".to_owned())]);
        assert_eq!(diagnostic.object_uuid.as_deref(), Some("u"));
        let mut placed = item.clone();
        if let Json::Object(members) = &mut placed {
            for (key, value) in members.iter_mut() {
                if key == "path" {
                    *value = Json::str("objects/rules/r.yaml");
                }
            }
        }
        let diagnostic = plan_diagnostic(&placed);
        assert!(diagnostic.notes.is_empty());
        assert_eq!(diagnostic.path.as_deref(), Some("objects/rules/r.yaml"));
    }

    #[test]
    fn every_action_has_its_glyph_and_label() {
        assert_eq!(row_style("create").1, "create");
        assert_eq!(
            row_style("update"),
            ("~", "update", AnsiColor::Yellow.on_default().bold())
        );
        assert_eq!(row_style("disable").1, "disable");
        assert_eq!(
            row_style("delete"),
            ("×", "delete", AnsiColor::Red.on_default().bold())
        );
        assert_eq!(
            row_style("adopt"),
            ("+", "create or adopt", AnsiColor::Green.on_default().bold())
        );
        assert_eq!(
            row_style("upsert"),
            (
                "+",
                "create or update",
                AnsiColor::Green.on_default().bold()
            )
        );
    }

    /// #4549: a kept disable leaves the summary, the message and the line
    /// the text view prints.
    #[test]
    fn a_kept_disable_is_uncounted_wherever_the_plan_counts_it() {
        let message = "Plan: 1 to update, 2 to disable, 1 to delete";
        let mut dry = failed(String::new());
        dry.outcome
            .summary
            .insert("disable".to_owned(), Json::Int(2));
        dry.outcome.message = message.to_owned();
        dry.outcome_line = Some(message.to_owned());
        dry.result = Json::object([("message", Json::str(message))]);
        uncount_disables(&mut dry, 1);
        let now = "Plan: 1 to update, 1 to disable, 1 to delete";
        assert_eq!(dry.outcome.summary.get("disable"), Some(&Json::Int(1)));
        assert_eq!(dry.outcome.message, now);
        assert_eq!(dry.outcome_line.as_deref(), Some(now));
        assert_eq!(dry.result.get("message"), Some(&Json::str(now)));
    }

    #[test]
    fn only_a_definitions_update_is_left_out_of_the_bulk_count() {
        let row = |json: &str| Json::parse(json).unwrap();
        assert!(!counts_toward_bulk(&row(
            r#"{"kind":"list","action":"update"}"#
        )));
        assert!(counts_toward_bulk(&row(
            r#"{"kind":"list","action":"create"}"#
        )));
        assert!(counts_toward_bulk(&row(
            r#"{"kind":"list","action":"delete"}"#
        )));
        assert!(counts_toward_bulk(&row(r#"{"action":"update"}"#)));
        // A delete row 3c keeps is never sent.
        assert!(!counts_toward_bulk(&row(
            r#"{"action":"delete","kept":true}"#
        )));
        assert!(counts_toward_bulk(&row(
            r#"{"action":"delete","kept":false}"#
        )));
        assert!(!counts_toward_bulk(&row(
            r#"{"kind":"macro","action":"retire","kept":true}"#
        )));
        // A disable it keeps may still find a rule to disable.
        assert!(counts_toward_bulk(&row(
            r#"{"action":"disable","kept":true}"#
        )));
        assert!(counts_toward_bulk(&row(r#"{"uuid":"u"}"#)));
    }

    #[test]
    fn a_falco_definitions_actions_have_their_own_glyph_and_label() {
        assert_eq!(row_style("replace").0, "~");
        assert_eq!(row_style("replace").1, "replace");
        assert_eq!(row_style("retire").0, "×");
        assert_eq!(row_style("retire").1, "retire");
        assert_eq!(row_style("retirable").0, glyphs::SKIP);
        assert_eq!(row_style("retirable").1, "retirable");
    }

    #[test]
    fn a_retired_definition_row_says_its_definition_file_is_gone_and_a_rule_row_its_rule_file() {
        let cells = |json: &str| row_cells(json, None).join(" | ");
        assert!(
            cells(
                r#"{"platform":"sysdig","action":"delete","retired":true,"kind":"list","name":"x"}"#
            )
            .contains("definition file deleted")
        );
        let rule = cells(r#"{"platform":"sysdig","action":"delete","retired":true,"name":"x"}"#);
        assert!(
            rule.contains("rule file deleted") && !rule.contains("definition"),
            "{rule}"
        );
        let deselected = r#"{"platform":"sysdig","action":"delete","retired":true,"deselected":true,"name":"x"}"#;
        let dropped = cells(deselected);
        assert!(
            dropped.contains("tenant removed from the rule file") && !dropped.contains("deleted"),
            "{dropped}"
        );
        let kept = cells(
            r#"{"platform":"sysdig","action":"update","kind":"list","name":"x","status":"PRODUCTION"}"#,
        );
        assert!(
            kept.contains("status PRODUCTION") && !kept.contains("deleted"),
            "{kept}"
        );
    }

    #[test]
    fn a_row_names_each_exclusion_its_home_and_until_when() {
        let cells = row_cells(
            r#"{"action":"update","name":"Rule","platform":"sentinel","status":"PRODUCTION","tenant":"lab","uuid":"00000000-0000-4000-8047-000000000001","exclusions":[
                {"name":"a","source":"rule","status":"applied","expires":"2027-06-30"},
                {"name":"b","source":"rule","status":"applied","expires":null},
                {"name":"c","source":"rule","status":"expired","expires":"2027-06-29"},
                {"name":"d","source":"rule","status":"disabled","expires":"2027-07-01"}]}"#,
            None,
        );
        assert_eq!(
            cells[3],
            "status PRODUCTION · excludes a (rule, until 2027-06-30) · excludes b (rule) · \
             c expired 2027-06-29 (rule) · d disabled (rule)"
        );
    }

    /// The plain text of a change's row cells.
    fn row_cells(row: &str, payloads: Option<&Json>) -> Vec<String> {
        let row = Json::parse(row).unwrap_or(Json::Null);
        plan_row(&row, payloads, &Names::new())
            .iter()
            .map(Text::as_plain)
            .collect()
    }

    /// #3509: a Sysdig update that replaces its rule reads `replace
    /// (rename)`, its status the old and the new name; a disable keeps its
    /// label; a row that replaces nothing is unchanged.
    #[test]
    fn a_replaced_sysdig_rule_reads_replace_rename() {
        const UUID: &str = "00000000-0000-4000-8047-000000000032";
        let payloads = Json::parse(&format!(
            r#"{{"sysdig":[{{"uuid":"{UUID}","bodies":{{"lab":{{"name":"New","details":{{"append":false}}}}}}}}]}}"#
        ))
        .ok();
        let row = |action: &str, replaces: &str| {
            format!(
                r#"{{"action":"{action}","name":"Rule","platform":"sysdig","status":"STAGING","tenant":"lab","uuid":"{UUID}"{replaces}}}"#
            )
        };
        let replaced = r#","replaces":"98","replaces_name":"Old""#;
        assert_eq!(
            row_cells(&row("update", replaced), payloads.as_ref()),
            [
                "~ replace (rename)",
                "Rule",
                "…000000000032",
                "status STAGING · replaces 'Old' with 'New'"
            ]
        );
        assert_eq!(
            row_cells(&row("disable", replaced), payloads.as_ref()),
            [
                &format!("{} disable", glyphs::DISABLE),
                "Rule",
                "…000000000032",
                "status STAGING · replaces 'Old' with 'New'"
            ]
        );
        assert_eq!(
            row_cells(&row("update", ""), payloads.as_ref()),
            ["~ update", "Rule", "…000000000032", "status STAGING"]
        );
        // The same name, the block now a tuning of it, or no longer one.
        let same = r#","replaces":"98","replaces_name":"New""#;
        assert_eq!(
            row_cells(&row("update", same), payloads.as_ref())[..1],
            ["~ replace (no longer a tuning)"]
        );
        assert_eq!(
            row_cells(&row("update", same), payloads.as_ref())[3],
            "status STAGING · replaces 'New'"
        );
        let tuning = Json::parse(&format!(
            r#"{{"sysdig":[{{"uuid":"{UUID}","bodies":{{"lab":{{"name":"New","details":{{"append":true}}}}}}}}]}}"#
        ))
        .ok();
        assert_eq!(
            row_cells(&row("update", same), tuning.as_ref())[..1],
            ["~ replace (becomes a tuning)"]
        );
        // No body shown: the old name alone.
        assert_eq!(
            row_cells(&row("update", replaced), None),
            [
                "~ replace",
                "Rule",
                "…000000000032",
                "status STAGING · replaces 'Old'"
            ]
        );
        // With no status, the note alone.
        let bare = format!(
            r#"{{"action":"update","platform":"sysdig","tenant":"lab","uuid":"{UUID}"{replaced}}}"#
        );
        assert_eq!(
            row_cells(&bare, payloads.as_ref())[3],
            "replaces 'Old' with 'New'"
        );
    }

    #[test]
    fn the_strategies_are_the_deployable_ones() {
        let names: Vec<&str> = opentide_compile::strategy::DEPLOYABLE
            .iter()
            .map(|strategy| strategy.name())
            .collect();
        assert_eq!(names, STRATEGIES);
    }

    /// A platform's title counts the tenants its configuration names, else,
    /// when it names none, the distinct tenants of its rows (an empty name is
    /// none); its rows follow under one heading per tenant, in the order the
    /// tenants first appear.
    #[test]
    fn a_platforms_title_counts_its_configured_tenants_else_those_of_its_rows() {
        let rows: Vec<Json> = [
            r#"{"platform":"sysdig","tenant":"lab","action":"create","name":"a"}"#,
            r#"{"platform":"sysdig","tenant":"lab","action":"create","name":"b"}"#,
            r#"{"platform":"sysdig","tenant":"prod","action":"create","name":"c"}"#,
            r#"{"platform":"sysdig","tenant":"","action":"create","name":"d"}"#,
        ]
        .iter()
        .map(|row| Json::parse(row).unwrap())
        .collect();
        let rows: Vec<&Json> = rows.iter().collect();
        let title = |result: &str| {
            let result = Json::parse(result).unwrap();
            let mut lines = Vec::new();
            plan_platform("sysdig", &rows, (&result, &Names::new()), &mut lines);
            lines[1].0.as_plain()
        };
        let configured = title(r#"{"tenants":{"sysdig":{"lab":{},"prod":{},"dev":{}}}}"#);
        assert!(configured.starts_with("sysdig"), "{configured}");
        assert!(configured.ends_with(" 3 tenants"), "{configured}");
        let none = title(r#"{"tenants":{"sysdig":{}}}"#);
        assert!(none.ends_with(" 2 tenants"), "{none}");
        assert!(title("{}").ends_with(" 2 tenants"));
        let mut lines = Vec::new();
        let result = Json::parse("{}").unwrap();
        plan_platform("sysdig", &rows, (&result, &Names::new()), &mut lines);
        let headings: Vec<String> = lines
            .iter()
            .filter(|(_, indent)| *indent == Some(6))
            .map(|(line, _)| line.as_plain())
            .collect();
        assert_eq!(headings, ["  lab", "  prod", "  "]);
    }

    /// A `detail` or `advice` that is empty, or no text, prints no line.
    #[test]
    fn an_empty_or_non_text_detail_or_advice_is_no_line() {
        let mut dry = failed(String::new());
        dry.outcome
            .data
            .insert("detail".to_owned(), Json::str("why"));
        assert_eq!(dry.detail().as_deref(), Some("why"));
        dry.outcome.data.insert("detail".to_owned(), Json::str(""));
        dry.outcome.data.insert("advice".to_owned(), Json::Int(1));
        assert_eq!(dry.detail(), None);
        assert_eq!(dry.advice(), None);
    }

    /// A result with no `changes` plans no rule, so no promotion is said to
    /// be planned.
    #[test]
    fn a_result_without_changes_plans_no_uuid() {
        let result = Json::object([("message", Json::str("nothing"))]);
        assert_eq!(planned_uuids(&result), Vec::<String>::new());
    }

    /// A summary with no `disable` count is left as it is.
    #[test]
    fn a_plan_that_counts_no_disable_is_not_uncounted() {
        let message = "Plan: 1 to delete, 2 to disable";
        let mut dry = failed(String::new());
        dry.outcome.message = message.to_owned();
        uncount_disables(&mut dry, 1);
        assert_eq!(dry.outcome.summary.get("disable"), None);
        assert_eq!(dry.outcome.message, message);
    }

    /// The header names only what the plan holds: no scope without both
    /// counts as whole numbers, no strategy without a list of them.
    #[test]
    fn the_header_leaves_out_a_scope_and_strategies_it_cannot_read() {
        let result = Json::parse(r#"{"strategies":"RELEASE"}"#).unwrap();
        let mut summary = Object::new();
        summary.insert("platforms".to_owned(), Json::str("1"));
        summary.insert("tenants".to_owned(), Json::str("1"));
        assert_eq!(
            plan_header(&result, &summary).as_plain(),
            "Deploy plan · dry run, nothing is sent"
        );
        summary.insert("platforms".to_owned(), Json::Int(1));
        assert_eq!(
            plan_header(&result, &summary).as_plain(),
            "Deploy plan · dry run, nothing is sent"
        );
    }

    #[test]
    fn a_value_that_is_no_text_is_shown_as_its_document() {
        assert_eq!(json_text(Some(&Json::Int(5))), "5");
        assert_eq!(json_text(Some(&Json::Bool(true))), "true");
        assert_eq!(json_text(Some(&Json::Null)), "");
        assert_eq!(json_text(None), "");
    }

    /// Row 3c: a kept row reads `kept`, and says who takes it over.
    #[test]
    fn a_kept_row_says_it_is_left_to_the_production_run() {
        let cells = row_cells(
            r#"{"action":"delete","kept":true,"name":"Rule","status":"REMOVED"}"#,
            None,
        );
        assert_eq!(cells[0], format!("{} kept", glyphs::SKIP));
        assert_eq!(
            cells[3],
            "status REMOVED · bound in deployment state, left to the production run"
        );
        let bare = row_cells(r#"{"action":"delete","kept":true,"name":"Rule"}"#, None);
        assert_eq!(
            bare[3],
            "bound in deployment state, left to the production run"
        );
    }

    #[test]
    fn a_plan_with_an_empty_list_of_changes_draws_nothing() {
        let result = Json::parse(r#"{"changes":[]}"#).unwrap();
        assert!(plan_view(&result, &Object::new(), &Names::new()).is_empty());
    }

    /// What the plan's result holds in a shape the envelope does not expect:
    /// a warning that is no text is kept as its document, an `error` that is
    /// no text gives way to the message, and `diagnostics` that are no list
    /// frame nothing.
    #[test]
    fn a_result_of_another_shape_keeps_the_message_and_frames_nothing() {
        let mut payload = Object::new();
        for (key, value) in [
            ("status", Json::str("failed")),
            ("message", Json::str("the plan failed")),
            (
                "warnings",
                Json::Array(vec![Json::str("first"), Json::Int(2)]),
            ),
            ("error", Json::Int(7)),
            ("diagnostics", Json::str("none")),
        ] {
            payload.insert(key.to_owned(), value);
        }
        let outcome = dry_run::Outcome {
            payload,
            exit_code: 1,
            summary: None,
            outcome_kind: None,
            outcome_line: None,
            usage: None,
            refused: Vec::new(),
        };
        let dry = from_outcome(outcome, true);
        assert_eq!(dry.warnings, ["first", "2"]);
        assert_eq!(
            dry.outcome
                .failure
                .map(|failure| failure.message)
                .as_deref(),
            Some("the plan failed")
        );
        assert!(dry.diagnostics.is_empty(), "{:?}", dry.diagnostics);
    }

    #[test]
    fn a_warning_finding_is_framed_as_a_warning() {
        let framed = |severity: &str| {
            plan_diagnostic(&Json::object([
                ("severity", Json::str(severity)),
                ("message", Json::str("m")),
            ]))
            .severity
        };
        assert_eq!(framed("warning"), Severity::Warning);
        assert_eq!(framed("error"), Severity::Error);
    }
}

#[cfg(test)]
mod from_cli_tests {
    use clap::Parser as _;

    use super::Args;
    use crate::tree::{Cli, RootCommand};

    fn parse(words: &[&str]) -> Args {
        let words = std::iter::once("opentide").chain(words.iter().copied());
        match Cli::try_parse_from(words).map(|cli| cli.command) {
            Ok(Some(RootCommand::Deploy(deploy))) => Args::from(&deploy),
            other => panic!("not a deploy command: {other:?}"),
        }
    }

    #[test]
    fn the_options_are_read_as_typed() {
        let args = parse(&[
            "deploy",
            "--platform",
            "splunk",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--all",
            "--uuid",
            "u",
            "--file",
            "f.yml",
            "--wide",
        ]);
        assert_eq!(args.platform.as_deref(), Some("splunk"));
        assert_eq!(args.strategies, ["PREVIEW", "RELEASE"]);
        assert!(args.all && args.wide);
        assert_eq!(args.uuids, ["u"]);
        assert_eq!(args.files, ["f.yml"]);
    }

    #[test]
    fn keep_and_drop_deprecated_are_a_tri_state_the_last_one_typed_wins() {
        assert_eq!(parse(&["deploy"]).keep_deprecated, None);
        assert_eq!(
            parse(&["deploy", "--keep-deprecated"]).keep_deprecated,
            Some(true)
        );
        assert_eq!(
            parse(&["deploy", "--drop-deprecated"]).keep_deprecated,
            Some(false)
        );
        assert_eq!(
            parse(&["deploy", "--keep-deprecated", "--drop-deprecated"]).keep_deprecated,
            Some(false)
        );
        assert_eq!(
            parse(&["deploy", "--drop-deprecated", "--keep-deprecated"]).keep_deprecated,
            Some(true)
        );
        // #1967: every spelling the command line accepts, repeats included.
        for (typed, want) in crate::tree::toggle::spellings::SPELLINGS {
            let matches = crate::tree::toggle::spellings::matches::<crate::tree::KeepDeprecated>(
                &["deploy"],
                typed,
            );
            let Ok(Some(RootCommand::Deploy(deploy))) =
                <Cli as clap::FromArgMatches>::from_arg_matches(&matches).map(|cli| cli.command)
            else {
                panic!("not a deploy command: {typed:?}");
            };
            assert_eq!(Args::from(&deploy).keep_deprecated, want, "{typed:?}");
        }
    }
}
