//! Verus: out of scope (rule 4): a command's I/O, over the workspace's files, git and the network.
//!
//! `opentide deploy retire-staging` (deployment-state, "Closed without
//! merging"): deletes the staging copies of changes that closed without
//! merging, and every `displaced` and `duplicates` id, on the staging
//! tenants, then writes each inflight id record as the deletes leave it.
//! An id that another workspace of the repository binds, or derives and may
//! deploy, on the same backend is bound elsewhere too (#6097), and so is a
//! name-keyed object its state file names there (#6106).
//!
//! What to retire is [`retire::plan`]'s; this reads the facts it asks for,
//! sends the deletes in its order and writes what [`retire::settle`] leaves.
//!
//! Every fact is read from the checkout, which must be the fetched
//! default-branch tip ([`opentide_compile::git::head_is_default_tip`]),
//! never a pull request's merge ref: its shards, inflight records, rules and
//! configuration. A tenant is opened, and begun once ([`Deployer::begin`]),
//! only when the plan deletes on it. A platform whose connector cannot make
//! the ownership check ([`Deployer::retires_staged`]) is never opened: its
//! entries are kept and logged as left (deployment-state 1.27).
//!
//! Records are planned one after another, in name order, against an index
//! of every shard's and record's ids that each settled record updates: an id
//! one record forgot is no longer counted as another's, so two records that
//! name one id do not both leave it for the other.

use std::cell::OnceCell;
use std::collections::{BTreeSet, HashMap};
use std::path::Path;

use opentide_compile::Rule;
use opentide_compile::backend::Peer;
use opentide_compile::config::Tenant as TenantTable;
use opentide_compile::generate::inflight::object_version;
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::{Deployer, Retired, StagedDelete, TenantContext};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::{Environment, HttpClient, Registry, Tenant};
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::OsFs;
use opentide_workspace::Workspace;
use opentide_workspace::state::fold::{ChangeStates, Merged};
use opentide_workspace::state::inflight::{Change, DeploymentRecord, Forge, record_dir};
use opentide_workspace::state::retire::{
    self, Action, Answer, Facts, Held, Left, Outcome, TipCopy,
};
use opentide_workspace::state::shard::{Shard, canonical, state_dir};
use serde_json::Value;
use tokio_util::sync::CancellationToken;

use super::deploy_retire::others::{self, Other};
use super::result::{ExitCode, Status};
mod named;

use super::{Report, counted};
use crate::env::Env;
use crate::envelope::Failure;
use crate::json::{Json, Object};

/// The command's name in its `--json` document.
pub const COMMAND: &str = "deploy retire-staging";

/// The checkout is not the fetched default-branch tip: nothing is read or
/// deleted.
pub const TIP_UNREAD: &str = "staging_tip_unread";

/// `--closed-unmerged` was given, and neither `--forge` nor the CI names the
/// forge its numbers belong to.
pub const FORGE_UNKNOWN: &str = "change_forge_unknown";

/// `--closed-unmerged` named a pull request the CI's event says merged:
/// nothing is read or deleted, since its copies may be production's before
/// the fold reaches the tip.
pub const CHANGE_MERGED: &str = "change_merged";

/// `--closed-unmerged` named a change `--change-states` says is still open:
/// nothing is read or deleted.
pub const CHANGE_OPEN: &str = "change_open";

/// A copy that could not be deleted (or a record that could not be read or
/// written): its entry is kept for the next run.
pub const RETIRE_FAILED: &str = "staging_retire_failed";

/// A copy deleted, or left on its tenant, and its entry handled.
pub const RETIRED: &str = "staging_retired";

/// Why a copy is left when its platform cannot check it (deployment-state
/// 1.27).
const UNAVAILABLE: &str = "ownership check not available";

/// The command's options.
#[derive(Debug, Default)]
pub struct Args {
    /// `--closed-unmerged`: the numbers of changes that closed without
    /// merging.
    pub closed_unmerged: Vec<u64>,
    /// `--forge`: the forge those numbers belong to, else the CI's.
    pub forge: Option<String>,
    /// `--change-states`: the forge's answers, as `opentide deploy` reads
    /// them; only `closed` closes a change.
    pub change_states: Option<String>,
}

/// What the command runs with.
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The process's environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// `--proxy`.
    pub proxy: Option<&'a str>,
    /// Whether Ctrl-C was pressed: no delete is sent after it.
    pub interrupted: &'a (dyn Fn() -> bool + Sync),
    /// The platforms' connectors.
    pub registry: &'a Registry,
    /// Now: a change the forge did not answer, whose newest run is older
    /// than `inflight_max_age`, counts as closed.
    pub now: jiff::Timestamp,
}

/// One retirement's result, as the document and the log name it.
struct Entry {
    platform: String,
    tenant: String,
    /// The vendor id (a derived platform's address); a Splunk macro's
    /// identity, which is its only id.
    id: String,
    /// The rule's uuid; `None` for a name-keyed entry, which has none.
    object_uuid: Option<String>,
    /// A name-keyed entry's key: `{kind, name, append}` or
    /// `{app, name, arity}`.
    key: Option<Json>,
    held: &'static str,
    changes: Vec<u64>,
    /// `deleted`, `left` or `failed`.
    outcome: &'static str,
    /// Why it was left, or why it failed.
    reason: Option<String>,
}

impl Entry {
    /// What came of *retirement* of the rule *uuid*.
    fn new(
        retirement: &retire::Retirement,
        uuid: &str,
        outcome: Outcome,
        reason: Option<String>,
    ) -> Self {
        Self {
            platform: retirement.platform.clone(),
            tenant: retirement.tenant.clone(),
            id: retirement.id.clone(),
            object_uuid: Some(uuid.to_owned()),
            key: None,
            held: held_name(retirement.held),
            changes: retirement
                .closed
                .iter()
                .map(|change| change.number)
                .collect(),
            outcome: outcome_name(outcome),
            reason,
        }
    }

    fn json(&self) -> Json {
        let mut members = Object::from([
            ("platform".to_owned(), Json::str(&self.platform)),
            ("tenant".to_owned(), Json::str(&self.tenant)),
            ("id".to_owned(), Json::str(&self.id)),
            ("held".to_owned(), Json::str(self.held)),
            (
                "changes".to_owned(),
                Json::Array(
                    self.changes
                        .iter()
                        .map(|number| Json::Int(i64::try_from(*number).unwrap_or(i64::MAX)))
                        .collect(),
                ),
            ),
            ("outcome".to_owned(), Json::str(self.outcome)),
        ]);
        if let Some(uuid) = &self.object_uuid {
            members.insert("object_uuid".to_owned(), Json::str(uuid));
        }
        if let Some(key) = &self.key {
            members.insert("key".to_owned(), key.clone());
        }
        if let Some(reason) = &self.reason {
            let key = if self.outcome == "failed" {
                "message"
            } else {
                "reason"
            };
            members.insert(key.to_owned(), Json::str(reason));
        }
        Json::Object(members)
    }

    fn log(&self) {
        let reason = self.reason.as_deref().unwrap_or_default();
        let changes = self
            .changes
            .iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let changes = changes.as_str();
        let object_uuid = self.object_uuid.as_deref().unwrap_or_default();
        if self.outcome == "failed" {
            tracing::error!(
                code = RETIRE_FAILED,
                platform = self.platform,
                tenant = self.tenant,
                id = self.id,
                object_uuid,
                held = self.held,
                change = changes,
                cause = reason,
                "{RETIRE_FAILED}"
            );
        } else {
            tracing::info!(
                platform = self.platform,
                tenant = self.tenant,
                id = self.id,
                object_uuid,
                held = self.held,
                change = changes,
                outcome = self.outcome,
                reason,
                "{RETIRED}"
            );
        }
    }
}

/// A record that could not be read, planned or written: kept as it is.
struct Unread {
    path: String,
    message: String,
}

/// What the run did.
#[derive(Default)]
struct Ran {
    entries: Vec<Entry>,
    unread: Vec<Unread>,
    written: Vec<String>,
    removed: Vec<String>,
}

fn held_name(held: Held) -> &'static str {
    match held {
        Held::Binding => "binding",
        Held::Displaced => "displaced",
        Held::Duplicate => "duplicates",
        Held::Replaced => "replaced",
    }
}

fn outcome_name(outcome: Outcome) -> &'static str {
    match outcome {
        Outcome::Deleted => "deleted",
        Outcome::Left | Outcome::Unavailable => "left",
        Outcome::Failed => "failed",
    }
}

/// Whether production deploys the rule of *shard* on *tenant* under an id
/// that is not the copy asked about: the shard binds one there, and the
/// ownership check, asked first, leaves a copy of that id. Production's rule
/// was then deleted by hand, and a pull request's run created the copy
/// (deployment-state 1.48, #4678). Never of a Sysdig rule, which is told by
/// its name.
fn deploys_another(shard: &Shard, platform: &str, tenant: &str) -> bool {
    platform != opentide_workspace::state::sysdig::PLATFORM && shard.get(platform, tenant).is_some()
}

fn left_reason(left: Left) -> &'static str {
    match left {
        Left::OwnedElsewhere => "bound elsewhere",
        Left::Production => "deployed by the default branch",
        Left::Unfinished => {
            "kept for a later run: production has not finished replacing this rule on the tenant"
        }
    }
}

/// Runs the command.
pub fn report(args: &Args, cx: &Context<'_>) -> Report {
    match run(args, cx) {
        Ok(ran) => ran.report(),
        Err((code, message)) => refused(code, &message),
    }
}

/// A run that stopped before it read any record: nothing was deleted.
fn refused(code: &str, message: &str) -> Report {
    let mut report = Report::completed(COMMAND, []);
    report.outcome.status = Status::Failed;
    message.clone_into(&mut report.outcome.message);
    report.outcome.exit_code = ExitCode::Failure;
    report.outcome.failure = Some(Failure::new(code, message.to_owned()));
    report
}

impl Ran {
    fn report(self) -> Report {
        let list = |outcome: &str| {
            Json::Array(
                self.entries
                    .iter()
                    .filter(|entry| (entry.outcome == "failed") == (outcome == "failed"))
                    .map(Entry::json)
                    .collect(),
            )
        };
        let paths = |paths: &[String]| Json::Array(paths.iter().map(Json::str).collect());
        let mut report = Report::completed(
            COMMAND,
            [
                (RETIRED.to_owned(), list("retired")),
                (RETIRE_FAILED.to_owned(), list("failed")),
                (
                    "records_unread".to_owned(),
                    Json::Array(
                        self.unread
                            .iter()
                            .map(|unread| {
                                Json::Object(Object::from([
                                    ("path".to_owned(), Json::str(&unread.path)),
                                    ("message".to_owned(), Json::str(&unread.message)),
                                ]))
                            })
                            .collect(),
                    ),
                ),
                ("written".to_owned(), paths(&self.written)),
                ("removed".to_owned(), paths(&self.removed)),
            ],
        );
        let count = |outcome: &str| self.entries.iter().filter(|e| e.outcome == outcome).count();
        let (deleted, left, failed) = (count("deleted"), count("left"), count("failed"));
        let int = |count: usize| Json::Int(i64::try_from(count).unwrap_or(i64::MAX));
        report.outcome.summary = Object::from([
            ("deleted".to_owned(), int(deleted)),
            ("left".to_owned(), int(left)),
            ("failed".to_owned(), int(failed)),
            ("records_unread".to_owned(), int(self.unread.len())),
        ]);
        let message =
            format!("Retired staging copies · {deleted} deleted, {left} left, {failed} failed");
        if failed > 0 || !self.unread.is_empty() {
            report.outcome.status = Status::Failed;
            report.outcome.exit_code = ExitCode::Failure;
            let why = if self.unread.is_empty() {
                format!("{failed} staging copies could not be deleted; kept for the next run")
            } else {
                format!(
                    "{} could not be read or written; kept as they are",
                    counted(self.unread.len(), "record")
                )
            };
            report.outcome.failure = Some(Failure::new(RETIRE_FAILED, why));
        }
        report.outcome.message = message;
        report
    }
}

/// The forge `--closed-unmerged` numbers belong to: `--forge`, else the
/// CI's (GitHub's on an Azure pipeline that builds a GitHub repository). In
/// GitHub Actions, a number whose `closed` event says it merged is
/// refused: the fold may not have reached the tip yet, and its copies are
/// then production's.
fn forge_of(args: &Args, env: &Env) -> Result<Option<Forge>, (&'static str, String)> {
    let lookup = |name: &str| env.get(name).map(str::to_owned);
    let forge = match &args.forge {
        Some(name) => Some(Forge::parse(name).ok_or_else(|| {
            (
                FORGE_UNKNOWN,
                format!("--forge {name}: not github, gitlab or azure"),
            )
        })?),
        None => opentide_compile::generate::inflight::forge(&lookup),
    };
    if forge.is_none() && !args.closed_unmerged.is_empty() {
        return Err((
            FORGE_UNKNOWN,
            "--closed-unmerged needs --forge outside CI: the forge its numbers belong to"
                .to_owned(),
        ));
    }
    let merged = args.closed_unmerged.iter().find(|number| {
        forge == Some(Forge::GitHub)
            && opentide_compile::git::github_pull_request_merged(&lookup, **number)
    });
    if let Some(number) = merged {
        return Err((
            CHANGE_MERGED,
            format!(
                "pull request {number} merged, by its event: it did not close without merging, \
                 and nothing is retired for it"
            ),
        ));
    }
    Ok(forge)
}

/// Refuses a `--closed-unmerged` number the forge's answers
/// (`--change-states`) say merged or is still open: the flag never
/// overrides the forge.
fn forge_agrees(
    args: &Args,
    forge: Option<Forge>,
    states: &ChangeStates,
) -> Result<(), (&'static str, String)> {
    let Some(forge) = forge else {
        return Ok(());
    };
    for number in &args.closed_unmerged {
        let change = Change {
            forge,
            number: *number,
            url: String::new(),
            version: None,
            recorded_at: String::new(),
            merged: false,
        };
        match states.ask(&change) {
            Merged::MergedIntoDefault => {
                return Err((
                    CHANGE_MERGED,
                    format!(
                        "change {number} merged, by --change-states: it did not close without \
                         merging, and nothing is retired for it"
                    ),
                ));
            }
            Merged::Open => {
                return Err((
                    CHANGE_OPEN,
                    format!(
                        "change {number} is open, by --change-states: it did not close, and \
                         nothing is retired for it"
                    ),
                ));
            }
            Merged::Closed | Merged::Unknown => {}
        }
    }
    Ok(())
}

/// Whether *change* closed without merging: named with `--closed-unmerged`,
/// reported so by the forge (`--change-states`), or, when the forge did not
/// answer for it, gone stale: its newest run (*newest*) is older than
/// *stale_before*, and the tip does not hold its rule at its version
/// (*tip_version*), which would make it merged.
fn closed(
    change: &Change,
    flagged: (Option<Forge>, &[u64]),
    states: &ChangeStates,
    stale: (&HashMap<(Forge, u64), jiff::Timestamp>, jiff::Timestamp),
    tip_version: Option<u64>,
) -> bool {
    let (forge, numbers) = flagged;
    let (newest, stale_before) = stale;
    match states.ask(change) {
        Merged::Closed => true,
        Merged::MergedIntoDefault | Merged::Open => false,
        Merged::Unknown => {
            (forge == Some(change.forge) && numbers.contains(&change.number))
                || (newest
                    .get(&(change.forge, change.number))
                    .is_some_and(|newest| *newest < stale_before)
                    && tip_version
                        .zip(change.version)
                        .is_none_or(|(tip, version)| tip < version))
        }
    }
}

/// The instant before which a change's newest run is stale: *days*
/// (`inflight_max_age`) before *now*. An age too large to subtract, as
/// "never stale" is written, is the earliest instant: nothing is older.
fn stale_before(now: jiff::Timestamp, days: u64) -> jiff::Timestamp {
    let seconds = i64::try_from(days.saturating_mul(86_400)).unwrap_or(i64::MAX);
    now.checked_sub(jiff::SignedDuration::from_secs(seconds))
        .unwrap_or(jiff::Timestamp::MIN)
}

/// The newest `recorded_at` of every change any of *records* lists; a time
/// that does not read counts as now, so it never goes stale.
fn newest_runs<'c>(
    changes: impl IntoIterator<Item = &'c Change>,
    now: jiff::Timestamp,
) -> HashMap<(Forge, u64), jiff::Timestamp> {
    let mut newest: HashMap<(Forge, u64), jiff::Timestamp> = HashMap::new();
    for change in changes {
        let at = change.recorded_at.parse().unwrap_or(now);
        newest
            .entry((change.forge, change.number))
            .and_modify(|seen| *seen = (*seen).max(at))
            .or_insert(at);
    }
    newest
}

/// Who binds an id: a shard, or a record, by its rule's UUID.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Owner {
    Shard(String),
    Record(String),
}

/// Every id each shard and record binds on each platform and tenant, or why
/// one of them could not be read (every answer is then an error: an id is
/// never read as nobody's).
struct Owners {
    ids: HashMap<(String, String, String), BTreeSet<Owner>>,
    unread: Option<String>,
}

impl Owners {
    fn add(&mut self, platform: &str, tenant: &str, id: &str, owner: &Owner) {
        if id.is_empty() {
            return;
        }
        self.ids
            .entry((platform.to_owned(), tenant.to_owned(), id.to_owned()))
            .or_default()
            .insert(owner.clone());
    }

    fn add_shard(&mut self, shard: &Shard) {
        let owner = Owner::Shard(shard.object_uuid.clone());
        for (platform, tenants) in &shard.platforms {
            for (tenant, id) in tenants {
                self.add(platform, tenant, id, &owner);
            }
        }
        // A shard's Sysdig binding, and the rule it replaces, which the
        // production run retires.
        for (tenant, binding) in &shard.sysdig {
            for key in ["id", "replaces"] {
                if let Some(id) = binding.get(key).and_then(Value::as_str) {
                    self.add(
                        opentide_workspace::state::sysdig::PLATFORM,
                        tenant,
                        id,
                        &owner,
                    );
                }
            }
        }
    }

    fn add_record(&mut self, record: &DeploymentRecord) {
        let owner = Owner::Record(record.object_uuid.clone());
        for (platform, tenants) in &record.platforms {
            for (tenant, id) in tenants {
                self.add(platform, tenant, id, &owner);
            }
        }
        for held in [&record.displaced, &record.duplicates] {
            for (platform, tenants) in held {
                for (tenant, list) in tenants {
                    for binding in list {
                        let id = binding
                            .as_str()
                            .or_else(|| binding.get("id").and_then(Value::as_str))
                            .unwrap_or_default();
                        self.add(platform, tenant, id, &owner);
                    }
                }
            }
        }
    }

    /// The record of *uuid* now holds *record*: its ids are counted again.
    fn replace_record(&mut self, uuid: &str, record: &DeploymentRecord) {
        let owner = Owner::Record(uuid.to_owned());
        for owners in self.ids.values_mut() {
            owners.remove(&owner);
        }
        self.add_record(record);
    }

    /// Whether anything but the record of *uuid* binds the id.
    fn elsewhere(&self, uuid: &str, platform: &str, tenant: &str, id: &str) -> Answer {
        if let Some(why) = &self.unread {
            return Err(why.clone());
        }
        let own = Owner::Record(uuid.to_owned());
        Ok(self
            .ids
            .get(&(platform.to_owned(), tenant.to_owned(), id.to_owned()))
            .is_some_and(|owners| owners.iter().any(|owner| *owner != own)))
    }
}

/// Another workspace of the repository, with the ids its deployment state and
/// inflight id records bind.
struct Neighbour {
    other: Other,
    owners: Owners,
}

/// The folders the run reads its facts from, relative to the workspace: a
/// change there that is not committed would stand in for the tip.
const STATES: &str = ".opentide/states";
const CONFIGURATIONS: &str = ".opentide/configurations";
/// The records the run itself writes: not a fact it reads from the tip.
const INFLIGHT: &str = ".opentide/inflight";

/// The record files of the workspace at *root*, in name order.
fn record_paths(root: &Path) -> Result<Vec<std::path::PathBuf>, String> {
    let dir = record_dir(root);
    let entries = match opentide_workspace::fs::list(&dir) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(error) => return Err(format!("{} could not be read ({error})", dir.display())),
    };
    let mut paths: Vec<_> = entries
        .into_iter()
        .map(opentide_workspace::fs::Listed::into_path)
        .filter(|path| {
            path.is_file()
                && path
                    .extension()
                    .and_then(|extension| extension.to_str())
                    .is_some_and(|extension| extension.eq_ignore_ascii_case("json"))
        })
        .collect();
    paths.sort();
    Ok(paths)
}

/// The workspace's path for *path*, relative to *root*, with `/`.
fn relative(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

/// The run: refused (a code and why) before any record is read, or what it
/// did.
fn run(args: &Args, cx: &Context<'_>) -> Result<Ran, (&'static str, String)> {
    let forge = forge_of(args, cx.env)?;
    let states = super::deploy_send::change_states(args.change_states.as_deref(), cx.cwd)
        .map_err(|message| ("change_states_invalid", message))?;
    forge_agrees(args, forge, &states)?;
    let (_, options) = super::placement(cx.repo, cx.env, cx.cwd);
    let workspace = super::open_coded(COMMAND, options)?;
    let root = workspace.root().to_path_buf();
    let lookup = |name: &str| cx.env.get(name).map(str::to_owned);
    let (_, rules_folder) = opentide_compile::dry_run::rules_folder(&workspace);
    opentide_compile::git::head_is_default_tip(&root, &lookup)
        .and_then(|()| {
            if Path::new(&rules_folder).is_absolute() {
                return Err(format!(
                    "the rules folder {rules_folder} is outside the workspace"
                ));
            }
            opentide_compile::git::tree_matches_head(
                &root,
                &lookup,
                &[STATES, CONFIGURATIONS, &rules_folder],
                &[INFLIGHT],
            )
        })
        .map_err(|why| {
            (
                TIP_UNREAD,
                format!("The default-branch tip cannot be read: {why}"),
            )
        })?;
    let owned = opentide_compile::Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .map_err(|error| (error.code(), error.to_string()))?;
    let paths = record_paths(&root).map_err(|message| (super::COMMAND_FAILED, message))?;
    let (mut owners, records, mut unread) = read_all(&root, &paths);
    let named = named::read(&root, &mut unread);
    let tips = named::tips(&workspace, &owned, cx.env, &named);
    let policy = opentide_connectors::drift::policy::Policy::load(
        workspace.fs().as_ref(),
        &workspace.configuration().folders,
        &crate::plugins::plugin_ids(),
    )
    .map_err(|invalid| {
        (
            opentide_connectors::drift::policy::CODE,
            format!("The drift policy is invalid: {invalid}"),
        )
    })?;
    let retiring = Retiring {
        compile: owned.context(workspace.index()),
        rules: rules_of(&workspace),
        root: &root,
        forge,
        numbers: &args.closed_unmerged,
        states: &states,
        newest: newest_runs(
            records
                .iter()
                .flat_map(|record| record.changes.values())
                .flat_map(|tenants| tenants.values().flatten())
                .chain(named.changes()),
            cx.now,
        ),
        // A change named on the command line is the event run's: no other
        // change goes stale in it (staleness stands in for the forge on the
        // schedule). An unread record already stops every delete, and may
        // hold a newer run of a change: while one is, nothing is stale, so
        // no change list is edited on staleness's strength either.
        stale_before: if args.closed_unmerged.is_empty() && unread.is_empty() {
            stale_before(cx.now, policy.inflight_max_age())
        } else {
            jiff::Timestamp::MIN
        },
        derived: OnceCell::new(),
        neighbours: OnceCell::new(),
        workspace: &workspace,
        env: cx.env,
        cwd: cx.cwd,
    };
    let mut tenants = Tenants {
        cx,
        environment: Environment::from_pairs(cx.env.iter()),
        cancel: CancellationToken::new(),
        opened: HashMap::new(),
    };
    let mut ran = Ran {
        unread,
        ..Ran::default()
    };
    for record in records {
        retiring.record(&record, &mut owners, &mut tenants, &mut ran);
    }
    // After the rules: a macro their staging copies called is free then.
    retiring.named(named, &tips, &mut tenants, &mut ran);
    Ok(ran)
}

/// Every shard's and record's ids, the records that could be read, and
/// those that could not. A shard or record that cannot be read makes every
/// ownership answer an error: its ids are unknown, and no other record's
/// copy is deleted on the strength of it.
fn read_all(
    root: &Path,
    paths: &[std::path::PathBuf],
) -> (Owners, Vec<DeploymentRecord>, Vec<Unread>) {
    let mut owners = Owners {
        ids: HashMap::new(),
        unread: None,
    };
    let uuids = shard_uuids(root).unwrap_or_else(|why| {
        owners.unread.get_or_insert(why);
        Vec::new()
    });
    for uuid in uuids {
        match Shard::load(&OsFs, root, &uuid) {
            Ok(shard) => owners.add_shard(&shard),
            Err(error) => {
                owners.unread.get_or_insert(error.to_string());
            }
        }
    }
    let mut records = Vec::new();
    let mut unread = Vec::new();
    for path in paths {
        match DeploymentRecord::from_file(&OsFs, path, None) {
            Ok(record) => {
                owners.add_record(&record);
                records.push(record);
            }
            Err(error) => {
                owners.unread.get_or_insert(error.to_string());
                unread.push(Unread {
                    path: relative(root, path),
                    message: error.to_string(),
                });
            }
        }
    }
    (owners, records, unread)
}

/// The rules whose shards the workspace at *root* holds, by canonical UUID,
/// sorted; a missing folder holds none.
///
/// # Errors
///
/// The folder cannot be listed: a shard left out would bind nothing.
fn shard_uuids(root: &Path) -> Result<Vec<String>, String> {
    let dir = state_dir(root);
    let entries = match opentide_workspace::fs::list(&dir) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(error) => return Err(format!("{} could not be read ({error})", dir.display())),
    };
    let mut uuids = Vec::new();
    for entry in entries {
        let name = entry.file_name().to_string_lossy().into_owned();
        let Some(stem) = name.len().checked_sub(".json".len()).and_then(|cut| {
            name.get(cut..)
                .filter(|ext| ext.eq_ignore_ascii_case(".json"))
                .and_then(|_| name.get(..cut))
        }) else {
            continue;
        };
        if let Some(uuid) = canonical(stem) {
            uuids.push(uuid);
        }
    }
    uuids.sort();
    uuids.dedup();
    Ok(uuids)
}

/// What every record's plan is read against.
struct Retiring<'r> {
    compile: opentide_compile::Context<'r>,
    /// The tip's rules, or why one of them cannot be read.
    rules: Result<Vec<Rule>, String>,
    root: &'r Path,
    forge: Option<Forge>,
    numbers: &'r [u64],
    states: &'r ChangeStates,
    /// The newest run of every change the records list.
    newest: HashMap<(Forge, u64), jiff::Timestamp>,
    /// A change the forge did not answer whose newest run is before this is
    /// stale: closed (`inflight_max_age`).
    stale_before: jiff::Timestamp,
    /// What the tip derives on each tenant, read once, when first asked.
    derived: OnceCell<Result<super::deploy_send::Deployed, String>>,
    /// The run's workspace, whose repository may hold others.
    workspace: &'r Workspace,
    /// [`Retiring::neighbours`].
    neighbours: OnceCell<Result<Vec<Neighbour>, String>>,
    /// The run's variables, which resolve a tenant's setup.
    env: &'r Env,
    cwd: &'r Path,
}

impl Retiring<'_> {
    /// The tip's version of the rule *uuid*: a stale change it holds is
    /// merged, not closed.
    fn tip_version(&self, uuid: &str) -> Option<u64> {
        self.compile
            .index
            .get("rule", uuid)
            .and_then(|object| object.root())
            .map(object_version)
            .and_then(|version| u64::try_from(version).ok())
            .filter(|version| *version >= 1)
    }

    /// Whether the tip routes the rule *uuid* to *(platform, tenant)* in a
    /// run of *strategy* ([`routed`](super::deploy_send::routed)), a
    /// `RELEASE` one under the status `[promotion]` gives the rule too: the
    /// write-back that carries it carries the shard, and either may be
    /// missing. A tip whose rules do not all read cannot tell.
    fn routes(&self, uuid: &str, at: (&str, &str), strategy: StatusStrategy) -> Answer {
        let rules = self.rules.as_ref().map_err(Clone::clone)?;
        super::deploy_send::routed(&self.compile, rules, uuid, at, &[strategy], &|_| Ok(true))
    }

    /// Whether *retirement*, a copy of the rule *uuid*, is a HarfangLab value
    /// that is the rule's UUID on a tenant that accepts `RELEASE`, where the
    /// tip deploys the rule as a YARA file (harfanglab-1.0 1.28): a file the
    /// listing finds with the rule's marker is then production's. A tip that
    /// cannot be read counts as not deploying it, so such a file keeps the
    /// entry rather than be forgotten.
    fn production_yara(&self, shard: &Shard, retirement: &retire::Retirement, uuid: &str) -> bool {
        let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
        let deploys = |name: &str| self.routes_yara(uuid, (platform, name)).unwrap_or(false);
        // A `RELEASE` run reaches only a tenant that accepts `RELEASE`.
        platform == PlatformId::Harfanglab.as_str()
            && retirement.id == uuid
            && (deploys(tenant)
                || self
                    .guarding(shard, platform, tenant)
                    .iter()
                    .any(|peer| deploys(&peer.tenant)))
    }

    /// The YARA files *record* and *shard* name by their own ids where a
    /// HarfangLab *retirement* that is the rule's UUID is deleted: on its
    /// tenant, and on the tenants of the same backend. None on another
    /// platform, or for a file's own id.
    fn named_files(
        &self,
        record: &DeploymentRecord,
        shard: &Shard,
        retirement: &retire::Retirement,
    ) -> Vec<String> {
        let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
        let uuid = record.object_uuid.as_str();
        if platform != PlatformId::Harfanglab.as_str() || retirement.id != uuid {
            return Vec::new();
        }
        let peers = self.guarding(shard, platform, tenant);
        let names = std::iter::once(tenant).chain(peers.iter().map(|peer| peer.tenant.as_str()));
        names
            .flat_map(|name| {
                let listed = [&record.duplicates, &record.displaced].into_iter();
                let listed = listed
                    .filter_map(|held| held.get(platform)?.get(name))
                    .flatten()
                    .filter_map(serde_json::Value::as_str);
                let bound = [record.get(platform, name), shard.get(platform, name)];
                listed.chain(bound.into_iter().flatten())
            })
            .filter(|id| *id != uuid)
            .map(str::to_owned)
            .collect()
    }

    /// Whether the tip deploys *copy* of the rule *uuid* to the tenant. But
    /// for a Sysdig rule told by its name, that is asked while no shard binds
    /// the rule there: a status that disables it then deploys nothing, since
    /// that run never creates a rule, so a copy is not production's (#4773).
    fn deploys(&self, uuid: &str, at: (&str, &str), copy: TipCopy<'_>) -> Answer {
        let runs = |sent: &Rule| -> Answer {
            let status = (sent.block(at.0))
                .and_then(opentide_compile::deploy::status)
                .unwrap_or_default();
            let strategy = self.compile.statuses.strategy(&status);
            strategy
                .map(|strategy| strategy != StatusStrategy::Disablement)
                .map_err(|_| format!("the {} status {status:?} maps to no strategy", at.0))
        };
        match copy {
            TipCopy::Any => self.routes_as(uuid, at, runs),
            TipCopy::YaraFile => self.routes_as(uuid, at, |sent| {
                let kind = opentide_compile::harfanglab::Kind::of(sent);
                Ok(kind == Some(opentide_compile::harfanglab::Kind::Yara) && runs(sent)?)
            }),
            TipCopy::SysdigRule { name, tuning } => self.routes_named(uuid, at, (name, tuning)),
        }
    }

    /// Whether the tip deploys the rule *uuid* to the HarfangLab tenant as a
    /// YARA file: [`routes`](Self::routes) in a `RELEASE` run, over the rules
    /// whose block is a `yara` one as that tenant is sent it, its
    /// `[[modifiers]]` applied.
    fn routes_yara(&self, uuid: &str, at: (&str, &str)) -> Answer {
        self.routes_as(uuid, at, |sent| {
            Ok(opentide_compile::harfanglab::Kind::of(sent)
                == Some(opentide_compile::harfanglab::Kind::Yara))
        })
    }

    /// Whether the tip deploys the rule *uuid* to the Sysdig tenant under
    /// *name*, as a tuning of it when *tuning*. One to delete is not: its run
    /// deletes the rule the shard binds. Nor is a disabled tuning, which its
    /// run removes. One whose status maps to no strategy
    /// cannot be told, whatever its name.
    fn routes_named(&self, uuid: &str, at: (&str, &str), (name, tuning): (&str, bool)) -> Answer {
        self.routes_as(uuid, at, |sent| {
            let status = sent
                .block(at.0)
                .and_then(opentide_compile::deploy::status)
                .unwrap_or_default();
            let strategy = self.compile.statuses.strategy(&status);
            let strategy = strategy
                .map_err(|_| format!("the {} status {status:?} maps to no strategy", at.0))?;
            if strategy == StatusStrategy::Deletion
                || tuning && strategy == StatusStrategy::Disablement
            {
                return Ok(false);
            }
            opentide_compile::sysdig::deployed_name(sent)
                .map(|(held, tunes)| held == name && tunes == tuning)
                .map_err(|error| error.to_string())
        })
    }

    /// Whether the tip deploys the rule *uuid* to the tenant in a `RELEASE`
    /// run, its block *is* the one asked for as that tenant is sent it, its
    /// `[[modifiers]]` applied.
    fn routes_as(
        &self,
        uuid: &str,
        (platform, tenant): (&str, &str),
        is: impl Fn(&Rule) -> Answer,
    ) -> Answer {
        let rules = self.rules.as_ref().map_err(Clone::clone)?;
        let key = PlatformKey::new(platform);
        let modifiers = opentide_compile::modifiers::of_platform(self.compile.config, &key);
        super::deploy_send::routed(
            &self.compile,
            rules,
            uuid,
            (platform, tenant),
            &[StatusStrategy::Release],
            &|rule| {
                let sent =
                    opentide_compile::modifiers::rule_for_tenant(modifiers, &key, rule, tenant)
                        .map_err(|error| error.to_string())?;
                Ok(sent.block(platform).is_some() && is(&sent)?)
            },
        )
    }

    /// Whether *change* closed without merging ([`closed`]); a tip whose
    /// rules do not all read decides no change stale.
    fn closed(&self, change: &Change, tip_version: Option<u64>) -> bool {
        let stale_before = if self.rules.is_ok() {
            self.stale_before
        } else {
            jiff::Timestamp::MIN
        };
        closed(
            change,
            (self.forge, self.numbers),
            self.states,
            (&self.newest, stale_before),
            tip_version,
        )
    }

    /// What to do with each id of *record* no change holds, and the shard it
    /// was read against ([`Self::reached`]).
    ///
    /// # Errors
    ///
    /// The shard or the tip does not read.
    fn plan(
        &self,
        record: &DeploymentRecord,
        owners: &Owners,
    ) -> Result<(retire::Plan, Shard), opentide_workspace::state::shard::StateError> {
        let uuid = record.object_uuid.as_str();
        let own = Shard::load(&OsFs, self.root, uuid)?;
        let shard = &self.reached(&own, record);
        let tip_version = self.tip_version(uuid);
        let is_closed = |change: &Change| self.closed(change, tip_version);
        let targets = |platform: &str, tenant: &str| {
            self.routes(uuid, (platform, tenant), StatusStrategy::Preview)
        };
        // A tenant the configuration no longer has takes no delete: its
        // binding is kept, not a failure of every run.
        let has = |platform: &str, tenant: &str| -> Answer {
            let tables =
                opentide_compile::plan::tenants(self.compile.config, &PlatformKey::new(platform));
            if tables.iter().all(|table| table.name != tenant) {
                return Ok(true);
            }
            let rules = self.rules.as_ref().map_err(Clone::clone)?;
            Ok(super::deploy_send::selects(
                &self.compile,
                rules,
                uuid,
                (platform, tenant),
            ))
        };
        // A tenant's own prune asks about that tenant; the guard asks
        // about every tenant of its backend.
        let release_tenant =
            |platform: &str, tenant: &str| -> Answer { Ok(self.accepts_release(platform, tenant)) };
        let release_in_org = |platform: &str, tenant: &str| -> Answer {
            Ok(self.accepts_release(platform, tenant)
                || !self.guarding(shard, platform, tenant).is_empty())
        };
        let deploys = |platform: &str, tenant: &str, copy: TipCopy<'_>| -> Answer {
            let peers = self.guarding(shard, platform, tenant);
            let names = std::iter::once(tenant).chain(peers.iter().map(|peer| &*peer.tenant));
            for name in names {
                if !deploys_another(shard, platform, name)
                    && self.deploys(uuid, (platform, name), copy)?
                {
                    return Ok(true);
                }
            }
            Ok(false)
        };
        let derives = |platform: &str, tenant: &str, address: &str| -> Answer {
            for name in self.on_backend(platform, tenant) {
                if self.derives(platform, &name, address)? {
                    return Ok(true);
                }
            }
            Ok(false)
        };
        let elsewhere = |platform: &str, tenant: &str, id: &str| -> Answer {
            for name in self.on_backend(platform, tenant) {
                if owners.elsewhere(uuid, platform, &name, id)? {
                    return Ok(true);
                }
            }
            Ok(self.held_beside(record, (platform, tenant, id), &is_closed)
                || (self.kept_by_another(uuid, (platform, tenant, id))?).is_some())
        };
        let facts = Facts {
            closed: &is_closed,
            tip_targets: &targets,
            tip_has: &has,
            release_tenant: &release_tenant,
            release_in_org: &release_in_org,
            tip_deploys: &deploys,
            tip_derives: &derives,
            owned_elsewhere: &elsewhere,
        };
        let mut plan = retire::plan(record, shard, &facts)?;
        // While production has not finished a rename on the backend, no
        // Sysdig rule the record holds is deleted (row 3c).
        for retirement in &mut plan.retirements {
            let tenant = retirement.tenant.as_str();
            if retirement.action == Action::Delete
                && retirement.platform == opentide_workspace::state::sysdig::PLATFORM
                && opentide_compile::backend::unfinished(
                    &own,
                    tenant,
                    self.peers(&retirement.platform, tenant),
                )
                .is_some()
            {
                retirement.action = Action::Leave(Left::Unfinished);
            }
        }
        Ok((plan, shard.clone()))
    }

    /// Plans *record*, sends its deletes, and writes what they leave; an
    /// error keeps the record as it is (`records_unread`).
    fn record(
        &self,
        record: &DeploymentRecord,
        owners: &mut Owners,
        tenants: &mut Tenants<'_>,
        ran: &mut Ran,
    ) {
        let uuid = record.object_uuid.as_str();
        let path = relative(self.root, &record.path);
        let planned = self.plan(record, owners);
        let (plan, shard) = match planned {
            Ok(planned) => planned,
            Err(error) => {
                ran.unread.push(Unread {
                    path,
                    message: error.to_string(),
                });
                return;
            }
        };
        for (platform, tenant, change) in &plan.merged {
            tracing::info!(
                object_uuid = uuid,
                platform,
                tenant,
                change = change.number,
                "staging_change_merged"
            );
        }
        let outcomes: Vec<Outcome> = plan
            .retirements
            .iter()
            .map(|retirement| {
                let (outcome, reason) = match retirement.action {
                    Action::Leave(left) => (
                        Outcome::Left,
                        Some(self.left_reason((uuid, &shard), retirement, left)),
                    ),
                    Action::Delete => {
                        let request = staged_delete(retirement, uuid)
                            .production_yara(self.production_yara(&shard, retirement, uuid))
                            .named_files(self.named_files(record, &shard, retirement));
                        tenants.delete(&self.compile, retirement, &request)
                    }
                };
                let entry = Entry::new(retirement, uuid, outcome, reason);
                entry.log();
                ran.entries.push(entry);
                outcome
            })
            .collect();
        let written = retire::settle(&plan, &outcomes)
            .map_err(|error| error.to_string())
            .and_then(|mut settled| {
                if settled != *record {
                    let empty = settled.is_empty();
                    settled
                        .save(&OsFs)
                        .map_err(|error| format!("could not be written ({error})"))?;
                    if empty {
                        ran.removed.push(path.clone());
                    } else {
                        ran.written.push(path.clone());
                    }
                }
                Ok(settled)
            });
        match written {
            Ok(settled) => owners.replace_record(uuid, &settled),
            Err(message) => ran.unread.push(Unread { path, message }),
        }
    }

    /// Whether *tenant* of *platform* accepts `RELEASE`.
    fn accepts_release(&self, platform: &str, tenant: &str) -> bool {
        super::deploy_send::accepts_release(
            opentide_compile::plan::tenants(self.compile.config, &PlatformKey::new(platform)),
            tenant,
        )
    }

    /// *tenant* and every tenant of *platform* that accepts `RELEASE` and is,
    /// or may be, of one backend with it: what binds an id, or derives an
    /// address, on one of them does on *tenant* (deployment-state 1.45).
    fn on_backend(&self, platform: &str, tenant: &str) -> Vec<String> {
        let peers = self.peers(platform, tenant);
        std::iter::once(tenant.to_owned())
            .chain(peers.into_iter().map(|peer| peer.tenant))
            .collect()
    }

    /// Whether a change that is not closed holds *id* in *record* through
    /// another tenant of the backend of *tenant*: two pull requests can reach
    /// one copy through two tenants, and it goes with the last of them.
    fn held_beside(
        &self,
        record: &DeploymentRecord,
        (platform, tenant, id): (&str, &str, &str),
        is_closed: &dyn Fn(&Change) -> bool,
    ) -> bool {
        let Some(bound) = record.platforms.get(platform) else {
            return false;
        };
        let backend = self.on_backend(platform, tenant);
        bound.iter().any(|(name, held)| {
            held == id
                && name != tenant
                && !(record.changes_of(platform, name).iter()).all(is_closed)
                && (self.on_backend(platform, name).iter()).any(|other| backend.contains(other))
        })
    }

    fn peers(&self, platform: &str, tenant: &str) -> Vec<Peer> {
        super::deploy_send::release_peers(self.compile.config, platform, tenant, self.env)
    }

    /// The tenants of [`Self::peers`] whose production the `RELEASE` guard
    /// protects a copy of the rule of *shard* ([`Self::reached`]) for. One
    /// that only may be of the same backend is left out when *shard* binds
    /// the rule there to an id *tenant* does not reach: the copy production
    /// deploys is that id, which the ownership check protects. Not on
    /// HarfangLab, which also deploys by the rule's UUID.
    fn guarding(&self, shard: &Shard, platform: &str, tenant: &str) -> Vec<Peer> {
        let mut peers = self.peers(platform, tenant);
        peers.retain(|peer| {
            peer.certain
                || platform == opentide_compile::harfanglab::PLATFORM
                || shard
                    .get(platform, &peer.tenant)
                    .is_none_or(|id| shard.get(platform, tenant) == Some(id))
        });
        peers
    }

    /// The rule's *shard* as the retire of *record* meets it: production's
    /// binding on a tenant of the same backend read as the record's tenant's
    /// own ([`opentide_compile::backend::as_reached`]).
    fn reached(&self, shard: &Shard, record: &DeploymentRecord) -> Shard {
        let mut at: Vec<(&str, &str)> = Vec::new();
        for (platform, tenants) in &record.changes {
            at.extend(
                tenants
                    .keys()
                    .map(|tenant| (platform.as_str(), tenant.as_str())),
            );
        }
        for section in [&record.displaced, &record.duplicates] {
            for (platform, tenants) in section {
                at.extend(
                    tenants
                        .keys()
                        .map(|tenant| (platform.as_str(), tenant.as_str())),
                );
            }
        }
        at.into_iter()
            .fold(shard.clone(), |shard, (platform, tenant)| {
                let peers = self.peers(platform, tenant);
                opentide_compile::backend::as_reached(shard, Some(record), platform, tenant, peers)
            })
    }

    /// Why *retirement*, a copy of the rule *uuid* of *shard*, is left:
    /// [`left_reason`], and for a copy production deploys through another
    /// tenant of the backend, that tenant, by name.
    fn left_reason(
        &self,
        (uuid, shard): (&str, &Shard),
        retirement: &retire::Retirement,
        left: Left,
    ) -> String {
        let reason = left_reason(left);
        let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
        if matches!(left, Left::OwnedElsewhere)
            && let Ok(Some(why)) = self.kept_by_another(uuid, (platform, tenant, &retirement.id))
        {
            return format!("{reason}: {why}");
        }
        let deploys = |name: &str| {
            (!deploys_another(shard, platform, name)
                && self
                    .routes(uuid, (platform, name), StatusStrategy::Release)
                    .unwrap_or(false))
                || self
                    .derives(platform, name, &retirement.id)
                    .unwrap_or(false)
        };
        if !matches!(left, Left::Production)
            || (self.accepts_release(platform, tenant) && deploys(tenant))
        {
            return reason.to_owned();
        }
        let production = self
            .guarding(shard, platform, tenant)
            .into_iter()
            .find(|peer| deploys(&peer.tenant));
        production.map_or_else(
            || reason.to_owned(),
            |peer| {
                format!(
                    "{reason} on the tenant {:?}, which {} the same backend as {tenant:?}",
                    peer.tenant,
                    if peer.certain { "reaches" } else { "may reach" }
                )
            },
        )
    }

    /// The workspaces of the repository other than the run's, read once, when
    /// an id is first asked about.
    fn neighbours(&self) -> Result<&[Neighbour], String> {
        let read = self.neighbours.get_or_init(|| {
            let others = others::discover(self.workspace, self.env, self.cwd)?;
            let read = |other: Other| {
                let root = &other.found.folder;
                let paths = record_paths(root);
                let (mut owners, _, _) = read_all(root, paths.as_deref().unwrap_or_default());
                if let Err(why) = paths {
                    owners.unread.get_or_insert(why);
                }
                Neighbour { other, owners }
            };
            Ok(others.into_iter().map(read).collect())
        });
        read.as_deref().map_err(Clone::clone)
    }

    /// Why another workspace of the repository keeps *id*, a copy of the rule
    /// *uuid*, on *tenant* of *platform* (#6097): on a tenant that is, or may
    /// be, of the same backend, its deployment state or an inflight id record
    /// of it binds the id, or, where the id is an address its own run derives
    /// from the rule, it holds the rule and selects that tenant. `None` when
    /// none does.
    ///
    /// # Errors
    ///
    /// None is known to, and one cannot be read: nobody is said to have the
    /// id.
    fn kept_by_another(
        &self,
        uuid: &str,
        (platform, tenant, id): (&str, &str, &str),
    ) -> Result<Option<String>, String> {
        // A HarfangLab Sigma rule's address is its uuid, which no state holds.
        let derived = !opentide_workspace::state::stores_ids(platform)
            || platform == opentide_compile::harfanglab::PLATFORM && id == uuid;
        let mut unknown = None;
        for Neighbour { other, owners } in self.neighbours()? {
            let name = &other.name;
            let held = match &other.held {
                Ok(held) => held,
                Err(why) => {
                    unknown.get_or_insert_with(|| format!("{name} {why}"));
                    continue;
                }
            };
            let peers = held.peers(self.compile.config, platform, tenant, self.env);
            for across in &peers {
                let backend = if across.peer.certain {
                    "the same backend"
                } else {
                    "what may be the same backend"
                };
                match owners.elsewhere("", platform, &across.peer.tenant, id) {
                    Ok(false) => {}
                    Ok(true) => {
                        return Ok(Some(format!(
                            "the deployment state of {name} binds it on {backend} (its tenant {:?})",
                            across.peer.tenant
                        )));
                    }
                    Err(why) => {
                        unknown.get_or_insert_with(|| {
                            format!("the deployment state of {name} cannot be read: {why}")
                        });
                    }
                }
            }
            if !derived {
                continue;
            }
            match held.rules.get(uuid) {
                Some(blocks) => {
                    if let Some(across) = held.selecting(&peers, platform, blocks) {
                        let reaching = if across.peer.certain {
                            "deploys to"
                        } else {
                            "may deploy to"
                        };
                        return Ok(Some(format!(
                            "{name} holds the rule and {reaching} the same backend (its tenant {:?})",
                            across.peer.tenant
                        )));
                    }
                }
                None if held.unread && !peers.is_empty() => {
                    unknown.get_or_insert_with(|| {
                        format!("{name} has a file that cannot be read, so may hold the rule")
                    });
                }
                None => {}
            }
        }
        unknown.map_or(Ok(None), Err)
    }

    /// Whether the tip derives *address* on *tenant* of *platform*.
    fn derives(&self, platform: &str, tenant: &str, address: &str) -> Answer {
        let deployed = self.derived.get_or_init(|| {
            let rules = self.rules.as_ref().map_err(Clone::clone)?;
            super::deploy_send::derived_production(&self.compile, rules, &[StatusStrategy::Release])
        });
        match deployed {
            Ok(deployed) => Ok(deployed
                .get(&(platform.to_owned(), tenant.to_owned()))
                .is_some_and(|addresses| addresses.contains(address))),
            Err(why) => Err(why.clone()),
        }
    }
}

/// The rules of the workspace, as the run reads them.
///
/// # Errors
///
/// A rule file does not load: what the tip deploys cannot be told, and the
/// `RELEASE` guard fails closed.
fn rules_of(workspace: &Workspace) -> Result<Vec<Rule>, String> {
    let index = workspace.index();
    if let Some(error) = index
        .load_errors
        .iter()
        .find(|error| error.family == "rule")
    {
        return Err(format!(
            "the rule file {} at the tip does not load ({})",
            error.path.display(),
            error.error
        ));
    }
    if let Some(folder) = index
        .skipped_folders
        .iter()
        .find(|folder| folder.family == "rule")
    {
        return Err(format!(
            "the rules folder at the tip was not read ({:?})",
            folder.problem
        ));
    }
    index
        .rules()
        .map(|object| {
            object
                .root()
                .map(|root| Rule::new(root, Some(object.path.to_string_lossy().into_owned())))
                .ok_or_else(|| {
                    format!(
                        "the rule {} at the tip does not load",
                        object.path.display()
                    )
                })
        })
        .collect()
}

/// What the platform is asked to delete for *retirement*, a copy of the rule
/// *uuid*: the marker requirement, and the `name` and `tuning` its binding
/// records (Sysdig's; a bare id records neither).
fn staged_delete(retirement: &retire::Retirement, uuid: &str) -> StagedDelete {
    let request = if retirement.marker_required {
        StagedDelete::new(&retirement.id, uuid)
    } else {
        StagedDelete::displaced(&retirement.id, uuid)
    };
    let binding = &retirement.binding;
    let request = request.tuning(
        binding
            .get("tuning")
            .and_then(serde_json::Value::as_bool)
            .unwrap_or_default(),
    );
    match binding.get("name").and_then(serde_json::Value::as_str) {
        Some(name) => request.named(name),
        None => request,
    }
}

/// The tenants the run opened, each begun once, or why it could not be.
struct Tenants<'a> {
    cx: &'a Context<'a>,
    environment: Environment,
    cancel: CancellationToken,
    opened: HashMap<(String, String), Result<(Tenant, HttpClient), String>>,
}

impl Tenants<'_> {
    /// Deletes *retirement*'s copy as *request* asks, after the platform's
    /// own checks: what came of it, and why it was left or failed.
    fn delete(
        &mut self,
        compile: &opentide_compile::Context<'_>,
        retirement: &retire::Retirement,
        request: &StagedDelete,
    ) -> (Outcome, Option<String>) {
        let platform = retirement.platform.as_str();
        let Some(deployer) = self
            .cx
            .registry
            .get(platform)
            .and_then(opentide_connectors::Platform::deployer)
            .filter(|deployer| deployer.retires_staged())
        else {
            return (Outcome::Unavailable, Some(UNAVAILABLE.to_owned()));
        };
        if (self.cx.interrupted)() {
            return (Outcome::Failed, Some("interrupted".to_owned()));
        }
        let cx = match self.connect(compile, deployer, platform, &retirement.tenant) {
            Ok(cx) => cx,
            Err(why) => return (Outcome::Failed, Some(why)),
        };
        match opentide_connectors::runtime::block_on(deployer.retire_staged(cx, request)) {
            Ok(Ok(Retired::Deleted | Retired::Gone)) => (Outcome::Deleted, None),
            Ok(Ok(Retired::Left(reason))) => (Outcome::Left, Some(reason)),
            Ok(Ok(Retired::Unavailable)) => (Outcome::Unavailable, Some(UNAVAILABLE.to_owned())),
            Ok(Ok(_)) => (
                Outcome::Failed,
                Some("an answer this opentide cannot read".to_owned()),
            ),
            Ok(Err(error)) => {
                let message = error.to_string();
                if error.scope == opentide_connectors::connector::DeployScope::Tenant {
                    self.fail(platform, &retirement.tenant, &message);
                }
                (Outcome::Failed, Some(message))
            }
            Err(error) => (Outcome::Failed, Some(error.to_string())),
        }
    }

    /// The connection to *tenant* of *platform*, opened and begun the first
    /// time it is asked for; why it cannot be.
    fn connect(
        &mut self,
        compile: &opentide_compile::Context<'_>,
        deployer: &dyn Deployer,
        platform: &str,
        tenant: &str,
    ) -> Result<TenantContext<'_>, String> {
        let key = (platform.to_owned(), tenant.to_owned());
        if !self.opened.contains_key(&key) {
            let opened = self.open(compile, deployer, platform, tenant);
            self.opened.insert(key.clone(), opened);
        }
        match self.opened.get(&key) {
            Some(Ok((tenant, http))) => Ok(TenantContext {
                tenant,
                http,
                cancel: &self.cancel,
            }),
            Some(Err(why)) => Err(why.clone()),
            None => Err("not opened".to_owned()),
        }
    }

    /// Records the tenant's failure: its other copies fail the same way.
    fn fail(&mut self, platform: &str, tenant: &str, message: &str) {
        if let Some(opened) = self
            .opened
            .get_mut(&(platform.to_owned(), tenant.to_owned()))
        {
            *opened = Err(message.to_owned());
        }
    }

    /// Opens *tenant* of *platform* and begins it.
    fn open(
        &self,
        compile: &opentide_compile::Context<'_>,
        deployer: &dyn Deployer,
        platform: &str,
        tenant: &str,
    ) -> Result<(Tenant, HttpClient), String> {
        let tables: &[TenantTable] =
            opentide_compile::plan::tenants(compile.config, &PlatformKey::new(platform));
        let table = tables
            .iter()
            .find(|table| table.name == tenant)
            .ok_or_else(|| format!("the {platform} tenant {tenant} is not configured"))?;
        let mode = if crate::plugins::is_plugin(platform) {
            Resolve::Required
        } else {
            Resolve::Counting
        };
        let setup = table.setup.as_object().cloned().unwrap_or_default();
        let (opened, http) = opentide_connectors::deploy_connection(
            platform,
            tenant,
            &setup,
            &self.environment,
            mode,
            self.cx.proxy,
        )
        .map_err(|error| error.to_string())?;
        let cx = TenantContext {
            tenant: &opened,
            http: &http,
            cancel: &self.cancel,
        };
        opentide_connectors::runtime::block_on(deployer.begin(cx))
            .map_err(|error| error.to_string())?
            .map_err(|error| error.to_string())?;
        Ok((opened, http))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A binding with no id names no rule on the tenant, so it keeps no other
    /// record's copy there.
    #[test]
    fn an_empty_id_is_nobodys_binding() {
        let mut owners = Owners {
            ids: HashMap::new(),
            unread: None,
        };
        let other = Owner::Record("00000000-0000-4000-8003-000000000002".to_owned());
        owners.add("splunk", "lab", "", &other);
        owners.add("splunk", "lab", "52", &other);
        let own = "00000000-0000-4000-8003-000000000001";
        assert_eq!(owners.elsewhere(own, "splunk", "lab", ""), Ok(false));
        assert_eq!(owners.elsewhere(own, "splunk", "lab", "52"), Ok(true));
    }

    #[test]
    fn a_max_age_too_large_to_subtract_is_never_stale() {
        let now: jiff::Timestamp = "2026-12-22T12:00:00Z".parse().unwrap();
        assert_eq!(stale_before(now, u64::MAX), jiff::Timestamp::MIN);
        assert_eq!(
            stale_before(now, 9_223_372_036_854_775_807),
            jiff::Timestamp::MIN
        );
        assert_eq!(
            stale_before(now, 14),
            "2026-12-08T12:00:00Z".parse().unwrap()
        );
    }

    #[test]
    fn a_recorded_at_that_does_not_read_counts_as_now() {
        use opentide_workspace::MemoryFs;
        use opentide_workspace::state::shard::ExternalId;
        let now: jiff::Timestamp = "2026-12-22T12:00:00Z".parse().unwrap();
        let mut record = DeploymentRecord::load(
            &MemoryFs::new(),
            Path::new("/ws"),
            "00000000-0000-4000-8003-000000000041",
        )
        .unwrap();
        let change = |number: u64, recorded_at: &str| Change {
            forge: Forge::GitHub,
            number,
            url: format!("https://example.test/{number}"),
            version: Some(1),
            recorded_at: recorded_at.to_owned(),
            merged: false,
        };
        for (tenant, held) in [
            ("a", change(41, "not a time")),
            ("b", change(42, "2026-11-01T10:15:00Z")),
            ("c", change(42, "2026-11-02T10:15:00+00:00")),
        ] {
            record
                .bind(
                    "graylog",
                    tenant,
                    &ExternalId::Text("0123456789abcdef01234567".into()),
                    held,
                )
                .unwrap();
        }
        let newest = newest_runs(
            record
                .changes
                .values()
                .flat_map(|tenants| tenants.values().flatten()),
            now,
        );
        assert_eq!(newest[&(Forge::GitHub, 41)], now);
        assert_eq!(
            newest[&(Forge::GitHub, 42)],
            "2026-11-02T10:15:00Z".parse().unwrap()
        );
    }
}
