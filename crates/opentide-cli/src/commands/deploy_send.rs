//! `opentide deploy` without `--dry-run` on the connectors (UC-4.6, #979):
//! the run's plan, each platform's sender (`deploy_send/<platform>.rs`), the
//! vendor ids kept in deployment state, and the log printed as rules finish.
//!
//! The plan is the dry run's (`opentide_compile::plan`): the rules the run
//! reads, their platforms, the tenants each reaches, with the platform's
//! `[[modifiers]]` applied per tenant. Each rule is then sent through its
//! platform's connector, the platforms one after another and up to
//! `TENANTS_AT_ONCE` tenants of a platform at once, and each finished rule
//! prints one line on stderr as it ends (`DeployLog`): the lines of tenants
//! deploying at once may interleave, while the result keeps the plan's order
//! and deployment state is the same as one tenant after another. A platform that
//! raises stops the run: the rules it never reached are not attempted. The
//! ids CrowdStrike, Microsoft Defender, SentinelOne and Sysdig give a
//! rule are kept in deployment state ([`super::deploy_state`]).
//!
//! The run's result is a [`CommandResult`]: its data keys in the order `--json`
//! prints them (the contract the `deploy` snapshot cases hold), and the status,
//! exit code, failure, summary and outcome line as its fields.

use std::path::{Path, PathBuf};
use std::time::Instant;

use super::deploy_definitions;
use super::deploy_macros;
use super::interrupt::watched;
use indexmap::IndexMap;
use opentide_compile::plan;
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::{DeployError, Deployer, TenantContext};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::deploy::driver::{StateEffect, StateTarget, apply_state};
use opentide_connectors::deploy::outcome::StateChange;
use opentide_connectors::deploy::resolved_table;
use opentide_connectors::{ConnectorError, Environment, HttpClient, Registry, Tenant};
use opentide_workspace::state::fold::ProductionCopy;
use opentide_workspace::{OsFs, Workspace};
use tokio_util::sync::CancellationToken;

use self::verdict::RowStatus;
use super::Report;
use super::deploy_retire;
use super::deploy_state::{self, StateError};
use super::query::Configured;
use super::result::{CommandResult, ExitCode};
use super::validate_live::{Batch, batches};
use crate::env::Env;
use crate::json::Json;
use crate::logging::Sink;
use crate::render::outcome::Console;
use crate::render::progress::Step;
use crate::render::text::Text;
use opentide_schema::platforms::{PlatformId, PlatformKey};

mod bitdefender;
mod by_uuid;
pub(crate) mod carbon_black;
mod datadog;
mod definitions;
mod derived;
mod elastic;
mod ending;
mod exabeam;
mod exclusions;
mod fold;
mod fold_named;
mod google_secops;
mod graylog;
mod log;
mod phases;
mod planning;
mod plugin;
mod raised;
mod reading;
mod render;
#[cfg(test)]
mod results;
mod retire;
mod routes;
mod routing;
mod sending;
mod splunk_macros;
mod splunk_rename;
mod sysdig;
mod tenant;
mod verdict;
mod verify;

pub(crate) use derived::Tip;
pub(crate) use derived::{Deployed, production as derived_production};
use ending::{Ran, ending, stopped_by};
pub(crate) use fold::{Events, FOLD_FAILED, Folds, change_states};
use log::{DeployLog, LogPlan, RuleResult, bounded, counts_text, outcome_message, run_summary};
use planning::{Unpromote, plan_changes, reached, run_deploy};
use raised::{
    Raised, Stops, TenantCause, Unusable, coded_failure, coded_rule_text, coded_text, failures,
    more_failures, raised, scoped, unset_variable,
};
use reading::{promote, promotion_warnings, scope, strategies};
use render::At;
pub(crate) use retire::{Kept, accepts_release};
pub(crate) use routes::{routed, selects};
pub(crate) use routing::dry_run_deprecated_note;
use routing::{deployment, plan_payload, retirements, select, targets, tenant_count, tenantless};
use sending::{header, log_unrouted, send_all, sender};
pub(crate) use splunk_rename::kept_rename;
use tenant::{Outgoing, Prep};
pub use verify::Pace;

/// The command path.
pub const COMMAND: &str = "deploy";
/// The wording of a rule an earlier failure kept from running (`NOT_ATTEMPTED`).
pub const NOT_ATTEMPTED: &str = "not attempted after a failure";
/// The longest error kept on a result (`MAX_ERROR_LENGTH`).
const MAX_ERROR_LENGTH: usize = 400;
/// Longest rule name padded into a column (`NAME_WIDTH`).
const NAME_WIDTH: usize = 48;
/// A wrapped error is never narrower than this (`MIN_ERROR_WIDTH`).
const MIN_ERROR_WIDTH: usize = 30;
/// Nor longer than this many lines (`MAX_ERROR_LINES`).
const MAX_ERROR_LINES: usize = 4;
/// Set by `--persist-state-externally` for the run (`PERSIST_EXTERNALLY_ENV`).
pub const PERSIST_EXTERNALLY_ENV: &str = "OPENTIDE_PERSIST_STATE_EXTERNALLY";
/// The actions in tally order, with what each reads as once done.
/// `unchanged`: the tenant already held the rule as the run would write it,
/// so nothing was written (#1711).
const DONE: [(&str, &str); 6] = [
    ("create", "created"),
    ("update", "updated"),
    ("upsert", "created or updated"),
    ("disable", "disabled"),
    ("delete", "deleted"),
    ("unchanged", "unchanged"),
];
/// What a sent rule is called by planned action.
const VERBS: [(&str, &str); 7] = [
    ("create", "created"),
    ("update", "updated"),
    ("upsert", "deployed"),
    ("disable", "disabled"),
    ("delete", "deleted"),
    ("unchanged", "unchanged"),
    ("adopt", "deployed"),
];
/// At most this many tenants of a platform deploy at once (#1940); the
/// platforms still deploy one after another. A platform plugin's tenants
/// deploy one at a time.
const TENANTS_AT_ONCE: usize = 4;
/// The action of a rule the tenant already held as the run would write it.
const UNCHANGED: &str = "unchanged";

/// Why a deletion of a rule the tenant no longer holds is `skipped` (the spec's
/// "already gone from the tenant").
const ALREADY_GONE: &str = "already gone from the tenant";
/// `failure.code` of a deploy that would change more rules on a tenant than
/// `max_changed_rules` allows.
pub const BULK_REFUSED: &str = "deploy_bulk_refused";
/// Codes that skip the rule on that tenant without failing the run.
const WARNING_CODES: [&str; 3] = [
    "external_id_missing",
    opentide_compile::state_plan::SHARD_KEPT,
    opentide_connectors::splunk::RENAMED_KEPT,
];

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
    /// `--wide`.
    pub wide: bool,
    /// `--keep-deprecated` / `--drop-deprecated`.
    pub keep_deprecated: Option<bool>,
    /// `--skip-promotion`.
    pub skip_promotion: bool,
    /// `--skip-unconfigured`.
    pub skip_unconfigured: bool,
    /// `--persist-state-externally`.
    pub persist_state_externally: bool,
    /// `--change-states`: the file of what the forge says of each change,
    /// which the fold reads ([`opentide_workspace::state::fold::ChangeStates`]).
    pub change_states: Option<String>,
    /// `--prune`: retire the rules whose file is gone (#1713).
    pub prune: bool,
    /// `--retire-definitions`: delete the Falco bases that left
    /// `sysdig.toml`'s `[[macros]]` and `[[lists]]` (#3457).
    pub retire_definitions: bool,
    /// `--allow-bulk`.
    pub allow_bulk: bool,
    /// Only these tenants, by name: a narrowed run sends to them alone. Not a
    /// flag of `opentide deploy`; `opentide drift fix` narrows a deploy to
    /// the tenant it fixes (deployment 1.9, "Narrowed deploys").
    pub tenants: Vec<String>,
    /// Only these Falco definition entries, each by its key on its tenant
    /// (tenant, kind, name, append): the entries a drift fix names. Like
    /// `--uuid`, they narrow the run, so it never deletes or retires.
    pub definitions: Vec<(String, opentide_workspace::sysdig_falco::Key)>,
    /// Only these Splunk search macros, each by its identity on its tenant
    /// (tenant, app, name, arity): the macros a drift fix names (#3555).
    /// Like `--uuid`, they narrow the run, so it never retires.
    pub splunk_macros: Vec<(String, opentide_connectors::splunk::macros::Identity)>,
    /// `--verify` (the default of the command line) / `--no-verify`: read each
    /// rule the run wrote back from its tenant (RFC 0034, the `verify` module). Off in
    /// `Args::default()`, so a run another command makes (`opentide drift
    /// fix`) reads nothing it did not ask for.
    pub verify: bool,
    /// `--strict`: a written rule that is unverified or could not be read
    /// back fails the run.
    pub strict: bool,
    /// How verification waits between two reads of a rejected rule; really
    /// when unset (the platform's window, `verify::window`).
    pub pace: Pace,
}

impl Args {
    /// Whether the run is narrowed to chosen objects (`--uuid`, `--file`, or
    /// the definitions a drift fix names) rather than reading the rules the
    /// commits changed or every rule.
    pub(crate) fn narrowed(&self) -> bool {
        !self.uuids.is_empty()
            || !self.files.is_empty()
            || !self.definitions.is_empty()
            || !self.splunk_macros.is_empty()
    }
}

/// Where the run's lines go while it runs: the checklist's lines and steps
/// and the progress events, on the stream
/// log lines go to, so they keep their order.
#[derive(Clone)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "what the run's mode and flags say about its lines"
)]
pub struct Lines {
    /// The stream.
    pub sink: Sink,
    /// stderr's styles and width.
    pub console: Console,
    /// `--json` or MCP: no line is drawn.
    pub silent: bool,
    /// `--quiet`: only a failed rule's line is drawn.
    pub quiet: bool,
    /// `OPENTIDE_PROGRESS=json`.
    pub progress: bool,
    /// Whether stderr is a terminal: a failed rule's error wraps under itself.
    pub terminal: bool,
    /// `human` mode at a terminal: the finished steps print as the checklist's
    /// rows once the run ends, as the live display leaves them.
    pub live: Option<usize>,
}

impl std::fmt::Debug for Lines {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Lines")
            .field("silent", &self.silent)
            .field("quiet", &self.quiet)
            .finish_non_exhaustive()
    }
}

impl Lines {
    pub(crate) fn write(&self, text: &str) {
        let mut sink = self
            .sink
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let _ = sink.write_all(text.as_bytes());
        let _ = sink.flush();
    }

    /// One line above the running step: none in JSON or
    /// MCP mode; none under `--quiet` unless *always* (a failure).
    fn line(&self, text: &Text, always: bool) {
        if self.silent || (self.quiet && !always) {
            return;
        }
        self.write(&self.console.line(text));
    }

    /// A finished step: its progress event in every mode, then its row.
    pub(crate) fn step(&self, step: &Step, completed: usize, total: usize) {
        if self.progress {
            self.write(&crate::render::progress::event_line(
                &crate::render::progress::progress_event(&step.name, completed, Some(total)),
            ));
        }
        if self.silent || self.quiet || self.live.is_some() {
            return;
        }
        self.write(&self.console.line(&crate::render::progress::step_line(step)));
    }

    /// The finished steps as the live display leaves them.
    pub(crate) fn checklist(&self, steps: &[Step]) {
        let Some(width) = self.live else {
            return;
        };
        if self.silent || self.quiet || steps.is_empty() {
            return;
        }
        self.write(&crate::render::progress::checklist(
            steps,
            width,
            self.console.colour,
        ));
    }
}

/// What a run reads besides its options.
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
    /// The current time: Carbon Black's report stamp, Splunk's clock.
    pub now: jiff::Timestamp,
    /// The platforms' connectors.
    pub registry: &'a Registry,
    /// Where the run's lines go.
    pub lines: Lines,
    /// `--debug`: status promotion reads every rule file.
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

/// A run's result.
#[derive(Clone, Debug)]
pub struct Sent {
    /// The result.
    pub result: CommandResult,
}

impl Sent {
    /// The result as one JSON object (the CI job summary reads it).
    pub fn result_json(&self) -> Json {
        self.result.to_json()
    }

    /// The report the command prints.
    pub fn report(&self) -> Report {
        self.result.clone().report(COMMAND)
    }
}

/// The refusal of a platform that is neither built in nor a plugin (#1948):
/// none of the senders takes its rules.
fn unknown_platform(platform: &str) -> Raised {
    Raised::new(format!("Cannot deploy to {platform}: unknown platform"))
}

fn names(runs: &[StatusStrategy]) -> Json {
    Json::Array(runs.iter().map(|run| Json::str(run.name())).collect())
}

/// A usage refusal: failed, exit 2, `failure.code` `failure_code` and the
/// argument at fault.
fn usage(message: &str, failure_code: &str, argument: Option<&str>) -> CommandResult {
    let mut result = CommandResult::failed(message, ExitCode::Usage).with_code(failure_code);
    result.failure.argument = argument.map(str::to_owned);
    result
}

/// A failed run, exit 1.
fn failed(message: &str) -> CommandResult {
    CommandResult::failed(message, ExitCode::Failure)
}

/// A workspace that would not open: failed, exit 1, with its code, and the
/// diagnostics of a TOML file that does not parse (`config_parse`).
fn refusal(code: String, message: &str, diagnostics: Option<Json>) -> CommandResult {
    let mut result = failed(message).with_code(code);
    result
        .data
        .extend(diagnostics.map(|found| ("diagnostics".to_owned(), found)));
    result
}

/// Runs `deploy` without `--dry-run` on the process's runtime: here, or on
/// a thread of its own with this thread's log subscriber when a host runs a
/// runtime here (`sync_call`).
pub fn run(args: &Args, cx: &Context<'_>) -> Sent {
    let dispatch = tracing::dispatcher::get_default(Clone::clone);
    let ran = opentide_connectors::runtime::sync_call(|| {
        tracing::dispatcher::with_default(&dispatch, || run_deploy(args, cx))
    });
    Sent {
        result: ran.unwrap_or_else(|_| failed("the deploy stopped unexpectedly")),
    }
}

/// The batch that opens `tenant` (one of `tables`) for its retirements: no
/// rule of its own.
fn tenant_batch(tables: &[opentide_compile::config::Tenant], tenant: &str) -> Batch {
    let table = tables
        .iter()
        .find(|table| table.name == tenant)
        .cloned()
        .unwrap_or_default();
    Batch {
        tenant: Configured {
            name: tenant.to_owned(),
            setup: table.setup.as_object().cloned().unwrap_or_default(),
        },
        table,
        rules: Vec::new(),
    }
}

/// Why `--prune` cannot run with these arguments (#1713): only a `RELEASE`
/// run retires rules, and `--uuid` and `--file` name rules whose file is
/// there.
pub fn prune_refusal(
    prune: bool,
    runs: &[StatusStrategy],
    uuids: &[String],
    files: &[String],
) -> Option<&'static str> {
    if !prune {
        None
    } else if !uuids.is_empty() || !files.is_empty() {
        Some(
            "--prune retires the rules whose file is gone; --uuid and --file name rules that \
             exist. Pass one or the other",
        )
    } else if !runs.contains(&StatusStrategy::Release) {
        Some("--prune retires rules, which only a --strategy RELEASE run does")
    } else {
        None
    }
}

/// Why `--retire-definitions` cannot run with these arguments (#3457,
/// deployment 1.7): as `--prune`, it reads the whole workspace to find what
/// names a base, so it needs a `RELEASE` run that is not narrowed.
pub fn retire_definitions_refusal(
    retire: bool,
    runs: &[StatusStrategy],
    uuids: &[String],
    files: &[String],
) -> Option<&'static str> {
    if !retire {
        None
    } else if !uuids.is_empty() || !files.is_empty() {
        Some(
            "--retire-definitions checks every rule and definition of the workspace for a \
             reference to the base or macro it deletes; --uuid and --file narrow the run. Pass one or the \
             other",
        )
    } else if !runs.contains(&StatusStrategy::Release) {
        Some(
            "--retire-definitions deletes Falco bases and Splunk search macros, which only a \
             --strategy RELEASE run does",
        )
    } else {
        None
    }
}

/// A `RELEASE` run on a push folds every inflight record into the
/// deployment state before it plans (deployment-state 1.23, "On merge
/// (fold)"), writing through *fs*: the disk for the deploy, a
/// [`Scratch`](opentide_workspace::Scratch) for its dry run, which plans
/// alike and writes nothing, its log naming what the deploy would fold
/// ([`fold::Events::WOULD`]). Any other run folds nothing.
pub(crate) fn fold_before_planning(
    fs: &dyn opentide_workspace::WriteFs,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    runs: &[StatusStrategy],
    states: &opentide_workspace::state::fold::ChangeStates,
    env: &Env,
    events: fold::Events,
) -> fold::Folds {
    if !fold::folds(env, runs) {
        return fold::Folds::default();
    }
    // What the workspace a push deploys derives under the push's strategies,
    // read once, when a derived binding first asks (deployment-state 1.26).
    // A rule that cannot be routed fails closed: every address counts as
    // production's, so the fold drops it rather than hand production's copy
    // to the staging cleanup.
    let compile_cx = owned.context(workspace.index());
    let production = std::cell::OnceCell::new();
    let derives = |platform: &str, tenant: &str, address: &str| match production.get_or_init(|| {
        let read = derived::workspace_production(&compile_cx, workspace, runs);
        // Said once, with the reason: a staging copy the fold then drops
        // is left on its tenant, and this is how it is traced.
        if let Err(why) = &read {
            tracing::warn!(detail = why.as_str(), "derived_address_production_unread");
        }
        read
    }) {
        Ok(deployed) => deployed
            .get(&(platform.to_owned(), tenant.to_owned()))
            .is_some_and(|addresses| addresses.contains(address)),
        Err(_) => true,
    };
    // A Sysdig rename makes another rule, so a merged copy is production's
    // only under the name and kind the pushed workspace gives it
    // (deployment-state 1.42). When the rule cannot be read, the fold leaves
    // the binding as it is, for a later push to decide (1.44).
    let rules = std::cell::OnceCell::new();
    let names = |uuid: &str, tenant: &str, copy: (&str, bool)| {
        let rules = rules.get_or_init(|| derived::workspace_rules(workspace));
        let read = match derived::unread_rule(workspace, rules, uuid) {
            Some(why) => Err(why),
            None => routes::sysdig_named(&compile_cx, rules, uuid, tenant, copy, runs),
        };
        if let Err(why) = &read {
            tracing::warn!(
                detail = why.as_str(),
                object_uuid = uuid,
                tenant,
                "sysdig_production_name_unread"
            );
        }
        read.ok()
    };
    // A rule its pull request took back before the merge has no file here, nor
    // has one merged after the commit this push deploys: the record keeps its
    // copy (#4644), as that of one that may be in a file that does not read,
    // which this push does not deploy either.
    let has_rule = |uuid: &str, at: (&str, &str)| {
        let rules = rules.get_or_init(|| derived::workspace_rules(workspace));
        derived::unread_rule(workspace, rules, uuid)
            .is_none()
            .then(|| routes::selects(&compile_cx, rules, uuid, at))
    };
    let production_deploys =
        |uuid: &str, platform: &str, tenant: &str, copy: ProductionCopy<'_>| match copy {
            ProductionCopy::Address(address) => Some(derives(platform, tenant, address)),
            ProductionCopy::SysdigRule { name, tuning } => names(uuid, tenant, (name, tuning)),
            ProductionCopy::Rule => has_rule(uuid, (platform, tenant)),
        };
    fold::fold_records(
        fs,
        workspace,
        &owned.config,
        &|change| states.ask(change),
        &production_deploys,
        events,
    )
}

/// *error* of the record of *tenant* in *dir*, naming the record by its path
/// under *root* with `/` separators on every OS, not as the OS writes it.
pub(crate) fn slashed_record(
    mut error: opentide_workspace::state::shard::StateError,
    root: &Path,
    dir: &Path,
    tenant: &str,
) -> opentide_workspace::state::shard::StateError {
    let path = dir.join(format!("{tenant}.json"));
    let shown = path
        .strip_prefix(root)
        .unwrap_or(&path)
        .to_string_lossy()
        .replace('\\', "/");
    error.message = error.message.replace(&path.display().to_string(), &shown);
    error
}

/// What the forge says of a change: the answer a run that can persist state
/// reads the name-keyed records for ownership with (deployment-state 1.33).
pub(crate) type Owning<'a> = dyn Fn(&opentide_workspace::state::inflight::Change) -> opentide_workspace::state::fold::Merged
    + 'a;

/// Which tenants' name-keyed inflight records a plan reads, and which of
/// their entries bind (deployment-state "Name-keyed state in pull
/// requests"). The state file wins over the record for the same key in each.
#[derive(Clone, Copy)]
pub(crate) enum Ownership<'a> {
    /// The state file alone: a push run without `RELEASE`, which records
    /// nowhere, and a check that plans without the records.
    StateFile,
    /// A run that can persist state reads each `RELEASE` tenant's record for
    /// ownership only: an entry binds while a change not known to be closed
    /// holds it, as the forge (*ask*) says (deployment-state 1.33), or when
    /// the run's own file defines its key for the tenant, whatever the forge
    /// says (deployment-state 1.40).
    Production(&'a Owning<'a>),
    /// A pull or merge request run: every tenant's record is its state, and
    /// each entry it names binds, whatever its changes.
    PullRequest,
    /// Drift: a `PREVIEW`-only tenant's record is that tenant's state, read
    /// as a pull-request run reads it; never another tenant's.
    PreviewOnly,
}

impl<'a> Ownership<'a> {
    /// A run's: [`Ownership::Production`] when it can persist state
    /// (*persists*, asking *ask*), [`Ownership::PullRequest`] when it records
    /// in the inflight records (*records*), else the state file alone.
    pub(crate) fn of(persists: bool, ask: &'a Owning<'a>, records: bool) -> Self {
        if persists {
            Self::Production(ask)
        } else if records {
            Self::PullRequest
        } else {
            Self::StateFile
        }
    }

    /// Whether the record of a tenant is read, by whether the tenant accepts
    /// `RELEASE` (*release*).
    pub(crate) fn reads(self, release: bool) -> bool {
        match self {
            Self::StateFile => false,
            Self::Production(_) => release,
            Self::PullRequest => true,
            Self::PreviewOnly => !release,
        }
    }

    /// Whether a record's entry held by *changes* binds; *defined* says
    /// whether the run's own definitions or macros file defines its key for
    /// the tenant.
    ///
    /// A production run also binds an entry whose changes all closed when
    /// it deploys the key (deployment-state 1.40, sysdig-falco 1.4,
    /// splunk-macros 1.3): retire hands it such an entry, one whose key
    /// reached the default branch without its change merging, and it writes
    /// it into the state file.
    pub(crate) fn binds(
        self,
        changes: &[opentide_workspace::state::inflight::Change],
        defined: bool,
    ) -> bool {
        match self {
            // Production reads the bound map only for the keys its own file
            // defines for the tenant, where `defined` holds: the forge's
            // answer cannot change a name-keyed outcome today. The check
            // stays as the spec words it, for any later reader of the map.
            Self::Production(ask) => {
                defined || opentide_workspace::state::fold_named::production_owns(changes, ask)
            }
            Self::StateFile => false,
            Self::PullRequest | Self::PreviewOnly => true,
        }
    }

    /// The other tenants of *tenant*'s backend whose files bind its name-keyed
    /// entries too (deployment-state 1.46, "Tenants of one backend"), by
    /// whether *tenant* accepts `RELEASE` (*release*): only those the setup
    /// shows to reach it.
    pub(crate) fn across(
        self,
        release: bool,
        (config, env): (&opentide_compile::config::Config, &Env),
        (platform, tenant): (&str, &str),
    ) -> Across {
        use opentide_compile::backend::{Holds, staging_peers};
        let text = |name: &str| env.get(name).map(str::to_owned);
        match self {
            Self::Production(_) if release => Across {
                records: staging_peers(config, platform, tenant, Holds::Named, &text),
                ..Across::default()
            },
            Self::PullRequest | Self::PreviewOnly if !release => Across {
                states: named_peers(config, platform, tenant, env)
                    .into_iter()
                    .filter(|peer| peer.certain)
                    .map(|peer| peer.tenant)
                    .collect(),
                ..Across::default()
            },
            _ => Across::default(),
        }
    }

    /// Why a name-keyed entry that left its file is not deleted on *tenant*
    /// (deployment-state 1.46, "What left the file stays for production"),
    /// as a message ends: the run cannot persist state, and the tenant accepts
    /// `RELEASE` (*release*) or one of its backend does. `None` when it is.
    /// *retire* for one that only `--retire-definitions` deletes.
    pub(crate) fn keeps_removed(
        self,
        release: bool,
        (config, env): (&opentide_compile::config::Config, &Env),
        (platform, tenant): (&str, &str),
        retire: bool,
    ) -> Option<String> {
        if !matches!(self, Self::StateFile | Self::PullRequest) {
            return None;
        }
        let kept = "this run cannot persist state, so it does not delete it: nothing was sent";
        if release {
            let with = if retire {
                ", when it runs with --retire-definitions"
            } else {
                ""
            };
            return Some(format!(
                "{kept}. The production run (--strategy RELEASE on the default branch) deletes \
                 it after merge{with}."
            ));
        }
        let peer = named_peers(config, platform, tenant, env)
            .into_iter()
            .next()?;
        Some(format!(
            "{kept} ({}). Delete it in the console once production does not use it.",
            peer.describe(tenant)
        ))
    }
}

/// The tenants whose files bind a tenant's name-keyed entries beside its own
/// ([`Ownership::across`]).
#[derive(Debug, Default)]
pub(crate) struct Across {
    /// Production's, whose state files are read before the tenant's record.
    pub states: Vec<String>,
    /// Pull requests', whose inflight records are read after the tenant's own.
    pub records: Vec<String>,
}

/// The other tenants of *platform* that accept `RELEASE` and are, or may be,
/// of one backend with *tenant*, for its name-keyed entries.
pub(crate) fn named_peers(
    config: &opentide_compile::config::Config,
    platform: &str,
    tenant: &str,
    env: &Env,
) -> Vec<opentide_compile::backend::Peer> {
    let text = |name: &str| env.get(name).map(str::to_owned);
    let named = opentide_compile::backend::Holds::Named;
    opentide_compile::backend::release_peers(config, platform, tenant, named, &text)
}

/// The `[[macros]]` and `[[lists]]` of `sysdig.toml` this run deploys to Sysdig
/// ([`deploy_definitions::plan`]), with the plan's warnings added to
/// *plan_warnings*. A run narrowed by `--uuid` or `--file` writes only the
/// entries its rules name, so it needs the rules' tenants first
/// ([`sysdig_rules`]); one that stands on a broken file sends nothing for
/// Sysdig.
fn falco_definitions(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    runs: &[StatusStrategy],
    rules: &IndexMap<String, Vec<String>>,
    ownership: Ownership<'_>,
) -> Result<deploy_definitions::Run, Box<CommandResult>> {
    let run = deploy_definitions::plan(&deploy_definitions::Search {
        workspace,
        owned,
        runs,
        platform: args.platform.as_deref(),
        retire: args.retire_definitions,
        selecting: args.narrowed(),
        keys: &args.definitions,
        rules,
        env: cx.env,
        ownership,
    });
    if let Some(issue) = run.issues.first() {
        let message = run
            .issues
            .iter()
            .map(|issue| format!("{}: {}", issue.code, issue.message))
            .collect::<Vec<_>>()
            .join("; ");
        return Err(Box::new(refusal(issue.code.to_owned(), &message, None)));
    }
    Ok(run)
}

/// Whether the run has definitions to deploy with no rule changed: a full
/// `RELEASE` run reconciles the file, and a run narrowed to entries (a drift
/// fix's) sends them. Any other run plans none with no rule selected. What
/// there is to deploy is what the plan holds (it honours `--platform` and
/// whether Sysdig is enabled).
fn falco_pending(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    runs: &[StatusStrategy],
) -> bool {
    falco_definitions(
        args,
        cx,
        workspace,
        owned,
        runs,
        &IndexMap::new(),
        Ownership::StateFile,
    )
    .map_or(true, |run| !run.is_empty())
}

/// The `[[macros]]` of `splunk.toml` this run deploys to Splunk
/// ([`deploy_macros::plan`], splunk-macros-1.0). A run narrowed by `--uuid`
/// or `--file` writes only the macros its rules call, so it needs the
/// rules' tenants first; one that stands on a broken file, or that would
/// create a macro the tenant's snapshot shows taken, sends nothing for
/// Splunk.
fn splunk_macros(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    runs: &[StatusStrategy],
    rules: &IndexMap<String, Vec<String>>,
    ownership: Ownership<'_>,
) -> Result<deploy_macros::Run, Box<CommandResult>> {
    let run = deploy_macros::plan(&deploy_macros::Search {
        workspace,
        owned,
        runs,
        platform: args.platform.as_deref(),
        retire: args.retire_definitions,
        selecting: args.narrowed(),
        keys: &args.splunk_macros,
        rules,
        env: cx.env,
        ownership,
    });
    let mut issues = run.issues.clone();
    if issues.is_empty() {
        issues = deploy_macros::names_taken(&run, workspace);
    }
    if let Some(issue) = issues.first() {
        let message = issues
            .iter()
            .map(|issue| format!("{}: {}", issue.code, issue.message))
            .collect::<Vec<_>>()
            .join("; ");
        return Err(Box::new(refusal(issue.code.to_owned(), &message, None)));
    }
    Ok(run)
}

/// Whether the run has Splunk macros to deploy with no rule changed: a full
/// `RELEASE` run reconciles them, and a run narrowed to macros (a drift
/// fix's) sends them. Any other run plans none with no rule selected.
fn splunk_macros_pending(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    runs: &[StatusStrategy],
) -> bool {
    splunk_macros(
        args,
        cx,
        workspace,
        owned,
        runs,
        &IndexMap::new(),
        Ownership::StateFile,
    )
    .map_or(true, |run| !run.is_empty())
}

/// A run outside a [`Sender`] (the dry run, the bulk guard), as the guards on
/// what production may own read it: the decisions are the ones the run itself
/// makes ([`opentide_compile::state_plan::Settings`]).
pub(crate) struct Guard<'a> {
    /// Where deployment state is read: the disk for the deploy, the folded
    /// scratch for its dry run.
    pub fs: &'a dyn opentide_workspace::FileSystem,
    /// The workspace, whose index holds the rules' blocks.
    pub workspace: &'a Workspace,
    /// The resolved configuration.
    pub owned: &'a opentide_compile::Owned,
    /// The run's strategies.
    pub runs: &'a [StatusStrategy],
    /// `--persist-state-externally`, which [`PERSIST_EXTERNALLY_ENV`] also
    /// sets.
    pub persist: bool,
    /// The run's environment.
    pub env: &'a Env,
    /// What production deploys from, read at most once.
    pub tip: &'a Tip,
}

impl Guard<'_> {
    /// *then* on the run's planning settings.
    fn settings<R>(
        &self,
        then: impl FnOnce(&opentide_compile::state_plan::Settings<'_>) -> R,
    ) -> R {
        let compile = self.owned.context(self.workspace.index());
        let place = (self.workspace, self.env);
        with_settings(
            Some(&self.owned.config),
            self.workspace.root(),
            self.runs,
            self.persist,
            self.env,
            &|uuid, platform, tenants| {
                (self.tip).deployed_on(place, &compile, (uuid, platform, tenants))
            },
            then,
        )
    }

    /// Whether *tenant* of *platform* accepts `RELEASE`.
    fn release_tenant(&self, platform: &str, tenant: &str) -> bool {
        let tables = plan::tenants(&self.owned.config, &PlatformKey::new(platform));
        retire::accepts_release(tables, tenant)
    }

    /// What the run keeps of a `--prune` *retirement*, as the run itself
    /// decides ([`retire::retirement_kept`]).
    pub(crate) fn kept_retirement(&self, retirement: &deploy_retire::Retirement) -> Option<Kept> {
        let release = self.release_tenant(&retirement.platform, &retirement.tenant);
        self.settings(|settings| retire::retirement_kept(settings, self.fs, retirement, release))
    }
}

/// Row 3c (deployment-state 1.22) for a planned *change*: the
/// `deployment_state_shard_kept` warning when it is a delete of a rule
/// deployment state binds on a tenant that accepts `RELEASE`, in a run
/// (*guard*) that cannot persist state. Such a delete is never
/// sent, so the bulk guard does not count it, and a dry run shows it kept.
/// The predicate planning, `--prune` and [`DeployRequest::keep_bound`]
/// use ([`opentide_compile::state_plan::Settings::bound_kept`]).
///
/// A status-driven delete no shard binds is kept too in such a run on such a
/// tenant (deployment 1.20, "In a run that cannot persist state"), as the
/// run's own planning decides, from the rule's block in the index: a HarfangLab
/// Sigma rule, deleted by its UUID whatever the record binds; an address
/// derived from the rule, which the default branch may deploy there; a
/// HarfangLab record binding that is the rule's UUID (a Sigma rule's
/// address); a binding the inflight id record holds for another change too;
/// and the rule's marker, on a platform that adopts by it (*adopts*), when
/// nothing binds the rule. Only a copy the record binds for this change
/// alone, of a rule production does not deploy there
/// ([`opentide_compile::state_plan::Settings::record_delete_kept`]), is
/// deleted. A record that cannot be read marks nothing: the run fails the rule
/// on it. A retirement is [`Guard::kept_retirement`]'s.
///
/// [`DeployRequest::keep_bound`]: opentide_connectors::connector::DeployRequest::keep_bound
pub(crate) fn kept_delete(
    guard: &Guard<'_>,
    change: &plan::Change,
    adopts: &dyn Fn(&str) -> bool,
) -> Option<StateError> {
    let tenant = change
        .tenant
        .as_deref()
        .filter(|_| change.action == "delete" && !change.retired)?;
    let platform = change.platform.as_str();
    let release_tenant = guard.release_tenant(platform, tenant);
    let (fs, root) = (guard.fs, guard.workspace.root());
    guard.settings(|settings| {
        let uuid = change.uuid.as_str();
        if let Some(kept) = settings.bound_kept(fs, uuid, platform, tenant, release_tenant) {
            return Some(kept);
        }
        if settings.shard_bound(fs, uuid, platform, tenant).is_some() {
            return None;
        }
        let data = (guard.workspace.index())
            .get("rule", uuid)
            .and_then(opentide_workspace::index::Object::root)
            .map(opentide_compile::Json::from_node);
        let block = data
            .as_ref()
            .and_then(|data| data.get("configurations"))
            .and_then(|configurations| configurations.get(platform));
        let kept =
            |address: &str| settings.address_kept(uuid, platform, tenant, address, release_tenant);
        if plan::keeps_no_id(platform, block) {
            return kept(uuid);
        }
        if !opentide_workspace::state::stores_ids(platform) {
            return kept("its derived address");
        }
        let record = if settings.records_inflight() {
            match opentide_workspace::state::inflight::DeploymentRecord::load(fs, root, uuid) {
                Ok(record) => Some(record),
                Err(_) => return None,
            }
        } else {
            None
        };
        let harfanglab = platform == opentide_compile::harfanglab::PLATFORM;
        match record
            .as_ref()
            .and_then(|record| record.stored_id(platform, tenant).map(|id| (record, id)))
        {
            Some((record, id)) => {
                let shard = opentide_workspace::state::shard::Shard::load(fs, root, uuid).ok()?;
                let at = (platform, tenant);
                settings.record_delete_kept(record, uuid, at, id, &shard, release_tenant)
            }
            None if harfanglab || adopts(platform) => kept("its marker"),
            None => None,
        }
    })
}

/// [`kept_delete`]'s row 3c check of the shard's binding alone, for the rule
/// of *change* whatever its action: why the run keeps that binding on the
/// tenant, or `None`.
pub(crate) fn kept_binding(guard: &Guard<'_>, change: &plan::Change) -> Option<StateError> {
    let (platform, tenant) = (change.platform.as_str(), change.tenant.as_deref()?);
    let release_tenant = guard.release_tenant(platform, tenant);
    guard.settings(|settings| {
        settings.bound_kept(guard.fs, &change.uuid, platform, tenant, release_tenant)
    })
}

/// Warns, once a run, when a pull or merge request run's CI metadata does
/// not name its change: the run writes no inflight id record, and says which
/// values the CI platform did not give rather than fall back in silence.
fn warn_unnamed_change(env: &Env) {
    use opentide_compile::generate::inflight;
    let text = |name: &str| env.get(name).map(str::to_owned);
    let ci = opentide_compile::git::ci(&text);
    let event = env
        .get("GITHUB_EVENT_PATH")
        .filter(|path| !path.is_empty())
        .and_then(|path| std::fs::read_to_string(path).ok());
    let meta = inflight::change(&text, ci, "", event.as_deref(), "");
    if let Some(missing) = inflight::unnamed(&meta, ci, event.is_some()) {
        tracing::warn!(
            "this pull or merge request run's CI metadata names no change, so no inflight id \
             record is written and its bindings go to the shard on the runner, which nothing \
             commits: missing {missing}"
        );
    }
}

/// Whether the run (*runs*, *persist*, *env* as a [`Guard`] holds them)
/// records its bindings in the inflight id record and reads it after the
/// shard ([`opentide_compile::state_plan::Settings::records_inflight`]).
pub(crate) fn records_inflight(
    root: &Path,
    runs: &[StatusStrategy],
    persist: bool,
    env: &Env,
) -> bool {
    with_settings(
        None,
        root,
        runs,
        persist,
        env,
        &|_, _, _| Ok(None),
        |settings| settings.records_inflight(),
    )
}

/// Whether the run (*runs*, *persist*, *env* as a [`Guard`] holds them)
/// can persist state, and so reads the name-keyed inflight records for
/// ownership ([`opentide_compile::state_plan::Settings::persists`]).
pub(crate) fn persists(root: &Path, runs: &[StatusStrategy], persist: bool, env: &Env) -> bool {
    with_settings(
        None,
        root,
        runs,
        persist,
        env,
        &|_, _, _| Ok(None),
        |settings| settings.persists(),
    )
}

/// *then* on the planning settings of a run outside a [`Sender`].
///
/// *config* names the tenants of one backend
/// ([`opentide_compile::backend::release_peers`]), and *deployed_on* what
/// production deploys on them; a caller that asks only what the run itself is
/// gives none.
fn with_settings<R>(
    config: Option<&opentide_compile::config::Config>,
    root: &Path,
    runs: &[StatusStrategy],
    persist: bool,
    env: &Env,
    deployed_on: opentide_compile::state_plan::DeployedOn<'_>,
    then: impl FnOnce(&opentide_compile::state_plan::Settings<'_>) -> R,
) -> R {
    let text = |name: &str| env.get(name).map(str::to_owned);
    let os = env.os_lookup();
    then(&opentide_compile::state_plan::Settings {
        root,
        runs,
        persist: persist
            || env
                .get(PERSIST_EXTERNALLY_ENV)
                .is_some_and(|v| !v.is_empty()),
        env: &text,
        os_env: &os,
        adopting: &|_| false,
        peers: &|platform, tenant| {
            config.map_or_else(Vec::new, |config| {
                release_peers(config, platform, tenant, env)
            })
        },
        deployed_on,
    })
}

/// The other tenants of *platform* that accept `RELEASE` and are, or may be,
/// of one backend with *tenant*, for its rules
/// ([`opentide_compile::backend::release_peers`]).
pub(crate) fn release_peers(
    config: &opentide_compile::config::Config,
    platform: &str,
    tenant: &str,
    env: &Env,
) -> Vec<opentide_compile::backend::Peer> {
    let text = |name: &str| env.get(name).map(str::to_owned);
    let rules = opentide_compile::backend::Holds::Rules;
    opentide_compile::backend::release_peers(config, platform, tenant, rules, &text)
}

/// *shard* as a request to *tenant* of *platform* meets it
/// ([`opentide_compile::backend::as_reached`]): production's binding on
/// another tenant of the backend is read as the tenant's own. As it is in a
/// run that does not record (*records*): one that persists state goes by
/// each tenant's own binding.
pub(crate) fn reached_shard(
    shard: opentide_workspace::state::shard::Shard,
    workspace: &opentide_workspace::Workspace,
    (config, env): (&opentide_compile::config::Config, &Env),
    (platform, tenant): (&str, &str),
    records: bool,
) -> opentide_workspace::state::shard::Shard {
    if !records {
        return shard;
    }
    let record = opentide_workspace::state::inflight::DeploymentRecord::load(
        workspace.fs().as_ref(),
        workspace.root(),
        &shard.object_uuid,
    )
    .ok();
    let peers = release_peers(config, platform, tenant, env);
    opentide_compile::backend::as_reached(shard, record.as_ref(), platform, tenant, peers)
}

/// A run that would change more rules on a tenant than `max_changed_rules`
/// allows stops before it sends anything (`deploy_bulk_refused`, exit 2),
/// unless it is asked to go on: a migration, rename or reformat that touches
/// every rule file does not reach a tenant unnoticed. `failure.argument` is
/// `--allow-bulk`, and `bulk` names each tenant over the `limit`, with the
/// rules it would change.
fn bulk_guard(
    args: &Args,
    cx: &Context<'_>,
    owned: &opentide_compile::Owned,
    changes: &[plan::Change],
) -> Result<(), Box<CommandResult>> {
    let counted = super::deploy::bulk_counted((args.allow_bulk, args.all), owned, cx.env, changes);
    let limit = plan::max_changed_rules(&owned.config);
    let over = plan::bulk(&counted, limit);
    if over.is_empty() {
        return Ok(());
    }
    let mut result = usage(
        &format!("Nothing was sent. {}", plan::bulk_message(&over, limit)),
        BULK_REFUSED,
        Some("--allow-bulk"),
    );
    result
        .data
        .insert("bulk".to_owned(), plan::bulk_json(&over, limit));
    Err(Box::new(result))
}

/// The run's Falco definitions for Sysdig and search macros for Splunk,
/// planned for the rules each platform's tenants get.
fn definitions_and_macros(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    runs: &[StatusStrategy],
    targets: &routing::Targets,
    states: &opentide_workspace::state::fold::ChangeStates,
) -> Result<(deploy_definitions::Run, deploy_macros::Run), Box<CommandResult>> {
    let rules_of = |platform: &str| targets.get(platform).cloned().unwrap_or_default();
    let ask = |change: &opentide_workspace::state::inflight::Change| states.ask(change);
    let root = workspace.root();
    let persist = args.persist_state_externally;
    let ownership = Ownership::of(
        persists(root, runs, persist, cx.env),
        &ask,
        records_inflight(root, runs, persist, cx.env),
    );
    let definitions = falco_definitions(
        args,
        cx,
        workspace,
        owned,
        runs,
        &rules_of(deploy_definitions::PLATFORM),
        ownership,
    )?;
    let macros = splunk_macros(
        args,
        cx,
        workspace,
        owned,
        runs,
        &rules_of(deploy_macros::PLATFORM),
        ownership,
    )?;
    Ok((definitions, macros))
}

/// Each platform the run sends to: those it deploys, then those it only
/// retires on, then those that only have Falco definitions or Splunk macros
/// to send.
fn send_order(
    deployment: &IndexMap<String, Vec<String>>,
    found: &super::deploy_retire::Found,
    definitions: &deploy_definitions::Run,
    macros: &deploy_macros::Run,
) -> IndexMap<String, Vec<String>> {
    let mut order = deployment.clone();
    for platform in found.platforms() {
        order.entry(platform).or_default();
    }
    if !definitions.is_empty() {
        order
            .entry(deploy_definitions::PLATFORM.to_owned())
            .or_default();
    }
    if !macros.is_empty() {
        order.entry(deploy_macros::PLATFORM.to_owned()).or_default();
    }
    order
}

/// A run that sends: checks the run's options, plans, compiles, sends each
/// rule, reads each written rule back and builds the result. An `Err` is a
/// result that ends the run before anything is sent.
#[expect(
    clippy::too_many_lines,
    reason = "the run from its options to its result, one step after another"
)]
fn deploy(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    plan_warnings: &mut Vec<String>,
    plan_skipped: &mut Vec<plan::Skipped>,
    promoted: &mut Unpromote,
    retirable: &mut Option<Json>,
) -> Result<CommandResult, Box<CommandResult>> {
    let (owned, runs) = strategies(args, cx, workspace)?;
    let states = fold::change_states(args.change_states.as_deref(), cx.cwd)
        .map_err(|message| Box::new(refusal("change_states_invalid".to_owned(), &message, None)))?;
    // A RELEASE run on a push folds every inflight id record into the shards
    // before it plans (deployment-state 1.23, "On merge (fold)").
    let folds = fold_before_planning(
        &OsFs,
        workspace,
        &owned,
        &runs,
        &states,
        cx.env,
        fold::Events::DONE,
    );
    // Everything after the fold, whichever way it ends: a record the fold
    // could not fold fails the run then, even one that deploys nothing.
    let mut rest = || -> Result<CommandResult, Box<CommandResult>> {
        let mut reads = scope(args, cx, workspace, plan_warnings)?;
        promotion_warnings(args, cx, &owned, &runs, plan_warnings);
        let reopened = promote(args, cx, workspace, &owned, &runs, &mut reads, promoted)?;
        let workspace = reopened.as_ref().unwrap_or(workspace);
        // Added after the promotion: these rules did not change.
        let reselected = reading::reselect(args, cx, workspace, &owned, &mut reads)?;
        let mut selection = select(
            args,
            workspace,
            &owned,
            &runs,
            &reads,
            plan_warnings,
            plan_skipped,
        )?;
        reselected.narrow_platforms(&mut selection.platforms);
        let found = retirements(args, cx, workspace, &owned, plan_warnings, retirable);
        let refused = !selection.refused.is_empty();
        // A workspace whose `sysdig.toml` has entries has them to deploy even when
        // no rule file changed (#3457); one without plans and sends what it did
        // before.
        // Only a full run reconciles the file; a narrowed one writes what its
        // rules name and has nothing to send when no rule changed.
        let falco = falco_pending(args, cx, workspace, &owned, &runs)
            || splunk_macros_pending(args, cx, workspace, &owned, &runs);
        let deployment = deployment(
            args,
            &reads,
            &selection,
            &runs,
            !found.retirements.is_empty() || falco,
        )?;
        let plan_payload = plan_payload(&deployment);
        tenantless(args, &owned, &deployment, refused, &plan_payload)?;
        let (mut targets, unrouted) = targets(args, cx, workspace, &owned, &runs, &deployment);
        routing::only_tenants(&mut targets, &args.tenants);
        reselected.narrow_targets(&mut targets);
        let (definitions, macros) =
            definitions_and_macros(args, cx, workspace, &owned, &runs, &targets, &states)?;
        let adopts = |platform: &str| {
            cx.registry
                .get(platform)
                .is_some_and(opentide_connectors::connector::adopts)
        };
        let records = records_inflight(
            workspace.root(),
            &runs,
            args.persist_state_externally,
            cx.env,
        );
        if records {
            warn_unnamed_change(cx.env);
        }
        let mut changes = plan_changes(workspace, &owned, &deployment, &targets, &adopts, records);
        // A delete row 3c keeps is never sent: the guard does not count it,
        // nor a retirement that sends nothing.
        let tip = Tip::default();
        let guard = Guard {
            fs: &OsFs,
            workspace,
            owned: &owned,
            runs: &runs,
            persist: args.persist_state_externally,
            env: cx.env,
            tip: &tip,
        };
        let kept = |change: &plan::Change| {
            kept_delete(&guard, change, &adopts).is_some()
                // A Splunk rename held back sends nothing either (#4587).
                || kept_rename(
                    workspace,
                    &owned,
                    change,
                    (&runs, args.persist_state_externally),
                    cx.env,
                )
                .is_some()
        };
        let retired = found.retirements.iter().filter_map(|retirement| {
            retirement.binding()?;
            let kept = guard.kept_retirement(retirement);
            (!matches!(kept, Some(Kept::Rule(_)))).then(|| retirement.change())
        });
        let sent: Vec<plan::Change> = changes
            .iter()
            .filter(|change| !kept(change))
            .cloned()
            .chain(retired)
            .collect();
        changes.extend(
            found
                .retirements
                .iter()
                .map(super::deploy_retire::Retirement::change),
        );
        let guarded = [sent, definitions.bulk_changes(), macros.bulk_changes()].concat();
        changes.extend(definitions.changes());
        changes.extend(macros.changes());
        // The ids a delete will drop from deployment state, for the read-back that
        // verifies the rule is gone.
        let before = verify::captured(&changes, workspace.root(), records);
        let order = send_order(&deployment, &found, &definitions, &macros);
        bulk_guard(args, cx, &owned, &guarded)?;
        // The Sysdig rules the run replaces, read before it sends anything and
        // writes the bindings (#3509).
        let mut replacing = super::deploy_replace::sent_replacements(
            changes.iter().map(plan::Change::to_json).collect(),
            workspace,
            &owned.config,
            records,
        );
        // A definition's change is its own row (falco-1.0, "Plan, dry run, and
        // `--json`"): the plan's keys, and what it is.
        deploy_definitions::replace_rows(&mut replacing, &definitions, workspace);
        deploy_macros::replace_rows(&mut replacing, &macros, workspace);
        let file = &owned.config.exclusions;
        opentide_compile::exclusions::annotate(&mut replacing, owned.today, file, &|uuid| {
            workspace
                .index()
                .get("rule", uuid)
                .and_then(|object| object.root())
                .map(Json::from_node)
        });
        let tenant_count = tenant_count(&targets, &found);
        let started = Instant::now();
        header(cx, &runs, order.len(), tenant_count, &changes);
        let compile_cx = owned.context(workspace.index());
        let log_plan = LogPlan::new(&changes);
        let mut log = DeployLog::new(&cx.lines, &log_plan);
        log_unrouted(workspace, &unrouted, &mut log);
        let sentinel_warned = std::sync::Mutex::new(std::collections::HashSet::new());
        let mut sender = sender(
            args,
            cx,
            workspace,
            &compile_cx,
            &runs,
            (&sentinel_warned, &tip),
            (&definitions, &macros, &folds),
        );
        let (deployed, failure) = send_all(cx, &mut sender, &order, &found, &mut log, promoted);
        let mut results = log.results.clone();
        super::deploy_replace::without_kept(
            &mut replacing,
            results.iter().filter(|result| result.kept).map(|result| {
                (
                    result.platform.as_str(),
                    result.tenant.as_deref(),
                    result.id.as_str(),
                )
            }),
        );
        // Every platform was sent to: each rule the run wrote is read back (an
        // interrupted run reads nothing more).
        let verification = (args.verify && !sender.interrupted()).then(|| {
            let reads = verify::Verifying {
                args,
                cx,
                workspace,
                owned: &owned,
                runs: &runs,
                before: &before,
            };
            verify::run(&reads, &mut results)
        });
        let seconds = started.elapsed().as_secs_f64();
        let mut summary = run_summary(&results, order.len(), tenant_count, seconds);
        if let Some(verification) = &verification {
            verify::summary(&mut summary, verification.counts);
        }
        let ran = Ran {
            deployed,
            plan: plan_payload,
            strategies: names(&runs),
            changes: Json::Array(replacing),
            results: Json::Array(results.iter().map(RuleResult::to_json).collect()),
            summary,
        };
        let mut result = match failure {
            Some((system, raised)) => stopped_by(
                &system,
                &raised,
                ran,
                &results,
                &sender.failures,
                &selection.refused,
                seconds,
            ),
            None => ending(ran, &results, &sender, refused, &selection.refused, seconds),
        };
        if let Some(verification) = &verification {
            verification.apply(&mut result, args.strict);
        }
        Ok(result)
    };
    match rest() {
        Ok(result) => Ok(folds.fail_run(result)),
        Err(result) => Err(Box::new(folds.fail_run(*result))),
    }
}

// ---------------------------------------------------------------- sending

/// `create`, `update`, `delete` or `adopt`: what a planned change does.
fn action_verb(action: &Planned) -> &'static str {
    match action {
        Planned::Create => "create",
        Planned::Adopt => "adopt",
        Planned::Update(_) => "update",
        Planned::Delete(_) => "delete",
    }
}

/// The run's state while it sends.
#[expect(
    clippy::struct_excessive_bools,
    reason = "whether a rule failed or warned, and the run's options: independent flags"
)]
struct Sender<'s, 'c> {
    cx: &'s Context<'c>,
    workspace: &'s Workspace,
    compile: &'s opentide_compile::Context<'s>,
    runs: &'s [StatusStrategy],
    wide: bool,
    /// Only these tenants, by name, when the run is narrowed to some
    /// ([`Args::tenants`]); every tenant of the platform when empty.
    tenants: &'s [String],
    persist: bool,
    /// Whether a rule or tenant failed: the run's status is `failed` and it
    /// exits 1.
    failed: bool,
    /// The tenants and platforms that could not deploy, in order: each
    /// failed rule is in the log's results.
    failures: Vec<Unusable>,
    /// Every tenant that stopped before its last rule (platform, tenant).
    stopped_tenants: Vec<(String, String)>,
    /// Whether a rule reported a deployment warning: the result carries
    /// `warnings`.
    warned: bool,
    /// The Sentinel and Microsoft Defender rules whose technique warnings
    /// were logged, shared by every tenant's sender ([`Sender::fork`]).
    sentinel_warned: &'s std::sync::Mutex<std::collections::HashSet<String>>,
    /// The target branch's tip, and what production deploys on each tenant
    /// from it, read at most once per run and shared by every tenant's sender
    /// ([`derived::Tip`]).
    tip: &'s derived::Tip,
    environment: Environment,
    cancel: CancellationToken,
    /// The workspace's `[[macros]]` and `[[lists]]` of `sysdig.toml` the run deploys (#3457),
    /// shared by every tenant's sender.
    definitions: &'s super::deploy_definitions::Run,
    /// The workspace's Splunk search macros the run deploys (#3554), shared
    /// by every tenant's sender.
    macros: &'s super::deploy_macros::Run,
    /// The process's network runtime, or why it could not start: a run
    /// whose runtime does not start fails each tenant with that reason.
    runtime: Result<&'static tokio::runtime::Runtime, opentide_connectors::runtime::RuntimeError>,
    /// The inflight id records the fold could not fold: their rules fail.
    folds: &'s fold::Folds,
}

/// A tenant's connection.
struct Connection {
    tenant: Tenant,
    http: HttpClient,
    /// The requests sent to the tenant once it was opened (its sign-in).
    opened_sent: std::cell::Cell<usize>,
    /// The writes the tenant may have taken once it was opened: while none
    /// more is taken, the tenant has taken no rule.
    opened_taken: std::cell::Cell<usize>,
    /// The requests sent to the tenant when its current rule began.
    rule_sent: std::cell::Cell<usize>,
    /// Whether a request may have left for the tenant outside `http`,
    /// which counts none of them: a platform plugin sends its own, from
    /// Python. Once one may have, the tenant may have taken a rule.
    sent_elsewhere: std::cell::Cell<bool>,
}

impl Connection {
    fn new(tenant: Tenant, http: HttpClient) -> Self {
        Self {
            tenant,
            http,
            opened_sent: std::cell::Cell::new(0),
            opened_taken: std::cell::Cell::new(0),
            rule_sent: std::cell::Cell::new(0),
            sent_elsewhere: std::cell::Cell::new(false),
        }
    }

    /// The tenant is open: what it accepts from now on is a rule's.
    fn mark_opened(&self) {
        self.opened_sent.set(self.http.requests_sent());
        self.opened_taken.set(self.http.writes_taken());
        self.rule_sent.set(self.http.requests_sent());
    }

    /// A rule of the tenant begins: what was sent before is earlier rules'.
    fn rule_begins(&self) {
        self.rule_sent.set(self.http.requests_sent());
    }

    /// A request may leave for the tenant without `http` counting it (a
    /// plugin's call): from now on, the tenant may have taken a write.
    fn sends_elsewhere(&self) {
        self.sent_elsewhere.set(true);
    }
}

impl Sender<'_, '_> {
    /// A sender for one tenant's deploy: the run's options, its
    /// cancellation and its once-per-rule warnings, but an outcome of its
    /// own, which [`absorb`](Self::absorb) adds to the run's.
    fn fork(&self) -> Self {
        Self {
            cx: self.cx,
            workspace: self.workspace,
            compile: self.compile,
            runs: self.runs,
            wide: self.wide,
            tenants: self.tenants,
            persist: self.persist,
            failed: false,
            failures: Vec::new(),
            stopped_tenants: Vec::new(),
            warned: false,
            sentinel_warned: self.sentinel_warned,
            tip: self.tip,
            environment: self.environment.clone(),
            cancel: self.cancel.clone(),
            definitions: self.definitions,
            macros: self.macros,
            runtime: self.runtime.clone(),
            folds: self.folds,
        }
    }

    /// Adds the outcome of a tenant's sender ([`fork`](Self::fork)) after
    /// the run's.
    fn absorb(&mut self, tenant: Self) {
        self.failed |= tenant.failed;
        self.warned |= tenant.warned;
        self.failures.extend(tenant.failures);
        self.stopped_tenants.extend(tenant.stopped_tenants);
    }

    /// Whether the technique warnings of `key` (a rule, on a platform) are
    /// to be logged: the first time only, whichever tenant asks.
    fn warn_once(&self, key: String) -> bool {
        self.sentinel_warned
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .insert(key)
    }

    /// Each tenant's deploy, `unit`, at most `at_once` tenants at a time
    /// (#1940): each on its own sender and log ([`fork`](Self::fork),
    /// [`DeployLog::fork`]), on a thread of its own when several run, whose
    /// results and outcome are added to the run's in the order of `batches`
    /// once every tenant ended, whatever order they ended in. Only the lines
    /// each prints as its rules end may interleave. A tenant that stops the
    /// run (an interrupt) starts no tenant after it; the first stop in the
    /// order of `batches` is returned.
    fn tenants<'b, 'l>(
        &mut self,
        at_once: usize,
        batches: &'b [Batch],
        log: &mut DeployLog<'l>,
        unit: impl Fn(&mut Self, &'b Batch, &mut DeployLog<'l>) -> Result<(), Raised> + Sync,
    ) -> Result<(), Raised> {
        let at_once = if crate::threads::AVAILABLE {
            at_once.min(batches.len())
        } else {
            1
        };
        if at_once <= 1 {
            for batch in batches {
                let mut sender = self.fork();
                let mut tenant_log = log.fork();
                let outcome = unit(&mut sender, batch, &mut tenant_log);
                self.absorb(sender);
                log.merge(tenant_log);
                outcome?;
            }
            return Ok(());
        }
        // Each row says its tenant: its header again whenever the row
        // before it was another tenant's.
        log.interleave();
        let next = std::sync::atomic::AtomicUsize::new(0);
        let stopped = std::sync::atomic::AtomicBool::new(false);
        type Ended<'s, 'c, 'l> = (Sender<'s, 'c>, DeployLog<'l>, Result<(), Raised>);
        let ended: Vec<std::sync::Mutex<Option<Ended<'_, '_, 'l>>>> = batches
            .iter()
            .map(|_| std::sync::Mutex::new(None))
            .collect();
        // The run's log lines go where the calling thread's go.
        let dispatch = tracing::dispatcher::get_default(Clone::clone);
        let panicked = {
            let (run, run_log, unit) = (&*self, &*log, &unit);
            let (next, stopped, ended, dispatch) = (&next, &stopped, &ended, &dispatch);
            std::thread::scope(|scope| {
                let workers: Vec<_> = (0..at_once)
                    .map(|_| {
                        scope.spawn(move || {
                            tracing::dispatcher::with_default(dispatch, || {
                                use std::sync::atomic::Ordering;
                                // The next tenant in plan order, until none
                                // is left or one stopped the run.
                                while !stopped.load(Ordering::SeqCst) {
                                    let at = next.fetch_add(1, Ordering::SeqCst);
                                    let (Some(batch), Some(slot)) =
                                        (batches.get(at), ended.get(at))
                                    else {
                                        break;
                                    };
                                    let mut sender = run.fork();
                                    let mut tenant_log = run_log.fork();
                                    // A panic stops the run as it did one
                                    // tenant after another: no tenant starts
                                    // after it, and it is raised again on
                                    // the calling thread with its trace.
                                    let outcome = match crate::app::catch_panic(|| {
                                        unit(&mut sender, batch, &mut tenant_log)
                                    }) {
                                        Ok(outcome) => outcome,
                                        Err(caught) => {
                                            stopped.store(true, Ordering::SeqCst);
                                            return Some(caught);
                                        }
                                    };
                                    if let Err(raised) = &outcome {
                                        // Only an interrupt leaves a unit:
                                        // the tenants in flight go on.
                                        debug_assert_eq!(raised.stops, Stops::Run, "{raised:?}");
                                        stopped.store(true, Ordering::SeqCst);
                                    }
                                    *slot
                                        .lock()
                                        .unwrap_or_else(std::sync::PoisonError::into_inner) =
                                        Some((sender, tenant_log, outcome));
                                }
                                None
                            })
                        })
                    })
                    .collect();
                let mut panicked = None;
                for worker in workers {
                    let caught = worker.join().unwrap_or_else(|payload| {
                        Some(crate::app::CaughtPanic::from_payload(payload))
                    });
                    if let Some(caught) = caught {
                        panicked.get_or_insert(caught);
                    }
                }
                panicked
            })
        };
        if let Some(caught) = panicked {
            caught.resume();
        }
        let mut stop = Ok(());
        for slot in ended {
            let Some((sender, tenant_log, outcome)) = slot
                .into_inner()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
            else {
                continue;
            };
            self.absorb(sender);
            log.merge(tenant_log);
            if stop.is_ok() {
                stop = outcome;
            }
        }
        stop
    }
}

/// The two platforms whose deployer records each rule's id in the deployment
/// state and sends the rules a tenant's `with_state` batch holds: SentinelOne
/// and CrowdStrike (which signs in once before any rule).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StatePlatform {
    SentinelOne,
    Crowdstrike,
}

impl StatePlatform {
    /// The platform's identifier.
    const fn id(self) -> &'static str {
        match self {
            Self::SentinelOne => "sentinel_one",
            Self::Crowdstrike => "crowdstrike",
        }
    }
}

use opentide_compile::state_plan::Planned;

impl<'c> Sender<'_, 'c> {
    /// Runs *work* on the process's runtime, with Ctrl-C watched.
    fn block<T>(
        &self,
        work: impl std::future::Future<Output = Result<T, ConnectorError>>,
    ) -> Result<T, ConnectorError> {
        if let Err(message) = &self.runtime {
            return Err(ConnectorError::Crashed {
                platform: String::new(),
                tenant: String::new(),
                message: message.to_string(),
            });
        }
        let cancel = &self.cancel;
        let interrupted = self.cx.interrupted;
        // The process's runtime (#1558), driven from this thread.
        opentide_connectors::runtime::block_on(watched(work, cancel, interrupted)).unwrap_or_else(
            |message| {
                Err(ConnectorError::Crashed {
                    platform: String::new(),
                    tenant: String::new(),
                    message: message.to_string(),
                })
            },
        )
    }

    /// *platform*'s deployer, the one the registry holds: what the run sends
    /// through, whatever the platform.
    fn deployer(&self, platform: &str) -> Result<&'c dyn Deployer, Raised> {
        self.cx
            .registry
            .get(platform)
            .and_then(opentide_connectors::Platform::deployer)
            .ok_or_else(|| Raised::new(format!("Cannot find a deployment engine for {platform}")))
    }

    fn context<'a>(&'a self, connection: &'a Connection) -> TenantContext<'a> {
        TenantContext {
            tenant: &connection.tenant,
            http: &connection.http,
            cancel: &self.cancel,
        }
    }

    /// The tenant's connection: one client per tenant. A plugin's tenant must
    /// have every `$NAME` of its setup set, since no built-in check names the
    /// keys a plugin reads; a built-in platform's is counted
    /// ([`Resolve::Counting`]).
    fn connect(&self, platform: &str, batch: &Batch) -> Result<Connection, Raised> {
        let mode = if crate::plugins::is_plugin(platform) {
            Resolve::Required
        } else {
            Resolve::Counting
        };
        let (tenant, http) = opentide_connectors::deploy_connection(
            platform,
            &batch.tenant.name,
            &batch.tenant.setup,
            &self.environment,
            mode,
            self.cx.proxy,
        )
        .map_err(|error| Raised::new(error.to_string()))?;
        Ok(Connection::new(tenant, http))
    }

    /// The tenants' batches of *uuids*.
    fn batches(&self, platform: &str, uuids: &[String]) -> Result<Vec<Batch>, Raised> {
        let refs: Vec<&opentide_compile::config::Tenant> =
            plan::tenants(self.compile.config, &PlatformKey::new(platform))
                .iter()
                .filter(|table| self.tenants.is_empty() || self.tenants.contains(&table.name))
                .collect();
        batches(
            platform,
            uuids,
            &refs,
            self.runs,
            self.wide,
            self.workspace,
            self.compile,
        )
        .map_err(Raised::new)
    }

    /// One platform's deploy of the rules in *uuids*, by the run's strategies.
    /// A platform that is neither built in nor a plugin is refused (#1948).
    fn platform(
        &mut self,
        platform: &str,
        uuids: &[String],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let mut batches = self.batches(platform, uuids)?;
        self.refuse_dropped(platform, &mut batches, log);
        match PlatformId::parse(platform) {
            Some(PlatformId::Elastic) => self.elastic(&batches, log),
            Some(PlatformId::Sysdig) => self.sysdig(&batches, log),
            Some(PlatformId::Bitdefender) => self.bitdefender(&batches, log),
            Some(PlatformId::Exabeam) => self.exabeam(&batches, log),
            Some(PlatformId::Datadog) => self.datadog(&batches, log),
            Some(PlatformId::GoogleSecops) => self.google_secops(&batches, log),
            Some(PlatformId::Graylog) => self.graylog(&batches, log),
            Some(PlatformId::SentinelOne) => {
                self.with_state(StatePlatform::SentinelOne, platform, &batches, log)
            }
            Some(PlatformId::Crowdstrike) => {
                self.with_state(StatePlatform::Crowdstrike, platform, &batches, log)
            }
            Some(
                PlatformId::Sentinel
                | PlatformId::MicrosoftDefender
                | PlatformId::Splunk
                | PlatformId::CarbonBlackCloud
                | PlatformId::Harfanglab,
            ) => self.by_uuid(platform, &batches, log),
            // The plan leaves its rules out; a caller that asks anyway is told.
            Some(PlatformId::Rapid7) => Err(Raised::new(format!(
                "Cannot deploy to {platform}: opentide does not deploy to it yet"
            ))),
            None if crate::plugins::is_plugin(platform) => self.plugin(platform, &batches, log),
            None => Err(unknown_platform(platform)),
        }
    }

    /// Takes out of `batches`, as failed rows, each rule a platform that
    /// compiles no exclusion must not be sent to a tenant: an exclusion
    /// applies there and would be dropped
    /// ([`opentide_compile::exclusions::unsupported`]). A deletion compiles
    /// nothing and is sent.
    fn refuse_dropped(
        &mut self,
        platform: &str,
        batches: &mut Vec<Batch>,
        log: &mut DeployLog<'_>,
    ) {
        for batch in batches.iter_mut() {
            let tenant = batch.tenant.name.clone();
            batch.rules.retain(|sent| {
                let rule = &sent.rule;
                if matches!(
                    self.strategy_of(rule, platform),
                    Ok(StatusStrategy::Deletion)
                ) {
                    return true;
                }
                let Some(finding) = opentide_compile::exclusions::unsupported(
                    self.compile,
                    rule,
                    platform,
                    &tenant,
                ) else {
                    return true;
                };
                self.failed = true;
                log.refused(
                    platform,
                    &tenant,
                    &rule.uuid,
                    &rule.name,
                    &finding.to_string(),
                );
                false
            });
        }
        batches.retain(|batch| !batch.rules.is_empty());
    }

    /// Ends a rule's block. A failure fails the rule and the run, and the
    /// run goes on with the next rule; a failure of the tenant or the run
    /// is returned, to stop them.
    fn close(
        &mut self,
        log: &mut DeployLog<'_>,
        mut result: RuleResult,
        outcome: Result<(), Raised>,
    ) -> Result<(), Raised> {
        let Err(raised) = outcome else {
            log.finished(result);
            return Ok(());
        };
        result.fail(&raised.describe());
        log.finished(result);
        self.failed = true;
        match raised.stops {
            Stops::Rule => Ok(()),
            Stops::Tenant | Stops::Run => Err(raised),
        }
    }

    /// A tenant that cannot be used: the run fails, its rules not sent yet
    /// are not attempted, and the other tenants go on. An interrupt is
    /// returned, to stop the run. `on_a_rule`: the failure came on a rule,
    /// whose failed row already reports it.
    fn tenant_failed(
        &mut self,
        platform: &str,
        tenant: &str,
        log: &mut DeployLog<'_>,
        raised: Raised,
        on_a_rule: bool,
    ) -> Result<(), Raised> {
        if raised.stops == Stops::Run {
            return Err(raised);
        }
        let error = raised.error();
        tracing::error!(
            platform,
            tenant,
            error = error.as_str(),
            critical = true,
            "tenant_deployment_failed"
        );
        if on_a_rule {
            self.stop_tenant(platform, tenant, log);
        } else {
            self.unused(platform, tenant, log, &error, raised.cause);
        }
        Ok(())
    }

    /// A tenant that failed before any rule was sent to it: the run fails,
    /// and every rule of the tenant is `not attempted`, the one it failed
    /// on included (#1701).
    fn unused(
        &mut self,
        platform: &str,
        tenant: &str,
        log: &mut DeployLog<'_>,
        error: &str,
        cause: Option<TenantCause>,
    ) {
        self.unusable(platform, Some(tenant), error, cause);
        log.unreached_on(
            platform,
            tenant,
            RowStatus::NotAttempted,
            &format!("not attempted: tenant {tenant} failed"),
        );
    }

    /// Whether a failure of the tenant on a rule came before the tenant took
    /// anything, so before any rule was sent (#1701): no write the rule's
    /// requests made may have been taken (none left, or the tenant refused
    /// it, [`HttpClient::writes_taken`]), no earlier rule of the tenant sent
    /// a request since it was opened, and none was deployed. Its connection
    /// or its credentials, resolved on that first rule's first requests,
    /// failed: the platforms with no sign-in of their own reach the tenant
    /// first with a rule's own request. A write that left and may have
    /// landed (no answer, a dropped connection, a 5xx) keeps the rule
    /// `failed`. A platform plugin's requests are not counted, so once the
    /// plugin was called for a rule its tenant may have taken it: only its
    /// `open` can fail before any rule.
    fn before_any_rule(
        &self,
        connection: &Connection,
        platform: &str,
        tenant: &str,
        log: &DeployLog<'_>,
    ) -> bool {
        !self.interrupted()
            && !connection.sent_elsewhere.get()
            && connection.http.writes_taken() == connection.opened_taken.get()
            && connection.rule_sent.get() == connection.opened_sent.get()
            && !log.deployed_on(platform, tenant)
    }

    /// [`before_any_rule`](Self::before_any_rule) for a raised failure that
    /// stops the tenant: when it came before any rule, the tenant is
    /// reported as one that could not be used, and `true` is returned.
    fn raised_before_any_rule(
        &mut self,
        connection: &Connection,
        platform: &str,
        tenant: &str,
        log: &mut DeployLog<'_>,
        outcome: &Result<(), Raised>,
    ) -> bool {
        let Err(raised) = outcome else {
            return false;
        };
        if raised.stops != Stops::Tenant || !self.before_any_rule(connection, platform, tenant, log)
        {
            return false;
        }
        let error = raised.error();
        tracing::error!(
            platform,
            tenant,
            error = error.as_str(),
            critical = true,
            "tenant_deployment_failed"
        );
        self.unused(platform, tenant, log, &error, raised.cause);
        true
    }

    /// A tenant that failed on a rule, whose failed row and log line already
    /// report it: the run fails, the tenant counts as stopped (a platform
    /// none of whose tenants deployed is not in `deployed`), and its rules
    /// not sent yet are not attempted.
    fn stop_tenant(&mut self, platform: &str, tenant: &str, log: &mut DeployLog<'_>) {
        self.failed = true;
        self.stopped_tenants
            .push((platform.to_owned(), tenant.to_owned()));
        log.unreached_on(
            platform,
            tenant,
            RowStatus::NotAttempted,
            &format!("not attempted: tenant {tenant} failed"),
        );
    }

    /// Records a tenant (or a platform) that could not deploy: the run fails.
    /// *cause*: why the tenant failed ([`Unusable::cause`]).
    fn unusable(
        &mut self,
        platform: &str,
        tenant: Option<&str>,
        error: &str,
        cause: Option<TenantCause>,
    ) {
        self.failed = true;
        if let Some(tenant) = tenant {
            self.stopped_tenants
                .push((platform.to_owned(), tenant.to_owned()));
        }
        self.failures.push(Unusable {
            platform: platform.to_owned(),
            tenant: tenant.map(str::to_owned),
            error: bounded(error),
            cause,
        });
    }

    /// Whether the run was interrupted (Ctrl-C, or the MCP client's cancel).
    fn interrupted(&self) -> bool {
        self.cancel.is_cancelled() || (self.cx.interrupted)()
    }

    /// The tenant's connection, or `None` when it cannot be made: the tenant
    /// failed, and the run goes on. An interrupted run stops here, before
    /// the next tenant.
    fn connect_or_fail(
        &mut self,
        platform: &str,
        batch: &Batch,
        log: &mut DeployLog<'_>,
    ) -> Result<Option<Connection>, Raised> {
        if self.interrupted() {
            return Err(Raised::new("interrupted").stopping(Stops::Run));
        }
        match self.connect(platform, batch) {
            Ok(connection) => Ok(Some(connection)),
            Err(raised) => {
                // Making a connection sends nothing: its failure is the tenant's.
                let raised = raised.stopping(Stops::Tenant);
                self.tenant_failed(platform, &batch.tenant.name, log, raised, false)?;
                Ok(None)
            }
        }
    }

    /// The tenant's connection, opened by *deployer* before its first rule
    /// ([`Deployer::open`]: its credentials resolved, its sign-in made), or
    /// `None` when either fails: the tenant failed before any rule was
    /// sent, each of its rules `not attempted`, and the run goes on.
    fn open_or_fail(
        &mut self,
        platform: &str,
        batch: &Batch,
        log: &mut DeployLog<'_>,
        deployer: &dyn Deployer,
    ) -> Result<Option<Connection>, Raised> {
        let Some(connection) = self.connect_or_fail(platform, batch, log)? else {
            return Ok(None);
        };
        let opened = self
            .block(async { Ok(deployer.open(self.context(&connection)).await) })
            .map_err(DeployError::from)
            .and_then(|opened| opened);
        if let Err(failed) = opened {
            let raised = scoped(failed, |error| raised(&error));
            // An interrupt stops the run; anything else, the tenant.
            let stops = if raised.stops == Stops::Run {
                Stops::Run
            } else {
                Stops::Tenant
            };
            self.tenant_failed(
                platform,
                &batch.tenant.name,
                log,
                raised.stopping(stops),
                false,
            )?;
            return Ok(None);
        }
        connection.mark_opened();
        Ok(Some(connection))
    }

    /// [`open_or_fail`](Self::open_or_fail) through [`Deployer::begin`]: the
    /// tenant is opened and its run state made (Sysdig's one policy listing,
    /// whose tenant policy checks fail the tenant before any write). `None`
    /// when either fails: each rule of the tenant is `not attempted`.
    fn begin_or_fail(
        &mut self,
        platform: &str,
        batch: &Batch,
        log: &mut DeployLog<'_>,
        deployer: &dyn Deployer,
    ) -> Result<Option<(Connection, opentide_connectors::connector::TenantState)>, Raised> {
        let Some(connection) = self.connect_or_fail(platform, batch, log)? else {
            return Ok(None);
        };
        let begun = self
            .block(async { Ok(deployer.begin(self.context(&connection)).await) })
            .map_err(DeployError::from)
            .and_then(|begun| begun);
        match begun {
            Ok(state) => {
                connection.mark_opened();
                Ok(Some((connection, state)))
            }
            Err(failed) => {
                let raised = scoped(failed, |error| raised(&error));
                let stops = if raised.stops == Stops::Run {
                    Stops::Run
                } else {
                    Stops::Tenant
                };
                self.tenant_failed(
                    platform,
                    &batch.tenant.name,
                    log,
                    raised.stopping(stops),
                    false,
                )?;
                Ok(None)
            }
        }
    }

    /// The run fails, and the rule says why.
    fn rule_error(&mut self, result: &mut RuleResult, message: &str) {
        self.failed = true;
        result.fail(message);
    }

    fn strategy_of(
        &self,
        rule: &opentide_compile::Rule,
        platform: &str,
    ) -> Result<StatusStrategy, Raised> {
        let status = rule
            .block(platform)
            .and_then(opentide_compile::deploy::status)
            .unwrap_or_default();
        self.compile
            .statuses
            .strategy(&status)
            .map_err(|error| Raised::new(error.to_string()))
    }

    /// `report_failure`: a coded refusal of one rule on one tenant.
    fn report_failure(&mut self, error: &StateError, uuid: &str, platform: &str, tenant: &str) {
        let tenant = tenant.trim();
        if WARNING_CODES.contains(&error.code) {
            self.warned = true;
            tracing::warn!(
                detail = error.message.as_str(),
                code = error.code,
                uuid,
                platform,
                tenant,
                "{}",
                error.code
            );
            return;
        }
        self.failed = true;
        tracing::error!(
            detail = error.message.as_str(),
            code = error.code,
            uuid,
            platform,
            tenant,
            "{}",
            error.code
        );
    }

    /// Whether this run reads and writes the inflight id record: a pull or
    /// merge request run that does not persist state. Every binding it
    /// reads is the one it sees ([`opentide_workspace::state::inflight::seen_id`]).
    fn records(&self) -> bool {
        self.with_planning(|planning| planning.records_inflight())
    }

    /// *then* on what planning reads of the run
    /// ([`opentide_compile::state_plan`]): the workspace, the strategies, and
    /// the environment as text and as git reads it.
    fn with_planning<R>(
        &self,
        then: impl FnOnce(&opentide_compile::state_plan::Settings<'_>) -> R,
    ) -> R {
        let text = |name: &str| self.cx.env.get(name).map(str::to_owned);
        let os = self.cx.env.os_lookup();
        let adopting = |platform: &str| self.adopts_by_marker(platform);
        then(&opentide_compile::state_plan::Settings {
            root: self.workspace.root(),
            runs: self.runs,
            persist: self.persist,
            env: &text,
            os_env: &os,
            adopting: &adopting,
            peers: &|platform, tenant| {
                release_peers(self.compile.config, platform, tenant, self.cx.env)
            },
            deployed_on: &|uuid, platform, tenants| {
                let place = (self.workspace, self.cx.env);
                (self.tip).deployed_on(place, self.compile, (uuid, platform, tenants))
            },
        })
    }

    /// Why a pull or merge request run must not create a name-keyed entry
    /// (*what*, recorded under `.opentide/inflight/<dir>/`) on *tenant*: its
    /// CI metadata names no change, so the entry could not be recorded, and
    /// with no marker to find it by, its next run would refuse it as taken
    /// (`deployment_state_unpersisted`). `None` in any other run.
    pub(super) fn unrecordable(
        &self,
        tenant: &str,
        what: &str,
        dir: &str,
    ) -> Option<(&'static str, String)> {
        (self.with_planning(|planning| planning.records_inflight())
            && self.named_change().is_none())
        .then(|| {
            (
                "deployment_state_unpersisted",
                format!(
                    "a create of a {what} on tenant {tenant:?} in this pull or merge request run \
                     cannot be recorded: the run's CI metadata names no change, so nothing can \
                     be written to .opentide/inflight/{dir}/{tenant}.json, and the next run \
                     could not tell the entry from one a person made. The create was refused \
                     before any vendor call. Run the job on the pull or merge request event, \
                     or set INFLIGHT_CHANGE_JSON."
                ),
            )
        })
    }

    /// The pull or merge request whose inflight id record *rule*'s bindings
    /// go to (deployment-state 1.23, "Where a binding is recorded"): set on a
    /// pull or merge request run that does not persist state and whose CI
    /// metadata names the change; `None` otherwise, and the shard is written
    /// as before.
    fn inflight_change(
        &self,
        rule: &opentide_compile::Rule,
    ) -> Option<opentide_workspace::state::inflight::Change> {
        use opentide_compile::generate::inflight;
        self.change_at(inflight::object_version(rule.node.node()))
    }

    /// This pull or merge request run's change for a name-keyed inflight
    /// record: no `version`, as an entry has no opentide
    /// `metadata.version` (deployment-state "Name-keyed state in pull
    /// requests"). `None` in a run that records no inflight state.
    pub(super) fn named_change(&self) -> Option<opentide_workspace::state::inflight::Change> {
        self.change_at(0)
    }

    /// The change of this run at *version* (none below 1), when it records
    /// inflight state.
    fn change_at(&self, version: i64) -> Option<opentide_workspace::state::inflight::Change> {
        use opentide_compile::generate::inflight;
        if !self.with_planning(|planning| planning.records_inflight()) {
            return None;
        }
        let text = |name: &str| self.cx.env.get(name).map(str::to_owned);
        let ci = opentide_compile::git::ci(&text);
        let event = self
            .cx
            .env
            .get("GITHUB_EVENT_PATH")
            .filter(|path| !path.is_empty())
            .and_then(|path| std::fs::read_to_string(path).ok());
        let recorded_at = jiff::Timestamp::now()
            .to_zoned_datetime(jiff::tz::TimeZone::UTC)
            .strftime("%Y-%m-%dT%H:%M:%S+00:00")
            .to_string();
        let meta = inflight::change(&text, ci, "", event.as_deref(), &recorded_at);
        inflight::pull_request(&meta).map(|pull| pull.change(version, &recorded_at))
    }

    /// Whether *platform*'s deployer finds a rule by its opentide marker
    /// before it creates one (#4228): its registered platform says so
    /// ([`opentide_connectors::Platform::adopts_by_marker`]), a plugin never.
    fn adopts_by_marker(&self, platform: &str) -> bool {
        self.cx
            .registry
            .get(platform)
            .is_some_and(opentide_connectors::connector::adopts)
    }

    /// Why a rule whose remote copy is gone must not be created again: the
    /// deployment state is ignored by git, or this run does not persist it.
    fn recreate_refusal(&self, uuid: &str, platform: &str, tenant: &str) -> Option<StateError> {
        self.with_planning(|planning| planning.recreate_refusal(uuid, platform, tenant))
    }

    /// `plan_external_id`: create, update or delete from the shard alone, a
    /// shard git ignores warned about.
    fn plan_external_id(
        &mut self,
        uuid: &str,
        platform: &str,
        tenant: &str,
        release_tenant: bool,
        strategy: StatusStrategy,
    ) -> Result<Planned, StateError> {
        if let Some(refusal) = self.folds.refusal(uuid) {
            return Err(refusal);
        }
        let planning = self.with_planning(|planning| {
            planning.plan(&OsFs, uuid, platform, tenant, release_tenant, strategy)
        })?;
        if let Some(rule) = &planning.ignored {
            self.warned = true;
            tracing::warn!(
                detail = deploy_state::ignored_message(rule).as_str(),
                code = "deployment_state_ignored",
                object_uuid = uuid,
                platform,
                tenant,
                "deployment_state_ignored"
            );
        }
        Ok(planning.action)
    }

    /// Every rule planned, checked before the client is built.
    fn screen<'b>(
        &mut self,
        platform: &str,
        batch: &'b Batch,
        log: &mut DeployLog<'_>,
    ) -> Vec<(&'b opentide_compile::Rule, Planned)> {
        let mut planned = Vec::new();
        for sent in &batch.rules {
            let rule = &sent.rule;
            let Ok(strategy) = self.strategy_of(rule, platform) else {
                continue;
            };
            let release_tenant = opentide_compile::plan::Tenant::from_config(&batch.table)
                .strategies
                .contains(&StatusStrategy::Release);
            match self.plan_external_id(
                &rule.uuid,
                platform,
                &batch.tenant.name,
                release_tenant,
                strategy,
            ) {
                Ok(action) => planned.push((rule, action)),
                Err(error) => {
                    self.report_failure(&error, &rule.uuid, platform, &batch.tenant.name);
                    if WARNING_CODES.contains(&error.code) {
                        log.skipped(
                            platform,
                            &batch.tenant.name,
                            &rule.uuid,
                            &rule.name,
                            &error.message,
                        );
                    } else {
                        log.refused(
                            platform,
                            &batch.tenant.name,
                            &rule.uuid,
                            &rule.name,
                            &error.message,
                        );
                    }
                }
            }
        }
        planned
    }

    /// What writing a rule's deployment state came to, rendered on the rule:
    /// the id recorded is said, a refusal fails the rule. `no_id` is the
    /// platform's words for a create that gave none.
    fn render_effect(
        &mut self,
        result: &mut RuleResult,
        (platform, tenant): (&str, &str),
        effect: Option<StateEffect>,
        no_id: &dyn Fn() -> String,
    ) {
        match effect {
            None | Some(StateEffect::Forgotten) => {}
            // Not a warning (#3455): the id is on the rule's row, which the
            // log prints as the rule finishes, and in the event at info.
            Some(StateEffect::Recorded(stored)) => {
                tracing::info!(
                    uuid = result.id.as_str(),
                    platform,
                    tenant = tenant.trim(),
                    external_id = stored.as_str(),
                    "external_id_recorded"
                );
                result.external_id = Some(stored);
            }
            Some(StateEffect::Refused(error)) => {
                self.report_failure(&error, &result.id.clone(), platform, tenant);
                result.fail(&error.message);
            }
            // A create must give its id: without it the rule cannot be
            // updated or deleted later.
            Some(StateEffect::NoId) => self.rule_error(result, &no_id()),
            Some(StateEffect::NotANumber(id)) => self.rule_error(
                result,
                &format!(
                    "{} created the rule with an id that is not a number: {id}",
                    render::rendering_of(platform).product
                ),
            ),
        }
    }

    /// The rule's id removed from deployment state (a retired rule), its
    /// refusal reported on the rule.
    fn forget(&mut self, result: &mut RuleResult, platform: &str, tenant: &str) {
        let target = StateTarget {
            fs: &OsFs,
            root: self.workspace.root(),
            uuid: &result.id,
            platform,
            tenant,
            // A retirement deletes through the shard's binding, which only a
            // run that may delete it reaches (row 3c, `unless_kept`).
            change: None,
            beside: &[],
            pending: None,
        };
        let effect = apply_state(&target, &StateChange::Forget);
        self.render_effect(result, (platform, tenant), effect, &String::new);
    }

    /// SentinelOne and CrowdStrike: each rule planned
    /// from deployment state, then created (its id recorded), updated or
    /// deleted (its id forgotten).
    fn with_state(
        &mut self,
        kind: StatePlatform,
        platform: &str,
        batches: &[Batch],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        self.tenants(TENANTS_AT_ONCE, batches, log, |sender, batch, log| {
            sender.with_state_tenant(kind, platform, batch, log)
        })
    }

    /// One tenant's rules of [`with_state`](Self::with_state).
    fn with_state_tenant(
        &mut self,
        kind: StatePlatform,
        platform: &str,
        batch: &Batch,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let planned = self.screen(platform, batch, log);
        if planned.is_empty() {
            return Ok(());
        }
        // The platform's deployer opens the tenant: its credentials resolved
        // and, for CrowdStrike, its token taken once, so a tenant that refuses
        // them fails before any rule is sent.
        let deployer = self.deployer(platform)?;
        let Some(connection) = self.open_or_fail(platform, batch, log, deployer)? else {
            return Ok(());
        };
        self.run_tenant(
            platform,
            &batch.tenant.name,
            &connection,
            deployer,
            planned,
            log,
            false,
            &mut |sender, connection, log, (rule, action)| {
                sender.state_prepare(kind, platform, batch, connection, rule, action, log)
            },
        )
    }

    /// One rule's request, compiled for the tenant, and the rule reported
    /// when it has none.
    #[expect(
        clippy::too_many_arguments,
        reason = "one rule's request: the platform's kind, its tenant's batch and connection, the rule and its action"
    )]
    fn state_prepare(
        &mut self,
        kind: StatePlatform,
        platform: &str,
        batch: &Batch,
        connection: &Connection,
        rule: &opentide_compile::Rule,
        action: &Planned,
        log: &mut DeployLog<'_>,
    ) -> Result<Prep, Raised> {
        let tenant = batch.tenant.name.as_str();
        let result = RuleResult::new(platform, Some(tenant), &rule.uuid, &rule.name);
        match self.state_request(kind, &batch.table, &connection.tenant, rule, action) {
            Ok(request) => Ok(Prep::Send(Box::new(Outgoing {
                result,
                request,
                stored: match action {
                    Planned::Create | Planned::Adopt => None,
                    Planned::Update(id) | Planned::Delete(id) => Some(id.clone()),
                },
                refusal: None,
                absent_on_not_found: false,
                names_rule: false,
                verb: action_verb(action),
            }))),
            Err(raised) => {
                let outcome = Err(raised);
                if self.raised_before_any_rule(connection, platform, tenant, log, &outcome) {
                    return Ok(Prep::Stop);
                }
                if let Err(raised) = self.close(log, result, outcome) {
                    self.tenant_failed(platform, tenant, log, raised, true)?;
                    return Ok(Prep::Stop);
                }
                Ok(Prep::Next)
            }
        }
    }

    /// One rule's request, compiled for the tenant. `Err` is a rule that does
    /// not compile.
    fn state_request(
        &self,
        kind: StatePlatform,
        table: &opentide_compile::config::Tenant,
        tenant: &Tenant,
        rule: &opentide_compile::Rule,
        action: &Planned,
    ) -> Result<opentide_connectors::connector::DeployRequest, Raised> {
        use opentide_compile::compiler::{Compiler, Crowdstrike, SentinelOne};
        let compile_error = |error: opentide_compile::rule::CompileError| {
            Raised::new(format!("Rule {} ({}): {error}", rule.uuid, rule.name))
        };
        // The body the dry run shows in its create or update write.
        let table = resolved_table(table, tenant).map_err(|e| unset_variable(&e))?;
        let strategy = self.strategy_of(rule, kind.id())?;
        match kind {
            StatePlatform::SentinelOne => {
                SentinelOne::compile(self.compile, rule, &table).map(|compiled| {
                    opentide_connectors::deploy::sentinel_one_request(
                        rule,
                        action,
                        strategy,
                        &SentinelOne::body(&compiled),
                    )
                })
            }
            StatePlatform::Crowdstrike => {
                Crowdstrike::compile(self.compile, rule, &table).map(|compiled| {
                    opentide_connectors::deploy::crowdstrike_request(
                        rule,
                        action,
                        strategy,
                        &Crowdstrike::body(&compiled),
                    )
                })
            }
        }
        .map_err(compile_error)
    }
}

/// The path the rule's state shard is written to, for messages and tests.
pub fn shard_path(workspace: &Path, uuid: &str) -> PathBuf {
    deploy_state::state_dir(workspace).join(format!(
        "{}.json",
        deploy_state::canonical(uuid).unwrap_or_else(|| uuid.to_owned())
    ))
}

use opentide_connectors::deploy::operation_of;

#[cfg(test)]
mod tests {
    use super::log::{header_line, result_line, verb};
    use super::plugin::plugin_raised;
    use super::*;
    use opentide_connectors::connector::{DeployFailure, DeployScope};

    /// Every `action` a deploy result row can carry (`DONE` and `VERBS` name
    /// them all; a row's action is a plan's action or `unchanged`) is in the
    /// `RuleOutcome.action` enum that `opentide --json commands` publishes
    /// for `deploy`, so a consumer validating `deploy --json` against it
    /// accepts every row (#1711).
    #[test]
    fn every_action_a_result_row_can_carry_is_in_the_published_schema() {
        let defs = crate::schemas::Schemas::load().defs();
        let allowed: Vec<&str> = defs
            .get("RuleOutcome")
            .and_then(|outcome| outcome.get("properties"))
            .and_then(|properties| properties.get("action"))
            .and_then(|action| action.get("anyOf"))
            .and_then(Json::as_array)
            .and_then(|variants| variants.iter().find_map(|variant| variant.get("enum")))
            .and_then(Json::as_array)
            .expect("RuleOutcome.action is an enum")
            .iter()
            .filter_map(Json::as_str)
            .collect();
        let emitted = DONE
            .iter()
            .map(|(action, _)| *action)
            .chain(VERBS.iter().map(|(action, _)| *action))
            .chain([UNCHANGED]);
        for action in emitted {
            assert!(
                allowed.contains(&action),
                "a deploy row's action `{action}` is not in RuleOutcome.action ({allowed:?}) in data/output-schemas.json"
            );
        }
    }

    /// A failure a `Deployer` builds itself has no connector error: its
    /// scope still says what stops (a Rust plugin's own tenant failure),
    /// whatever the connector error the arm reads its words from.
    #[test]
    fn a_deployers_own_tenant_failure_stops_the_tenant() {
        let tenant = DeployError::tenant(DeployFailure::new("acme_key_refused", "no"));
        assert_eq!(scoped(tenant, |error| raised(&error)).stops, Stops::Tenant);
        let rule = DeployError::rule(DeployFailure::new("acme_rule_refused", "no"));
        assert_eq!(scoped(rule, |error| raised(&error)).stops, Stops::Rule);
        // An interrupt stays the run's.
        let cancelled = DeployError::from(ConnectorError::Cancelled);
        assert_eq!(scoped(cancelled, |error| raised(&error)).stops, Stops::Run);
    }

    /// A connector error stops what the SDK's `DeployError` says it fails:
    /// the platforms whose arm reads a connector error (`raised`) stop the
    /// tenant exactly when the SDK reports the tenant's failure.
    #[test]
    fn a_connector_error_stops_what_the_sdk_says_it_fails() {
        let (p, t) = (String::from("p"), String::from("t"));
        let every = [
            ConnectorError::Unreachable {
                platform: p.clone(),
                tenant: t.clone(),
                address: String::new(),
                reason: String::new(),
            },
            ConnectorError::Timeout {
                platform: p.clone(),
                tenant: t.clone(),
                address: String::new(),
                seconds: 1,
            },
            ConnectorError::Answer {
                status: None,
                platform: p.clone(),
                tenant: t.clone(),
                address: String::new(),
                reason: String::new(),
            },
            ConnectorError::Setup {
                platform: p.clone(),
                tenant: t.clone(),
                message: String::new(),
            },
            ConnectorError::MissingCredential {
                platform: p.clone(),
                tenant: t.clone(),
                key: String::new(),
                variable: String::new(),
            },
            ConnectorError::Crashed {
                platform: p.clone(),
                tenant: t.clone(),
                message: String::new(),
            },
            ConnectorError::refused(&p, &t, None, "no", None),
            ConnectorError::Authentication {
                status: None,
                platform: p.clone(),
                tenant: t.clone(),
                message: String::new(),
                detail: None,
            },
            ConnectorError::QueryTimedOut {
                platform: p.clone(),
                tenant: t.clone(),
                message: String::new(),
                detail: None,
                timeout: std::time::Duration::from_secs(1),
            },
            ConnectorError::Gateway {
                platform: p.clone(),
                tenant: t.clone(),
                message: String::new(),
                status: 502,
            },
            ConnectorError::Cancelled,
            ConnectorError::NetworkUnavailable {
                platform: p.clone(),
                tenant: t.clone(),
            },
        ];
        for error in every {
            let stops = raised(&error).stops;
            let shown = format!("{error:?}");
            let scope = DeployError::from(error).scope;
            assert_eq!(
                stops == Stops::Rule,
                scope == DeployScope::Rule,
                "{shown}: the CLI stops {stops:?}, the SDK fails the {scope:?}"
            );
        }
    }

    fn result(status: RowStatus, action: &str, tenant: Option<&str>, id: &str) -> RuleResult {
        let mut result = RuleResult::new("elastic", tenant, id, "Rule");
        result.status = status;
        result.action = Some(action.to_owned());
        result.seconds = Some(0.0);
        result
    }

    /// A Splunk search macro and a Falco definition are counted apart from the
    /// rules, each once whatever the number of tenants it went to.
    #[test]
    fn the_outcome_line_counts_macros_and_definitions_apart_from_rules() {
        let splunk_macro = |tenant: &str, id: &str| {
            let mut row = result(RowStatus::Deployed, "create", Some(tenant), id);
            row.splunk_macro = Some(log::MacroRow {
                app: "search".to_owned(),
                arity: 0,
                callers: None,
            });
            row
        };
        let definition = |id: &str| {
            let mut row = result(RowStatus::Deployed, "update", Some("t"), id);
            row.definition = Some(log::Definition {
                kind: "list",
                append: false,
                referrers: None,
            });
            row
        };
        let rule = result(RowStatus::Deployed, "upsert", Some("t"), "r");
        let line = |results: &[RuleResult]| outcome_message(results, 0.0, false);
        assert_eq!(
            line(&[
                splunk_macro("t", "splunk_macro/search/a"),
                splunk_macro("t", "splunk_macro/search/b"),
                rule.clone(),
            ]),
            "Applied 1 rule and 2 macros to 1 tenant · 2 created, 1 created or updated · 0 failed, 0 not attempted · 0.0s"
        );
        assert!(
            line(&[
                splunk_macro("t", "splunk_macro/search/a"),
                splunk_macro("u", "splunk_macro/search/a"),
            ])
            .starts_with("Applied 1 macro to 2 tenants · "),
        );
        assert!(
            line(&[definition("macro/x/false"), definition("list/y/false")])
                .starts_with("Applied 2 Falco definitions to 1 tenant · "),
        );
        assert!(
            line(&[
                rule.clone(),
                splunk_macro("t", "splunk_macro/search/a"),
                definition("list/y/false"),
            ])
            .starts_with("Applied 1 rule, 1 macro and 1 Falco definition to 1 tenant · "),
        );
        // A macro that failed is not applied; a run that applied nothing
        // still says so in rules.
        let mut failed = splunk_macro("t", "splunk_macro/search/a");
        failed.status = RowStatus::Failed;
        assert!(line(&[failed]).starts_with("Applied 0 rules to 0 tenants · "));
    }

    #[test]
    fn the_outcome_line_counts_what_was_sent() {
        let results = vec![
            result(RowStatus::Deployed, "create", Some("t"), "a"),
            result(RowStatus::Deployed, "upsert", Some("t"), "b"),
            result(RowStatus::Failed, "upsert", Some("t"), "c"),
            result(RowStatus::NotAttempted, "upsert", Some("t"), "d"),
        ];
        assert_eq!(
            outcome_message(&results, 1.25, false),
            "Applied 2 rules to 1 tenant · 1 created, 1 created or updated · 1 failed, 1 not attempted · 1.2s"
        );
        assert_eq!(
            outcome_message(&results, 1.0, true),
            "Deployment failed · 1 created, 1 created or updated, 1 failed, 1 not attempted · 1.0s"
        );
        let refs: Vec<&RuleResult> = results.iter().collect();
        assert_eq!(counts_text(&refs), "2 deployed, 1 failed, 1 not attempted");
        let summary = run_summary(&results, 1, 1, 0.0);
        let keys: Vec<&str> = summary.keys().map(String::as_str).collect();
        assert_eq!(
            keys,
            [
                "create",
                "update",
                "upsert",
                "disable",
                "delete",
                "unchanged",
                "failed",
                "skipped",
                "not_attempted",
                "seconds",
                "platforms",
                "tenants"
            ]
        );
    }

    #[test]
    fn an_error_is_one_bounded_line() {
        assert_eq!(bounded("a\n  b\tc"), "a b c");
        let long = "x".repeat(500);
        let cut = bounded(&long);
        assert_eq!(cut.chars().count(), MAX_ERROR_LENGTH);
        assert!(cut.ends_with('…'));
    }

    #[test]
    fn a_failure_says_what_went_wrong_without_an_exception_class() {
        let splunk = Raised::new("Splunk answered HTTP 400 Bad Request: bad");
        assert_eq!(
            splunk.describe(),
            "Splunk answered HTTP 400 Bad Request: bad"
        );
        assert_eq!(splunk.error(), "Splunk answered HTTP 400 Bad Request: bad");
        assert_eq!(raised(&ConnectorError::Cancelled).describe(), "interrupted");
        // A refusal carries the tenant's own reason, not only the log line.
        let refused = ConnectorError::Refused {
            status: None,
            platform: "crowdstrike".into(),
            tenant: "lab".into(),
            message: "CrowdStrike refused the rule".into(),
            detail: Some("severity is out of range".into()),
        };
        assert_eq!(
            raised(&refused).error(),
            "CrowdStrike refused the rule: severity is out of range"
        );
        // A refused credential names the tenant.
        let denied = ConnectorError::Authentication {
            status: None,
            platform: "sentinel".into(),
            tenant: "soc".into(),
            message: "Cannot authenticate with the tenant configuration".into(),
            detail: None,
        };
        assert_eq!(
            raised(&denied).error(),
            "sentinel tenant 'soc': Cannot authenticate with the tenant configuration"
        );
        // A plugin's failure keeps the plugin API's documented type names.
        let refused = ConnectorError::Refused {
            status: None,
            platform: "acme".into(),
            tenant: "lab".into(),
            message: "Acme answered 422".into(),
            detail: None,
        };
        assert_eq!(
            plugin_raised(&refused).error(),
            "PlatformRefused: Acme answered 422"
        );
    }

    #[test]
    fn a_rule_line_pads_its_name_and_counts_its_place() {
        let mut ok = result(RowStatus::Deployed, "update", Some("t"), "a");
        ok.name = "Short".into();
        assert_eq!(
            result_line(&ok, 2, 10, 8, None).as_plain(),
            "  [ 2/10] ✓ updated   Short     0.0s"
        );
        let mut failed = result(RowStatus::Failed, "upsert", Some("t"), "a");
        failed.error =
            Some("one two three four five six seven eight nine ten eleven twelve".into());
        let wrapped = result_line(&failed, 1, 1, 4, Some(40)).as_plain();
        assert!(wrapped.contains('\n'), "{wrapped}");
        let skipped = result(RowStatus::NotAttempted, "upsert", None, "b");
        assert_eq!(verb(&skipped), "skipped");
        assert_eq!(
            header_line("sentinel", Some("prod"), Some(2)).as_plain(),
            "Deploying to sentinel / prod · 2 rules"
        );
        assert_eq!(
            header_line("sentinel", None, None).as_plain(),
            "Deploying to sentinel"
        );
    }

    /// `Lines` and `Context` print what tells two runs apart, not the sink,
    /// the environment or the registry.
    #[test]
    fn debug_shows_the_modes_and_places_and_nothing_else() {
        let sink: crate::logging::Sink = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let env = Env::from_pairs([("TOKEN".to_owned(), "hidden".to_owned())]);
        let registry = opentide_connectors::Registry::new();
        let cwd = std::path::Path::new("/ws/here");
        let cx = Context {
            repo: Some("/ws"),
            env: &env,
            cwd,
            proxy: None,
            interrupted: &|| false,
            now: jiff::Timestamp::UNIX_EPOCH,
            registry: &registry,
            lines: Lines {
                sink,
                console: Console {
                    colour: crate::render::text::Colour::None,
                    width: None,
                },
                silent: true,
                quiet: false,
                progress: false,
                terminal: false,
                live: None,
            },
            debug: false,
        };
        assert_eq!(
            format!("{:?}", cx.lines),
            "Lines { silent: true, quiet: false, .. }"
        );
        assert_eq!(
            format!("{cx:?}"),
            "Context { repo: Some(\"/ws\"), cwd: \"/ws/here\", .. }"
        );
    }

    /// The finished steps are printed for a live display only, and not under
    /// `--json` or `--quiet`.
    #[test]
    fn the_checklist_is_printed_for_a_live_display_alone() {
        #[derive(Clone, Default)]
        struct Out(std::sync::Arc<std::sync::Mutex<Vec<u8>>>);
        impl std::io::Write for Out {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0.lock().unwrap().extend_from_slice(bytes);
                Ok(bytes.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let printed = |live, silent, quiet| {
            let out = Out::default();
            let lines = Lines {
                sink: std::sync::Arc::new(std::sync::Mutex::new(out.clone())),
                console: Console {
                    colour: crate::render::text::Colour::None,
                    width: None,
                },
                silent,
                quiet,
                progress: false,
                terminal: true,
                live,
            };
            lines.checklist(&[Step::new("sentinel")]);
            String::from_utf8(out.0.lock().unwrap().clone()).unwrap()
        };
        let shown = printed(Some(80), false, false);
        assert!(shown.contains("sentinel"), "{shown:?}");
        assert_eq!(printed(None, false, false), "");
        assert_eq!(printed(Some(80), true, false), "");
        assert_eq!(printed(Some(80), false, true), "");
    }

    /// A run that records reads production's binding on the other tenant of
    /// a Sysdig backend as the tenant's own; one that persists state keeps
    /// each tenant's.
    #[test]
    fn a_recording_run_reads_the_backends_binding_as_its_tenants_own() {
        const UUID: &str = "00000000-0000-4000-8099-000000000001";
        let fs = opentide_workspace::MemoryFs::new();
        let tenant = |name: &str, strategies: &str| {
            format!(
                "[[tenants]]\nname = \"{name}\"\nstrategies = [{strategies}]\n[tenants.setup]\n\
                 url = \"https://s.invalid\"\napi_token = \"$SYSDIG_TOKEN\"\n"
            )
        };
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            format!(
                "[platform]\nenabled = true\n\n{}\n{}",
                tenant("prod", "\"RELEASE\""),
                tenant("stage", "\"PREVIEW\"")
            ),
        );
        fs.write(
            format!("/ws/.opentide/states/deployment/{UUID}.json"),
            format!(
                "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"sysdig\": {{\"prod\": \
                 {{\"id\": \"42\", \"name\": \"R\", \"policies\": []}}}}}}, \
                 \"schema\": \"deployment.state::1.0\"}}"
            ),
        );
        let workspace = opentide_workspace::Workspace::open(
            std::sync::Arc::new(fs),
            opentide_workspace::Options {
                roots: opentide_workspace::RootOptions {
                    repo: Some("/ws".into()),
                    cwd: "/ws".into(),
                    ..Default::default()
                },
            },
        )
        .expect("the workspace opens");
        let env = Env::from_pairs([("SYSDIG_TOKEN".to_owned(), "t".to_owned())]);
        let config = &workspace.configuration().resolved;
        let owned =
            opentide_compile::Owned::new(&opentide_schema::vocab::Vocabularies::bundled(), config)
                .expect("the configuration reads");
        let bound = |records: bool| {
            let shard = opentide_workspace::state::shard::Shard::load(
                workspace.fs().as_ref(),
                workspace.root(),
                UUID,
            )
            .expect("the shard reads");
            let at = ("sysdig", "stage");
            reached_shard(shard, &workspace, (&owned.config, &env), at, records)
                .get("sysdig", "stage")
                .map(|id| id.to_string())
        };
        assert_eq!(bound(true).as_deref(), Some("42"));
        assert_eq!(bound(false), None);
    }
}

#[cfg(test)]
mod ownership_tests {
    use super::Ownership;
    use crate::env::Env;
    use opentide_workspace::state::fold::Merged;
    use opentide_workspace::state::inflight::{Change, Forge};

    /// A production run lets go of an entry whose changes all closed, unless
    /// its own file defines the key.
    #[test]
    fn production_binds_a_closed_changes_entry_only_when_it_defines_the_key() {
        let changes = [Change {
            forge: Forge::GitHub,
            number: 41,
            url: "https://github.com/o/r/pull/41".to_owned(),
            version: None,
            recorded_at: "2026-12-21T10:15:00+00:00".to_owned(),
            merged: false,
        }];
        let closed = |_: &Change| Merged::Closed;
        let open = |_: &Change| Merged::Open;
        assert!(!Ownership::Production(&closed).binds(&changes, false));
        assert!(Ownership::Production(&closed).binds(&changes, true));
        assert!(Ownership::Production(&open).binds(&changes, false));
        assert!(Ownership::PullRequest.binds(&changes, false));
        assert!(!Ownership::StateFile.binds(&changes, true));
    }

    /// Of two tenants of one Sysdig backend, a pull request reads
    /// production's state for its `PREVIEW` tenant alone, and production reads
    /// the staging record for its `RELEASE` tenant alone.
    #[test]
    fn another_tenants_entries_are_read_by_the_runs_side_of_the_backend() {
        let fs = opentide_workspace::MemoryFs::new();
        let tenant = |name: &str, strategies: &str| {
            format!(
                "[[tenants]]\nname = \"{name}\"\nstrategies = [{strategies}]\n[tenants.setup]\n\
                 url = \"https://s.invalid\"\napi_token = \"$SYSDIG_TOKEN\"\n"
            )
        };
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            format!(
                "[platform]\nenabled = true\n\n{}\n{}",
                tenant("prod", "\"RELEASE\""),
                tenant("stage", "\"PREVIEW\"")
            ),
        );
        let workspace = opentide_workspace::Workspace::open(
            std::sync::Arc::new(fs),
            opentide_workspace::Options {
                roots: opentide_workspace::RootOptions {
                    repo: Some("/ws".into()),
                    cwd: "/ws".into(),
                    ..Default::default()
                },
            },
        )
        .expect("the workspace opens");
        let config = &workspace.configuration().resolved;
        let owned =
            opentide_compile::Owned::new(&opentide_schema::vocab::Vocabularies::bundled(), config)
                .expect("the configuration reads");
        let env = Env::from_pairs([("SYSDIG_TOKEN".to_owned(), "t".to_owned())]);
        let read = |ownership: Ownership<'_>, release: bool, tenant: &str| {
            let at = ("sysdig", tenant);
            let across = ownership.across(release, (&owned.config, &env), at);
            (across.states, across.records)
        };
        let none = (Vec::<String>::new(), Vec::<String>::new());
        let closed = |_: &Change| Merged::Closed;
        let production = Ownership::Production(&closed);
        let prod = (vec!["prod".to_owned()], Vec::new());
        assert_eq!(read(Ownership::PullRequest, false, "stage"), prod);
        assert_eq!(read(Ownership::PreviewOnly, false, "stage"), prod);
        assert_eq!(read(Ownership::PullRequest, true, "stage"), none);
        assert_eq!(
            read(production, true, "prod"),
            (Vec::new(), vec!["stage".to_owned()])
        );
        assert_eq!(read(production, false, "prod"), none);
        assert_eq!(read(Ownership::StateFile, true, "prod"), none);
    }
}
