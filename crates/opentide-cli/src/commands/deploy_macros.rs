//! The Splunk search macros of `splunk.toml` (its `[[macros]]`) in
//! `opentide deploy` (splunk-macros-1.0, RFC 0033, #3554): which macros a
//! run writes to which Splunk tenants, in what order, what each does, and
//! the rows the dry run and `--json` show for them.
//!
//! The plan is made once, offline, from the file, the tenants' state files
//! and the run, as `deploy_definitions` makes Falco's:
//!
//! - **A full run** (it includes `RELEASE` and is not narrowed with `--uuid`
//!   or `--file`) reconciles each tenant it opens with the file: an enabled
//!   entry is created or updated, and a macro the state file records that the
//!   file no longer holds for the tenant is reported retirable, or retired
//!   when the run retires definitions, after the saved searches. One that
//!   another workspace of the repository names on the same backend stays,
//!   and a record alone does not overwrite it (#6106).
//! - **A narrowed run** writes only the macros the rules it selects call on
//!   the tenant, transitively ([`macros_sent_with_rule`]), and never retires.
//! - Per tenant, a macro goes after the macros of the file it calls, and a
//!   retired macro before the retired macros it calls ([`order`]).
//!
//! The run's sends are `deploy_send`'s `splunk_macros` methods. A macro
//! carries its identity (app, name, arity, splunk-macros-1.0 "Identity"):
//! an entry without `app` is in its tenant's `setup.app`, a placeholder
//! (`$SPLUNK_APP`) read from the environment as deploy reads it.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use indexmap::IndexMap;
use opentide_compile::Json as CJson;
use opentide_compile::Owned;
use opentide_compile::plan::{self, Change, Tenant as PlanTenant};
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::splunk::macros::{
    self as wire, Identity, MacroState, StateEntry, add_callers,
};
use opentide_core::splunk_macros::{
    self as core, Found, Macro as CoreMacro, MacroWorkspace, Scanned, Tenant,
};
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::splunk_macros::{self as file, Entry};
use opentide_workspace::state::inflight::MacrosRecord;
use opentide_workspace::{OsFs, Workspace};

use super::deploy_order::after_needs;
use super::deploy_retire::others::Neighbours;
use crate::env::Env;
use crate::json::Json;

/// The platform macros deploy to.
pub(crate) const PLATFORM: &str = opentide_schema::platforms::PlatformId::Splunk.as_str();

/// The `kind` of a macro's row (splunk-macros-1.0, "Plan, dry run, and
/// `--json`").
pub(crate) const KIND: &str = "splunk_macro";

/// The app a Splunk tenant's saved searches run in when `setup.app` is
/// unset, as the connector reads it.
const DEFAULT_APP: &str = "search";

/// One macro on one tenant: what the run does with it.
#[derive(Clone, Debug)]
pub(crate) struct Item {
    /// The tenant.
    pub tenant: String,
    /// App, name and arity on the tenant.
    pub identity: Identity,
    /// What the file's enabled entry sends; `None` for a macro the state file
    /// records and the file no longer holds for the tenant.
    pub want: Option<wire::Macro>,
    /// What the tenant's state file records for the identity.
    pub recorded: Option<StateEntry>,
    /// *recorded* is the inflight record's, not the state file's: the run
    /// writes it into the state file even when the macro is unchanged
    /// ([`owned_by_record`]).
    pub from_record: bool,
    /// Whether another tenant of the backend binds it, not this one: drift
    /// compares it on that tenant.
    pub elsewhere: bool,
    /// Why an inflight record that names the macro does not bind it: another
    /// workspace of the repository has it on the backend, or whether one does
    /// cannot be read (#6106).
    pub holder: Option<String>,
    /// Why the run leaves an entry it would delete to the production run
    /// ([`Ownership::keeps_removed`](crate::commands::deploy_send::Ownership::keeps_removed)).
    pub kept: Option<String>,
}

impl Item {
    /// Whether the run writes the macro (create, update) rather than leaves
    /// or retires it.
    pub(crate) fn writes(&self) -> bool {
        self.want.is_some()
    }

    /// The row's id: `splunk_macro/<app>/<stanza>`.
    pub(crate) fn id(&self) -> String {
        format!("{KIND}/{}/{}", self.identity.app, self.identity.stanza())
    }

    /// What the plan says the run does: `create` or `update` for an entry of
    /// the file; `retirable` or, when the run retires definitions, `retire`
    /// for a recorded macro that left it; `None` for nothing to do.
    pub(crate) fn action(&self, retire: bool) -> Option<&'static str> {
        if self.writes() {
            return Some(if self.recorded.is_some() {
                "update"
            } else {
                "create"
            });
        }
        self.recorded.as_ref()?;
        Some(if retire { "retire" } else { "retirable" })
    }

    /// The plan's change row, for a plan that counts what it writes.
    pub(crate) fn change(&self, retire: bool) -> Option<Change> {
        if self.kept.is_some() {
            return None;
        }
        let action = match self.action(retire)? {
            "create" => "create",
            "update" => "update",
            "retire" => "delete",
            _ => return None,
        };
        Some(Change {
            platform: PLATFORM.to_owned(),
            tenant: Some(self.tenant.clone()),
            uuid: self.id(),
            name: self.identity.name.clone(),
            status: String::new(),
            action,
            fails: false,
            retired: false,
            deselected: false,
        })
    }

    /// The row a dry run and `--json` show for the macro on the tenant:
    /// `kind`, `app`, `name`, `arity`, `action`, and a retirable macro's
    /// `callers`.
    pub(crate) fn row(&self, action: &str, callers: &[String]) -> Json {
        let mut members = vec![
            ("platform", Json::str(PLATFORM)),
            ("tenant", Json::str(&self.tenant)),
            ("id", Json::str(self.id())),
            ("name", Json::str(&self.identity.name)),
            ("action", Json::str(action)),
            ("kind", Json::str(KIND)),
            ("app", Json::str(&self.identity.app)),
            ("arity", Json::from(self.identity.arity)),
        ];
        if action == "retirable" || action == "retire" {
            members.push((
                "callers",
                Json::Array(callers.iter().map(Json::str).collect()),
            ));
        }
        if let Some(why) = &self.kept {
            members.push(("kept", Json::Bool(true)));
            members.push(("reason", Json::str(why)));
        }
        Json::object(members)
    }
}

/// What a constraint of the file, or a state file, says: deploy sends
/// nothing for Splunk while one stands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Issue {
    /// The code.
    pub code: &'static str,
    /// What is wrong.
    pub message: String,
}

/// What a run does with the file's macros.
#[derive(Debug, Default)]
pub(crate) struct Run {
    /// Each macro on each tenant, per tenant in the order they are sent:
    /// writes first, callees before callers, then what left the file.
    pub items: Vec<Item>,
    /// `--retire-definitions`.
    pub retire: bool,
    /// The file's enabled entries and the Splunk tenants, each with its app
    /// resolved: what a rule's calls resolve against (no snapshot: what the
    /// run writes is the file's).
    pub resolver: MacroWorkspace,
    /// What the file breaks.
    pub issues: Vec<Issue>,
    /// The identities that failed on each tenant: a saved search that calls
    /// one, directly or through a macro, is held back for the run
    /// (splunk-macros-1.0, "Ordering").
    held: std::sync::Mutex<BTreeMap<String, BTreeSet<Identity>>>,
    /// The macros this run retired on each tenant: what the committed
    /// snapshot, taken before the run, still shows, but no longer calls.
    retired: std::sync::Mutex<BTreeSet<(String, Identity)>>,
}

impl Run {
    /// Whether the run has no macro.
    pub(crate) fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// The tenants the macros reach, in order, each once.
    pub(crate) fn tenants(&self) -> Vec<&str> {
        let mut seen: Vec<&str> = Vec::new();
        for item in &self.items {
            if !seen.contains(&item.tenant.as_str()) {
                seen.push(&item.tenant);
            }
        }
        seen
    }

    /// The macros of *tenant*, in the order they are sent.
    pub(crate) fn of<'a>(&'a self, tenant: &'a str) -> impl Iterator<Item = &'a Item> + 'a {
        self.items.iter().filter(move |item| item.tenant == tenant)
    }

    /// The plan's change rows: what the run writes or deletes.
    pub(crate) fn changes(&self) -> Vec<Change> {
        self.items
            .iter()
            .filter_map(|item| item.change(self.retire))
            .collect()
    }

    /// The changes that count toward the bulk guard: creates and deletes. A
    /// recorded macro is an `update` on every run whether or not its text
    /// differs (only the tenant knows).
    pub(crate) fn bulk_changes(&self) -> Vec<Change> {
        self.changes()
            .into_iter()
            .filter(|change| change.action != "update")
            .collect()
    }

    /// *identity* failed on *tenant*: the saved searches that call it are
    /// held back.
    pub(crate) fn hold(&self, tenant: &str, identity: &Identity) {
        self.held
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .entry(tenant.to_owned())
            .or_default()
            .insert(identity.clone());
    }

    /// *identity* was retired on *tenant* by this run.
    pub(crate) fn retired(&self, tenant: &str, identity: &Identity) {
        self.retired
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .insert((tenant.to_owned(), identity.clone()));
    }

    fn has_retired(&self, tenant: &str, identity: &Identity) -> bool {
        self.retired
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .contains(&(tenant.to_owned(), identity.clone()))
    }

    /// The macro that failed on *tenant* that the search *query* calls,
    /// directly or through the file's macros, if any.
    pub(crate) fn holding(&self, tenant: &str, query: &str) -> Option<Identity> {
        let held = self
            .held
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let failed = held.get(tenant)?;
        uses(&self.resolver, tenant, query)
            .into_iter()
            .find(|identity| failed.contains(identity))
    }
}

/// What the plan reads.
pub(crate) struct Search<'a> {
    /// The workspace.
    pub workspace: &'a Workspace,
    /// The resolved configuration and statuses.
    pub owned: &'a Owned,
    /// The run's strategies.
    pub runs: &'a [StatusStrategy],
    /// `--platform`.
    pub platform: Option<&'a str>,
    /// `--retire-definitions`.
    pub retire: bool,
    /// `--uuid` or `--file` narrowed the run.
    pub selecting: bool,
    /// The macros a narrowed run names by their identity on a tenant
    /// (tenant, identity): a drift fix's. Written beside the macros the
    /// selected rules call.
    pub keys: &'a [(String, Identity)],
    /// The rules the run sends to Splunk, by tenant: what a narrowed run's
    /// macros are called by.
    pub rules: &'a IndexMap<String, Vec<String>>,
    /// The environment: a tenant's `setup.app` placeholder.
    pub env: &'a Env,
    /// Which tenants' macros records the plan reads, and which of their
    /// entries bind ([`owned_by_record`]).
    pub ownership: crate::commands::deploy_send::Ownership<'a>,
}

/// *read*'s value, or `None` with its error added to *issues*: the run is
/// refused on it.
fn refused_on<T>(
    issues: &mut Vec<Issue>,
    read: Result<T, opentide_workspace::state::shard::StateError>,
) -> Option<T> {
    read.map_err(|error| {
        issues.push(Issue {
            code: error.code,
            message: error.message,
        });
    })
    .ok()
}

/// What *tenant*'s macros record binds, by the run's
/// [`Ownership`](crate::commands::deploy_send::Ownership): each macro it
/// binds, by its identity (app, name, arity), with the checks of a recorded
/// one.
///
/// - A production run (deployment-state 1.33, "Production reads the records
///   for ownership"; splunk-macros 1.2) reads a tenant that accepts
///   `RELEASE`, for the macros a change not known to be closed holds, and
///   those whose identity the run's file (*mine*, the tenant's enabled
///   macros) defines, which retire hands to production (splunk-macros 1.3);
///   it updates them and writes them into the state file, never the record.
/// - A pull-request run reads every tenant, every macro: the record is where
///   it records what it creates, and how a rerun finds it (splunk-macros 1.2,
///   "Pull-request staging").
/// - Drift reads a `PREVIEW`-only tenant's, whose state it is.
/// - A macro carries no marker, so what binds it on another tenant of the
///   backend is read too (deployment-state 1.46, "Tenants of one backend"):
///   through a `PREVIEW`-only tenant, production's state file, after the
///   record; in a production run, for the identities *mine* defines, the
///   `PREVIEW`-only tenants' records, after the tenant's own.
///
/// # Errors
///
/// The record does not read: the tenant's ownership is unknown, so the run
/// is refused as for a state file out of shape.
fn owned_by_record(
    search: &Search<'_>,
    tenant: &str,
    mine: &[wire::Macro],
) -> Result<BTreeMap<Identity, Bound>, opentide_workspace::state::shard::StateError> {
    let ownership = search.ownership;
    let release = releases(search, tenant);
    let mut owned: BTreeMap<Identity, Bound> = BTreeMap::new();
    if !ownership.reads(release) {
        return Ok(owned);
    }
    let workspace = search.workspace;
    let (fs, root) = (workspace.fs(), workspace.root());
    let load = |tenant: &str| {
        let record = MacrosRecord::load(fs.as_ref(), root, tenant).map_err(|error| {
            let dir = opentide_workspace::state::inflight::macros_record_dir(root);
            crate::commands::deploy_send::slashed_record(error, root, &dir, tenant)
        })?;
        Ok(record.entries.into_iter().map(|entry| {
            let identity = Identity::new(
                entry.key.app.clone(),
                entry.key.name.clone(),
                usize::try_from(entry.key.arity).unwrap_or(usize::MAX),
            );
            // The two crates name the same two words.
            let sharing = wire::Sharing::parse(entry.sharing.as_str()).unwrap_or_default();
            let recorded = StateEntry::new(&identity, sharing, entry.updated.clone());
            let defined = mine.iter().any(|want| want.identity() == identity);
            (identity, recorded, entry.changes, defined)
        }))
    };
    let across = ownership.across(
        release,
        (&search.owned.config, search.env),
        (PLATFORM, tenant),
    );
    for (identity, recorded, changes, defined) in load(tenant)? {
        if ownership.binds(&changes, defined) {
            owned.entry(identity).or_insert(Bound {
                recorded,
                elsewhere: false,
                record: true,
            });
        }
    }
    for peer in &across.states {
        for entry in wire::load_state(fs.as_ref(), root, peer)?.entries {
            let bound = Bound {
                recorded: entry,
                elsewhere: true,
                record: false,
            };
            owned.entry(bound.recorded.identity()).or_insert(bound);
        }
    }
    for peer in &across.records {
        for (identity, recorded, _, defined) in load(peer)? {
            if defined {
                owned.entry(identity).or_insert(Bound {
                    recorded,
                    elsewhere: true,
                    record: true,
                });
            }
        }
    }
    Ok(owned)
}

/// What binds a macro beside the tenant's state file.
struct Bound {
    recorded: StateEntry,
    /// Whether another tenant's file says so.
    elsewhere: bool,
    /// Whether an inflight record says so, not a state file.
    record: bool,
}

/// Whether *tenant* accepts `RELEASE`.
fn releases(search: &Search<'_>, tenant: &str) -> bool {
    let tables = plan::tenants(&search.owned.config, &PlatformKey::new(PLATFORM));
    crate::commands::deploy_send::accepts_release(tables, tenant)
}

/// Whether the state file of *tenant* of the workspace at *root* names the
/// macro *identity*.
///
/// # Errors
///
/// The file does not read.
pub(super) fn state_names(
    fs: &dyn opentide_workspace::FileSystem,
    root: &std::path::Path,
    tenant: &str,
    identity: &Identity,
) -> Result<bool, String> {
    wire::load_state(fs, root, tenant)
        .map(|state| state.get(identity).is_some())
        .map_err(|error| error.to_string())
}

/// Why another workspace of the repository has the macro *identity* of
/// *tenant*, or why that cannot be read; `None` when none has it.
fn holder(
    search: &Search<'_>,
    neighbours: &Neighbours<'_>,
    tenant: &str,
    identity: &Identity,
) -> Option<String> {
    let fs = search.workspace.fs().as_ref();
    neighbours.holder(&search.owned.config, (PLATFORM, tenant), |root, peer| {
        state_names(fs, root, peer, identity)
    })
}

/// Why the run leaves the macro *item*, which left the file: to the
/// production run (deployment-state 1.46), or because another workspace of
/// the repository has it (#6106). `None` when it retires it, or only reports
/// it.
fn kept(search: &Search<'_>, neighbours: &Neighbours<'_>, item: &Item) -> Option<String> {
    if item.action(search.retire)? != "retire" {
        return None;
    }
    let tenant = item.tenant.as_str();
    let production = search.ownership.keeps_removed(
        releases(search, tenant),
        (&search.owned.config, search.env),
        (PLATFORM, tenant),
        true,
    );
    let why = match production {
        Some(why) => why,
        None => {
            let holder = holder(search, neighbours, tenant, &item.identity)?;
            format!(
                "{holder}, so it is not retired there: nothing was sent. When the macro is that \
                 workspace's alone, remove it from .opentide/states/splunk-macros/{tenant}.json \
                 of this workspace to end this warning."
            )
        }
    };
    Some(format!(
        "the macro {} left {}, and the state file of tenant {tenant:?} names it; {why}",
        item.identity,
        file::FILE,
    ))
}

/// *app* as deploy reads it: a `$NAME` placeholder from *env* (left as
/// written when unset: the tenant then fails to open), empty as `search`.
pub(crate) fn resolve_app(app: &str, env: &Env) -> String {
    let app = app.trim();
    if app.is_empty() {
        return DEFAULT_APP.to_owned();
    }
    if let Some(name) = app.strip_prefix('$')
        && !name.is_empty()
        && let Some(value) = env.get(name)
        && !value.trim().is_empty()
    {
        return value.trim().to_owned();
    }
    app.to_owned()
}

/// The Splunk tenants of the configuration, each with its app resolved
/// ([`resolve_app`]), and with its run strategies.
fn tenants_of(owned: &Owned, env: &Env) -> Vec<(PlanTenant, Tenant)> {
    plan::tenants(&owned.config, &PlatformKey::new(PLATFORM))
        .iter()
        .map(|table| {
            let app = table
                .setup
                .get("app")
                .and_then(CJson::as_str)
                .unwrap_or_default();
            (
                PlanTenant::from_config(table),
                Tenant {
                    name: table.name.clone(),
                    app: resolve_app(app, env),
                },
            )
        })
        .collect()
}

/// [`tenants_of`]'s, as written: what the file's reader checks `tenants`
/// against.
fn written_tenants(owned: &Owned) -> Vec<Tenant> {
    plan::tenants(&owned.config, &PlatformKey::new(PLATFORM))
        .iter()
        .map(|table| Tenant {
            name: table.name.clone(),
            app: table
                .setup
                .get("app")
                .and_then(CJson::as_str)
                .unwrap_or_default()
                .to_owned(),
        })
        .collect()
}

/// The identities the workspace's macros file defines on each Splunk tenant
/// (enabled entries, each tenant's app resolved): what `retire-staging`'s
/// `RELEASE`-tenant guard and `PREVIEW`-only prune read at the tip.
///
/// # Errors
///
/// The file has an issue: what it defines cannot be told.
pub(crate) fn tip_identities(
    workspace: &Workspace,
    owned: &Owned,
    env: &Env,
) -> Result<BTreeMap<String, BTreeSet<Identity>>, String> {
    let read = file::read(
        workspace.fs().as_ref(),
        workspace.root(),
        &written_tenants(owned),
    );
    let issues = file_issues(&read);
    if !issues.is_empty() {
        return Err(issues
            .iter()
            .map(|issue| format!("{}: {}", issue.code, issue.message))
            .collect::<Vec<_>>()
            .join("; "));
    }
    Ok(tenants_of(owned, env)
        .into_iter()
        .map(|(_, tenant)| {
            let identities = read
                .entries
                .iter()
                .filter(|entry| entry.enabled && entry.tenants.contains(&tenant.name))
                .map(|entry| wanted(entry, &tenant.app).identity())
                .collect();
            (tenant.name, identities)
        })
        .collect())
}

/// Whether the run opens *tenant*: a full run, when it carries one of the
/// tenant's strategies; a narrowed one, when a selected rule goes there or a
/// key names it.
fn opened(full: bool, tenant: &PlanTenant, search: &Search<'_>) -> bool {
    if full {
        tenant
            .strategies
            .iter()
            .any(|held| search.runs.contains(held))
    } else {
        search.rules.contains_key(&tenant.name)
            || search.keys.iter().any(|(name, _)| name == &tenant.name)
    }
}

/// The file's entry as the connector sends it to a tenant whose app is
/// *tenant_app*.
pub(crate) fn wanted(entry: &Entry, tenant_app: &str) -> wire::Macro {
    wire::Macro::from_entry(entry, tenant_app)
}

/// What the file breaks: the reader's issues and the SPL engine's findings
/// on each enabled entry's definition and validation.
fn file_issues(read: &file::Read) -> Vec<Issue> {
    let mut issues: Vec<Issue> = read
        .issues
        .iter()
        .map(|issue| Issue {
            code: issue.code,
            message: issue.message.clone(),
        })
        .collect();
    for (index, entry) in read.entries.iter().enumerate() {
        if !entry.enabled {
            continue;
        }
        for found in opentide_analysis::splunk_macros::definition_findings(&entry.as_macro(index)) {
            issues.push(Issue {
                code: opentide_core::codes::SPLUNK_MACRO_DEFINITION,
                message: found.message,
            });
        }
    }
    issues
}

/// The run's macros.
pub(crate) fn plan(search: &Search<'_>) -> Run {
    let mut run = Run {
        retire: search.retire,
        ..Run::default()
    };
    let config = &search.owned.config;
    if search.platform.is_some_and(|only| only != PLATFORM)
        || !plan::enabled_with(config, &[])
            .iter()
            .any(|name| name == PLATFORM)
    {
        return run;
    }
    let tenants = tenants_of(search.owned, search.env);
    let full = search.runs.contains(&StatusStrategy::Release) && !search.selecting;
    if !tenants
        .iter()
        .any(|(tenant, _)| opened(full, tenant, search))
    {
        return run;
    }
    let workspace = search.workspace;
    let root = workspace.root();
    let read = file::read(
        workspace.fs().as_ref(),
        root,
        &written_tenants(search.owned),
    );
    run.issues = file_issues(&read);
    if !run.issues.is_empty() {
        return run;
    }
    run.resolver = resolver(&read, &tenants);
    let neighbours = Neighbours::of(workspace, search.env);
    let mut items: Vec<Item> = Vec::new();
    for (plan_tenant, tenant) in &tenants {
        if !opened(full, plan_tenant, search) {
            continue;
        }
        // A state file out of shape is refused, not skipped: a run that
        // planned nothing for the tenant would retire nothing and recreate
        // what it holds.
        let state = wire::load_state(workspace.fs().as_ref(), root, &tenant.name);
        let Some(state) = refused_on(&mut run.issues, state) else {
            continue;
        };
        let mine: Vec<wire::Macro> = read
            .entries
            .iter()
            .filter(|entry| entry.enabled && entry.tenants.contains(&tenant.name))
            .map(|entry| wanted(entry, &tenant.app))
            .collect();
        if mine.is_empty() && state.entries.is_empty() {
            continue;
        }
        // So is a record out of shape: the tenant's ownership is unknown.
        let Some(owned) = refused_on(
            &mut run.issues,
            owned_by_record(search, &tenant.name, &mine),
        ) else {
            continue;
        };
        let called: Option<BTreeSet<Identity>> = (!full).then(|| {
            let uuids = search
                .rules
                .get(&tenant.name)
                .map_or(&[][..], Vec::as_slice);
            called_by_rules(workspace, &run.resolver, &tenant.name, uuids)
        });
        for want in mine {
            let identity = want.identity();
            let chosen = search
                .keys
                .iter()
                .any(|(name, key)| name == &tenant.name && *key == identity);
            if !chosen
                && called
                    .as_ref()
                    .is_some_and(|called| !called.contains(&identity))
            {
                continue;
            }
            items.push(written(
                search,
                &neighbours,
                &tenant.name,
                want,
                (&state, &owned),
            ));
        }
        if full {
            left_the_file(search, &neighbours, &mut items, &tenant.name, &state);
        }
    }
    let snapshots = snapshot_calls(workspace, &items);
    run.items = order(items, &run.resolver, &snapshots);
    run
}

/// The run's item for the entry *want* of *tenant*: what the state file
/// records for it, else what binds it beside (*owned*).
fn written(
    search: &Search<'_>,
    neighbours: &Neighbours<'_>,
    tenant: &str,
    want: wire::Macro,
    (state, owned): (&MacroState, &BTreeMap<Identity, Bound>),
) -> Item {
    let identity = want.identity();
    // The state file wins over the record for the same identity.
    let held = state.get(&identity);
    let mut bound = owned.get(&identity).filter(|_| held.is_none());
    // A record alone does not overwrite what another workspace has: the
    // macro may be gone and made again by it (#6106).
    let holder = bound
        .filter(|bound| bound.record)
        .and_then(|_| holder(search, neighbours, tenant, &identity));
    if holder.is_some() {
        bound = None;
    }
    let from_record = bound.is_some();
    let elsewhere = bound.is_some_and(|bound| bound.elsewhere);
    let recorded = held.or(bound.map(|bound| &bound.recorded)).cloned();
    Item {
        tenant: tenant.to_owned(),
        recorded,
        from_record,
        elsewhere,
        holder,
        kept: None,
        identity,
        want: Some(want),
    }
}

/// A full run's items for the macros the state file records on *tenant* and
/// the file no longer holds for it: to retire, or to report retirable.
fn left_the_file(
    search: &Search<'_>,
    neighbours: &Neighbours<'_>,
    items: &mut Vec<Item>,
    tenant: &str,
    state: &MacroState,
) {
    for recorded in &state.entries {
        let identity = recorded.identity();
        if items
            .iter()
            .any(|item| item.tenant == tenant && item.identity == identity)
        {
            continue;
        }
        let mut item = Item {
            tenant: tenant.to_owned(),
            identity,
            want: None,
            recorded: Some(recorded.clone()),
            from_record: false,
            elsewhere: false,
            holder: None,
            kept: None,
        };
        item.kept = kept(search, neighbours, &item);
        items.push(item);
    }
}

/// What a rule's calls resolve against in this run: the file's enabled
/// entries and the tenants with their apps resolved.
fn resolver(read: &file::Read, tenants: &[(PlanTenant, Tenant)]) -> MacroWorkspace {
    MacroWorkspace {
        macros: Arc::from(read.macros()),
        tenants: tenants.iter().map(|(_, tenant)| tenant.clone()).collect(),
        snapshots: BTreeMap::new(),
        path: file::FILE.to_owned(),
    }
}

/// The identity on *tenant* of the macro *found* resolves to.
fn identity_of(found: &CoreMacro, tenant: &Tenant) -> Identity {
    Identity::new(found.app_on(&tenant.app), &found.name, found.arity())
}

/// The file's macros the text *text* calls on *tenant* in *app*, one step:
/// each call resolved by the file's step of the resolution.
fn calls_in<'a>(
    resolver: &'a MacroWorkspace,
    tenant: &str,
    app: &str,
    text: &str,
) -> Vec<&'a CoreMacro> {
    let tenant = Tenant {
        name: tenant.to_owned(),
        app: app.to_owned(),
    };
    let none = |_: &str| Vec::new();
    core::calls(text)
        .into_iter()
        .filter_map(|scanned| match scanned {
            Scanned::Call(call) => {
                match core::resolve(resolver, &tenant, &call.name, call.arity(), &none) {
                    Ok(Found::Macro(found)) => Some(found),
                    _ => None,
                }
            }
            Scanned::Malformed { .. } => None,
        })
        .collect()
}

/// Every macro of the file a search *query* on *tenant* calls, directly or
/// through the definitions of the macros it calls, each resolved in the
/// tenant's app (Splunk expands in the search's namespace).
pub(crate) fn uses(resolver: &MacroWorkspace, tenant: &str, query: &str) -> BTreeSet<Identity> {
    let Some(on) = resolver.tenant(tenant) else {
        return BTreeSet::new();
    };
    used(resolver, tenant, query)
        .into_iter()
        .map(|found| identity_of(found, on))
        .collect()
}

/// The macros of the file behind [`uses`], each once.
fn used<'a>(resolver: &'a MacroWorkspace, tenant: &str, query: &str) -> Vec<&'a CoreMacro> {
    let Some(on) = resolver.tenant(tenant) else {
        return Vec::new();
    };
    let mut seen: BTreeSet<Identity> = BTreeSet::new();
    let mut found: Vec<&CoreMacro> = Vec::new();
    let mut pending: Vec<&CoreMacro> = calls_in(resolver, tenant, &on.app, query);
    while let Some(next) = pending.pop() {
        if seen.insert(identity_of(next, on)) {
            found.push(next);
            pending.extend(calls_in(resolver, tenant, &on.app, &next.definition));
            pending.extend(calls_in(resolver, tenant, &on.app, &next.validation));
        }
    }
    found
}

/// Whether *text*, its calls resolved in *app* on the tenant *on*, calls the
/// recorded macro *item*, which may have left the file: a call of its name
/// and arity that the file resolves to its identity, or that the file does
/// not answer while *item* is visible from *app* (its own app, or recorded
/// with global sharing), so Splunk would resolve it to the macro *item*
/// retires.
fn calls_retired(
    resolver: &MacroWorkspace,
    on: &Tenant,
    app: &str,
    text: &str,
    item: &Item,
) -> bool {
    let identity = &item.identity;
    let visible = identity.app == app
        || item
            .recorded
            .as_ref()
            .is_some_and(|recorded| recorded.sharing == "global");
    let at = Tenant {
        name: on.name.clone(),
        app: app.to_owned(),
    };
    let none = |_: &str| Vec::new();
    core::calls(text).into_iter().any(|scanned| {
        let Scanned::Call(call) = scanned else {
            return false;
        };
        if call.name != identity.name || call.arity() != identity.arity {
            return false;
        }
        match core::resolve(resolver, &at, &call.name, call.arity(), &none) {
            Ok(Found::Macro(found)) => identity_of(found, on) == *identity,
            _ => visible,
        }
    })
}

/// The `query` of a rule's Splunk block.
fn query_of(workspace: &Workspace, uuid: &str) -> Option<String> {
    let index = workspace.index();
    let root = index.get("rule", uuid)?.root()?;
    let data = CJson::from_node(root);
    data.get("configurations")?
        .get(PLATFORM)?
        .get("query")?
        .as_str()
        .map(str::to_owned)
}

/// The macros the rules of *uuids* call on *tenant*, transitively.
fn called_by_rules(
    workspace: &Workspace,
    resolver: &MacroWorkspace,
    tenant: &str,
    uuids: &[String],
) -> BTreeSet<Identity> {
    uuids
        .iter()
        .filter_map(|uuid| query_of(workspace, uuid))
        .flat_map(|query| uses(resolver, tenant, &query))
        .collect()
}

/// The macros of the file a narrowed deploy of the rule *uuid* to *tenant*
/// writes with it: what [`plan`] chooses for a run that is not full (the
/// macros its query calls, transitively, that the file defines on the
/// tenant). A drift fix asks it, so the macros it holds a deploy back for
/// are those the deploy sends. `None` when the file does not read: the
/// deploy refuses, and every macro is taken as sent.
pub(crate) fn macros_sent_with_rule(
    workspace: &Workspace,
    owned: &Owned,
    env: &Env,
    tenant: &str,
    uuid: &str,
) -> Option<BTreeSet<Identity>> {
    let read = file::read(
        workspace.fs().as_ref(),
        workspace.root(),
        &written_tenants(owned),
    );
    if !file_issues(&read).is_empty() {
        return None;
    }
    let resolver = resolver(&read, &tenants_of(owned, env));
    Some(called_by_rules(
        workspace,
        &resolver,
        tenant,
        &[uuid.to_owned()],
    ))
}

/// What each retired macro's snapshot stanza calls, by (tenant, identity):
/// the committed snapshot says what a macro that left the file calls.
fn snapshot_calls(
    workspace: &Workspace,
    items: &[Item],
) -> BTreeMap<(String, Identity), Vec<(String, usize)>> {
    let mut out = BTreeMap::new();
    let mut read: BTreeMap<String, Option<opentide_workspace::catalogs::splunk::Snapshot>> =
        BTreeMap::new();
    for item in items.iter().filter(|item| !item.writes()) {
        let snapshot = read.entry(item.tenant.clone()).or_insert_with(|| {
            opentide_workspace::catalogs::splunk::read(
                workspace.fs().as_ref(),
                workspace.root(),
                &item.tenant,
            )
            .ok()
            .flatten()
            .map(|(snapshot, _)| snapshot)
        });
        let Some(snapshot) = snapshot else { continue };
        if let Some(held) = snapshot.macros.iter().find(|held| {
            held.app == item.identity.app
                && held.name == item.identity.name
                && held.args.len() == item.identity.arity
        }) {
            let mut calls = wire::calls(&held.definition);
            calls.extend(wire::calls(&held.validation));
            out.insert((item.tenant.clone(), item.identity.clone()), calls);
        }
    }
    out
}

/// *items* in the order a tenant's run sends them (splunk-macros-1.0,
/// "Ordering"): per tenant the writes, by app, name and arity, each after the
/// macros of the file its definition calls (resolved in its own app); then
/// what left the file, each before the retired macros its snapshot stanza
/// calls.
pub(crate) fn order(
    items: Vec<Item>,
    resolver: &MacroWorkspace,
    snapshots: &BTreeMap<(String, Identity), Vec<(String, usize)>>,
) -> Vec<Item> {
    let mut tenants: Vec<String> = Vec::new();
    for item in &items {
        if !tenants.contains(&item.tenant) {
            tenants.push(item.tenant.clone());
        }
    }
    let mut ordered = Vec::with_capacity(items.len());
    for tenant in tenants {
        let (mut writes, mut removals): (Vec<Item>, Vec<Item>) = items
            .iter()
            .filter(|item| item.tenant == tenant)
            .cloned()
            .partition(Item::writes);
        writes.sort_by(|a, b| a.identity.cmp(&b.identity));
        removals.sort_by(|a, b| a.identity.cmp(&b.identity));
        let tenant_app = resolver
            .tenant(&tenant)
            .map(|on| on.app.clone())
            .unwrap_or_default();
        // A write needs the macros its definition calls written first.
        let needs = |item: &Item| -> Vec<Identity> {
            let Some(want) = &item.want else {
                return Vec::new();
            };
            let mut text = want.definition.clone();
            text.push(' ');
            text.push_str(&want.validation);
            calls_in(resolver, &tenant, &item.identity.app, &text)
                .into_iter()
                .map(|found| Identity::new(found.app_on(&tenant_app), &found.name, found.arity()))
                .filter(|identity| *identity != item.identity)
                .collect()
        };
        ordered.extend(after(writes, &needs));
        // A retired macro must go before the retired macros it calls: its
        // callees are needed while it stands.
        let called_by = |item: &Item, others: &[Item]| -> Vec<Identity> {
            others
                .iter()
                .filter(|other| other.identity != item.identity)
                .filter(|other| {
                    snapshots
                        .get(&(tenant.clone(), other.identity.clone()))
                        .is_some_and(|calls| {
                            calls.iter().any(|(name, arity)| {
                                *name == item.identity.name && *arity == item.identity.arity
                            })
                        })
                })
                .map(|other| other.identity.clone())
                .collect()
        };
        let snapshot_of = removals.clone();
        ordered.extend(after(removals, &|item: &Item| {
            called_by(item, &snapshot_of)
        }));
    }
    ordered
}

/// *items* with each one after the items whose identities *needs* names; a
/// cycle is broken where it closes. Otherwise in the order given.
fn after(items: Vec<Item>, needs: &dyn Fn(&Item) -> Vec<Identity>) -> Vec<Item> {
    let positions: Vec<Vec<usize>> = items
        .iter()
        .map(|item| {
            needs(item)
                .iter()
                .filter_map(|needed| items.iter().position(|other| other.identity == *needed))
                .collect()
        })
        .collect();
    after_needs(items, &positions)
}

/// What still calls the recorded macro *item* on its tenant, as far as the
/// workspace and the committed snapshot show (splunk-macros-1.0, "Retiring a
/// macro", check 4, its offline part): the rules that deploy to the tenant
/// whose query calls it, the file's entries for the tenant whose definition
/// calls it, and the snapshot's macros that call it and that this run did
/// not retire. The macros come first, the file's then the snapshot's, each
/// listed once (a stanza the file deploys is also in the snapshot), then
/// the rules.
pub(crate) fn callers(item: &Item, run: &Run, workspace: &Workspace) -> Vec<String> {
    let mut rules: Vec<String> = Vec::new();
    let mut entries: Vec<String> = Vec::new();
    let mut snapshotted: Vec<String> = Vec::new();
    let identity = &item.identity;
    let tenant = item.tenant.as_str();
    let resolver = &run.resolver;
    if let Some(on) = resolver.tenant(tenant) {
        // A macro that left the file is not in the resolver: match each
        // text against the recorded identity itself.
        for rule in workspace.index().rules() {
            let Some(root) = rule.root() else { continue };
            let data = CJson::from_node(root);
            let Some(block) = data
                .get("configurations")
                .and_then(|configurations| configurations.get(PLATFORM))
            else {
                continue;
            };
            if !deploys_to(block, tenant) {
                continue;
            }
            let Some(query) = block.get("query").and_then(CJson::as_str) else {
                continue;
            };
            let through = used(resolver, tenant, query);
            let calls_it = calls_retired(resolver, on, &on.app, query, item)
                || through.iter().any(|m| {
                    calls_retired(resolver, on, &on.app, &m.definition, item)
                        || calls_retired(resolver, on, &on.app, &m.validation, item)
                });
            if calls_it {
                let title = data
                    .get("name")
                    .and_then(CJson::as_str)
                    .unwrap_or(&rule.uuid);
                rules.push(format!("rule {} ({title})", rule.uuid));
            }
        }
        for entry in resolver.macros.iter().filter(|m| m.deploys_to(tenant)) {
            let app = entry.app_on(&on.app).to_owned();
            let own = Identity::new(&app, &entry.name, entry.arity());
            let calls_it = calls_retired(resolver, on, &app, &entry.definition, item)
                || calls_retired(resolver, on, &app, &entry.validation, item);
            if own != *identity && calls_it {
                entries.push(format!(
                    "macro '{}' (app {app}) of {}",
                    entry.stanza(),
                    file::FILE
                ));
            }
        }
    }
    if let Ok(Some((snapshot, _))) = opentide_workspace::catalogs::splunk::read(
        workspace.fs().as_ref(),
        workspace.root(),
        tenant,
    ) {
        for held in &snapshot.macros {
            let own = Identity::new(&held.app, &held.name, held.args.len());
            if own == *identity || run.has_retired(tenant, &own) {
                continue;
            }
            let sees = item
                .recorded
                .as_ref()
                .is_some_and(|recorded| recorded.sharing == "global")
                || held.app == identity.app;
            if sees
                && (direct_call(&held.definition, identity)
                    || direct_call(&held.validation, identity))
            {
                snapshotted.push(format!(
                    "macro '{}' (app {}, snapshot)",
                    held.stanza, held.app
                ));
            }
        }
    }
    let mut found = Vec::new();
    for mut group in [entries, snapshotted, rules] {
        group.sort();
        add_callers(&mut found, group);
    }
    found
}

/// Whether *text* holds a backtick call of *identity*'s name and arity.
fn direct_call(text: &str, identity: &Identity) -> bool {
    wire::calls(text)
        .iter()
        .any(|(name, arity)| *name == identity.name && *arity == identity.arity)
}

/// Whether a rule's Splunk *block* deploys to *tenant*: its `tenants` names
/// it, or it names none.
fn deploys_to(block: &CJson, tenant: &str) -> bool {
    match block.get("tenants") {
        Some(CJson::Array(named)) if !named.is_empty() => {
            named.iter().any(|name| name.as_str() == Some(tenant))
        }
        _ => true,
    }
}

/// Whether *tenant* has a committed snapshot that reads.
pub(crate) fn has_snapshot(workspace: &Workspace, tenant: &str) -> bool {
    matches!(
        opentide_workspace::catalogs::splunk::read(
            workspace.fs().as_ref(),
            workspace.root(),
            tenant
        ),
        Ok(Some(_))
    )
}

/// The snapshot's stanza of *identity* on *tenant*, as a held macro: what a
/// dry run compares an update with ([`rows`]) and what the offline
/// `splunk_macro_name_taken` reads.
fn snapshot_stanza(
    workspace: &Workspace,
    tenant: &str,
    identity: &Identity,
) -> Option<wire::HeldMacro> {
    let (snapshot, _) = opentide_workspace::catalogs::splunk::read(
        workspace.fs().as_ref(),
        workspace.root(),
        tenant,
    )
    .ok()??;
    let held = snapshot
        .macros
        .into_iter()
        .find(|held| held.app == identity.app && held.stanza == identity.stanza())?;
    let entry = serde_json::json!({
        "name": held.stanza,
        "content": {
            "definition": held.definition,
            "args": held.args.join(","),
            "iseval": held.iseval,
            "validation": held.validation,
            "errormsg": held.errormsg,
            "description": held.description,
            "disabled": held.disabled,
        },
        "acl": {
            "app": held.app,
            "owner": held.owner,
            "sharing": held.sharing,
            "removable": held.removable,
        },
    });
    wire::HeldMacro::from_entry(&entry)
}

/// The offline `splunk_macro_name_taken` of the run (splunk-macros-1.0,
/// "Preflight"): each macro the run would create on a tenant with a
/// committed snapshot whose `macros.json` holds its identity, which the
/// state file does not record.
pub(crate) fn names_taken(run: &Run, workspace: &Workspace) -> Vec<Issue> {
    run.items
        .iter()
        .filter(|item| item.writes() && item.recorded.is_none())
        .filter(|item| snapshot_stanza(workspace, &item.tenant, &item.identity).is_some())
        .map(|item| {
            let state = wire::state_path(std::path::Path::new(""), &item.tenant);
            let whose = item.holder.as_ref().map_or_else(
                || {
                    format!(
                        "it is someone else's, an app's own or one made in Splunk Web. Rename \
                         the entry, or adopt the macro by recording it in {}",
                        state.display()
                    )
                },
                |holder| format!("{holder}. Rename the entry"),
            );
            Issue {
                code: wire::NAME_TAKEN,
                message: format!(
                    "the macro {} is on tenant {} (its snapshot holds it) and the state file \
                     does not record it: {whose}",
                    item.identity, item.tenant,
                ),
            }
        })
        .collect()
}

/// The rows the dry run and `--json` show: one per macro and tenant that
/// has an action. A dry run reads `unchanged` from the snapshot: a recorded
/// macro whose stanza there is what the entry would send.
pub(crate) fn rows(run: &Run, workspace: &Workspace) -> Vec<Json> {
    run.items
        .iter()
        .filter_map(|item| {
            let action = item.action(run.retire)?;
            let action = if action == "update" && unchanged_in_snapshot(item, workspace) {
                "unchanged"
            } else {
                action
            };
            let callers = if action == "retirable" || action == "retire" {
                callers(item, run, workspace)
            } else {
                Vec::new()
            };
            Some(item.row(action, &callers))
        })
        .collect()
}

/// Whether the snapshot holds *item*'s recorded stanza as its entry would
/// send it: deploy's own check ([`wire::unchanged`]).
pub(crate) fn unchanged_in_snapshot(item: &Item, workspace: &Workspace) -> bool {
    let (Some(want), Some(_)) = (&item.want, &item.recorded) else {
        return false;
    };
    snapshot_stanza(workspace, &item.tenant, &item.identity)
        .is_some_and(|held| wire::unchanged(want, &held))
}

/// Records *change* to the state file of *tenant*. The new `updated`, when
/// the change records one.
///
/// # Errors
///
/// The file cannot be read or written.
pub(crate) fn record(
    workspace: &Workspace,
    tenant: &str,
    identity: &Identity,
    change: &wire::StateChange,
) -> Result<(), String> {
    if matches!(change, wire::StateChange::Keep) {
        return Ok(());
    }
    let root = workspace.root();
    let mut state: MacroState = wire::load_state(&OsFs, root, tenant)
        .map_err(|error| format!("{}: {}", error.code, error.message))?;
    match change {
        wire::StateChange::Keep => {}
        wire::StateChange::Record(entry) => state.put(entry.clone()),
        wire::StateChange::Forget => {
            state.remove(identity);
        }
    }
    wire::save_state(&OsFs, root, &state).map_err(|error| {
        format!(
            "deployment_state_write_failed: the Splunk macro state of tenant {tenant} could not \
             be written ({error}); record the macro in {} by hand before the next deploy",
            wire::state_path(root, tenant).display()
        )
    })
}

/// *rows* (the plan's `changes`) with each macro's change replaced by its
/// own row ([`rows`]).
pub(crate) fn replace_rows(rows: &mut Vec<Json>, run: &Run, workspace: &Workspace) {
    if run.is_empty() {
        return;
    }
    let own: BTreeSet<String> = run.items.iter().map(Item::id).collect();
    rows.retain(|row| {
        !(row.get("platform").and_then(Json::as_str) == Some(PLATFORM)
            && row
                .get("uuid")
                .and_then(Json::as_str)
                .is_some_and(|uuid| own.contains(uuid)))
    });
    rows.extend(self::rows(run, workspace));
}

#[cfg(test)]
mod tests;
