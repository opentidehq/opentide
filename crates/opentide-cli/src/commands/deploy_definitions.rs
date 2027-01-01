//! The Falco macros and lists of `sysdig.toml` (its `[[macros]]` and
//! `[[lists]]`) in `opentide deploy`
//! (sysdig-falco-1.0, RFC 0029, #3457): which entries a run writes to which
//! Sysdig tenants, in what order, what each does, and the rows the dry run
//! and `--json` show for them.
//!
//! The plan is made once, offline, from the file, the tenants' state files
//! and the run:
//!
//! - **A full run** (it includes `RELEASE` and is not narrowed with `--uuid`
//!   or `--file`) reconciles each tenant it opens with the file: an enabled
//!   entry is created or updated, and an entry the state file records that the
//!   file no longer holds for the tenant is deleted (an append) or reported
//!   retirable (a base), after the rules. One that another workspace of the
//!   repository names on the same backend stays (#6106).
//! - **A narrowed run** writes only the entries the rules it selects name on
//!   the tenant, transitively, and never deletes or retires.
//! - Per tenant, lists go before macros, bases before their appends, and an
//!   entry after the entries it names ([`order`]).
//!
//! The run's sends are `deploy_send`'s `definitions` methods.

use std::collections::{BTreeMap, BTreeSet};

use indexmap::IndexMap;
use opentide_compile::Json as CJson;
use opentide_compile::Owned;
use opentide_compile::plan::{self, Change, Tenant};
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::sysdig::Content;
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::state::inflight::FalcoRecord;
use opentide_workspace::sysdig_falco::{
    self, Body, Entry, Issue, Key, Kind, StateEntry, identifiers,
};
use opentide_workspace::{OsFs, Workspace};

use super::deploy_order::after_needs;
use super::deploy_retire::others::Neighbours;
use crate::json::Json;

/// The platform entries deploy to.
pub(crate) const PLATFORM: &str = opentide_schema::platforms::PlatformId::Sysdig.as_str();

/// One entry's key on one tenant: what the run does with it.
#[derive(Clone, Debug)]
pub(crate) struct Item {
    /// The tenant.
    pub tenant: String,
    /// Kind, name and append flag.
    pub key: Key,
    /// The file's enabled entry for the tenant; `None` for an entry the
    /// state file records and the file no longer holds.
    pub want: Option<Entry>,
    /// What the tenant's state file records for the key.
    pub recorded: Option<StateEntry>,
    /// What other files bind the key to, by other ids, in order: taken when
    /// the tenant no longer holds *recorded*.
    pub also: Vec<StateEntry>,
    /// *recorded* is the inflight record's, not the state file's: the run
    /// writes it into the state file even when the entry is unchanged
    /// ([`owned_by_record`]).
    pub from_record: bool,
    /// The file *recorded* was read from when it is another tenant's of the
    /// backend (`.opentide/states/…`), as a message names it.
    pub elsewhere: Option<String>,
    /// Why the run leaves an entry it would delete to the production run
    /// ([`Ownership::keeps_removed`](crate::commands::deploy_send::Ownership::keeps_removed)).
    pub kept: Option<String>,
    /// A base of this name is written earlier on this tenant.
    pub base_in_run: bool,
}

impl Item {
    /// Whether the run writes the entry (create, update) rather than removes
    /// it.
    pub(crate) fn writes(&self) -> bool {
        self.want.is_some()
    }

    /// The key as a row names it: `list/ci_runners`, `macro/hook/append`.
    pub(crate) fn id(&self) -> String {
        format!(
            "{}/{}{}",
            self.key.kind.as_str(),
            self.key.name,
            if self.key.append { "/append" } else { "" }
        )
    }

    /// What the plan says the run does: `create` or `update` for an entry of
    /// the file; `delete` for an append that left it, `retirable` or, when
    /// the run retires definitions, `retire` for a base that did; `None` for
    /// nothing to do.
    pub(crate) fn action(&self, retire: bool) -> Option<&'static str> {
        if self.writes() {
            return Some(if self.recorded.is_some() {
                "update"
            } else {
                "create"
            });
        }
        self.recorded.as_ref()?;
        Some(if self.key.append {
            "delete"
        } else if retire {
            "retire"
        } else {
            "retirable"
        })
    }

    /// The plan's change row, for a plan that counts what it writes.
    pub(crate) fn change(&self, retire: bool) -> Option<Change> {
        if self.kept.is_some() {
            return None;
        }
        let action = match self.action(retire)? {
            "create" => "create",
            "update" => "update",
            "delete" | "retire" => "delete",
            _ => return None,
        };
        Some(Change {
            platform: PLATFORM.to_owned(),
            tenant: Some(self.tenant.clone()),
            uuid: self.id(),
            name: self.key.name.clone(),
            status: String::new(),
            action,
            fails: false,
            retired: false,
            deselected: false,
        })
    }

    /// The row a dry run and `--json` show for the entry on the tenant
    /// (sysdig-falco-1.0, "Plan, dry run, and `--json`").
    pub(crate) fn row(&self, action: &str, referrers: &[String]) -> Json {
        let mut members = vec![
            ("platform", Json::str(PLATFORM)),
            ("tenant", Json::str(&self.tenant)),
            ("id", Json::str(self.id())),
            ("name", Json::str(&self.key.name)),
            ("action", Json::str(action)),
            ("kind", Json::str(self.key.kind.as_str())),
            ("append", Json::Bool(self.key.append)),
        ];
        if action == "retirable" || action == "retire" {
            members.push((
                "referrers",
                Json::Array(referrers.iter().map(Json::str).collect()),
            ));
        }
        if let Some(why) = &self.kept {
            members.push(("kept", Json::Bool(true)));
            members.push(("reason", Json::str(why)));
        }
        Json::object(members)
    }

    /// The names its text reads: what an entry after it needs.
    fn reads(&self) -> Vec<String> {
        self.want.as_ref().map(Entry::reads).unwrap_or_default()
    }
}

/// What a run does with the file's entries.
#[derive(Debug, Default)]
pub(crate) struct Run {
    /// Each entry on each tenant, per tenant in the order they are sent:
    /// writes first, then what left the file.
    pub items: Vec<Item>,
    /// `--retire-definitions`.
    pub retire: bool,
    /// The file's own entries, all tenants (what a referrer check reads).
    pub file: Vec<Entry>,
    /// What the file breaks: deploy sends nothing for Sysdig while any stands.
    pub issues: Vec<Issue>,
    /// The names of the entries that failed on each tenant: a rule that names
    /// one is held back for the run (sysdig-falco-1.0, "Ordering").
    held: std::sync::Mutex<BTreeMap<String, BTreeSet<String>>>,
    /// The bases this run has retired on each tenant (tenant, kind, name):
    /// what the committed snapshot, taken before the run, still shows, but
    /// the tenant no longer holds, so nothing it names is held by them.
    retired: std::sync::Mutex<BTreeSet<(String, Kind, String)>>,
}

impl Run {
    /// Whether the run has no entry: its plan, and every number of it, is a
    /// rules-only plan's.
    pub(crate) fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// The tenants the entries reach, in order, each once.
    pub(crate) fn tenants(&self) -> Vec<&str> {
        let mut seen: Vec<&str> = Vec::new();
        for item in &self.items {
            if !seen.contains(&item.tenant.as_str()) {
                seen.push(&item.tenant);
            }
        }
        seen
    }

    /// The entries of *tenant*, in the order they are sent.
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

    /// The plan's changes that count toward the bulk guard: creates and
    /// deletes. A recorded entry is an `update` on every run whether or not
    /// its text differs (only the tenant knows), so counting those would
    /// refuse every production push of a tenant with many entries.
    pub(crate) fn bulk_changes(&self) -> Vec<Change> {
        self.changes()
            .into_iter()
            .filter(|change| change.action != "update")
            .collect()
    }

    /// *name* failed on *tenant*: the rules that name it are held back.
    pub(crate) fn hold(&self, tenant: &str, name: &str) {
        self.held
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .entry(tenant.to_owned())
            .or_default()
            .insert(name.to_owned());
    }

    /// The base *name* of *kind* was retired on *tenant* by this run.
    pub(crate) fn retired(&self, tenant: &str, kind: Kind, name: &str) {
        self.retired
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .insert((tenant.to_owned(), kind, name.to_owned()));
    }

    /// Whether this run retired the base *name* of *kind* on *tenant*.
    fn has_retired(&self, tenant: &str, kind: Kind, name: &str) -> bool {
        self.retired
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .contains(&(tenant.to_owned(), kind, name.to_owned()))
    }

    /// The entry that failed on *tenant* that *body* (a rule's request body)
    /// names, if any.
    pub(crate) fn holding(&self, tenant: &str, body: &[u8]) -> Option<String> {
        let held = self
            .held
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let names = held.get(tenant)?;
        words_of_body(body)
            .into_iter()
            .find(|word| names.contains(word))
    }

    /// The state entries of the appends to the base *item* on its tenant: the
    /// ids Sysdig deletes with it.
    pub(crate) fn appends_of(&self, item: &Item, state: &sysdig_falco::State) -> Vec<StateEntry> {
        state
            .entries
            .iter()
            .filter(|entry| {
                entry.append && entry.name == item.key.name && entry.kind == item.key.kind.as_str()
            })
            .cloned()
            .collect()
    }
}

/// The identifiers of every string in *json*, read from the parsed values: in
/// the serialised text a newline is `\n`, which would join the `n` to the
/// name after it.
pub(crate) fn words_of(json: &CJson) -> Vec<String> {
    fn walk(json: &CJson, out: &mut Vec<String>) {
        match json {
            CJson::Str(text) => out.extend(identifiers(text)),
            CJson::Array(items) => items.iter().for_each(|item| walk(item, out)),
            CJson::Object(members) => members.values().for_each(|item| walk(item, out)),
            _ => {}
        }
    }
    let mut out = Vec::new();
    walk(json, &mut out);
    out
}

/// The identifiers of every string of a request *body* (JSON); of the text
/// itself when it is no JSON.
fn words_of_body(body: &[u8]) -> Vec<String> {
    fn walk(json: &serde_json::Value, out: &mut Vec<String>) {
        match json {
            serde_json::Value::String(text) => out.extend(identifiers(text)),
            serde_json::Value::Array(items) => items.iter().for_each(|item| walk(item, out)),
            serde_json::Value::Object(members) => {
                members.values().for_each(|item| walk(item, out));
            }
            _ => {}
        }
    }
    match serde_json::from_slice::<serde_json::Value>(body) {
        Ok(json) => {
            let mut out = Vec::new();
            walk(&json, &mut out);
            out
        }
        Err(_) => identifiers(&String::from_utf8_lossy(body)),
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
    /// The entries a narrowed run names by their key on a tenant
    /// (tenant, key): a drift fix's. Written beside the entries the selected
    /// rules name; none for a run that names none.
    pub keys: &'a [(String, Key)],
    /// The rules the run sends to Sysdig, by tenant: what a narrowed run's
    /// entries are named by.
    pub rules: &'a IndexMap<String, Vec<String>>,
    /// The environment: what tells the tenants of one backend.
    pub env: &'a crate::env::Env,
    /// Which tenants' Falco records the plan reads, and which of their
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
            span: 0..0,
        });
    })
    .ok()
}

/// What *tenant*'s Falco record binds, by the run's
/// [`Ownership`](crate::commands::deploy_send::Ownership): each entry it
/// binds, by the record's id, with the checks of a recorded one.
///
/// - A production run (deployment-state 1.33, "Production reads the records
///   for ownership"; sysdig-falco 1.3) reads a tenant that accepts `RELEASE`,
///   for the entries a change not known to be closed holds, and those whose
///   key the run's file (*file*, the tenant's enabled entries) defines, which
///   retire hands to production (sysdig-falco 1.4); it updates them and
///   writes them into the state file, never the record.
/// - A pull-request run reads every tenant, every entry: the record is where
///   it records what it creates, and how a rerun finds it (sysdig-falco 1.3,
///   "Pull-request staging").
/// - Drift reads a `PREVIEW`-only tenant's, whose state it is.
/// - An entry carries no marker, so what binds it on another tenant of the
///   backend is read too (deployment-state 1.46, "Tenants of one backend"):
///   through a `PREVIEW`-only tenant, production's state file, after the
///   record; in a production run, for the keys *file* defines, the
///   `PREVIEW`-only tenants' records, after the tenant's own.
///
/// # Errors
///
/// The record does not read: the tenant's ownership is unknown, so the run
/// is refused as for a state file out of shape.
fn owned_by_record(
    search: &Search<'_>,
    tenant: &Tenant,
    file: &[&Entry],
) -> Result<BTreeMap<Key, Vec<Bound>>, opentide_workspace::state::shard::StateError> {
    let config = &search.owned.config;
    let ownership = search.ownership;
    let release = releases(search, tenant);
    let mut owned: BTreeMap<Key, Vec<Bound>> = BTreeMap::new();
    if !ownership.reads(release) {
        return Ok(owned);
    }
    let workspace = search.workspace;
    let (fs, root) = (workspace.fs(), workspace.root());
    let defined = |key: &Key| file.iter().any(|held| held.key() == *key);
    let load = |tenant: &str| {
        FalcoRecord::load(fs.as_ref(), root, tenant).map_err(|error| {
            let dir = opentide_workspace::state::inflight::falco_record_dir(root);
            crate::commands::deploy_send::slashed_record(error, root, &dir, tenant)
        })
    };
    let across = ownership.across(release, (config, search.env), (PLATFORM, &tenant.name));
    for entry in load(&tenant.name)?.entries {
        if ownership.binds(&entry.changes, defined(&entry.key)) {
            let bound = StateEntry::new(&entry.key, &entry.id, entry.version);
            owned.entry(entry.key).or_default().push((bound, None));
        }
    }
    for peer in &across.states {
        let state = sysdig_falco::load_state(fs.as_ref(), root, peer)?;
        for entry in state.entries {
            if let Some(key) = entry.key() {
                let file = format!(".opentide/states/sysdig-falco/{peer}.json");
                owned.entry(key).or_default().push((entry, Some(file)));
            }
        }
    }
    for peer in &across.records {
        for entry in load(peer)?.entries {
            if defined(&entry.key) {
                let bound = StateEntry::new(&entry.key, &entry.id, entry.version);
                let file = format!(".opentide/inflight/sysdig-falco/{peer}.json");
                owned
                    .entry(entry.key)
                    .or_default()
                    .push((bound, Some(file)));
            }
        }
    }
    Ok(owned)
}

/// What binds an entry beside the tenant's state file, and the file that says
/// so when it is another tenant's.
type Bound = (StateEntry, Option<String>);

/// What binds one entry ([`bound_by`]), as [`Item`] holds it.
struct Binding {
    recorded: Option<StateEntry>,
    also: Vec<StateEntry>,
    from_record: bool,
    elsewhere: Option<String>,
}

/// What binds an entry the tenant's state file binds as *held* and *others*
/// bind too: the state file wins, then *others* in order, and what remains
/// under another id is taken when the first is gone from the tenant.
fn bound_by(held: Option<&StateEntry>, others: &[Bound]) -> Binding {
    let mut all = held
        .map(|held| (held.clone(), None))
        .into_iter()
        .chain(others.iter().cloned());
    let (recorded, elsewhere) = all
        .next()
        .map_or((None, None), |(first, file)| (Some(first), file));
    let mut also: Vec<StateEntry> = Vec::new();
    for (other, _) in all {
        if !recorded.iter().chain(&also).any(|seen| seen.id == other.id) {
            also.push(other);
        }
    }
    Binding {
        from_record: held.is_none() && recorded.is_some(),
        recorded,
        also,
        elsewhere,
    }
}

/// Whether *tenant* accepts `RELEASE`.
fn releases(search: &Search<'_>, tenant: &Tenant) -> bool {
    let tables = plan::tenants(&search.owned.config, &PlatformKey::new(PLATFORM));
    crate::commands::deploy_send::accepts_release(tables, &tenant.name)
}

/// Whether the state file of *tenant* of the workspace at *root* binds the
/// entry *id*.
///
/// # Errors
///
/// The file does not read.
pub(super) fn state_binds(
    fs: &dyn opentide_workspace::FileSystem,
    root: &std::path::Path,
    tenant: &str,
    id: &str,
) -> Result<bool, String> {
    sysdig_falco::load_state(fs, root, tenant)
        .map(|state| state.entries.iter().any(|held| held.id == id))
        .map_err(|error| error.to_string())
}

/// Why the run leaves the entry *item*, which left the file: to the
/// production run (deployment-state 1.46), or because another workspace of
/// the repository has it (#6106). `None` when it deletes it, or only reports
/// it.
fn kept(
    search: &Search<'_>,
    neighbours: &Neighbours<'_>,
    tenant: &Tenant,
    item: &Item,
) -> Option<String> {
    if !matches!(item.action(search.retire)?, "delete" | "retire") {
        return None;
    }
    let id = &item.recorded.as_ref()?.id;
    let production = search.ownership.keeps_removed(
        releases(search, tenant),
        (&search.owned.config, search.env),
        (PLATFORM, &tenant.name),
        !item.key.append,
    );
    let why = match production {
        Some(why) => why,
        None => {
            let fs = search.workspace.fs().as_ref();
            let at = (PLATFORM, tenant.name.as_str());
            let holder = neighbours.holder(&search.owned.config, at, |root, peer| {
                state_binds(fs, root, peer, id)
            })?;
            format!(
                "{holder}, so it is not deleted there: nothing was sent. When the entry is that \
                 workspace's alone, remove it from .opentide/states/sysdig-falco/{}.json of this \
                 workspace to end this warning.",
                tenant.name
            )
        }
    };
    Some(format!(
        "the {} '{}'{} left {}, and the state file of tenant {:?} names it (id {id}); {why}",
        item.key.kind.as_str(),
        item.key.name,
        if item.key.append { " (an append)" } else { "" },
        sysdig_falco::FILE,
        tenant.name,
    ))
}

/// Whether the run opens *tenant*: a full run, when it carries one of the
/// tenant's strategies; a narrowed one, when a selected rule goes there.
fn tenant_opened(search: &Search<'_>, tenant: &Tenant, full: bool) -> bool {
    opened(
        full,
        &tenant.strategies,
        search.runs,
        search.rules.contains_key(&tenant.name)
            || search.keys.iter().any(|(name, _)| name == &tenant.name),
    )
}

/// [`tenant_opened`]'s rule: a full run opens a tenant that has one of the
/// run's strategies; a narrowed one, a tenant a selected rule goes to.
fn opened(
    full: bool,
    tenant_strategies: &[StatusStrategy],
    run_strategies: &[StatusStrategy],
    has_rules: bool,
) -> bool {
    if full {
        tenant_strategies
            .iter()
            .any(|held| run_strategies.contains(held))
    } else {
        has_rules
    }
}

/// Whether the run is narrowed and opens none of *tenants*: it has no entry
/// to write, so it does not read the file, the dry run as the real run
/// (#3915). A file that breaks a constraint stops the sends for Sysdig, and
/// there are none.
fn opens_no_tenant(search: &Search<'_>, tenants: &[Tenant], full: bool) -> bool {
    !full
        && !tenants
            .iter()
            .any(|tenant| tenant_opened(search, tenant, full))
}

/// The run's entries.
pub(crate) fn plan(search: &Search<'_>) -> Run {
    let mut run = Run {
        retire: search.retire,
        ..Run::default()
    };
    let workspace = search.workspace;
    let config = &search.owned.config;
    if search.platform.is_some_and(|only| only != PLATFORM)
        || !plan::enabled_with(config, &[])
            .iter()
            .any(|name| name == PLATFORM)
    {
        return run;
    }
    let tenants: Vec<Tenant> = plan::tenants(config, &PlatformKey::new(PLATFORM))
        .iter()
        .map(Tenant::from_config)
        .collect();
    let full = search.runs.contains(&StatusStrategy::Release) && !search.selecting;
    if opens_no_tenant(search, &tenants, full) {
        return run;
    }
    let names: Vec<String> = tenants.iter().map(|tenant| tenant.name.clone()).collect();
    let root = workspace.root();
    let read = sysdig_falco::read(workspace.fs().as_ref(), root, &names);
    run.issues.clone_from(&read.issues);
    if !run.issues.is_empty() {
        return run;
    }
    run.file.clone_from(&read.entries);
    let neighbours = Neighbours::of(workspace, search.env);
    let mut items: Vec<Item> = Vec::new();
    for tenant in &tenants {
        if !tenant_opened(search, tenant, full) {
            continue;
        }
        // A state file out of shape is refused, not skipped: a run that
        // planned nothing for the tenant would send rules that name entries
        // it never wrote.
        let state = sysdig_falco::load_state(workspace.fs().as_ref(), root, &tenant.name);
        let Some(state) = refused_on(&mut run.issues, state) else {
            continue;
        };
        let file: Vec<&Entry> = read.on(&tenant.name).collect();
        if file.is_empty() && state.entries.is_empty() {
            continue;
        }
        // So is a record out of shape: the tenant's ownership is unknown.
        let Some(owned) = refused_on(&mut run.issues, owned_by_record(search, tenant, &file))
        else {
            continue;
        };
        let wanted: Option<BTreeSet<String>> = (!full).then(|| {
            named_by_rules(
                workspace,
                search
                    .rules
                    .get(&tenant.name)
                    .map_or(&[][..], Vec::as_slice),
                &file,
            )
        });
        for entry in &file {
            let chosen = search
                .keys
                .iter()
                .any(|(name, key)| name == &tenant.name && key == &entry.key());
            if !chosen
                && wanted
                    .as_ref()
                    .is_some_and(|wanted| !wanted.contains(&entry.name))
            {
                continue;
            }
            let key = entry.key();
            let others = owned.get(&key).map_or(&[][..], Vec::as_slice);
            let bound = bound_by(state.get(&key), others);
            items.push(Item {
                tenant: tenant.name.clone(),
                recorded: bound.recorded,
                also: bound.also,
                from_record: bound.from_record,
                elsewhere: bound.elsewhere,
                kept: None,
                key,
                want: Some((*entry).clone()),
                base_in_run: false,
            });
        }
        if full {
            left_the_file(search, &neighbours, &mut items, tenant, (&state, &file));
        }
    }
    run.items = removals_after_their_readers(order(items), workspace);
    run
}

/// A full run's items for the entries the state file records on *tenant* and
/// the file no longer holds for it: an append to delete, a base to retire or
/// to report retirable.
fn left_the_file(
    search: &Search<'_>,
    neighbours: &Neighbours<'_>,
    items: &mut Vec<Item>,
    tenant: &Tenant,
    (state, file): (&sysdig_falco::State, &[&Entry]),
) {
    for recorded in &state.entries {
        let Some(key) = recorded.key() else { continue };
        if file.iter().any(|entry| entry.key() == key) {
            continue;
        }
        let mut item = Item {
            tenant: tenant.name.clone(),
            key,
            want: None,
            recorded: Some(recorded.clone()),
            also: Vec::new(),
            from_record: false,
            elsewhere: None,
            kept: None,
            base_in_run: false,
        };
        item.kept = kept(search, neighbours, tenant, &item);
        items.push(item);
    }
}

/// *items* with each tenant's removals reordered so that an entry goes before
/// the entries it names (sysdig-falco-1.0, "Ordering"): the committed
/// snapshot says what a removed entry names, since the file no longer does.
/// Writes keep their places; an append stays before the base it hangs on.
fn removals_after_their_readers(items: Vec<Item>, workspace: &Workspace) -> Vec<Item> {
    let mut tenants: Vec<String> = Vec::new();
    for item in &items {
        if !tenants.contains(&item.tenant) {
            tenants.push(item.tenant.clone());
        }
    }
    let mut ordered: Vec<Item> = Vec::with_capacity(items.len());
    for tenant in tenants {
        let (writes, removals): (Vec<Item>, Vec<Item>) = items
            .iter()
            .filter(|item| item.tenant == tenant)
            .cloned()
            .partition(Item::writes);
        ordered.extend(writes);
        if removals.len() < 2 {
            ordered.extend(removals);
            continue;
        }
        let Ok(Some((snapshot, _))) = opentide_workspace::catalogs::sysdig::read(
            workspace.fs().as_ref(),
            workspace.root(),
            &tenant,
        ) else {
            ordered.extend(removals);
            continue;
        };
        let mut reads: BTreeMap<(Kind, &str), BTreeSet<String>> = BTreeMap::new();
        for entry in &snapshot.macros {
            reads
                .entry((Kind::Macro, entry.name.as_str()))
                .or_default()
                .extend(identifiers(&entry.condition));
        }
        for entry in &snapshot.lists {
            reads
                .entry((Kind::List, entry.name.as_str()))
                .or_default()
                .extend(entry.items.iter().cloned());
        }
        ordered.extend(readers_first(removals, &reads));
    }
    ordered
}

/// *removals* with each entry before the entries its snapshot text *reads*
/// names, every append before its base; otherwise in the order given.
fn readers_first(
    removals: Vec<Item>,
    reads: &BTreeMap<(Kind, &str), BTreeSet<String>>,
) -> Vec<Item> {
    let needs: Vec<Vec<usize>> = removals
        .iter()
        .map(|item| {
            let hangs_on_it = |other: &Item| {
                !item.key.append
                    && other.key.append
                    && other.key.kind == item.key.kind
                    && other.key.name == item.key.name
            };
            let names_it = |other: &Item| {
                other.key.name != item.key.name
                    && reads
                        .get(&(other.key.kind, other.key.name.as_str()))
                        .is_some_and(|words| words.contains(&item.key.name))
            };
            let mut before = positions(&removals, &hangs_on_it);
            before.extend(positions(&removals, &names_it));
            before
        })
        .collect();
    after_needs(removals, &needs)
}

/// The positions of the *items* that are *wanted*, in order.
fn positions(items: &[Item], wanted: &dyn Fn(&Item) -> bool) -> Vec<usize> {
    (0..items.len()).filter(|&at| wanted(&items[at])).collect()
}

/// The names of the entries of `sysdig.toml` that a narrowed deploy of the
/// rule *uuid* to *tenant* sends with it: what [`search`] chooses for a run
/// that is not full (the entries the rule names, transitively through the
/// entries that carry them, that the file holds on the tenant). A drift fix
/// asks it, so the entries it holds a deploy back for are those the deploy
/// sends. `None` when the file does not read: the deploy refuses, and every
/// entry is taken as sent.
pub(crate) fn entries_sent_with_rule(
    workspace: &Workspace,
    owned: &Owned,
    tenant: &str,
    uuid: &str,
) -> Option<BTreeSet<String>> {
    let tenant_names: Vec<String> = plan::tenants(&owned.config, &PlatformKey::new(PLATFORM))
        .iter()
        .map(|table| Tenant::from_config(table).name)
        .collect();
    let read = sysdig_falco::read(workspace.fs().as_ref(), workspace.root(), &tenant_names);
    if !read.issues.is_empty() {
        return None;
    }
    let file: Vec<&Entry> = read.on(tenant).collect();
    let mut named = named_by_rules(workspace, &[uuid.to_owned()], &file);
    named.retain(|name| file.iter().any(|entry| &entry.name == name));
    Some(named)
}

/// The names the rules of *uuids* name on a tenant, and, transitively, the
/// names the entries of *file* that carry them name.
fn named_by_rules(workspace: &Workspace, uuids: &[String], file: &[&Entry]) -> BTreeSet<String> {
    let index = workspace.index();
    let mut named: BTreeSet<String> = BTreeSet::new();
    for uuid in uuids {
        let Some(root) = index.get("rule", uuid).and_then(|object| object.root()) else {
            continue;
        };
        let data = CJson::from_node(root);
        if let Some(block) = data
            .get("configurations")
            .and_then(|configurations| configurations.get(PLATFORM))
        {
            named.extend(words_of(block));
        }
    }
    loop {
        let before = named.len();
        let more: Vec<String> = file
            .iter()
            .filter(|entry| named.contains(&entry.name))
            .flat_map(|entry| entry.reads())
            .collect();
        named.extend(more);
        if named.len() == before {
            return named;
        }
    }
}

/// *items* in the order a tenant's run sends them (sysdig-falco-1.0,
/// "Ordering"): per tenant the writes, lists before macros, bases before
/// appends, then by name, each after the entries its text names; then what
/// left the file.
pub(crate) fn order(items: Vec<Item>) -> Vec<Item> {
    let mut tenants: Vec<String> = Vec::new();
    for item in &items {
        if !tenants.contains(&item.tenant) {
            tenants.push(item.tenant.clone());
        }
    }
    let mut ordered = Vec::with_capacity(items.len());
    for tenant in tenants {
        let mut mine: Vec<Item> = items
            .iter()
            .filter(|item| item.tenant == tenant)
            .cloned()
            .collect();
        // Writes first, lists before macros, bases before appends; removals
        // after, macros before lists (a macro may name a list, never the
        // other way round) and appends before the bases they hang on.
        mine.sort_by(|a, b| {
            let rank = |item: &Item| {
                (
                    !item.writes(),
                    (item.key.kind == Kind::Macro) == item.writes(),
                    item.key.append == item.writes(),
                )
            };
            (rank(a), &a.key.name).cmp(&(rank(b), &b.key.name))
        });
        // A base written earlier in the run is what an append needs.
        let written: BTreeSet<(Kind, String)> = mine
            .iter()
            .filter(|item| item.writes() && !item.key.append)
            .map(|item| (item.key.kind, item.key.name.clone()))
            .collect();
        for item in &mut mine {
            let base = (item.key.kind, item.key.name.clone());
            if item.writes() && item.key.append {
                item.base_in_run = written.contains(&base);
            }
        }
        ordered.extend(after_what_they_name(mine));
    }
    ordered
}

/// *items* with each entry after the writes of the entries it names.
fn after_what_they_name(items: Vec<Item>) -> Vec<Item> {
    let mut by_name: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (at, item) in items.iter().enumerate() {
        if item.writes() {
            by_name.entry(item.key.name.as_str()).or_default().push(at);
        }
    }
    let needs: Vec<Vec<usize>> = items
        .iter()
        .map(|item| {
            if !item.writes() {
                return Vec::new();
            }
            item.reads()
                .iter()
                .filter_map(|read| by_name.get(read.as_str()))
                .flatten()
                .copied()
                .filter(|&needed| items[needed].key.name != item.key.name)
                .collect()
        })
        .collect();
    after_needs(items, &needs)
}

/// What still names the base *item* on its tenant, for a run that retires it
/// and for the `referrers` of a retirable base (sysdig-falco-1.0, "Retiring a
/// base", check 3), as far as the workspace and the committed snapshot show:
/// the rules whose Sysdig block names it, the file's other entries for the
/// tenant that name it or append to it, and the snapshot's macros that name
/// it. Console rules are not seen.
pub(crate) fn referrers(item: &Item, run: &Run, workspace: &Workspace) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    let name = item.key.name.as_str();
    for rule in workspace.index().rules() {
        let Some(root) = rule.root() else { continue };
        let data = CJson::from_node(root);
        let Some(block) = data
            .get("configurations")
            .and_then(|configurations| configurations.get(PLATFORM))
        else {
            continue;
        };
        if words_of(block).iter().any(|word| word == name) {
            let title = data
                .get("name")
                .and_then(CJson::as_str)
                .unwrap_or(&rule.uuid);
            found.push(format!("rule {} ({title})", rule.uuid));
        }
    }
    for entry in &run.file {
        if !entry.enabled || !entry.tenants.contains(&item.tenant) {
            continue;
        }
        if (entry.append && entry.name == name && entry.kind() == item.key.kind)
            || entry.reads().iter().any(|word| word == name)
        {
            found.push(format!(
                "{} '{}'{} of {}",
                entry.kind().as_str(),
                entry.name,
                if entry.append { " (append)" } else { "" },
                sysdig_falco::FILE
            ));
        }
    }
    if let Ok(Some((snapshot, _))) = opentide_workspace::catalogs::sysdig::read(
        workspace.fs().as_ref(),
        workspace.root(),
        &item.tenant,
    ) {
        for entry in &snapshot.macros {
            // A macro this run retired is gone from the tenant, whatever the
            // snapshot, taken before the run, shows.
            if entry.name != name
                && !run.has_retired(&item.tenant, Kind::Macro, &entry.name)
                && identifiers(&entry.condition)
                    .iter()
                    .any(|word| word == name)
            {
                found.push(format!("macro {} (snapshot)", entry.name));
            }
        }
    }
    found.sort();
    found.dedup();
    found
}

/// Whether *tenant* has a committed snapshot that reads.
pub(crate) fn has_snapshot(workspace: &Workspace, tenant: &str) -> bool {
    matches!(
        opentide_workspace::catalogs::sysdig::read(
            workspace.fs().as_ref(),
            workspace.root(),
            tenant
        ),
        Ok(Some(_))
    )
}

/// The rows the dry run and `--json` show: one per entry and tenant that has
/// an action. A dry run reads `unchanged` from the snapshot: a base the
/// snapshot holds as the state file's id alone, with the text the file has.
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
            let referrers = if action == "retirable" || action == "retire" {
                referrers(item, run, workspace)
            } else {
                Vec::new()
            };
            Some(item.row(action, &referrers))
        })
        .collect()
}

fn unchanged_in_snapshot(item: &Item, workspace: &Workspace) -> bool {
    let (Some(want), Some(recorded)) = (&item.want, &item.recorded) else {
        return false;
    };
    if item.key.append {
        return false;
    }
    let Ok(Some((snapshot, _))) = opentide_workspace::catalogs::sysdig::read(
        workspace.fs().as_ref(),
        workspace.root(),
        &item.tenant,
    ) else {
        return false;
    };
    let id: Option<i64> = recorded.id.parse().ok();
    match &want.body {
        Body::Condition(text) => snapshot.macros.iter().any(|held| {
            held.name == item.key.name
                && Some(held.ids.as_slice()) == id.as_ref().map(std::slice::from_ref)
                && held.condition.trim_end() == text.trim_end()
        }),
        Body::Items(items) => snapshot.lists.iter().any(|held| {
            held.name == item.key.name
                && Some(held.ids.as_slice()) == id.as_ref().map(std::slice::from_ref)
                && held.items == *items
        }),
    }
}

/// The content of the entry as the connector sends it.
pub(crate) fn content(entry: &Entry) -> Content {
    match &entry.body {
        Body::Condition(text) => Content::Condition(text.clone()),
        Body::Items(items) => Content::Items(items.clone()),
    }
}

/// The state files of the tenants of *run*, written as they stand.
pub(crate) fn state_of(workspace: &Workspace, tenant: &str) -> sysdig_falco::State {
    sysdig_falco::load_state(workspace.fs().as_ref(), workspace.root(), tenant)
        .unwrap_or_else(|_| sysdig_falco::State::empty(tenant))
}

/// Records *change* to the state file of *tenant*.
///
/// # Errors
///
/// The file cannot be read or written.
pub(crate) fn record(
    workspace: &Workspace,
    tenant: &str,
    key: &Key,
    change: &opentide_connectors::sysdig::BindingChange,
) -> Result<Option<String>, String> {
    use opentide_connectors::sysdig::BindingChange;
    if matches!(change, BindingChange::Keep) {
        return Ok(None);
    }
    let root = workspace.root();
    let mut state = sysdig_falco::load_state(&OsFs, root, tenant)
        .map_err(|error| format!("{}: {}", error.code, error.message))?;
    let mut recorded = None;
    match change {
        BindingChange::Keep => {}
        BindingChange::Record(entry) => {
            let fresh = state.get(key).map(|held| held.id.as_str()) != Some(entry.id.as_str());
            if fresh {
                recorded = Some(entry.id.clone());
            }
            state.put(entry.clone());
        }
        BindingChange::Forget => {
            state.remove(key);
        }
    }
    sysdig_falco::save_state(&OsFs, root, &state).map_err(|error| {
        format!(
            "deployment_state_write_failed: the Sysdig Falco state of tenant {tenant} could not \
             be written ({error}); record the entry in {} by hand before the next deploy",
            sysdig_falco::state_path(root, tenant).display()
        )
    })?;
    Ok(recorded)
}

/// *rows* (the plan's `changes`) with each entry's change replaced by its own
/// row ([`rows`]).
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
mod tests {
    use super::*;

    /// An entry on tenant `eu3`, built as the file's reader builds one
    /// (`Entry` is non-exhaustive).
    fn entry(name: &str, kind: Kind, append: bool, text: &str) -> Entry {
        let table = match kind {
            Kind::Macro => format!(
                "[[macros]]\nname = \"{name}\"\ntenants = [\"eu3\"]\ncondition = \"{text}\"\nappend = {append}\n"
            ),
            Kind::List => {
                let items: Vec<&str> = text.split(',').collect();
                format!(
                    "[[lists]]\nname = \"{name}\"\ntenants = [\"eu3\"]\nitems = {items:?}\nappend = {append}\n"
                )
            }
        };
        let fs = opentide_workspace::MemoryFs::new();
        fs.write(format!("/x/{}", sysdig_falco::FILE), table);
        sysdig_falco::read(&fs, std::path::Path::new("/x"), &["eu3".to_owned()])
            .entries
            .remove(0)
    }

    fn item(want: Option<Entry>, key: Key, recorded: Option<StateEntry>) -> Item {
        Item {
            tenant: "eu3".to_owned(),
            key,
            want,
            recorded,
            also: Vec::new(),
            from_record: false,
            elsewhere: None,
            kept: None,
            base_in_run: false,
        }
    }

    fn writes(name: &str, kind: Kind, append: bool, text: &str) -> Item {
        let wanted = entry(name, kind, append, text);
        let key = wanted.key();
        item(Some(wanted), key, None)
    }

    fn removes(name: &str, kind: Kind, append: bool) -> Item {
        let key = Key {
            kind,
            name: name.to_owned(),
            append,
        };
        let recorded = StateEntry::new(&key, "7", Some(1));
        item(None, key, Some(recorded))
    }

    fn names(items: &[Item]) -> Vec<String> {
        items.iter().map(Item::id).collect()
    }

    /// A narrowed run writes the entry its key names on the tenant it names
    /// it on, and no other: not the tenant's other entries, and not the same
    /// entry on another tenant the run reaches for a rule.
    #[test]
    fn a_key_chooses_its_entry_on_its_tenant_alone() {
        use opentide_schema::vocab::Vocabularies;
        use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions};
        use std::path::PathBuf;
        use std::sync::Arc;

        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations/platforms");
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            "[platform]\nenabled = true\nname = \"Sysdig\"\n\n\
             [[tenants]]\nname = \"eu3\"\n[tenants.setup]\nurl = \"https://eu3.example\"\n\n\
             [[tenants]]\nname = \"us1\"\n[tenants.setup]\nurl = \"https://us1.example\"\n\n\
             [[lists]]\nname = \"first\"\ntenants = [\"eu3\", \"us1\"]\nitems = [\"a\"]\n\n\
             [[lists]]\nname = \"second\"\ntenants = [\"eu3\", \"us1\"]\nitems = [\"b\"]\n"
                .to_owned(),
        );
        let workspace = Workspace::open(
            fs as Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        let owned = Owned::new(
            &Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap();
        let first = Key {
            kind: Kind::List,
            name: "first".to_owned(),
            append: false,
        };
        let keys = [("eu3".to_owned(), first)];
        // A rule goes to `us1`, which opens it for the run.
        let mut rules = IndexMap::new();
        rules.insert(
            "us1".to_owned(),
            vec!["00000000-0000-4000-8099-000000000001".to_owned()],
        );
        let run = plan(&Search {
            workspace: &workspace,
            owned: &owned,
            runs: &[StatusStrategy::Preview],
            platform: Some(PLATFORM),
            retire: false,
            selecting: true,
            keys: &keys,
            rules: &rules,
            env: &crate::env::Env::default(),
            ownership: crate::commands::deploy_send::Ownership::StateFile,
        });
        assert!(run.issues.is_empty(), "{:?}", run.issues);
        let planned: Vec<(&str, &str)> = run
            .items
            .iter()
            .map(|item| (item.tenant.as_str(), item.key.name.as_str()))
            .collect();
        assert_eq!(planned, [("eu3", "first")]);
    }

    #[test]
    fn a_full_run_opens_a_tenant_with_a_run_strategy_and_a_narrowed_one_a_tenant_with_rules() {
        use StatusStrategy::{Preview, Release};
        assert!(opened(true, &[Release], &[Preview, Release], false));
        assert!(!opened(true, &[Release], &[Preview], true));
        assert!(!opened(true, &[], &[Release], true));
        assert!(opened(false, &[Release], &[Preview], true));
        assert!(!opened(false, &[Release], &[Release], false));
    }

    #[test]
    fn the_bulk_count_holds_creates_and_deletes_but_not_updates() {
        let mut update = writes("u", Kind::List, false, "1");
        update.recorded = Some(StateEntry::new(&update.key, "5", Some(1)));
        let run = Run {
            items: vec![
                writes("c", Kind::List, false, "1"),
                update,
                removes("d", Kind::List, true),
                removes("r", Kind::List, false),
            ],
            ..Run::default()
        };
        let counted: Vec<(String, &str)> = run
            .bulk_changes()
            .into_iter()
            .map(|change| (change.name, change.action))
            .collect();
        assert_eq!(
            counted,
            [("c".to_owned(), "create"), ("d".to_owned(), "delete")]
        );
        assert_eq!(run.changes().len(), 3);
    }

    #[test]
    fn the_appends_of_a_base_are_those_of_its_kind_and_name_only() {
        let key = |kind: Kind, name: &str, append: bool| Key {
            kind,
            name: name.to_owned(),
            append,
        };
        let mut state = sysdig_falco::State::empty("eu3");
        for (kind, name, append, id) in [
            (Kind::List, "a", false, "1"),
            (Kind::List, "a", true, "2"),
            (Kind::List, "b", true, "3"),
            (Kind::Macro, "a", true, "4"),
        ] {
            state.put(StateEntry::new(&key(kind, name, append), id, None));
        }
        let base = removes("a", Kind::List, false);
        let ids: Vec<String> = Run::default()
            .appends_of(&base, &state)
            .into_iter()
            .map(|entry| entry.id)
            .collect();
        assert_eq!(ids, ["2"]);
    }

    #[test]
    fn names_are_read_from_strings_inside_arrays_too() {
        let json = CJson::parse(r#"{"a": ["x_one", {"b": ["y_two"]}], "c": "z_three"}"#).unwrap();
        assert_eq!(words_of(&json), ["x_one", "y_two", "z_three"]);
        let body = br#"{"a": ["x_one", {"b": ["y_two"]}], "c": "z_three", "n": 7}"#;
        assert_eq!(words_of_body(body), ["x_one", "y_two", "z_three"]);
        assert_eq!(
            words_of_body(b"not json at all"),
            ["not", "json", "at", "all"]
        );
    }

    const RULE_UUID: &str = "00000000-0000-4000-8099-000000000203";

    /// A temporary workspace with a Sysdig tenant `eu3`, a tuning rule that
    /// names `in_rule`, and a snapshot of the tenant.
    fn snapshot_workspace(macros: &str, lists: &str) -> (tempfile::TempDir, Workspace) {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let platforms = root.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("sysdig.toml"),
            "[platform]\nenabled = true\nname = \"Sysdig\"\n\n[[tenants]]\nname = \"eu3\"\n[tenants.setup]\nurl = \"https://sysdig.invalid\"\napi_token = \"$T\"\n",
        )
        .unwrap();
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::write(
            root.join("objects/rules/shell.yaml"),
            format!(
                "name: Tune the shell rule\nmetadata:\n  uuid: {RULE_UUID}\n  schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Tunes it.\nresponse:\n  alert_severity: High\nconfigurations:\n  sysdig:\n    schema: platform::sysdig::1.0\n    status: PRODUCTION\n    append_to_rule: Terminal shell in container\n    condition: and not proc.name in (in_rule)\n"
            ),
        )
        .unwrap();
        let folder = root.join(".opentide/catalogs/sysdig/eu3");
        std::fs::create_dir_all(&folder).unwrap();
        for (file, body) in [
            (
                "meta.json",
                r#"{"taken":"2026-12-11T00:00:00Z","tenant":"eu3","url":"https://sysdig.invalid"}"#,
            ),
            ("policies.json", "[]"),
            ("rules.json", "[]"),
            ("macros.json", macros),
            ("lists.json", lists),
        ] {
            std::fs::write(folder.join(file), body).unwrap();
        }
        let workspace = Workspace::open_os(Some(root.to_path_buf())).unwrap();
        (dir, workspace)
    }

    #[test]
    fn a_rule_deploy_sends_the_entries_the_rule_names_and_no_others() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/golden/fixtures/deploy-falco-definitions");
        let workspace = Workspace::open_os(Some(root)).unwrap();
        let owned = Owned::new(
            &opentide_schema::vocab::Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap();
        let tune = "00000000-0000-4000-8099-000000000310";
        // The rule's condition names `ci_runners`: that list is sent with it,
        // and neither the macro it appends to nor the switched-off list is.
        let sent = entries_sent_with_rule(&workspace, &owned, "eu3", tune).unwrap();
        assert_eq!(sent.into_iter().collect::<Vec<_>>(), ["ci_runners"]);
        // A rule the workspace does not hold names nothing.
        let none = entries_sent_with_rule(&workspace, &owned, "eu3", "no-such-rule").unwrap();
        assert!(none.is_empty());
    }

    fn owned_of(workspace: &Workspace) -> Owned {
        Owned::new(
            &opentide_schema::vocab::Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap()
    }

    #[test]
    fn a_file_that_does_not_read_leaves_the_entries_a_rule_sends_unknown() {
        let (dir, _) = snapshot_workspace("[]", "[]");
        let file = dir
            .path()
            .join(".opentide/configurations/platforms/sysdig.toml");
        let mut text = std::fs::read_to_string(&file).unwrap();
        text.push_str("\n[[macros]]\nname = 1\n");
        std::fs::write(&file, text).unwrap();
        let workspace = Workspace::open_os(Some(dir.path().to_path_buf())).unwrap();
        let owned = owned_of(&workspace);
        assert_eq!(
            entries_sent_with_rule(&workspace, &owned, "eu3", RULE_UUID),
            None
        );
    }

    #[test]
    fn a_rule_with_no_sysdig_block_is_no_referrer_and_hides_none() {
        let (dir, _) = snapshot_workspace("[]", "[]");
        // Read before the Sysdig rule, and names the base in another block.
        std::fs::write(
            dir.path().join("objects/rules/a.yaml"),
            "name: Other\nmetadata:\n  uuid: 00000000-0000-4000-8099-000000000001\n  schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: d\nconfigurations:\n  splunk:\n    status: STAGING\n    query: in_rule\n",
        )
        .unwrap();
        let workspace = Workspace::open_os(Some(dir.path().to_path_buf())).unwrap();
        assert_eq!(workspace.index().rules().count(), 2);
        let found = referrers(
            &removes("in_rule", Kind::List, false),
            &Run::default(),
            &workspace,
        );
        assert_eq!(found, [format!("rule {RULE_UUID} (Tune the shell rule)")]);
    }

    /// A link to a folder that does not exist reads as no state, and takes
    /// no write, for root too.
    #[cfg(unix)]
    #[test]
    fn a_state_that_cannot_be_written_says_to_record_the_entry_by_hand() {
        use opentide_connectors::sysdig::BindingChange;
        let (_dir, workspace) = snapshot_workspace("[]", "[]");
        let path = sysdig_falco::state_path(workspace.root(), "eu3");
        let folder = path.parent().unwrap();
        std::fs::create_dir_all(folder.parent().unwrap()).unwrap();
        std::os::unix::fs::symlink(workspace.root().join("nowhere"), folder).unwrap();
        let key = Key {
            kind: Kind::List,
            name: "l".to_owned(),
            append: false,
        };
        let change = BindingChange::Record(StateEntry::new(&key, "7", Some(1)));
        let why = record(&workspace, "eu3", &key, &change).unwrap_err();
        assert!(
            why.starts_with(
                "deployment_state_write_failed: the Sysdig Falco state of tenant eu3 could not \
                 be written ("
            ),
            "{why}"
        );
        assert!(
            why.ends_with(&format!(
                "); record the entry in {} by hand before the next deploy",
                path.display()
            )),
            "{why}"
        );
    }

    fn recorded_item(name: &str, kind: Kind, append: bool, text: &str, id: &str) -> Item {
        let mut item = writes(name, kind, append, text);
        item.recorded = Some(StateEntry::new(&item.key, id, Some(1)));
        item
    }

    #[test]
    fn an_entry_equal_to_the_snapshot_by_kind_name_id_and_text_is_unchanged() {
        let (_dir, workspace) = snapshot_workspace(
            r#"[{"appends":[],"condition":"x and y","entries":[],"ids":[8],"managed":[],"name":"m"}]"#,
            r#"[{"appends":[],"entries":[],"ids":[7],"items":["a","b"],"managed":[],"name":"l"}]"#,
        );
        let same = |item: &Item| unchanged_in_snapshot(item, &workspace);
        assert!(same(&recorded_item("l", Kind::List, false, "a,b", "7")));
        assert!(!same(&recorded_item("l", Kind::List, false, "a,c", "7")));
        assert!(!same(&recorded_item("l", Kind::List, false, "a,b", "9")));
        assert!(!same(&recorded_item("k", Kind::List, false, "a,b", "7")));
        assert!(!same(&recorded_item("l", Kind::List, true, "a,b", "7")));
        // The snapshot holds `l` as a list only.
        assert!(!same(&recorded_item(
            "l",
            Kind::Macro,
            false,
            "x and y",
            "7"
        )));
        assert!(same(&recorded_item(
            "m",
            Kind::Macro,
            false,
            "x and y",
            "8"
        )));
        assert!(same(&recorded_item(
            "m",
            Kind::Macro,
            false,
            "x and y  ",
            "8"
        )));
        assert!(!same(&recorded_item(
            "m",
            Kind::Macro,
            false,
            "x or y",
            "8"
        )));
        assert!(!same(&recorded_item(
            "m",
            Kind::Macro,
            false,
            "x and y",
            "9"
        )));
        assert!(!same(&recorded_item(
            "n",
            Kind::Macro,
            false,
            "x and y",
            "8"
        )));
        // A list is not a macro of the same id and text.
        assert!(!same(&recorded_item(
            "m",
            Kind::List,
            false,
            "x and y",
            "8"
        )));
        // No recorded id, or no wanted entry: nothing to compare.
        assert!(!same(&writes("l", Kind::List, false, "a,b")));
        assert!(!same(&removes("l", Kind::List, false)));
        // A recorded id that is no number matches nothing.
        assert!(!same(&recorded_item("l", Kind::List, false, "a,b", "x")));
    }

    #[test]
    fn a_dry_runs_update_reads_unchanged_only_when_the_snapshot_holds_the_same() {
        let (_dir, workspace) = snapshot_workspace(
            "[]",
            r#"[{"appends":[],"entries":[],"ids":[7],"items":["a"],"managed":[],"name":"l"}]"#,
        );
        let run = Run {
            items: vec![
                recorded_item("l", Kind::List, false, "a", "7"),
                recorded_item("o", Kind::List, false, "a", "9"),
            ],
            ..Run::default()
        };
        let actions: Vec<String> = rows(&run, &workspace)
            .iter()
            .map(|row| row.get("action").and_then(Json::as_str).unwrap().to_owned())
            .collect();
        assert_eq!(actions, ["unchanged", "update"]);
    }

    #[test]
    fn a_retirable_base_names_what_still_reads_it_and_nothing_else_does() {
        let (_dir, workspace) = snapshot_workspace(
            r#"[{"appends":[],"condition":"proc.name in (gone)","entries":[],"ids":[8],"managed":[],"name":"other"},{"appends":[],"condition":"gone","entries":[],"ids":[9],"managed":[],"name":"gone"}]"#,
            "[]",
        );
        let read = sysdig_falco::parse(
            "[[macros]]\nname = \"on_eu3\"\ntenants = [\"eu3\"]\ncondition = \"gone and x\"\n\
             [[macros]]\nname = \"elsewhere\"\ntenants = [\"us2\"]\ncondition = \"gone\"\n\
             [[macros]]\nname = \"off\"\ntenants = [\"eu3\"]\nenabled = false\ncondition = \"gone\"\n\
             [[macros]]\nname = \"gone\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"or z\"\n\
             [[lists]]\nname = \"gone\"\ntenants = [\"eu3\"]\nappend = true\nitems = [\"q\"]\n",
            &["eu3".to_owned(), "us2".to_owned()],
        );
        assert!(
            read.issues.is_empty()
                || read
                    .issues
                    .iter()
                    .all(|issue| issue.code != "sysdig_falco_config"),
            "{:?}",
            read.issues
        );
        let run = Run {
            file: read.entries,
            ..Run::default()
        };
        let base = removes("gone", Kind::Macro, false);
        let found = referrers(&base, &run, &workspace);
        assert!(
            found.contains(
                &"macro 'on_eu3' of .opentide/configurations/platforms/sysdig.toml".to_owned()
            ),
            "{found:?}"
        );
        assert!(
            found.contains(
                &"macro 'gone' (append) of .opentide/configurations/platforms/sysdig.toml"
                    .to_owned()
            ),
            "{found:?}"
        );
        assert!(
            found.contains(&"macro other (snapshot)".to_owned()),
            "{found:?}"
        );
        assert!(
            !found
                .iter()
                .any(|line| line.contains("elsewhere") || line.contains("off")),
            "{found:?}"
        );
        // The snapshot's own macro of the base's name is not its referrer, and
        // a list append of the same name is no append of the macro.
        assert!(
            !found
                .iter()
                .any(|line| line.contains("macro gone (snapshot)")),
            "{found:?}"
        );
        assert!(
            !found.iter().any(|line| line.starts_with("list gone")),
            "{found:?}"
        );
        // A rule names a list in its Sysdig block.
        let listed = referrers(&removes("in_rule", Kind::List, false), &run, &workspace);
        assert!(
            listed
                .iter()
                .any(|line| line.starts_with(&format!("rule {RULE_UUID} ("))),
            "{listed:?}"
        );
        assert!(
            referrers(
                &removes("not_named", Kind::List, false),
                &Run::default(),
                &workspace
            )
            .is_empty()
        );
    }

    #[test]
    fn a_retirable_or_retired_row_carries_referrers_and_other_rows_do_not() {
        let (_dir, workspace) = snapshot_workspace("[]", "[]");
        let mut run = Run {
            items: vec![
                removes("gone", Kind::List, false),
                removes("old", Kind::List, true),
            ],
            ..Run::default()
        };
        let keys = |run: &Run| -> Vec<(String, bool)> {
            rows(run, &workspace)
                .iter()
                .map(|row| {
                    (
                        row.get("action").and_then(Json::as_str).unwrap().to_owned(),
                        row.get("referrers").is_some(),
                    )
                })
                .collect()
        };
        assert_eq!(
            keys(&run),
            [("retirable".to_owned(), true), ("delete".to_owned(), false)]
        );
        run.retire = true;
        assert_eq!(
            keys(&run),
            [("retire".to_owned(), true), ("delete".to_owned(), false)]
        );
    }

    /// A retirable or retired base's row lists what still reads it (here a
    /// macro of the snapshot); an append's row lists nothing.
    #[test]
    fn a_retirable_or_retired_rows_referrers_are_what_still_reads_it() {
        let (_dir, workspace) = snapshot_workspace(
            r#"[{"appends":[],"condition":"proc.name in (gone)","entries":[],"ids":[8],"managed":[],"name":"reader"}]"#,
            "[]",
        );
        let mut run = Run {
            items: vec![removes("gone", Kind::List, false)],
            ..Run::default()
        };
        let referrers = |run: &Run| -> Vec<Json> {
            rows(run, &workspace)
                .iter()
                .map(|row| row.get("referrers").cloned().unwrap_or(Json::Null))
                .collect()
        };
        let read = Json::parse(r#"["macro reader (snapshot)"]"#).unwrap();
        assert_eq!(referrers(&run), std::slice::from_ref(&read));
        run.retire = true;
        assert_eq!(referrers(&run), [read]);
    }

    /// Removals of one tenant go each before what its snapshot text names,
    /// from two removals on: a macro that reads another is retired first.
    #[test]
    fn two_removals_or_more_are_ordered_by_what_the_snapshot_says_they_read() {
        let (_dir, workspace) = snapshot_workspace(
            r#"[{"appends":[],"condition":"proc.name = x","entries":[],"ids":[8],"managed":[],"name":"b_read"},{"appends":[],"condition":"b_read and y","entries":[],"ids":[9],"managed":[],"name":"z_reader"}]"#,
            "[]",
        );
        let three = removals_after_their_readers(
            vec![
                removes("b_read", Kind::Macro, false),
                removes("c_alone", Kind::Macro, false),
                removes("z_reader", Kind::Macro, false),
            ],
            &workspace,
        );
        assert_eq!(
            names(&three),
            ["macro/z_reader", "macro/b_read", "macro/c_alone"]
        );
        let ordered = removals_after_their_readers(
            vec![
                writes("fresh", Kind::List, false, "a"),
                removes("b_read", Kind::Macro, false),
                removes("z_reader", Kind::Macro, false),
            ],
            &workspace,
        );
        assert_eq!(
            names(&ordered),
            ["list/fresh", "macro/z_reader", "macro/b_read"]
        );
    }

    /// An append goes before the base it hangs on, of its kind and name: an
    /// entry of another kind or name keeps its place.
    #[test]
    fn readers_first_puts_a_bases_own_appends_before_it_and_no_others() {
        let reads = BTreeMap::new();
        let ordered = readers_first(
            vec![
                removes("hook", Kind::Macro, false),
                removes("other", Kind::Macro, true),
                removes("hook", Kind::List, true),
                removes("hook", Kind::Macro, true),
            ],
            &reads,
        );
        assert_eq!(
            names(&ordered),
            [
                "macro/hook/append",
                "macro/hook",
                "macro/other/append",
                "list/hook/append"
            ]
        );
    }

    #[test]
    fn a_definitions_rows_replace_only_the_plans_rows_of_sysdig_for_the_same_id() {
        let (_dir, workspace) = snapshot_workspace("[]", "[]");
        let run = Run {
            items: vec![writes("a", Kind::List, false, "x")],
            ..Run::default()
        };
        let row = |platform: &str, uuid: &str| {
            Json::parse(&format!(r#"{{"platform":"{platform}","uuid":"{uuid}"}}"#)).unwrap()
        };
        let mut shown = vec![
            row("sysdig", "list/a"),
            row("elastic", "list/a"),
            row("sysdig", RULE_UUID),
        ];
        replace_rows(&mut shown, &run, &workspace);
        let kept: Vec<(String, String)> = shown
            .iter()
            .map(|row| {
                (
                    row.get("platform")
                        .and_then(Json::as_str)
                        .unwrap_or("")
                        .to_owned(),
                    row.get("uuid")
                        .and_then(Json::as_str)
                        .unwrap_or("")
                        .to_owned(),
                )
            })
            .collect();
        assert_eq!(
            kept,
            [
                ("elastic".to_owned(), "list/a".to_owned()),
                ("sysdig".to_owned(), RULE_UUID.to_owned()),
                ("sysdig".to_owned(), String::new()),
            ]
        );
        // A run with no entry leaves the rows as they are.
        let mut untouched = vec![row("sysdig", "list/a")];
        replace_rows(&mut untouched, &Run::default(), &workspace);
        assert_eq!(untouched.len(), 1);
    }

    #[test]
    fn removals_go_after_writes_and_an_append_before_its_base() {
        let ordered = order(vec![
            removes("hook", Kind::Macro, false),
            removes("hook", Kind::Macro, true),
            writes("fresh", Kind::List, false, "a"),
        ]);
        assert_eq!(
            names(&ordered),
            ["list/fresh", "macro/hook/append", "macro/hook"]
        );
    }

    #[test]
    fn lists_go_before_macros_and_bases_before_their_appends() {
        let ordered = order(vec![
            writes("hook", Kind::Macro, true, "or a"),
            writes("hook", Kind::Macro, false, "b"),
            writes("ips", Kind::List, false, "1"),
        ]);
        assert_eq!(
            names(&ordered),
            ["list/ips", "macro/hook", "macro/hook/append"]
        );
        assert!(ordered[2].base_in_run, "an append sees the base in the run");
        assert!(!ordered[1].base_in_run);
    }

    #[test]
    fn an_entry_follows_the_entries_it_names() {
        let ordered = order(vec![
            writes("a_macro", Kind::Macro, false, "b_macro and c"),
            writes("b_macro", Kind::Macro, false, "proc.name in (a_list)"),
            writes("a_list", Kind::List, false, "x,b_list"),
            writes("b_list", Kind::List, false, "y"),
        ]);
        assert_eq!(
            names(&ordered),
            [
                "list/b_list",
                "list/a_list",
                "macro/b_macro",
                "macro/a_macro"
            ]
        );
    }

    /// Only the strings of a block name anything.
    #[test]
    fn a_value_that_is_no_text_names_nothing() {
        let json = CJson::from_node(
            opentide_schema::node::load("{a: x_one, b: true, c: 7, d: null}")
                .unwrap()
                .root_node()
                .unwrap(),
        );
        assert_eq!(words_of(&json), ["x_one"]);
    }

    #[test]
    fn a_cycle_does_not_loop_and_removals_follow_the_writes() {
        let ordered = order(vec![
            removes("old", Kind::List, true),
            writes("a", Kind::Macro, false, "b"),
            writes("b", Kind::Macro, false, "a"),
        ]);
        assert_eq!(ordered.len(), 3);
        assert_eq!(ordered[2].id(), "list/old/append");
    }

    #[test]
    fn an_append_has_its_base_in_the_run_only_when_the_run_writes_that_base() {
        let ordered = order(vec![
            writes("hook", Kind::Macro, true, "or a"),
            writes("hook", Kind::Macro, false, "(never_true)"),
            writes("other", Kind::Macro, true, "or b"),
            writes("l", Kind::List, true, "x"),
            writes("l", Kind::Macro, false, "y"),
        ]);
        let found: Vec<(String, bool)> = ordered
            .iter()
            .filter(|item| item.key.append)
            .map(|item| (item.key.name.clone(), item.base_in_run))
            .collect();
        assert!(found.contains(&("hook".to_owned(), true)), "{found:?}");
        assert!(found.contains(&("other".to_owned(), false)), "{found:?}");
        assert!(found.contains(&("l".to_owned(), false)), "{found:?}");
        assert!(
            ordered
                .iter()
                .filter(|item| !item.key.append)
                .all(|item| !item.base_in_run)
        );
    }

    #[test]
    fn the_action_is_what_the_file_and_the_state_say() {
        let mut item = writes("x", Kind::List, false, "1");
        assert_eq!(item.action(false), Some("create"));
        item.recorded = Some(StateEntry::new(&item.key, "7", Some(1)));
        assert_eq!(item.action(false), Some("update"));
        // An entry that left the file: an append goes, a base waits or retires.
        assert_eq!(removes("x", Kind::List, true).action(false), Some("delete"));
        assert_eq!(
            removes("x", Kind::List, false).action(false),
            Some("retirable")
        );
        assert_eq!(removes("x", Kind::List, false).action(true), Some("retire"));
        let mut nothing = removes("x", Kind::List, false);
        nothing.recorded = None;
        assert_eq!(nothing.action(true), None);
        // A retirable base is no change of the plan.
        assert!(removes("x", Kind::List, false).change(false).is_none());
        assert_eq!(
            removes("x", Kind::List, false)
                .change(true)
                .map(|c| c.action),
            Some("delete")
        );
    }

    #[test]
    fn a_row_says_kind_append_and_the_referrers_of_a_retirable_base() {
        let base = removes("x", Kind::List, false);
        let row = base.row("retirable", &["rule 1 (Shell)".to_owned()]);
        assert_eq!(
            row.to_compact(),
            r#"{"platform":"sysdig","tenant":"eu3","id":"list/x","name":"x","action":"retirable","kind":"list","append":false,"referrers":["rule 1 (Shell)"]}"#
        );
        let append = removes("hook", Kind::Macro, true);
        assert_eq!(append.id(), "macro/hook/append");
    }
}
