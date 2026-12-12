//! The Falco macros and lists of `sysdig-falco.toml` in `opentide deploy`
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
//!   retirable (a base), after the rules.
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
use opentide_workspace::sysdig_falco::{
    self, Body, Entry, Issue, Key, Kind, StateEntry, identifiers,
};
use opentide_workspace::{OsFs, Workspace};

use crate::json::Json;

/// The platform entries deploy to.
pub(crate) const PLATFORM: &str = "sysdig";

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
    /// A base of this name is written earlier on this tenant.
    pub base_in_run: bool,
    /// The base of this name is retired on this tenant in this run.
    pub base_retiring: bool,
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
    /// The rules the run sends to Sysdig, by tenant: what a narrowed run's
    /// entries are named by.
    pub rules: &'a IndexMap<String, Vec<String>>,
}

/// Whether the run opens *tenant*: a full run, when it carries one of the
/// tenant's strategies; a narrowed one, when a selected rule goes there.
fn tenant_opened(search: &Search<'_>, tenant: &Tenant, full: bool) -> bool {
    if full {
        tenant
            .strategies
            .iter()
            .any(|held| search.runs.contains(held))
    } else {
        search.rules.contains_key(&tenant.name)
    }
}

/// The run's entries.
pub(crate) fn plan(search: &Search<'_>) -> Run {
    let mut run = Run {
        retire: search.retire,
        ..Run::default()
    };
    if search.platform.is_some_and(|only| only != PLATFORM) {
        return run;
    }
    let workspace = search.workspace;
    let config = &search.owned.config;
    if !plan::enabled_with(config, &[])
        .iter()
        .any(|name| name == PLATFORM)
    {
        return run;
    }
    let tenants: Vec<Tenant> = plan::tenants(config, &PlatformKey::new(PLATFORM))
        .iter()
        .map(Tenant::from_config)
        .collect();
    let names: Vec<String> = tenants.iter().map(|tenant| tenant.name.clone()).collect();
    let root = workspace.root();
    let read = sysdig_falco::read(workspace.fs().as_ref(), root, &names);
    run.issues.clone_from(&read.issues);
    if !run.issues.is_empty() {
        return run;
    }
    let full = search.runs.contains(&StatusStrategy::Release) && !search.selecting;
    run.file.clone_from(&read.entries);
    let mut items: Vec<Item> = Vec::new();
    for tenant in &tenants {
        if !tenant_opened(search, tenant, full) {
            continue;
        }
        let state = sysdig_falco::load_state(workspace.fs().as_ref(), root, &tenant.name);
        let state = match state {
            Ok(state) => state,
            Err(error) => {
                // A state file out of shape is refused, not skipped: a run
                // that planned nothing for the tenant would send rules that
                // name entries it never wrote.
                run.issues.push(Issue {
                    code: error.code,
                    message: error.message.clone(),
                    span: 0..0,
                });
                continue;
            }
        };
        let file: Vec<&Entry> = read.on(&tenant.name).collect();
        if file.is_empty() && state.entries.is_empty() {
            continue;
        }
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
            if wanted
                .as_ref()
                .is_some_and(|wanted| !wanted.contains(&entry.name))
            {
                continue;
            }
            let key = entry.key();
            items.push(Item {
                tenant: tenant.name.clone(),
                recorded: state.get(&key).cloned(),
                key,
                want: Some((*entry).clone()),
                base_in_run: false,
                base_retiring: false,
            });
        }
        if full {
            for recorded in &state.entries {
                let Some(key) = recorded.key() else { continue };
                if file.iter().any(|entry| entry.key() == key) {
                    continue;
                }
                items.push(Item {
                    tenant: tenant.name.clone(),
                    key,
                    want: None,
                    recorded: Some(recorded.clone()),
                    base_in_run: false,
                    base_retiring: false,
                });
            }
        }
    }
    run.items = order(items, search.retire);
    run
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
pub(crate) fn order(items: Vec<Item>, retire: bool) -> Vec<Item> {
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
        // Writes first, bases before appends; removals after, appends before
        // the bases they hang on.
        mine.sort_by(|a, b| {
            let rank = |item: &Item| {
                (
                    !item.writes(),
                    item.key.kind,
                    item.key.append == item.writes(),
                )
            };
            (rank(a), &a.key.name).cmp(&(rank(b), &b.key.name))
        });
        // A base written earlier in the run is what an append needs; a base
        // retired in it counts as absent.
        let written: BTreeSet<(Kind, String)> = mine
            .iter()
            .filter(|item| item.writes() && !item.key.append)
            .map(|item| (item.key.kind, item.key.name.clone()))
            .collect();
        let retiring: BTreeSet<(Kind, String)> = mine
            .iter()
            .filter(|item| retire && !item.writes() && !item.key.append)
            // A base the file still appends to is never retired: its own
            // append names it (`referrers`), so the retire is refused.
            .filter(|base| {
                !mine.iter().any(|item| {
                    item.writes()
                        && item.key.append
                        && item.key.kind == base.key.kind
                        && item.key.name == base.key.name
                })
            })
            .map(|item| (item.key.kind, item.key.name.clone()))
            .collect();
        for item in &mut mine {
            let base = (item.key.kind, item.key.name.clone());
            if item.writes() && item.key.append {
                item.base_in_run = written.contains(&base);
                item.base_retiring = retiring.contains(&base) && !item.base_in_run;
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
    let mut emitted = vec![false; items.len()];
    let mut visiting = vec![false; items.len()];
    let mut out: Vec<usize> = Vec::with_capacity(items.len());
    fn visit(
        at: usize,
        items: &[Item],
        by_name: &BTreeMap<&str, Vec<usize>>,
        emitted: &mut Vec<bool>,
        visiting: &mut Vec<bool>,
        out: &mut Vec<usize>,
    ) {
        if emitted[at] || visiting[at] {
            return;
        }
        visiting[at] = true;
        if items[at].writes() {
            for read in items[at].reads() {
                for &needed in by_name.get(read.as_str()).into_iter().flatten() {
                    if items[needed].key.name != items[at].key.name {
                        visit(needed, items, by_name, emitted, visiting, out);
                    }
                }
            }
        }
        visiting[at] = false;
        emitted[at] = true;
        out.push(at);
    }
    for at in 0..items.len() {
        visit(at, &items, &by_name, &mut emitted, &mut visiting, &mut out);
    }
    let mut slots: Vec<Option<Item>> = items.into_iter().map(Some).collect();
    out.into_iter().filter_map(|at| slots[at].take()).collect()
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
            if entry.name != name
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
            base_in_run: false,
            base_retiring: false,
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

    #[test]
    fn removals_go_after_writes_and_an_append_before_its_base() {
        let ordered = order(
            vec![
                removes("hook", Kind::Macro, false),
                removes("hook", Kind::Macro, true),
                writes("fresh", Kind::List, false, "a"),
            ],
            true,
        );
        assert_eq!(
            names(&ordered),
            ["list/fresh", "macro/hook/append", "macro/hook"]
        );
    }

    #[test]
    fn lists_go_before_macros_and_bases_before_their_appends() {
        let ordered = order(
            vec![
                writes("hook", Kind::Macro, true, "or a"),
                writes("hook", Kind::Macro, false, "b"),
                writes("ips", Kind::List, false, "1"),
            ],
            false,
        );
        assert_eq!(
            names(&ordered),
            ["list/ips", "macro/hook", "macro/hook/append"]
        );
        assert!(ordered[2].base_in_run, "an append sees the base in the run");
        assert!(!ordered[1].base_in_run);
    }

    #[test]
    fn an_entry_follows_the_entries_it_names() {
        let ordered = order(
            vec![
                writes("a_macro", Kind::Macro, false, "b_macro and c"),
                writes("b_macro", Kind::Macro, false, "proc.name in (a_list)"),
                writes("a_list", Kind::List, false, "x,b_list"),
                writes("b_list", Kind::List, false, "y"),
            ],
            false,
        );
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

    #[test]
    fn a_cycle_does_not_loop_and_removals_follow_the_writes() {
        let ordered = order(
            vec![
                removes("old", Kind::List, true),
                writes("a", Kind::Macro, false, "b"),
                writes("b", Kind::Macro, false, "a"),
            ],
            false,
        );
        assert_eq!(ordered.len(), 3);
        assert_eq!(ordered[2].id(), "list/old/append");
    }

    #[test]
    fn a_base_the_file_still_appends_to_is_not_retired_in_the_run() {
        let ordered = order(
            vec![
                removes("hook", Kind::Macro, false),
                writes("hook", Kind::Macro, true, "or a"),
            ],
            true,
        );
        // The file still appends to the base, so it is never retired: the
        // append keeps its base (the retire is refused as in use).
        assert!(!ordered[0].base_retiring, "{ordered:?}");
        // Without a retire, the base stays, and the append has its base.
        let ordered = order(
            vec![
                removes("hook", Kind::Macro, false),
                writes("hook", Kind::Macro, true, "or a"),
            ],
            false,
        );
        assert!(!ordered[0].base_retiring);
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
