//! `falco::1.0` definitions in `opentide deploy` (falco-1.0, "Deploy to
//! Sysdig", RFC 0029, #3457): which definitions a run deploys to which Sysdig
//! tenants, in what order, what each does, and the rows the dry run and
//! `--json` show for them.
//!
//! The plan is made once, offline, from the workspace and deployment state:
//!
//! - a definition deploys to the tenants its block names (every Sysdig tenant
//!   when it names none), as a rule's block does ([`rule_tenants`]);
//! - its status's strategy decides what the run does: `PREVIEW`, `RELEASE`
//!   and `UNIVERSAL` create or update (a changed name, kind or append flag is
//!   a replacement), `DISABLEMENT` and `DELETION` delete an append and only
//!   report a base retirable ([`Item::action`]);
//! - an object whose file is gone is an orphan: its shard, found by
//!   `--all`, is treated as `DELETION`;
//! - per tenant, lists go before macros, bases before their appends, and a
//!   definition after the workspace definitions it names ([`order`]).
//!
//! The run's sends are [`super::deploy_send`]'s `definitions` methods.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use opentide_compile::Json as CJson;
use opentide_compile::Owned;
use opentide_compile::plan::{self, Change, Tenant};
use opentide_compile::strategy::{self, StatusStrategy};
use opentide_connectors::sysdig::{Content, identifiers};
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::falco_deploy::{self, Body, DeployDefinition};
use opentide_workspace::state::sysdig_definition::{DefinitionBinding, EntryKind};
use opentide_workspace::{OsFs, Workspace};

use super::deploy_state::{self, Shard};
use crate::json::Json;

/// The platform definitions deploy to.
pub(crate) const PLATFORM: &str = "sysdig";

/// One definition on one tenant: what the run does with it.
#[derive(Clone, Debug)]
pub(crate) struct Item {
    /// The object's canonical UUID: its shard.
    pub uuid: String,
    /// The Falco name.
    pub name: String,
    /// A macro or a list.
    pub kind: EntryKind,
    /// Whether it appends to a base.
    pub append: bool,
    /// What it holds; `None` for an orphan, whose object is gone.
    pub content: Option<Content>,
    /// The object's file, workspace-relative; empty for an orphan.
    pub path: String,
    /// The block's status (the one its file last had, for an orphan: none).
    pub status: String,
    /// What the status maps to; an orphan is `DELETION`.
    pub strategy: StatusStrategy,
    /// The tenant.
    pub tenant: String,
    /// What deployment state records for the entry.
    pub recorded: Option<DefinitionBinding>,
    /// A workspace base of this name is created or updated earlier on this
    /// tenant.
    pub base_in_run: bool,
    /// The object's file is gone.
    pub orphan: bool,
}

impl Item {
    /// Whether the run writes the entry (create, update, replace) rather than
    /// deletes it.
    pub(crate) fn writes(&self) -> bool {
        !self.orphan && !strategy::retiring(self.strategy)
    }

    /// What the plan says the run does: `create`, `update` or `replace` for a
    /// definition that deploys; `delete` for an append that goes; `retirable`
    /// for a base that stays, `retire` for one a run that retires definitions
    /// deletes; `None` for an entry to delete that deployment state does not
    /// record (nothing to do).
    pub(crate) fn action(&self, retire: bool) -> Option<&'static str> {
        if self.writes() {
            let Some(bound) = &self.recorded else {
                return Some("create");
            };
            let changed =
                bound.name != self.name || bound.kind != self.kind || bound.append != self.append;
            return Some(if changed { "replace" } else { "update" });
        }
        let bound = self.recorded.as_ref()?;
        Some(if bound.append {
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
            "create" | "replace" => "create",
            "update" => "update",
            "delete" | "retire" => "delete",
            _ => return None,
        };
        Some(Change {
            platform: PLATFORM.to_owned(),
            tenant: Some(self.tenant.clone()),
            uuid: self.uuid.clone(),
            name: self.name.clone(),
            status: self.status.clone(),
            action,
            fails: false,
            retired: self.orphan,
        })
    }

    /// The row a dry run and `--json` show for the definition on the tenant
    /// (falco-1.0, "Plan, dry run, and `--json`").
    pub(crate) fn row(&self, action: &str, referrers: &[String]) -> Json {
        let mut members = vec![
            ("platform", Json::str(PLATFORM)),
            ("tenant", Json::str(&self.tenant)),
            ("uuid", Json::str(&self.uuid)),
            ("name", Json::str(&self.name)),
            ("status", Json::str(&self.status)),
            ("action", Json::str(action)),
            ("kind", Json::str(self.kind.as_str())),
            ("append", Json::Bool(self.append)),
        ];
        if let (Some(bound), "replace") = (&self.recorded, action) {
            members.push(("replaces", Json::str(&bound.id)));
            members.push(("replaces_name", Json::str(&bound.name)));
        }
        if action == "retirable" || action == "retire" {
            members.push((
                "referrers",
                Json::Array(referrers.iter().map(Json::str).collect()),
            ));
        }
        if self.orphan {
            members.push(("retired", Json::Bool(true)));
        }
        Json::object(members)
    }

    /// The names its content reads: what a definition after it needs.
    fn reads(&self) -> Vec<String> {
        match &self.content {
            Some(Content::Condition(text)) => identifiers(text),
            Some(Content::Items(items)) => {
                items.iter().flat_map(|item| identifiers(item)).collect()
            }
            None => Vec::new(),
        }
    }
}

/// What a run does with the workspace's definitions.
#[derive(Debug, Default)]
pub(crate) struct Run {
    /// Each definition on each tenant, per tenant in the order they are
    /// written.
    pub items: Vec<Item>,
    /// `--retire-definitions`.
    pub retire: bool,
    /// `--prune`: the definitions whose object is gone are deleted, not only
    /// reported.
    pub prune: bool,
    /// What the plan says of definitions it left out or could not read.
    pub warnings: Vec<String>,
    /// The names of the definitions that failed on each tenant: a rule that
    /// names one is held back for the run (falco-1.0, "Ordering").
    held: std::sync::Mutex<BTreeMap<String, BTreeSet<String>>>,
}

impl Run {
    /// Whether the run has no definition: the plan, and every number of it,
    /// is a rules-only plan's.
    pub(crate) fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// The tenants the definitions reach, in order, each once.
    pub(crate) fn tenants(&self) -> Vec<&str> {
        let mut seen: Vec<&str> = Vec::new();
        for item in &self.items {
            if !seen.contains(&item.tenant.as_str()) {
                seen.push(&item.tenant);
            }
        }
        seen
    }

    /// The definitions of *tenant*, in the order they are written.
    pub(crate) fn of<'a>(&'a self, tenant: &'a str) -> impl Iterator<Item = &'a Item> + 'a {
        self.items.iter().filter(move |item| item.tenant == tenant)
    }

    /// Whether the run sends *item*: an orphan's delete is `--prune`'s.
    pub(crate) fn sends(&self, item: &Item) -> bool {
        !item.orphan || self.prune
    }

    /// The plan's change rows: what the run writes or deletes.
    pub(crate) fn changes(&self) -> Vec<Change> {
        self.items
            .iter()
            .filter(|item| self.sends(item))
            .filter_map(|item| item.change(self.retire))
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

    /// The definition that failed on *tenant* that *text* (a rule's compiled
    /// body) names, if any.
    pub(crate) fn holding(&self, tenant: &str, text: &str) -> Option<String> {
        let held = self
            .held
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let names = held.get(tenant)?;
        identifiers(text)
            .into_iter()
            .find(|word| names.contains(word))
    }
}

/// What the plan reads.
#[expect(
    clippy::struct_excessive_bools,
    reason = "the command's flags, each its own option"
)]
pub(crate) struct Search<'a> {
    /// The workspace.
    pub workspace: &'a Workspace,
    /// The resolved configuration and statuses.
    pub owned: &'a Owned,
    /// The run's strategies.
    pub runs: &'a [StatusStrategy],
    /// `--wide`.
    pub wide: bool,
    /// `--platform`.
    pub platform: Option<&'a str>,
    /// `--retire-definitions`.
    pub retire: bool,
    /// `--prune`.
    pub prune: bool,
    /// Whether the run reads every shard (`--all`): orphan definitions are
    /// found there.
    pub orphans: bool,
    /// The UUIDs of the workspace's rules, which a shard is not an orphan of.
    pub rules: &'a HashSet<String>,
}

/// The run's definitions.
pub(crate) fn plan(search: &Search<'_>) -> Run {
    let mut run = Run {
        retire: search.retire,
        prune: search.prune,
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
    let root = workspace.root();
    let folder = workspace.configuration().folder("falco");
    let read = falco_deploy::read_all(workspace.fs().as_ref(), root, folder);
    let tenants: Vec<Tenant> = plan::tenants(config, &PlatformKey::new(PLATFORM))
        .iter()
        .map(Tenant::from_config)
        .collect();
    let mut items: Vec<Item> = Vec::new();
    let present: HashSet<&str> = read
        .definitions
        .iter()
        .map(|definition| definition.uuid.as_str())
        .collect();
    for definition in &read.definitions {
        if !definition.enabled {
            continue;
        }
        let strategy = match search.owned.statuses.strategy(&definition.status) {
            Ok(strategy) => strategy,
            Err(error) => {
                run.warnings.push(format!(
                    "{}: {error}; the definition is not deployed",
                    definition.path
                ));
                continue;
            }
        };
        if !search
            .runs
            .iter()
            .any(|run| strategy::deploys(strategy, *run))
        {
            continue;
        }
        let shard = Shard::load(&OsFs, root, &definition.uuid).ok();
        let block = tenants_block(definition);
        for tenant in plan::rule_tenants(&tenants, &block, strategy, search.runs, search.wide) {
            items.push(item_of(definition, strategy, &tenant.name, shard.as_ref()));
        }
    }
    if search.orphans {
        if read.unread.is_empty() {
            orphans(search, &tenants, &present, &mut items);
        } else {
            run.warnings.push(format!(
                "{} in the Falco definitions folder could not be read, so deploy cannot tell a \
                 deleted definition from an unreadable one: no definition is retired; fix the \
                 files (opentide validate shows where)",
                plan::plural(read.unread.len(), "object file")
            ));
        }
    }
    run.items = order(items);
    run
}

/// The block `rule_tenants` reads: only its `tenants`.
fn tenants_block(definition: &DeployDefinition) -> CJson {
    match &definition.tenants {
        Some(tenants) => CJson::object([(
            "tenants",
            CJson::Array(tenants.iter().map(CJson::str).collect()),
        )]),
        None => CJson::object::<&str>([]),
    }
}

fn item_of(
    definition: &DeployDefinition,
    strategy: StatusStrategy,
    tenant: &str,
    shard: Option<&Shard>,
) -> Item {
    let (kind, content) = match &definition.body {
        Body::Condition(condition) => (EntryKind::Macro, Content::Condition(condition.clone())),
        Body::Items(items) => (EntryKind::List, Content::Items(items.clone())),
    };
    Item {
        uuid: definition.uuid.clone(),
        name: definition.name.clone(),
        kind,
        append: definition.append,
        content: Some(content),
        path: definition.path.clone(),
        status: definition.status.clone(),
        strategy,
        tenant: tenant.to_owned(),
        recorded: shard.and_then(|shard| shard.sysdig_definition(tenant)),
        base_in_run: false,
        orphan: false,
    }
}

/// The shards of definitions whose object is gone (`--all`): each is a
/// `DELETION` on the tenants it records. A shard that holds a rule's binding
/// is a rule's, and the rules' retirement reads it.
fn orphans(
    search: &Search<'_>,
    tenants: &[Tenant],
    present: &HashSet<&str>,
    items: &mut Vec<Item>,
) {
    let root = search.workspace.root();
    for uuid in deploy_state::recorded_uuids(&OsFs, root) {
        if present.contains(uuid.as_str()) || search.rules.contains(&uuid) {
            continue;
        }
        let Ok(shard) = Shard::load(&OsFs, root, &uuid) else {
            continue;
        };
        if !shard.is_definition_shard() {
            continue;
        }
        for tenant in tenants {
            let Some(bound) = shard.sysdig_definition(&tenant.name) else {
                continue;
            };
            if items
                .iter()
                .any(|item| item.uuid == uuid && item.tenant == tenant.name)
            {
                continue;
            }
            items.push(Item {
                uuid: uuid.clone(),
                name: bound.name.clone(),
                kind: bound.kind,
                append: bound.append,
                content: None,
                path: String::new(),
                status: String::new(),
                strategy: StatusStrategy::Deletion,
                tenant: tenant.name.clone(),
                recorded: Some(bound),
                base_in_run: false,
                orphan: true,
            });
        }
    }
}

/// *items* in the order a tenant's run writes them (falco-1.0, "Ordering"):
/// per tenant, lists before macros, bases before appends, then by file; a
/// definition after the workspace definitions its content names. Deletes
/// follow the writes, and the run sends them after the rules.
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
        mine.sort_by(|a, b| {
            (!a.writes(), a.kind == EntryKind::Macro, a.append, &a.path).cmp(&(
                !b.writes(),
                b.kind == EntryKind::Macro,
                b.append,
                &b.path,
            ))
        });
        // A base created or updated earlier in the run: what an append needs.
        let bases: BTreeSet<(EntryKind, String)> = mine
            .iter()
            .filter(|item| item.writes() && !item.append)
            .map(|item| (item.kind, item.name.clone()))
            .collect();
        for item in &mut mine {
            item.base_in_run =
                item.writes() && item.append && bases.contains(&(item.kind, item.name.clone()));
        }
        ordered.extend(after_what_they_name(mine));
    }
    ordered
}

/// *items* with each definition after the writes of the definitions it names.
fn after_what_they_name(items: Vec<Item>) -> Vec<Item> {
    let mut by_name: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (at, item) in items.iter().enumerate() {
        if item.writes() {
            by_name.entry(item.name.as_str()).or_default().push(at);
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
                    if items[needed].name != items[at].name {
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
/// and for the `referrers` of a retirable base (falco-1.0, "Retiring a base",
/// check 3), as far as the workspace and the committed snapshot show: the
/// rules whose Sysdig block names it, the other definitions that name it or
/// append to it, and the snapshot's macros that name it. Console rules are
/// not seen.
pub(crate) fn referrers(item: &Item, run: &Run, workspace: &Workspace) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    let name = item.name.as_str();
    let index = workspace.index();
    for rule in index.rules() {
        let Some(root) = rule.root() else { continue };
        let data = CJson::from_node(root);
        let Some(block) = data
            .get("configurations")
            .and_then(|configurations| configurations.get(PLATFORM))
        else {
            continue;
        };
        if identifiers(&block.to_compact())
            .iter()
            .any(|word| word == name)
        {
            let title = data
                .get("name")
                .and_then(CJson::as_str)
                .unwrap_or(&rule.uuid);
            found.push(format!("rule {} ({title})", rule.uuid));
        }
    }
    for other in run.of(&item.tenant) {
        if other.uuid == item.uuid || !other.writes() {
            continue;
        }
        if (other.append && other.name == item.name && other.kind == item.kind)
            || other.reads().iter().any(|word| word == name)
        {
            found.push(format!("definition {}", other.path));
        }
    }
    if let Ok(Some((snapshot, _))) = opentide_workspace::catalogs::sysdig::read(
        workspace.fs().as_ref(),
        workspace.root(),
        &item.tenant,
    ) {
        for entry in &snapshot.macros {
            if entry.name != item.name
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

/// The rows the dry run and `--json` show: one per definition and tenant
/// that has an action.
pub(crate) fn rows(run: &Run, workspace: &Workspace) -> Vec<Json> {
    run.items
        .iter()
        .filter(|item| run.sends(item))
        .filter_map(|item| {
            let action = item.action(run.retire)?;
            let referrers = if action == "retirable" || action == "retire" {
                referrers(item, run, workspace)
            } else {
                Vec::new()
            };
            Some(item.row(action, &referrers))
        })
        .collect()
}

/// *rows* (the plan's `changes`) with each definition's change replaced by
/// its own row ([`rows`]).
pub(crate) fn replace_rows(rows: &mut Vec<Json>, run: &Run, workspace: &Workspace) {
    if run.is_empty() {
        return;
    }
    rows.retain(|row| {
        !(row.get("platform").and_then(Json::as_str) == Some(PLATFORM)
            && run
                .items
                .iter()
                .any(|item| row.get("uuid").and_then(Json::as_str) == Some(item.uuid.as_str())))
    });
    rows.extend(self::rows(run, workspace));
}

/// The rows of the orphans a run without `--prune` only reports
/// (`retirable`, deployment 1.7): `delete` for an append, `retirable` for a
/// base, each with the referrers a base has.
pub(crate) fn reported(run: &Run, workspace: &Workspace) -> Vec<Json> {
    run.items
        .iter()
        .filter(|item| item.orphan && !run.prune)
        .filter_map(|item| {
            let action = item.action(false)?;
            let referrers = if action == "retirable" {
                referrers(item, run, workspace)
            } else {
                Vec::new()
            };
            Some(item.row(action, &referrers))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn item(
        name: &str,
        kind: EntryKind,
        append: bool,
        content: Option<Content>,
        path: &str,
    ) -> Item {
        Item {
            uuid: format!("00000000-0000-4000-8003-{:012}", path.len()),
            name: name.to_owned(),
            kind,
            append,
            content,
            path: path.to_owned(),
            status: "PRODUCTION".to_owned(),
            strategy: StatusStrategy::Release,
            tenant: "eu3".to_owned(),
            recorded: None,
            base_in_run: false,
            orphan: false,
        }
    }

    fn names(items: &[Item]) -> Vec<&str> {
        items.iter().map(|item| item.path.as_str()).collect()
    }

    #[test]
    fn lists_go_before_macros_and_bases_before_their_appends() {
        let ordered = order(vec![
            item(
                "hook",
                EntryKind::Macro,
                true,
                Some(Content::Condition("or a".into())),
                "a-append",
            ),
            item(
                "hook",
                EntryKind::Macro,
                false,
                Some(Content::Condition("b".into())),
                "b-base",
            ),
            item(
                "ips",
                EntryKind::List,
                false,
                Some(Content::Items(vec!["1".into()])),
                "c-list",
            ),
        ]);
        assert_eq!(names(&ordered), ["c-list", "b-base", "a-append"]);
        assert!(ordered[2].base_in_run, "an append sees the base in the run");
        assert!(!ordered[1].base_in_run);
    }

    #[test]
    fn a_definition_follows_the_definitions_it_names() {
        let ordered = order(vec![
            item(
                "a_macro",
                EntryKind::Macro,
                false,
                Some(Content::Condition("b_macro and c".into())),
                "1",
            ),
            item(
                "b_macro",
                EntryKind::Macro,
                false,
                Some(Content::Condition("proc.name in (a_list)".into())),
                "2",
            ),
            item(
                "a_list",
                EntryKind::List,
                false,
                Some(Content::Items(vec!["x".into(), "b_list".into()])),
                "3",
            ),
            item(
                "b_list",
                EntryKind::List,
                false,
                Some(Content::Items(vec!["y".into()])),
                "4",
            ),
        ]);
        assert_eq!(names(&ordered), ["4", "3", "2", "1"]);
    }

    #[test]
    fn a_cycle_does_not_loop() {
        let ordered = order(vec![
            item(
                "a",
                EntryKind::Macro,
                false,
                Some(Content::Condition("b".into())),
                "1",
            ),
            item(
                "b",
                EntryKind::Macro,
                false,
                Some(Content::Condition("a".into())),
                "2",
            ),
        ]);
        assert_eq!(ordered.len(), 2);
    }

    #[test]
    fn deletes_follow_the_writes() {
        let mut gone = item("old", EntryKind::List, true, None, "0");
        gone.strategy = StatusStrategy::Deletion;
        let ordered = order(vec![
            gone,
            item(
                "ips",
                EntryKind::List,
                false,
                Some(Content::Items(vec![])),
                "1",
            ),
        ]);
        assert_eq!(names(&ordered), ["1", "0"]);
    }

    #[test]
    fn the_action_is_what_the_strategy_and_the_binding_say() {
        let bound = |append: bool| {
            DefinitionBinding::new("7", "x", EntryKind::List, append).with_version(Some(1))
        };
        let mut writes = item(
            "x",
            EntryKind::List,
            false,
            Some(Content::Items(vec![])),
            "p",
        );
        assert_eq!(writes.action(false), Some("create"));
        writes.recorded = Some(bound(false));
        assert_eq!(writes.action(false), Some("update"));
        writes.recorded = Some(bound(true));
        assert_eq!(
            writes.action(false),
            Some("replace"),
            "the append flag changed"
        );
        writes.recorded = Some(DefinitionBinding::new("7", "old", EntryKind::List, false));
        assert_eq!(writes.action(false), Some("replace"), "renamed");
        // A status that deletes: an append goes, a base waits, or retires.
        let mut gone = writes.clone();
        gone.strategy = StatusStrategy::Deletion;
        gone.recorded = Some(bound(true));
        assert_eq!(gone.action(false), Some("delete"));
        gone.recorded = Some(bound(false));
        assert_eq!(gone.action(false), Some("retirable"));
        assert_eq!(gone.action(true), Some("retire"));
        gone.recorded = None;
        assert_eq!(gone.action(true), None, "nothing is recorded to delete");
        // A retirable base is no change of the plan.
        gone.recorded = Some(bound(false));
        assert!(gone.change(false).is_none());
        assert_eq!(
            gone.change(true).map(|change| change.action),
            Some("delete")
        );
    }

    #[test]
    fn a_row_says_kind_append_and_the_referrers_of_a_retirable_base() {
        let mut base = item("x", EntryKind::List, false, None, "p");
        base.strategy = StatusStrategy::Deletion;
        base.recorded = Some(DefinitionBinding::new("7", "x", EntryKind::List, false));
        let row = base.row("retirable", &["rule 1 (Shell)".to_owned()]);
        assert_eq!(
            row.to_compact(),
            r#"{"platform":"sysdig","tenant":"eu3","uuid":"00000000-0000-4000-8003-000000000001","name":"x","status":"PRODUCTION","action":"retirable","kind":"list","append":false,"referrers":["rule 1 (Shell)"]}"#
        );
    }
}
