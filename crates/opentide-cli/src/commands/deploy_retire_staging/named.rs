//! Verus: out of scope (rule 4): a command's I/O, over the name-keyed records, the state files and the network.
//!
//! The name-keyed records' retire (deployment-state "Name-keyed state in pull
//! requests"): each Sysdig tenant's Falco macros and lists
//! (`.opentide/inflight/sysdig-falco/<tenant>.json`) and each Splunk
//! tenant's search macros (`.opentide/inflight/splunk-macros/<tenant>.json`),
//! planned by [`retire_named`] and deleted after the ownership check: the
//! tenant's state file names neither the key nor (Sysdig) the id, and Sysdig
//! reads the entry by id and finds the same kind, name and append and no
//! Sysdig management; Splunk finds the stanza removable and called by
//! nothing. An object that another workspace of the repository names in its
//! state file on the same backend, by key (Splunk) or id (Sysdig), is bound
//! elsewhere too (#6106).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};

use opentide_compile::Owned;
use opentide_compile::backend::{self, Holds, Peer};
use opentide_connectors::splunk::Splunk;
use opentide_connectors::splunk::macros::state::{StateEntry as MacroStateEntry, load_state};
use opentide_connectors::splunk::macros::{
    Identity, MANAGED as MACRO_MANAGED, MacroFinish, Retire as MacroRetire,
};
use opentide_connectors::sysdig::{Client, PolicyIndex, StagedRetire};
use opentide_core::splunk_macros::Sharing;
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::state::inflight::{
    Change, FalcoRecord, MacroKey, MacrosRecord, falco_record_dir, macros_record_dir,
};
use opentide_workspace::state::retire::{Action, Answer, Left, Outcome};
use opentide_workspace::state::retire_named::{
    self, NamedFacts, NamedHeld, NamedPlan, NamedRetirement,
};
use opentide_workspace::sysdig_falco::{self, Key, StateEntry as FalcoStateEntry};
use opentide_workspace::{OsFs, Workspace};

use super::{Entry, Ran, Retiring, Tenants, Unread, left_reason, others, outcome_name, relative};
use crate::env::Env;
use crate::json::{Json, Object};

const SYSDIG: &str = opentide_schema::platforms::PlatformId::Sysdig.as_str();
const SPLUNK: &str = opentide_schema::platforms::PlatformId::Splunk.as_str();

/// Every tenant's name-keyed record that could be read.
#[derive(Default)]
pub(super) struct Records {
    falco: Vec<FalcoRecord>,
    macros: Vec<MacrosRecord>,
}

impl Records {
    /// Every change the records list.
    pub(super) fn changes(&self) -> impl Iterator<Item = &Change> {
        let falco = self
            .falco
            .iter()
            .flat_map(|record| record.entries.iter().flat_map(|entry| &entry.changes));
        let macros = self
            .macros
            .iter()
            .flat_map(|record| record.entries.iter().flat_map(|entry| &entry.changes));
        falco.chain(macros)
    }

    fn is_empty(&self) -> bool {
        self.falco.is_empty() && self.macros.is_empty()
    }
}

/// The `*.json` files of *dir*, sorted; none when it does not exist.
fn json_files(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let entries = match opentide_workspace::fs::list(dir) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(error) => return Err(format!("cannot be listed ({error})")),
    };
    let mut paths = Vec::new();
    for entry in entries {
        let path = entry.into_path();
        if path
            .extension()
            .is_some_and(|extension| extension == "json")
        {
            paths.push(path);
        }
    }
    paths.sort();
    Ok(paths)
}

/// Reads every name-keyed record under *root*; one that cannot be read, or
/// a folder that cannot be listed, is `records_unread` and kept as it is.
pub(super) fn read(root: &Path, unread: &mut Vec<Unread>) -> Records {
    fn each<R>(
        root: &Path,
        dir: &Path,
        parse: impl Fn(&Path, &str) -> Result<R, String>,
        unread: &mut Vec<Unread>,
    ) -> Vec<R> {
        let paths = match json_files(dir) {
            Ok(paths) => paths,
            Err(message) => {
                unread.push(Unread {
                    path: relative(root, dir),
                    message,
                });
                return Vec::new();
            }
        };
        let mut records = Vec::new();
        for path in paths {
            let read = std::fs::read_to_string(&path)
                .map_err(|error| format!("cannot be read ({error})"))
                .and_then(|text| parse(&path, &text));
            match read {
                Ok(record) => records.push(record),
                Err(message) => unread.push(Unread {
                    path: relative(root, &path),
                    message,
                }),
            }
        }
        records
    }
    Records {
        falco: each(
            root,
            &falco_record_dir(root),
            |path, text| FalcoRecord::from_file(path, text).map_err(|error| error.to_string()),
            unread,
        ),
        macros: each(
            root,
            &macros_record_dir(root),
            |path, text| MacrosRecord::from_file(path, text).map_err(|error| error.to_string()),
            unread,
        ),
    }
}

/// What the tip's definitions and macros files define on each tenant, or
/// why it cannot be told.
pub(super) struct Tips {
    falco: Result<BTreeMap<String, BTreeSet<Key>>, String>,
    macros: Result<BTreeMap<String, BTreeSet<MacroKey>>, String>,
}

/// Reads the tip's files, when *records* has anything to retire.
pub(super) fn tips(workspace: &Workspace, owned: &Owned, env: &Env, records: &Records) -> Tips {
    if records.is_empty() {
        return Tips {
            falco: Ok(BTreeMap::new()),
            macros: Ok(BTreeMap::new()),
        };
    }
    let names: Vec<String> =
        opentide_compile::plan::tenants(&owned.config, &PlatformKey::new(SYSDIG))
            .iter()
            .map(|table| table.name.clone())
            .collect();
    let read = sysdig_falco::read(workspace.fs().as_ref(), workspace.root(), &names);
    let falco = if read.issues.is_empty() {
        Ok(names
            .iter()
            .map(|tenant| {
                (
                    tenant.clone(),
                    read.on(tenant).map(sysdig_falco::Entry::key).collect(),
                )
            })
            .collect())
    } else {
        Err(read
            .issues
            .iter()
            .map(|issue| issue.message.clone())
            .collect::<Vec<_>>()
            .join("; "))
    };
    let macros =
        super::super::deploy_macros::tip_identities(workspace, owned, env).map(|tenants| {
            tenants
                .into_iter()
                .map(|(tenant, identities)| {
                    let keys = identities.iter().map(macro_key).collect();
                    (tenant, keys)
                })
                .collect()
        });
    Tips { falco, macros }
}

fn macro_key(identity: &Identity) -> MacroKey {
    MacroKey {
        app: identity.app.clone(),
        name: identity.name.clone(),
        arity: u64::try_from(identity.arity).unwrap_or(u64::MAX),
    }
}

fn identity(key: &MacroKey) -> Identity {
    Identity::new(
        key.app.clone(),
        key.name.clone(),
        usize::try_from(key.arity).unwrap_or(usize::MAX),
    )
}

/// Whether *tips* holds *key* for *tenant*.
fn holds<K: Ord>(
    tips: &Result<BTreeMap<String, BTreeSet<K>>, String>,
    tenant: &str,
    key: &K,
) -> Answer {
    match tips {
        Ok(tenants) => Ok(tenants.get(tenant).is_some_and(|keys| keys.contains(key))),
        Err(why) => Err(format!("the tip's file cannot be read: {why}")),
    }
}

/// Whether *tips* holds *key* for one of *peers* that certainly is of the
/// backend: production takes the entry there (deployment-state 1.46).
fn holds_any<K: Ord, S>(
    tips: &Result<BTreeMap<String, BTreeSet<K>>, String>,
    peers: &[(Peer, S)],
    key: &K,
) -> Answer {
    for (peer, _) in peers.iter().filter(|(peer, _)| peer.certain) {
        if holds(tips, &peer.tenant, key)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn falco_key_json(key: &Key) -> Json {
    Json::Object(Object::from([
        ("kind".to_owned(), Json::str(key.kind.as_str())),
        ("name".to_owned(), Json::str(&key.name)),
        ("append".to_owned(), Json::Bool(key.append)),
    ]))
}

fn macro_key_json(key: &MacroKey) -> Json {
    Json::Object(Object::from([
        ("app".to_owned(), Json::str(&key.app)),
        ("name".to_owned(), Json::str(&key.name)),
        (
            "arity".to_owned(),
            Json::Int(i64::try_from(key.arity).unwrap_or(i64::MAX)),
        ),
    ]))
}

fn held_name(held: NamedHeld) -> &'static str {
    match held {
        NamedHeld::Entry => "entry",
        NamedHeld::Displaced => "displaced",
        NamedHeld::Duplicate => "duplicates",
    }
}

/// Why a name-keyed entry is left: as a rule's, but an entry the
/// `RELEASE`-tenant guard leaves is handed to production, which binds it and
/// writes it into the state file (deployment-state 1.40).
fn named_left_reason(left: Left) -> &'static str {
    match left {
        Left::Production => "handed to production: the default branch deploys it",
        Left::OwnedElsewhere | Left::Unfinished => left_reason(left),
    }
}

/// The report's entry for *retirement* on *tenant* of *platform*.
fn entry<K>(
    platform: &str,
    tenant: &str,
    retirement: &NamedRetirement<K>,
    (id, key): (String, Json),
    (outcome, reason): (Outcome, Option<String>),
) -> Entry {
    Entry {
        platform: platform.to_owned(),
        tenant: tenant.to_owned(),
        id,
        object_uuid: None,
        key: Some(key),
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

impl Retiring<'_> {
    /// Retires every name-keyed record: Sysdig's, then Splunk's.
    pub(super) fn named(
        &self,
        records: Records,
        tips: &Tips,
        tenants: &mut Tenants<'_>,
        ran: &mut Ran,
    ) {
        for record in records.falco {
            self.falco(&record, tips, tenants, ran);
        }
        for record in records.macros {
            self.macros(&record, tips, tenants, ran);
        }
    }

    fn release_tenant(&self, platform: &str, tenant: &str) -> Answer {
        Ok(super::super::deploy_send::accepts_release(
            opentide_compile::plan::tenants(self.compile.config, &PlatformKey::new(platform)),
            tenant,
        ))
    }

    /// Whether the state file of another workspace of the repository names,
    /// as *names* reads one, an object of *tenant* of *platform* on the same
    /// backend.
    ///
    /// # Errors
    ///
    /// None is known to, and one cannot be read.
    fn another_names(
        &self,
        platform: &str,
        tenant: &str,
        names: impl Fn(&Path, &str) -> Result<bool, String>,
    ) -> Answer {
        let others = self.neighbours()?.iter().map(|neighbour| &neighbour.other);
        let config = (self.compile.config, self.env);
        others::named_by_another(others, config, (platform, tenant), names)
            .map(|holder| holder.is_some())
    }

    /// The tenants of *platform* that accept `RELEASE` and are, or may be, of
    /// one backend with *tenant*, for its name-keyed entries: Falco
    /// definitions, or Splunk macros, whose key names their app.
    fn named_peers(&self, platform: &str, tenant: &str) -> Vec<Peer> {
        let env = |name: &str| self.env.get(name).map(str::to_owned);
        backend::release_peers(self.compile.config, platform, tenant, Holds::Named, &env)
    }

    /// [`Retiring::another_names`], of the Falco definition *id*.
    fn another_binds(&self, tenant: &str, id: &str) -> Answer {
        self.another_names(SYSDIG, tenant, |root, peer| {
            super::super::deploy_definitions::state_binds(&OsFs, root, peer, id)
        })
    }

    fn falco(&self, record: &FalcoRecord, tips: &Tips, tenants: &mut Tenants<'_>, ran: &mut Ran) {
        let tenant = record.tenant.as_str();
        let path = relative(self.root, &record.path);
        let planned = sysdig_falco::load_state(&OsFs, self.root, tenant)
            .map_err(|error| error.to_string())
            .and_then(|state| {
                // What production's state file names through another tenant
                // of the backend is its own to keep or delete, never this
                // record's. An entry only the tip defines there is handed to
                // it when the backend certainly is the same; else it is this
                // record's still, since production does not take it.
                let mut others = Vec::new();
                for peer in self.named_peers(SYSDIG, tenant) {
                    let state = sysdig_falco::load_state(&OsFs, self.root, &peer.tenant)
                        .map_err(|error| error.to_string())?;
                    others.push((peer, state));
                }
                let is_closed = |change: &Change| self.closed(change, None);
                let release = || self.release_tenant(SYSDIG, tenant);
                let tip = |key: &Key| holds(&tips.falco, tenant, key);
                let taken = |key: &Key| holds_any(&tips.falco, &others, key);
                let owned = |key: &Key, id: Option<&str>| -> Answer {
                    if state.get(key).is_some()
                        || id.is_some_and(|id| state.entries.iter().any(|held| held.id == id))
                    {
                        return Ok(true);
                    }
                    for (peer, state) in &others {
                        // The key bound to another id there is another
                        // definition when the two may be two backends.
                        let held = match state.get(key) {
                            Some(held) => peer.certain || id == Some(held.id.as_str()),
                            None => {
                                id.is_some_and(|id| state.entries.iter().any(|held| held.id == id))
                            }
                        };
                        if held {
                            return Ok(true);
                        }
                    }
                    id.map_or(Ok(false), |id| self.another_binds(tenant, id))
                };
                let bound = |id: &str| -> Answer {
                    let own = std::iter::once(&state)
                        .chain(others.iter().map(|(_, state)| state))
                        .any(|state| state.entries.iter().any(|held| held.id == id));
                    Ok(own || self.another_binds(tenant, id)?)
                };
                retire_named::plan_falco(
                    record,
                    &NamedFacts {
                        closed: &is_closed,
                        release_tenant: &release,
                        tip_holds: &tip,
                        production_takes: &taken,
                        owned_elsewhere: &owned,
                        id_bound: &bound,
                    },
                )
            });
        let plan = match planned {
            Ok(plan) => plan,
            Err(message) => {
                ran.unread.push(Unread { path, message });
                return;
            }
        };
        log_merged(SYSDIG, tenant, &plan, |key| {
            format!("{} {}", key.kind.as_str(), key.name)
        });
        let mut outcomes = Vec::new();
        let mut deleted_appends: Vec<String> = Vec::new();
        for retirement in &plan.retirements {
            let id = retirement.id.clone().unwrap_or_default();
            let (outcome, reason) = match retirement.action {
                Action::Leave(left) => (Outcome::Left, Some(named_left_reason(left).to_owned())),
                Action::Delete => {
                    let own: Vec<String> = if retirement.key.append {
                        Vec::new()
                    } else {
                        deleted_appends.clone()
                    };
                    self.delete_falco(tenants, tenant, &retirement.key, &id, &own)
                }
            };
            if outcome == Outcome::Deleted && retirement.key.append {
                deleted_appends.push(id.clone());
            }
            let entry = entry(
                SYSDIG,
                tenant,
                retirement,
                (id, falco_key_json(&retirement.key)),
                (outcome, reason),
            );
            entry.log();
            ran.entries.push(entry);
            outcomes.push(outcome);
        }
        let mut settled = retire_named::settle_falco(plan, &outcomes);
        if settled != *record {
            let empty = settled.is_empty();
            save(settled.save(&OsFs), path, empty, ran);
        }
    }

    fn delete_falco(
        &self,
        tenants: &mut Tenants<'_>,
        tenant: &str,
        key: &Key,
        id: &str,
        own_appends: &[String],
    ) -> (Outcome, Option<String>) {
        let Some(deployer) = tenants
            .cx
            .registry
            .get(SYSDIG)
            .and_then(opentide_connectors::Platform::deployer)
        else {
            return (Outcome::Failed, Some("no Sysdig connector".to_owned()));
        };
        if (tenants.cx.interrupted)() {
            return (Outcome::Failed, Some("interrupted".to_owned()));
        }
        let recorded = FalcoStateEntry::new(key, id, None);
        let ran = match tenants.connect(&self.compile, deployer, SYSDIG, tenant) {
            Ok(cx) => {
                let index = PolicyIndex::default();
                opentide_connectors::runtime::block_on(
                    Client::new(cx, &index).retire_staged_definition(&recorded, own_appends),
                )
            }
            Err(why) => return (Outcome::Failed, Some(why)),
        };
        match ran {
            Ok(Ok(StagedRetire::Deleted | StagedRetire::Gone)) => (Outcome::Deleted, None),
            Ok(Ok(StagedRetire::Left(why))) => (Outcome::Left, Some(why)),
            Ok(Ok(StagedRetire::Failed(code, message))) => {
                (Outcome::Failed, Some(format!("{code}: {message}")))
            }
            Ok(Ok(_)) => (
                Outcome::Failed,
                Some("an answer this opentide cannot read".to_owned()),
            ),
            Ok(Err(error)) => {
                let message = error.to_string();
                tenants.fail(SYSDIG, tenant, &message);
                (Outcome::Failed, Some(message))
            }
            Err(error) => (Outcome::Failed, Some(error.to_string())),
        }
    }

    fn macros(&self, record: &MacrosRecord, tips: &Tips, tenants: &mut Tenants<'_>, ran: &mut Ran) {
        let tenant = record.tenant.as_str();
        let path = relative(self.root, &record.path);
        let planned = load_state(&OsFs, self.root, tenant)
            .map_err(|error| error.to_string())
            .and_then(|state| {
                // As for a Falco definition; a macro has no id to tell two
                // instances' apart, so one that may be production's is left.
                let mut others = Vec::new();
                for peer in self.named_peers(SPLUNK, tenant) {
                    let state = load_state(&OsFs, self.root, &peer.tenant)
                        .map_err(|error| error.to_string())?;
                    others.push((peer, state));
                }
                let is_closed = |change: &Change| self.closed(change, None);
                let release = || self.release_tenant(SPLUNK, tenant);
                let tip = |key: &MacroKey| holds(&tips.macros, tenant, key);
                let taken = |key: &MacroKey| holds_any(&tips.macros, &others, key);
                let owned = |key: &MacroKey, _: Option<&str>| -> Answer {
                    if state.get(&identity(key)).is_some() {
                        return Ok(true);
                    }
                    if others
                        .iter()
                        .any(|(_, state)| state.get(&identity(key)).is_some())
                    {
                        return Ok(true);
                    }
                    let identity = identity(key);
                    self.another_names(SPLUNK, tenant, |root, peer| {
                        super::super::deploy_macros::state_names(&OsFs, root, peer, &identity)
                    })
                };
                retire_named::plan_macros(
                    record,
                    &NamedFacts {
                        closed: &is_closed,
                        release_tenant: &release,
                        tip_holds: &tip,
                        production_takes: &taken,
                        owned_elsewhere: &owned,
                        id_bound: &|_| Ok(false),
                    },
                )
            });
        let plan = match planned {
            Ok(plan) => plan,
            Err(message) => {
                ran.unread.push(Unread { path, message });
                return;
            }
        };
        log_merged(SPLUNK, tenant, &plan, |key| identity(key).to_string());
        let sharing: HashMap<&MacroKey, Sharing> = record
            .entries
            .iter()
            .map(|entry| (&entry.key, entry.sharing))
            .collect();
        let mut outcomes = Vec::new();
        for retirement in &plan.retirements {
            let (outcome, reason) = match retirement.action {
                Action::Leave(left) => (Outcome::Left, Some(named_left_reason(left).to_owned())),
                Action::Delete => self.delete_macro(
                    tenants,
                    tenant,
                    &retirement.key,
                    sharing
                        .get(&retirement.key)
                        .copied()
                        .unwrap_or(Sharing::App),
                ),
            };
            let entry = entry(
                SPLUNK,
                tenant,
                retirement,
                (
                    identity(&retirement.key).to_string(),
                    macro_key_json(&retirement.key),
                ),
                (outcome, reason),
            );
            entry.log();
            ran.entries.push(entry);
            outcomes.push(outcome);
        }
        let mut settled = retire_named::settle_macros(plan, &outcomes);
        if settled != *record {
            let empty = settled.is_empty();
            save(settled.save(&OsFs), path, empty, ran);
        }
    }

    fn delete_macro(
        &self,
        tenants: &mut Tenants<'_>,
        tenant: &str,
        key: &MacroKey,
        sharing: Sharing,
    ) -> (Outcome, Option<String>) {
        let Some(deployer) = tenants
            .cx
            .registry
            .get(SPLUNK)
            .and_then(opentide_connectors::Platform::deployer)
        else {
            return (Outcome::Failed, Some("no Splunk connector".to_owned()));
        };
        if (tenants.cx.interrupted)() {
            return (Outcome::Failed, Some("interrupted".to_owned()));
        }
        // No offline callers: the closed change's saved searches were
        // retired with its records, and the live check reads what is left.
        let finish = MacroFinish::new(MacroStateEntry::new(
            &identity(key),
            opentide_connectors::splunk::macros::Sharing::parse(sharing.as_str())
                .unwrap_or_default(),
            None,
        ))
        .with_retire(Some(MacroRetire::new(true)));
        let ran = match tenants.connect(&self.compile, deployer, SPLUNK, tenant) {
            Ok(cx) => {
                opentide_connectors::runtime::block_on(Splunk::new().finish_macro(cx, &finish))
            }
            Err(why) => return (Outcome::Failed, Some(why)),
        };
        match ran {
            Ok(Ok(outcome)) => match outcome.failure {
                None => (Outcome::Deleted, None),
                Some(failure) if failure.code == MACRO_MANAGED => {
                    (Outcome::Left, Some(failure.message))
                }
                Some(failure) => (
                    Outcome::Failed,
                    Some(format!("{}: {}", failure.code, failure.message)),
                ),
            },
            Ok(Err(error)) => {
                let message = error.to_string();
                tenants.fail(SPLUNK, tenant, &message);
                (Outcome::Failed, Some(message))
            }
            Err(error) => (Outcome::Failed, Some(error.to_string())),
        }
    }
}

/// Logs the changes *plan* kept as merged.
fn log_merged<R, K>(
    platform: &str,
    tenant: &str,
    plan: &NamedPlan<R, K>,
    name: impl Fn(&K) -> String,
) {
    for (key, change) in &plan.merged {
        tracing::info!(
            platform,
            tenant,
            key = name(key),
            change = change.number,
            "staging_change_merged"
        );
    }
}

/// Reports a record's write: written, removed, or kept unwritten.
fn save(saved: std::io::Result<()>, path: String, empty: bool, ran: &mut Ran) {
    match saved {
        Ok(()) if empty => ran.removed.push(path),
        Ok(()) => ran.written.push(path),
        Err(error) => ran.unread.push(Unread {
            path,
            message: format!("could not be written ({error})"),
        }),
    }
}
