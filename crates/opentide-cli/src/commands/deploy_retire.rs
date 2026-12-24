//! The rules `opentide deploy` deployed whose file is gone (#1713): found,
//! warned about, and with `--prune` retired from the tenants that hold them.
//!
//! Two kinds of evidence say a rule was deployed and its file deleted, and
//! nothing else does:
//!
//! - **The run's diff** (a change-detection run): the rule files the run's
//!   commits deleted from the rules folder, read as the diff's base commit
//!   held them, so the rule's UUID, name and platform blocks are known.
//! - **Deployment state** (`.opentide/states/deployment/`): the shards of the
//!   platforms that keep vendor ids. A change-detection run reads the shards
//!   of the deleted files' rules; an `--all` run reads every shard, and a
//!   shard whose rule is in no file is an orphan.
//! - **This change's inflight id record** (#4350): in a pull or merge
//!   request run that records, a record that lists the run's own change for
//!   a rule no file holds, which no diff shows when the change added the
//!   file and deleted it again. Only a binding that change alone holds is
//!   retired; another change's never is (deployment-state 1.23, "Who reads
//!   it").
//!
//! A UUID that any rule of the workspace still holds (a file moved or
//! renamed, to where deploy does not read it too, #4728) is never retired. A
//! platform that keeps ids retires only the
//! tenants and ids its shard records, and forgets them once retired; the
//! others (Sentinel, Microsoft Defender, Splunk, Elastic, HarfangLab) retire from the deleted
//! file alone, on the tenants its blocks reached, as the same blocks would
//! retire with a status that maps to `DELETION` (Microsoft Defender by
//! `opentide-<uuid>`, the id it deployed the rule under). Carbon Black Cloud cannot
//! retire a report without the rule, so its rows say so.

use std::collections::HashSet;
use std::path::Path;

use opentide_compile::Json as CJson;
use opentide_compile::plan::{self, Change};
use opentide_compile::promotion::Settings;
use opentide_compile::strategy::{DEPLOYABLE, StatusStrategy};
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_workspace::state::inflight::{DeploymentRecord, Forge, record_dir, seen_id};
use opentide_workspace::state::shard::StateError;
use opentide_workspace::{FileSystem, Workspace};

use super::deploy_state;
use crate::env::Env;

mod strays;

/// The reason a Carbon Black Cloud row carries: its connector retires a
/// report from the rule's own query and watchlist, which a deleted file no
/// longer gives.
pub const CARBON_BLACK_UNSUPPORTED: &str = "retiring a deleted rule is not supported on \
     carbon_black_cloud: remove its report from the watchlist by hand";

/// Which rules the run reads, and so which evidence it has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// The files the run's commits changed: deletions are in the diff.
    Changes,
    /// `--all`: every rule file, and every deployment state shard.
    All,
    /// `--uuid` or `--file`: the named rules only; nothing is retired.
    Selected,
}

/// A rule deployed earlier whose file is gone.
#[derive(Clone, Debug)]
struct Orphan {
    uuid: String,
    name: String,
    /// The deleted file's `description`.
    description: String,
    /// The deleted file's `configurations`, when the diff gave it.
    blocks: Option<CJson>,
    /// Whether the deleted file was one deploy did not read (#4728): the rule
    /// was deployed before the file moved there, or never. Only deployment
    /// state tells the two apart.
    stray: bool,
    /// Its deployment state shard, when it is evidence of the rule: the
    /// shard of a file the diff deleted, or an orphan shard of an `--all`
    /// run. `None` for a rule found by its inflight id record alone, whose
    /// shard this run does not retire from.
    shard: Option<deploy_state::Shard>,
    /// Its inflight id record, in a run that records ([`Search::records`]):
    /// the record (`exists` false when there is none), or why it does not
    /// read.
    record: Option<Result<DeploymentRecord, StateError>>,
}

/// The pull or merge request a run that records runs for, from its CI
/// metadata: the change whose own record bindings its `--prune` retires.
pub(crate) type ChangeId = (Forge, u64);

/// Where the id a retirement deletes comes from, and so which file forgets
/// it once the rule is deleted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Binding {
    /// No binding: an address derived from the rule, or a HarfangLab YARA
    /// file found by its marker. Nothing is forgotten.
    None,
    /// The deployment shard's binding: the shard forgets it. In a run that
    /// cannot persist state, row 3c keeps it on a tenant that accepts
    /// `RELEASE`.
    Shard,
    /// The inflight id record's binding, which only this run's change holds:
    /// the record forgets it, and the shard is not touched.
    Record {
        /// A Sysdig binding whose `replaces` is the id the shard binds, on a
        /// tenant that accepts `RELEASE` (a rename row 3c kept): that id. The
        /// record's own rule is deleted without its `replaces`, and the
        /// shard's rule and binding stay for the production run
        /// (`deployment_state_shard_kept`).
        keeps_replaced: Option<String>,
        /// The rule the shard's own Sysdig binding still replaces, on a
        /// tenant that accepts `RELEASE`: production has not finished, and
        /// the rule this binding names may be the one that runs, so a run
        /// that cannot persist state deletes none (deployment-state 1.43).
        unfinished: Option<String>,
    },
}

/// What retiring a rule on one tenant sends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Request {
    /// A delete of `rule_id` with `body`, by the id `binding` holds.
    Delete {
        /// The id the platform knows the rule by.
        rule_id: String,
        /// What the platform reads beside the id (Splunk's description,
        /// HarfangLab's kind); empty for most.
        body: Vec<u8>,
        /// Where the id comes from, and which file forgets it once deleted.
        binding: Binding,
    },
    /// The platform cannot retire it: why.
    Unsupported(String),
    /// The rule's state cannot be read, so what it binds on the tenant is
    /// not known: the retirement fails with the state's code (row 2).
    Refused(StateError),
}

/// One rule to retire on one tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Retirement {
    /// The platform's identifier (`splunk`).
    pub platform: String,
    /// The tenant's name in the platform's configuration.
    pub tenant: String,
    /// The rule's canonical UUID.
    pub uuid: String,
    /// Its name, as its file last had it (its UUID when unknown).
    pub name: String,
    /// Its block's status as its file last had it; empty when unknown.
    pub status: String,
    /// Whether only the status `[promotion]` moves the block to reaches the
    /// tenant: the rule may never have been deployed there (#4709).
    pub promoted: bool,
    /// What is sent.
    pub request: Request,
}

impl Retirement {
    /// The plan's row: one whose state does not read fails, as the real
    /// run's retirement does.
    pub fn change(&self) -> Change {
        Change {
            platform: self.platform.clone(),
            tenant: Some(self.tenant.clone()),
            uuid: self.uuid.clone(),
            name: self.name.clone(),
            status: self.status.clone(),
            action: "delete",
            fails: matches!(self.request, Request::Refused(_)),
            retired: true,
        }
    }

    /// The binding the retirement deletes by; `None` when it sends nothing.
    pub fn binding(&self) -> Option<&Binding> {
        match &self.request {
            Request::Delete { binding, .. } => Some(binding),
            Request::Unsupported(_) | Request::Refused(_) => None,
        }
    }

    /// The address this retirement deletes that the default branch may
    /// deploy on its tenant, for deployment 1.20's "In a run that cannot
    /// persist state": the address derived from the rule, its HarfangLab
    /// Sigma rule's UUID (whether or not the record binds it), or `its
    /// marker` for a HarfangLab YARA file found by it. `None` for a shard
    /// binding, which row 3c guards; for a record binding of an id the tenant
    /// gave this change's own copy; and for a retirement that sends nothing.
    pub fn production_address(&self) -> Option<String> {
        let Request::Delete {
            rule_id,
            body,
            binding,
        } = &self.request
        else {
            return None;
        };
        match binding {
            Binding::Shard => None,
            Binding::None if *body == yara_delete_body() => Some("its marker".to_owned()),
            Binding::None => Some(rule_id.clone()),
            // A HarfangLab record binding that is the rule's UUID is a Sigma
            // rule's derived address ([`state_retirements`]).
            Binding::Record { .. }
                if self.platform == opentide_compile::harfanglab::PLATFORM
                    && *rule_id == self.uuid =>
            {
                Some(rule_id.clone())
            }
            Binding::Record { .. } => None,
        }
    }

    /// The Sysdig rule a record binding names, and the one the shard's own
    /// binding still replaces ([`Binding::Record`]'s `unfinished`).
    pub fn unfinished(&self) -> Option<(&str, &str)> {
        match &self.request {
            Request::Delete {
                rule_id,
                binding:
                    Binding::Record {
                        unfinished: Some(old),
                        ..
                    },
                ..
            } => Some((rule_id, old)),
            _ => None,
        }
    }
}

/// What the search found.
#[derive(Clone, Debug, Default)]
pub struct Found {
    /// The rules to retire, platform by platform, tenant by tenant.
    pub retirements: Vec<Retirement>,
    /// What the run should say: what was found and not retired, and why.
    pub warnings: Vec<String>,
    /// Without `--prune`: what `--prune` would retire, sent nowhere.
    pub retirable: Vec<Retirement>,
}

impl Found {
    /// The `retirable` list `--json` carries without `--prune` (#1713):
    /// each rule a `RELEASE` run with `--prune` would retire, on each tenant.
    pub fn retirable_json(&self) -> Option<CJson> {
        if self.retirable.is_empty() {
            return None;
        }
        Some(CJson::Array(
            self.retirable
                .iter()
                .map(|retirement| {
                    let mut row = opentide_compile::json::Object::new();
                    row.insert("platform".into(), retirement.platform.clone().into());
                    row.insert("tenant".into(), retirement.tenant.clone().into());
                    row.insert("uuid".into(), retirement.uuid.clone().into());
                    row.insert("name".into(), retirement.name.clone().into());
                    row.insert("status".into(), retirement.status.clone().into());
                    row.insert("action".into(), "delete".into());
                    match &retirement.request {
                        Request::Unsupported(reason) => {
                            row.insert("unsupported".into(), reason.clone().into());
                        }
                        Request::Refused(error) => {
                            row.insert("refused".into(), error.code.into());
                            row.insert("message".into(), error.message.clone().into());
                        }
                        Request::Delete { .. } => {}
                    }
                    CJson::Object(row)
                })
                .collect(),
        ))
    }
}

impl Found {
    /// The platforms the retirements are on, in order.
    pub fn platforms(&self) -> Vec<String> {
        let mut platforms: Vec<String> = Vec::new();
        for retirement in &self.retirements {
            if !platforms.contains(&retirement.platform) {
                platforms.push(retirement.platform.clone());
            }
        }
        platforms
    }

    /// The retirements on `platform`.
    pub fn on<'a>(&'a self, platform: &'a str) -> impl Iterator<Item = &'a Retirement> + 'a {
        self.retirements
            .iter()
            .filter(move |retirement| retirement.platform == platform)
    }
}

/// What the search reads.
pub struct Search<'a> {
    /// The workspace, as the run reads it.
    pub workspace: &'a Workspace,
    /// The resolved configuration and statuses.
    pub owned: &'a opentide_compile::Owned,
    /// The environment (CI's variables pick the diff).
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// Which rules the run reads.
    pub mode: Mode,
    /// `--platform`.
    pub platform: Option<&'a str>,
    /// `--prune`: the warnings name what will be retired, not how to.
    pub prune: bool,
    /// Whether the run records its bindings in the inflight id records (a
    /// pull or merge request run that does not persist state,
    /// [`Settings::records_inflight`](opentide_compile::state_plan::Settings::records_inflight)):
    /// it sees what a record binds, after the shard (deployment-state 1.23),
    /// and retires a record binding only its own change holds (the change
    /// its CI metadata names).
    pub records: bool,
}

/// The rules deployed earlier whose file is gone, and what retiring each on
/// each tenant sends.
pub fn find(search: &Search<'_>) -> Found {
    let mut found = Found::default();
    if search.mode == Mode::Selected {
        return found;
    }
    let workspace = search.workspace;
    let root = workspace.root().to_path_buf();
    let index = workspace.index();
    let present: HashSet<String> = index
        .rules()
        .map(|object| opentide_compile::rule::canonical_uuid(&object.uuid))
        .collect();
    let change = search.records.then(|| this_change(search.env)).flatten();
    let fs = workspace.fs().as_ref();
    // Whether the run knows which rule files it deleted: a change-detection
    // run whose diff does not read retires nothing, record orphans included.
    let mut diff_read = true;
    let mut orphans = match search.mode {
        Mode::Changes => {
            deleted_orphans(search, &present, &mut found.warnings).unwrap_or_else(|| {
                diff_read = false;
                Vec::new()
            })
        }
        Mode::All => {
            if present.is_empty() {
                // An empty or misplaced rules folder would make every shard
                // an orphan: never prune from nothing.
                let shards = deploy_state::recorded_uuids(fs, &root);
                if !shards.is_empty() {
                    found.warnings.push(format!(
                        "the workspace holds no rule, so the {} in .opentide/states/deployment/ \
                         {} not checked for deleted rules: nothing is retired. To retire the \
                         last rule, deploy it with a DELETION status and delete its file after, \
                         or keep one other rule file (an INERT one) in the workspace for the run",
                        plan::plural(shards.len(), "deployment state shard"),
                        if shards.len() == 1 { "was" } else { "were" }
                    ));
                }
                return found;
            }
            state_orphans(fs, &root, &present, search.records)
        }
        Mode::Selected => Vec::new(),
    };
    // A rule this change deployed and whose file is gone, which no diff
    // shows when the change added the file and deleted it again: its own
    // record bindings say so. Another change's never do.
    if search.records && diff_read {
        for orphan in recorded_orphans(fs, &root, &present, change) {
            if !orphans.iter().any(|held| held.uuid == orphan.uuid) {
                orphans.push(orphan);
            }
        }
    }
    if orphans.is_empty() {
        return found;
    }
    // A rule file that does not load, or mistypes its UUID, holds a UUID the
    // index does not: its rule would look deleted. So does a file deploy does
    // not read.
    let mut strays = strays::strays(workspace);
    strays.unread.extend(
        (index.rules())
            .filter(|object| deploy_state::canonical(&object.uuid).is_none())
            // A template's placeholder is no rule's.
            .filter(|object| strays::mistyped(&object.uuid))
            .map(|object| object.path.clone()),
    );
    // A broken link in the rules folder is in both.
    let failed = (index.load_errors.iter()).filter(|error| !strays.unread.contains(&error.path));
    let unread = failed.count() + strays.unread.len();
    if unread > 0 {
        found.warnings.push(format!(
            "{} deployed earlier {} no rule file, but {} could not be read{}, so deploy cannot \
             tell a deleted rule from an unreadable one: nothing is retired; fix {}",
            plan::plural(orphans.len(), "rule"),
            if orphans.len() == 1 { "has" } else { "have" },
            plan::plural(unread, "object file"),
            named(&root, &strays.unread),
            if index.load_errors.is_empty() {
                "what is named: a broken link, a folder that cannot be listed or is too large, or \
                 a file that does not parse or whose uuid is not a UUID"
            } else {
                "the files (opentide validate shows where)"
            }
        ));
        return found;
    }
    let enabled = plan::enabled_with(&search.owned.config, &crate::plugins::plugin_ids());
    for orphan in &orphans {
        if let Some(path) = strays.rules.get(&orphan.uuid) {
            let mut left = Found::default();
            retire_orphan(search, (&enabled, change), orphan, &mut left);
            if !left.retirements.is_empty() {
                found.warnings.push(stray_warning(&root, orphan, path));
            }
            continue;
        }
        retire_orphan(search, (&enabled, change), orphan, &mut found);
    }
    if !search.prune && !found.retirements.is_empty() {
        warn_retirable(&mut found);
        found.retirable = std::mem::take(&mut found.retirements);
    }
    found
}

/// *paths* in brackets, relative to *root*, the first five of them; nothing
/// for none.
fn named(root: &Path, paths: &[std::path::PathBuf]) -> String {
    const SHOWN: usize = 5;
    if paths.is_empty() {
        return String::new();
    }
    let shown: Vec<String> = (paths.iter().take(SHOWN))
        .map(|path| opentide_workspace::index::shown_path(path, root))
        .collect();
    let more = if paths.len() > SHOWN { ", ..." } else { "" };
    format!(" ({}{more})", shown.join(", "))
}

/// Why *orphan* is neither deployed nor retired: the file at *path* holds it,
/// where deploy does not read it.
fn stray_warning(root: &Path, orphan: &Orphan, path: &Path) -> String {
    format!(
        "rule {} ({}) was deployed earlier and is now in {}, which deploy does not read, so it is \
         neither updated nor retired: deploy reads the .yaml and .yml files directly in the rules \
         folder. Move the file back there to deploy the rule, or to retire it with a status that deletes it",
        orphan.name,
        orphan.uuid,
        opentide_workspace::index::shown_path(path, root)
    )
}

/// The warnings of a run without `--prune` that found *found*'s
/// retirements: which rules a `--prune` run would retire. A rule only this
/// pull or merge request's record binds is retired by this change's own
/// `--strategy RELEASE --prune` run, or by `opentide deploy retire-staging`
/// once the change closes: a production run never reads the record.
fn warn_retirable(found: &mut Found) {
    let recorded = |uuid: &str| {
        found
            .retirements
            .iter()
            .filter(|retirement| retirement.uuid == uuid)
            .all(|retirement| matches!(retirement.binding(), Some(Binding::Record { .. })))
    };
    let (staged, production): (Vec<&Retirement>, Vec<&Retirement>) = found
        .retirements
        .iter()
        .partition(|retirement| recorded(&retirement.uuid));
    let mut warnings = Vec::new();
    let tails: [fn(&str) -> String; 2] = [
        |it| format!("a --strategy RELEASE run with --prune retires {it}"),
        |it| {
            format!(
                "only this pull or merge request's inflight id record binds {it}, so its own \
                 --strategy RELEASE run with --prune retires {it}, and opentide deploy \
                 retire-staging does once the change closes (a production run never reads the \
                 record)"
            )
        },
    ];
    for (group, tail) in [production, staged].into_iter().zip(tails) {
        if let Some(warning) = retirable_warning(&group, tail) {
            warnings.push(warning);
        }
    }
    found.warnings.extend(warnings);
}

/// One warning naming *group*'s rules and tenants, then *tail* of "it" or
/// "them"; `None` for an empty group.
fn retirable_warning(group: &[&Retirement], tail: fn(&str) -> String) -> Option<String> {
    if group.is_empty() {
        return None;
    }
    let mut rules: Vec<String> = Vec::new();
    for retirement in group {
        // A rule known only from deployment state has no name.
        let label = if retirement.name == retirement.uuid {
            retirement.uuid.clone()
        } else {
            format!("{} ({})", retirement.name, retirement.uuid)
        };
        if !rules.contains(&label) {
            rules.push(label);
        }
    }
    Some(format!(
        "{} {} {} no rule file any more and {} not retired from {}: {}; {}",
        plan::plural(rules.len(), "rule"),
        // Only a production run that failed deployed them there (#4709).
        if group.iter().all(|retirement| retirement.promoted) {
            "that may have been deployed"
        } else {
            "deployed earlier"
        },
        if rules.len() == 1 { "has" } else { "have" },
        if rules.len() == 1 { "is" } else { "are" },
        plan::plural(
            group
                .iter()
                .map(|r| (&r.platform, &r.tenant))
                .collect::<HashSet<_>>()
                .len(),
            "tenant"
        ),
        rules.join(", "),
        tail(if rules.len() == 1 { "it" } else { "them" })
    ))
}

/// The rule files the run's diff deleted whose rule no file holds now;
/// `None` when the diff does not read (with a warning).
fn deleted_orphans(
    search: &Search<'_>,
    present: &HashSet<String>,
    warnings: &mut Vec<String>,
) -> Option<Vec<Orphan>> {
    let workspace = search.workspace;
    let root = workspace.root().to_path_buf();
    let (_, folder) = opentide_compile::dry_run::rules_folder(workspace);
    let lookup = |name: &str| search.env.get(name).map(str::to_owned);
    let source = opentide_compile::git::diff_source(&lookup);
    let deleted = match opentide_compile::git::deleted_paths(&root, search.cwd, &lookup, source) {
        Ok(deleted) => deleted,
        Err(error) => {
            warnings.push(format!(
                "cannot tell which rule files the run deleted, so none is retired: {}",
                error.message()
            ));
            return None;
        }
    };
    let paths: Vec<String> = deleted.iter().map(|file| file.path.clone()).collect();
    let (top, _) = opentide_compile::git::split_rule_paths(&paths, &folder);
    // A rule deleted from the rules folder itself is known by that file.
    let files = (deleted.iter())
        .filter(|file| top.contains(&file.path))
        .map(|file| (file, false));
    let strays = (deleted.iter())
        .filter(|file| !top.contains(&file.path) && strays::is_stray(&file.path, &folder))
        .map(|file| (file, true));
    let mut orphans: Vec<Orphan> = Vec::new();
    for (file, stray) in files.chain(strays) {
        let data = opentide_schema::node::load_bytes(&file.content)
            .ok()
            .and_then(|document| document.root_node().map(CJson::from_node));
        let uuid = data
            .as_ref()
            .and_then(|data| data.get("metadata"))
            .and_then(|metadata| metadata.get("uuid"))
            .and_then(CJson::as_str)
            .and_then(deploy_state::canonical);
        let Some(uuid) = uuid else {
            if stray {
                // Not known to be a rule's.
                continue;
            }
            warnings.push(format!(
                "{} was deleted, but its last version names no rule UUID, so its rule cannot be \
                 retired: remove it from the tenants by hand",
                file.path
            ));
            continue;
        };
        if present.contains(&uuid) || orphans.iter().any(|orphan| orphan.uuid == uuid) {
            continue;
        }
        let text = |key: &str| {
            data.as_ref()
                .and_then(|data| data.get(key))
                .and_then(CJson::as_str)
                .map(str::to_owned)
        };
        let fs = search.workspace.fs().as_ref();
        let shard = deploy_state::Shard::load(fs, &root, &uuid)
            .ok()
            .filter(|shard| shard.exists);
        let record = record_of(fs, &root, &uuid, search.records);
        orphans.push(Orphan {
            name: text("name").unwrap_or_else(|| uuid.clone()),
            description: text("description").unwrap_or_default(),
            blocks: data
                .as_ref()
                .and_then(|data| data.get("configurations"))
                .cloned(),
            stray,
            uuid,
            shard,
            record,
        });
    }
    Some(orphans)
}

/// The deployment state shards whose rule no file holds. Their inflight id
/// records are read too, in a run that records (*records*), for the
/// bindings this change holds there; a record is never by itself evidence
/// of a deleted rule ([`recorded_orphans`] says when it is). Read through
/// *fs*: a dry run's reads the records its fold moved into them.
fn state_orphans(
    fs: &dyn FileSystem,
    root: &Path,
    present: &HashSet<String>,
    records: bool,
) -> Vec<Orphan> {
    deploy_state::recorded_uuids(fs, root)
        .into_iter()
        .filter(|uuid| !present.contains(uuid))
        .filter_map(|uuid| {
            let shard = deploy_state::Shard::load(fs, root, &uuid).ok()?;
            Some(Orphan {
                name: uuid.clone(),
                description: String::new(),
                blocks: None,
                stray: false,
                record: record_of(fs, root, &uuid, records),
                uuid,
                shard: Some(shard),
            })
        })
        .collect()
}

/// The rules whose inflight id record lists *change* on a tenant, and which
/// no file holds: what this change deployed and then deleted, which no diff
/// shows when the change added the file and deleted it again (#4350). Only
/// a binding *change* alone holds is retired ([`held_by`]); the others are
/// warned about. A record that does not read is one too, since what it
/// binds is not known: its retirement is refused (row 2). Nothing without
/// *change*.
fn recorded_orphans(
    fs: &dyn FileSystem,
    root: &Path,
    present: &HashSet<String>,
    change: Option<ChangeId>,
) -> Vec<Orphan> {
    let Some(change) = change else {
        return Vec::new();
    };
    record_uuids(fs, root)
        .into_iter()
        .filter(|uuid| !present.contains(uuid))
        .filter_map(|uuid| {
            let record = DeploymentRecord::load(fs, root, &uuid);
            let evidence = match &record {
                Ok(record) => record.platforms.iter().any(|(platform, tenants)| {
                    tenants.keys().any(|tenant| {
                        record
                            .changes_of(platform, tenant)
                            .iter()
                            .any(|held| (held.forge, held.number) == change)
                    })
                }),
                Err(_) => true,
            };
            evidence.then(|| Orphan {
                name: uuid.clone(),
                description: String::new(),
                blocks: None,
                stray: false,
                uuid,
                shard: None,
                record: Some(record),
            })
        })
        .collect()
}

/// Whether *record*'s binding of *platform* and *tenant* is held by
/// *change* alone: the only binding a pull or merge request run's
/// `--prune` retires ([`inflight::held_alone`]).
///
/// [`inflight::held_alone`]: opentide_compile::generate::inflight::held_alone
pub(crate) fn held_by(
    record: &DeploymentRecord,
    platform: &str,
    tenant: &str,
    change: ChangeId,
) -> bool {
    opentide_compile::generate::inflight::held_alone(record, platform, tenant, Some(change))
}

/// The pull or merge request the run's CI metadata names, as the inflight
/// id record lists it; `None` when it names none (such a run records
/// nothing either).
pub(crate) fn this_change(env: &Env) -> Option<ChangeId> {
    let text = |name: &str| env.get(name).map(str::to_owned);
    opentide_compile::generate::inflight::this_change(&text)
}

/// The inflight id record of *uuid*, in a run that records (*records*).
fn record_of(
    fs: &dyn FileSystem,
    root: &Path,
    uuid: &str,
    records: bool,
) -> Option<Result<DeploymentRecord, StateError>> {
    records.then(|| DeploymentRecord::load(fs, root, uuid))
}

/// The rule UUIDs whose inflight id records `.opentide/inflight/deployment/`
/// holds, in name order.
fn record_uuids(fs: &dyn FileSystem, root: &Path) -> Vec<String> {
    let Ok(entries) = fs.read_dir(&record_dir(root)) else {
        return Vec::new();
    };
    let mut uuids: Vec<String> = entries
        .into_iter()
        .filter(|entry| !entry.symlink && entry.kind == opentide_workspace::fs::EntryKind::File)
        .filter_map(|entry| {
            let name = entry.file_name.into_string().ok()?;
            name.strip_suffix(".json").and_then(deploy_state::canonical)
        })
        .collect();
    uuids.sort_unstable();
    uuids
}

/// The body of a HarfangLab YARA file's delete: its kind alone.
pub(super) fn yara_delete_body() -> Vec<u8> {
    use opentide_compile::harfanglab::{Kind, request_body};
    serde_json::to_vec(&request_body(Kind::Yara, None)).unwrap_or_default()
}

/// The platforms *orphan* was deployed to by its evidence: its shard's, its
/// record's (each of *enabled* that keeps ids when it does not read), then
/// its file's.
fn platforms_of(orphan: &Orphan, enabled: &[String]) -> Vec<String> {
    let mut platforms: Vec<String> = Vec::new();
    if let Some(shard) = &orphan.shard {
        platforms.extend(shard.platforms.keys().cloned());
    }
    let recorded: Vec<String> = match &orphan.record {
        Some(Ok(record)) => record.platforms.keys().cloned().collect(),
        // What it binds is not known: every platform that keeps state is
        // refused (row 2).
        Some(Err(_)) => enabled
            .iter()
            .filter(|platform| opentide_workspace::state::stores_ids(platform))
            .cloned()
            .collect(),
        None => Vec::new(),
    };
    for platform in recorded {
        if !platforms.contains(&platform) {
            platforms.push(platform);
        }
    }
    if let Some(CJson::Object(blocks)) = &orphan.blocks {
        for (platform, _) in blocks {
            if !platforms.contains(platform) {
                platforms.push(platform.clone());
            }
        }
    }
    platforms
}

/// Each tenant `orphan` is on, and what retiring it there sends: on the
/// *enabled* platforms, a record binding only *change* holds.
fn retire_orphan(
    search: &Search<'_>,
    (enabled, change): (&[String], Option<ChangeId>),
    orphan: &Orphan,
    found: &mut Found,
) {
    let config = &search.owned.config;
    for platform in platforms_of(orphan, enabled) {
        if search.platform.is_some_and(|only| only != platform) || !enabled.contains(&platform) {
            continue;
        }
        let tables = plan::tenants(config, &PlatformKey::new(&platform));
        let block = orphan
            .blocks
            .as_ref()
            .and_then(|blocks| blocks.get(&platform))
            .filter(|block| !block.is_null());
        let status = block
            .and_then(opentide_compile::deploy::status)
            .unwrap_or_default();
        let row = |tenant: &str, request: Request| Retirement {
            platform: platform.clone(),
            tenant: tenant.to_owned(),
            uuid: orphan.uuid.clone(),
            name: orphan.name.clone(),
            status: status.clone(),
            promoted: false,
            request,
        };
        // HarfangLab keeps a YARA file's id alone: its recorded tenants go by
        // id, and the deleted block says where else the rule went.
        let harfanglab = platform == opentide_compile::harfanglab::PLATFORM;
        let mut by_id: Vec<(String, ByState)> = Vec::new();
        if opentide_workspace::state::stores_ids(&platform) {
            // Deployment state is the only proof: its tenants and ids alone,
            // the record's after the shard's in a run that records.
            by_id = state_retirements(search, (orphan, change), (&platform, tables), &row, found);
            if !harfanglab {
                continue;
            }
        }
        // No state: the deleted file's block says where it went.
        let Some(block) = block else {
            continue;
        };
        let (own, promoted) = deployed_as(search.owned, &status);
        // A YARA file's id is the tenant's: state says where it went. A Carbon
        // Black Cloud report is removed by hand, so a rule that likely never
        // had one asks for nothing.
        let promoted = promoted.filter(|_| match PlatformId::parse(&platform) {
            Some(PlatformId::Harfanglab) => plan::keeps_no_id(&platform, Some(block)),
            Some(PlatformId::CarbonBlackCloud) => own.is_some(),
            _ => true,
        });
        if orphan.stray {
            // An import nobody deployed has the UUID of the tenant's own rule.
            found.warnings.push(format!(
                "the deleted file of rule {} ({}) was where deploy does not read it, so whether \
                 opentide deployed the rule to {platform} is not known and it is not retired \
                 there: remove it from the tenants by hand if it is still on them",
                orphan.name, orphan.uuid
            ));
            continue;
        }
        let tenants: Vec<plan::Tenant> = tables.iter().map(plan::Tenant::from_config).collect();
        let reached = |strategy: Option<StatusStrategy>| -> Vec<&str> {
            strategy
                .into_iter()
                .flat_map(|strategy| {
                    plan::rule_tenants(&tenants, block, strategy, &DEPLOYABLE, false)
                })
                .map(|tenant| tenant.name.as_str())
                .collect()
        };
        let (own, promoted) = (reached(own), reached(promoted));
        for tenant in &tenants {
            let name = tenant.name.as_str();
            let only_promoted = !own.contains(&name);
            if only_promoted && !promoted.contains(&name) {
                continue;
            }
            // Its recorded YARA file is retired by id above. A block that is `sigma` now
            // left a Sigma rule at its uuid as well, unless the record's binding of that
            // address retires it above, or holds it for another change, or does not read.
            let bound = by_id.iter().find(|(bound, _)| bound == tenant.name.trim());
            if bound.is_some_and(|(_, state)| match state {
                ByState::Sigma | ByState::Held => true,
                ByState::Yara => !opentide_compile::plan::keeps_no_id(&platform, Some(block)),
            }) {
                continue;
            }
            let table = tables.iter().find(|table| table.name == tenant.name);
            let request = stateless_request(&platform, orphan, block, table);
            found.retirements.push(Retirement {
                promoted: only_promoted,
                ..row(&tenant.name, request)
            });
        }
    }
}

/// The strategies a deleted block of *status* was deployed under: its own,
/// and the one of the status `[promotion]` moves it to. The production job
/// deploys the rule under that one before the file on the default branch
/// says so, so one that failed left the rule on production and the file as
/// it was (#4709), at a status that deploys nowhere (`INERT`) too. None for
/// a block already retired (`DELETION`), or a status that maps to no strategy.
fn deployed_as(
    owned: &opentide_compile::Owned,
    status: &str,
) -> (Option<StatusStrategy>, Option<StatusStrategy>) {
    let deployed = |status: &str| {
        let strategy = owned.statuses.strategy(status).ok()?;
        let deploys = !matches!(strategy, StatusStrategy::Inert | StatusStrategy::Deletion);
        deploys.then_some(strategy)
    };
    let promotion = Settings::new(&owned.config, &owned.statuses);
    // Never one of a `DELETION` status, nor of one the settings do not name.
    let promoted = (owned.statuses.strategy(status).ok())
        .and_then(|_| promotion.promoted(status))
        .and_then(deployed);
    (deployed(status), promoted)
}

/// What deployment state did with a tenant of a HarfangLab rule, which
/// decides whether the deleted block's Sigma address is retired there too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ByState {
    /// An id retired as a YARA file (or a tenant no longer configured): a
    /// block that is `sigma` now left a Sigma rule at its uuid as well.
    Yara,
    /// The rule's own UUID, retired as a Sigma rule.
    Sigma,
    /// Neither the run's to retire nor known: the record binds the rule's
    /// UUID for another change too, or does not read. Nothing else is sent.
    Held,
}

/// The retirements of *orphan* on *platform* (with its *tables*) by the ids
/// deployment state binds ([`state_bindings`], a record's only where
/// *change* alone holds it), each made by *row*; the tenants they are on,
/// each with what was done there ([`ByState`]).
fn state_retirements(
    search: &Search<'_>,
    (orphan, change): (&Orphan, Option<ChangeId>),
    (platform, tables): (&str, &[opentide_compile::config::Tenant]),
    row: &dyn Fn(&str, Request) -> Retirement,
    found: &mut Found,
) -> Vec<(String, ByState)> {
    let harfanglab = platform == opentide_compile::harfanglab::PLATFORM;
    let mut by_id = Vec::new();
    for (tenant, seen) in state_bindings(search, (orphan, change), platform, tables) {
        let tenant = tenant.as_str();
        let configured = tables.iter().any(|table| table.name.trim() == tenant);
        if !configured {
            // A tenant refused below is not retired another way either.
            by_id.push((tenant.to_owned(), ByState::Yara));
            found.warnings.push(format!(
                "rule {} has no file and deployment state records it on {platform} tenant \
                 {tenant:?}, which is no longer configured: remove it there by hand",
                orphan.uuid
            ));
            continue;
        }
        let (id, binding) = match seen {
            Ok((id, Some(binding))) => (id, binding),
            Ok((id, None)) => {
                // Another change holds the record's binding, with this one or
                // without it: its run, or retire-staging once no open change
                // lists it, removes it. Its Sigma address is not this run's
                // either.
                let state = if harfanglab && id == orphan.uuid {
                    ByState::Held
                } else {
                    ByState::Yara
                };
                by_id.push((tenant.to_owned(), state));
                found.warnings.push(format!(
                    "rule {} has no file and the inflight id record binds it on {platform} \
                     tenant {tenant:?} for another pull or merge request, so this run does not \
                     retire it: opentide deploy retire-staging does once no open change lists \
                     it",
                    orphan.uuid
                ));
                continue;
            }
            Err(error) => {
                by_id.push((tenant.to_owned(), ByState::Held));
                found.retirements.push(row(tenant, Request::Refused(error)));
                continue;
            }
        };
        // A HarfangLab record binding that is the rule's own UUID is a Sigma
        // rule's derived address, never an id the tenant gave a YARA file.
        let sigma = harfanglab && matches!(binding, Binding::Record { .. }) && id == orphan.uuid;
        by_id.push((
            tenant.to_owned(),
            if sigma { ByState::Sigma } else { ByState::Yara },
        ));
        let body = if sigma {
            use opentide_compile::harfanglab::{Kind, request_body};
            request_body(Kind::Sigma, None).to_compact().into_bytes()
        } else if harfanglab {
            yara_delete_body()
        } else {
            Vec::new()
        };
        found.retirements.push(row(
            tenant,
            Request::Delete {
                rule_id: id,
                body,
                binding,
            },
        ));
    }
    by_id
}

/// The id a run sees on a tenant and the binding the run retires it by,
/// `None` when it is a record binding another change holds too; or why it
/// cannot be known.
type Seen = Result<(String, Option<Binding>), StateError>;

/// The tenants of *platform* deployment state binds *orphan* on, each with
/// the id the run sees there ([`seen_id`]: the shard's, then, in a run that
/// records, the record's) and the binding it is: the shard's when the shard
/// is evidence of the orphan, the record's when *change* alone holds it.
/// A record that does not read makes every tenant of *tables* one, refused
/// (row 2).
fn state_bindings(
    search: &Search<'_>,
    (orphan, change): (&Orphan, Option<ChangeId>),
    platform: &str,
    tables: &[opentide_compile::config::Tenant],
) -> Vec<(String, Seen)> {
    let mut tenants: Vec<String> = Vec::new();
    let mut add = |tenant: &str| {
        if !tenants.iter().any(|held| held == tenant) {
            tenants.push(tenant.to_owned());
        }
    };
    if let Some(bound) = orphan
        .shard
        .as_ref()
        .and_then(|shard| shard.platforms.get(platform))
    {
        bound.keys().for_each(|tenant| add(tenant));
    }
    let record = match &orphan.record {
        Some(Ok(record)) => {
            if let Some(bound) = record.platforms.get(platform) {
                bound.keys().for_each(|tenant| add(tenant));
            }
            Some(record)
        }
        Some(Err(_)) => {
            for table in tables {
                add(table.name.trim());
            }
            None
        }
        None => None,
    };
    let root = search.workspace.root();
    tenants
        .into_iter()
        .filter_map(|tenant| {
            let seen = match seen_id(
                search.workspace.fs().as_ref(),
                root,
                &orphan.uuid,
                platform,
                &tenant,
                search.records,
            ) {
                Ok(Some(id)) => seen_binding(
                    (search, orphan, record, change),
                    (platform, &tenant, tables),
                    id,
                )?,
                Ok(None) => return None,
                Err(error) => Err(error),
            };
            Some((tenant, seen))
        })
        .collect()
}

/// Which binding *id*, the one the run sees for *orphan* (of the workspace
/// of *search*) on *tenant* of *platform*, is: the shard's, when the shard is evidence of the orphan and
/// binds it; else the record's (the shard's when the shard binds the same
/// id, since row 3c keeps that one), with no binding when a change other
/// than *change* holds it too. A binding the shard holds for another tenant of
/// the same backend, which production deploys to, is read as *tenant*'s when it
/// is the one *id* reaches ([`super::deploy_send::reached_shard`]). `None` when neither is the run's to retire: a
/// shard binding of a rule found by its record alone.
fn seen_binding(
    (search, orphan, record, change): (
        &Search<'_>,
        &Orphan,
        Option<&DeploymentRecord>,
        Option<ChangeId>,
    ),
    (platform, tenant, tables): (&str, &str, &[opentide_compile::config::Tenant]),
    id: String,
) -> Option<Seen> {
    if orphan
        .shard
        .as_ref()
        .and_then(|shard| shard.get(platform, tenant))
        == Some(id.as_str())
    {
        return Some(Ok((id, Some(Binding::Shard))));
    }
    let record = record.filter(|record| record.get(platform, tenant) == Some(id.as_str()))?;
    if !change.is_some_and(|change| held_by(record, platform, tenant, change)) {
        return Some(Ok((id, None)));
    }
    // A rule found by its record alone may still be in the shard.
    let (workspace, config) = (search.workspace, &search.owned.config);
    let shard = deploy_state::Shard::load(workspace.fs().as_ref(), workspace.root(), &orphan.uuid)
        .ok()
        .filter(|shard| shard.exists)
        .map(|shard| {
            super::deploy_send::reached_shard(
                shard,
                workspace,
                (config, search.env),
                (platform, tenant),
                search.records,
            )
        });
    // The shard binds the same id: the binding production deploys, which
    // row 3c keeps on a tenant that accepts RELEASE, or whose backend another
    // that does shares. On any other PREVIEW-only tenant row 3c does not
    // apply: the run deletes through the shard's binding and, unable to
    // persist state, leaves it bound (the legacy rule), as for a shard orphan
    // its diff shows.
    if shard.as_ref().and_then(|shard| shard.get(platform, tenant)) == Some(id.as_str()) {
        return Some(Ok((id, Some(Binding::Shard))));
    }
    // Row 3c: a rename's record binding replaces the shard's rule, which
    // production deploys on a tenant that accepts RELEASE, or on its
    // backend; that rule stays.
    let peers = || super::deploy_send::release_peers(config, platform, tenant, search.env);
    let productions = platform == opentide_workspace::state::sysdig::PLATFORM
        && (super::deploy_send::accepts_release(tables, tenant)
            || shard.as_ref().is_some_and(|shard| {
                let bound = shard.get(platform, tenant).unwrap_or_default();
                peers()
                    .iter()
                    .any(|peer| opentide_compile::backend::may_own(shard, platform, peer, bound))
            }));
    let unfinished = shard
        .as_ref()
        .filter(|_| productions)
        .and_then(|shard| shard.sysdig_binding(tenant)?.recorded.replaces)
        .map(|old| old.id)
        .or_else(|| {
            let shard = shard
                .as_ref()
                .filter(|_| platform == opentide_workspace::state::sysdig::PLATFORM)?;
            opentide_compile::backend::unfinished(shard, tenant, peers()).map(|(_, old)| old)
        });
    let keeps_replaced = productions
        .then(|| {
            let shard = shard.as_ref()?;
            record
                .replaces_shards(shard, platform, tenant)
                .then(|| shard.get(platform, tenant).map(str::to_owned))
                .flatten()
        })
        .flatten();
    Some(Ok((
        id,
        Some(Binding::Record {
            keeps_replaced,
            unfinished,
        }),
    )))
}

/// What retiring `orphan` sends to a platform that keeps no state.
fn stateless_request(
    platform: &str,
    orphan: &Orphan,
    block: &CJson,
    table: Option<&opentide_compile::config::Tenant>,
) -> Request {
    let delete = |rule_id: String, body: Vec<u8>| Request::Delete {
        rule_id,
        body,
        binding: Binding::None,
    };
    match PlatformId::parse(platform) {
        Some(PlatformId::Splunk) => {
            // The saved search's name, and the line naming the rule: the
            // connector deletes every saved search of the app that ends with
            // it, so an earlier name's copy goes too (#1657).
            let correlation = match block.get("correlation_search") {
                Some(CJson::Bool(set)) => *set,
                _ => table.is_some_and(|table| {
                    opentide_compile::splunk::enterprise_security(table).unwrap_or(false)
                }),
            };
            let name = opentide_compile::splunk::saved_search_name(&orphan.name, correlation);
            let mut body = opentide_compile::json::Object::new();
            body.insert(
                "description".into(),
                opentide_compile::splunk::described(&orphan.description, &orphan.uuid).into(),
            );
            delete(name, CJson::Object(body).to_compact().into_bytes())
        }
        Some(PlatformId::Harfanglab) => {
            let kind = if block.get("sigma").is_some_and(|value| !value.is_null()) {
                opentide_compile::harfanglab::Kind::Sigma
            } else if block.get("yara").is_some_and(|value| !value.is_null()) {
                opentide_compile::harfanglab::Kind::Yara
            } else {
                return Request::Unsupported(
                    "the deleted rule's harfanglab block is neither a sigma nor a yara rule".into(),
                );
            };
            let body = opentide_compile::harfanglab::request_body(kind, None);
            delete(orphan.uuid.clone(), body.to_compact().into_bytes())
        }
        Some(PlatformId::CarbonBlackCloud) => Request::Unsupported(CARBON_BLACK_UNSUPPORTED.into()),
        // The Defender rule id opentide gives the rule, `opentide-<uuid>`
        // (#1886): a retirement deletes only a rule opentide manages.
        Some(PlatformId::MicrosoftDefender) => delete(
            opentide_compile::microsoft_defender::rule_id_of(&orphan.uuid),
            Vec::new(),
        ),
        _ => delete(orphan.uuid.clone(), Vec::new()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A rule's inflight id record binding SentinelOne tenant `lab` to `52`
    /// for GitHub pull request 41.
    const RECORD: &str = "{\"changes\": {\"sentinel_one\": {\"lab\": [{\"number\": 41, \
        \"platform\": \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
        \"https://github.com/o/r/pull/41\", \"version\": 1}]}}, \"object_uuid\": \
        \"00000000-0000-4000-8003-000000000001\", \"platforms\": {\"sentinel_one\": {\"lab\": \
        \"52\"}}, \"schema\": \"inflight.deployment::1.0\"}\n";

    /// The records are read through the run's file system, never the disk: a
    /// record only a dry run's in-memory scratch holds (#4513's fold writes
    /// there) is found, and its binding read, while the disk holds none.
    #[test]
    fn a_record_only_the_runs_file_system_holds_is_read() {
        use opentide_workspace::WriteFs;
        let dir = tempfile::tempdir().unwrap_or_else(|error| panic!("{error}"));
        let root = dir.path();
        let uuid = "00000000-0000-4000-8003-000000000001";
        let scratch =
            opentide_workspace::Scratch::new(std::sync::Arc::new(opentide_workspace::OsFs));
        scratch
            .write_durable(
                &record_dir(root).join(format!("{uuid}.json")),
                RECORD.as_bytes(),
            )
            .unwrap_or_else(|error| panic!("{error}"));
        let change = Some((Forge::GitHub, 41));
        let found = recorded_orphans(&scratch, root, &HashSet::new(), change);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].uuid, uuid);
        let Some(Ok(record)) = &found[0].record else {
            panic!("the record did not read: {:?}", found[0].record)
        };
        assert_eq!(record.get("sentinel_one", "lab"), Some("52"));
        assert!(matches!(
            record_of(&scratch, root, uuid, true),
            Some(Ok(record)) if record.get("sentinel_one", "lab") == Some("52")
        ));
        assert!(
            recorded_orphans(&opentide_workspace::OsFs, root, &HashSet::new(), change).is_empty()
        );
        assert!(
            matches!(record_of(&opentide_workspace::OsFs, root, uuid, true), Some(Ok(record)) if record.platforms.is_empty())
        );
    }

    fn orphan(name: &str, description: &str) -> Orphan {
        Orphan {
            uuid: "00000000-0000-4000-8003-000000000001".into(),
            name: name.into(),
            description: description.into(),
            blocks: None,
            stray: false,
            shard: None,
            record: None,
        }
    }

    fn json(text: &str) -> CJson {
        CJson::parse(text).unwrap_or(CJson::Null)
    }

    #[test]
    fn a_splunk_retirement_names_the_saved_search_and_marks_the_rule() {
        let block = json(r#"{"status": "PRODUCTION"}"#);
        let table = opentide_compile::config::Tenant::from_json(&json(
            r#"{"name": "es", "setup": {"enterprise_security": true}}"#,
        ))
        .unwrap();
        let request = stateless_request("splunk", &orphan(" Gone ", "Old."), &block, Some(&table));
        let Request::Delete {
            rule_id,
            body,
            binding,
        } = request
        else {
            panic!("a delete")
        };
        assert_eq!(rule_id, "Gone - Rule");
        assert_eq!(binding, Binding::None);
        assert_eq!(
            String::from_utf8(body).unwrap_or_default(),
            r#"{"description":"Old.\n\nopentide rule 00000000-0000-4000-8003-000000000001"}"#
        );
    }

    #[test]
    fn a_harfanglab_retirement_names_its_kind() {
        let block = json(r#"{"status": "PRODUCTION", "yara": {"rule": "x"}}"#);
        let request = stateless_request("harfanglab", &orphan("Gone", ""), &block, None);
        assert_eq!(
            request,
            Request::Delete {
                rule_id: "00000000-0000-4000-8003-000000000001".into(),
                body: br#"{"kind":"YARA"}"#.to_vec(),
                binding: Binding::None,
            }
        );
    }

    #[test]
    fn carbon_black_says_it_cannot_retire_a_deleted_rule() {
        let block = json(r#"{"status": "PRODUCTION"}"#);
        assert_eq!(
            stateless_request("carbon_black_cloud", &orphan("Gone", ""), &block, None),
            Request::Unsupported(CARBON_BLACK_UNSUPPORTED.into())
        );
    }

    #[test]
    fn microsoft_defender_retires_the_opentide_rule_id() {
        // #1886: Graph refuses an id that begins with a digit, so the rule
        // was deployed as `opentide-<uuid>`, and is retired by that id.
        let block = json(r#"{"status": "PRODUCTION"}"#);
        assert_eq!(
            stateless_request("microsoft_defender", &orphan("Gone", ""), &block, None),
            Request::Delete {
                rule_id: "opentide-00000000-0000-4000-8003-000000000001".into(),
                body: Vec::new(),
                binding: Binding::None,
            }
        );
    }

    #[test]
    fn sentinel_and_elastic_delete_by_the_rules_uuid() {
        let block = json(r#"{"status": "PRODUCTION"}"#);
        for platform in ["sentinel", "elastic"] {
            assert_eq!(
                stateless_request(platform, &orphan("Gone", ""), &block, None),
                Request::Delete {
                    rule_id: "00000000-0000-4000-8003-000000000001".into(),
                    body: Vec::new(),
                    binding: Binding::None,
                }
            );
        }
    }
}
