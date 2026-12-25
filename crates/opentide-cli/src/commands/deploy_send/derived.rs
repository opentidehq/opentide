//! Verus: out of scope (rule 4): which file a deploy's outcome is written to, over file I/O and git.
//!
//! The derived addresses a pull or merge request run records (deployment-state
//! 1.23, "Inflight id record"): on the six platforms that keep no id, the
//! address a deploy gives a rule goes to the rule's inflight id record, so
//! that the staging cleanup can delete a closed change's copy. On a tenant
//! that accepts `RELEASE` it goes there only when production does not deploy
//! that address to the tenant, as the tip of the target branch says: an
//! address production owns is never the cleanup's to delete. What production
//! deploys is read once per run ([`Tip`]): every rule at the tip, whatever
//! its file is called there, routed as a `RELEASE` run routes it, under the
//! pull request's configuration and under the tip's (deployment-state 1.26).
//! A tip that cannot be read records nothing on such a tenant: a leaked
//! staging copy can be removed, a deleted production rule cannot.

use opentide_workspace::discover::FolderProblem;
use std::collections::{HashMap, HashSet};
use std::path::Component;
use std::sync::OnceLock;

use opentide_compile::Rule;
use opentide_compile::config::Tenant as TenantTable;
use opentide_compile::delete_facts::{Address, Asked};
use opentide_compile::derived::derived_address;
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::Operation;
use opentide_connectors::deploy::driver::StateEffect;
use opentide_connectors::deploy::outcome::RuleOutcome;
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_workspace::Workspace;
use opentide_workspace::fs::OsFs;
use opentide_workspace::state::delete::{Clearance, Reason};
use opentide_workspace::state::inflight::DeploymentRecord;
use opentide_workspace::state::{
    inflight_deleted, inflight_derived, inflight_superseded, stores_ids,
};

use super::Sender;
use crate::env::Env;

/// What production deploys from: the target branch's tip, or on a push the
/// pushed commit ([`opentide_compile::git::target_tip_files`]). Read once per
/// run, when first asked, and shared by every tenant's sender.
#[derive(Default)]
pub(crate) struct Tip {
    /// The rules and the configuration there, or why they could not be read.
    files: OnceLock<Result<TipFiles, String>>,
    /// The addresses production deploys on each tenant, by (platform,
    /// tenant), or why they cannot be told.
    deployed: OnceLock<Result<Deployed, String>>,
}

/// What the tip holds.
struct TipFiles {
    /// The rules of its rules folder.
    rules: Vec<Rule>,
    /// Each YAML file there that does not load as a rule, relative to the
    /// workspace, and its text in lower case.
    unread: Vec<(String, String)>,
    /// The tip's configuration.
    owned: opentide_compile::Owned,
}

impl TipFiles {
    /// # Errors
    ///
    /// A file that names the rule *uuid* does not load: what production
    /// deploys of the rule is not known.
    fn unread_naming(&self, uuid: &str) -> Result<(), String> {
        let id = uuid.to_ascii_lowercase();
        match self.unread.iter().find(|(_, text)| text.contains(&id)) {
            Some((relative, _)) => Err(format!("{relative} does not load")),
            None => Ok(()),
        }
    }
}

impl Tip {
    /// The files of the tip of *workspace*, in the run *env* describes. The
    /// rules are read from the folder the tip's own configuration names: the
    /// change may have moved it.
    ///
    /// # Errors
    ///
    /// Why they cannot be read. A rules folder that the tip does not have
    /// holds no rule, so production deploys none; one outside the workspace is
    /// not read, which says nothing of what production deploys.
    fn files(&self, workspace: &Workspace, env: &Env) -> Result<&TipFiles, String> {
        let read = || {
            let env = |name: &str| env.get(name).map(str::to_owned);
            let root = workspace.root();
            let files = |folder: &str| opentide_compile::git::target_tip_files(root, &env, folder);
            let (owned, folder) = tip_owned(workspace, &files(CONFIGURATIONS)?)?;
            let held = files(&folder)?;
            let inside = std::path::Path::new(&folder)
                .components()
                .all(|part| matches!(part, Component::Normal(_) | Component::CurDir));
            if held.is_empty() && !inside {
                return Err(format!(
                    "the tip's rules folder {folder} is outside the workspace"
                ));
            }
            let (mut rules, mut unread) = (Vec::new(), Vec::new());
            for (relative, text) in held {
                match tip_rule(&relative, &text) {
                    Some(rule) => rules.push(rule),
                    None if is_yaml(&relative) => {
                        unread.push((relative, text.to_ascii_lowercase()));
                    }
                    None => {}
                }
            }
            Ok(TipFiles {
                rules,
                unread,
                owned,
            })
        };
        self.files.get_or_init(read).as_ref().map_err(Clone::clone)
    }

    /// The first of *tenants* of *platform* a `RELEASE` run routes the tip's
    /// rule *uuid* to, under its status or the one `[promotion]` moves it to,
    /// by the change's configuration (*compile*) or the tip's: what
    /// [`Settings::deployed_on`](opentide_compile::state_plan::Settings::deployed_on)
    /// asks.
    ///
    /// # Errors
    ///
    /// The tip cannot tell: it does not read, a file there that names the rule
    /// does not load, or its status maps to no strategy.
    pub(super) fn deployed_on(
        &self,
        (workspace, env): (&Workspace, &Env),
        compile: &opentide_compile::Context<'_>,
        (uuid, platform, tenants): (&str, &str, &[String]),
    ) -> Result<Option<String>, String> {
        let tip = self.files(workspace, env)?;
        tip.unread_naming(uuid)?;
        let tip_cx = tip.owned.context(compile.index);
        let release = [StatusStrategy::Release];
        for name in tenants {
            let at = (platform, name.as_str());
            for compile in [compile, &tip_cx] {
                if super::routes::routed(compile, &tip.rules, uuid, at, &release, &|_| Ok(true))? {
                    return Ok(Some(name.clone()));
                }
            }
        }
        Ok(None)
    }
}

/// (platform, tenant) to the derived addresses production deploys there.
pub(crate) type Deployed = HashMap<(String, String), HashSet<String>>;

/// Whether a deploy derives the address of a rule on `platform`, instead of
/// keeping the id the vendor gave it.
pub(super) const fn derives(platform: PlatformId) -> bool {
    match platform {
        PlatformId::Sentinel
        | PlatformId::MicrosoftDefender
        | PlatformId::Splunk
        // A Sigma rule's; a YARA file has a vendor id.
        | PlatformId::Harfanglab
        | PlatformId::CarbonBlackCloud
        | PlatformId::Elastic => true,
        PlatformId::SentinelOne
        | PlatformId::Crowdstrike
        | PlatformId::Sysdig
        | PlatformId::Bitdefender
        | PlatformId::Graylog
        | PlatformId::Exabeam
        | PlatformId::GoogleSecops
        | PlatformId::Datadog
        | PlatformId::Rapid7 => false,
    }
}

impl Sender<'_, '_> {
    /// What the run writes of *rule*'s derived address on *tenant* of
    /// *platform* once *outcome* is known: in a pull or merge request run, on
    /// a platform that keeps no id, a deploy the tenant took binds the address
    /// in the record (a different address it held moves to `duplicates`,
    /// [`inflight_derived`]), and a delete removes the binding when it is that
    /// address. On a tenant that accepts `RELEASE` (*release_tenant*), only
    /// an address production does not deploy there
    /// ([`production_deploys`](Self::production_deploys)) is bound; a rule
    /// now at an address production deploys lets go of the record's binding,
    /// which goes to `duplicates` when production does not deploy it
    /// ([`inflight_superseded`]: a rename back). A rule that failed after
    /// the tenant took it counts as taken. `None` for anything else: a rule
    /// the tenant did not take, a run that does not record.
    pub(super) fn derived_effect(
        &self,
        (platform, tenant, release_tenant): (&str, &str, bool),
        rule: &Rule,
        outcome: &RuleOutcome,
    ) -> Option<StateEffect> {
        // HarfangLab keeps a YARA file's id alone: a Sigma rule's address is its uuid.
        if stores_ids(platform)
            && !opentide_compile::plan::keeps_no_id(platform, rule.block(platform))
        {
            return None;
        }
        let done = match outcome {
            // Production's report kept and nothing written: nothing is this
            // change's to record.
            RuleOutcome::Done { done, .. }
                if (done.events.iter())
                    .any(|event| event.name == opentide_connectors::sysdig::RULE_KEPT) =>
            {
                return None;
            }
            RuleOutcome::Done { done, .. } => done,
            // A rule that failed once it was on the tenant (a Splunk rename
            // whose earlier search was not deleted, #4646) is there to
            // record all the same.
            RuleOutcome::Refused { error, .. }
            | RuleOutcome::RuleFailed { error, .. }
            | RuleOutcome::TenantFailed { error, .. }
            | RuleOutcome::Interrupted { error, .. } => {
                error.partial.as_deref().filter(|partial| {
                    partial.operation != Operation::Delete && partial.remote_id.is_some()
                })?
            }
            RuleOutcome::Absent(_) => return None,
        };
        let change = self.inflight_change(rule)?;
        let table = self.tenant_table(platform, tenant)?;
        let address = self.address_of(platform, rule, table)?;
        let root = self.workspace.root();
        let uuid = rule.uuid.as_str();
        let held = DeploymentRecord::load(&OsFs, root, uuid)
            .ok()
            .and_then(|record| record.get(platform, tenant).map(str::to_owned));
        let forget = || match inflight_deleted(&OsFs, root, uuid, platform, tenant) {
            Ok(()) => StateEffect::Forgotten,
            Err(error) => StateEffect::Refused(error),
        };
        if done.operation == Operation::Delete {
            // A deletion in this run (Carbon Black Cloud's report that leaves
            // deployment off, on a PREVIEW tenant) removes the copy the record
            // bound: the binding goes with it. One the record does not bind
            // at this address is not this run's to forget.
            return (held.as_deref() == Some(address.as_str())).then(forget);
        }
        if release_tenant {
            // An address production now deploys there is production's: the
            // record lets go of it, with its changes (deployment-state
            // 1.26). An unread tip keeps what the record holds, and records
            // nothing new.
            let now_production = held.as_deref().is_some_and(|held| {
                self.production_deploys(platform, table, (uuid, held)) == Some(true)
            });
            let production = self.production_deploys(platform, table, (uuid, &address));
            if production != Some(false) {
                if now_production {
                    return Some(forget());
                }
                // Renamed back to an address production deploys: the one
                // the record held is this change's staging copy, which moves
                // to `duplicates` for the cleanup (splunk-1.0 1.10).
                let staged = held.as_deref().is_some_and(|held| {
                    self.production_deploys(platform, table, (uuid, held)) == Some(false)
                });
                return (production == Some(true) && staged).then(|| {
                    match inflight_superseded(&OsFs, root, uuid, platform, tenant) {
                        Ok(_) => StateEffect::Forgotten,
                        Err(error) => StateEffect::Refused(error),
                    }
                });
            }
            if now_production && let StateEffect::Refused(error) = forget() {
                return Some(StateEffect::Refused(error));
            }
        }
        Some(
            match inflight_derived(&OsFs, root, uuid, platform, tenant, &address, &change) {
                Ok(stored) => StateEffect::Recorded(stored),
                Err(error) => StateEffect::Refused(error),
            },
        )
    }

    /// deployment 1.20, "In a run that cannot persist state": a status-driven
    /// delete of *rule*'s derived address *address* on the tenant of *batch*
    /// is never sent when the tenant accepts `RELEASE` and the run cannot
    /// persist state, because the default branch may deploy that address
    /// there. The rule is reported skipped with the warning
    /// [`SHARD_KEPT`](opentide_compile::state_plan::SHARD_KEPT), and `true`
    /// returned; `false` when the delete may go.
    pub(super) fn derived_delete_kept(
        &mut self,
        platform: &str,
        batch: &super::Batch,
        rule: &Rule,
        address: &str,
        log: &mut super::DeployLog<'_>,
    ) -> bool {
        let tenant = batch.tenant.name.as_str();
        let release_tenant = opentide_compile::plan::Tenant::from_config(&batch.table)
            .strategies
            .contains(&StatusStrategy::Release);
        let Some(kept) = self.with_planning(|planning| {
            planning.address_kept(&rule.uuid, platform, tenant, address, release_tenant)
        }) else {
            return false;
        };
        self.report_failure(&kept, &rule.uuid, platform, tenant);
        log.skipped(platform, tenant, &rule.uuid, &rule.name, &kept.message);
        true
    }

    /// *tenant*'s table in *platform*'s configuration.
    pub(super) fn tenant_table(&self, platform: &str, tenant: &str) -> Option<&TenantTable> {
        opentide_compile::plan::tenants(self.compile.config, &PlatformKey::new(platform))
            .iter()
            .find(|table| table.name == tenant)
    }

    /// The address *rule* has on the tenant of *table*, as the deploy sends
    /// it ([`address_of`]).
    fn address_of(&self, platform: &str, rule: &Rule, table: &TenantTable) -> Option<String> {
        address_of(self.compile, platform, rule, table)
            .ok()
            .flatten()
    }

    /// Whether production deploys *address*, one of the rule *uuid*'s, to the
    /// tenant of *table*: some
    /// rule at the tip of the target branch, under whatever file name, has a
    /// *platform* block whose status a `RELEASE` run deploys to the tenant,
    /// at that address, under the pull request's configuration or the tip's
    /// ([`Tip`]). `None` when the tip cannot be read (no target branch, a
    /// branch not fetched, a workspace outside its repository, a tip
    /// configuration that does not resolve, a tip rule that cannot be
    /// routed, a file there that names the rule and does not load): the run then records no derived address on a `RELEASE`
    /// tenant, and warns why once (`derived_address_tip_unread`,
    /// deployment-state 1.26).
    pub(super) fn production_deploys(
        &self,
        platform: &str,
        table: &TenantTable,
        (uuid, address): (&str, &str),
    ) -> Option<bool> {
        let deployed = self.tip.deployed.get_or_init(|| self.read_tip());
        let deployed = deployed.as_ref().map_err(Clone::clone);
        match deployed.and_then(|deployed| {
            let files = self.tip.files(self.workspace, self.cx.env)?;
            files.unread_naming(uuid).map(|()| deployed)
        }) {
            Ok(deployed) => Some(
                deployed
                    .get(&(platform.to_owned(), table.name.clone()))
                    .is_some_and(|addresses| addresses.contains(address)),
            ),
            Err(why) => {
                if self.warn_once("\0target-tip".to_owned()) {
                    tracing::warn!(detail = why.as_str(), "derived_address_tip_unread");
                }
                None
            }
        }
    }

    /// Whether production is known not to deploy *address*, one of the rule
    /// *uuid*'s, to *tenant* of
    /// *platform*: the tip of the target branch reads, and no rule there
    /// deploys it, nor through another tenant of the backend. *written*, the
    /// address the run writes now, is read first so that an unread tip says
    /// no.
    pub(super) fn not_productions(
        &self,
        platform: &str,
        tenant: &str,
        (uuid, written, address): (&str, &str, &str),
    ) -> bool {
        self.tenant_table(platform, tenant).is_some_and(|table| {
            self.production_deploys(platform, table, (uuid, written)).is_some()
                && self.production_deploys(platform, table, (uuid, address)) == Some(false)
        })
            // Nor one production deploys through another tenant of the
            // backend.
            && super::release_peers(self.compile.config, platform, tenant, self.cx.env)
                .iter()
                .all(|peer| {
                    self.tenant_table(platform, &peer.tenant)
                        .is_some_and(|table| {
                            self.production_deploys(platform, table, (uuid, address)) == Some(false)
                        })
                })
    }

    /// The addresses production deploys on *tenant* of *platform* that a delete
    /// for the rule *uuid* could name: any rule's, for the delete facts
    /// ([`Address::Derived`](opentide_compile::delete_facts::Address::Derived)).
    /// Every platform but Splunk derives them from the rule's uuid alone, so
    /// only this rule's are its concern there.
    ///
    /// # Errors
    ///
    /// Why the tip cannot tell: it does not read, or a file there that names
    /// the rule does not load.
    fn production_addresses(
        &self,
        uuid: &str,
        (platform, tenant): (&str, &str),
    ) -> Result<Vec<String>, String> {
        let deployed = self.tip.deployed.get_or_init(|| self.read_tip());
        let deployed = deployed.as_ref().map_err(Clone::clone)?;
        self.tip
            .files(self.workspace, self.cx.env)?
            .unread_naming(uuid)?;
        let addresses = deployed.get(&(platform.to_owned(), tenant.to_owned()));
        Ok(addresses
            .into_iter()
            .flatten()
            .filter(|address| platform == "splunk" || address.contains(uuid))
            .cloned()
            .collect())
    }

    /// What this run knows of the rule *uuid* on the tenant of *at* (its
    /// platform, its name, whether it accepts `RELEASE`), for any delete the
    /// request sends, one inside an update included (#4756).
    /// *derived*: opentide derives the rule's address there. *others*: the
    /// ids other rules bind there, `None` when a state file does not read.
    pub(super) fn clearance(
        &self,
        (platform, tenant, release_tenant): (&str, &str, bool),
        (uuid, derived): (&str, bool),
        operation: Operation,
        others: Option<Vec<String>>,
    ) -> Clearance {
        let deployed = |tenant: &str| self.production_addresses(uuid, (platform, tenant));
        self.with_planning(|planning| {
            planning.clearance(
                &OsFs,
                Asked {
                    uuid,
                    platform,
                    tenant,
                    release_tenant,
                    reason: match operation {
                        Operation::Delete | Operation::Disable => Reason::Asked,
                        Operation::Create | Operation::Update => Reason::Replaced,
                    },
                    address: if derived {
                        Address::Derived(&deployed)
                    } else {
                        Address::Given
                    },
                    others,
                },
            )
        })
    }

    /// What production deploys, from every rule file at the tip of the
    /// target branch: for each derived platform and each of its tenants, the
    /// address of every rule a `RELEASE` run routes there, under the pull
    /// request's configuration and under the tip's `.opentide/configurations`
    /// (the union). A file that does not load as a rule there adds none:
    /// [`production_deploys`](Self::production_deploys) answers for it.
    fn read_tip(&self) -> Result<Deployed, String> {
        let tip = self.tip.files(self.workspace, self.cx.env)?;
        let release = [StatusStrategy::Release];
        let mut deployed = production(self.compile, &tip.rules, &release)?;
        let tip_cx = tip.owned.context(self.compile.index);
        for (key, addresses) in production(&tip_cx, &tip.rules, &release)? {
            deployed.entry(key).or_default().extend(addresses);
        }
        Ok(deployed)
    }
}

/// The configuration folder, relative to the workspace.
const CONFIGURATIONS: &str = ".opentide/configurations";

/// The compile context's owner under the tip's configuration: *files*, the
/// tip's `.opentide/configurations` (relative to the workspace), resolved as
/// the workspace's own folder (no parent instance: the tip has none to
/// offer), and the rules folder it names, relative to the workspace.
///
/// # Errors
///
/// The tip's configuration does not resolve, in its own words, or names no
/// rules folder in the workspace.
fn tip_owned(
    workspace: &Workspace,
    files: &[(String, String)],
) -> Result<(opentide_compile::Owned, String), String> {
    let fs = opentide_workspace::fs::MemoryFs::new();
    let root = workspace.root();
    for (relative, text) in files {
        fs.write(root.join(relative), text.as_bytes());
    }
    let tip = opentide_workspace::config::load(&fs, workspace.roots())
        .map_err(|error| format!("the tip's configuration: {error}"))?;
    let folder = (tip.folder("rule"))
        .and_then(|folder| folder.strip_prefix(root).ok())
        .map(opentide_workspace::index::posix)
        .ok_or("the tip's configuration names no rules folder in the workspace")?;
    opentide_compile::Owned::new(
        &opentide_schema::vocab::Vocabularies::bundled(),
        &tip.resolved,
    )
    .map(|owned| (owned, folder))
    .map_err(|error| format!("the tip's configuration: {error}"))
}

/// The address *rule* has on the tenant of *table*, as the deploy sends
/// it: its modifiers for the tenant applied. `None` when it has none there.
///
/// # Errors
///
/// A modifier that does not apply to the rule, in its words.
pub(super) fn address_of(
    compile: &opentide_compile::Context<'_>,
    platform: &str,
    rule: &Rule,
    table: &TenantTable,
) -> Result<Option<String>, String> {
    let key = PlatformKey::new(platform);
    let modifiers = opentide_compile::modifiers::of_platform(compile.config, &key);
    let sent = opentide_compile::modifiers::rule_for_tenant(modifiers, &key, rule, &table.name)
        .map_err(|error| error.to_string())?;
    Ok(derived_address(platform, &sent, table))
}

/// What production deploys from *rules*: for each derived platform and each
/// of its tenants, the address of every rule a run of *strategies* routes
/// there (its block's status, and the one `[promotion]` moves it to, mapped
/// to a strategy that does not delete it, its tenants as
/// [`opentide_compile::plan::rule_tenants`] reaches them). The target
/// branch's tip in a pull request run (`RELEASE`); the workspace being
/// deployed in the fold of a push (the push's strategies).
///
/// # Errors
///
/// A rule that cannot be routed: a status that maps to no strategy, or a
/// modifier that does not apply to it. The caller cannot say what
/// production deploys, so it fails closed.
pub(crate) fn production<'r>(
    compile: &opentide_compile::Context<'_>,
    rules: impl IntoIterator<Item = &'r Rule>,
    strategies: &[StatusStrategy],
) -> Result<Deployed, String> {
    let mut deployed = Deployed::new();
    for rule in rules {
        let name = rule.file.as_deref().unwrap_or(rule.uuid.as_str());
        for platform in PlatformId::ALL.into_iter().filter(|id| derives(*id)) {
            let platform = platform.as_str();
            let Some(block) = rule.block(platform) else {
                continue;
            };
            let status = opentide_compile::deploy::status(block).unwrap_or_default();
            let statuses =
                super::routes::production_statuses(compile, platform, &status, strategies)
                    .map_err(|why| format!("{name}: {why}"))?;
            let tables =
                opentide_compile::plan::tenants(compile.config, &PlatformKey::new(platform));
            let tenants: Vec<_> = tables
                .iter()
                .map(opentide_compile::plan::Tenant::from_config)
                .collect();
            for (status, strategy) in statuses {
                let reached = opentide_compile::plan::rule_tenants(
                    &tenants, block, strategy, strategies, false,
                );
                let sent = opentide_compile::modifiers::with_status(
                    rule,
                    &PlatformKey::new(platform),
                    &status,
                );
                for tenant in reached {
                    let Some(table) = tables.iter().find(|table| table.name == tenant.name) else {
                        continue;
                    };
                    let address = address_of(compile, platform, &sent, table)
                        .map_err(|why| format!("{name}: {why}"))?;
                    if let Some(address) = address {
                        deployed
                            .entry((platform.to_owned(), table.name.clone()))
                            .or_default()
                            .insert(address);
                    }
                }
            }
        }
    }
    Ok(deployed)
}

/// [`production`] from the rules of *workspace* under *strategies*, the
/// push's: what it deploys, for the fold (deployment-state 1.26).
///
/// # Errors
///
/// As [`production`].
pub(super) fn workspace_production(
    compile: &opentide_compile::Context<'_>,
    workspace: &Workspace,
    strategies: &[StatusStrategy],
) -> Result<Deployed, String> {
    production(compile, &workspace_rules(workspace), strategies)
}

/// Every rule of *workspace*.
pub(super) fn workspace_rules(workspace: &Workspace) -> Vec<Rule> {
    workspace
        .index()
        .rules()
        .filter_map(|object| {
            let root = object.root()?;
            Some(Rule::new(
                root,
                Some(object.path.to_string_lossy().into_owned()),
            ))
        })
        .collect()
}

/// Why the rule *uuid* cannot be told absent from *rules*, *workspace*'s:
/// none has its id, and a rule file that does not read may be its, as may one
/// in a rules folder that does not. A folder that is not there holds none.
pub(super) fn unread_rule(workspace: &Workspace, rules: &[Rule], uuid: &str) -> Option<String> {
    if rules.iter().any(|rule| rule.uuid == uuid) {
        return None;
    }
    let index = workspace.index();
    let mut folders = index.skipped_folders.iter();
    if let Some(folder) =
        folders.find(|folder| folder.family == "rule" && folder.problem != FolderProblem::Missing)
    {
        return Some(format!(
            "the rules folder does not read ({:?})",
            folder.problem
        ));
    }
    let mut errors = index.load_errors.iter();
    let error = errors.find(|error| error.family == "rule")?;
    let file = error.path.file_name().unwrap_or_default().to_string_lossy();
    Some(format!(
        "the rule file {file} does not read: {}",
        error.error
    ))
}

fn is_yaml(relative: &str) -> bool {
    std::path::Path::new(relative)
        .extension()
        .and_then(|extension| extension.to_str())
        .is_some_and(|extension| matches!(extension, "yaml" | "yml"))
}

/// The rule *text* holds, the file *relative* at the tip: `None` for a file
/// that is not YAML or does not load as a rule.
fn tip_rule(relative: &str, text: &str) -> Option<Rule> {
    if !is_yaml(relative) {
        return None;
    }
    let document = opentide_schema::node::load(text.trim_start_matches('\u{feff}')).ok()?;
    let root = document.root_node()?;
    Some(Rule::new(root, Some(relative.to_owned())))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A rule no file has cannot be told absent while a rule file, or the
    /// rules folder, does not read; a folder that is not there holds none.
    #[test]
    fn a_rule_is_absent_only_when_every_rule_reads() {
        const UUID: &str = "00000000-0000-4000-8099-000000000342";
        let said = |files: &[(&str, &str)], uuid: &str| {
            let dir = tempfile::tempdir().unwrap();
            for (path, text) in files {
                let path = dir.path().join(path);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
            }
            let workspace = opentide_workspace::Workspace::open(
                std::sync::Arc::new(opentide_workspace::OsFs),
                opentide_workspace::Options {
                    roots: opentide_workspace::RootOptions {
                        repo: Some(dir.path().into()),
                        cwd: dir.path().into(),
                        ..opentide_workspace::RootOptions::default()
                    },
                },
            )
            .unwrap();
            unread_rule(&workspace, &workspace_rules(&workspace), uuid)
        };
        let config = (".opentide/configurations/deployment.toml", "");
        let rule = format!("name: Read\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n");
        let read = ("objects/rules/a.yaml", rule.as_str());
        let broken = ("objects/rules/b.yaml", "name: [\n");
        let other = "00000000-0000-4000-8099-000000000343";
        assert_eq!(said(&[config, read], other), None);
        assert_eq!(said(&[config], other), None);
        assert_eq!(said(&[config, read, broken], UUID), None);
        let why = said(&[config, read, broken], other).unwrap();
        assert!(why.contains("b.yaml does not read"), "{why}");
        let why = said(&[config, ("objects/rules", "")], other).unwrap();
        assert!(why.contains("the rules folder does not read"), "{why}");
    }
}
