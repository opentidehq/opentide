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
//! its file is called there, routed as a `RELEASE` run routes it.

use std::collections::{HashMap, HashSet};

use opentide_compile::Rule;
use opentide_compile::config::Tenant as TenantTable;
use opentide_compile::derived::derived_address;
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::Operation;
use opentide_connectors::deploy::driver::StateEffect;
use opentide_connectors::deploy::outcome::RuleOutcome;
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::fs::OsFs;
use opentide_workspace::state::inflight::DeploymentRecord;
use opentide_workspace::state::{inflight_deleted, inflight_derived, stores_ids};

use super::Sender;

/// The addresses production deploys on each tenant, by (platform, tenant):
/// read from the target branch's tip once per run, on the first `RELEASE`
/// tenant that needs it, and shared by every tenant's sender; why the tip
/// could not be read, otherwise.
pub(super) type Tip = std::sync::OnceLock<Result<Deployed, String>>;

/// (platform, tenant) to the derived addresses production deploys there.
pub(super) type Deployed = HashMap<(String, String), HashSet<String>>;

/// The platforms whose address a deploy derives.
const DERIVED: [&str; 6] = [
    "sentinel",
    "microsoft_defender",
    "splunk",
    "harfanglab",
    "carbon_black_cloud",
    "elastic",
];

impl Sender<'_, '_> {
    /// What the run writes of *rule*'s derived address on *tenant* of
    /// *platform* once *outcome* is known: in a pull or merge request run, on
    /// a platform that keeps no id, a deploy the tenant took binds the address
    /// in the record (a different address it held moves to `duplicates`,
    /// [`inflight_derived`]), and a delete removes the binding when it is that
    /// address. On a tenant that accepts `RELEASE` (*release_tenant*), only
    /// an address production does not deploy there
    /// ([`production_deploys`](Self::production_deploys)) is bound. `None`
    /// for anything else: a rule the tenant did not take, a run that does not
    /// record.
    pub(super) fn derived_effect(
        &self,
        (platform, tenant, release_tenant): (&str, &str, bool),
        rule: &Rule,
        outcome: &RuleOutcome,
    ) -> Option<StateEffect> {
        if stores_ids(platform) {
            return None;
        }
        let RuleOutcome::Done { done, .. } = outcome else {
            return None;
        };
        let change = self.inflight_change(rule)?;
        let table = self.tenant_table(platform, tenant)?;
        let address = self.address_of(platform, rule, table)?;
        let root = self.workspace.root();
        let uuid = rule.uuid.as_str();
        if done.operation == Operation::Delete {
            // A deletion in this run (Carbon Black Cloud's report that leaves
            // deployment off, on a PREVIEW tenant) removes the copy the record
            // bound: the binding goes with it. One the record does not bind
            // at this address is not this run's to forget.
            let held = DeploymentRecord::load(&OsFs, root, uuid)
                .ok()
                .and_then(|record| record.get(platform, tenant).map(str::to_owned));
            if held.as_deref() != Some(address.as_str()) {
                return None;
            }
            return Some(
                match inflight_deleted(&OsFs, root, uuid, platform, tenant) {
                    Ok(()) => StateEffect::Forgotten,
                    Err(error) => StateEffect::Refused(error),
                },
            );
        }
        if release_tenant && self.production_deploys(platform, table, &address) {
            return None;
        }
        Some(
            match inflight_derived(&OsFs, root, uuid, platform, tenant, &address, &change) {
                Ok(stored) => StateEffect::Recorded(stored),
                Err(error) => StateEffect::Refused(error),
            },
        )
    }

    /// *tenant*'s table in *platform*'s configuration.
    fn tenant_table(&self, platform: &str, tenant: &str) -> Option<&TenantTable> {
        opentide_compile::plan::tenants(self.compile.config, &PlatformKey::new(platform))
            .iter()
            .find(|table| table.name == tenant)
    }

    /// The address *rule* has on the tenant of *table*, as the deploy sends
    /// it ([`address_of`]).
    fn address_of(&self, platform: &str, rule: &Rule, table: &TenantTable) -> Option<String> {
        address_of(self.compile, platform, rule, table)
    }

    /// Whether production deploys *address* to the tenant of *table*: some
    /// rule at the tip of the target branch, under whatever file name, has a
    /// *platform* block whose status a `RELEASE` run deploys to the tenant,
    /// at that address ([`Tip`]). When the tip cannot be read (no target
    /// branch, a branch not fetched, a workspace outside its repository),
    /// production is taken not to deploy it and the run logs why once
    /// (`derived_address_tip_unread`): the record then holds an address
    /// production may share, which the fold drops and the staging cleanup
    /// leaves alone on a `RELEASE` tenant (deployment-state 1.23).
    fn production_deploys(&self, platform: &str, table: &TenantTable, address: &str) -> bool {
        match self.tip.get_or_init(|| self.read_tip()) {
            Ok(deployed) => deployed
                .get(&(platform.to_owned(), table.name.clone()))
                .is_some_and(|addresses| addresses.contains(address)),
            Err(why) => {
                if self.warn_once("\0target-tip".to_owned()) {
                    tracing::info!(detail = why.as_str(), "derived_address_tip_unread");
                }
                false
            }
        }
    }

    /// What production deploys, from every rule file at the tip of the
    /// target branch: for each derived platform and each of its tenants, the
    /// address of every rule a `RELEASE` run routes there. A file that does
    /// not load as a rule there deploys nothing.
    fn read_tip(&self) -> Result<Deployed, String> {
        let (_, folder) = opentide_compile::dry_run::rules_folder(self.workspace);
        let env = |name: &str| self.cx.env.get(name).map(str::to_owned);
        let files = opentide_compile::git::target_tip_files(self.workspace.root(), &env, &folder)?;
        Ok(production(
            self.compile,
            files
                .iter()
                .filter_map(|(relative, text)| tip_rule(relative, text)),
        ))
    }
}

/// The address *rule* has on the tenant of *table*, as the deploy sends
/// it: its modifiers for the tenant applied.
fn address_of(
    compile: &opentide_compile::Context<'_>,
    platform: &str,
    rule: &Rule,
    table: &TenantTable,
) -> Option<String> {
    let key = PlatformKey::new(platform);
    let modifiers = opentide_compile::modifiers::of_platform(compile.config, &key);
    let sent =
        opentide_compile::modifiers::rule_for_tenant(modifiers, &key, rule, &table.name).ok()?;
    derived_address(platform, &sent, table)
}

/// What production deploys from *rules*: for each derived platform and each
/// of its tenants, the address of every rule a `RELEASE` run routes there
/// (its block's status mapped to a strategy, its tenants as
/// [`opentide_compile::plan::rule_tenants`] reaches them). The target
/// branch's tip in a pull request run; the workspace being deployed in the
/// fold of a push.
pub(super) fn production(
    compile: &opentide_compile::Context<'_>,
    rules: impl IntoIterator<Item = Rule>,
) -> Deployed {
    let mut deployed = Deployed::new();
    for rule in rules {
        for platform in DERIVED {
            let Some(block) = rule.block(platform) else {
                continue;
            };
            let status = opentide_compile::deploy::status(block).unwrap_or_default();
            let Ok(strategy) = compile.statuses.strategy(&status) else {
                continue;
            };
            let tables =
                opentide_compile::plan::tenants(compile.config, &PlatformKey::new(platform));
            let tenants: Vec<_> = tables
                .iter()
                .map(opentide_compile::plan::Tenant::from_config)
                .collect();
            let reached = opentide_compile::plan::rule_tenants(
                &tenants,
                block,
                strategy,
                &[StatusStrategy::Release],
                false,
            );
            for tenant in reached {
                let Some(table) = tables.iter().find(|table| table.name == tenant.name) else {
                    continue;
                };
                if let Some(address) = address_of(compile, platform, &rule, table) {
                    deployed
                        .entry((platform.to_owned(), table.name.clone()))
                        .or_default()
                        .insert(address);
                }
            }
        }
    }
    deployed
}

/// [`production`] from the rules of *workspace*: what a push's `RELEASE`
/// run deploys, for the fold.
pub(super) fn workspace_production(
    compile: &opentide_compile::Context<'_>,
    workspace: &opentide_workspace::Workspace,
) -> Deployed {
    production(
        compile,
        workspace.index().rules().filter_map(|object| {
            let root = object.root()?;
            Some(Rule::new(
                root,
                Some(object.path.to_string_lossy().into_owned()),
            ))
        }),
    )
}

/// The rule *text* holds, the file *relative* at the tip: `None` for a file
/// that is not YAML or does not load as a rule.
fn tip_rule(relative: &str, text: &str) -> Option<Rule> {
    let yaml = std::path::Path::new(relative)
        .extension()
        .and_then(|extension| extension.to_str())
        .is_some_and(|extension| matches!(extension, "yaml" | "yml"));
    if !yaml {
        return None;
    }
    let document = opentide_schema::node::load(text.trim_start_matches('\u{feff}')).ok()?;
    let root = document.root_node()?;
    Some(Rule::new(root, Some(relative.to_owned())))
}
