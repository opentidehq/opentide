//! Verus: out of scope (rule 4): which file a deploy's outcome is written to, over file I/O and git.
//!
//! The derived addresses a pull or merge request run records (deployment-state
//! 1.23, "Inflight id record"): on the six platforms that keep no id, the
//! address a deploy gives a rule goes to the rule's inflight id record, so
//! that the staging cleanup can delete a closed change's copy. On a tenant
//! that accepts `RELEASE` it goes there only when production does not deploy
//! that address to the tenant, as the tip of the target branch says: an
//! address production owns is never the cleanup's to delete.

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
use opentide_workspace::state::shard::ExternalId;
use opentide_workspace::state::{inflight_created, inflight_used, stores_ids};

use super::Sender;

impl Sender<'_, '_> {
    /// What the run writes of *rule*'s derived address on *tenant* of
    /// *platform* once *outcome* is known: in a pull or merge request run, on
    /// a platform that keeps no id, a deploy the tenant took binds the address
    /// in the record, or lists the change on it when the record already binds
    /// it. On a tenant that accepts `RELEASE` (*release_tenant*), only when
    /// production does not deploy the address there
    /// ([`production_deploys`](Self::production_deploys)). `None` for
    /// anything else: a rule the tenant did not take, a delete, a run that
    /// does not record.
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
        // A `PREVIEW`-only tenant takes no deletion, and a delete on a
        // `RELEASE` tenant is production's.
        if done.operation == Operation::Delete {
            return None;
        }
        let change = self.inflight_change(rule)?;
        let table = self.tenant_table(platform, tenant)?;
        let address = self.address_of(platform, rule, table)?;
        if release_tenant && self.production_deploys(platform, rule, table, &address) {
            return None;
        }
        let root = self.workspace.root();
        let uuid = rule.uuid.as_str();
        // A record that does not read is the write's refusal below.
        let held = DeploymentRecord::load(&OsFs, root, uuid)
            .ok()
            .and_then(|record| record.get(platform, tenant).map(str::to_owned));
        if held.as_deref() == Some(address.as_str()) {
            return inflight_used(&OsFs, root, uuid, platform, tenant, &change)
                .err()
                .map(StateEffect::Refused);
        }
        Some(
            match inflight_created(
                &OsFs,
                root,
                uuid,
                platform,
                tenant,
                &ExternalId::Text(address),
                &change,
            ) {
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
    /// it: its modifiers for the tenant applied.
    fn address_of(&self, platform: &str, rule: &Rule, table: &TenantTable) -> Option<String> {
        let key = PlatformKey::new(platform);
        let modifiers = opentide_compile::modifiers::of_platform(self.compile.config, &key);
        let sent = opentide_compile::modifiers::rule_for_tenant(modifiers, &key, rule, &table.name)
            .ok()?;
        derived_address(platform, &sent, table)
    }

    /// Whether production deploys *address* to the tenant of *table*: the
    /// rule's file at the tip of the target branch has a *platform* block
    /// whose status a `RELEASE` run deploys to the tenant, at that same
    /// address. A rule absent there is new, so production deploys nothing.
    /// When the tip cannot be read (no target branch, a branch not fetched,
    /// a file that does not load), production is taken not to deploy it and
    /// the run logs why once: the record then holds an address production
    /// may share, which the fold drops and the staging cleanup leaves alone on
    /// a `RELEASE` tenant (deployment-state 1.23).
    fn production_deploys(
        &self,
        platform: &str,
        rule: &Rule,
        table: &TenantTable,
        address: &str,
    ) -> bool {
        match self.tip_rule(rule) {
            Ok(Some(tip)) => {
                let Some(block) = tip.block(platform) else {
                    return false;
                };
                let status = opentide_compile::deploy::status(block).unwrap_or_default();
                let Ok(strategy) = self.compile.statuses.strategy(&status) else {
                    return false;
                };
                let tenants = [opentide_compile::plan::Tenant::from_config(table)];
                let reached = opentide_compile::plan::rule_tenants(
                    &tenants,
                    block,
                    strategy,
                    &[StatusStrategy::Release],
                    false,
                );
                !reached.is_empty()
                    && self.address_of(platform, &tip, table).as_deref() == Some(address)
            }
            Ok(None) => false,
            Err(why) => {
                if self.warn_once("\0target-tip".to_owned()) {
                    tracing::info!(detail = why.as_str(), "derived_address_tip_unread");
                }
                false
            }
        }
    }

    /// *rule*'s file as the tip of the target branch holds it: `None` when
    /// the tip has no such file; why it cannot be read, otherwise.
    fn tip_rule(&self, rule: &Rule) -> Result<Option<Rule>, String> {
        let file = rule
            .file
            .as_deref()
            .ok_or_else(|| format!("rule {} was read from no file", rule.uuid))?;
        let root = self.workspace.root();
        let path = std::path::Path::new(file);
        let relative = path
            .strip_prefix(root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        let env = |name: &str| self.cx.env.get(name).map(str::to_owned);
        let Some(text) = opentide_compile::git::target_tip_text(root, &env, &relative)? else {
            return Ok(None);
        };
        let document = opentide_schema::node::load(text.trim_start_matches('\u{feff}'))
            .map_err(|_| format!("{relative} does not load at the target branch's tip"))?;
        let root_node = document
            .root_node()
            .ok_or_else(|| format!("{relative} is empty at the target branch's tip"))?;
        Ok(Some(Rule::new(root_node, Some(relative))))
    }
}
