//! Verus: out of scope (rule 4): which file a deploy's outcome is written to, over file I/O.
//!
//! The derived addresses a pull or merge request run records (deployment-state
//! 1.23, "Inflight id record"): on the six platforms that keep no id, the
//! address a deploy gives a rule on a `PREVIEW`-only tenant goes to the rule's
//! inflight id record, so that the staging cleanup can delete a closed
//! change's copy there.

use opentide_compile::derived::derived_address;
use opentide_connectors::connector::Operation;
use opentide_connectors::deploy::driver::StateEffect;
use opentide_connectors::deploy::outcome::RuleOutcome;
use opentide_workspace::fs::OsFs;
use opentide_workspace::state::inflight::DeploymentRecord;
use opentide_workspace::state::shard::ExternalId;
use opentide_workspace::state::{inflight_created, inflight_used, stores_ids};

use super::Sender;

impl Sender<'_, '_> {
    /// What the run writes of *rule*'s derived address on *tenant* of
    /// *platform* once *outcome* is known: in a pull or merge request run, on
    /// a `PREVIEW`-only tenant (*release_tenant* false) of a platform that
    /// keeps no id, a deploy the tenant took binds the address in the record,
    /// or lists the change on it when the record already binds it. `None`
    /// for anything else: a tenant that accepts `RELEASE`, a rule the tenant
    /// did not take, a run that does not record.
    ///
    /// *rule* is the rule as the tenant is sent it, its modifiers applied.
    pub(super) fn derived_effect(
        &self,
        (platform, tenant, release_tenant): (&str, &str, bool),
        rule: &opentide_compile::Rule,
        outcome: &RuleOutcome,
    ) -> Option<StateEffect> {
        if release_tenant || stores_ids(platform) {
            return None;
        }
        let RuleOutcome::Done { done, .. } = outcome else {
            return None;
        };
        let change = self.inflight_change(rule)?;
        let root = self.workspace.root();
        let uuid = rule.uuid.as_str();
        // A `PREVIEW`-only tenant takes no deletion: the staging cleanup
        // removes what the record binds there.
        if done.operation == Operation::Delete {
            return None;
        }
        let table = opentide_compile::plan::tenants(
            self.compile.config,
            &opentide_schema::platforms::PlatformKey::new(platform),
        )
        .iter()
        .find(|table| table.name == tenant)?;
        let address = derived_address(platform, rule, table)?;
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
}
