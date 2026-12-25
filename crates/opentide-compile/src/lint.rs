//! Where a rule deploys, for the `tenants` conditions of `lint.toml`: the
//! routing of a deploy, given to `opentide-workspace`'s lint, which every host
//! runs with it (`opentide lint`, the language server).
//!
//! Verus: pending #5360

use std::sync::OnceLock;

use opentide_core::json::Json;
use opentide_schema::configuration::resolve::Resolved;
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_schema::tree::Node;
use opentide_workspace::lint::TenantReach;

use crate::config::Config;
use crate::plan::{Tenant, rule_tenants, tenants};
use crate::strategy::{DEPLOYABLE, StatusStrategy, Statuses};

/// The routing of the configuration `resolved`, read when a block is first
/// asked about: a `lint.toml` without `[[overrides]]` asks about none.
pub struct Routes<'a> {
    resolved: &'a Resolved,
    read: OnceLock<(Config, Statuses)>,
}

impl<'a> Routes<'a> {
    /// The routing of `resolved`.
    #[must_use]
    pub fn new(resolved: &'a Resolved) -> Self {
        Self {
            resolved,
            read: OnceLock::new(),
        }
    }
}

impl Routes<'_> {
    /// The configuration, and its statuses. One that cannot be read, which
    /// `validate` reports, has no tenant.
    // unproved(library): the configuration's reader
    fn read(&self) -> &(Config, Statuses) {
        self.read.get_or_init(|| {
            (
                Config::lenient(self.resolved).unwrap_or_default(),
                Statuses::from_resolved(self.resolved),
            )
        })
    }
}

impl Routes<'_> {
    /// What a deploy does with a block of this status; `None` for a block
    /// without one, or with one the configuration does not map.
    // unproved(library): the status is looked up in the configuration
    fn strategy(&self, block: Node<'_>) -> Option<StatusStrategy> {
        let status = crate::deploy::node_status(block.get("status"))?;
        self.read().1.strategy(&status).ok()
    }
}

impl TenantReach for Routes<'_> {
    // unproved(no-decision): whether the configured list is empty
    fn has_tenants(&self, platform: &str) -> bool {
        PlatformId::parse(platform).is_some_and(|platform| {
            !tenants(&self.read().0, &PlatformKey::from(platform)).is_empty()
        })
    }

    // A status that maps to nothing is `validate`'s to report.
    // unproved(pending #5382)
    fn runs(&self, block: Node<'_>) -> bool {
        self.strategy(block).is_none_or(|strategy| {
            matches!(
                strategy,
                StatusStrategy::Preview | StatusStrategy::Release | StatusStrategy::Universal
            )
        })
    }

    /// The tenants the block reaches in a run of its own status's strategy. A
    /// configuration that cannot be read, which `validate` reports, has none.
    // unproved(pending #5360)
    fn tenants(&self, platform: &str, block: Node<'_>) -> Vec<String> {
        let (config, _) = self.read();
        let (Some(platform), Some(strategy)) = (PlatformId::parse(platform), self.strategy(block))
        else {
            return Vec::new();
        };
        let configured: Vec<Tenant> = tenants(config, &PlatformKey::from(platform))
            .iter()
            .map(Tenant::from_config)
            .collect();
        rule_tenants(
            &configured,
            &Json::from_node(block),
            strategy,
            DEPLOYABLE.as_slice(),
            false,
        )
        .into_iter()
        .map(|tenant| tenant.name.clone())
        .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Splunk with a tenant for each strategy, Sentinel with none.
    fn resolved() -> Resolved {
        let status = |name: &str, strategy: &str| {
            format!(
                "[[deployment.statuses]]\nname = \"{name}\"\nstrategy = \"{strategy}\"\ndescription = \"d\"\n"
            )
        };
        let statuses = [
            status("STAGING", "PREVIEW"),
            status("PRODUCTION", "RELEASE"),
            status("EVERYWHERE", "UNIVERSAL"),
            status("DISABLED", "DISABLEMENT"),
            status("REMOVED", "DELETION"),
            status("DESIGN", "INERT"),
        ];
        let text = "[platforms.sentinel.platform]\nenabled = true\n\
             [platforms.splunk.platform]\nenabled = true\n\
             [[platforms.splunk.tenants]]\nname = \"lab\"\nstrategies = [\"PREVIEW\"]\n\
             [[platforms.splunk.tenants]]\nname = \"live\"\nstrategies = [\"RELEASE\"]\n"
            .to_owned()
            + &statuses.concat();
        Resolved {
            tree: opentide_schema::configuration::toml::parse(&text).unwrap(),
            parsed: 1,
            exclusions: std::sync::Arc::default(),
            lint_layers: std::sync::Arc::default(),
            sysdig_rule_sources: std::sync::Arc::default(),
        }
    }

    #[test]
    fn a_platform_has_tenants_when_its_file_names_one() {
        let resolved = resolved();
        let routes = Routes::new(&resolved);
        assert!(routes.has_tenants("splunk"));
        assert!(!routes.has_tenants("sentinel"));
        assert!(!routes.has_tenants("a_plugin"));
    }

    /// Whether a block of a status alerts somewhere, and on which tenants.
    #[test]
    fn a_blocks_status_decides_whether_it_runs_and_where() {
        let resolved = resolved();
        let routes = Routes::new(&resolved);
        let of = |block: &str| {
            let block = opentide_core::node::load(block).unwrap();
            let block = block.root_node().unwrap();
            (routes.runs(block), routes.tenants("splunk", block))
        };
        let on = |names: &[&str]| {
            names
                .iter()
                .map(|&name| name.to_owned())
                .collect::<Vec<_>>()
        };
        assert_eq!(of("status: STAGING"), (true, on(&["lab"])));
        assert_eq!(of("status: PRODUCTION"), (true, on(&["live"])));
        assert!(of("status: EVERYWHERE").0);
        for status in ["DISABLED", "REMOVED", "DESIGN"] {
            assert!(!of(&format!("status: {status}")).0, "{status}");
        }
        // A status that maps to nothing, and none.
        assert_eq!(of("status: TYPO"), (true, on(&[])));
        assert_eq!(of("query: a"), (true, on(&[])));
        // The block's own list narrows it down.
        assert_eq!(of("status: PRODUCTION\ntenants: [lab]").1, on(&[]));
    }
}
