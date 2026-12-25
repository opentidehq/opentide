//! Where a rule deploys: per platform
//! block, its status, the runs that act on it, and the tenants they reach.
//!
//! A page shows what `opentide deploy` would do with the rule, not what its
//! YAML merely says. For each block:
//!
//! - the **status**, and the strategy `deployment.toml` maps it to;
//! - the **runs** that act on it (`PREVIEW` from pull requests, `RELEASE`
//!   from the default branch), by [`crate::strategy::deploys`];
//! - the **tenants** those runs reach, by the planner's own rule
//!   ([`crate::plan::tenant_skip_reason`]): a block that lists `tenants`
//!   reaches only those, otherwise every tenant that is not `manual`; and
//!   only a tenant that accepts one of the runs;
//! - the **remote id** each tenant holds, from the rule's deployment state
//!   shard ([`crate::plan::state_ids`]).
//!
//! The configuration and the state are read once into an [`Environment`],
//! so rendering stays pure and a test builds one by hand. Credentials are
//! never resolved: targeting reads `name`, `description`, `strategies` and
//! `manual` only.

use std::collections::{BTreeSet, HashMap};
use std::path::Path;

use indexmap::IndexMap;
use opentide_schema::platforms::PlatformId;
use opentide_workspace::FileSystem;

use super::platforms::platform_label;
use crate::config::{self, Config, Strategies};
use crate::json::Json;
use crate::strategy::{DEPLOYABLE, StatusStrategy, deploys};

/// One `[[statuses]]` entry of `deployment.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatusDefinition {
    /// `name`.
    pub name: String,
    /// `description`.
    pub description: String,
    /// `strategy`.
    pub strategy: StatusStrategy,
}

/// A configured tenant, as far as targeting goes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TenantInfo {
    /// `name`.
    pub name: String,
    /// `description`.
    pub description: String,
    /// The run strategies it accepts.
    pub strategies: Vec<StatusStrategy>,
    /// Reached only by rules whose block lists it.
    pub manual: bool,
}

/// The workspace configuration and state a rule page reads.
#[derive(Debug, Clone, Default)]
pub struct Environment {
    /// Every configured status, in file order.
    pub statuses: Vec<StatusDefinition>,
    /// The platforms the workspace enables; `None` when unknown.
    pub enabled: Option<BTreeSet<String>>,
    /// Each platform's tenants; a platform that is not here, or `None`,
    /// has tenants that cannot be read.
    pub tenants: HashMap<String, Option<Vec<TenantInfo>>>,
    /// `platform -> tenant -> remote id`, by rule UUID.
    pub states: HashMap<String, IndexMap<String, IndexMap<String, String>>>,
    /// `[deployment] default_responders`.
    pub default_responders: String,
    /// How many exclusions each tenant has that a page counts and does not
    /// show, by rule UUID and platform ([`crate::exclusions::per_tenant`]).
    pub exclusions: HashMap<String, HashMap<&'static str, TenantCounts>>,
}

/// Each tenant and its count; `None` where its exclusions do not read.
pub type TenantCounts = Vec<(String, Option<usize>)>;

impl Environment {
    /// The environment of a typed configuration, the enabled platforms
    /// given, and the deployment state of `rules` under `workspace`.
    pub fn read<'u>(
        config: &Config,
        enabled: &[String],
        fs: &dyn FileSystem,
        workspace: &Path,
        rules: impl IntoIterator<Item = &'u str>,
    ) -> Self {
        let statuses = config
            .deployment
            .statuses
            .iter()
            .filter_map(|entry| {
                Some(StatusDefinition {
                    name: entry.name.clone(),
                    description: entry.description.clone(),
                    strategy: StatusStrategy::from_name(&entry.strategy)?,
                })
            })
            .collect();
        let tenants = config
            .platforms
            .iter()
            .map(|(platform, file)| (platform.clone(), Some(read_tenants(&file.tenants))))
            .collect();
        let states = rules
            .into_iter()
            .filter_map(|uuid| {
                crate::plan::state_ids(fs, workspace, uuid).map(|ids| (uuid.to_owned(), ids))
            })
            .collect();
        Self {
            statuses,
            enabled: Some(enabled.iter().cloned().collect()),
            tenants,
            states,
            default_responders: config.deployment.default_responders.clone(),
            exclusions: HashMap::new(),
        }
    }

    /// With the exclusions of the rules of `index` counted per tenant, as
    /// `config` has its tenants, modifiers and `exclusions.toml`.
    #[must_use]
    pub fn with_exclusions(mut self, config: &Config, index: &opentide_workspace::Index) -> Self {
        let file = &config.exclusions;
        let shared = !file.entries.is_empty() || file.fault().is_some();
        for object in index.rules() {
            let Some(root) = object.root() else {
                continue;
            };
            let rule = crate::Rule::new(root, None);
            let counts: HashMap<&'static str, TenantCounts> = PlatformId::ALL
                .into_iter()
                .filter(|platform| {
                    rule.block(platform.as_str())
                        .is_some_and(|block| shared || block.get("exclusions").is_some())
                })
                .map(|platform| {
                    let mut counts = crate::exclusions::per_tenant(config, &rule, platform);
                    counts.retain(|(_, count)| *count != Some(0));
                    (platform.as_str(), counts)
                })
                .filter(|(_, counts)| !counts.is_empty())
                .collect();
            if !counts.is_empty() {
                self.exclusions.insert(object.uuid.clone(), counts);
            }
        }
        self
    }

    /// The tenants of `platform` with exclusions a page of the rule `uuid`
    /// counts and does not show.
    pub fn tenant_exclusions(&self, uuid: &str, platform: &str) -> &[(String, Option<usize>)] {
        self.exclusions
            .get(uuid)
            .and_then(|platforms| platforms.get(platform))
            .map_or(&[], Vec::as_slice)
    }

    /// Whether the workspace enables `platform`; `None` when unknown.
    pub fn platform_enabled(&self, platform: &str) -> Option<bool> {
        self.enabled
            .as_ref()
            .map(|enabled| enabled.contains(platform))
    }

    /// The configured tenants of `platform`; `None` when they cannot be read.
    pub fn tenants(&self, platform: &str) -> Option<&[TenantInfo]> {
        self.tenants.get(platform)?.as_deref()
    }

    /// The remote ids of a rule, by platform then tenant.
    pub fn remote_ids(&self, uuid: &str) -> Option<&IndexMap<String, IndexMap<String, String>>> {
        self.states.get(uuid)
    }
}

/// The targeting keys of a platform's `[[tenants]]`. The configuration
/// refuses a `strategies` that is not `PREVIEW` or `RELEASE` when it loads
/// ([`crate::config`]), so every tenant here reads.
fn read_tenants(entries: &[config::Tenant]) -> Vec<TenantInfo> {
    entries
        .iter()
        .map(|entry| TenantInfo {
            name: entry.name.clone(),
            description: entry.description.clone(),
            strategies: match &entry.strategies {
                Strategies::Unset => DEPLOYABLE.to_vec(),
                Strategies::One(one) => strategies(std::slice::from_ref(one)),
                Strategies::List(items) => strategies(items),
            },
            manual: entry.manual,
        })
        .collect()
}

/// A tenant's `strategies`: deployable strategy names, in [`DEPLOYABLE`]
/// order.
fn strategies(values: &[String]) -> Vec<StatusStrategy> {
    let chosen: Vec<StatusStrategy> = values
        .iter()
        .flat_map(|value| value.split(','))
        .filter_map(|part| StatusStrategy::from_name(&part.trim().to_uppercase()))
        .collect();
    DEPLOYABLE
        .into_iter()
        .filter(|strategy| chosen.contains(strategy))
        .collect()
}

/// How a block's tenants were chosen: it lists them, every tenant that is
/// not manual, the platform configures none, or its tenants cannot be read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TenantScope {
    /// The block lists its tenants.
    Listed,
    /// Every tenant that is not manual.
    All,
    /// The platform configures no tenant.
    None,
    /// The platform's tenants cannot be read.
    Unknown,
}

/// One tenant a block reaches, and the runs that reach it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TenantTarget {
    /// The tenant.
    pub name: String,
    /// The tenant's `description`, as [`TenantInfo`] holds it.
    pub description: String,
    /// The runs that deploy the block there.
    pub runs: Vec<StatusStrategy>,
    /// The rule's id there, from the state.
    pub remote_id: String,
    /// The run strategies the tenant accepts; empty when unknown.
    pub accepts: Vec<StatusStrategy>,
}

/// Everything a page says about one platform block's deployment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlatformDeployment {
    /// The platform's key.
    pub platform: String,
    /// The platform's display name ([`platform_label`]).
    pub label: String,
    /// The block's `enabled`.
    pub enabled: bool,
    /// The block's `status`.
    pub status: String,
    /// The status's definition; `None` when `deployment.toml` has none.
    pub definition: Option<StatusDefinition>,
    /// The runs that act on the block, whatever the tenants accept.
    pub runs: Vec<StatusStrategy>,
    /// How its tenants were chosen.
    pub scope: TenantScope,
    /// The candidate tenants.
    pub targets: Vec<TenantTarget>,
    /// Tenants the block lists that the platform does not configure.
    pub unknown_tenants: Vec<String>,
    /// Whether the workspace enables the platform; `None` when unknown.
    pub platform_enabled: Option<bool>,
    /// Remote ids held for tenants the block no longer reaches.
    pub orphaned_ids: IndexMap<String, String>,
}

impl PlatformDeployment {
    /// The tenants at least one run deploys to.
    pub fn reached(&self) -> impl Iterator<Item = &TenantTarget> {
        self.targets.iter().filter(|target| !target.runs.is_empty())
    }
}

/// A platform block as deployment reads it: the block's JSON.
pub struct Block<'b> {
    /// The platform's key.
    pub platform: &'b str,
    /// The block as the model holds it.
    pub json: &'b Json,
}

/// One [`PlatformDeployment`] per block, in the order given (the model's).
pub fn rule_deployments(
    uuid: &str,
    blocks: &[Block<'_>],
    environment: &Environment,
) -> Vec<PlatformDeployment> {
    let definitions: HashMap<&str, &StatusDefinition> = environment
        .statuses
        .iter()
        .map(|status| (status.name.as_str(), status))
        .collect();
    let empty = IndexMap::new();
    let remote = environment.remote_ids(uuid);
    blocks
        .iter()
        .map(|block| {
            let status = match block.json.get("status") {
                Some(Json::Str(text)) => text.clone(),
                Some(Json::Null) | None => String::new(),
                Some(other) => other.to_compact(),
            };
            let definition = definitions
                .get(status.as_str())
                .map(|found| (*found).clone());
            let enabled = environment.platform_enabled(block.platform);
            // A platform the workspace does not enable is never deployed to.
            let runs = match &definition {
                Some(definition) if enabled != Some(false) => DEPLOYABLE
                    .into_iter()
                    .filter(|run| deploys(definition.strategy, *run))
                    .collect(),
                _ => Vec::new(),
            };
            let listed: Vec<String> = match block.json.get("tenants") {
                Some(Json::Array(items)) => items.iter().map(Json::to_text).collect(),
                _ => Vec::new(),
            };
            let deployment = PlatformDeployment {
                platform: block.platform.to_owned(),
                label: platform_label(block.platform),
                enabled: matches!(block.json.get("enabled"), Some(Json::Bool(true))),
                status,
                definition,
                runs,
                scope: TenantScope::Unknown,
                targets: Vec::new(),
                unknown_tenants: Vec::new(),
                platform_enabled: enabled,
                orphaned_ids: IndexMap::new(),
            };
            let remote = remote
                .and_then(|remote| remote.get(block.platform))
                .unwrap_or(&empty);
            with_tenants(
                deployment,
                &listed,
                environment.tenants(block.platform),
                remote,
            )
        })
        .collect()
}

fn with_tenants(
    mut deployment: PlatformDeployment,
    listed: &[String],
    tenants: Option<&[TenantInfo]>,
    remote: &IndexMap<String, String>,
) -> PlatformDeployment {
    let Some(tenants) = tenants else {
        deployment.scope = if listed.is_empty() {
            TenantScope::Unknown
        } else {
            TenantScope::Listed
        };
        deployment.targets = listed
            .iter()
            .map(|name| TenantTarget {
                name: name.clone(),
                remote_id: remote.get(name).cloned().unwrap_or_default(),
                ..TenantTarget::default()
            })
            .collect();
        deployment.orphaned_ids = remote
            .iter()
            .filter(|(name, _)| !listed.contains(name))
            .map(|(name, id)| (name.clone(), id.clone()))
            .collect();
        return deployment;
    };
    if tenants.is_empty() {
        deployment.scope = TenantScope::None;
        deployment.unknown_tenants = listed.to_vec();
        deployment.orphaned_ids.clone_from(remote);
        return deployment;
    }
    deployment.targets = tenants
        .iter()
        .filter(|tenant| {
            crate::plan::tenant_skip_reason(&tenant.name, tenant.manual, listed).is_none()
        })
        .map(|tenant| TenantTarget {
            name: tenant.name.clone(),
            description: tenant.description.clone(),
            runs: deployment
                .runs
                .iter()
                .copied()
                .filter(|run| tenant.strategies.contains(run))
                .collect(),
            remote_id: remote.get(&tenant.name).cloned().unwrap_or_default(),
            accepts: tenant.strategies.clone(),
        })
        .collect();
    deployment.scope = if listed.is_empty() {
        TenantScope::All
    } else {
        TenantScope::Listed
    };
    deployment.unknown_tenants = listed
        .iter()
        .filter(|name| !tenants.iter().any(|tenant| &tenant.name == *name))
        .cloned()
        .collect();
    let names: Vec<&str> = deployment
        .targets
        .iter()
        .map(|target| target.name.as_str())
        .collect();
    deployment.orphaned_ids = remote
        .iter()
        .filter(|(name, _)| !names.contains(&name.as_str()))
        .map(|(name, id)| (name.clone(), id.clone()))
        .collect();
    deployment
}

#[cfg(test)]
mod tests {
    use super::*;
    use StatusStrategy::{Deletion, Preview, Release, Universal};

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    fn status(name: &str, strategy: StatusStrategy) -> StatusDefinition {
        StatusDefinition {
            name: name.to_owned(),
            description: format!("{name} description"),
            strategy,
        }
    }

    fn tenant(name: &str, strategies: &[StatusStrategy], manual: bool) -> TenantInfo {
        TenantInfo {
            name: name.to_owned(),
            description: String::new(),
            strategies: strategies.to_vec(),
            manual,
        }
    }

    fn environment() -> Environment {
        let mut environment = Environment {
            statuses: vec![
                status("STAGING", Preview),
                status("PRODUCTION", Release),
                status("ALWAYS", Universal),
                status("RETIRED", Deletion),
            ],
            enabled: Some(["sentinel".to_owned(), "splunk".to_owned()].into()),
            ..Environment::default()
        };
        environment.tenants.insert(
            "sentinel".into(),
            Some(vec![
                tenant("prod", &[Release], false),
                tenant("lab", &[Preview, Release], false),
                tenant("vip", &[Preview, Release], true),
            ]),
        );
        environment
            .tenants
            .insert("splunk".into(), Some(Vec::new()));
        environment.states.insert(
            "u".into(),
            [(
                "sentinel".to_owned(),
                [("lab", "1"), ("gone", "9")]
                    .into_iter()
                    .map(|(a, b)| (a.to_owned(), b.to_owned()))
                    .collect(),
            )]
            .into_iter()
            .collect(),
        );
        environment
    }

    fn deploy(platform: &str, block: &str) -> PlatformDeployment {
        let block = json(block);
        rule_deployments(
            "u",
            &[Block {
                platform,
                json: &block,
            }],
            &environment(),
        )
        .remove(0)
    }

    #[test]
    fn every_tenant_that_is_not_manual_and_its_runs() {
        let found = deploy("sentinel", r#"{"enabled": true, "status": "ALWAYS"}"#);
        assert_eq!(found.label, "Microsoft Sentinel");
        assert_eq!(found.scope, TenantScope::All);
        assert_eq!(found.runs, [Preview, Release]);
        let targets: Vec<(&str, &[StatusStrategy], &str)> = found
            .targets
            .iter()
            .map(|t| (t.name.as_str(), t.runs.as_slice(), t.remote_id.as_str()))
            .collect();
        assert_eq!(
            targets,
            [
                ("prod", &[Release][..], ""),
                ("lab", &[Preview, Release][..], "1")
            ]
        );
        assert_eq!(found.orphaned_ids.keys().collect::<Vec<_>>(), ["gone"]);
    }

    #[test]
    fn a_listed_tenant_and_one_that_is_not_configured() {
        let found = deploy(
            "sentinel",
            r#"{"enabled": true, "status": "STAGING", "tenants": ["vip", "nope"]}"#,
        );
        assert_eq!(found.scope, TenantScope::Listed);
        assert_eq!(found.targets.len(), 1);
        assert_eq!(found.targets[0].runs, [Preview]);
        assert_eq!(found.unknown_tenants, ["nope"]);
        assert_eq!(found.reached().count(), 1);
    }

    #[test]
    fn unknown_statuses_disabled_platforms_and_no_tenants() {
        let found = deploy("sentinel", r#"{"status": "DRAFT"}"#);
        assert!(found.definition.is_none());
        assert!(found.runs.is_empty());
        assert!(!found.enabled);
        let found = deploy("elastic", r#"{"status": "STAGING", "tenants": ["a"]}"#);
        assert_eq!(found.platform_enabled, Some(false));
        assert!(found.runs.is_empty());
        assert_eq!(found.scope, TenantScope::Listed);
        let found = deploy("elastic", r#"{"status": "STAGING"}"#);
        assert_eq!(found.scope, TenantScope::Unknown);
        let found = deploy("splunk", r#"{"status": "RETIRED", "tenants": ["x"]}"#);
        assert_eq!(found.scope, TenantScope::None);
        assert_eq!(found.runs, [Release]);
        assert_eq!(found.unknown_tenants, ["x"]);
    }

    #[test]
    fn tenants_read_from_the_configuration() {
        let config = json(
            r#"{"deployment": {"default_responders": "soc", "statuses": [
                    {"name": "STAGING", "description": "Staged", "strategy": "PREVIEW"},
                    {"name": "BAD", "strategy": "NOPE"}]},
                "platforms": {
                    "sentinel": {"tenants": [
                        {"name": "a", "strategies": "release", "manual": true, "description": "A"},
                        {"name": "b", "strategies": ["PREVIEW, RELEASE"]},
                        {"name": "d", "strategies": ""}]},
                    "splunk": {"platform": {"enabled": true}}}}"#,
        );
        let fs = opentide_workspace::OsFs;
        let config = Config::from_tree(&config).unwrap();
        let environment = Environment::read(
            &config,
            &["sentinel".to_owned()],
            &fs,
            Path::new("/nonexistent"),
            ["u"],
        );
        assert_eq!(
            environment.statuses,
            [StatusDefinition {
                name: "STAGING".into(),
                description: "Staged".into(),
                strategy: Preview
            }]
        );
        assert_eq!(environment.default_responders, "soc");
        assert_eq!(environment.platform_enabled("sentinel"), Some(true));
        assert_eq!(environment.platform_enabled("splunk"), Some(false));
        let sentinel = environment.tenants("sentinel").unwrap();
        assert_eq!(sentinel[0].strategies, [Release]);
        assert!(sentinel[0].manual);
        assert_eq!(sentinel[0].description, "A");
        assert_eq!(sentinel[1].strategies, [Preview, Release]);
        assert!(sentinel[2].strategies.is_empty());
        assert_eq!(environment.tenants("splunk"), Some(&[][..]));
        assert_eq!(environment.tenants("harfanglab"), None);
        assert!(environment.remote_ids("u").is_none());
    }
}
