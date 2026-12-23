//! Carbon Black Cloud watchlist report, `platform::carbon_black_cloud::1.0`
//! (`CarbonBlackConfig`).
//!
//! Each rule is its own report, titled with the rule's `name`, holding the
//! rule's IOC alone (platform-carbon-black-cloud 1.4, #3619). The block's
//! `report` key, which named a report several rules could share, is removed:
//! the model refuses it as an unknown key, and `validate` reports
//! `carbon_black_report_removed` in its place ([`is_removed_report`]).

use garde::Validate;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

use crate::FromNode;
use crate::configuration::modifiers::{Modifier, apply};
use crate::objects::platform::platform_block;
use crate::pins::Pins;
use crate::tree::{Node, Value};
use opentide_core::json::{Json, Object};

platform_block! {
    /// Carbon Black Cloud watchlist report (`CarbonBlackConfig`).
    #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[garde(allow_unvalidated)]
    #[schemars(rename = "CarbonBlackConfig", description = "")]
    #[from_node(model = "CarbonBlackConfig")]
    pub struct CarbonBlackConfig ["platform::carbon_black_cloud::1.0"] {
        /// Lucene process search (Query language). Multiline in YAML. Deploy joins lines with spaces.
        #[schemars(extend("tide.template.multiline" = true, "tide.template.spacer" = true))]
        #[from_node(with = "crate::objects::platform::query_text")]
        #[garde(custom(crate::objects::platform::garde_query_text))]
        pub query: String,
        /// Accepted. The current deployer targets the tenant
        /// the run selects and does not filter on this list.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub organizations: Option<Vec<String>>,
        /// Watchlist name. Deploy uses the tenant watchlist when omitted. The watchlist must already
        /// exist.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub watchlist: Option<String>,
        /// Extra report tags, appended after the tags opentide always writes.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub tags: Option<Vec<String>>,
    }
}

/// `carbon_black_report_removed`: a block that still sets the removed
/// [`REMOVED_REPORT_KEY`] (an error of `validate`'s `schema` check).
pub const REPORT_REMOVED: &str = "carbon_black_report_removed";

/// `carbon_black_report_collision`: two rules that would deploy to one report
/// ([`Reports::collisions`], an error of `validate`'s `schema` check).
pub const REPORT_COLLISION: &str = "carbon_black_report_collision";

/// The block key platform-carbon-black-cloud 1.4 removed: `report`, the title
/// of a report several rules could share.
pub const REMOVED_REPORT_KEY: &str = "report";

/// What `validate` says of a block that still sets [`REMOVED_REPORT_KEY`]
/// (`carbon_black_report_removed`).
pub const REPORT_REMOVED_MESSAGE: &str = "report was removed from the Carbon Black Cloud block: \
                                          each rule deploys as its own report, titled with its \
                                          name, and holds its IOC alone";

/// What `validate` suggests for a block that still sets
/// [`REMOVED_REPORT_KEY`].
pub const REPORT_REMOVED_SUGGESTION: &str =
    "Run 'opentide migrate carbon-black-report --apply', or delete the key";

/// Whether *field_path* is `configurations.carbon_black_cloud.report`, the
/// removed key, which the model refuses as an unknown key and `validate`
/// reports as `carbon_black_report_removed` instead.
#[must_use]
pub fn is_removed_report(field_path: &[String]) -> bool {
    matches!(
        field_path,
        [configurations, platform, key]
            if configurations == "configurations"
                && platform == "carbon_black_cloud"
                && key == REMOVED_REPORT_KEY
    )
}

/// Where one rule's Carbon Black Cloud block deploys its report, as far as the
/// rule says: the report's title (the rule's `name`, trimmed), the block's
/// `watchlist` and the tenants its `tenants` list names (`carbon_black_report_collision`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReportTarget {
    /// The report's title: the rule's `name`, trimmed.
    pub title: String,
    /// The block's `watchlist`, when it names one (not empty).
    pub watchlist: Option<String>,
    /// The block's `tenants`: the tenants it reaches, every tenant that is not
    /// manual when empty.
    pub tenants: Vec<String>,
    /// The block's `status`, which a modifier's conditions read.
    pub status: String,
    /// The block's `flags`, which a modifier's conditions read.
    pub flags: Vec<String>,
}

/// A configured Carbon Black Cloud tenant, as [`ReportTarget::landings`]
/// reads it: its name, whether it is manual, and its `setup.watchlist`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfiguredTenant {
    /// The tenant's name.
    pub name: String,
    /// `manual = true`: only blocks that list it reach it.
    pub manual: bool,
    /// Its `setup.watchlist`, when it names one (not empty).
    pub watchlist: Option<String>,
}

/// Text that is not empty, as the compile reads a watchlist and a query.
fn named(node: Option<Node<'_>>) -> Option<String> {
    node.and_then(|node| node.as_str())
        .filter(|text| !text.is_empty())
        .map(str::to_owned)
}

/// The `[[tenants]]` of the resolved `platforms/carbon_black_cloud.toml`, in
/// order; `platforms` is the resolved configuration's `platforms` table. A
/// tenant without a name is not one.
pub fn configured_tenants(platforms: Option<Node<'_>>) -> Vec<ConfiguredTenant> {
    let Some(Value::Seq(tenants)) = platforms
        .and_then(|platforms| platforms.get("carbon_black_cloud"))
        .and_then(|platform| platform.get("tenants"))
        .map(Node::value)
    else {
        return Vec::new();
    };
    tenants
        .iter()
        .filter_map(|tenant| {
            Some(ConfiguredTenant {
                name: tenant.get("name")?.as_str()?.to_owned(),
                manual: matches!(
                    tenant.get("manual").map(Node::value),
                    Some(Value::Bool(true))
                ),
                watchlist: named(tenant.get("setup").and_then(|setup| setup.get("watchlist"))),
            })
        })
        .collect()
}

/// Where *rule*'s Carbon Black Cloud block deploys its report: `None` when the
/// rule has no such block (a mapping), its block no `query` that is text and
/// not empty (the compile skips it), or the rule no `name` that is not blank. Every status counts: a
/// retirement deletes the report of the same title.
pub fn report_target(rule: Node<'_>) -> Option<ReportTarget> {
    let block = rule
        .get("configurations")
        .and_then(|configurations| configurations.get("carbon_black_cloud"))
        .filter(|block| matches!(block.value(), Value::Map(_)))?;
    named(block.get("query"))?;
    let title = named(rule.get("name"))?.trim().to_owned();
    if title.is_empty() {
        return None;
    }
    let texts = |key: &str| match block.get(key).map(Node::value) {
        Some(Value::Seq(items)) => items
            .iter()
            .filter_map(|item| item.as_str().map(str::to_owned))
            .collect(),
        _ => Vec::new(),
    };
    Some(ReportTarget {
        title,
        watchlist: named(block.get("watchlist")),
        tenants: texts("tenants"),
        status: block
            .get("status")
            .and_then(|status| status.as_str())
            .unwrap_or_default()
            .to_owned(),
        flags: texts("flags"),
    })
}

impl ReportTarget {
    /// The `(tenant, watchlist)` pairs the report lands in: on each tenant the
    /// block reaches (one its `tenants` names, else each that is not manual),
    /// the block's watchlist as the tenant receives it (after the *modifiers*
    /// whose conditions hold there), else the tenant's; a tenant with neither
    /// takes no report. With no tenant configured, the block's watchlist alone
    /// (`None` for the tenant's, whichever it will be).
    pub fn landings<'a>(
        &self,
        tenants: &'a [ConfiguredTenant],
        modifiers: &[Modifier],
    ) -> Vec<(Option<&'a str>, Option<String>)> {
        if tenants.is_empty() {
            return vec![(None, self.watchlist.clone())];
        }
        tenants
            .iter()
            .filter(|tenant| {
                if self.tenants.is_empty() {
                    !tenant.manual
                } else {
                    self.tenants.contains(&tenant.name)
                }
            })
            .filter_map(|tenant| {
                let watchlist = self
                    .sent_watchlist(&tenant.name, modifiers)
                    .or_else(|| tenant.watchlist.clone())?;
                Some((Some(tenant.name.as_str()), Some(watchlist)))
            })
            .collect()
    }

    /// The block's watchlist as *tenant* receives it: the *modifiers* whose
    /// conditions hold there applied to it, in order; `None` when it names
    /// none (not text, or empty).
    fn sent_watchlist(&self, tenant: &str, modifiers: &[Modifier]) -> Option<String> {
        let mut block = Object::new();
        if let Some(watchlist) = &self.watchlist {
            block.insert("watchlist".into(), Json::Str(watchlist.clone()));
        }
        for modifier in modifiers
            .iter()
            .filter(|modifier| modifier.guard.holds(&self.status, tenant, &self.flags))
        {
            apply(&mut block, &modifier.edits);
        }
        match block.get("watchlist") {
            Some(Json::Str(watchlist)) if !watchlist.is_empty() => Some(watchlist.clone()),
            _ => None,
        }
    }
}

/// One rule another deploys onto: its UUID, and where the two land together.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Collision {
    /// The other rule's UUID.
    pub other: String,
    /// The tenant both reach (`None` when no tenant is configured).
    pub tenant: Option<String>,
    /// The watchlist both land in (`None`: the tenant's, whichever it is).
    pub watchlist: Option<String>,
}

/// Every rule's [`ReportTarget`], by title: built once for every
/// [`Reports::collisions`] of a run.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Reports {
    by_title: std::collections::HashMap<String, Vec<(String, ReportTarget)>>,
}

impl Reports {
    /// Groups `rules` (UUID and document) by their report's title.
    pub fn new<'n>(rules: impl IntoIterator<Item = (&'n str, Node<'n>)>) -> Self {
        let mut by_title: std::collections::HashMap<String, Vec<(String, ReportTarget)>> =
            std::collections::HashMap::new();
        for (uuid, rule) in rules {
            if let Some(target) = report_target(rule) {
                by_title
                    .entry(target.title.clone())
                    .or_default()
                    .push((uuid.to_owned(), target));
            }
        }
        Self { by_title }
    }

    /// `carbon_black_report_collision`: the other rules whose report lands
    /// where *uuid*'s does (*target*) on one of *tenants*, after the platform's
    /// *modifiers*, each once, sorted by UUID, with the first place they
    /// share.
    pub fn collisions(
        &self,
        uuid: &str,
        target: &ReportTarget,
        tenants: &[ConfiguredTenant],
        modifiers: &[Modifier],
    ) -> Vec<Collision> {
        let mine = target.landings(tenants, modifiers);
        let mut found: Vec<Collision> = self
            .by_title
            .get(&target.title)
            .into_iter()
            .flatten()
            .filter(|(other, _)| other != uuid)
            .filter_map(|(other, theirs)| {
                let theirs = theirs.landings(tenants, modifiers);
                let (tenant, watchlist) = mine.iter().find(|landing| theirs.contains(landing))?;
                Some(Collision {
                    other: other.clone(),
                    tenant: tenant.map(str::to_owned),
                    watchlist: watchlist.clone(),
                })
            })
            .collect();
        found.sort_by(|a, b| a.other.cmp(&b.other));
        found.dedup_by(|a, b| a.other == b.other);
        found
    }
}

/// What `carbon_black_report_collision` says of the rule whose report is
/// *title*, onto which *collisions* deploy too, and what to do.
pub fn collision_message(title: &str, collisions: &[Collision]) -> (String, String) {
    let others: Vec<&str> = collisions.iter().map(|c| c.other.as_str()).collect();
    let place = collisions.first().map_or_else(String::new, |first| {
        let watchlist = first.watchlist.as_deref().map_or_else(
            || " in the tenant's watchlist".to_owned(),
            |watchlist| format!(" in the watchlist {}", crate::vocab::quote(watchlist)),
        );
        let tenant = first.tenant.as_deref().map_or_else(String::new, |tenant| {
            format!(" of the tenant {}", crate::vocab::quote(tenant))
        });
        format!("{watchlist}{tenant}")
    });
    (
        format!(
            "Carbon Black Cloud rule(s) {} also deploy to the report {}{place}: each rule is its \
             own report, titled with its name",
            others.join(", "),
            crate::vocab::quote(title),
        ),
        "Rename one of the rules, or move it to another watchlist".to_owned(),
    )
}
