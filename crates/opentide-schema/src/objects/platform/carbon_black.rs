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

/// `carbon_black_tenant_watchlist_shared`: a block that resolves to one
/// watchlist on two tenants of one organization
/// ([`ReportTarget::shared_watchlists`], an error of `validate`'s `schema`
/// check, and of deploy on both tenants).
pub const TENANT_WATCHLIST_SHARED: &str = "carbon_black_tenant_watchlist_shared";

/// The Carbon Black Cloud organization a configured tenant reaches: its
/// console `url` and its `org_key` (platform-carbon-black-cloud 1.10,
/// "Tenants of one organization"), as written (`validate`) or as resolved
/// (deploy, retire).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Organization {
    /// The console `url`.
    pub url: String,
    /// The `org_key`.
    pub org_key: String,
}

impl Organization {
    /// Whether *self* and *other* are one organization: equal console URLs
    /// as [`console_key`] reads them, and equal `org_key`s, surrounding white
    /// space ignored. Two forms of one console must never read as two
    /// organizations, which would turn retire's guard off and delete
    /// production's report, so the comparison errs toward one organization.
    #[must_use]
    pub fn same(&self, other: &Self) -> bool {
        self.org_key.trim() == other.org_key.trim()
            && console_key(&self.url) == console_key(&other.url)
    }
}

/// A console URL as two tenants are compared by it
/// (platform-carbon-black-cloud 1.10): surrounding white space and every
/// carriage return, line feed and tab removed (a secret's trailing newline,
/// which the HTTP client ignores too), its trailing `/`s removed, its scheme
/// and authority lower-cased, an empty userinfo, the scheme's default port
/// (`443` for `https`, `80` for `http`) and the host's trailing `.` dropped,
/// the rest as written.
#[must_use]
pub fn console_key(url: &str) -> String {
    let url: String = url
        .trim()
        .chars()
        .filter(|c| !matches!(c, '\r' | '\n' | '\t'))
        .collect();
    let url = url.trim_end_matches('/');
    let Some((scheme, rest)) = url.split_once("://") else {
        return url.to_owned();
    };
    let scheme = scheme.to_ascii_lowercase();
    let (authority, path) = rest.split_at(rest.find(['/', '?', '#']).unwrap_or(rest.len()));
    let authority = authority.to_ascii_lowercase();
    let (userinfo, host_port) = match authority.rsplit_once('@') {
        Some((userinfo, host_port)) => (Some(userinfo).filter(|u| !u.is_empty()), host_port),
        None => (None, authority.as_str()),
    };
    // An IPv6 literal keeps its brackets, and its colons are not a port's.
    let (host, port) = match host_port
        .strip_prefix('[')
        .and_then(|_| host_port.find(']'))
    {
        Some(end) => {
            let (host, after) = host_port.split_at(end + 1);
            (host, after.strip_prefix(':'))
        }
        None => match host_port.rsplit_once(':') {
            Some((host, port)) => (host, Some(port)),
            None => (host_port, None),
        },
    };
    let host = host.strip_suffix('.').unwrap_or(host);
    let default = match scheme.as_str() {
        "https" => Some("443"),
        "http" => Some("80"),
        _ => None,
    };
    let port = port.filter(|port| !port.is_empty() && Some(*port) != default);
    let mut key = format!("{scheme}://");
    if let Some(userinfo) = userinfo {
        key.push_str(userinfo);
        key.push('@');
    }
    key.push_str(host);
    if let Some(port) = port {
        key.push(':');
        key.push_str(port);
    }
    key.push_str(path);
    key
}

/// A setup value as written, a variable reference in one form: `${NAME}`
/// is `$NAME`, as the run resolves both.
fn reference(written: &str) -> String {
    match written
        .strip_prefix("${")
        .and_then(|inner| inner.strip_suffix('}'))
    {
        Some(name) => format!("${name}"),
        None => written.to_owned(),
    }
}

/// The organization of each `[[tenants]]` entry of the resolved
/// `platforms/carbon_black_cloud.toml` that sets both `setup.url` and
/// `setup.org_key` as text, by tenant name, as written: a variable
/// reference (`$CBC_URL`, or `${CBC_URL}`, read as `$CBC_URL`) is its text.
/// `platforms` is the resolved
/// configuration's `platforms` table.
pub fn organizations(
    platforms: Option<Node<'_>>,
) -> std::collections::HashMap<String, Organization> {
    let Some(Value::Seq(tenants)) = platforms
        .and_then(|platforms| platforms.get("carbon_black_cloud"))
        .and_then(|platform| platform.get("tenants"))
        .map(Node::value)
    else {
        return std::collections::HashMap::new();
    };
    tenants
        .iter()
        .filter_map(|tenant| {
            let setup = tenant.get("setup")?;
            Some((
                tenant.get("name")?.as_str()?.to_owned(),
                Organization {
                    url: reference(setup.get("url")?.as_str()?),
                    org_key: reference(setup.get("org_key")?.as_str()?),
                },
            ))
        })
        .collect()
}

/// Two tenants of one organization on which a block resolves to one
/// watchlist (`carbon_black_tenant_watchlist_shared`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharedWatchlist {
    /// The first of the two tenants, in the configuration's order.
    pub tenant: String,
    /// The second.
    pub other: String,
    /// The watchlist the block resolves to on both.
    pub watchlist: String,
}

impl SharedWatchlist {
    /// Whether *tenant* is one of the two.
    #[must_use]
    pub fn names(&self, tenant: &str) -> bool {
        self.tenant == tenant || self.other == tenant
    }
}

impl ReportTarget {
    /// `carbon_black_tenant_watchlist_shared`: every two tenants the block
    /// reaches (as [`ReportTarget::landings`] reads them, after the
    /// *modifiers*) that are one organization (*one_org*, by tenant name)
    /// and on which it resolves to the same watchlist, in the
    /// configuration's order. Two such tenants would write one report: a
    /// pull-request run on the staging tenant would overwrite production's
    /// report, and retiring its copy would delete it
    /// (platform-carbon-black-cloud 1.10).
    pub fn shared_watchlists(
        &self,
        tenants: &[ConfiguredTenant],
        modifiers: &[Modifier],
        one_org: impl Fn(&str, &str) -> bool,
    ) -> Vec<SharedWatchlist> {
        let landings: Vec<(&str, String)> = self
            .landings(tenants, modifiers)
            .into_iter()
            .filter_map(|(tenant, watchlist)| Some((tenant?, watchlist?)))
            .collect();
        let mut shared = Vec::new();
        for (at, (tenant, watchlist)) in landings.iter().enumerate() {
            for (other, theirs) in landings.iter().skip(at + 1) {
                if watchlist == theirs && one_org(tenant, other) {
                    shared.push(SharedWatchlist {
                        tenant: (*tenant).to_owned(),
                        other: (*other).to_owned(),
                        watchlist: watchlist.clone(),
                    });
                }
            }
        }
        shared
    }
}

/// What `carbon_black_tenant_watchlist_shared` says of *shared*, and what to
/// do.
#[must_use]
pub fn shared_watchlist_message(shared: &SharedWatchlist) -> (String, String) {
    (
        format!(
            "the Carbon Black Cloud block deploys to the watchlist {} on the tenants {} and {}, \
             which are one organization (the same console url and org_key): both would write \
             one report, so a pull-request run on one would overwrite the other's report, and \
             retiring its copy would delete it",
            crate::vocab::quote(&shared.watchlist),
            crate::vocab::quote(&shared.tenant),
            crate::vocab::quote(&shared.other),
        ),
        "Give one of the tenants its own watchlist (its setup.watchlist, or a modifier that sets \
         the block's watchlist there), or limit the block's tenants to one of them"
            .to_owned(),
    )
}

/// The `[[modifiers]]` of the resolved `platforms/carbon_black_cloud.toml`
/// that load (`platforms` the resolved configuration's table), for the
/// tenants *tenants*: a modifier may set the block's `watchlist` per tenant.
pub fn configured_modifiers(
    platforms: Option<Node<'_>>,
    tenants: &[ConfiguredTenant],
) -> Vec<Modifier> {
    use crate::configuration::modifiers::{Scope, read};
    let Some(listed) = platforms
        .and_then(|platforms| platforms.get("carbon_black_cloud"))
        .and_then(|platform| platform.get("modifiers"))
    else {
        return Vec::new();
    };
    let names: Vec<String> = tenants.iter().map(|tenant| tenant.name.clone()).collect();
    read(
        &Json::from_node(listed),
        Scope {
            platform: Some(crate::platforms::PlatformId::CarbonBlackCloud),
            statuses: None,
            tenants: Some(&names),
        },
    )
    .0
}
