//! Verus: out of scope (rule 4): reads tenants' setup and the environment; the comparison is a table held row by row by tests.
//!
//! Which configured tenants reach one backend (deployment-state 1.45,
//! "Tenants of one backend"): two tenant names may name the same workspace,
//! console or organization. The guards of a run that cannot persist state
//! keep what production deploys on a tenant that accepts `RELEASE`, so they
//! ask [`release_peers`] too: a `PREVIEW`-only tenant whose backend another
//! tenant deploys production to is production's as much as that tenant is
//! (#4606).
//!
//! Each platform names the `setup` keys that tell its backends apart
//! (`key`). Two tenants are of one backend unless a key shows otherwise: a
//! variable this run does not set, or a login that differs where the address
//! does not name the organization, leaves it open ([`Peer::certain`] is then
//! `false`), and the guards keep the rule. No value read here is ever put in
//! a message.

use opentide_schema::configuration::models::{datadog_base_url, exabeam_base_url};
use opentide_schema::objects::platform::carbon_black::console_key;
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_workspace::info::env_reference;
use opentide_workspace::state::inflight::DeploymentRecord;
use opentide_workspace::state::shard::{Shard, canonical, tenant_key};
use opentide_workspace::state::sysdig;

use crate::Json;
use crate::config::{Config, Tenant};
use crate::git::Env;
use crate::plan;
use crate::strategy::StatusStrategy;

/// A tenant that is, or may be, of the backend asked about; one that accepts
/// `RELEASE`, but for [`backend_peers`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Peer {
    /// Its name.
    pub tenant: String,
    /// Whether the two setups say so. `false` when they do not tell the two
    /// backends apart, nor show them to be one.
    pub certain: bool,
}

impl Peer {
    /// How *tenant* and this one stand to each other, as a message says it.
    #[must_use]
    pub fn describe(&self, tenant: &str) -> String {
        let (tenant, peer) = (tenant.trim(), self.tenant.trim());
        if self.certain {
            format!(
                "tenant {tenant:?} reaches the same backend as tenant {peer:?}, which accepts \
                 RELEASE"
            )
        } else {
            format!(
                "tenant {tenant:?} may reach the same backend as tenant {peer:?}, which accepts \
                 RELEASE: this run cannot tell the two apart by their setup"
            )
        }
    }
}

/// What of a tenant's backend is asked about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Holds {
    /// Its rules.
    Rules,
    /// Its name-keyed objects: Sysdig Falco definitions, and Splunk search
    /// macros, whose identity names their app, so tenants of one instance
    /// hold the same ones whatever `setup.app` each has.
    Named,
}

/// A part of what tells one backend of a platform from another, by `setup`
/// key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Part {
    /// An address, compared as Carbon Black Cloud's console is
    /// ([`console_key`]), `https` when it names no scheme.
    Address(&'static str),
    /// A name or an id, white space and letter case ignored; the value a
    /// tenant that leaves it out has, if any.
    Name(&'static str, Option<&'static str>),
    /// An id a tenant may leave out (or `0`), which is then another scope.
    Scope(&'static str),
    /// A CrowdStrike customer id, with or without its checksum.
    Customer(&'static str),
    /// An Entra tenant, by its id or by a domain: only two ids tell two
    /// tenants apart.
    Directory(&'static str),
    /// The credential of a platform whose address serves every customer: one
    /// credential is one organization, two may be of one too.
    Login(&'static str),
    /// Exabeam's API, `region`'s or `api_url`, which may be a proxy to it.
    ExabeamApi,
    /// Datadog's API, `site`'s or `api_url`, which may be a proxy to it.
    DatadogApi,
}

impl Part {
    /// The `setup` keys this part reads.
    fn settings(self) -> Vec<&'static str> {
        match self {
            Self::Address(name)
            | Self::Name(name, _)
            | Self::Scope(name)
            | Self::Customer(name)
            | Self::Directory(name)
            | Self::Login(name) => vec![name],
            Self::ExabeamApi => vec!["region", "api_url"],
            Self::DatadogApi => vec!["site", "api_url"],
        }
    }
}

/// The parts of *platform*'s backend key. A platform added without one does
/// not compile.
fn key(platform: PlatformId) -> &'static [Part] {
    use Part::{
        Address, Customer, DatadogApi, Directory, ExabeamApi, Login, Name, Scope as OptionalId,
    };
    match platform {
        PlatformId::Sentinel => &[
            Name("azure_subscription_id", None),
            Name("resource_group", None),
            Name("workspace_name", None),
        ],
        PlatformId::MicrosoftDefender => &[Directory("tenant_id")],
        PlatformId::Splunk => &[
            Address("url"),
            Name("port", Some("8089")),
            Name(APP, Some("search")),
        ],
        PlatformId::SentinelOne => &[
            Address("url"),
            Name("account_id", None),
            OptionalId("site_id"),
        ],
        PlatformId::Crowdstrike => &[Customer("customer_id")],
        PlatformId::Harfanglab | PlatformId::Graylog => &[Address("url")],
        PlatformId::CarbonBlackCloud => &[Address("url"), Name("org_key", None)],
        PlatformId::Elastic => &[Address("url"), Name("space", Some("default"))],
        PlatformId::Sysdig => &[Address("url"), Login("api_token")],
        PlatformId::Bitdefender => &[Address("url"), Login("api_key")],
        PlatformId::Exabeam => &[ExabeamApi, Login("client_id")],
        PlatformId::GoogleSecops => &[Name("instance", None)],
        PlatformId::Datadog => &[DatadogApi, Login("api_key")],
    }
}

/// Splunk's `setup.app`.
const APP: &str = "app";

/// The tenants of *platform* that accept `RELEASE` and are, or may be, of one
/// backend with *tenant* (itself left out), those that certainly are first.
/// Empty for a tenant the configuration lacks, and on a plugin's platform,
/// which names no key: each of its tenants is a backend of its own.
#[must_use]
pub fn release_peers(
    config: &Config,
    platform: &str,
    tenant: &str,
    holds: Holds,
    env: Env<'_>,
) -> Vec<Peer> {
    peers(config, platform, tenant, holds, env, accepts_release)
}

/// The tenants of *platform* that are, or may be, of one backend with
/// *tenant*, whatever strategies they accept, for their rules: a delete of a
/// rule on *tenant* deletes it on those that are. In [`release_peers`]' order,
/// and empty where it is for want of a key.
#[must_use]
pub fn backend_peers(config: &Config, platform: &str, tenant: &str, env: Env<'_>) -> Vec<Peer> {
    peers(config, platform, tenant, Holds::Rules, env, |_| true)
}

/// A tenant of another configuration that is, or may be, of the backend asked
/// about ([`peers_of`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Across {
    /// Its name and whether the two setups say so.
    pub peer: Peer,
    /// The variables either setup takes a part of the backend from that this
    /// run does not set, by name, in order.
    pub unset: Vec<String>,
}

/// The tenants of *platform* in *other*, the configuration of another
/// workspace, that are, or may be, of one backend with *tenant* of *config*,
/// those that certainly are first. The setups alone say so: a name the two
/// share does not, and a variable this run does not set leaves it open, since
/// each workspace's job may set it to its own. What is asked about (*holds*)
/// picks the keys: a Splunk macro's identity names its app. A plugin's platform names no
/// key, so each of *other*'s tenants may be of the backend. Empty for a tenant
/// *config* lacks.
#[must_use]
pub fn peers_of(
    config: &Config,
    platform: &str,
    tenant: &str,
    other: &Config,
    holds: Holds,
    env: Env<'_>,
) -> Vec<Across> {
    let key_of = PlatformKey::new(platform);
    let Some(own) =
        (plan::tenants(config, &key_of).iter()).find(|table| table.name.trim() == tenant.trim())
    else {
        return Vec::new();
    };
    let parts = PlatformId::parse(platform).map(key);
    let mut peers: Vec<Across> = (plan::tenants(other, &key_of).iter())
        .filter_map(|table| {
            let mut unset = Vec::new();
            let certain = match parts {
                Some(parts) => {
                    let certain = one_backend(parts_of(parts, holds), own, table, env)?;
                    for name in parts_of(parts, holds).flat_map(|part| part.settings()) {
                        for side in [own, table] {
                            if let Read::Unset(variable) = read(side, name, env)
                                && !unset.contains(&variable)
                            {
                                unset.push(variable);
                            }
                        }
                    }
                    certain && unset.is_empty()
                }
                None => false,
            };
            Some(Across {
                peer: Peer {
                    tenant: table.name.clone(),
                    certain,
                },
                unset,
            })
        })
        .collect();
    peers.sort_by_key(|across| !across.peer.certain);
    peers
}

/// The *parts* of a backend key that tell two apart for what *holds* asks
/// about.
fn parts_of(parts: &'static [Part], holds: Holds) -> impl Iterator<Item = &'static Part> {
    parts
        .iter()
        .filter(move |part| holds == Holds::Rules || !matches!(part, Part::Name(APP, _)))
}

/// [`release_peers`], of the tenants *wanted* takes.
fn peers(
    config: &Config,
    platform: &str,
    tenant: &str,
    holds: Holds,
    env: Env<'_>,
    wanted: fn(&Tenant) -> bool,
) -> Vec<Peer> {
    let Some(id) = PlatformId::parse(platform) else {
        return Vec::new();
    };
    let tables = plan::tenants(config, &PlatformKey::new(platform));
    let tenant = tenant.trim();
    let Some(own) = tables.iter().find(|table| table.name.trim() == tenant) else {
        return Vec::new();
    };
    let mut peers: Vec<Peer> = tables
        .iter()
        .filter(|table| table.name.trim() != tenant && wanted(table))
        .filter_map(|table| {
            let certain = one_backend(parts_of(key(id), holds), own, table, env)?;
            Some(Peer {
                tenant: table.name.clone(),
                certain,
            })
        })
        .collect();
    peers.sort_by_key(|peer| !peer.certain);
    peers
}

/// The tenants of *platform* that do not accept `RELEASE` and certainly are
/// of one backend with *tenant*, which does: what their inflight records hold
/// that has no marker, a production run on *tenant* takes (deployment-state
/// 1.46, "Tenants of one backend"). Empty for a tenant that does not accept
/// `RELEASE`. In the configuration's order.
#[must_use]
pub fn staging_peers(
    config: &Config,
    platform: &str,
    tenant: &str,
    holds: Holds,
    env: Env<'_>,
) -> Vec<String> {
    let tenant = tenant.trim();
    plan::tenants(config, &PlatformKey::new(platform))
        .iter()
        .filter(|table| table.name.trim() != tenant && !accepts_release(table))
        .filter(|table| {
            release_peers(config, platform, &table.name, holds, env)
                .iter()
                .any(|peer| peer.certain && peer.tenant.trim() == tenant)
        })
        .map(|table| table.name.clone())
        .collect()
}

/// Whether *shard* binds *id* on *tenant* of *platform*, or holds a Sysdig
/// binding there that still replaces it.
#[must_use]
pub fn binds(shard: &Shard, platform: &str, tenant: &str, id: &str) -> bool {
    shard.get(platform, tenant) == Some(id)
        || replaced(shard, platform, tenant).is_some_and(|old| old == id)
}

/// Whether production may own *id* through *peer*: *shard* binds it there,
/// or binds nothing there. Another id there is another copy of the rule, so
/// *id* is not production's.
#[must_use]
pub fn may_own(shard: &Shard, platform: &str, peer: &Peer, id: &str) -> bool {
    shard.get(platform, &peer.tenant).is_none() || binds(shard, platform, &peer.tenant, id)
}

fn replaced(shard: &Shard, platform: &str, tenant: &str) -> Option<String> {
    (platform == sysdig::PLATFORM)
        .then(|| shard.sysdig_binding(tenant)?.recorded.replaces)
        .flatten()
        .map(|old| old.id)
}

/// The binding *shard* holds on one of *peers* of the rule a request to
/// *tenant* reaches: none when the shard binds the rule on *tenant* itself.
/// Where *record* binds it there, only a binding of that rule, or of the one
/// it replaces (Sysdig), is the rule's: any other id is another copy. Where
/// nothing does, any binding is: the tenant finds the rule by its marker.
#[must_use]
pub fn binding_of(
    shard: &Shard,
    record: Option<&DeploymentRecord>,
    platform: &str,
    tenant: &str,
    peers: Vec<Peer>,
) -> Option<(Peer, String)> {
    if shard.get(platform, tenant).is_some() {
        return None;
    }
    let seen = record.and_then(|record| {
        let id = record.stored_id(platform, tenant)?.to_owned();
        let old = (platform == sysdig::PLATFORM)
            .then(|| record.sysdig_binding(tenant)?.recorded.replaces)
            .flatten()
            .map(|old| old.id);
        Some((id, old))
    });
    peers.into_iter().find_map(|peer| {
        let id = shard.get(platform, &peer.tenant)?.to_owned();
        let reached = seen.as_ref().is_none_or(|(held, old)| {
            [Some(held), old.as_ref()]
                .into_iter()
                .flatten()
                .any(|held| binds(shard, platform, &peer.tenant, held))
        });
        reached.then_some((peer, id))
    })
}

/// The Sysdig rule that a binding of *shard* still `replaces` on one of
/// *peers* that certainly is of the backend of *tenant*, and that peer:
/// production has not finished a rename there, so any earlier rule may be
/// the one that runs, whatever *tenant*'s record binds. `None` when *shard*
/// binds the rule on *tenant* itself.
#[must_use]
pub fn unfinished(shard: &Shard, tenant: &str, peers: Vec<Peer>) -> Option<(Peer, String)> {
    if shard.get(sysdig::PLATFORM, tenant).is_some() {
        return None;
    }
    peers
        .into_iter()
        .filter(|peer| peer.certain)
        .find_map(|peer| {
            let old = replaced(shard, sysdig::PLATFORM, &peer.tenant)?;
            Some((peer, old))
        })
}

/// *shard* as a request to *tenant* meets it: with the binding
/// [`binding_of`] finds on another tenant of the backend read as *tenant*'s
/// own. For a decision only: it is never written.
#[must_use]
pub fn as_reached(
    shard: Shard,
    record: Option<&DeploymentRecord>,
    platform: &str,
    tenant: &str,
    peers: Vec<Peer>,
) -> Shard {
    let Some((peer, id)) = binding_of(&shard, record, platform, tenant, peers) else {
        return shard;
    };
    let mut reached = shard;
    if platform == sysdig::PLATFORM
        && let Some(binding) = reached.sysdig.get(tenant_key(&peer.tenant)).cloned()
    {
        reached
            .sysdig
            .insert(tenant_key(tenant).to_owned(), binding);
    }
    reached
        .platforms
        .entry(platform.to_owned())
        .or_default()
        .insert(tenant_key(tenant).to_owned(), id);
    reached
}

/// Whether *table* accepts `RELEASE`: it names the strategy, or names none.
#[must_use]
pub fn accepts_release(table: &Tenant) -> bool {
    plan::Tenant::from_config(table)
        .strategies
        .contains(&StatusStrategy::Release)
}

/// `None` when a part tells the backends of *a* and *b* apart; else whether
/// every part shows them to be one.
fn one_backend<'p>(
    parts: impl Iterator<Item = &'p Part>,
    a: &Tenant,
    b: &Tenant,
    env: Env<'_>,
) -> Option<bool> {
    let mut certain = true;
    for part in parts {
        match compare(*part, a, b, env) {
            Compared::Same => {}
            Compared::Open => certain = false,
            Compared::Apart => return None,
        }
    }
    Some(certain)
}

/// What one part says of two tenants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Compared {
    Same,
    /// It does not tell.
    Open,
    Apart,
}

/// A setup value as this run reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Read {
    Value(String),
    /// Left out, `null` or blank.
    Missing,
    /// `$NAME`, whose variable this run does not set.
    Unset(String),
}

fn read(table: &Tenant, name: &str, env: Env<'_>) -> Read {
    let text = match table.setup.get(name) {
        None | Some(Json::Null) => return Read::Missing,
        Some(value) => value
            .as_str()
            .map_or_else(|| value.to_text(), str::to_owned),
    };
    let set = |name: &str| env(name).filter(|value| !value.trim().is_empty());
    let value = if let Some(variable) = env_reference(&text) {
        match set(variable) {
            Some(value) => value,
            None => return Read::Unset(variable.to_owned()),
        }
    } else {
        // `$text` read from the variable `text`, as the connectors do.
        text.strip_prefix('$').and_then(set).unwrap_or(text)
    };
    if value.trim().is_empty() {
        Read::Missing
    } else {
        Read::Value(value.trim().to_owned())
    }
}

fn compare(part: Part, a: &Tenant, b: &Tenant, env: Env<'_>) -> Compared {
    let both = |name: &str| (read(a, name, env), read(b, name, env));
    match part {
        Part::Address(name) => match both(name) {
            (Read::Value(a), Read::Value(b)) => told(address(&a) == address(&b)),
            other => unread(&other),
        },
        Part::Name(name, default) => {
            let or_default = |value: Read| match (value, default) {
                (Read::Missing, Some(default)) => Read::Value(default.to_owned()),
                (value, _) => value,
            };
            let (a, b) = both(name);
            match (or_default(a), or_default(b)) {
                (Read::Value(a), Read::Value(b)) => told(a.eq_ignore_ascii_case(&b)),
                other => unread(&other),
            }
        }
        Part::Scope(name) => {
            let zero = |value: Read| match value {
                Read::Value(id) if id == "0" => Read::Missing,
                value => value,
            };
            let (a, b) = both(name);
            match (zero(a), zero(b)) {
                (Read::Value(a), Read::Value(b)) => told(a.eq_ignore_ascii_case(&b)),
                (Read::Missing, Read::Missing) => Compared::Same,
                (Read::Value(_), Read::Missing) | (Read::Missing, Read::Value(_)) => {
                    Compared::Apart
                }
                other => unread(&other),
            }
        }
        Part::Customer(name) => match both(name) {
            (Read::Value(a), Read::Value(b)) => told(customer(&a) == customer(&b)),
            other => unread(&other),
        },
        Part::Directory(name) => match both(name) {
            (Read::Value(a), Read::Value(b)) if a.eq_ignore_ascii_case(&b) => Compared::Same,
            (Read::Value(a), Read::Value(b)) if is_uuid(&a) && is_uuid(&b) => Compared::Apart,
            (Read::Value(_), Read::Value(_)) => Compared::Open,
            other => unread(&other),
        },
        Part::Login(name) => match both(name) {
            (Read::Value(a), Read::Value(b)) if a == b => Compared::Same,
            (Read::Value(_), Read::Value(_)) => Compared::Open,
            other => unread(&other),
        },
        Part::ExabeamApi => api(both("region"), both("api_url"), |region, url| {
            (region.is_some() || url.is_some())
                .then(|| exabeam_base_url(region.unwrap_or_default(), url))
        }),
        Part::DatadogApi => api(both("site"), both("api_url"), datadog_base_url),
    }
}

/// Two APIs, each a region's (*named*) or an address in its place
/// (*addresses*), as *base* builds them. An address beside a region that
/// differ may be a proxy to it, so it tells nothing. Two unread APIs are one
/// only when one variable stands for the same setting in both.
fn api(
    named: (Read, Read),
    addresses: (Read, Read),
    base: impl Fn(Option<&str>, Option<&str>) -> Option<String>,
) -> Compared {
    let one = |named: &Read, url: &Read| -> Result<(bool, Option<String>), (bool, String)> {
        match (named, url) {
            (_, Read::Value(url)) => Ok((true, base(None, Some(url)))),
            (_, Read::Unset(variable)) => Err((true, variable.clone())),
            (Read::Unset(variable), Read::Missing) => Err((false, variable.clone())),
            (Read::Value(named), Read::Missing) => {
                Ok((false, base(Some(named.to_ascii_lowercase().as_str()), None)))
            }
            (Read::Missing, Read::Missing) => Ok((false, base(None, None))),
        }
    };
    match (one(&named.0, &addresses.0), one(&named.1, &addresses.1)) {
        (Ok((a_is_address, Some(a))), Ok((b_is_address, Some(b)))) => {
            if address(&a) == address(&b) {
                Compared::Same
            } else if a_is_address == b_is_address {
                Compared::Apart
            } else {
                Compared::Open
            }
        }
        (Err(a), Err(b)) if a == b => Compared::Same,
        _ => Compared::Open,
    }
}

/// Two values of which one at least was not read: one variable unset is one
/// value, whatever it is.
fn unread(values: &(Read, Read)) -> Compared {
    match values {
        (Read::Unset(a), Read::Unset(b)) if a == b => Compared::Same,
        _ => Compared::Open,
    }
}

const fn told(same: bool) -> Compared {
    if same {
        Compared::Same
    } else {
        Compared::Apart
    }
}

/// An address as two are compared: [`console_key`]'s, `https` when it names
/// no scheme (Splunk's `url` is a host).
fn address(url: &str) -> String {
    if url.contains("://") {
        console_key(url)
    } else {
        console_key(&format!("https://{url}"))
    }
}

/// A CID as two are compared: in lower case, without its `-NN` checksum.
fn customer(id: &str) -> String {
    let id = id.to_ascii_lowercase();
    match id.split_once('-') {
        Some((cid, checksum)) if checksum.len() == 2 => cid.to_owned(),
        _ => id,
    }
}

fn is_uuid(text: &str) -> bool {
    canonical(text).is_some()
}

#[cfg(test)]
mod tests;
