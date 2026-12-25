//! The resolved configuration as the compiler and the deploy hold it: typed,
//! read once (#2494).
//!
//! `opentide-schema` resolves the workspace's configuration files into one
//! tree (`deployment`, `platforms.<id>`, ...). [`Config::from_tree`] reads the
//! parts a compile and a deploy use from it, each key through `Deserialize`,
//! so a file that holds a key of the wrong type is refused when the
//! configuration is loaded, naming the file and the key
//! ([`ConfigError`]), not by whichever reader first trips on it.
//!
//! What is read is the structure the readers rely on:
//!
//! - `deployment.toml`: `[deployment] max_changed_rules` and `[promotion]`;
//! - each platform file: `[platform] enabled`, the `[[tenants]]` (`name`,
//!   `strategies`, `manual` and `setup`) and the `[[modifiers]]`.
//!
//! `setup` stays an open document ([`Tenant::setup`]) and a modifier stays a
//! document applied to rule data ([`crate::modifiers`]), so a platform's own
//! keys and a plugin's reach their reader as written.
//!
//! A key no model names reaches no reader, so no reader can report it (#5167):
//! a misspelt `strategies` would open a staging tenant to a production run. So
//! [`Config::from_resolved`], which every command that reaches a tenant loads,
//! also holds `deployment.toml` and the platform files to the full models of
//! `validate --check configuration` and refuses their first unknown key. A
//! missing key or a value the model refuses is left to what reads it, which
//! names it. [`Config::lenient`] is for a caller whose findings stand beside
//! that check's.
//!
//! A platform file that is not enabled is not read strictly: one with a key of
//! the wrong type is left out (the platform is off, as it would be without the
//! file), so a run on another platform is not stopped by it. `validate`'s
//! `configuration` check still reports it, and [`Config::for_platform`], for a
//! command that names one platform, on or off, refuses it. `[platform]` itself
//! and the names of the tables are always held to the model: a misspelt `enabled`
//! turns a platform off.

use indexmap::IndexMap;
use serde::Deserialize;

use crate::json::{Json, Object};
use crate::modifiers::Modifiers;
use opentide_schema::configuration::checks;
use opentide_schema::configuration::codes::{BACKTEST_UNKNOWN_KEY, SCHEMA_VALIDATION, UNKNOWN_KEY};
use opentide_schema::configuration::modifiers as spec;
use opentide_schema::configuration::resolve::Resolved;
use opentide_schema::configuration::{Finding, Severity};
use opentide_schema::platforms::PlatformId;

/// A configuration that does not load: the file and the key that are wrong
/// and what is wrong with the value.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{file}: {key}: {message}")]
pub struct ConfigError {
    /// The diagnostic code: the one `opentide validate` reports the same
    /// fault under (`schema_validation`, or a modifier's code).
    pub code: &'static str,
    /// The file, as `opentide validate` names it (`deployment.toml`,
    /// `platforms/splunk.toml`).
    pub file: String,
    /// The key, from the file's root (`tenants.1.setup`).
    pub key: String,
    /// What is wrong with the value.
    pub message: String,
}

impl ConfigError {
    /// The diagnostic code every command reports it under: the one of
    /// `opentide validate`'s check for the same fault.
    pub fn code(&self) -> &'static str {
        self.code
    }
}

/// The `strategies` of a tenant, as the file holds them (`Strategies` of
/// `opentide-schema`: a list, or one strategy).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Strategies {
    /// The tenant sets none: it accepts every deployable strategy.
    #[default]
    Unset,
    /// One strategy, as `strategies = "PREVIEW"`: that strategy alone.
    One(String),
    /// A list.
    List(Vec<String>),
}

/// One `[[tenants]]` entry of a platform file.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Tenant {
    /// `name`: what a rule's platform block lists under `tenants`.
    pub name: String,
    /// `description`: what the tenant is; empty when it has none.
    pub description: String,
    /// `strategies`.
    pub strategies: Strategies,
    /// `manual`: only rules that list the tenant reach it.
    pub manual: bool,
    /// `setup`, as the file holds it: connection settings, open (a
    /// platform's own keys, a plugin's); [`Json::Null`] when the tenant has
    /// none.
    pub setup: Json,
    /// `[tenants.backtest]`, as the file holds it: the credentials a backtest
    /// reads in place of `setup`'s and, for Datadog, `native_jobs`;
    /// [`Json::Null`] when the tenant has none. Only a backtest reads it.
    pub backtest: Json,
}

impl Tenant {
    /// A tenant read from its table, as it is under `platforms.<id>.tenants`
    /// (the configuration's JSON), for a caller that builds one outside a
    /// configuration file: a `name` it leaves out is empty.
    ///
    /// # Errors
    ///
    /// [`ConfigError`] (file `<tenant>`) when a key has the wrong type.
    pub fn from_json(table: &Json) -> Result<Self, ConfigError> {
        tenant("<tenant>", "", table, false)
    }

    /// A `setup` value at `key`, unless it is absent or `null`.
    pub fn setup_value(&self, key: &str) -> Option<&Json> {
        self.setup.get(key).filter(|value| !value.is_null())
    }
}

/// `[promotion]` of `deployment.toml`.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Promotion {
    /// `enabled`.
    pub enabled: bool,
    /// `promotion_target`, as set: a status name, or whatever else the file
    /// holds (an event reports it when the target is not a configured
    /// status); [`Json::Null`] when unset.
    pub target: Json,
}

/// One `[[statuses]]` entry of `deployment.toml`, as the file holds it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Status {
    /// `name`.
    pub name: String,
    /// `description`; empty when the file sets none.
    pub description: String,
    /// `strategy`, as written: the name of a [`crate::strategy::StatusStrategy`]
    /// or something `opentide validate` reports.
    pub strategy: String,
}

/// What a compile and a deploy read of `deployment.toml`.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Deployment {
    /// `default_responders`: who a generated page names as the default
    /// responders; empty when the file sets none.
    pub default_responders: String,
    /// The `[[statuses]]` that have a `name` and a `strategy` of text, in
    /// file order. An entry without them is left out: `validate` reports it.
    pub statuses: Vec<Status>,
    /// `[deployment] max_changed_rules`, when the file sets it.
    pub max_changed_rules: Option<u64>,
    /// `[promotion]`.
    pub promotion: Promotion,
}

/// One platform file (`platforms/<id>.toml`).
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Platform {
    /// `[platform] enabled`.
    pub enabled: bool,
    /// `[platform] name`: the platform's display name, when the file sets
    /// one.
    pub name: Option<String>,
    /// The `[[tenants]]`, in the file's order.
    pub tenants: Vec<Tenant>,
    /// The `[[modifiers]]`, read and checked against the platform's block
    /// model ([`crate::modifiers`]).
    pub modifiers: Modifiers,
}

/// The resolved configuration, typed.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Config {
    /// `deployment.toml`.
    pub deployment: Deployment,
    /// The platform files by identifier, in the tree's order.
    pub platforms: IndexMap<String, Platform>,
    /// `exclusions.toml` across the configuration layers.
    pub exclusions: std::sync::Arc<opentide_schema::configuration::exclusions::WorkspaceExclusions>,
    /// The event source of each rule in the Sysdig tenants' snapshots, which a
    /// tuning's exclusions are compiled with.
    pub sysdig_rule_sources: std::sync::Arc<opentide_core::sysdig::RuleSources>,
}

impl Config {
    /// The configuration of the resolved tree `tree` (its JSON).
    ///
    /// A key that is missing is the default; a key the model does not name
    /// is not read.
    ///
    /// # Errors
    ///
    /// [`ConfigError`] for the first key of the wrong type, in the order
    /// `deployment.toml`, then the platform files.
    pub fn from_tree(tree: &Json) -> Result<Self, ConfigError> {
        let mut config = Self::default();
        if let Some(file) = tree.get("deployment") {
            config.deployment = deployment(file)?;
        }
        if let Some(Json::Object(platforms)) = tree.get("platforms") {
            let statuses = statuses(&config.deployment);
            for (id, file) in platforms {
                match platform(id, file, &statuses) {
                    Ok(read) => {
                        config.platforms.insert(id.clone(), read);
                    }
                    // A platform that is not enabled is not deployed to: its
                    // file is `opentide validate`'s to report, and it does not
                    // stop a run on another platform.
                    Err(error)
                        if enabled_in(file)
                            || error.key.is_empty()
                            || error.key.starts_with("platform") =>
                    {
                        return Err(error);
                    }
                    Err(_) => {}
                }
            }
        }
        Ok(config)
    }

    /// The configuration of a resolved workspace, for a run: a key no model
    /// names stops it, as a value of the wrong type does.
    ///
    /// # Errors
    ///
    /// [`ConfigError`] as [`Config::from_tree`], then for the first unknown key
    /// of `deployment.toml` or an enabled platform's file. Of the file of a
    /// platform that is off, only the tables and `[platform]` count.
    pub fn from_resolved(resolved: &Resolved) -> Result<Self, ConfigError> {
        let config = Self::lenient(resolved)?;
        refuse(resolved, |file, issue| {
            file == DEPLOYMENT_FILE
                || platform_of(file).is_some_and(|id| {
                    // Off, a file says so in `[platform]`: a misspelt key
                    // there, or a misspelt table, may be why.
                    resolved.platform_enabled(id)
                        || matches!(issue.field_path.as_slice(), [_])
                        || issue
                            .field_path
                            .first()
                            .is_some_and(|key| key == "platform")
                })
        })?;
        Ok(config)
    }

    /// The configuration of a resolved workspace, for a command that reaches
    /// the tenants of `platform_id` alone, enabled or not, and no rule's status.
    ///
    /// # Errors
    ///
    /// [`ConfigError`] as [`Config::from_tree`], then for the first key of the
    /// platform's own file that has the wrong type, or that no model names.
    pub fn for_platform(resolved: &Resolved, platform_id: &str) -> Result<Self, ConfigError> {
        let config = Self::lenient(resolved)?;
        if config.platform(platform_id).is_none()
            && let Some(file) = resolved.platforms().and_then(|all| all.get(platform_id))
        {
            // Off, and left out for a fault: the fault is why it has no tenant.
            platform(
                platform_id,
                &Json::from_node(file),
                &statuses(&config.deployment),
            )?;
        }
        refuse(resolved, |file, _| platform_of(file) == Some(platform_id))?;
        Ok(config)
    }

    /// The configuration of a resolved workspace, where a key no model names is
    /// passed over: for `validate`, whose `configuration` check reports the key
    /// beside the findings made with this, and for completion.
    ///
    /// # Errors
    ///
    /// [`ConfigError`] as [`Config::from_tree`].
    pub fn lenient(resolved: &Resolved) -> Result<Self, ConfigError> {
        let mut config = Self::from_tree(&Json::from_node(resolved.tree.node()))?;
        config.exclusions = std::sync::Arc::clone(&resolved.exclusions);
        config.sysdig_rule_sources = std::sync::Arc::clone(&resolved.sysdig_rule_sources);
        Ok(config)
    }

    /// The platform's file, when the configuration has one.
    pub fn platform(&self, id: &str) -> Option<&Platform> {
        self.platforms.get(id)
    }

    /// Whether the configuration enables `id`: its
    /// `platforms.<id>.platform.enabled` is `true`. An `enabled` anywhere
    /// else does not count.
    pub fn platform_enabled(&self, id: &str) -> bool {
        self.platform(id).is_some_and(|platform| platform.enabled)
    }

    /// The platform's display name (`[platform] name`) when the file sets a
    /// non-empty one.
    pub fn platform_name(&self, id: &str) -> Option<&str> {
        self.platform(id)
            .and_then(|platform| platform.name.as_deref())
            .filter(|name| !name.is_empty())
    }

    /// The platform's configured tenants, in their order.
    pub fn tenants(&self, id: &str) -> &[Tenant] {
        self.platform(id)
            .map_or(&[][..], |platform| platform.tenants.as_slice())
    }

    /// The platform's `[[modifiers]]`.
    pub fn modifiers(&self, id: &str) -> &Modifiers {
        static NONE: Modifiers = Modifiers::empty();
        self.platform(id)
            .map_or(&NONE, |platform| &platform.modifiers)
    }
}

/// The key of `deployment.toml`.
const DEPLOYMENT_FILE: &str = "deployment.toml";

/// The platform whose file has the key `file` (`platforms/splunk.toml`).
fn platform_of(file: &str) -> Option<&str> {
    file.strip_prefix("platforms/")?.strip_suffix(".toml")
}

/// The names of the configured statuses.
fn statuses(deployment: &Deployment) -> Vec<String> {
    let names = deployment.statuses.iter();
    names.map(|status| status.name.clone()).collect()
}

/// The codes of a key that no reader sees: an unknown one, its code in
/// `[tenants.backtest]`, and that of an entry of a Sysdig tenant's `policies`,
/// which a deploy would leave out.
const UNREAD: [&str; 3] = [
    UNKNOWN_KEY,
    BACKTEST_UNKNOWN_KEY,
    opentide_core::codes::SYSDIG_TENANT_POLICIES,
];

/// Refuses the first key of [`UNREAD`], in what `read` says the caller reads.
fn refuse(resolved: &Resolved, read: impl Fn(&str, &Finding) -> bool) -> Result<(), ConfigError> {
    for (file, issue) in resolved.document_issues() {
        let unread = UNREAD.into_iter().find(|code| *code == issue.code);
        if let Some(code) = unread
            && issue.severity == Severity::Error
            && read(&file, &issue)
        {
            return Err(ConfigError {
                code,
                file,
                key: issue.field_path.join("."),
                message: issue.message,
            });
        }
    }
    Ok(())
}

/// Whether the platform file `file` enables its platform, read as the
/// readers always read it: `platform.enabled` is the boolean `true`.
fn enabled_in(file: &Json) -> bool {
    file.get("platform")
        .and_then(|identity| identity.get("enabled"))
        .is_some_and(Json::is_true)
}

/// `value` read as `T`, or the error naming `file` and `key`.
fn read<'de, T: Deserialize<'de>>(
    file: &str,
    key: &str,
    value: &'de Json,
) -> Result<T, ConfigError> {
    T::deserialize(value).map_err(|error| ConfigError {
        code: SCHEMA_VALIDATION,
        file: file.to_owned(),
        key: key.to_owned(),
        message: error.to_string(),
    })
}

/// The member `name` of `table`, unless absent or `null` (TOML has no
/// `null`; a file read as JSON never holds one for a key it sets).
fn member<'j>(table: &'j Object, name: &str) -> Option<&'j Json> {
    table.get(name).filter(|value| !value.is_null())
}

/// `table` as an object, or the error naming `key`.
fn object<'j>(file: &str, key: &str, table: &'j Json) -> Result<&'j Object, ConfigError> {
    table.as_object().ok_or_else(|| ConfigError {
        code: SCHEMA_VALIDATION,
        file: file.to_owned(),
        key: key.to_owned(),
        message: format!("expected a table, found {}", describe(table)),
    })
}

/// A value's kind, as a message names it.
fn describe(value: &Json) -> &'static str {
    match value {
        Json::Null => "null",
        Json::Bool(_) => "a boolean",
        Json::Int(_) | Json::UInt(_) => "an integer",
        Json::Float(_) => "a float",
        Json::Str(_) => "a string",
        Json::Array(_) => "an array",
        Json::Object(_) => "a table",
    }
}

/// `prefix` and `name`, joined as a key.
fn path(prefix: &str, name: &str) -> String {
    if prefix.is_empty() {
        name.to_owned()
    } else {
        format!("{prefix}.{name}")
    }
}

fn deployment(file: &Json) -> Result<Deployment, ConfigError> {
    const FILE: &str = DEPLOYMENT_FILE;
    let table = object(FILE, "", file)?;
    let mut out = Deployment::default();
    if let Some(value) = member(table, "default_responders") {
        out.default_responders = read(FILE, "default_responders", value)?;
    }
    if let Some(Json::Array(entries)) = member(table, "statuses") {
        out.statuses = entries
            .iter()
            .filter_map(|entry| {
                Some(Status {
                    name: entry.get("name")?.as_str()?.to_owned(),
                    description: entry
                        .get("description")
                        .and_then(Json::as_str)
                        .unwrap_or_default()
                        .to_owned(),
                    strategy: entry.get("strategy")?.as_str()?.to_owned(),
                })
            })
            .collect();
    }
    if let Some(value) = member(table, "deployment") {
        let settings = object(FILE, "deployment", value)?;
        if let Some(limit) = member(settings, "max_changed_rules") {
            out.max_changed_rules = Some(read(FILE, "deployment.max_changed_rules", limit)?);
        }
    }
    if let Some(value) = member(table, "promotion") {
        let promotion = object(FILE, "promotion", value)?;
        if let Some(enabled) = member(promotion, "enabled") {
            out.promotion.enabled = read(FILE, "promotion.enabled", enabled)?;
        }
        if let Some(target) = member(promotion, "promotion_target") {
            out.promotion.target = target.clone();
        }
    }
    Ok(out)
}

/// The platform file `file` of platform `id`; its modifiers' `status`
/// conditions must name one of `statuses` (none known: not checked).
fn platform(id: &str, file: &Json, statuses: &[String]) -> Result<Platform, ConfigError> {
    let name = format!("platforms/{id}.toml");
    let table = object(&name, "", file)?;
    let mut out = Platform::default();
    if let Some(value) = member(table, "platform") {
        let identity = object(&name, "platform", value)?;
        if let Some(enabled) = member(identity, "enabled") {
            out.enabled = read(&name, "platform.enabled", enabled)?;
        }
        if let Some(display) = member(identity, "name") {
            out.name = Some(read(&name, "platform.name", display)?);
        }
    }
    if let Some(value) = member(table, "tenants") {
        let items: Vec<Json> = read(&name, "tenants", value)?;
        for (position, item) in items.iter().enumerate() {
            out.tenants
                .push(tenant(&name, &format!("tenants.{position}"), item, true)?);
        }
        // Every command that reaches a tenant reads it here: a name that is
        // padded or taken stops it before any request (#4684).
        let names = out.tenants.iter().map(|tenant| Some(tenant.name.as_str()));
        if let Some((position, code, message)) =
            checks::tenant_name_faults(names).into_iter().next()
        {
            return Err(ConfigError {
                code,
                file: name,
                key: format!("tenants.{position}.name"),
                message,
            });
        }
    }
    if let Some(value) = member(table, "modifiers") {
        let tenants: Vec<String> = out
            .tenants
            .iter()
            .map(|tenant| tenant.name.clone())
            .collect();
        let (modifiers, findings) = spec::read(
            value,
            spec::Scope {
                platform: PlatformId::parse(id),
                statuses: (!statuses.is_empty()).then_some(statuses),
                tenants: Some(&tenants),
            },
        );
        if let Some(finding) = findings
            .into_iter()
            .find(|finding| finding.severity == opentide_schema::configuration::Severity::Error)
        {
            return Err(ConfigError {
                code: if finding.code == spec::codes::MODIFIER_LEGACY_SYNTAX {
                    spec::codes::MODIFIER_LEGACY_SYNTAX
                } else {
                    spec::codes::MODIFIER_INVALID
                },
                file: name,
                key: finding.field_path.join("."),
                message: finding.message,
            });
        }
        out.modifiers = Modifiers::new(modifiers);
    }
    Ok(out)
}

/// A tenant strategy: `PREVIEW` or `RELEASE`, in any case, spaces around
/// ignored. Several may be written in one string, separated by commas
/// (`"PREVIEW, RELEASE"`), and an empty one is skipped, as `--strategy`
/// reads them ([`crate::strategy::parse_strategies`]).
fn strategy(file: &str, key: &str, text: &str) -> Result<(), ConfigError> {
    let known = |name: &str| {
        ["PREVIEW", "RELEASE"]
            .iter()
            .any(|known| name.eq_ignore_ascii_case(known))
    };
    if text
        .split(',')
        .map(str::trim)
        .all(|name| name.is_empty() || known(name))
    {
        return Ok(());
    }
    Err(ConfigError {
        code: SCHEMA_VALIDATION,
        file: file.to_owned(),
        key: key.to_owned(),
        message: "a tenant strategy must be PREVIEW or RELEASE".to_owned(),
    })
}

fn tenant(file: &str, key: &str, item: &Json, named: bool) -> Result<Tenant, ConfigError> {
    let table = object(file, key, item)?;
    let mut out = Tenant::default();
    match member(table, "name") {
        Some(value) => out.name = read(file, &path(key, "name"), value)?,
        None if !named => {}
        None => {
            return Err(ConfigError {
                code: SCHEMA_VALIDATION,
                file: file.to_owned(),
                key: path(key, "name"),
                message: "missing field".to_owned(),
            });
        }
    }
    if let Some(value) = member(table, "description") {
        out.description = read(file, &path(key, "description"), value)?;
    }
    if let Some(value) = member(table, "strategies") {
        let at = path(key, "strategies");
        out.strategies = match value {
            Json::Str(one) => {
                strategy(file, &at, one)?;
                Strategies::One(one.clone())
            }
            other => {
                let items: Vec<String> = read(file, &at, other)?;
                if items.is_empty() {
                    return Err(ConfigError {
                        code: SCHEMA_VALIDATION,
                        file: file.to_owned(),
                        key: at,
                        message: "a tenant lists at least one strategy".to_owned(),
                    });
                }
                for (position, item) in items.iter().enumerate() {
                    strategy(file, &format!("{at}.{position}"), item)?;
                }
                Strategies::List(items)
            }
        };
    }
    if let Some(value) = member(table, "manual") {
        out.manual = read(file, &path(key, "manual"), value)?;
    }
    if let Some(value) = member(table, "setup") {
        object(file, &path(key, "setup"), value)?;
        out.setup = value.clone();
    }
    if let Some(value) = member(table, "backtest") {
        object(file, &path(key, "backtest"), value)?;
        out.backtest = value.clone();
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
