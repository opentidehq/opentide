//! `exclusions.toml` (`exclusions.policy::1.0`, exclusions 1.0, "The file"):
//! the workspace's `[[exclusions]]` and `[settings]`, read from the
//! configuration layers.
//!
//! The file is not part of the resolved tree: `[settings]` merge key by key
//! and `[[exclusions]]` merge by `name`, a later layer's entry replacing an
//! earlier one whole, in place, as `backtest.toml`'s arrays do. [`read_layers`]
//! is the one reader: `validate`, the deploy compile and change selection all
//! call it. A file with any error is faulty, and what a faulty file excludes
//! is not known: the deploy then fails closed.
//!
//! Verus: out of scope (rule 3): finite checks of keys and names, each tested

use std::borrow::Cow;

use indexmap::IndexMap;
use schemars::{JsonSchema, Schema, SchemaGenerator, json_schema};
use serde::Serialize;

use super::backtest::{NonBlank, RuleUuid};
use super::errors::model_errors;
use super::modifiers::Guard;
use super::{Severity, merge, toml};
use crate::FromNode;
use crate::error::{ErrorKind, ExpectedType, ValueRule};
use crate::from_node::{Context, Shape};
use crate::objects::platform::Exclusion;
use crate::objects::platform::exclusion::{self, Condition};
use crate::platforms::PlatformId;
use crate::tree::{Node, Value};

/// The file's name in a configuration folder.
pub const FILE: &str = "exclusions.toml";

/// The contract `schema` may name.
pub const SCHEMA_ID: &str = "exclusions.policy::1.0";

/// `max_lifetime` when no layer sets it.
pub const DEFAULT_MAX_LIFETIME_DAYS: i32 = 365;

/// `warn_before` when no layer sets it.
pub const DEFAULT_WARN_BEFORE_DAYS: i32 = 14;

const INVALID: &str = opentide_core::codes::EXCLUSION_INVALID;

/// A whole number of days, `<n>d`, from 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct Days(pub i32);

impl FromNode for Days {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let days = node
            .as_str()
            .and_then(|text| text.strip_suffix('d'))
            .filter(|digits| digits.bytes().all(|byte| byte.is_ascii_digit()))
            .and_then(|digits| digits.parse::<i32>().ok())
            .filter(|days| *days >= 1);
        if days.is_none() {
            cx.error(
                ErrorKind::InvalidValue(ValueRule::PatternMismatch),
                "expected a whole number of days from 1, such as \"14d\"",
                node,
            );
        }
        days.map(Self)
    }

    fn shape() -> Shape {
        Shape::String
    }
}

impl JsonSchema for Days {
    fn schema_name() -> Cow<'static, str> {
        "ExclusionDays".into()
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({"type": "string", "pattern": "^0*[1-9][0-9]*d$"})
    }
}

/// `expires`: a TOML date or a string, `YYYY-MM-DD`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct LastDay(pub String);

impl FromNode for LastDay {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let text = match node.value() {
            Value::Str(text) | Value::Datetime(text) => Some(text),
            _ => None,
        };
        let text = text.filter(|text| exclusion::date(text).is_some());
        if text.is_none() {
            cx.error(
                ErrorKind::InvalidType(ExpectedType::String),
                "expected a date, such as 2027-01-15",
                node,
            );
        }
        text.map(|text| Self(text.to_owned()))
    }

    fn shape() -> Shape {
        Shape::String
    }
}

impl JsonSchema for LastDay {
    fn schema_name() -> Cow<'static, str> {
        "ExclusionLastDay".into()
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({"type": "string", "format": "date"})
    }
}

/// `[settings]`.
#[derive(Debug, Clone, Default, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct SettingsTable {
    /// The longest `expires` of an entry may lie ahead; `365d` when unset.
    #[serde(default)]
    pub max_lifetime: Option<Days>,
    /// When an entry starts to be listed as expiring; `14d` when unset.
    #[serde(default)]
    pub warn_before: Option<Days>,
}

/// `[exclusions.conditions]`: which rules, tenants and statuses an entry
/// reaches. All given conditions hold; `rules` or `flags` is required.
#[derive(Debug, Clone, Default, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct ConditionsTable {
    /// The rule's `metadata.uuid` is listed.
    #[serde(default)]
    pub rules: Option<Vec<RuleUuid>>,
    /// The block's `flags` share an item with the list.
    #[serde(default)]
    pub flags: Option<Vec<NonBlank>>,
    /// The tenant is listed.
    #[serde(default)]
    pub tenants: Option<Vec<NonBlank>>,
    /// The block's `status` is listed.
    #[serde(default)]
    pub status: Option<Vec<NonBlank>>,
}

/// One `[[exclusions]]` entry.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct EntryTable {
    /// Unique in the file, and across the file and a rule it targets.
    #[schemars(extend("pattern" = exclusion::NAME_PATTERN))]
    pub name: NonBlank,
    /// Why the matches are expected. Never sent to a platform.
    pub reason: NonBlank,
    /// The team or person accountable.
    pub owner: NonBlank,
    /// The last day it applies, inclusive, in UTC. Required.
    #[serde(default)]
    pub expires: Option<LastDay>,
    /// A URL or key of the decision.
    #[serde(default)]
    pub ticket: Option<String>,
    /// `false` keeps the entry without applying it.
    #[serde(default)]
    pub enabled: Option<bool>,
    /// Which rules, tenants and statuses it reaches.
    #[serde(default)]
    pub conditions: Option<ConditionsTable>,
    /// Per platform id, the conditions that must all hold. The entry applies
    /// to exactly these platforms.
    #[serde(rename = "match")]
    pub r#match: IndexMap<String, Vec<Condition>>,
}

/// One `exclusions.toml` file.
#[derive(Debug, Clone, Default, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct ExclusionsConfiguration {
    /// The contract, `exclusions.policy::1.0`, when named.
    #[serde(default)]
    pub schema: Option<String>,
    /// The durations.
    #[serde(default)]
    pub settings: Option<SettingsTable>,
    /// The exclusions.
    #[serde(default)]
    pub exclusions: Vec<EntryTable>,
}

/// The durations the layers leave.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Settings {
    /// `max_lifetime`, in days.
    pub max_lifetime_days: i32,
    /// `warn_before`, in days.
    pub warn_before_days: i32,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            max_lifetime_days: DEFAULT_MAX_LIFETIME_DAYS,
            warn_before_days: DEFAULT_WARN_BEFORE_DAYS,
        }
    }
}

/// An entry's `match` for one platform.
#[derive(Debug, Clone, PartialEq)]
pub struct PlatformMatch {
    /// The conditions, read.
    pub conditions: Vec<Condition>,
    /// The list as written, which the record's digest covers.
    pub written: serde_json::Value,
}

/// One entry of the file.
#[derive(Debug, Clone, PartialEq)]
pub struct WorkspaceExclusion {
    /// The layer it is in, and its index in that file's `exclusions`.
    pub place: (usize, usize),
    /// `name`.
    pub name: String,
    /// `reason`.
    pub reason: String,
    /// `owner`.
    pub owner: String,
    /// `expires`.
    pub expires: Option<String>,
    /// `ticket`.
    pub ticket: Option<String>,
    /// `enabled`.
    pub enabled: bool,
    /// `conditions.rules`.
    pub rules: Option<Vec<String>>,
    /// `conditions.flags`.
    pub flags: Option<Vec<String>>,
    /// `conditions.tenants`.
    pub tenants: Option<Vec<String>>,
    /// `conditions.status`.
    pub status: Option<Vec<String>>,
    /// `match`, by platform id.
    pub platforms: IndexMap<String, PlatformMatch>,
}

impl WorkspaceExclusion {
    /// Whether the entry targets the block of `platform` of rule `uuid` with
    /// this `status` and these `flags`: its `match` has the platform, and its
    /// `rules`, `flags` and `status` conditions hold. The guard is the
    /// modifiers' ([`Guard`]); which tenants it reaches is
    /// [`Exclusion::tenants`]'s to say.
    pub fn targets(&self, uuid: &str, platform: &str, status: &str, flags: &[String]) -> bool {
        let guard = Guard::When {
            status: self.status.clone(),
            tenants: None,
            flags: self.flags.clone(),
        };
        self.platforms.contains_key(platform)
            && self
                .rules
                .as_ref()
                .is_none_or(|rules| rules.iter().any(|rule| rule.eq_ignore_ascii_case(uuid)))
            && guard.holds(status, "", flags)
    }

    /// The entry as `platform`'s compiler reads one, when `match` has it.
    pub fn on(&self, platform: &str) -> Option<Exclusion> {
        let found = self.platforms.get(platform)?;
        Some(Exclusion {
            name: self.name.clone(),
            reason: self.reason.clone(),
            owner: self.owner.clone(),
            expires: self.expires.clone(),
            ticket: self.ticket.clone(),
            enabled: self.enabled,
            tenants: self.tenants.clone(),
            r#match: Some(found.conditions.clone()),
            raw: None,
            r#let: None,
        })
    }
}

/// One finding of the files alone.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileIssue {
    /// `exclusion_*`.
    pub code: &'static str,
    /// The sentence.
    pub message: String,
    /// The layer it is in.
    pub layer: usize,
    /// The key path in that layer's file.
    pub path: Vec<String>,
}

/// The file across the configuration layers.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct WorkspaceExclusions {
    /// `[settings]`.
    pub settings: Settings,
    /// `[[exclusions]]`, merged by name.
    pub entries: Vec<WorkspaceExclusion>,
    /// The errors: with any, the file is faulty.
    pub issues: Vec<FileIssue>,
    /// The file of each layer, as messages show it.
    pub files: Vec<String>,
}

impl WorkspaceExclusions {
    /// The faults as one sentence, `None` for a file with none.
    pub fn fault(&self) -> Option<String> {
        let found: Vec<String> = self
            .issues
            .iter()
            .map(|issue| format!("{}: {}", issue.code, issue.message))
            .collect();
        (!found.is_empty()).then(|| format!("{FILE}: {}", found.join("; ")))
    }
}

/// Reads the layers, each `(file as shown, its text)`, the workspace's before
/// the parent instance's.
pub fn read_layers<'a>(
    layers: impl IntoIterator<Item = (&'a str, &'a str)>,
) -> WorkspaceExclusions {
    let mut read = WorkspaceExclusions::default();
    for (layer, (file, text)) in layers.into_iter().enumerate() {
        read.files.push(file.to_owned());
        match toml::parse(text.trim_start_matches('\u{feff}')) {
            Ok(document) => read_layer(document.node(), layer, &mut read),
            Err(error) => read.issues.push(FileIssue {
                code: INVALID,
                message: format!("Not valid TOML: {}.", error.message.trim_end_matches('.')),
                layer,
                path: Vec::new(),
            }),
        }
    }
    read
}

/// [`read_layers`] of parsed documents, in order.
pub fn read_documents(documents: &[Node<'_>]) -> WorkspaceExclusions {
    let mut read = WorkspaceExclusions::default();
    for (layer, document) in documents.iter().enumerate() {
        read_layer(*document, layer, &mut read);
    }
    read
}

fn issue(code: &'static str, layer: usize, path: &[&str], message: String) -> FileIssue {
    FileIssue {
        code,
        message,
        layer,
        path: path.iter().map(|part| (*part).to_owned()).collect(),
    }
}

/// `[[exclusions]] #2` or `[settings]`, then the key inside it.
fn place(path: &[String]) -> String {
    match path {
        [array, index, rest @ ..] if array == "exclusions" => {
            let at = index.parse::<usize>().map_or(0, |index| index + 1);
            let key = if rest.is_empty() {
                String::new()
            } else {
                format!(" {}", rest.join("."))
            };
            format!("[[exclusions]] #{at}{key}")
        }
        [] => "the file".to_owned(),
        _ => path.join("."),
    }
}

fn read_layer(document: Node<'_>, layer: usize, read: &mut WorkspaceExclusions) {
    let before = read.issues.len();
    let mut cx = Context::new();
    let model = ExclusionsConfiguration::from_node(document, &mut cx);
    for error in model_errors(&cx.into_errors()) {
        let code = match error.kind {
            ErrorKind::Constraint(code) => code,
            _ => INVALID,
        };
        let at = place(&error.path);
        let message = match (error.kind, error.path.split_last()) {
            (ErrorKind::UnknownKey, Some((key, within))) => {
                format!("{}: unknown key `{key}`.", place(within))
            }
            (ErrorKind::Missing, Some((key, within))) => {
                format!("{}: `{key}` is required.", place(within))
            }
            _ => format!("{at}: {}.", error.message.trim_end_matches('.')),
        };
        read.issues.push(FileIssue {
            code,
            message,
            layer,
            path: error.path,
        });
    }
    let Some(model) = model.filter(|_| read.issues.len() == before) else {
        return;
    };
    if model
        .schema
        .as_deref()
        .is_some_and(|schema| schema != SCHEMA_ID)
    {
        read.issues.push(issue(
            INVALID,
            layer,
            &["schema"],
            format!("`schema`, when set, is {SCHEMA_ID:?}."),
        ));
    }
    if let Some(settings) = &model.settings {
        if let Some(days) = settings.max_lifetime {
            read.settings.max_lifetime_days = days.0;
        }
        if let Some(days) = settings.warn_before {
            read.settings.warn_before_days = days.0;
        }
    }
    let written = document.get("exclusions").and_then(Node::items);
    let mut names: Vec<String> = Vec::new();
    for (index, entry) in model.exclusions.into_iter().enumerate() {
        let node = written.as_ref().and_then(|items| items.get(index));
        let at = index.to_string();
        let name = entry.name.0.clone();
        if names.contains(&name) {
            read.issues.push(issue(
                opentide_core::codes::EXCLUSION_DUPLICATE,
                layer,
                &["exclusions", &at, "name"],
                format!("exclusion `{name}` is written twice in this file."),
            ));
        }
        names.push(name);
        let Some(found) = entry_of(entry, node, (layer, index), &mut read.issues) else {
            continue;
        };
        match read
            .entries
            .iter_mut()
            .find(|known| known.name == found.name)
        {
            Some(slot) => *slot = found,
            None => read.entries.push(found),
        }
    }
}

/// The platforms of an entry's `match`, each with its conditions checked and
/// kept as written.
fn platforms_of(
    written: IndexMap<String, Vec<Condition>>,
    node: Option<Node<'_>>,
    fault: &mut impl FnMut(&'static str, &[&str], String),
) -> IndexMap<String, PlatformMatch> {
    let mut platforms = IndexMap::new();
    for (platform, list) in written {
        if PlatformId::parse(&platform).is_none() {
            fault(
                INVALID,
                &["match", &platform],
                format!("`match` has no platform `{platform}`."),
            );
        }
        if list.is_empty() {
            fault(
                INVALID,
                &["match", &platform],
                "`match` needs at least one condition.".to_owned(),
            );
        }
        if exclusion::is_kql(&platform) {
            for (position, condition) in list.iter().enumerate() {
                if !exclusion::is_kql_field(&condition.field) {
                    fault(
                        opentide_core::codes::EXCLUSION_FIELD,
                        &["match", &platform, &position.to_string(), "field"],
                        format!("{:?} is not a KQL field.", condition.field),
                    );
                }
            }
        }
        let written = node
            .and_then(|node| node.get("match")?.get(&platform))
            .map_or(serde_json::Value::Null, merge::to_json);
        platforms.insert(
            platform,
            PlatformMatch {
                conditions: list,
                written,
            },
        );
    }
    platforms
}

/// The entry, with the checks the model cannot state.
fn entry_of(
    entry: EntryTable,
    node: Option<Node<'_>>,
    at: (usize, usize),
    issues: &mut Vec<FileIssue>,
) -> Option<WorkspaceExclusion> {
    let (layer, index) = at;
    let index = index.to_string();
    let name = entry.name.0;
    let before = issues.len();
    let mut fault = |code, key: &[&str], message: String| {
        let mut path = vec!["exclusions", index.as_str()];
        path.extend_from_slice(key);
        issues.push(issue(
            code,
            layer,
            &path,
            format!("exclusion `{name}`: {message}"),
        ));
    };
    if !exclusion::is_name(&name) {
        fault(
            INVALID,
            &["name"],
            format!("`name` must match {}.", exclusion::NAME_PATTERN),
        );
    }
    if entry.expires.is_none() {
        fault(
            opentide_core::codes::EXCLUSION_MISSING_EXPIRY,
            &[],
            "an entry of the file needs `expires` (YYYY-MM-DD).".to_owned(),
        );
    }
    let conditions = entry.conditions.unwrap_or_default();
    if conditions.rules.is_none() && conditions.flags.is_none() {
        fault(
            opentide_core::codes::EXCLUSION_TARGETS,
            &["conditions"],
            "`conditions` needs `rules` or `flags`: an entry names the rules it is for.".to_owned(),
        );
    }
    let rules: Option<Vec<String>> = conditions
        .rules
        .map(|list| list.into_iter().map(|item| item.0).collect());
    let strings = |list: Option<Vec<NonBlank>>| {
        list.map(|list| list.into_iter().map(|item| item.0).collect::<Vec<_>>())
    };
    let flags = strings(conditions.flags);
    let tenants = strings(conditions.tenants);
    let status = strings(conditions.status);
    for (key, list) in [
        ("rules", &rules),
        ("flags", &flags),
        ("tenants", &tenants),
        ("status", &status),
    ] {
        if list.as_ref().is_some_and(Vec::is_empty) {
            fault(
                INVALID,
                &["conditions", key],
                format!("an empty `{key}` list reaches nothing."),
            );
        }
    }
    if entry.r#match.is_empty() {
        fault(
            INVALID,
            &["match"],
            "`match` names at least one platform.".to_owned(),
        );
    }
    let platforms = platforms_of(entry.r#match, node, &mut fault);
    (issues.len() == before).then_some(WorkspaceExclusion {
        place: at,
        name,
        reason: entry.reason.0,
        owner: entry.owner.0,
        expires: entry.expires.map(|day| day.0),
        ticket: entry.ticket,
        enabled: entry.enabled.unwrap_or(true),
        rules,
        flags,
        tenants,
        status,
        platforms,
    })
}

/// The findings of `documents`, as a configuration text's.
pub fn findings(documents: &[Node<'_>], checked: usize, path: &str) -> Vec<super::Finding> {
    read_documents(documents)
        .issues
        .into_iter()
        .map(|found| {
            super::Finding::new(
                found.code,
                Severity::Error,
                if found.layer == checked {
                    found.path
                } else {
                    Vec::new()
                },
                found.message,
                Some(path),
            )
        })
        .collect()
}

/// The layers of `folders`' files, for [`read_layers`].
pub(super) fn of_folders<'a>(
    folders: impl IntoIterator<Item = &'a super::resolve::Folder>,
) -> WorkspaceExclusions {
    let layers: Vec<(String, &str)> = folders
        .into_iter()
        .filter_map(|folder| {
            let (_, text) = folder.files.iter().find(|(path, _)| path == FILE)?;
            Some((format!("{}/{FILE}", folder.path), text.as_str()))
        })
        .collect();
    read_layers(layers.iter().map(|(file, text)| (file.as_str(), *text)))
}

#[cfg(test)]
mod tests;
