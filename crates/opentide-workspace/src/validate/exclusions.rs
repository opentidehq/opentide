//! The checks of a rule's `exclusions`, and of `exclusions.toml` against the
//! rules it targets, that take the whole block, the configuration or a date
//! into account (RFC 0025). What an entry's shape alone gets wrong is the
//! block model's (`exclusion_invalid`) or the file's reader's
//! ([`opentide_schema::configuration::exclusions`]); what only the compiled
//! query shows is found by compiling each query the block is deployed as
//! (`compiled_issues`), with [`crate::exclusions`], deploy's compiler. The
//! language server publishes these findings as they are.
//!
//! The dates: `exclusion_lifetime` compares an added or changed `expires` with
//! the head commit's date (`lifetime`), and the
//! warnings `exclusion_expiring` and `exclusion_expired` compare it with
//! today. No date ever makes an entry that was valid an error.
//!
//! Verus: out of scope (rule 3): finite checks of names and dates, tested at their boundaries

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;

use indexmap::IndexMap;
use opentide_core::codes;
use opentide_core::datasets::{self, DeclaredDatasets};
use opentide_core::json::{Json, Object};
use opentide_kql::{filters, kql_string};
use opentide_schema::configuration::exclusions::{
    Settings, WorkspaceExclusion, WorkspaceExclusions,
};
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion::{self, Entry};
use opentide_schema::objects::platform::harfanglab;
use opentide_schema::platforms::PlatformId;
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::quote;

use super::lifetime::{Base, Written};
use super::objects::Subject;
use crate::diagnostic::{Diagnostic, Severity};
use crate::exclusions::{self as compiler, Culprit, Unsafe, Variant};

/// What the checks read besides the rule.
#[derive(Debug, Clone)]
pub struct Context {
    /// Today (UTC), which the warnings compare with.
    pub today: jiff::civil::Date,
    /// What `max_lifetime` judges an entry against.
    pub base: Arc<Base>,
    /// The tenants configured for each enabled platform; a platform that is
    /// not enabled has no entry, and its tenant names are not judged.
    pub tenants: BTreeMap<String, Vec<String>>,
    /// `exclusions.toml`, with its `[settings]`.
    pub file: Arc<WorkspaceExclusions>,
    /// The event source of each rule in the Sysdig tenants' snapshots.
    pub sysdig_rule_sources: Arc<opentide_core::sysdig::RuleSources>,
    /// The datasets the merged `visibility.toml` declares, whose columns are
    /// not unknown; `None` for none, where the datasets in use stay.
    pub declared: Option<Arc<DeclaredDatasets>>,
    /// What `exclusion_field_unknown` has worked out under this context.
    pub fields: Arc<compiler::FieldMemo>,
}

impl Default for Context {
    fn default() -> Self {
        let today = opentide_schema::configuration::backtest::today_utc();
        Self {
            today,
            base: Arc::default(),
            tenants: BTreeMap::new(),
            file: Arc::default(),
            sysdig_rule_sources: Arc::default(),
            declared: None,
            fields: Arc::default(),
        }
    }
}

/// The datasets `visibility`, the merged `visibility.toml`, declares, joined
/// with those in use, so that a host's own (an editor's unsaved
/// `visibility.toml`, a browser's supplied one) still count: a column either
/// declares is known. `None` where the file declares none or does not read,
/// which is the `configuration` check's finding; those in use stay.
pub fn declared_datasets(visibility: Option<Node<'_>>) -> Option<Arc<DeclaredDatasets>> {
    let text = toml::to_string(&Json::from_node(visibility?)).ok()?;
    let declared = DeclaredDatasets::from_visibility(&text).ok()?;
    (!declared.is_empty()).then(|| Arc::new(datasets::current().union(&declared)))
}

/// The `[[tenants]]` names of each of `enabled` in the merged `platforms`
/// table.
pub fn configured_tenants(
    platforms: Option<Node<'_>>,
    enabled: &BTreeSet<String>,
) -> BTreeMap<String, Vec<String>> {
    enabled
        .iter()
        .map(|platform| {
            let names = platforms
                .and_then(|platforms| platforms.get(platform)?.get("tenants"))
                .and_then(Node::items)
                .map(|tenants| {
                    tenants
                        .into_iter()
                        .filter_map(|tenant| tenant.get("name")?.as_str().map(str::to_owned))
                        .collect()
                })
                .unwrap_or_default();
            (platform.clone(), names)
        })
        .collect()
}

/// A `let` value as KQL writes it, or `None` for a type KQL has no literal for
/// (`null`, a list or a mapping).
pub fn let_literal(value: Value<'_>) -> Option<String> {
    match value {
        Value::Bool(flag) => Some(flag.to_string()),
        Value::Int(integer) => Some(integer.to_string()),
        Value::Float(float) => Some(kql_real(float)),
        Value::Str(text) | Value::Datetime(text) => Some(kql_string(text)),
        Value::Null | Value::Seq(_) | Value::Map(_) => None,
    }
}

/// A float as a KQL `real` literal: the shortest digits that read back, with
/// a decimal point or an exponent so that KQL reads a real and not a long
/// (`1.0`, `1.5e-7`), and `real(nan)`, `real(+inf)`, `real(-inf)` for the
/// values no digits write.
pub fn kql_real(float: f64) -> String {
    if float.is_nan() {
        "real(nan)".to_owned()
    } else if float.is_infinite() {
        format!("real({}inf)", if float > 0.0 { '+' } else { '-' })
    } else {
        format!("{float:?}")
    }
}

/// Whether two entries can apply to one tenant.
fn meet(a: &Exclusion, b: &Exclusion) -> bool {
    match (&a.tenants, &b.tenants) {
        (Some(a), Some(b)) => a.iter().any(|tenant| b.contains(tenant)),
        _ => true,
    }
}

/// The `let` faults of `entries` (each with its index): a name that is no KQL
/// identifier, a value that is not a string, number or boolean, and a name
/// two entries that can apply to one tenant bind to different values. Each
/// fault is its entry's index and the sentence.
pub fn let_faults(entries: &[(usize, &Exclusion)]) -> Vec<(usize, String)> {
    let mut faults = Vec::new();
    let mut bound: BTreeMap<&str, Vec<(String, &Exclusion)>> = BTreeMap::new();
    for &(index, entry) in entries {
        for (name, value) in entry.r#let.iter().flatten() {
            let mut fault = |message: String| {
                faults.push((index, format!("exclusion `{}`: {message}", entry.name)));
            };
            if !filters::is_let_name(name) {
                fault(format!("`let` name {name:?} is not a KQL identifier"));
            }
            let Some(literal) = let_literal(value.node().value()) else {
                fault(format!("`let` {name} is not a string, number or boolean"));
                continue;
            };
            let others = bound.entry(name).or_default();
            if let Some((other, first)) = others
                .iter()
                .find(|(other, first)| *other != literal && meet(first, entry))
            {
                fault(format!(
                    "`let` {name} is {literal} here and {other} in exclusion `{}`",
                    first.name
                ));
            }
            others.push((literal, entry));
        }
    }
    faults
}

/// The findings of one block, collected at their entries.
struct Block<'a> {
    subject: &'a Subject<'a>,
    platform: &'a str,
    /// Why the block's entries do not compile, when they do not.
    refusal: Option<String>,
    /// What the block takes its entries in; `None` for a plugin platform.
    target: Option<compiler::Target>,
    errors: &'a mut Vec<Diagnostic>,
    warnings: &'a mut Vec<Diagnostic>,
}

impl Block<'_> {
    fn placed(&self, diagnostic: Diagnostic, index: usize, key: Option<&str>) -> Diagnostic {
        let mut path = vec![
            "configurations".to_owned(),
            self.platform.to_owned(),
            "exclusions".to_owned(),
            index.to_string(),
        ];
        path.extend(key.map(str::to_owned));
        diagnostic
            .object(self.subject.uuid, "rule")
            .file(self.subject.path)
            .at(path)
    }

    fn error(&mut self, code: &'static str, index: usize, key: Option<&str>, message: String) {
        let diagnostic = self.placed(Diagnostic::error(code, message), index, key);
        self.errors.push(diagnostic);
    }

    fn warning(&mut self, code: &'static str, index: usize, key: Option<&str>, message: String) {
        let diagnostic = self.placed(Diagnostic::warning(code, message), index, key);
        self.warnings.push(diagnostic);
    }

    /// `exclusion_field_unknown` for each condition of `entry` on a field the
    /// platform's catalogue does not have, where the entry compiles.
    fn unknown_fields(&mut self, entry: &Entry, root: Node<'_>, block: &Json, context: &Context) {
        let Entry { index, exclusion } = entry;
        let live = exclusion
            .expires
            .as_deref()
            .and_then(exclusion::date)
            .is_none_or(|expires| context.today <= expires);
        let Some(target) = self.target.as_ref() else {
            return;
        };
        if !exclusion.enabled
            || !live
            || self.refusal.is_some()
            || target.adds_alerts(exclusion, false).is_some()
        {
            return;
        }
        for (condition, why) in unknown_of(context, target, root, block, exclusion) {
            let message = format!("exclusion `{}`: {why}", exclusion.name);
            let mut diagnostic = self.placed(
                Diagnostic::warning(codes::EXCLUSION_FIELD_UNKNOWN, message),
                *index,
                Some("match"),
            );
            diagnostic.field_path.push(condition.to_string());
            self.warnings.push(diagnostic);
        }
    }

    /// The tenants `entry` names that the platform does not have, and a tenant
    /// scope with no `expires`.
    fn tenants(&mut self, entry: &Entry, context: &Context) {
        let Entry { index, exclusion } = entry;
        let (name, platform) = (&exclusion.name, self.platform);
        let Some(tenants) = &exclusion.tenants else {
            return;
        };
        if let Some(known) = context.tenants.get(platform) {
            for tenant in tenants.iter().filter(|tenant| !known.contains(tenant)) {
                let configured = if known.is_empty() {
                    "none is configured".to_owned()
                } else {
                    format!("configured: {}", known.join(", "))
                };
                self.error(
                    codes::EXCLUSION_UNKNOWN_TENANT,
                    *index,
                    Some("tenants"),
                    format!(
                        "exclusion `{name}` names tenant {}, which {platform} does not have \
                         ({configured})",
                        quote(tenant)
                    ),
                );
            }
        }
        if exclusion.expires.is_none() {
            self.error(
                codes::EXCLUSION_MISSING_EXPIRY,
                *index,
                None,
                format!(
                    "exclusion `{name}` is scoped to tenants, so it needs `expires` (YYYY-MM-DD)"
                ),
            );
        }
    }

    /// What the dates say of `entry`, and a live entry nothing would compile.
    fn dates(&mut self, entry: &Entry, written: &Json, context: &Context) {
        let Entry { index, exclusion } = entry;
        let (index, name) = (*index, &exclusion.name);
        let expires = exclusion.expires.as_deref().and_then(exclusion::date);
        let settings = context.file.settings;
        if let Some(expires) = expires {
            let at = Written::Rule {
                path: self.subject.path,
                uuid: self.subject.uuid,
                platform: self.platform,
                entry: written,
            };
            let (today, days) = (context.today, settings.max_lifetime_days);
            let code = codes::EXCLUSION_LIFETIME;
            match context.base.judge(at, name, expires, today, days) {
                Some((Severity::Error, message)) => {
                    self.error(code, index, Some("expires"), message);
                }
                Some((_, message)) => self.warning(code, index, Some("expires"), message),
                None => {}
            }
        }
        let live = expires.is_none_or(|expires| context.today <= expires);
        let applies = exclusion.enabled && live;
        if let Some(why) = self.refusal.as_ref().filter(|_| applies) {
            let message = format!("exclusion `{name}`: {why}, so it would not apply");
            self.error(codes::EXCLUSION_UNSUPPORTED, index, None, message);
        }
        let unsafe_entry = self
            .target
            .as_ref()
            .filter(|_| applies && self.refusal.is_none())
            .and_then(|target| target.adds_alerts(exclusion, false));
        if let Some(message) = unsafe_entry {
            let key = if exclusion.raw.is_some() {
                "raw"
            } else {
                "match"
            };
            self.error(codes::EXCLUSION_ADDS_ALERTS, index, Some(key), message);
        }
        let Some(expires) = expires.filter(|_| exclusion.enabled) else {
            return;
        };
        if let Some((code, message)) = dated(name, expires, context.today, settings) {
            self.warning(code, index, Some("expires"), message);
        }
    }
}

/// The warning an `expires` earns on `today`, if any.
fn dated(
    name: &str,
    expires: jiff::civil::Date,
    today: jiff::civil::Date,
    settings: Settings,
) -> Option<(&'static str, String)> {
    let left = days_between(today, expires);
    if left < 0 {
        Some((
            codes::EXCLUSION_EXPIRED,
            format!(
                "exclusion `{name}` expired after {expires}: deploy no longer applies it; renew \
                 `expires` or delete the entry"
            ),
        ))
    } else if left <= settings.warn_before_days {
        Some((
            codes::EXCLUSION_EXPIRING,
            format!("exclusion `{name}` expires after {expires}"),
        ))
    } else {
        None
    }
}

/// The rule `uuid`, whose document's root is `root`, as a message names it.
fn label(root: Node<'_>, uuid: &str) -> String {
    compiler::rule_label(root.get("name").and_then(Node::as_str), uuid)
}

/// What in the block `block` of the rule that refuses the entry `name` of
/// `platform`, as `exclusion_adds_alerts` does: where an editor points.
/// `file` says the entry is one of `exclusions.toml`.
pub(super) fn refusing_form(
    context: &Context,
    block: Node<'_>,
    platform: PlatformId,
    name: &str,
    file: bool,
) -> Option<Unsafe> {
    let block = Json::from_node(block);
    let entry = if file {
        let entries = &context.file.entries;
        entries
            .iter()
            .find(|entry| entry.name == name)?
            .on(platform.as_str())?
    } else {
        compiler::read(block.get("exclusions"), platform)
            .ok()?
            .into_iter()
            .find(|entry| entry.name == name)?
    };
    compiler::Reach::of(platform, Some(&block)).judge(&entry)
}

/// An entry a block takes as written and not as a tenant receives it.
pub(super) struct Unsent {
    /// The file of `exclusions.toml` the entry is in; `None` for the rule's
    /// own entry.
    pub file: Option<std::path::PathBuf>,
    /// The field path: from the root of that file, else below the block.
    pub path: Vec<String>,
    /// `exclusion_adds_alerts`, or the code of what the platform cannot
    /// compile on the block as sent.
    pub code: &'static str,
    pub message: String,
    /// The tenants it is refused for, with this message.
    pub tenants: Vec<String>,
}

/// The entries the `platform` block takes as written, and no more once a
/// modifier made `sent` of it for `tenants`, as a deploy does.
pub(super) fn modified_adds_alerts(
    root: Node<'_>,
    uuid: &str,
    platform: &str,
    (written, sent): (&Object, &Object),
    tenants: &[&str],
    context: &Context,
) -> Vec<Unsent> {
    let Some(id) = PlatformId::parse(platform) else {
        return Vec::new();
    };
    let written = Json::Object(written.clone());
    let sent = Json::Object(sent.clone());
    if compiler::refusal(platform, Some(&sent)).is_some() {
        return Vec::new();
    }
    let rule = label(root, uuid);
    let target = |block: &Json| {
        compiler::Target::of(id, Some(block), rule.clone())
            .with_rule_sources(&context.sysdig_rule_sources)
    };
    let (before, after) = (target(&written), target(&sent));
    let judge = |target: &compiler::Target, entry: &Exclusion, file: bool, tenant: &str| {
        target
            .adds_alerts(entry, file)
            .map(|message| (codes::EXCLUSION_ADDS_ALERTS, message))
            .or_else(|| target.cannot_compile(entry, tenant))
    };
    // A Sysdig tenant's snapshot can refuse what another's takes: each reason
    // is one finding, with its tenants.
    let judged = |entry: &Exclusion, file: bool| {
        let mut refused: IndexMap<(&'static str, String), Vec<String>> = IndexMap::new();
        for tenant in tenants {
            if compiler::applies(entry, tenant, context.today)
                && judge(&before, entry, file, tenant).is_none()
                && let Some(why) = judge(&after, entry, file, tenant)
            {
                refused.entry(why).or_default().push((*tenant).to_owned());
            }
        }
        refused
    };
    let mut found = Vec::new();
    // A faulty list or file has its own findings.
    let own = written
        .get("exclusions")
        .filter(|written| !written.is_null());
    for (index, entry) in compiler::read(own, id).iter().flatten().enumerate() {
        for ((code, message), tenants) in judged(entry, false) {
            let key = if entry.raw.is_some() { "raw" } else { "match" };
            let path = ["exclusions".to_owned(), index.to_string(), key.to_owned()];
            found.push(Unsent {
                file: None,
                path: path.to_vec(),
                code,
                message,
                tenants,
            });
        }
    }
    let shared = compiler::targeting(&context.file, uuid, Some(&sent), platform);
    for entry in shared.iter().flatten() {
        // On the entry of its file, as `file_issues` places one: the block
        // may hold no `exclusions` key at all.
        let name = &entry.exclusion.name;
        let written = context.file.entries.iter().find(|one| &one.name == name);
        let Some((layer, index)) = written.map(|one| one.place) else {
            continue;
        };
        let path = ["exclusions", &index.to_string(), "match", platform];
        for ((code, message), tenants) in judged(&entry.exclusion, true) {
            found.push(Unsent {
                file: context.file.files.get(layer).map(|path| shown_file(path)),
                path: path.map(str::to_owned).to_vec(),
                code,
                message,
                tenants,
            });
        }
    }
    found
}

/// The names of the file's entries that target the block `block` of rule
/// `uuid`.
fn targeting<'f>(
    file: &'f WorkspaceExclusions,
    uuid: &str,
    platform: &str,
    block: Node<'_>,
) -> impl Iterator<Item = &'f WorkspaceExclusion> {
    let status = block
        .get("status")
        .and_then(Node::as_str)
        .unwrap_or_default()
        .to_owned();
    let flags: Vec<String> = block
        .get("flags")
        .and_then(Node::items)
        .map(|items| {
            items
                .into_iter()
                .filter_map(|item| item.as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default();
    let (uuid, platform) = (uuid.to_owned(), platform.to_owned());
    file.entries
        .iter()
        .filter(move |entry| entry.targets(&uuid, &platform, &status, &flags))
}

/// `tenants` of an entry of the file: each a tenant of at least one platform
/// of `match` (`matched`), judged when one of them is enabled.
fn unknown_file_tenants(
    entry: &WorkspaceExclusion,
    matched: &[String],
    context: &Context,
    platforms: Option<Node<'_>>,
) -> Vec<Diagnostic> {
    if !matched
        .iter()
        .any(|platform| context.tenants.contains_key(platform))
    {
        return Vec::new();
    }
    let known: BTreeSet<String> = configured_tenants(platforms, &matched.iter().cloned().collect())
        .into_values()
        .flatten()
        .collect();
    let name = &entry.name;
    entry
        .tenants
        .iter()
        .flatten()
        .filter(|tenant| !known.contains(*tenant))
        .map(|tenant| {
            let message = format!(
                "exclusion `{name}` names tenant {}, which no platform of its `match` has ({})",
                quote(tenant),
                matched.join(", ")
            );
            Diagnostic::error(codes::EXCLUSION_UNKNOWN_TENANT, message)
        })
        .collect()
}

/// `exclusion_adds_alerts`' message when `entry` of the file could make the
/// `platform` block `block` of the rule `rule` alert more.
fn file_adds_alerts(
    entry: &WorkspaceExclusion,
    platform: &str,
    block: Node<'_>,
    rule: String,
) -> Option<String> {
    let block = Json::from_node(block);
    if compiler::refusal(platform, Some(&block)).is_some() {
        return None;
    }
    let target = compiler::Target::of(PlatformId::parse(platform)?, Some(&block), rule);
    target.adds_alerts(&entry.on(platform)?, true)
}

/// `exclusion_field_unknown` of `entry` of the file in the `platform` blocks
/// it reaches, `reached`: one for each condition and reason, by condition,
/// with the rules that meet it.
fn file_unknown_fields<'a, 'r: 'a>(
    context: &Context,
    entry: &WorkspaceExclusion,
    platform: &str,
    reached: impl Iterator<Item = &'a (&'r str, Node<'r>)>,
    rules: impl Iterator<Item = (&'r str, Node<'r>)> + Clone,
) -> Vec<(String, Diagnostic)> {
    let (Some(id), Some(exclusion)) = (PlatformId::parse(platform), entry.on(platform)) else {
        return Vec::new();
    };
    let mut unknown: IndexMap<(usize, String), Vec<&str>> = IndexMap::new();
    for &(uuid, block) in reached {
        let Some((_, root)) = rules.clone().find(|(other, _)| *other == uuid) else {
            continue;
        };
        let block = Json::from_node(block);
        let target = compiler::Target::of(id, Some(&block), label(root, uuid));
        if compiler::refusal(platform, Some(&block)).is_some()
            || target.adds_alerts(&exclusion, true).is_some()
        {
            continue;
        }
        for found in unknown_of(context, &target, root, &block, &exclusion) {
            unknown.entry(found).or_default().push(uuid);
        }
    }
    unknown
        .into_iter()
        .map(|((condition, why), uuids)| {
            let (name, uuids) = (&entry.name, uuids.join(", "));
            let message = format!("exclusion `{name}`: {why}, in rule {uuids}");
            let found = Diagnostic::warning(codes::EXCLUSION_FIELD_UNKNOWN, message);
            (condition.to_string(), found)
        })
        .collect()
}

/// The findings of the entries of `exclusions.toml` against `rules`, each a
/// rule's uuid and document root: errors, then warnings. `platforms` is the
/// merged platform configuration, `shown` gives a layer's file as findings
/// name it. `exclusion_field_unknown`, which reads each query, is found in the
/// rules `fields_of` holds: a narrowed run's are the ones it selects.
/// The date findings of `entry` of `exclusions.toml`, written in the file at
/// `path`: its lifetime against the base (`exclusion_lifetime`), and how near
/// its `expires` is (`exclusion_expiring`, `exclusion_expired`).
fn file_dates(
    context: &Context,
    entry: &WorkspaceExclusion,
    expires: Option<jiff::civil::Date>,
    path: Option<&Path>,
) -> (Option<Diagnostic>, Option<Diagnostic>) {
    let file = &context.file;
    let name = &entry.name;
    let lifetime = expires.zip(path).and_then(|(expires, path)| {
        let at = Written::File { path, entry };
        let (today, days) = (context.today, file.settings.max_lifetime_days);
        let code = codes::EXCLUSION_LIFETIME;
        context
            .base
            .judge(at, name, expires, today, days)
            .map(|(severity, message)| match severity {
                Severity::Error => Diagnostic::error(code, message),
                _ => Diagnostic::warning(code, message),
            })
    });
    let date = expires
        .filter(|_| entry.enabled)
        .and_then(|expires| dated(name, expires, context.today, file.settings))
        .map(|(code, message)| Diagnostic::warning(code, message));
    (lifetime, date)
}

pub(super) fn file_issues<'r>(
    context: &Context,
    rules: impl Iterator<Item = (&'r str, Node<'r>)> + Clone,
    platforms: Option<Node<'_>>,
    shown: &dyn Fn(&str) -> std::path::PathBuf,
    fields_of: &dyn Fn(&str) -> bool,
) -> (Vec<Diagnostic>, Vec<Diagnostic>) {
    let mut errors = Vec::new();
    let mut warnings = Vec::new();
    let file = &context.file;
    // What a faulty file excludes is not known.
    if !file.issues.is_empty() {
        return (errors, warnings);
    }
    for entry in &file.entries {
        let (layer, index) = entry.place;
        let path = file.files.get(layer).map(|path| shown(path));
        let placed = |diagnostic: Diagnostic, keys: &[&str]| {
            let mut field = vec!["exclusions".to_owned(), index.to_string()];
            field.extend(keys.iter().map(|key| (*key).to_owned()));
            let diagnostic = diagnostic.at(field);
            match &path {
                Some(path) => diagnostic.file(path.as_path()),
                None => diagnostic,
            }
        };
        let name = &entry.name;
        let matched: Vec<String> = entry.platforms.keys().cloned().collect();
        errors.extend(
            unknown_file_tenants(entry, &matched, context, platforms)
                .into_iter()
                .map(|found| placed(found, &["conditions", "tenants"])),
        );
        let expires = entry.expires.as_deref().and_then(exclusion::date);
        let (lifetime, date) = file_dates(context, entry, expires, path.as_deref());
        for found in lifetime.into_iter().chain(date) {
            let found = placed(found, &["expires"]);
            match found.severity {
                Severity::Error => errors.push(found),
                _ => warnings.push(found),
            }
        }
        let live = entry.enabled && expires.is_some_and(|expires| context.today <= expires);
        let mut used = false;
        for platform in &matched {
            let reached_blocks: Vec<(&str, Node<'_>)> = rules
                .clone()
                .filter_map(|(uuid, root)| {
                    let block = root.get("configurations")?.get(platform)?;
                    targeting(file, uuid, platform, block)
                        .any(|other| other.name == *name)
                        .then_some((uuid, block))
                })
                .collect();
            used |= !reached_blocks.is_empty();
            for &(uuid, block) in reached_blocks.iter().filter(|_| live) {
                let rule = rules
                    .clone()
                    .find(|(other, _)| *other == uuid)
                    .map_or_else(|| uuid.to_owned(), |(_, root)| label(root, uuid));
                errors.extend(
                    file_adds_alerts(entry, platform, block, rule).map(|message| {
                        let found = Diagnostic::error(codes::EXCLUSION_ADDS_ALERTS, message);
                        placed(found.object(uuid, "rule"), &["match", platform])
                    }),
                );
            }
            let blocks = reached_blocks
                .iter()
                .filter(|(uuid, _)| live && fields_of(uuid));
            let unknown = file_unknown_fields(context, entry, platform, blocks, rules.clone());
            for (condition, found) in unknown {
                warnings.push(placed(found, &["match", platform, &condition]));
            }
            // One finding per reason: the platform's, or a kind of rule's.
            let mut refused: IndexMap<String, Vec<&str>> = IndexMap::new();
            for &(uuid, block) in reached_blocks.iter().filter(|_| live) {
                if let Some(why) = compiler::refusal(platform, Some(&Json::from_node(block))) {
                    refused.entry(why).or_default().push(uuid);
                }
            }
            for (why, uuids) in refused {
                let message = format!(
                    "exclusion `{name}`: {why}, so it would not apply to {}",
                    uuids.join(", ")
                );
                errors.push(placed(
                    Diagnostic::error(codes::EXCLUSION_UNSUPPORTED, message),
                    &["match", platform],
                ));
            }
        }
        if !used {
            warnings.push(placed(
                Diagnostic::warning(
                    codes::EXCLUSION_UNUSED,
                    format!("exclusion `{name}` targets no rule block, so it removes nothing"),
                ),
                &["conditions"],
            ));
        }
    }
    (errors, warnings)
}

/// The path of a layer's file as a diagnostic names it.
pub(super) fn shown_file(path: &str) -> std::path::PathBuf {
    Path::new(path).to_path_buf()
}

/// The findings of rule `subject`, whose document's root is `root`: errors,
/// then warnings.
pub(super) fn issues(
    subject: &Subject<'_>,
    root: Node<'_>,
    context: &Context,
) -> (Vec<Diagnostic>, Vec<Diagnostic>) {
    let mut errors = Vec::new();
    let mut warnings = Vec::new();
    let Some(Value::Map(blocks)) = root.get("configurations").map(Node::value) else {
        return (errors, warnings);
    };
    for block in blocks {
        let Some(platform) = block.key.as_str() else {
            continue;
        };
        let shared: BTreeSet<&str> = targeting(&context.file, subject.uuid, platform, block.value)
            .map(|entry| entry.name.as_str())
            .collect();
        let Some(written) = block.value.get("exclusions") else {
            continue;
        };
        let read = exclusion::read(written, platform);
        let json = Json::from_node(block.value);
        let mut found = Block {
            subject,
            platform,
            refusal: compiler::refusal(platform, Some(&json)),
            target: PlatformId::parse(platform)
                .map(|id| compiler::Target::of(id, Some(&json), label(root, subject.uuid))),
            errors: &mut errors,
            warnings: &mut warnings,
        };
        let mut names = BTreeSet::new();
        for entry in &read.entries {
            let name = &entry.exclusion.name;
            if !names.insert(name.as_str()) {
                found.error(
                    codes::EXCLUSION_DUPLICATE,
                    entry.index,
                    Some("name"),
                    format!("exclusion `{name}` is written twice in this block"),
                );
            }
            if shared.contains(name.as_str()) {
                found.error(
                    codes::EXCLUSION_DUPLICATE,
                    entry.index,
                    Some("name"),
                    format!(
                        "exclusion `{name}` is also an entry of exclusions.toml that targets this \
                         rule"
                    ),
                );
            }
            found.tenants(entry, context);
            let written = json
                .get("exclusions")
                .and_then(Json::as_array)
                .and_then(|entries| entries.get(entry.index))
                .unwrap_or(&Json::Null);
            found.dates(entry, written, context);
            found.unknown_fields(entry, root, &json, context);
        }
        let enabled: Vec<(usize, &Exclusion)> = read
            .entries
            .iter()
            .filter(|entry| entry.exclusion.enabled)
            .map(|entry| (entry.index, &entry.exclusion))
            .collect();
        for (index, message) in let_faults(&enabled) {
            found.error(codes::EXCLUSION_LET, index, Some("let"), message);
        }
    }
    (errors, warnings)
}

/// The days from `from` to `to`, negative when `to` is earlier.
pub(super) fn days_between(from: jiff::civil::Date, to: jiff::civil::Date) -> i32 {
    from.until(to).map_or(0, |span| span.get_days())
}

/// One `configurations` block of a rule, compiled.
#[derive(Debug, Clone, PartialEq)]
pub struct CompiledBlock {
    /// The query as the block writes it.
    pub base: String,
    /// The block's own entries, by their index, as they read.
    pub entries: Vec<Entry>,
    /// The queries it is deployed as.
    pub variants: Vec<Variant>,
    /// The line of the key at `query_path`, from 0.
    pub query_line: Option<usize>,
    /// Where the block writes its query, or the list of its queries.
    pub query_path: &'static [&'static str],
}

/// What [`compiled_block`] compiles in place of the block's own.
#[derive(Debug, Clone, Copy, Default)]
pub struct Instead<'a> {
    /// The query, for one an editor holds.
    pub query: Option<&'a str>,
    /// The one tenant to compile for, whether or not the block takes it.
    pub tenant: Option<&'a str>,
}

/// The tenants a block is deployed to: the configured ones, of those its
/// `tenants` names when it names some. With the platform not enabled, the
/// tenants the entries name, and one none names.
fn block_tenants<'e>(
    block: &Json,
    configured: Option<&[String]>,
    entries: impl Iterator<Item = &'e Exclusion>,
) -> Vec<String> {
    let Some(configured) = configured else {
        let named: BTreeSet<&str> = entries
            .flat_map(|entry| entry.tenants.iter().flatten())
            .map(String::as_str)
            .collect();
        return std::iter::once("")
            .chain(named)
            .map(str::to_owned)
            .collect();
    };
    let listed: Vec<&str> = match block.get("tenants") {
        Some(Json::Array(items)) => items.iter().filter_map(Json::as_str).collect(),
        _ => Vec::new(),
    };
    configured
        .iter()
        .filter(|name| listed.is_empty() || listed.contains(&name.as_str()))
        .cloned()
        .collect()
}

/// The `platform` block of the rule `uuid`, whose document's root is `root`,
/// compiled for each distinct set of entries that apply on the context's
/// date. `None` for a platform that compiles none, a block with no query, and
/// a list that does not read (the model's finding) .
pub fn compiled_block(
    context: &Context,
    uuid: &str,
    root: Node<'_>,
    platform: PlatformId,
    instead: Instead<'_>,
) -> Option<CompiledBlock> {
    if !compiler::compiles(platform) {
        return None;
    }
    let name = platform.as_str();
    let block = Json::from_node(root.get("configurations")?.get(name)?);
    let bases = instead.query.map_or_else(
        || bases(root, &block, platform),
        |query| vec![query.to_owned()],
    );
    if bases.is_empty() {
        return None;
    }
    let written = block.get("exclusions").filter(|written| !written.is_null());
    let node = written.map(crate::json_node::json_node).transpose().ok()?;
    let entries = match &node {
        Some(node) => {
            let read = exclusion::read(node.node(), name);
            if !read.faults.is_empty() {
                return None;
            }
            read.entries
        }
        None => Vec::new(),
    };
    let own: Vec<Exclusion> = entries.iter().map(|e| e.exclusion.clone()).collect();
    // A faulty file is the `configuration` check's finding.
    let shared: Vec<Exclusion> = compiler::targeting(&context.file, uuid, Some(&block), name)
        .unwrap_or_default()
        .into_iter()
        .map(|entry| entry.exclusion)
        .collect();
    let tenants = instead.tenant.map_or_else(
        || {
            block_tenants(
                &block,
                context.tenants.get(name).map(Vec::as_slice),
                own.iter().chain(&shared),
            )
        },
        |tenant| vec![tenant.to_owned()],
    );
    let target = compiler::Target::of(platform, Some(&block), label(root, uuid))
        .with_rule_sources(&context.sysdig_rule_sources);
    let query_path = query_path(&block, platform);
    let variants = bases
        .iter()
        .map(|base| compiler::variants(base, &own, &shared, &target, &tenants, context.today))
        .reduce(joined)?;
    Some(CompiledBlock {
        base: bases.join("\n"),
        entries,
        variants,
        query_line: super::nearest_key_line(
            Some(root),
            &["configurations", name]
                .into_iter()
                .chain(query_path.iter().copied())
                .map(str::to_owned)
                .collect::<Vec<_>>(),
        ),
        query_path,
    })
}

/// The queries the entries of a `platform` block are compiled into.
fn bases(root: Node<'_>, block: &Json, platform: PlatformId) -> Vec<String> {
    match platform {
        PlatformId::Harfanglab => sigma_document(root).into_iter().collect(),
        _ => block_queries(block, platform),
    }
}

/// [`compiler::unknown_fields`] of `entry` in each query of the block, a
/// condition once, with the workspace's declared datasets in use.
fn unknown_of(
    context: &Context,
    target: &compiler::Target,
    root: Node<'_>,
    block: &Json,
    entry: &Exclusion,
) -> BTreeMap<usize, String> {
    let declared = context.declared.as_ref().map(Arc::clone);
    let _declared = declared.map(datasets::scope_shared);
    let mut found = BTreeMap::new();
    for base in bases(root, block, target.platform()) {
        for (condition, why) in
            compiler::unknown_fields(target, block, &base, entry, &context.fields)
        {
            found.entry(condition).or_insert(why);
        }
    }
    found
}

/// Where a `platform` block writes its query, or the list of its queries.
fn query_path(block: &Json, platform: PlatformId) -> &'static [&'static str] {
    match platform {
        PlatformId::Datadog => &["queries"],
        PlatformId::Exabeam => &["sequences"],
        PlatformId::GoogleSecops => &["events"],
        PlatformId::SentinelOne => {
            let kind = block
                .get("condition")
                .and_then(|condition| condition.get("type")?.as_str());
            if kind == Some("Correlation") {
                &["condition", "correlation", "sub_queries"]
            } else {
                &["condition", "single_event", "query"]
            }
        }
        PlatformId::Sysdig => &["condition"],
        PlatformId::Harfanglab => &["sigma", "condition"],
        _ => &["query"],
    }
}

/// The Sigma document deploy writes of a HarfangLab rule, whose status, the
/// rule's `maturity`, is left out.
fn sigma_document(root: Node<'_>) -> Option<String> {
    let mut text = String::new();
    harfanglab::document::sigma::write(root, None, &mut text)?;
    Some(text)
}

/// The queries of a `platform` block that its entries are compiled into.
fn block_queries(block: &Json, platform: PlatformId) -> Vec<String> {
    let text = |holder: &Json| {
        holder
            .get("query")
            .and_then(Json::as_str)
            .map(str::to_owned)
    };
    let written = query_path(block, platform)
        .iter()
        .try_fold(block, |holder, key| holder.get(key));
    match written {
        Some(Json::Array(queries)) => queries.iter().filter_map(text).collect(),
        Some(Json::Str(written)) if !written.trim().is_empty() => vec![written.clone()],
        // A tuning may add exceptions only, and takes entries all the same.
        _ if platform == PlatformId::Sysdig => vec![String::new()],
        _ => text(block).into_iter().collect(),
    }
}

/// The variants of two queries of one block as one: the tenants and entries
/// are the same, the texts follow one another, and a fault of both is kept
/// once.
fn joined(mut all: Vec<Variant>, next: Vec<Variant>) -> Vec<Variant> {
    for (variant, other) in all.iter_mut().zip(next) {
        if variant.compiled.is_empty() || other.compiled.is_empty() {
            variant.compiled.clear();
        } else {
            variant.compiled = format!("{}\n{}", variant.compiled, other.compiled);
        }
        for fault in other.faults {
            if !variant.faults.contains(&fault) {
                variant.faults.push(fault);
            }
        }
    }
    all
}

/// What only a compiled query shows of an entry.
struct QueryFault {
    /// `exclusion_query`, `exclusion_operator_unsupported`,
    /// `exclusion_field`, `exclusion_invalid` or `exclusion_duplicate`.
    code: &'static str,
    message: String,
    culprit: Culprit,
    field_path: Vec<String>,
    tenants: Vec<String>,
}

impl QueryFault {
    fn message(&self) -> String {
        if self.tenants.is_empty() {
            self.message.clone()
        } else {
            format!("{} (tenant {})", self.message, self.tenants.join(", "))
        }
    }
}

/// The faults only a compiled block shows (`exclusion_query`, and an
/// operator or a value the platform cannot write), one for each entry and
/// reason, with the tenants that meet it.
fn query_faults(block: &CompiledBlock, platform: &str, written: Option<&Json>) -> Vec<QueryFault> {
    let mut faults: IndexMap<(Vec<String>, String), QueryFault> = IndexMap::new();
    for variant in &block.variants {
        for fault in &variant.faults {
            // Two entries of one name are the `schema` check's finding.
            let reserved = fault.finding.code == codes::EXCLUSION_DUPLICATE
                && fault.culprit == Culprit::Together;
            // A condition that repeats another of its entry (Sigma).
            let repeated =
                fault.finding.code == codes::EXCLUSION_INVALID && fault.condition.is_some();
            if !reserved
                && !repeated
                && !matches!(
                    fault.finding.code,
                    codes::EXCLUSION_QUERY
                        | codes::EXCLUSION_OPERATOR_UNSUPPORTED
                        | codes::EXCLUSION_FIELD
                )
            {
                continue;
            }
            let mut field_path = vec!["configurations".to_owned(), platform.to_owned()];
            let own = |variant: &Variant| {
                variant
                    .entries
                    .iter()
                    .any(|(source, _)| *source == compiler::RULE_SOURCE)
            };
            match &fault.culprit {
                Culprit::Rule(index) => {
                    let raw = block
                        .entries
                        .iter()
                        .any(|e| e.index == *index && e.exclusion.raw.is_some());
                    field_path.push("exclusions".to_owned());
                    field_path.push(index.to_string());
                    field_path.push(entry_key(written, *index, raw).to_owned());
                    if let Some(condition) = fault.condition {
                        field_path.push(condition.to_string());
                    }
                }
                // A block's own exception or selection with a name opentide writes.
                Culprit::Together if reserved => {
                    let names: &[&str] = if platform == PlatformId::Harfanglab.as_str() {
                        &["sigma", "selections"]
                    } else {
                        &["exceptions"]
                    };
                    field_path.extend(names.iter().map(|&key| key.to_owned()));
                }
                Culprit::Together if own(variant) => field_path.push("exclusions".to_owned()),
                Culprit::Workspace(_) | Culprit::Together => {
                    field_path.extend(block.query_path.iter().map(|key| (*key).to_owned()));
                }
            }
            faults
                .entry((field_path.clone(), fault.finding.message.clone()))
                .or_insert_with(|| QueryFault {
                    code: fault.finding.code,
                    message: fault.finding.message.clone(),
                    culprit: fault.culprit.clone(),
                    field_path,
                    tenants: Vec::new(),
                })
                .tenants
                .extend(variant.tenants.iter().cloned());
        }
    }
    faults.into_values().collect()
}

/// The key of entry `index` a finding about its filter is on: `match`, or
/// `raw` as the file writes it (`query` in the form before 1.0).
fn entry_key(written: Option<&Json>, index: usize, raw: bool) -> &'static str {
    if !raw {
        return "match";
    }
    match written {
        Some(Json::Array(items))
            if items
                .get(index)
                .is_some_and(|item| item.get("query").is_some()) =>
        {
            "query"
        }
        _ => "raw",
    }
}

/// What only the compiled query shows of the exclusions of rule `subject`: a
/// `raw` that is no filter, a `let` the query declares, or a query a tenant
/// is deployed that the language check refuses where it passes the query
/// alone.
pub(super) fn compiled_issues(
    subject: &Subject<'_>,
    root: Node<'_>,
    context: &Context,
) -> Vec<Diagnostic> {
    let mut found = Vec::new();
    for platform in PlatformId::ALL
        .into_iter()
        .filter(|id| compiler::compiles(*id))
    {
        let name = platform.as_str();
        let Some(block) = root.get("configurations").and_then(|all| all.get(name)) else {
            continue;
        };
        let written = block.get("exclusions").map(Json::from_node);
        let shared = targeting(&context.file, subject.uuid, name, block)
            .next()
            .is_some();
        if written.as_ref().is_none_or(Json::is_null) && !shared {
            continue;
        }
        let Some(compiled) =
            compiled_block(context, subject.uuid, root, platform, Instead::default())
        else {
            continue;
        };
        let diagnostic = |code: &'static str, message: String, path: Vec<String>| {
            Diagnostic::error(code, message)
                .object(subject.uuid, "rule")
                .file(subject.path)
                .at(path)
        };
        let target = compiler::Target::of(
            platform,
            Some(&Json::from_node(block)),
            label(root, subject.uuid),
        );
        let declared = filters::declared_lets(&compiled.base);
        let mut always = Vec::new();
        for Entry { index, exclusion } in &compiled.entries {
            let at = |key: &str| {
                vec![
                    "configurations".to_owned(),
                    name.to_owned(),
                    "exclusions".to_owned(),
                    index.to_string(),
                    key.to_owned(),
                ]
            };
            if let Some((code, fault)) = exclusion
                .raw
                .as_deref()
                .and_then(|raw| compiler::raw_fault(&target, raw))
            {
                always.push(diagnostic(
                    code,
                    format!("exclusion `{}`: `raw` {fault}", exclusion.name),
                    at(entry_key(written.as_ref(), *index, true)),
                ));
            }
            for (let_name, _) in exclusion.r#let.iter().flatten() {
                if declared.contains(let_name) {
                    always.push(diagnostic(
                        codes::EXCLUSION_LET,
                        format!(
                            "exclusion `{}`: the query already declares `let` {let_name}",
                            exclusion.name
                        ),
                        at("let"),
                    ));
                }
            }
        }
        if !always.is_empty() {
            found.extend(always);
            continue;
        }
        for fault in query_faults(&compiled, name, written.as_ref()) {
            found.push(diagnostic(
                fault.code,
                fault.message(),
                fault.field_path.clone(),
            ));
        }
    }
    found
}

/// What an entry of `exclusions.toml` reaches.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reach {
    /// The entry's name.
    pub name: String,
    /// The layer's file it is written in.
    pub file: std::path::PathBuf,
    /// Its index in that file's `exclusions`.
    pub index: usize,
    /// How many rules have a block it targets.
    pub rules: usize,
    /// How many tenants of a platform those blocks reach.
    pub tenants: usize,
}

/// What the file's entries reach among `rules`.
pub(super) fn reach<'r>(
    context: &Context,
    rules: impl Iterator<Item = (&'r str, Node<'r>)> + Clone,
) -> Vec<Reach> {
    let file = &context.file;
    file.entries
        .iter()
        .filter_map(|entry| {
            let (layer, index) = entry.place;
            let mut reached = BTreeSet::new();
            let mut tenants = BTreeSet::new();
            for platform in entry.platforms.keys() {
                for (uuid, root) in rules.clone() {
                    let Some(block) = root.get("configurations").and_then(|b| b.get(platform))
                    else {
                        continue;
                    };
                    if !targeting(file, uuid, platform, block).any(|e| e.name == entry.name) {
                        continue;
                    }
                    reached.insert(uuid);
                    let block = Json::from_node(block);
                    let configured = context.tenants.get(platform).map(Vec::as_slice);
                    for tenant in block_tenants(&block, configured.or(Some(&[])), [].into_iter()) {
                        if entry
                            .tenants
                            .as_ref()
                            .is_none_or(|names| names.contains(&tenant))
                        {
                            tenants.insert((platform.clone(), tenant));
                        }
                    }
                }
            }
            Some(Reach {
                name: entry.name.clone(),
                file: shown_file(file.files.get(layer)?),
                index,
                rules: reached.len(),
                tenants: tenants.len(),
            })
        })
        .collect()
}

/// The failures of the queries the file's entries are compiled into, each on
/// the entry's `match`, naming the rule (also the finding's object) and the
/// tenants.
pub(super) fn entry_query_issues<'r>(
    context: &Context,
    rules: impl Iterator<Item = (&'r str, &'r str, Node<'r>)>,
) -> Vec<Diagnostic> {
    let file = &context.file;
    let mut found = Vec::new();
    for (uuid, rule, root) in rules {
        for platform in PlatformId::ALL
            .into_iter()
            .filter(|id| compiler::compiles(*id))
        {
            let name = platform.as_str();
            let Some(block) = root.get("configurations").and_then(|all| all.get(name)) else {
                continue;
            };
            if targeting(file, uuid, name, block).next().is_none() {
                continue;
            }
            let Some(compiled) = compiled_block(context, uuid, root, platform, Instead::default())
            else {
                continue;
            };
            let written = block.get("exclusions").map(Json::from_node);
            for fault in query_faults(&compiled, name, written.as_ref()) {
                let Culprit::Workspace(entry) = &fault.culprit else {
                    continue;
                };
                let Some(entry) = file.entries.iter().find(|e| &e.name == entry) else {
                    continue;
                };
                let (layer, index) = entry.place;
                let Some(path) = file.files.get(layer) else {
                    continue;
                };
                found.push(
                    Diagnostic::error(
                        fault.code,
                        format!("{}, in rule {rule} ({uuid})", fault.message()),
                    )
                    .object(uuid, "rule")
                    .file(shown_file(path).as_path())
                    .at(vec![
                        "exclusions".to_owned(),
                        index.to_string(),
                        "match".to_owned(),
                        name.to_owned(),
                    ]),
                );
            }
        }
    }
    found
}
