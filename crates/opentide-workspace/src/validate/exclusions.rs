//! The checks of a rule's `exclusions`, and of `exclusions.toml` against the
//! rules it targets, that take the whole block, the configuration or a date
//! into account (RFC 0025). What an entry's shape alone gets wrong is the
//! block model's (`exclusion_invalid`) or the file's reader's
//! ([`opentide_schema::configuration::exclusions`]); what only the compiled
//! query shows is the compile check's ([`super::CompileCheck`]).
//!
//! The dates: `exclusion_lifetime` compares `expires` with the reference date
//! (the HEAD commit's, so a commit validates the same on any day), and the
//! warnings `exclusion_expiring` and `exclusion_expired` compare it with
//! today. No date ever makes an entry that was valid an error.
//!
//! Verus: out of scope (rule 3): finite checks of names and dates, tested at their boundaries

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;

use opentide_core::codes;
use opentide_kql::{filters, kql_string};
use opentide_schema::configuration::exclusions::{
    Settings, WorkspaceExclusion, WorkspaceExclusions,
};
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion::{self, Entry};
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::quote;

use super::objects::Subject;
use crate::diagnostic::Diagnostic;

/// What the checks read besides the rule.
#[derive(Debug, Clone)]
pub struct Context {
    /// Today (UTC), which the warnings compare with.
    pub today: jiff::civil::Date,
    /// The date `max_lifetime` counts from: the HEAD commit's, else today.
    pub reference: jiff::civil::Date,
    /// The tenants configured for each enabled platform; a platform that is
    /// not enabled has no entry, and its tenant names are not judged.
    pub tenants: BTreeMap<String, Vec<String>>,
    /// `exclusions.toml`, with its `[settings]`.
    pub file: Arc<WorkspaceExclusions>,
}

impl Default for Context {
    fn default() -> Self {
        let today = opentide_schema::configuration::backtest::today_utc();
        Self {
            today,
            reference: today,
            tenants: BTreeMap::new(),
            file: Arc::default(),
        }
    }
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
    fn dates(&mut self, entry: &Entry, context: &Context) {
        let Entry { index, exclusion } = entry;
        let (index, name, platform) = (*index, &exclusion.name, self.platform);
        let expires = exclusion.expires.as_deref().and_then(exclusion::date);
        let settings = context.file.settings;
        if let Some(message) = beyond_lifetime(name, expires, context.reference, settings) {
            self.error(codes::EXCLUSION_LIFETIME, index, Some("expires"), message);
        }
        let live = expires.is_none_or(|expires| context.today <= expires);
        if !exclusion::is_kql(platform) && exclusion.enabled && live {
            self.error(
                codes::EXCLUSION_UNSUPPORTED,
                index,
                None,
                format!(
                    "exclusion `{name}`: {platform} does not compile exclusions, so it would \
                     not apply; only sentinel and microsoft_defender do"
                ),
            );
        }
        let Some(expires) = expires.filter(|_| exclusion.enabled) else {
            return;
        };
        if let Some((code, message)) = dated(name, expires, context.today, settings) {
            self.warning(code, index, Some("expires"), message);
        }
    }
}

/// `exclusion_lifetime`'s sentence, when `expires` is further than
/// `max_lifetime` after the reference date.
fn beyond_lifetime(
    name: &str,
    expires: Option<jiff::civil::Date>,
    reference: jiff::civil::Date,
    settings: Settings,
) -> Option<String> {
    // TODO(#4451): check only entries new or changed since the base
    // revision, which `validate` does not know. With a fixed horizon an
    // entry that passed once keeps passing.
    let (expires, days) = (expires?, settings.max_lifetime_days);
    (days_between(reference, expires) > days).then(|| {
        format!("exclusion `{name}` expires {expires}, more than {days} days after {reference}")
    })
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

/// Whether an entry of `file` targets a block of the rule `uuid`, whose
/// document's root is `root`.
pub(super) fn targeted(file: &WorkspaceExclusions, uuid: &str, root: Node<'_>) -> bool {
    let Some(Value::Map(blocks)) = root.get("configurations").map(Node::value) else {
        return false;
    };
    blocks.iter().any(|block| {
        block.key.as_str().is_some_and(|platform| {
            targeting(file, uuid, platform, block.value)
                .next()
                .is_some()
        })
    })
}

/// The findings of the entries of `exclusions.toml` against `rules`, each a
/// rule's uuid and document root: errors, then warnings. `platforms` is the
/// merged platform configuration, `shown` gives a layer's file as findings
/// name it.
pub(super) fn file_issues<'r>(
    context: &Context,
    rules: impl Iterator<Item = (&'r str, Node<'r>)> + Clone,
    platforms: Option<Node<'_>>,
    shown: &dyn Fn(&str) -> std::path::PathBuf,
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
        // `tenants`: each a tenant of at least one platform of `match`, judged
        // when one of them is enabled.
        if matched
            .iter()
            .any(|platform| context.tenants.contains_key(platform))
        {
            let known: BTreeSet<String> =
                configured_tenants(platforms, &matched.iter().cloned().collect())
                    .into_values()
                    .flatten()
                    .collect();
            for tenant in entry.tenants.iter().flatten() {
                if !known.contains(tenant) {
                    let message = format!(
                        "exclusion `{name}` names tenant {}, which no platform of its `match` \
                         has ({})",
                        quote(tenant),
                        matched.join(", ")
                    );
                    errors.push(placed(
                        Diagnostic::error(codes::EXCLUSION_UNKNOWN_TENANT, message),
                        &["conditions", "tenants"],
                    ));
                }
            }
        }
        let expires = entry.expires.as_deref().and_then(exclusion::date);
        if let Some(message) = beyond_lifetime(name, expires, context.reference, file.settings) {
            errors.push(placed(
                Diagnostic::error(codes::EXCLUSION_LIFETIME, message),
                &["expires"],
            ));
        }
        if let Some((code, message)) = expires
            .filter(|_| entry.enabled)
            .and_then(|expires| dated(name, expires, context.today, file.settings))
        {
            warnings.push(placed(Diagnostic::warning(code, message), &["expires"]));
        }
        let live = entry.enabled && expires.is_some_and(|expires| context.today <= expires);
        let mut used = false;
        for platform in &matched {
            let reached: Vec<&str> = rules
                .clone()
                .filter(|(uuid, root)| {
                    root.get("configurations")
                        .and_then(|blocks| blocks.get(platform))
                        .is_some_and(|block| {
                            targeting(file, uuid, platform, block).any(|other| other.name == *name)
                        })
                })
                .map(|(uuid, _)| uuid)
                .collect();
            used |= !reached.is_empty();
            if live && !exclusion::is_kql(platform) && !reached.is_empty() {
                let message = format!(
                    "exclusion `{name}`: {platform} does not compile exclusions, so it would not \
                     apply to {}; only sentinel and microsoft_defender do",
                    reached.join(", ")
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
        let mut found = Block {
            subject,
            platform,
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
            found.dates(entry, context);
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
fn days_between(from: jiff::civil::Date, to: jiff::civil::Date) -> i32 {
    from.until(to).map_or(0, |span| span.get_days())
}
