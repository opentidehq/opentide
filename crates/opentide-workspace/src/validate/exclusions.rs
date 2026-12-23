//! The checks of a rule's `exclusions` that take the whole block, the
//! configuration or a date into account (RFC 0025). What an entry's shape
//! alone gets wrong is the block model's (`exclusion_invalid`); what only the
//! compiled query shows is the compile check's ([`super::CompileCheck`]).
//!
//! The dates: `exclusion_lifetime` compares `expires` with the reference date
//! (the HEAD commit's, so a commit validates the same on any day), and the
//! warnings `exclusion_expiring` and `exclusion_expired` compare it with
//! today. No date ever makes an entry that was valid an error.
//!
//! Verus: out of scope (rule 3): finite checks of names and dates, tested at their boundaries

use std::collections::{BTreeMap, BTreeSet};

use opentide_core::codes;
use opentide_kql::{filters, kql_string};
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion::{self, Entry};
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::quote;

use super::objects::Subject;
use crate::diagnostic::Diagnostic;

/// The longest `expires` may lie after the reference date.
pub const MAX_LIFETIME_DAYS: i32 = 365;

/// How long before `expires` an entry warns.
pub const WARN_BEFORE_DAYS: i32 = 14;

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
}

impl Default for Context {
    fn default() -> Self {
        let today = opentide_schema::configuration::backtest::today_utc();
        Self {
            today,
            reference: today,
            tenants: BTreeMap::new(),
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

    /// The tenants `entry` names that the platform does not have, written at
    /// `key`, and a tenant scope with no `expires`.
    fn tenants(&mut self, entry: &Entry, key: &str, context: &Context) {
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
                    Some(key),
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
        // TODO(#4451): check only entries new or changed since the base
        // revision, which `validate` does not know. With a fixed horizon an
        // entry that passed once keeps passing.
        if let Some(expires) = expires
            && days_between(context.reference, expires) > MAX_LIFETIME_DAYS
        {
            self.error(
                codes::EXCLUSION_LIFETIME,
                index,
                Some("expires"),
                format!(
                    "exclusion `{name}` expires {expires}, more than {MAX_LIFETIME_DAYS} days \
                     after {}",
                    context.reference
                ),
            );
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
        let left = days_between(context.today, expires);
        if left < 0 {
            self.warning(
                codes::EXCLUSION_EXPIRED,
                index,
                Some("expires"),
                format!(
                    "exclusion `{name}` expired after {expires}: deploy no longer applies it; \
                     renew `expires` or delete the entry"
                ),
            );
        } else if left <= WARN_BEFORE_DAYS {
            self.warning(
                codes::EXCLUSION_EXPIRING,
                index,
                Some("expires"),
                format!("exclusion `{name}` expires after {expires}"),
            );
        }
    }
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
            // The key the file writes, so the finding is on its line.
            let key = if written_key(written, entry.index, "tenants") {
                "tenants"
            } else {
                "tenant"
            };
            found.tenants(entry, key, context);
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

/// Whether entry `index` of `written` sets `key`.
fn written_key(written: Node<'_>, index: usize, key: &str) -> bool {
    written
        .items()
        .and_then(|items| items.into_iter().nth(index))
        .is_some_and(|item| item.get(key).is_some())
}

/// The days from `from` to `to`, negative when `to` is earlier.
fn days_between(from: jiff::civil::Date, to: jiff::civil::Date) -> i32 {
    from.until(to).map_or(0, |span| span.get_days())
}
