//! A rule's exclusions compiled into its query (RFC 0025, "Compiling an
//! exclusion"): the one KQL compiler, which deploy, the dry run, `opentide
//! query --rule` and `validate` all call.
//!
//! A rule's entries are its block's and those of `exclusions.toml` that
//! target the block ([`targeting`]). The ones that apply to a tenant on a
//! date, the rule's then the file's, each in name order, are written as: the `let` statements of the `raw` entries, the query, one
//! `| where not((E1) or (E2))` of the `match` entries, then each `raw` text.
//! The date is an argument: nothing here reads a clock.
//!
//! Verus: out of scope (rule 1): lays out filter text; the quoting is `kql_string`'s, on the proved escape table, and what the query keeps is Kusto's to say

use indexmap::IndexMap;
use opentide_core::{Severity, codes};
use opentide_kql::{Dialect, filters, kql_string};
use opentide_schema::configuration::exclusions::WorkspaceExclusions;
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion::{self, Condition, Literal, Operator};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::validate::exclusions::{kql_real, let_faults, let_literal};

use crate::json::{Json, Object};

/// What is wrong with a block's exclusions for one tenant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// `exclusion_invalid`, `exclusion_field`, `exclusion_duplicate`,
    /// `exclusion_let`, `exclusion_not_a_filter` or `exclusion_query`.
    pub code: &'static str,
    /// The entry at fault, by its index in `exclusions`, when one is.
    pub index: Option<usize>,
    /// The sentence, naming the entry.
    pub message: String,
}

impl std::fmt::Display for Finding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// The UTC date of `at`: a run's date.
pub fn day(at: jiff::Timestamp) -> jiff::civil::Date {
    jiff::tz::TimeZone::UTC.to_datetime(at).date()
}

/// The findings as one sentence.
pub fn described(findings: &[Finding]) -> String {
    let reasons: Vec<String> = findings.iter().map(ToString::to_string).collect();
    reasons.join("; ")
}

/// Whether `platform` compiles exclusions into the query it deploys
/// (exclusions 1.0, "Modes per platform": `inline`).
pub fn compiles(platform: PlatformId) -> bool {
    matches!(
        platform,
        PlatformId::Sentinel | PlatformId::MicrosoftDefender
    )
}

/// What an entry does for a tenant on a date.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    /// Compiled into the rule.
    Applied,
    /// Past its `expires`.
    Expired,
    /// `enabled: false`.
    Disabled,
}

impl Status {
    /// As the plan writes it.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Applied => "applied",
            Self::Expired => "expired",
            Self::Disabled => "disabled",
        }
    }
}

/// What `entry` does for `tenant` on `date`: `None` when it does not reach the
/// tenant. With no tenant, an entry that names `tenants` reaches none. The
/// `expires` day is the last it applies; an `expires` that is no date (which
/// `validate` refuses) applies to nothing.
pub fn status(entry: &Exclusion, tenant: Option<&str>, date: jiff::civil::Date) -> Option<Status> {
    let reaches = entry.tenants.as_ref().is_none_or(|tenants| {
        tenant.is_some_and(|tenant| tenants.iter().any(|name| name == tenant))
    });
    if !reaches {
        return None;
    }
    let current = entry
        .expires
        .as_deref()
        .is_none_or(|expires| exclusion::date(expires).is_some_and(|expires| date <= expires));
    Some(match (entry.enabled, current) {
        (false, _) => Status::Disabled,
        (true, false) => Status::Expired,
        (true, true) => Status::Applied,
    })
}

/// Whether `entry` applies to `tenant` on `date` ([`status`]).
pub fn applies(entry: &Exclusion, tenant: &str, date: jiff::civil::Date) -> bool {
    status(entry, Some(tenant), date) == Some(Status::Applied)
}

/// The `exclusions` a rule's block for `platform` writes.
fn written(rule: &Json, platform: PlatformId) -> Option<&Json> {
    rule.get("configurations")
        .and_then(|configurations| configurations.get(platform.as_str()))
        .and_then(|block| block.get("exclusions"))
        .filter(|written| !written.is_null())
}

/// An entry of `exclusions.toml` that targets one block.
#[derive(Debug, Clone, PartialEq)]
pub struct FileEntry {
    /// The entry as the block's platform reads it.
    pub exclusion: Exclusion,
    /// What its digest covers: the compact, key-sorted JSON of its `match`
    /// for the platform.
    pub content: String,
}

/// The entries of `file` that target the `platform` block of rule `uuid`,
/// whose document is `block`, by name.
///
/// # Errors
///
/// One `exclusion_invalid` when `file` is faulty: which rules it excludes is
/// then not known, so nothing is compiled without it.
pub fn targeting(
    file: &WorkspaceExclusions,
    uuid: &str,
    block: Option<&Json>,
    platform: &str,
) -> Result<Vec<FileEntry>, Vec<Finding>> {
    if let Some(fault) = file.fault() {
        return Err(vec![Finding {
            code: codes::EXCLUSION_INVALID,
            index: None,
            message: fault,
        }]);
    }
    let Some(block) = block else {
        return Ok(Vec::new());
    };
    let status = block
        .get("status")
        .and_then(Json::as_str)
        .unwrap_or_default();
    let flags: Vec<String> = match block.get("flags") {
        Some(Json::Array(items)) => items
            .iter()
            .filter_map(|item| item.as_str().map(str::to_owned))
            .collect(),
        _ => Vec::new(),
    };
    let mut found: Vec<FileEntry> = file
        .entries
        .iter()
        .filter(|entry| entry.targets(uuid, platform, status, &flags))
        .filter_map(|entry| {
            let written = entry.platforms.get(platform)?.written.clone();
            Some(FileEntry {
                exclusion: entry.on(platform)?,
                content: serde_json::json!({ "match": written }).to_string(),
            })
        })
        .collect();
    found.sort_by(|a, b| a.exclusion.name.cmp(&b.exclusion.name));
    Ok(found)
}

/// The block `rule`'s document holds for `platform`.
fn block_of<'j>(rule: &'j Json, platform: &str) -> Option<&'j Json> {
    rule.get("configurations")
        .and_then(|configurations| configurations.get(platform))
}

/// The `exclusions` of a plan's row (exclusions 1.0, "Applying at deploy"):
/// each entry of `rule`'s `platform` block, then each of `file` that targets
/// it, that reaches `tenant`, by name, with what it does there on `date`.
/// Empty for a platform that compiles none; a list or a file that does not
/// read adds nothing (its rule fails to compile).
pub fn listed(
    rule: &Json,
    platform: PlatformId,
    tenant: Option<&str>,
    date: jiff::civil::Date,
    file: &WorkspaceExclusions,
) -> Vec<Json> {
    if !compiles(platform) {
        return Vec::new();
    }
    let mut entries = read(written(rule, platform), platform).unwrap_or_default();
    entries.sort_by(|a, b| a.name.cmp(&b.name));
    let uuid = rule
        .get("metadata")
        .and_then(|metadata| metadata.get("uuid"))
        .and_then(Json::as_str)
        .unwrap_or_default();
    let block = block_of(rule, platform.as_str());
    let shared = targeting(file, uuid, block, platform.as_str()).unwrap_or_default();
    entries
        .into_iter()
        .map(|entry| (RULE_SOURCE, entry))
        .chain(
            shared
                .into_iter()
                .map(|entry| (WORKSPACE_SOURCE, entry.exclusion)),
        )
        .filter_map(|(source, entry)| {
            let status = status(&entry, tenant, date)?;
            let mut row = Object::new();
            row.insert("name".into(), entry.name.into());
            row.insert("source".into(), source.into());
            row.insert("mode".into(), "inline".into());
            row.insert("status".into(), status.as_str().into());
            row.insert(
                "expires".into(),
                entry.expires.map_or(Json::Null, Json::Str),
            );
            row.insert("reason".into(), entry.reason.into());
            row.insert("owner".into(), entry.owner.into());
            Some(Json::Object(row))
        })
        .collect()
}

/// Adds `exclusions` ([`listed`]) to each row of a plan's `changes` that has
/// some: `rule_of` gives the document of the rule a row names. A deletion
/// compiles nothing, so its row lists nothing.
pub fn annotate(
    rows: &mut [Json],
    date: jiff::civil::Date,
    file: &WorkspaceExclusions,
    rule_of: &dyn Fn(&str) -> Option<Json>,
) {
    for row in rows {
        let text = |key: &str| row.get(key).and_then(Json::as_str);
        if text("action") == Some("delete") {
            continue;
        }
        let Some(platform) = text("platform").and_then(PlatformId::parse) else {
            continue;
        };
        let Some(rule) = text("uuid").and_then(rule_of) else {
            continue;
        };
        let found = listed(&rule, platform, text("tenant"), date, file);
        if found.is_empty() {
            continue;
        }
        if let Json::Object(row) = row {
            row.insert("exclusions".into(), Json::Array(found));
        }
    }
}

/// The `source` of an entry written in a rule.
pub const RULE_SOURCE: &str = "rule";

/// The `source` of an entry of `exclusions.toml`.
pub const WORKSPACE_SOURCE: &str = "workspace";

/// One entry a deploy compiled into a rule, as the record of applied
/// exclusions needs it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Compiled {
    /// Its name.
    pub name: String,
    /// Its `expires`, when it has one.
    pub expires: Option<String>,
    /// What its digest covers (exclusions 1.0, "The record"): the compact,
    /// key-sorted JSON of its `match`, or of its `raw` and `let`, as written.
    pub content: String,
    /// It is an entry of `exclusions.toml`, not of the rule.
    pub workspace: bool,
}

/// The entries of `written`, the `exclusions` of a `platform` block, that a
/// deploy on `date` compiles for `tenant`, by name.
///
/// # Errors
///
/// [`read`]'s.
pub fn compiled_entries(
    written: Option<&Json>,
    platform: PlatformId,
    tenant: &str,
    date: jiff::civil::Date,
) -> Result<Vec<Compiled>, Vec<Finding>> {
    let entries = read(written, platform)?;
    let items: &[Json] = match written {
        Some(Json::Array(items)) => items,
        _ => &[],
    };
    let mut found: Vec<Compiled> = entries
        .iter()
        .filter(|entry| applies(entry, tenant, date))
        .map(|entry| Compiled {
            name: entry.name.clone(),
            expires: entry.expires.clone(),
            content: items
                .iter()
                .find(|item| item.get("name").and_then(Json::as_str) == Some(&entry.name))
                .map(content)
                .unwrap_or_default(),
            workspace: false,
        })
        .collect();
    found.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(found)
}

/// [`compiled_entries`] of the block `rule` holds for `platform`, on the
/// run's date, then the entries of `exclusions.toml` that apply to it.
///
/// # Errors
///
/// [`read`]'s and [`targeting`]'s.
pub fn compiled_block(
    cx: &crate::Context<'_>,
    rule: &crate::rule::Rule,
    platform: PlatformId,
    tenant: &str,
) -> Result<Vec<Compiled>, Vec<Finding>> {
    let mut found = compiled_entries(block_written(rule, platform), platform, tenant, cx.today)?;
    found.extend(
        shared(cx, rule, platform.as_str())?
            .into_iter()
            .filter(|entry| applies(&entry.exclusion, tenant, cx.today))
            .map(|entry| Compiled {
                name: entry.exclusion.name,
                expires: entry.exclusion.expires,
                content: entry.content,
                workspace: true,
            }),
    );
    Ok(found)
}

/// [`targeting`] of `rule`'s `platform` block with the run's file.
///
/// # Errors
///
/// [`targeting`]'s.
pub fn shared(
    cx: &crate::Context<'_>,
    rule: &crate::rule::Rule,
    platform: &str,
) -> Result<Vec<FileEntry>, Vec<Finding>> {
    targeting(
        &cx.config.exclusions,
        &rule.uuid,
        rule.block(platform),
        platform,
    )
}

/// Why a deploy must not send `rule` to `tenant` of a `platform` that
/// compiles no exclusion, if it must not: an entry applies there, which would
/// be dropped, or `exclusions.toml` is faulty (exclusions 1.0, "An entry that
/// applies and cannot be compiled"). `None` for a platform that compiles
/// them: its compiler refuses there.
pub fn unsupported(
    cx: &crate::Context<'_>,
    rule: &crate::rule::Rule,
    platform: &str,
    tenant: &str,
) -> Option<Finding> {
    if PlatformId::parse(platform).is_some_and(compiles) {
        return None;
    }
    let block = rule.block(platform)?;
    let shared = match shared(cx, rule, platform) {
        Ok(shared) => shared,
        Err(findings) => return findings.into_iter().next(),
    };
    let own = block
        .get("exclusions")
        .filter(|written| !written.is_null())
        .and_then(|written| crate::typed::json_node(written).ok())
        .map(|node| exclusion::read(node.node(), platform).entries)
        .unwrap_or_default();
    let mut names: Vec<String> = own
        .into_iter()
        .map(|entry| entry.exclusion)
        .chain(shared.into_iter().map(|entry| entry.exclusion))
        .filter(|entry| applies(entry, tenant, cx.today))
        .map(|entry| format!("`{}`", entry.name))
        .collect();
    if names.is_empty() {
        return None;
    }
    names.sort();
    Some(Finding {
        code: codes::EXCLUSION_UNSUPPORTED,
        index: None,
        message: format!(
            "{platform} does not compile exclusions, so {} would not apply on tenant {tenant}; \
             only sentinel and microsoft_defender do",
            names.join(", ")
        ),
    })
}

fn block_written(rule: &crate::rule::Rule, platform: PlatformId) -> Option<&Json> {
    rule.block(platform.as_str())
        .and_then(|block| block.get("exclusions"))
        .filter(|written| !written.is_null())
}

/// The text of an entry that its digest covers. `serde_json`'s map holds its
/// keys in order, and its compact writer keeps non-ASCII text as it is.
fn content(entry: &Json) -> String {
    let covered: serde_json::Map<String, serde_json::Value> = ["match", "raw", "let"]
        .into_iter()
        .filter_map(|key| {
            let value = serde_json::to_value(entry.get(key)?).ok()?;
            Some((key.to_owned(), value))
        })
        .collect();
    serde_json::Value::Object(covered).to_string()
}

/// The entries a block writes at `exclusions`, read by the model's reader.
///
/// # Errors
///
/// One `exclusion_invalid` or `exclusion_field` per fault: nothing is compiled from a list
/// that has one, so an entry is never dropped without a word.
pub fn read(written: Option<&Json>, platform: PlatformId) -> Result<Vec<Exclusion>, Vec<Finding>> {
    let Some(written) = written else {
        return Ok(Vec::new());
    };
    let node = crate::typed::json_node(written).map_err(|error| {
        vec![Finding {
            code: codes::EXCLUSION_INVALID,
            index: None,
            message: error.to_string(),
        }]
    })?;
    let found = exclusion::read(node.node(), platform.as_str());
    if found.faults.is_empty() {
        return Ok(found
            .entries
            .into_iter()
            .map(|entry| entry.exclusion)
            .collect());
    }
    Err(found
        .faults
        .into_iter()
        .map(|fault| Finding {
            code: fault.code,
            index: None,
            message: fault.message,
        })
        .collect())
}

/// [`compile`] of the list a block writes at `exclusions`.
///
/// # Errors
///
/// [`read`]'s, then [`compile`]'s.
pub fn compile_written(
    base: &str,
    written: Option<&Json>,
    platform: PlatformId,
    tenant: &str,
    date: jiff::civil::Date,
) -> Result<String, Vec<Finding>> {
    let entries = read(written, platform)?;
    compile(base, &entries, platform, tenant, date)
}

/// [`compile_written`] of the block `rule` holds for `platform`, on the
/// run's date ([`crate::Context::today`]).
pub(crate) fn compile_block(
    cx: &crate::Context<'_>,
    rule: &crate::rule::Rule,
    base: &str,
    platform: PlatformId,
    tenant: &str,
) -> Result<String, Vec<Finding>> {
    let entries = read(block_written(rule, platform), platform)?;
    let shared: Vec<Exclusion> = shared(cx, rule, platform.as_str())?
        .into_iter()
        .map(|entry| entry.exclusion)
        .collect();
    compile_with(base, &entries, &shared, platform, tenant, cx.today)
}

/// The compile failure of `findings` for the `platform` block, at the first
/// finding's entry.
pub(crate) fn refused(
    display: &str,
    platform: &str,
    findings: &[Finding],
) -> crate::rule::CompileError {
    let mut error = crate::rule::CompileError::failed(display, &described(findings));
    error.hint = Some(crate::typed::REFUSED_HINT.to_owned());
    let index = findings.first().and_then(|finding| finding.index);
    let mut field = vec!["configurations", platform, "exclusions"];
    let index = index.map(|index| index.to_string());
    field.extend(index.as_deref());
    error.at(&field)
}

/// The query `base` of a `platform` block (`sentinel` or
/// `microsoft_defender`) with the entries of `exclusions` that apply to
/// `tenant` on `date`. With none, `base` as it is.
///
/// # Errors
///
/// Every finding of the applicable entries: a `let` that cannot be written
/// ([`let_faults`]), a `raw` that is no filter, or a compiled query the
/// language check refuses where it passes the query alone.
pub fn compile(
    base: &str,
    exclusions: &[Exclusion],
    platform: PlatformId,
    tenant: &str,
    date: jiff::civil::Date,
) -> Result<String, Vec<Finding>> {
    compile_with(base, exclusions, &[], platform, tenant, date)
}

/// [`compile`] with the entries of `exclusions.toml` that target the block
/// (`shared`): the rule's applicable entries are written first, then the
/// file's, each in name order.
///
/// # Errors
///
/// [`compile`]'s, and `exclusion_duplicate` for a name both lists hold.
pub fn compile_with(
    base: &str,
    exclusions: &[Exclusion],
    shared: &[Exclusion],
    platform: PlatformId,
    tenant: &str,
    date: jiff::civil::Date,
) -> Result<String, Vec<Finding>> {
    let twice = in_both(exclusions, shared);
    if !twice.is_empty() {
        return Err(twice);
    }
    let mut own: Vec<(usize, &Exclusion)> = exclusions
        .iter()
        .enumerate()
        .filter(|(_, entry)| applies(entry, tenant, date))
        .collect();
    own.sort_by(|(_, a), (_, b)| a.name.cmp(&b.name));
    let mut file: Vec<&Exclusion> = shared
        .iter()
        .filter(|entry| applies(entry, tenant, date))
        .collect();
    file.sort_by(|a, b| a.name.cmp(&b.name));
    if own.is_empty() && file.is_empty() {
        return Ok(base.to_owned());
    }
    let mut findings = duplicate_names(&own);
    findings.extend(let_findings(&own));
    findings.extend(shadowed_lets(base, &own));
    findings.extend(raw_faults(&own));
    if !findings.is_empty() {
        return Err(findings);
    }
    let lets = lets(&own);
    let applicable: Vec<(Option<usize>, &Exclusion)> = own
        .into_iter()
        .map(|(index, entry)| (Some(index), entry))
        .chain(file.into_iter().map(|entry| (None, entry)))
        .collect();
    let query = assemble(base, &lets, &applicable);
    match language_fault(base, &query, platform) {
        None => Ok(query),
        Some(error) => Err(vec![attributed(base, &lets, &applicable, platform, &error)]),
    }
}

/// Names a rule's list and the file's entries that target its block share.
fn in_both(exclusions: &[Exclusion], shared: &[Exclusion]) -> Vec<Finding> {
    exclusions
        .iter()
        .enumerate()
        .filter(|(_, entry)| shared.iter().any(|other| other.name == entry.name))
        .map(|(index, entry)| Finding {
            code: codes::EXCLUSION_DUPLICATE,
            index: Some(index),
            message: format!(
                "exclusion `{}`: the name is also an entry of exclusions.toml that targets \
                 this rule",
                entry.name
            ),
        })
        .collect()
}

/// Entries that apply together under one name (`exclusion_duplicate`): the
/// record of applied exclusions tells them apart by name alone. `applicable`
/// is in name order.
fn duplicate_names(applicable: &[(usize, &Exclusion)]) -> Vec<Finding> {
    applicable
        .windows(2)
        .filter_map(|pair| match pair {
            [(_, first), (index, second)] if first.name == second.name => Some(Finding {
                code: codes::EXCLUSION_DUPLICATE,
                index: Some(*index),
                message: format!("exclusion `{}`: the name is used twice", second.name),
            }),
            _ => None,
        })
        .collect()
}

/// The `let` faults of entries that apply together
/// ([`opentide_workspace::validate::exclusions::let_faults`]).
fn let_findings(applicable: &[(usize, &Exclusion)]) -> Vec<Finding> {
    let_faults(applicable)
        .into_iter()
        .map(|(index, message)| Finding {
            code: codes::EXCLUSION_LET,
            index: Some(index),
            message,
        })
        .collect()
}

/// The `let`s of the entries the query already declares.
fn shadowed_lets(base: &str, applicable: &[(usize, &Exclusion)]) -> Vec<Finding> {
    if applicable.iter().all(|(_, entry)| entry.r#let.is_none()) {
        return Vec::new();
    }
    let declared = filters::declared_lets(base);
    applicable
        .iter()
        .flat_map(|&(index, entry)| {
            entry
                .r#let
                .iter()
                .flatten()
                .filter(|(name, _)| declared.contains(name))
                .map(move |(name, _)| Finding {
                    code: codes::EXCLUSION_LET,
                    index: Some(index),
                    message: format!(
                        "exclusion `{}`: the query already declares `let` {name}",
                        entry.name
                    ),
                })
        })
        .collect()
}

fn raw_faults(applicable: &[(usize, &Exclusion)]) -> Vec<Finding> {
    applicable
        .iter()
        .filter_map(|&(index, entry)| {
            let fault = filters::filter_fault(entry.raw.as_deref()?)?;
            Some(Finding {
                code: codes::EXCLUSION_NOT_A_FILTER,
                index: Some(index),
                message: format!("exclusion `{}`: `raw` {fault}", entry.name),
            })
        })
        .collect()
}

fn lets(applicable: &[(usize, &Exclusion)]) -> IndexMap<String, String> {
    let mut lets = IndexMap::new();
    for (_, entry) in applicable {
        for (name, value) in entry.r#let.iter().flatten() {
            if let Some(literal) = let_literal(value.node().value()) {
                lets.insert(name.clone(), literal);
            }
        }
    }
    lets
}

fn assemble(
    base: &str,
    lets: &IndexMap<String, String>,
    applicable: &[(Option<usize>, &Exclusion)],
) -> String {
    let mut query = String::new();
    for (name, value) in lets {
        query.push_str(&format!("let {name} = {value};\n"));
    }
    query.push_str(base.trim_end());
    let terms: Vec<String> = applicable
        .iter()
        .filter_map(|(_, entry)| entry.r#match.as_deref())
        .map(|conditions| {
            let conditions: Vec<String> = conditions.iter().map(predicate).collect();
            format!("({})", conditions.join(" and "))
        })
        .collect();
    if !terms.is_empty() {
        query.push_str(&format!("\n| where not({})", terms.join(" or ")));
    }
    for raw in applicable
        .iter()
        .filter_map(|(_, entry)| entry.raw.as_deref())
    {
        query.push('\n');
        query.push_str(raw.trim());
    }
    query
}

/// One condition in KQL. Text compares without case (`=~`, `in~`); numbers
/// and booleans, which have none and which `=~` does not take, with `==` and
/// `in`. A comparison that answers null on a missing value (a number, a
/// boolean, an address) is in `coalesce(..., false)`, since `not(null)` is null
/// and `where` drops the row.
fn predicate(condition: &Condition) -> String {
    let field = field(&condition.field);
    // A property of a dynamic column is compared as text.
    let text = if condition.field.contains('.') {
        format!("tostring({field})")
    } else {
        field.clone()
    };
    match &condition.operator {
        Operator::Is(values) => {
            let (strings, others): (Vec<&Literal>, Vec<&Literal>) = values
                .iter()
                .partition(|value| matches!(value, Literal::Str(_)));
            let strings: Vec<String> = strings.into_iter().map(literal).collect();
            let others: Vec<String> = others.into_iter().map(literal).collect();
            let mut parts = Vec::new();
            match strings.as_slice() {
                [] => {}
                [one] => parts.push(format!("{text} =~ {one}")),
                many => parts.push(format!("{text} in~ ({})", many.join(", "))),
            }
            match others.as_slice() {
                [] => {}
                [one] => parts.push(format!("coalesce({field} == {one}, false)")),
                many => parts.push(format!("coalesce({field} in ({}), false)", many.join(", "))),
            }
            any_of(&parts)
        }
        Operator::Contains(value) => format!("{text} contains {}", kql_string(value)),
        Operator::StartsWith(value) => format!("{text} startswith {}", kql_string(value)),
        Operator::EndsWith(value) => format!("{text} endswith {}", kql_string(value)),
        Operator::Cidr(ranges) => {
            // KQL has one function per address family.
            let (v6, v4): (Vec<&String>, Vec<&String>) =
                ranges.iter().partition(|range| range.contains(':'));
            let parts: Vec<String> = [("ipv4_is_in_any_range", v4), ("ipv6_is_in_any_range", v6)]
                .into_iter()
                .filter(|(_, ranges)| !ranges.is_empty())
                .map(|(function, ranges)| {
                    let ranges: Vec<String> =
                        ranges.into_iter().map(|range| kql_string(range)).collect();
                    format!("coalesce({function}({text}, {}), false)", ranges.join(", "))
                })
                .collect();
            any_of(&parts)
        }
    }
}

/// `parts` as one predicate that holds when any does.
fn any_of(parts: &[String]) -> String {
    match parts {
        [one] => one.clone(),
        many => format!("({})", many.join(" or ")),
    }
}

/// A field as KQL takes it: a column, then the properties read of it. Each
/// name is bare when it is a plain identifier, else bracketed (`['where']`).
fn field(name: &str) -> String {
    let mut written = String::new();
    for (at, part) in name.split('.').enumerate() {
        if filters::is_identifier(part) {
            if at > 0 {
                written.push('.');
            }
            written.push_str(part);
        } else {
            let part = part.replace('\\', "\\\\").replace('\'', "\\'");
            written.push_str(&format!("['{part}']"));
        }
    }
    written
}

fn literal(value: &Literal) -> String {
    match value {
        Literal::Bool(flag) => flag.to_string(),
        Literal::Int(integer) => integer.to_string(),
        Literal::Float(float) => kql_real(*float),
        Literal::Str(text) => kql_string(text),
    }
}

/// The errors the language check finds in `query`, by code and message.
fn errors(query: &str, platform: PlatformId) -> Vec<(String, String)> {
    let dialect = Dialect::for_platform(platform.as_str());
    opentide_kql::analyze(query, dialect)
        .diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| (diagnostic.code, diagnostic.message))
        .collect()
}

/// The first error of `compiled` that `base` does not have.
fn language_fault(base: &str, compiled: &str, platform: PlatformId) -> Option<String> {
    let found = errors(compiled, platform);
    if found.is_empty() {
        return None;
    }
    let alone = errors(base, platform);
    found
        .into_iter()
        .find(|error| !alone.contains(error))
        .map(|(_, message)| message)
}

/// The `exclusion_query` finding, on the first entry that alone (with every
/// `let`) breaks the query, else on none.
fn attributed(
    base: &str,
    lets: &IndexMap<String, String>,
    applicable: &[(Option<usize>, &Exclusion)],
    platform: PlatformId,
    error: &str,
) -> Finding {
    let at_fault = applicable.iter().find(|one| {
        let query = assemble(base, lets, std::slice::from_ref(*one));
        language_fault(base, &query, platform).is_some()
    });
    let named = match at_fault {
        Some((_, entry)) => format!("exclusion `{}`", entry.name),
        None => "the exclusions together".to_owned(),
    };
    Finding {
        code: codes::EXCLUSION_QUERY,
        index: at_fault.and_then(|(index, _)| *index),
        message: format!("{named}: the compiled query fails the KQL check: {error}"),
    }
}

pub mod select;

#[cfg(test)]
mod tests;
