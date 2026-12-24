//! A rule's exclusions compiled into its query (RFC 0025, "Compiling an
//! exclusion"): the one KQL compiler, which deploy, the dry run, `opentide
//! query --rule`, `validate` and the language server all call
//! (`opentide_compile::exclusions` re-exports it; it lives here because the
//! language server's browser build cannot hold the compile crate).
//!
//! A rule's entries are its block's and those of `exclusions.toml` that
//! target the block ([`targeting`]). The ones that apply to a tenant on a
//! date, the rule's then the file's, each in name order, are written as: the
//! `let` statements of the `raw` entries, the query, one
//! `| where not((E1) or (E2))` of the `match` entries, then each `raw` text.
//! The date is an argument: nothing here reads a clock.
//!
//! Verus: out of scope (rule 1): lays out filter text; the quoting is `kql_string`'s, on the proved escape table, and what the query keeps is Kusto's to say

use indexmap::IndexMap;
use opentide_core::json::Json;
use opentide_core::{Severity, codes};
use opentide_kql::{Dialect, filters, kql_string};
use opentide_schema::configuration::exclusions::WorkspaceExclusions;
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion::{self, Condition, Literal, Operator};
use opentide_schema::platforms::{self, ExclusionSupport, PlatformId};

use crate::validate::exclusions::{kql_real, let_faults, let_literal};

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

/// The findings as one sentence.
pub fn described(findings: &[Finding]) -> String {
    let reasons: Vec<String> = findings.iter().map(ToString::to_string).collect();
    reasons.join("; ")
}

/// Whether this opentide compiles the exclusions of `platform`, as the
/// registry says ([`ExclusionSupport::Available`]).
pub fn compiles(platform: PlatformId) -> bool {
    platform.spec().exclusions.is_available()
}

/// Why the entries of a `platform` rule whose block is `block` do not
/// compile, or `None` when they do: the platform, or the kind of rule, takes
/// none, or this opentide does not compile them yet. Every `validate`, deploy
/// and query refusal (`exclusion_unsupported`) says it in these words. A
/// plugin platform takes none.
pub fn refusal(platform: &str, block: Option<&Json>) -> Option<String> {
    let Some(row) = platforms::get(platform) else {
        return Some(format!(
            "{platform} is a plugin platform, which cannot take exclusions"
        ));
    };
    let text = |key: &str| block.and_then(|block| block.get(key)?.as_str());
    let kind = match PlatformId::parse(platform) {
        Some(PlatformId::Harfanglab)
            if block.is_some_and(|block| block.get("yara").is_some_and(Json::is_filled)) =>
        {
            Some("a YARA rule")
        }
        Some(PlatformId::Elastic) if text("type") == Some("machine_learning") => {
            Some("a machine_learning rule")
        }
        _ => None,
    };
    match (row.exclusions, kind) {
        (ExclusionSupport::Unsupported, _) => Some(format!("{platform} cannot take exclusions")),
        (_, Some(kind)) => Some(format!("{kind} of {platform} cannot take exclusions")),
        (ExclusionSupport::Pending(_), None) => Some(format!(
            "this opentide does not compile the exclusions of {platform} yet"
        )),
        (ExclusionSupport::Available(_), None) => None,
    }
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
    let node = crate::json_node::json_node(written).map_err(|error| {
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
    let assembled = assembled(base, exclusions, shared, platform, tenant, date);
    if assembled.faults.is_empty() {
        Ok(assembled.compiled)
    } else {
        Err(assembled
            .faults
            .into_iter()
            .map(|fault| fault.finding)
            .collect())
    }
}

/// The entries that apply to one tenant, by name: the rule's (each with its
/// index), then the file's.
type Applicable<'e> = (Vec<(usize, &'e Exclusion)>, Vec<&'e Exclusion>);

fn applicable<'e>(
    exclusions: &'e [Exclusion],
    shared: &'e [Exclusion],
    tenant: &str,
    date: jiff::civil::Date,
) -> Applicable<'e> {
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
    (own, file)
}

/// The text one tenant's entries compile to, faulty or not.
struct Assembled {
    compiled: String,
    faults: Vec<Fault>,
}

/// [`compile_with`]'s text, kept when something is wrong with it: an editor
/// shows it beside its findings.
fn assembled(
    base: &str,
    exclusions: &[Exclusion],
    shared: &[Exclusion],
    platform: PlatformId,
    tenant: &str,
    date: jiff::civil::Date,
) -> Assembled {
    let (own, file) = applicable(exclusions, shared, tenant, date);
    if own.is_empty() && file.is_empty() {
        return Assembled {
            compiled: base.to_owned(),
            faults: Vec::new(),
        };
    }
    let mut findings = duplicate_names(&own);
    findings.extend(let_findings(&own));
    findings.extend(shadowed_lets(base, &own));
    findings.extend(raw_faults(&own));
    let lets = lets(&own);
    let applicable: Vec<(Option<usize>, &Exclusion)> = own
        .into_iter()
        .map(|(index, entry)| (Some(index), entry))
        .chain(file.into_iter().map(|entry| (None, entry)))
        .collect();
    let compiled = assemble(base, &lets, &applicable);
    let faults = if findings.is_empty() {
        language_fault(base, &compiled, platform)
            .map(|error| attributed(base, &lets, &applicable, platform, &error))
            .into_iter()
            .collect()
    } else {
        findings
            .into_iter()
            .map(|finding| Fault {
                culprit: finding.index.map_or(Culprit::Together, Culprit::Rule),
                finding,
            })
            .collect()
    };
    Assembled { compiled, faults }
}

/// Which entry a [`Fault`] is of.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Culprit {
    /// An entry of the rule's block, by its index in `exclusions`.
    Rule(usize),
    /// An entry of `exclusions.toml`, by name.
    Workspace(String),
    /// No one entry: the query fails only with them together.
    Together,
}

/// A finding and the entry it is of.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fault {
    /// What is wrong.
    pub finding: Finding,
    /// Whose entry it is.
    pub culprit: Culprit,
}

/// One query a block is deployed as, and the tenants it is deployed to.
#[derive(Debug, Clone, PartialEq)]
pub struct Variant {
    /// The tenants whose set of applicable entries this is; empty for the
    /// query of a block no configured tenant takes.
    pub tenants: Vec<String>,
    /// The entries compiled into it, the rule's then the file's, each in
    /// name order, with where each is written.
    pub entries: Vec<(&'static str, Exclusion)>,
    /// The query as compiled; also what the faults are of.
    pub compiled: String,
    /// What is wrong with it.
    pub faults: Vec<Fault>,
}

/// The queries of a block for `tenants`, one for each distinct set of entries
/// that apply on `date` (exclusions 1.0, "The language server"): tenants with
/// one set share one compile. With no tenant, the query of the entries that
/// name none.
pub fn variants(
    base: &str,
    exclusions: &[Exclusion],
    shared: &[Exclusion],
    platform: PlatformId,
    tenants: &[String],
    date: jiff::civil::Date,
) -> Vec<Variant> {
    let none = [String::new()];
    let tenants = if tenants.is_empty() {
        &none[..]
    } else {
        tenants
    };
    let mut sets: IndexMap<(Vec<usize>, Vec<String>), Vec<&String>> = IndexMap::new();
    for tenant in tenants {
        let (own, file) = applicable(exclusions, shared, tenant, date);
        let key = (
            own.iter().map(|(index, _)| *index).collect(),
            file.iter().map(|entry| entry.name.clone()).collect(),
        );
        sets.entry(key).or_default().push(tenant);
    }
    sets.into_values()
        .map(|members| {
            let tenant = members.first().map_or("", |tenant| tenant.as_str());
            let (own, file) = applicable(exclusions, shared, tenant, date);
            let entries = own
                .iter()
                .map(|(_, entry)| (RULE_SOURCE, (*entry).clone()))
                .chain(
                    file.iter()
                        .map(|entry| (WORKSPACE_SOURCE, (*entry).clone())),
                )
                .collect();
            let assembled = assembled(base, exclusions, shared, platform, tenant, date);
            Variant {
                tenants: members
                    .into_iter()
                    .filter(|tenant| !tenant.is_empty())
                    .cloned()
                    .collect(),
                entries,
                compiled: assembled.compiled,
                faults: assembled.faults,
            }
        })
        .collect()
}

/// The `source` of an entry written in a rule.
pub const RULE_SOURCE: &str = "rule";

/// The `source` of an entry of `exclusions.toml`.
pub const WORKSPACE_SOURCE: &str = "workspace";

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
/// ([`crate::validate::exclusions::let_faults`]).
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

/// The `exclusion_query` finding, of the first entry that alone (with every
/// `let`) breaks the query, else of none.
fn attributed(
    base: &str,
    lets: &IndexMap<String, String>,
    applicable: &[(Option<usize>, &Exclusion)],
    platform: PlatformId,
    error: &str,
) -> Fault {
    let at_fault = applicable.iter().find(|one| {
        let query = assemble(base, lets, std::slice::from_ref(*one));
        language_fault(base, &query, platform).is_some()
    });
    let (named, culprit, index) = match at_fault {
        Some((index, entry)) => (
            format!("exclusion `{}`", entry.name),
            index.map_or_else(|| Culprit::Workspace(entry.name.clone()), Culprit::Rule),
            *index,
        ),
        None => (
            "the exclusions together".to_owned(),
            Culprit::Together,
            None,
        ),
    };
    Fault {
        finding: Finding {
            code: codes::EXCLUSION_QUERY,
            index,
            message: format!("{named}: the compiled query fails the KQL check: {error}"),
        },
        culprit,
    }
}
