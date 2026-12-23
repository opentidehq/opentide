//! A rule's exclusions compiled into its query (RFC 0025, "Compiling an
//! exclusion"): the one KQL compiler, which deploy, the dry run, `opentide
//! query --rule` and `validate` all call.
//!
//! The entries that apply to a tenant on a date are written as: the `let`
//! statements of the `raw` entries, the query, each `raw` text in the block's
//! order, then one `| where not((E1) or (E2))` of the `match` entries in name
//! order. The date is an argument: nothing here reads a clock.
//!
//! Verus: out of scope (rule 1): lays out filter text; the quoting is `kql_string`'s, on the proved escape table, and what the query keeps is Kusto's to say

use indexmap::IndexMap;
use opentide_core::{Severity, codes};
use opentide_kql::{Dialect, filters, kql_string};
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion::{self, Condition, Literal, Operator};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::validate::exclusions::{kql_real, let_faults, let_literal};

use crate::json::Json;

/// What is wrong with a block's exclusions for one tenant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// `exclusion_invalid`, `exclusion_let`, `exclusion_not_a_filter` or
    /// `exclusion_query`.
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

/// Whether `entry` applies to `tenant` on `date`: it reaches the tenant, is
/// enabled, and `date` is not past its `expires`. An entry whose `expires` is
/// no date (which `validate` refuses) applies to nothing.
pub fn applies(entry: &Exclusion, tenant: &str, date: jiff::civil::Date) -> bool {
    entry.enabled
        && entry
            .tenants
            .as_ref()
            .is_none_or(|tenants| tenants.iter().any(|name| name == tenant))
        && entry
            .expires
            .as_deref()
            .is_none_or(|expires| exclusion::date(expires).is_some_and(|expires| date <= expires))
}

/// The entries a block writes at `exclusions`, read by the model's reader.
///
/// # Errors
///
/// One `exclusion_invalid` per shape fault: nothing is compiled from a list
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
            code: codes::EXCLUSION_INVALID,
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
    let written = rule
        .block(platform.as_str())
        .and_then(|block| block.get("exclusions"))
        .filter(|written| !written.is_null());
    compile_written(base, written, platform, tenant, cx.today)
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
    let applicable: Vec<(usize, &Exclusion)> = exclusions
        .iter()
        .enumerate()
        .filter(|(_, entry)| applies(entry, tenant, date))
        .collect();
    if applicable.is_empty() {
        return Ok(base.to_owned());
    }
    let mut findings = let_findings(&applicable);
    findings.extend(shadowed_lets(base, &applicable));
    findings.extend(raw_faults(&applicable));
    if !findings.is_empty() {
        return Err(findings);
    }
    let lets = lets(&applicable);
    let query = assemble(base, &lets, &applicable);
    match language_fault(base, &query, platform) {
        None => Ok(query),
        Some(error) => Err(vec![attributed(base, &lets, &applicable, platform, &error)]),
    }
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
    applicable: &[(usize, &Exclusion)],
) -> String {
    let mut query = String::new();
    for (name, value) in lets {
        query.push_str(&format!("let {name} = {value};\n"));
    }
    query.push_str(base);
    for (_, entry) in applicable {
        if let Some(raw) = &entry.raw {
            query.push('\n');
            query.push_str(raw);
        }
    }
    let mut matched: Vec<(&str, &[Condition])> = applicable
        .iter()
        .filter_map(|(_, entry)| Some((entry.name.as_str(), entry.r#match.as_deref()?)))
        .collect();
    matched.sort_by_key(|(name, _)| *name);
    if !matched.is_empty() {
        let terms: Vec<String> = matched
            .iter()
            .map(|(_, conditions)| {
                let conditions: Vec<String> = conditions.iter().map(predicate).collect();
                format!("({})", conditions.join(" and "))
            })
            .collect();
        query.push_str(&format!("\n| where not({})", terms.join(" or ")));
    }
    query
}

/// One condition in KQL. Text compares without case (`=~`, `in~`); numbers
/// and booleans, which have none and which `=~` does not take, with `==` and
/// `in`.
fn predicate(condition: &Condition) -> String {
    let field = field(&condition.field);
    match &condition.operator {
        Operator::Is(values) => {
            let text = values.iter().all(|value| matches!(value, Literal::Str(_)));
            let written: Vec<String> = values.iter().map(literal).collect();
            match written.as_slice() {
                [one] if text => format!("{field} =~ {one}"),
                [one] => format!("{field} == {one}"),
                many if text => format!("{field} in~ ({})", many.join(", ")),
                many => format!("{field} in ({})", many.join(", ")),
            }
        }
        Operator::Contains(text) => format!("{field} contains {}", kql_string(text)),
        Operator::StartsWith(text) => format!("{field} startswith {}", kql_string(text)),
        Operator::EndsWith(text) => format!("{field} endswith {}", kql_string(text)),
        Operator::Cidr(ranges) => {
            let ranges: Vec<String> = ranges.iter().map(|range| kql_string(range)).collect();
            format!("ipv4_is_in_any_range({field}, {})", ranges.join(", "))
        }
    }
}

/// A field name as KQL takes it: bare when it is a plain identifier, else
/// bracketed (`['a.b']`).
fn field(name: &str) -> String {
    if filters::is_identifier(name) {
        name.to_owned()
    } else {
        format!("['{}']", name.replace('\\', "\\\\").replace('\'', "\\'"))
    }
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
    applicable: &[(usize, &Exclusion)],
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
        index: at_fault.map(|(index, _)| *index),
        message: format!("{named}: the compiled query fails the KQL check: {error}"),
    }
}

#[cfg(test)]
mod tests;
