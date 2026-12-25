//! A rule's exclusions as a deploy takes them: the run's entries, the plan's
//! rows and what is compiled into a rule. The compiler itself is
//! [`opentide_workspace::exclusions`], re-exported here, which `validate` and
//! the language server call too.
//!
//! Verus: out of scope (rule 3): lays out a plan's rows and picks a run's entries by name

use std::path::Path;

use opentide_core::codes;
use opentide_core::stitched::{Piece, Whose};
use opentide_schema::configuration::exclusions::WorkspaceExclusions;
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion;
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_workspace::FileSystem;
use opentide_workspace::state::exclusions::{self as state, Applied, Record};

pub use opentide_workspace::exclusions::{
    FileEntry, Finding, Lands, RULE_SOURCE, Status, Takes, Target, WORKSPACE_SOURCE, Written,
    applies, compile, compile_with, compile_written, compiles, described, lands, read, refusal,
    status, takes, targeting, written_with,
};

use crate::json::{Json, Object};
use crate::{modifiers, plan};

/// The UTC date of `at`: a run's date.
pub fn day(at: jiff::Timestamp) -> jiff::civil::Date {
    jiff::tz::TimeZone::UTC.to_datetime(at).date()
}

/// The `exclusions` a rule's block for `platform` writes.
fn written(rule: &Json, platform: PlatformId) -> Option<&Json> {
    rule.get("configurations")
        .and_then(|configurations| configurations.get(platform.as_str()))
        .and_then(|block| block.get("exclusions"))
        .filter(|written| !written.is_null())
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
    let mode = opentide_schema::platforms::Platform::of(platform)
        .exclusions
        .mode_name();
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
            row.insert("mode".into(), mode.into());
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

/// The tenants of `platform` that `rule`'s block reaches, and the rule as each is
/// sent it ([`modifiers::rule_for_tenant`]), in the configuration's order.
/// Which runs a tenant takes is not asked.
///
/// The rule is an error where a modifier cannot apply to it.
pub fn reached<'r>(
    config: &crate::config::Config,
    rule: &'r crate::rule::Rule,
    platform: PlatformId,
) -> Vec<(
    String,
    Result<std::borrow::Cow<'r, crate::rule::Rule>, String>,
)> {
    let key = PlatformKey::new(platform.as_str());
    let mut found = Vec::new();
    for tenant in plan::tenants(config, &key) {
        let tenant = plan::Tenant::from_config(tenant);
        let sent = modifiers::rule_for_tenant(
            modifiers::of_platform(config, &key),
            &key,
            rule,
            &tenant.name,
        );
        let block = sent
            .as_ref()
            .map_or(rule, |sent| sent)
            .block(platform.as_str());
        let listed = block.map(plan::listed_tenants).unwrap_or_default();
        if block.is_none()
            || plan::tenant_skip_reason(&tenant.name, tenant.manual, &listed).is_some()
        {
            continue;
        }
        let sent = sent.map_err(|error| {
            format!(
                "rule {} on tenant '{}': {}",
                rule.uuid, tenant.name, error.reason
            )
        });
        found.push((tenant.name, sent));
    }
    found
}

/// How many exclusions a page of `rule` keeps to itself, for each tenant its
/// `platform` block reaches: the block's that name the tenant and those of
/// `exclusions.toml` that target the block there. An entry with `enabled:
/// false` is not counted. Its date is not asked, so a page changes when a file
/// does and not overnight. `None` for a tenant whose entries do not read.
pub fn per_tenant(
    config: &crate::config::Config,
    rule: &crate::rule::Rule,
    platform: PlatformId,
) -> Vec<(String, Option<usize>)> {
    let count = |rule: &crate::rule::Rule, tenant: &String| {
        let block = rule.block(platform.as_str());
        let written = block
            .and_then(|block| block.get("exclusions"))
            .filter(|written| !written.is_null());
        let names = |entry: &Exclusion| {
            entry
                .tenants
                .as_ref()
                .map(|tenants| tenants.contains(tenant))
        };
        let own = read(written, platform).ok()?;
        let own = own
            .iter()
            .filter(|entry| entry.enabled && names(entry) == Some(true));
        let file = targeting(&config.exclusions, &rule.uuid, block, platform.as_str()).ok()?;
        let file = file
            .iter()
            .filter(|entry| entry.exclusion.enabled && names(&entry.exclusion) != Some(false));
        Some(own.count() + file.count())
    };
    reached(config, rule, platform)
        .into_iter()
        .map(|(tenant, sent)| {
            let found = sent.ok().and_then(|sent| count(&sent, &tenant));
            (tenant, found)
        })
        .collect()
}

/// Why a deploy must not send `rule` to `tenant` of a `platform` whose
/// exclusions do not compile ([`refusal`]), if it must not: an entry applies there, which would
/// be dropped, or `exclusions.toml` is faulty (exclusions 1.0, "An entry that
/// applies and cannot be compiled"). `None` for a platform that compiles
/// them: its compiler refuses what it cannot write.
pub fn unsupported(
    cx: &crate::Context<'_>,
    rule: &crate::rule::Rule,
    platform: &str,
    tenant: &str,
) -> Option<Finding> {
    let block = rule.block(platform)?;
    let why = refusal(platform, Some(block))?;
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
            "{why}, so {} would not apply on tenant {tenant}",
            names.join(", ")
        ),
    })
}

fn block_written(rule: &crate::rule::Rule, platform: PlatformId) -> Option<&Json> {
    rule.block(platform.as_str())
        .and_then(|block| block.get("exclusions"))
        .filter(|written| !written.is_null())
}

/// What the record of applied exclusions holds of the rule `uuid` on `tenant`
/// of `platform`, under the workspace `root`: nothing when there is no record.
///
/// # Errors
///
/// The record is there and does not read.
pub fn recorded(
    fs: &dyn FileSystem,
    root: &Path,
    uuid: &str,
    platform: &str,
    tenant: &str,
) -> Result<Vec<Applied>, String> {
    match fs.read(&state::path(root, uuid)) {
        Ok(bytes) => {
            Record::parse(&bytes, uuid).map(|record| record.get(platform, tenant).to_vec())
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(Vec::new()),
        Err(error) => Err(error.to_string()),
    }
}

/// Whether the query `tenant` holds for `rule` may hold a compiled exclusion,
/// so that it must not be written back into the rule (drift, "The
/// expectation"): the rule's block or an entry of `file` that targets it has
/// one, in force or not, or the record under `root` says the tenant was sent
/// one. A file or a record that does not read may hold one.
pub fn may_be_held_compiled(
    file: &WorkspaceExclusions,
    fs: &dyn FileSystem,
    root: &Path,
    rule: &Json,
    uuid: &str,
    platform: PlatformId,
    tenant: &str,
) -> bool {
    written(rule, platform).is_some()
        || !targeting(
            file,
            uuid,
            block_of(rule, platform.as_str()),
            platform.as_str(),
        )
        .is_ok_and(|entries| entries.is_empty())
        || !recorded(fs, root, uuid, platform.as_str(), tenant).is_ok_and(|held| held.is_empty())
}

/// The text of an entry that its digest covers. `serde_json`'s map holds its
/// keys in order, and its compact writer keeps non-ASCII text as it is.
pub fn content(entry: &Json) -> String {
    let covered: serde_json::Map<String, serde_json::Value> = ["match", "raw", "let"]
        .into_iter()
        .filter_map(|key| {
            let value = serde_json::to_value(entry.get(key)?).ok()?;
            Some((key.to_owned(), value))
        })
        .collect();
    serde_json::Value::Object(covered).to_string()
}

/// What the `platform` block of `rule` takes its entries in.
pub fn target(rule: &crate::rule::Rule, platform: PlatformId) -> Target {
    Target::of(
        platform,
        rule.block(platform.as_str()),
        opentide_workspace::exclusions::rule_label(Some(&rule.name), &rule.uuid),
    )
}

/// The exclusions of `written`, as a module names them.
fn entries_of(written: &Written) -> Vec<opentide_lower::exclusions::Entry> {
    let home = |home: &str| {
        if home == RULE_SOURCE {
            "rule"
        } else {
            "workspace"
        }
    };
    let entries = written.entries.iter();
    entries
        .map(|(source, name)| opentide_lower::exclusions::Entry {
            name: name.clone(),
            home: home(source).to_owned(),
        })
        .collect()
}

/// The module `lowered` of a query deploy writes, with each exclusion of `written` by
/// its name and every place in the author's query (`specs/mir.md`, "Lowering").
///
/// # Errors
///
/// [`opentide_lower::exclusions::named`]'s: a bug, never the query's.
pub fn named(
    lowered: opentide_lower::session::Lowered,
    written: &Written,
) -> Result<opentide_lower::exclusions::Named, String> {
    opentide_lower::exclusions::named(
        lowered,
        &opentide_lower::exclusions::Added {
            pieces: &written.pieces,
            entries: &entries_of(written),
        },
    )
}

/// The module `lowered` of the query of an Elastic rule that takes `filters`
/// ([`Target::is_filters`]), with the exclusions of `written`, the filter that deploy
/// adds to them. `indices` are the rule's.
///
/// # Errors
///
/// [`opentide_lower::exclusions::filtered`]'s: a bug, never the query's.
pub fn filtered(
    lowered: opentide_lower::session::Lowered,
    written: &Written,
    indices: &[&str],
) -> Result<opentide_lower::session::Lowered, String> {
    let clauses = beside(written)?;
    opentide_lower::exclusions::filtered(lowered, &clauses, indices)
}

/// The module `lowered` of a Falco condition with the exclusions of `written`, the
/// exceptions that deploy adds to the rule's own. `definitions` are the rule's.
///
/// # Errors
///
/// [`opentide_lower::exclusions::excepted`]'s: a bug, never the query's.
pub fn excepted(
    lowered: opentide_lower::session::Lowered,
    written: &Written,
    definitions: &opentide_lower::falco::Definitions,
) -> Result<opentide_lower::session::Lowered, String> {
    let exceptions: Vec<_> = beside(written)?
        .into_iter()
        .map(|(entry, of)| (entry, crate::sysdig::exception(&of)))
        .collect();
    opentide_lower::exclusions::excepted(lowered, &exceptions, definitions)
}

/// Each exclusion of `written`, which deploy sends beside the query, and the JSON it
/// sends for it.
fn beside(written: &Written) -> Result<Vec<(opentide_lower::exclusions::Entry, Json)>, String> {
    let mut clauses = Vec::new();
    for (number, entry) in entries_of(written).into_iter().enumerate() {
        let is = |piece: &&Piece| piece.of == Whose::Entry(number);
        let clause = written
            .pieces
            .iter()
            .find(is)
            .and_then(|piece| written.query.get(piece.start..piece.end))
            .ok_or_else(|| format!("deploy writes nothing for the exclusion {}", entry.name))?;
        let clause = Json::parse(clause).map_err(|error| error.to_string())?;
        clauses.push((entry, clause));
    }
    Ok(clauses)
}

/// [`written_block`]'s query.
pub(crate) fn compile_block(
    cx: &crate::Context<'_>,
    rule: &crate::rule::Rule,
    base: &str,
    platform: PlatformId,
    tenant: &str,
) -> Result<String, Vec<Finding>> {
    written_block(cx, rule, base, platform, tenant).map(|written| written.query)
}

/// [`written_with`] of the block `rule` holds for `platform`, on the
/// run's date ([`crate::Context::today`]).
pub(crate) fn written_block(
    cx: &crate::Context<'_>,
    rule: &crate::rule::Rule,
    base: &str,
    platform: PlatformId,
    tenant: &str,
) -> Result<Written, Vec<Finding>> {
    let entries = read(block_written(rule, platform), platform)?;
    let shared: Vec<Exclusion> = shared(cx, rule, platform.as_str())?
        .into_iter()
        .map(|entry| entry.exclusion)
        .collect();
    let target = target(rule, platform).with_rule_sources(&cx.config.sysdig_rule_sources);
    written_with(base, &entries, &shared, &target, tenant, cx.today)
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

pub mod hygiene;
pub mod select;

#[cfg(test)]
mod tests;
