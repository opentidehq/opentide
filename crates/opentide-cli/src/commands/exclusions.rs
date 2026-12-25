//! `opentide exclusions list` and `opentide exclusions explain`
//! (specifications `specs/exclusions.md`, "Commands"), which the MCP tools
//! `list_exclusions` and `explain_exclusions` answer with.
//!
//! **list** is every entry written, in the deployable rules and in
//! `exclusions.toml`: what it targets, which tenants it applies to today and
//! whether the record says they hold it. **explain** is one rule on one
//! tenant: each platform's query, the entries that reach the tenant and the
//! query a deploy would send, compiled by deploy's compiler. Both read the
//! workspace only: no tenant, no credential, nothing written.
//!
//! Verus: out of scope (rule 4): lays out the workspace's entries as rows

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use opentide_compile::exclusions::{self as compiled, Status as Applies, Takes, hygiene};
use opentide_compile::rule::Rule;
use opentide_compile::rule_query::{RuleQuery, rule_queries};
use opentide_compile::{Owned, plan};
use opentide_schema::configuration::exclusions::WorkspaceExclusion;
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::harfanglab::document::sigma;
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_workspace::Workspace;
use opentide_workspace::state::exclusions::{Record, Source};

use super::exclusions_hygiene as hygiene_command;
use super::result::{ExitCode, Status};
use super::{Block, ISSUES_FOUND, Report};
use crate::env::Env;
use crate::envelope::Failure;
use crate::json::{Json, Object};
use crate::render::text::Text;

/// The command path of `list`.
pub const LIST: &str = "exclusions list";
/// The command path of `explain`.
pub const EXPLAIN: &str = "exclusions explain";

/// What `list` keeps.
#[derive(Clone, Debug, Default)]
pub struct Filters {
    /// `--expiring <n>d`: live entries whose last day is at most this many
    /// days away.
    pub expiring: Option<i32>,
    /// `--expired`: entries past their last day.
    pub expired: bool,
    /// `--tenant`: entries that reach this tenant, and only its rows.
    pub tenant: Option<String>,
    /// `--rule`: entries that target this rule (uuid or name).
    pub rule: Option<String>,
    /// `--owner`: entries of this owner, ignoring case.
    pub owner: Option<String>,
}

/// One rule, platform and the tenants of one entry.
struct Target {
    uuid: String,
    rule: String,
    platform: PlatformId,
    refusal: Option<String>,
    /// Each tenant's name, whether the entry applies to it today, and what the
    /// record says it holds (`applied`, `changed` or `none`).
    tenants: Vec<(String, bool, &'static str)>,
}

impl Target {
    fn json(&self) -> Json {
        Json::object([
            ("uuid", Json::str(&self.uuid)),
            ("rule", Json::str(&self.rule)),
            ("platform", Json::str(self.platform.as_str())),
            (
                "mode",
                Json::str(
                    opentide_schema::platforms::Platform::of(self.platform)
                        .exclusions
                        .mode_name(),
                ),
            ),
            ("compiles", Json::Bool(self.refusal.is_none())),
            (
                "reason",
                self.refusal.as_deref().map_or(Json::Null, Json::str),
            ),
            (
                "tenants",
                Json::Array(
                    self.tenants
                        .iter()
                        .map(|(tenant, applies, record)| {
                            Json::object([
                                ("tenant", Json::str(tenant)),
                                ("applies", Json::Bool(*applies)),
                                ("record", Json::str(*record)),
                            ])
                        })
                        .collect(),
                ),
            ),
        ])
    }
}

/// One written entry, with what it targets.
struct Entry {
    name: String,
    source: Source,
    owner: String,
    reason: String,
    ticket: Option<String>,
    expires: Option<String>,
    enabled: bool,
    tenants: Option<Vec<String>>,
    targets: Vec<Target>,
}

impl Entry {
    /// `active`, `expired` or `disabled` on `today`.
    fn status(&self, today: jiff::civil::Date) -> &'static str {
        let past = self
            .expires
            .as_deref()
            .is_some_and(|expires| hygiene::days_left(expires, today).is_none_or(|days| days < 0));
        match (self.enabled, past) {
            (false, _) => "disabled",
            (true, true) => "expired",
            (true, false) => "active",
        }
    }

    fn json(&self, today: jiff::civil::Date) -> Json {
        let optional = |value: &Option<String>| value.as_deref().map_or(Json::Null, Json::str);
        Json::object([
            ("name", Json::str(&self.name)),
            ("source", Json::str(source_name(self.source))),
            ("status", Json::str(self.status(today))),
            ("owner", Json::str(&self.owner)),
            ("reason", Json::str(&self.reason)),
            ("ticket", optional(&self.ticket)),
            ("expires", optional(&self.expires)),
            (
                "tenants",
                self.tenants.as_ref().map_or(Json::Null, |tenants| {
                    Json::Array(tenants.iter().map(Json::str).collect())
                }),
            ),
            (
                "targets",
                Json::Array(self.targets.iter().map(Target::json).collect()),
            ),
        ])
    }

    /// Narrows the entry to what `filters` keeps; `false` when nothing is left.
    fn keep(&mut self, filters: &Filters, today: jiff::civil::Date) -> bool {
        if let Some(owner) = &filters.owner
            && !self.owner.eq_ignore_ascii_case(owner)
        {
            return false;
        }
        let days = self
            .expires
            .as_deref()
            .and_then(|expires| hygiene::days_left(expires, today));
        if filters.expired && days.is_none_or(|days| days >= 0) {
            return false;
        }
        if let Some(within) = filters.expiring
            && !(self.enabled && days.is_some_and(|days| (0..=within).contains(&days)))
        {
            return false;
        }
        if let Some(rule) = &filters.rule {
            self.targets
                .retain(|target| target.uuid == *rule || target.rule.eq_ignore_ascii_case(rule));
            if self.targets.is_empty() {
                return false;
            }
        }
        if let Some(tenant) = &filters.tenant {
            for target in &mut self.targets {
                target.tenants.retain(|(name, ..)| name == tenant);
            }
            self.targets.retain(|target| !target.tenants.is_empty());
            return !self.targets.is_empty()
                || self
                    .tenants
                    .as_ref()
                    .is_some_and(|tenants| tenants.contains(tenant));
        }
        true
    }
}

const fn source_name(source: Source) -> &'static str {
    match source {
        Source::Rule => compiled::RULE_SOURCE,
        Source::Workspace => compiled::WORKSPACE_SOURCE,
    }
}

/// The names of the tenants configured for `platform`.
fn configured(owned: &Owned, platform: PlatformId) -> Vec<String> {
    plan::tenants(&owned.config, &PlatformKey::new(platform.as_str()))
        .iter()
        .map(|table| plan::Tenant::from_config(table).name)
        .collect()
}

/// The `exclusions` a block writes.
fn written(rule: &Rule, platform: PlatformId) -> Option<&Json> {
    rule.block(platform.as_str())
        .and_then(|block| block.get("exclusions"))
        .filter(|written| !written.is_null())
}

/// The digest text of the entry `name` of a block's `exclusions`.
fn content_of(items: Option<&Json>, name: &str) -> String {
    match items {
        Some(Json::Array(items)) => items
            .iter()
            .find(|item| item.get("name").and_then(Json::as_str) == Some(name))
            .map(compiled::content),
        _ => None,
    }
    .unwrap_or_default()
}

/// What the record says `tenant` holds of the entry `name` whose compiled text
/// is `content`.
fn recorded(
    record: Option<&Record>,
    platform: PlatformId,
    tenant: &str,
    (name, source, content): (&str, Source, &str),
) -> &'static str {
    let held = record.and_then(|record| {
        record
            .get(platform.as_str(), tenant)
            .iter()
            .find(|held| held.name == name && held.source == source)
    });
    match held {
        Some(held) if held.digest == hygiene::digest(content) => "applied",
        Some(_) => "changed",
        None => "none",
    }
}

/// The built-in platforms `rule` has a block for, in the registry's order.
fn blocks(rule: &Rule) -> impl Iterator<Item = PlatformId> {
    PlatformId::ALL
        .into_iter()
        .filter(|platform| rule.block(platform.as_str()).is_some())
}

/// The entries each block of `rule` writes, with their one target.
fn own_entries(
    owned: &Owned,
    rule: &Rule,
    record: Option<&Record>,
    warnings: &mut Vec<String>,
) -> Vec<Entry> {
    let today = owned.today;
    let mut found = Vec::new();
    for platform in blocks(rule) {
        let items = written(rule, platform);
        let entries = match compiled::read(items, platform) {
            Ok(entries) => entries,
            Err(findings) => {
                warnings.push(format!(
                    "{} on {}: its exclusions are not listed: {}",
                    rule.name,
                    platform.as_str(),
                    compiled::described(&findings)
                ));
                continue;
            }
        };
        let tenants = compiled::reached(&owned.config, rule, platform);
        for exclusion in entries {
            let content = content_of(items, &exclusion.name);
            let rows = tenants
                .iter()
                .filter_map(|(tenant, _)| {
                    let status = compiled::status(&exclusion, Some(tenant), today)?;
                    Some((
                        tenant.clone(),
                        status == Applies::Applied,
                        recorded(
                            record,
                            platform,
                            tenant,
                            (&exclusion.name, Source::Rule, &content),
                        ),
                    ))
                })
                .collect();
            found.push(Entry {
                name: exclusion.name,
                source: Source::Rule,
                owner: exclusion.owner,
                reason: exclusion.reason,
                ticket: exclusion.ticket,
                expires: exclusion.expires,
                enabled: exclusion.enabled,
                tenants: exclusion.tenants,
                targets: vec![Target {
                    uuid: rule.uuid.clone(),
                    rule: rule.name.clone(),
                    platform,
                    refusal: compiled::refusal(platform.as_str(), rule.block(platform.as_str())),
                    tenants: rows,
                }],
            });
        }
    }
    found
}

/// The blocks of `rules` that `entry` of `exclusions.toml` targets, on some
/// tenant or as written.
fn file_targets(
    owned: &Owned,
    entry: &WorkspaceExclusion,
    rules: &[Rule],
    records: &BTreeMap<String, Record>,
    warnings: &mut Vec<String>,
) -> Vec<Target> {
    let file = &owned.config.exclusions;
    // The entry as a block of `rule` takes it, when it targets it.
    let on = |rule: &Rule, platform: PlatformId| -> Option<(Exclusion, String)> {
        compiled::targeting(
            file,
            &rule.uuid,
            rule.block(platform.as_str()),
            platform.as_str(),
        )
        .ok()?
        .into_iter()
        .find(|found| found.exclusion.name == entry.name)
        .map(|found| (found.exclusion, found.content))
    };
    let mut targets = Vec::new();
    for rule in rules {
        for platform in blocks(rule) {
            let mut targeted = on(rule, platform).is_some();
            let mut tenants = Vec::new();
            for (tenant, sent) in compiled::reached(&owned.config, rule, platform) {
                // A modifier may change the status or flags the guard reads.
                let sent = match sent {
                    Ok(sent) => sent,
                    Err(error) => {
                        warnings.push(error);
                        continue;
                    }
                };
                let Some((exclusion, content)) = on(&sent, platform) else {
                    continue;
                };
                targeted = true;
                let Some(status) = compiled::status(&exclusion, Some(&tenant), owned.today) else {
                    continue;
                };
                let record = recorded(
                    records.get(&rule.uuid),
                    platform,
                    &tenant,
                    (&entry.name, Source::Workspace, &content),
                );
                tenants.push((tenant, status == Applies::Applied, record));
            }
            if targeted {
                targets.push(Target {
                    uuid: rule.uuid.clone(),
                    rule: rule.name.clone(),
                    platform,
                    refusal: compiled::refusal(platform.as_str(), rule.block(platform.as_str())),
                    tenants,
                });
            }
        }
    }
    targets
}

/// The rules a deploy would send.
fn rules_of(workspace: &Workspace) -> Vec<Rule> {
    hygiene_command::deployable(workspace)
        .into_iter()
        .map(|(_, _, rule)| rule)
        .collect()
}

/// The rows of `list`: every entry `filters` keeps, by name, then source,
/// then rule.
pub(crate) fn entries(
    workspace: &Workspace,
    owned: &Owned,
    records: &BTreeMap<String, Record>,
    filters: &Filters,
    warnings: &mut Vec<String>,
) -> Vec<Json> {
    let rules = rules_of(workspace);
    let mut found: Vec<Entry> = rules
        .iter()
        .flat_map(|rule| own_entries(owned, rule, records.get(&rule.uuid), warnings))
        .collect();
    for entry in &owned.config.exclusions.entries {
        found.push(Entry {
            name: entry.name.clone(),
            source: Source::Workspace,
            owner: entry.owner.clone(),
            reason: entry.reason.clone(),
            ticket: entry.ticket.clone(),
            expires: entry.expires.clone(),
            enabled: entry.enabled,
            tenants: entry.tenants.clone(),
            targets: file_targets(owned, entry, &rules, records, warnings),
        });
    }
    let today = owned.today;
    found.retain_mut(|entry| entry.keep(filters, today));
    found.sort_by_cached_key(|entry| {
        (
            entry.name.clone(),
            source_name(entry.source),
            entry
                .targets
                .first()
                .map(|target| (target.uuid.clone(), target.platform.as_str())),
        )
    });
    warnings.sort();
    warnings.dedup();
    found.iter().map(|entry| entry.json(today)).collect()
}

/// One rule on one tenant, explained.
#[derive(Debug)]
pub(crate) struct Explanation {
    pub(crate) uuid: String,
    pub(crate) rule: String,
    pub(crate) platforms: Vec<Json>,
    /// What could not be compiled, a line per platform.
    pub(crate) errors: Vec<String>,
}

/// The entries that reach `tenant` on the `platform` block of `rule`, as
/// composed: the rule's by name, then the file's by name.
fn reaching(
    owned: &Owned,
    rule: &Rule,
    platform: PlatformId,
    tenant: &str,
) -> Vec<(Json, Applies)> {
    let row = |exclusion: Exclusion, source: Source, content: &str| {
        let status = compiled::status(&exclusion, Some(tenant), owned.today)?;
        let optional = |value: &Option<String>| value.as_deref().map_or(Json::Null, Json::str);
        Some((
            Json::object([
                ("name", Json::str(&exclusion.name)),
                ("source", Json::str(source_name(source))),
                ("status", Json::str(status.as_str())),
                ("expires", optional(&exclusion.expires)),
                ("reason", Json::str(&exclusion.reason)),
                ("owner", Json::str(&exclusion.owner)),
                // What is compiled: `match`, or `raw` and `let`, as written.
                ("filter", Json::parse(content).unwrap_or(Json::Null)),
            ]),
            status,
        ))
    };
    let items = written(rule, platform);
    // A list that does not read is the compiler's error.
    let mut own = compiled::read(items, platform).unwrap_or_default();
    own.sort_by(|a, b| a.name.cmp(&b.name));
    let own = own.into_iter().filter_map(|exclusion| {
        let content = content_of(items, &exclusion.name);
        row(exclusion, Source::Rule, &content)
    });
    let shared = compiled::targeting(
        &owned.config.exclusions,
        &rule.uuid,
        rule.block(platform.as_str()),
        platform.as_str(),
    )
    .unwrap_or_default();
    own.chain(
        shared
            .into_iter()
            .filter_map(|entry| row(entry.exclusion, Source::Workspace, &entry.content)),
    )
    .collect()
}

/// The `events` of a Google SecOps block, or the Sigma document of a HarfangLab
/// one, as `tenant` is sent them, and why they are not.
fn beside_queries(
    owned: &Owned,
    rule: &Rule,
    platform: PlatformId,
    tenant: &str,
) -> Option<(Json, Option<String>)> {
    let name = platform.as_str();
    let block = rule.block(name)?;
    let (label, base) = match platform {
        PlatformId::GoogleSecops => ("events", block.get("events")?.as_str()?.to_owned()),
        PlatformId::Harfanglab if compiled::refusal(name, Some(block)).is_none() => {
            let mut document = String::new();
            sigma::write(rule.node.node(), None, &mut document)?;
            ("sigma", document)
        }
        _ => return None,
    };
    let own = compiled::read(
        block.get("exclusions").filter(|list| !list.is_null()),
        platform,
    );
    let shared = compiled::targeting(&owned.config.exclusions, &rule.uuid, Some(block), name);
    let written = own.and_then(|own| {
        let shared: Vec<_> = shared?.into_iter().map(|entry| entry.exclusion).collect();
        let target = compiled::target(rule, platform);
        compiled::compile_with(&base, &own, &shared, &target, tenant, owned.today)
    });
    let (text, error) = match written {
        Ok(text) => (Json::Str(text), None),
        Err(findings) => (Json::Null, Some(compiled::described(&findings))),
    };
    let row = Json::object([
        ("label", Json::str(label)),
        ("base", Json::Str(base)),
        ("compiled", text),
    ]);
    Some((row, error))
}

/// `takes` of a row.
fn takes_json(takes: &Takes) -> Json {
    match takes {
        Takes::Every => Json::object([("kind", Json::str("every"))]),
        Takes::Keys(fields) => Json::object([
            ("kind", Json::str("keys")),
            (
                "fields",
                Json::Array(fields.iter().map(Json::str).collect()),
            ),
        ]),
        Takes::None(reason) => {
            Json::object([("kind", Json::str("none")), ("reason", Json::str(reason))])
        }
    }
}

/// The explanation of `rule` (as `tenant` is sent it) on `platform`, and what
/// could not be compiled.
fn explain_platform(
    owned: &Owned,
    rule: &Rule,
    platform: PlatformId,
    tenant: &str,
) -> (Json, Option<String>) {
    let name = platform.as_str();
    let entries = reaching(owned, rule, platform, tenant);
    let refusal = compiled::refusal(name, rule.block(name));
    let mut error = None;
    let mut note = None;
    let queries: Vec<RuleQuery> = rule_queries(rule, name).unwrap_or_else(|why| {
        note = Some(match why {
            opentide_compile::rule_query::RuleQueryError::DetectionRule { .. }
            | opentide_compile::rule_query::RuleQueryError::AgentRule { .. }
            | opentide_compile::rule_query::RuleQueryError::NotQueryable { .. } => {
                format!("a {name} rule holds no query to show")
            }
            other => other.to_string(),
        });
        Vec::new()
    });
    let mut queries: Vec<Json> = queries
        .into_iter()
        .map(|mut query| {
            query.share(&owned.config.exclusions, rule, name);
            let compiled = match query.compiled_for(tenant, owned.today) {
                Ok(text) => Json::Str(text),
                Err(findings) => {
                    error = Some(compiled::described(&findings));
                    Json::Null
                }
            };
            Json::object([
                (
                    "label",
                    query.label.as_deref().map_or(Json::Null, Json::str),
                ),
                ("base", Json::str(&query.text)),
                ("compiled", compiled),
            ])
        })
        .collect();
    // A Google SecOps rule is no query, but its `events` take the entries, and a
    // HarfangLab rule's Sigma document does.
    if let Some((row, failed)) = beside_queries(owned, rule, platform, tenant) {
        queries.push(row);
        error = failed;
        note = None;
    }
    // With no query to compile, an entry that applies and cannot is still the
    // deploy's failure.
    if error.is_none()
        && let Some(why) = &refusal
        && entries
            .iter()
            .any(|(_, status)| *status == Applies::Applied)
    {
        error = Some(format!(
            "{}: {why}, so an exclusion that applies on tenant {tenant} would not",
            opentide_core::codes::EXCLUSION_UNSUPPORTED
        ));
    }
    let optional = |value: &Option<String>| value.as_deref().map_or(Json::Null, Json::str);
    let row = Json::object([
        ("platform", Json::str(name)),
        (
            "mode",
            Json::str(
                opentide_schema::platforms::Platform::of(platform)
                    .exclusions
                    .mode_name(),
            ),
        ),
        ("compiles", Json::Bool(refusal.is_none())),
        (
            "lands",
            compiled::lands(platform, rule.block(name))
                .map_or(Json::Null, |lands| Json::str(lands.as_str())),
        ),
        (
            "takes",
            takes_json(&compiled::takes(platform, rule.block(name))),
        ),
        (
            "entries",
            Json::Array(entries.into_iter().map(|(entry, _)| entry).collect()),
        ),
        ("queries", Json::Array(queries)),
        ("note", optional(&note)),
        ("error", optional(&error)),
    ]);
    let error = error.map(|error| format!("{name}: {error}"));
    (row, error)
}

/// Why a rule cannot be explained on a tenant.
#[derive(Debug)]
pub(crate) struct Refused {
    pub(crate) code: &'static str,
    pub(crate) message: String,
    /// The argument at fault.
    pub(crate) argument: &'static str,
}

/// The rule `key` (its uuid, or its name ignoring case) explained on `tenant`,
/// on `only` or on every platform of the rule that sends it there.
///
/// # Errors
///
/// No such rule, or none of its platforms has the tenant.
pub(crate) fn explanation(
    workspace: &Workspace,
    owned: &Owned,
    key: &str,
    tenant: &str,
    only: Option<&str>,
) -> Result<Explanation, Refused> {
    let refused = |code, argument, message| Refused {
        code,
        message,
        argument,
    };
    let mut rules = rules_of(workspace);
    let by_uuid = rules.iter().any(|rule| rule.uuid == key);
    rules.retain(|rule| {
        if by_uuid {
            rule.uuid == key
        } else {
            rule.name.eq_ignore_ascii_case(key)
        }
    });
    let rule = match rules.as_slice() {
        [rule] => rule,
        [] => {
            return Err(refused(
                "rule_not_found",
                "RULE",
                format!("no rule has the uuid or name {key:?}"),
            ));
        }
        several => {
            let uuids: Vec<&str> = several.iter().map(|rule| rule.uuid.as_str()).collect();
            return Err(refused(
                "rule_ambiguous",
                "RULE",
                format!(
                    "{} rules are named {key:?}: give a uuid ({})",
                    several.len(),
                    uuids.join(", ")
                ),
            ));
        }
    };
    let mut platforms = Vec::new();
    let mut errors = Vec::new();
    let mut known = BTreeSet::new();
    for platform in blocks(rule) {
        if only.is_some_and(|only| only != platform.as_str()) {
            continue;
        }
        known.extend(configured(owned, platform));
        let Some((_, sent)) = compiled::reached(&owned.config, rule, platform)
            .into_iter()
            .find(|(name, _)| name == tenant)
        else {
            continue;
        };
        let sent = sent.map_err(|error| refused("modifier_failed", "--tenant", error))?;
        let (row, error) = explain_platform(owned, &sent, platform, tenant);
        platforms.push(row);
        errors.extend(error);
    }
    if platforms.is_empty() {
        let on = only.map_or_else(String::new, |only| format!(" on {only}"));
        let configured = if known.is_empty() {
            "none is configured".to_owned()
        } else {
            format!(
                "configured: {}",
                known.into_iter().collect::<Vec<_>>().join(", ")
            )
        };
        return Err(refused(
            opentide_core::codes::EXCLUSION_UNKNOWN_TENANT,
            "--tenant",
            format!(
                "rule {:?} is sent to no tenant {tenant:?}{on} ({configured})",
                rule.name
            ),
        ));
    }
    Ok(Explanation {
        uuid: rule.uuid.clone(),
        rule: rule.name.clone(),
        platforms,
        errors,
    })
}

/// What both commands read besides their arguments.
#[derive(Debug)]
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// The run's time: its UTC date is read once, here.
    pub now: jiff::Timestamp,
}

/// A text of a JSON row.
fn text<'j>(row: &'j Json, key: &str) -> &'j str {
    row.get(key).and_then(Json::as_str).unwrap_or_default()
}

fn items<'j>(row: &'j Json, key: &str) -> &'j [Json] {
    row.get(key)
        .and_then(Json::as_array)
        .map_or(&[], Vec::as_slice)
}

/// One entry of `list` in the text modes: a line, then a line per target.
fn entry_lines(entry: &Json) -> Vec<Text> {
    let expires = match text(entry, "expires") {
        "" => "no end".to_owned(),
        day => format!("until {day}"),
    };
    let mut lines = vec![Text::plain(&format!(
        "{}  {}, {}, {expires}, {}",
        text(entry, "name"),
        text(entry, "source"),
        text(entry, "status"),
        text(entry, "owner"),
    ))];
    for target in items(entry, "targets") {
        let tenants: Vec<String> = items(target, "tenants")
            .iter()
            .map(|tenant| {
                let applies = tenant.get("applies") == Some(&Json::Bool(true));
                format!(
                    "{} ({}, record {})",
                    text(tenant, "tenant"),
                    if applies { "applies" } else { "not applied" },
                    text(tenant, "record"),
                )
            })
            .collect();
        let tenants = if tenants.is_empty() {
            "no tenant".to_owned()
        } else {
            tenants.join(", ")
        };
        lines.push(Text::plain(&format!(
            "  {} on {}: {tenants}",
            text(target, "rule"),
            text(target, "platform"),
        )));
    }
    lines
}

/// Runs `opentide exclusions list`.
pub fn list(filters: &Filters, cx: &Context<'_>) -> Report {
    listed(filters, cx).unwrap_or_else(|report| *report)
}

fn listed(filters: &Filters, cx: &Context<'_>) -> Result<Report, Box<Report>> {
    if filters.expired && filters.expiring.is_some() {
        return Err(Box::new(Report::usage(
            LIST,
            "--expired and --expiring cannot be combined: an entry is one or the other",
            "usage_conflicting_options",
            "--expiring",
            None,
            &[],
        )));
    }
    let (workspace, owned) = hygiene_command::open(LIST, cx.repo, cx.env, cx.cwd, cx.now)?;
    let records = hygiene_command::records(workspace.root()).map_err(|message| {
        hygiene_command::refused(
            LIST,
            opentide_core::codes::EXCLUSION_STATE_UNREADABLE,
            message,
        )
    })?;
    let mut warnings = Vec::new();
    let rows = entries(&workspace, &owned, &records, filters, &mut warnings);
    crate::app::release(workspace);
    let lines: Vec<Text> = rows.iter().flat_map(entry_lines).collect();
    let message = super::counted(rows.len(), "exclusion");
    let mut report = Report::completed(LIST, [("exclusions".to_owned(), Json::Array(rows))]);
    report.outcome.message = message;
    if !lines.is_empty() {
        report.body = vec![Block::Lines(lines)];
    }
    report.warnings.extend(warnings);
    Ok(report)
}

/// One platform of `explain` in the text modes.
fn platform_lines(platform: &Json) -> Vec<Text> {
    let mut lines = vec![Text::plain(&format!(
        "{} ({})",
        text(platform, "platform"),
        text(platform, "mode")
    ))];
    match text(platform, "lands") {
        "rows" => lines.push(Text::plain("  lands on: the rows the query returns")),
        "events" => lines.push(Text::plain(
            "  lands on: each event, before the rule groups them",
        )),
        _ => {}
    }
    if let Some(takes) = platform.get("takes") {
        let takes = match text(takes, "kind") {
            "every" => "any entry".to_owned(),
            "keys" => {
                let fields: Vec<&str> = items(takes, "fields")
                    .iter()
                    .filter_map(Json::as_str)
                    .collect();
                format!("only an entry on `{}`", fields.join("`, `"))
            }
            _ => format!("no entry: {}", text(takes, "reason")),
        };
        lines.push(Text::plain(&format!("  takes: {takes}")));
    }
    for entry in items(platform, "entries") {
        lines.push(Text::plain(&format!(
            "  {}  {}, {}: {}",
            text(entry, "name"),
            text(entry, "source"),
            text(entry, "status"),
            text(entry, "reason"),
        )));
    }
    for query in items(platform, "queries") {
        for (title, key) in [("base", "base"), ("compiled", "compiled")] {
            if query.get(key).and_then(Json::as_str).is_some() {
                lines.push(Text::plain(&format!("  {title}:")));
                lines.extend(
                    text(query, key)
                        .lines()
                        .map(|line| Text::plain(&format!("    {line}"))),
                );
            }
        }
    }
    for key in ["note", "error"] {
        if !text(platform, key).is_empty() {
            lines.push(Text::plain(&format!("  {key}: {}", text(platform, key))));
        }
    }
    lines
}

/// Runs `opentide exclusions explain`.
pub fn explain(rule: &str, tenant: &str, platform: Option<&str>, cx: &Context<'_>) -> Report {
    explained(rule, tenant, platform, cx).unwrap_or_else(|report| *report)
}

fn explained(
    rule: &str,
    tenant: &str,
    platform: Option<&str>,
    cx: &Context<'_>,
) -> Result<Report, Box<Report>> {
    let (workspace, owned) = hygiene_command::open(EXPLAIN, cx.repo, cx.env, cx.cwd, cx.now)?;
    let found = explanation(&workspace, &owned, rule, tenant, platform).map_err(|refused| {
        Box::new(Report::usage(
            EXPLAIN,
            refused.message,
            refused.code,
            refused.argument,
            None,
            &[],
        ))
    })?;
    crate::app::release(workspace);
    let lines: Vec<Text> = found.platforms.iter().flat_map(platform_lines).collect();
    let mut report = Report::completed(EXPLAIN, found.data(tenant));
    report.body = vec![Block::Lines(lines)];
    if found.errors.is_empty() {
        report.outcome.message = format!("{} on tenant {tenant}", found.rule);
    } else {
        let message = found.errors.join("; ");
        report.outcome.status = Status::Issues;
        report.outcome.exit_code = ExitCode::Failure;
        report.outcome.message.clone_from(&message);
        report.outcome.failure = Some(Failure::new(ISSUES_FOUND, message));
    }
    Ok(report)
}

impl Explanation {
    /// The document's members.
    pub(crate) fn data(&self, tenant: &str) -> Vec<(String, Json)> {
        let mut data = Object::new();
        data.insert("uuid".into(), self.uuid.as_str().into());
        data.insert("rule".into(), self.rule.as_str().into());
        data.insert("tenant".into(), tenant.into());
        data.insert("platforms".into(), Json::Array(self.platforms.clone()));
        data.into_iter().collect()
    }
}

#[cfg(test)]
mod tests;
