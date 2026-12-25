//! The deploy plan: which rule goes to which platform and tenant, and what
//! that does there.

use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use opentide_schema::configuration::models::DEFAULT_MAX_CHANGED_RULES;
use opentide_schema::platforms::{Platform, PlatformId, PlatformKey};
use opentide_schema::tree::{NodeRef, Value};
use opentide_workspace::FileSystem;

use crate::config::{Config, Strategies, Tenant as ConfigTenant};
use crate::json::{Json, Object};
use crate::rule::canonical_uuid;
use crate::strategy::{
    RunStrategies, StatusError, StatusStrategy, Statuses, contains, deploys, retiring,
};
#[cfg(verus_keep_ghost)]
use crate::strategy::{deploys_spec, holds};
use vstd::hash_map::StringHashMap;
use vstd::hash_set::StringHashSet;
use vstd::prelude::*;

/// The platforms, in the order the plan visits a configuration's tables
/// ([`opentide_schema::platforms::IDS`]).
pub const PLATFORMS: [&str; opentide_schema::platforms::COUNT] = opentide_schema::platforms::IDS;

/// Where nested rule files are explained.
pub const NESTED_RULES_ISSUE: &str = "https://github.com/opentidehq/opentide/issues/312";

/// Nested files named in the warning before the rest are counted.
const NESTED_SHOWN: usize = 5;

/// `1 rule`, `2 rules` (`plural`).
pub fn plural(count: usize, noun: &str) -> String {
    if count == 1 {
        format!("{count} {noun}")
    } else {
        format!("{count} {noun}s")
    }
}

/// The rule files a run reads, and those in subfolders it skips (#312).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Scope {
    /// Files directly in the rules folder.
    pub files: Vec<PathBuf>,
    /// Files in subfolders, as `<rules folder>/<path>`.
    pub nested: Vec<String>,
}

/// Every `.yaml` and `.yml` file under `rules`, sorted component by
/// component, split by depth. `folder`
/// is the rules folder as the workspace spells it (`objects/rules`).
pub fn local_scope(fs: &dyn FileSystem, rules: &Path, folder: &str) -> Scope {
    let mut found: Vec<Vec<String>> = Vec::new();
    walk_folders(&Disk { fs, rules }, &mut Vec::new(), &mut found);
    found.sort();
    let mut scope = Scope::default();
    // A rules folder that is there and cannot be listed holds rules nobody
    // knows of: it is named as a file, so that reading it refuses the run.
    if found.is_empty()
        && !matches!(fs.kind_if_present(rules), Ok(None))
        && fs.read_dir(rules).is_err()
    {
        scope.files.push(rules.to_path_buf());
    }
    for parts in found {
        if parts.len() == 1 {
            scope.files.push(
                parts
                    .iter()
                    .fold(rules.to_path_buf(), |path, name| path.join(name)),
            );
        } else {
            scope.nested.push(format!("{folder}/{}", parts.join("/")));
        }
    }
    scope
}

impl Disk<'_> {
    /// The entries of the folder at `parts` ([`Folders::list`]).
    fn entries(&self, parts: &[String]) -> Option<Vec<Listed>> {
        let dir = parts
            .iter()
            .fold(self.rules.to_path_buf(), |path, name| path.join(name));
        let entries = self.fs.read_dir(&dir).ok()?;
        Some(
            entries
                .into_iter()
                .map(|entry| {
                    let path = dir.join(&entry.name);
                    let kind = if self.fs.is_dir(&path) {
                        // A linked folder is not read, as the workspace's own
                        // walk does not (`discover`): two links to `.` would
                        // make the walk read 2^depth folders (#2593).
                        if entry.symlink {
                            Kind::Link
                        } else {
                            Kind::Folder
                        }
                    // A link to nothing is listed too, so that reading it
                    // refuses the run; `.#name` is an editor's lock.
                    } else if (self.fs.is_file(&path)
                        || (!entry.name.starts_with(".#")
                            && self.fs.kind_if_present(&path).is_err()))
                        && Path::new(&entry.name)
                            .extension()
                            .is_some_and(|ext| ext == "yaml" || ext == "yml")
                    {
                        Kind::Yaml
                    } else {
                        Kind::Other
                    };
                    Listed {
                        name: entry.name,
                        kind,
                    }
                })
                .collect(),
        )
    }
}

/// Folders deeper than this are not read.
#[verus_verify]
pub const MAX_DEPTH: usize = 64;

/// What a listing says an entry is (`local_scope`).
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// A folder, not reached through a link: the walk lists it.
    Folder,
    /// A link to a folder: the walk does not follow it (#2593).
    Link,
    /// A `.yaml` or `.yml` file.
    Yaml,
    /// Anything else.
    Other,
}

/// One entry of a listing.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Listed {
    /// Its name.
    pub name: String,
    /// What it is.
    pub kind: Kind,
}

/// The folders under `rules` as `walk_folders` lists them. What it reads
/// is the file system, out of Verus's reach: trusted,
/// docs/internal/proofs.md.
#[verus_verify(external_body)]
struct Disk<'f> {
    fs: &'f dyn FileSystem,
    rules: &'f Path,
}

/// A copy of `parts` with `name` after them.
#[expect(
    clippy::ptr_arg,
    reason = "Verus specifies `String::clone`, which the copy of `name` needs"
)]
#[verus_spec(r => ensures r@ == parts@.push(*name))]
fn joined(parts: &[String], name: &String) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= parts@.len(),
            all@ == parts@.subrange(0, i as int),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        all.push(parts[i].clone());
        i += 1;
        proof! { assert(all@ =~= parts@.subrange(0, i as int)); }
    }
    all.push(name.clone());
    proof! { assert(all@ =~= parts@.push(*name)); }
    all
}

/// The warning for rule files in subfolders.
pub fn nested_warning(nested: &[String], folder: &str) -> String {
    let mut names = nested
        .iter()
        .take(NESTED_SHOWN)
        .cloned()
        .collect::<Vec<_>>()
        .join(", ");
    if nested.len() > NESTED_SHOWN {
        names.push_str(&format!(", +{} more", nested.len() - NESTED_SHOWN));
    }
    format!(
        "{} rule file(s) in subfolders of {folder} are not deployed (deploy reads only files \
         directly in {folder}; see {NESTED_RULES_ISSUE}): {names}",
        nested.len()
    )
}

/// Whether the configuration enables *platform*: its
/// `platforms.<platform>.platform.enabled` is the boolean `true`. An
/// `enabled` anywhere else, such as directly under `platforms.<platform>`,
/// does not count. The twin of
/// [`opentide_schema::configuration::resolve::platform_enabled`], for the
/// configuration as the compiler holds it; a test keeps the two in step.
pub fn platform_enabled(config: &Config, platform: &str) -> bool {
    config.platform_enabled(platform)
}

/// The platforms the configuration enables, in [`PLATFORMS`] order.
pub fn enabled(config: &Config) -> Vec<String> {
    PLATFORMS
        .iter()
        .filter(|platform| platform_enabled(config, platform))
        .map(|platform| (*platform).to_owned())
        .collect()
}

/// The platforms the configuration enables: the built-in ones
/// ([`enabled`]), then each of *plugins* (the platform plugins the run can
/// reach, UC-4.5b) whose `[platform] enabled` is true, in *plugins*' order.
pub fn enabled_with(config: &Config, plugins: &[String]) -> Vec<String> {
    let mut platforms = enabled(config);
    platforms.extend(
        plugins
            .iter()
            .filter(|plugin| !PLATFORMS.contains(&plugin.as_str()))
            .filter(|plugin| platform_enabled(config, plugin))
            .cloned(),
    );
    platforms
}

/// A platform's configured tenants, as the file holds them.
pub fn tenants<'c>(config: &'c Config, platform: &PlatformKey) -> &'c [ConfigTenant] {
    config.tenants(platform.as_str())
}

/// A rule block a run left out because no run strategy deploys its status.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Skipped {
    /// The rule's name.
    pub rule: String,
    /// Its UUID.
    pub uuid: String,
    /// The block's key under `configurations` (`sentinel`).
    pub platform: String,
    /// The block's status.
    pub status: String,
    /// The strategy the status maps to.
    pub strategy: String,
}

impl Skipped {
    /// The entry of the result's `skipped` list.
    pub fn to_json(&self) -> Json {
        let mut entry = Object::new();
        entry.insert("rule".into(), self.rule.clone().into());
        entry.insert("uuid".into(), self.uuid.clone().into());
        entry.insert("platform".into(), self.platform.clone().into());
        entry.insert("status".into(), self.status.clone().into());
        entry.insert("strategy".into(), self.strategy.clone().into());
        Json::Object(entry)
    }
}

/// What is wrong with a rule file the plan reads: its text is the problem a
/// run reports beside the file.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ObjectFileProblem {
    /// The file cannot be read.
    #[error("{0}")]
    Unreadable(String),
    /// The text is not a YAML document.
    #[error("{0}")]
    Invalid(String),
    /// The document has no content.
    #[error("the file is empty")]
    Empty,
    /// The document is not one mapping of keys.
    #[error("the file holds a {found}, not one mapping of keys")]
    NotAMapping {
        /// What it holds instead (`sequence`, `string`, ...).
        found: String,
    },
}

/// The rule file at `path`, read through `fs` as the plan reads it.
///
/// # Errors
///
/// [`ObjectFileProblem`]: the file cannot be read, is not YAML, or is empty.
pub fn read_object_file(fs: &dyn FileSystem, path: &Path) -> Result<NodeRef, ObjectFileProblem> {
    let bytes = fs.read(path).map_err(|error| {
        // A link to nothing says it is one, rather than "No such file".
        let cause = fs.kind_if_present(path).err().unwrap_or(error);
        ObjectFileProblem::Unreadable(cause.to_string())
    })?;
    let document = opentide_schema::node::load_bytes(&bytes)
        .map_err(|error| ObjectFileProblem::Invalid(error.to_string()))?;
    document.root_ref().ok_or(ObjectFileProblem::Empty)
}

/// The rule files a run has read, each parsed once: a plan read twice (the
/// dry run's own, and the one that counts what `--all` leaves out, #3489)
/// does not parse every file again. A file is read through the first `fs` it
/// is asked for with; a cache lives for one run.
#[derive(Debug, Default)]
pub struct ReadCache {
    files: std::sync::Mutex<std::collections::HashMap<PathBuf, Result<NodeRef, ObjectFileProblem>>>,
}

impl ReadCache {
    /// [`read_object_file`], from the cache when `path` was read before.
    ///
    /// # Errors
    ///
    /// [`ObjectFileProblem`], as [`read_object_file`] gives it (also cached).
    pub fn read(&self, fs: &dyn FileSystem, path: &Path) -> Result<NodeRef, ObjectFileProblem> {
        let cached = self
            .files
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(path)
            .cloned();
        if let Some(read) = cached {
            return read;
        }
        let read = read_object_file(fs, path);
        self.files
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .insert(path.to_path_buf(), read.clone());
        read
    }
}

/// Why a plan could not be made.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlanError {
    /// A rule file is not one mapping: the CLI points at it.
    ObjectFile {
        /// The file.
        path: PathBuf,
        /// What is wrong.
        problem: ObjectFileProblem,
    },
    /// Any other failure, with the message the run reports.
    Failed(String),
}

/// The rules a run deploys, per platform.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Selection {
    /// Rule UUIDs per platform, platforms in the order rules name them.
    pub platforms: IndexMap<String, Vec<String>>,
    /// Blocks no run strategy deploys.
    pub skipped: Vec<Skipped>,
    /// Warnings the run prints before its own.
    pub warnings: Vec<String>,
    /// Rules refused for carrying vendor ids (`external_id_in_rule`): the run fails.
    pub refused: Vec<String>,
}

/// What [`select`] is asked.
#[derive(Debug, Clone)]
pub struct SelectOptions<'a> {
    /// The run's strategies.
    pub runs: &'a [StatusStrategy],
    /// `--wide`: every block, whatever its status.
    pub wide: bool,
    /// Keep `DISABLEMENT` and `DELETION` blocks.
    pub keep_deprecated: bool,
    /// The enabled platforms.
    pub enabled: &'a [String],
    /// The rules folder as the workspace spells it, for the nested warning.
    pub folder: &'a str,
    /// Log what the plan leaves out as warnings, as `make_deploy_plan` does
    /// when its caller passes no list to report through (`validate query
    /// --live`): `--wide`, the subfolder files, a block no run strategy
    /// deploys, a rule with vendor ids. A block of a disabled platform is
    /// logged for every caller, as `make_deploy_plan` logs it.
    pub log: bool,
}

/// The legacy vendor-id keys a rule still carries on its blocks.
fn legacy_keys(rule: &Json) -> Vec<(String, String)> {
    let Some(Json::Object(configurations)) = rule.get("configurations") else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for (platform, block) in configurations {
        let Json::Object(block) = block else {
            continue;
        };
        for key in block.keys() {
            if key == "rule_id" || key == "rule_id_bundle" || key.starts_with("rule_id::") {
                found.push((platform.clone(), key.clone()));
            }
        }
    }
    found
}

/// What `opentide deploy migrate-state` says to do.
pub const MIGRATE_ADVICE: &str =
    "run 'opentide deploy migrate-state' and commit .opentide/states/deployment/";

/// The rule's UUID from its raw document: a top-level `uuid`, else
/// `metadata.uuid`.
fn object_uuid(rule: &Json) -> Option<String> {
    if let Some(top) = rule.get("uuid").filter(|value| value.is_name()) {
        return Some(top.to_text());
    }
    rule.get("metadata")
        .and_then(|metadata| metadata.get("uuid"))
        .filter(|value| value.is_name())
        .map(Json::to_text)
}

/// The run strategies' names for a log line (`none` with no run).
fn run_names(options: &SelectOptions<'_>) -> String {
    let names: Vec<&str> = options.runs.iter().map(|run| run.name()).collect();
    if names.is_empty() {
        "none".to_owned()
    } else {
        names.join(", ")
    }
}

/// The rule file at `path`, read: its document, name and uuid.
fn read_rule(
    read: &dyn Fn(&Path) -> Result<NodeRef, ObjectFileProblem>,
    path: &Path,
) -> Result<(Json, String, String), PlanError> {
    let root = read(path).map_err(|problem| PlanError::ObjectFile {
        path: path.to_path_buf(),
        problem,
    })?;
    let root = root.node();
    if !matches!(root.value(), Value::Map(_)) {
        return Err(PlanError::ObjectFile {
            path: path.to_path_buf(),
            problem: ObjectFileProblem::NotAMapping {
                found: root.type_name().to_owned(),
            },
        });
    }
    let data = Json::from_node(root);
    let name = match data.get("name") {
        Some(Json::Str(name)) => name.clone(),
        Some(other) => other.to_compact(),
        None => {
            return Err(PlanError::Failed(format!(
                "{}: rule has no name",
                path.display()
            )));
        }
    };
    let uuid = object_uuid(&data)
        .ok_or_else(|| PlanError::Failed(format!("{}: rule has no uuid", path.display())))?;
    Ok((data, name, uuid))
}

/// The platforms of a rule's `configurations` the run deploys it to; the
/// ones it skips for its strategy are noted in `selection`.
fn chosen_platforms(
    statuses: &Statuses,
    options: &SelectOptions<'_>,
    run_names: &str,
    (data, name, uuid): (&Json, &str, &str),
    selection: &mut Selection,
) -> Result<Vec<String>, PlanError> {
    let mut chosen: Vec<String> = Vec::new();
    if let Some(Json::Object(configurations)) = data.get("configurations") {
        for (platform, block) in configurations {
            let status = crate::deploy::status(block).ok_or_else(|| {
                // Logged with its fix (`platform_status_missing`),
                // then the plan fails.
                let detail = format!(
                    "Rule {name:?} ({uuid}) has no 'status' in its {platform} \
                         configuration block. Add a status, e.g. 'status: STAGING', then \
                         re-run 'opentide validate'."
                );
                tracing::error!(
                    detail = detail.as_str(),
                    system = platform.as_str(),
                    rule = name,
                    uuid = uuid,
                    "platform_status_missing"
                );
                PlanError::Failed(format!(
                    "{name:?} ({uuid}): configurations.{platform}.status is required for \
                         deployment"
                ))
            })?;
            if !options.enabled.iter().any(|known| known == platform) {
                // Logged whatever `log` says: every caller of the plan,
                // a deploy too, gets the warning.
                tracing::warn!(
                    system = platform.to_uppercase().as_str(),
                    rule = name,
                    advice = format!(
                        "enable it with 'opentide setup platforms --{}'",
                        platform.replace('_', "-")
                    )
                    .as_str(),
                    "system_disabled_for_deploy"
                );
                continue;
            }
            let strategy = statuses.strategy(&status).map_err(|error| {
                PlanError::Failed(match error {
                    StatusError::Invalid(message) | StatusError::Unknown(message) => message,
                })
            })?;
            if !options.keep_deprecated
                && matches!(
                    strategy,
                    StatusStrategy::Deletion | StatusStrategy::Disablement
                )
            {
                continue;
            }
            if options.wide || options.runs.iter().any(|run| deploys(strategy, *run)) {
                chosen.push(platform.clone());
            } else {
                if options.log {
                    let deployed: Vec<&str> = crate::strategy::deployed_by(strategy)
                        .iter()
                        .map(|run| run.name())
                        .collect();
                    let deployed = if deployed.is_empty() {
                        "no run".to_owned()
                    } else {
                        deployed.join(", ")
                    };
                    tracing::warn!(
                        system = platform.to_uppercase().as_str(),
                        status = status.as_str(),
                        strategy = strategy.name(),
                        run_strategies = run_names,
                        deployed_by = deployed.as_str(),
                        rule = name,
                        "rule_skipped_for_strategy"
                    );
                }
                selection.skipped.push(Skipped {
                    rule: name.to_owned(),
                    uuid: uuid.to_owned(),
                    platform: platform.clone(),
                    status: status.clone(),
                    strategy: strategy.name().to_owned(),
                });
            }
        }
    }
    Ok(chosen)
}

/// Whether the rule is refused because it still carries vendor ids, which a
/// deploy reads only from the deployment state: logged and noted in
/// `selection`.
fn refused_for_vendor_ids(
    options: &SelectOptions<'_>,
    data: &Json,
    uuid: &str,
    path: &Path,
    chosen: &[String],
    selection: &mut Selection,
) -> bool {
    if !chosen.is_empty() {
        let legacy = legacy_keys(data);
        if !legacy.is_empty() {
            let keys: Vec<String> = legacy
                .iter()
                .map(|(platform, key)| format!("configurations.{platform}.{key}"))
                .collect();
            if options.log {
                let detail = format!(
                    "rule {uuid} still carries vendor ids on the rule ({}); deploy reads \
                     them only from .opentide/states/deployment/",
                    keys.join(", ")
                );
                tracing::error!(
                    detail = detail.as_str(),
                    code = "external_id_in_rule",
                    uuid = uuid,
                    platform = "*",
                    tenant = "",
                    advice = MIGRATE_ADVICE,
                    "external_id_in_rule"
                );
            }
            selection.warnings.push(format!(
                "external_id_in_rule: rule {uuid} still carries vendor ids on the rule ({}); \
                 deploy reads them only from .opentide/states/deployment/ -- {} was not \
                 deployed to any platform",
                keys.join(", "),
                path.display()
            ));
            selection.refused.push(uuid.to_owned());
            return true;
        }
    }
    false
}

/// Leaves out of `selection` each built-in platform opentide does not deploy to
/// yet, with a warning saying so, never silently; and logs `platform_beta` for
/// each beta platform the selection names, one line a run. What a deploy and
/// its dry run call once on what they selected.
pub fn leave_undeployable(selection: &mut Selection) {
    opentide_workspace::info::log_beta_platforms(selection.platforms.keys().map(String::as_str));
    let mut left = Vec::new();
    selection.platforms.retain(|platform, rules| {
        let Some(row) = PlatformId::parse(platform).map(Platform::of) else {
            return true;
        };
        if row.deploys {
            return true;
        }
        let detail = format!(
            "opentide does not deploy to {} yet: {} rule(s) left out",
            row.label,
            rules.len()
        );
        tracing::warn!(
            system = platform.to_uppercase().as_str(),
            detail = detail.as_str(),
            "platform_not_deployable"
        );
        left.push(detail);
        false
    });
    selection.warnings.append(&mut left);
}

/// The rule files of `scope`, read with `read`, selected for the run.
pub fn select(
    statuses: &Statuses,
    scope: &Scope,
    read: &dyn Fn(&Path) -> Result<NodeRef, ObjectFileProblem>,
    options: &SelectOptions<'_>,
) -> Result<Selection, PlanError> {
    let mut selection = Selection::default();
    let run_names = run_names(options);
    if options.log && options.wide {
        tracing::warn!(
            detail = "Assembling plan without status filtering.",
            "wide_scope_enabled"
        );
    }
    if !scope.nested.is_empty() {
        if options.log {
            tracing::warn!(
                count = scope.nested.len(),
                files = format!("{:?}", scope.nested).as_str(),
                issue = NESTED_RULES_ISSUE,
                "deploy_nested_rules_skipped"
            );
        }
        selection
            .warnings
            .push(nested_warning(&scope.nested, options.folder));
    }
    for path in &scope.files {
        let (data, name, uuid) = read_rule(read, path)?;
        let chosen = chosen_platforms(
            statuses,
            options,
            &run_names,
            (&data, &name, &uuid),
            &mut selection,
        )?;
        if refused_for_vendor_ids(options, &data, &uuid, path, &chosen, &mut selection) {
            continue;
        }
        for platform in chosen {
            selection
                .platforms
                .entry(platform)
                .or_default()
                .push(uuid.clone());
        }
    }
    if !selection.refused.is_empty() && selection.platforms.is_empty() {
        return Err(PlanError::Failed(format!(
            "external_id_in_rule: {} rule(s) still carry vendor rule ids ({}) and nothing else \
             is left to deploy. Run 'opentide deploy migrate-state' and commit the result.",
            selection.refused.len(),
            selection.refused.join(", ")
        )));
    }
    Ok(selection)
}

/// A configured tenant as the plan reads it.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tenant {
    /// `name`.
    pub name: String,
    /// `strategies`: every deployable one when unset.
    pub strategies: RunStrategies,
    /// `manual`: only rules that list the tenant under `tenants` reach it.
    pub manual: bool,
}

#[verus_verify]
impl Tenant {
    /// Whether a run with `runs` deploys a `rule` rule here (`accepts`).
    #[verus_spec(r => ensures r == takes(*self, rule, runs@, false))]
    pub fn accepts(&self, rule: StatusStrategy, runs: &[StatusStrategy]) -> bool {
        self.takes(rule, runs, false)
    }

    /// Whether the tenant takes a `rule` rule in a run of `runs`
    /// ([`Tenant::accepts`], or any rule it accepts a run of when `wide`).
    #[verus_spec(r => ensures r == takes(*self, rule, runs@, wide))]
    pub fn takes(&self, rule: StatusStrategy, runs: &[StatusStrategy], wide: bool) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= runs.len(),
                forall|j: int|
                    0 <= j < i ==> !(holds(self.strategies@, #[trigger] runs@[j]) && (wide
                        || deploys_spec(rule, runs@[j]))),
            decreases runs.len() - i,
        ))]
        while i < runs.len() {
            if contains(&self.strategies, runs[i]) && (wide || deploys(rule, runs[i])) {
                return true;
            }
            i += 1;
        }
        false
    }
}

/// Why a rule block does not select a tenant, or `None` when it does
/// (`tenant_skip_reason`): a block that lists `tenants` selects only those;
/// otherwise every tenant that is not `manual`. The planner and the
/// documentation's Deployment section both read it here, so a page never
/// says a rule reaches a tenant that deploy skips. Proved: `None` exactly
/// when the block selects the tenant (`selects`).
#[verus_spec(r => ensures r is None <==> selects(name@, manual, listed@))]
pub fn tenant_skip_reason(name: &str, manual: bool, listed: &[String]) -> Option<&'static str> {
    if !listed.is_empty() {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= listed.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] listed@[j])@ != name@,
            decreases listed.len() - i,
        ))]
        while i < listed.len() {
            if listed[i].as_str() == name {
                return None;
            }
            i += 1;
        }
        return Some("not listed by the rule");
    }
    if manual {
        Some("manual tenant: only rules that list it under tenants reach it")
    } else {
        None
    }
}

/// The indices of the tenants a rule block that lists `listed`, of strategy
/// `rule`, reaches in a run of `runs` (`rule_tenants`): proved to be
/// exactly those (`reaching_exactly`), each once, in order.
#[verus_spec(r => ensures reaching_exactly(r@, tenants@, listed@, rule, runs@, wide))]
pub fn reaching(
    tenants: &[Tenant],
    listed: &[String],
    rule: StatusStrategy,
    runs: &[StatusStrategy],
    wide: bool,
) -> Vec<usize> {
    let mut reached: Vec<usize> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= tenants.len(),
            forall|j: int, k: int| 0 <= j < k < reached@.len() ==> reached@[j] < reached@[k],
            forall|j: int| 0 <= j < reached@.len() ==> reached@[j] < i,
            forall|t: int|
                0 <= t < i ==> (#[trigger] reaches(tenants@[t], listed@, rule, runs@, wide) <==> exists|
                    j: int,
                | 0 <= j < reached@.len() && reached@[j] == t),
        decreases tenants.len() - i,
    ))]
    while i < tenants.len() {
        let tenant = &tenants[i];
        if tenant_skip_reason(tenant.name.as_str(), tenant.manual, listed).is_none()
            && tenant.takes(rule, runs, wide)
        {
            proof_decl! { let ghost before = reached@; }
            reached.push(i);
            proof! {
                assert forall|t: int|
                    0 <= t < i + 1 implies (#[trigger] reaches(tenants@[t], listed@, rule, runs@, wide)
                    <==> exists|j: int| 0 <= j < reached@.len() && reached@[j] == t) by {
                    if t < i {
                        if exists|j: int| 0 <= j < before.len() && before[j] == t {
                            let j = choose|j: int| 0 <= j < before.len() && before[j] == t;
                            assert(reached@[j] == t);
                        }
                        if exists|j: int| 0 <= j < reached@.len() && reached@[j] == t {
                            let j = choose|j: int| 0 <= j < reached@.len() && reached@[j] == t;
                            assert(j < before.len());
                            assert(before[j] == t);
                        }
                    } else {
                        assert(reached@[before.len() as int] == t);
                    }
                }
            };
        } else {
            proof! {
                assert(forall|j: int| 0 <= j < reached@.len() ==> reached@[j] != i);
            };
        }
        i += 1;
    }
    reached
}

/// How a planned rule reads for the routing: the tenants its block lists,
/// and the strategy its status maps to; `None` when the routing cannot read
/// it (the index does not hold it, or its status maps to no strategy).
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleRead {
    /// The block's `tenants`.
    pub listed: Vec<String>,
    /// The strategy the block's status maps to.
    pub strategy: Option<StatusStrategy>,
}

/// Each planned rule's tenants, and the rules no tenant takes.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Routes {
    /// For each rule, in order, the indices of the tenants it reaches.
    pub reached: Vec<Vec<usize>>,
    /// The rules, in order, that reach no tenant.
    pub unrouted: Vec<usize>,
}

/// Where the planned rules `reads` go (the deploy's `targets`): each rule
/// to exactly the tenants it reaches, each once, or listed as unrouted, in
/// order and once, when it reaches none or cannot be read. No rule is left
/// out (#2618).
#[verus_spec(r =>
    ensures
        r.reached@.len() == reads@.len(),
        forall|k: int|
            0 <= k < reads@.len() ==> routes_rule(
                #[trigger] r.reached@[k]@,
                tenants@,
                reads@[k],
                runs@,
                wide,
            ),
        forall|j: int, k: int| 0 <= j < k < r.unrouted@.len() ==> r.unrouted@[j] < r.unrouted@[k],
        forall|k: int|
            0 <= k < reads@.len() ==> ((#[trigger] r.reached@[k]@).len() == 0 <==> exists|j: int|
                0 <= j < r.unrouted@.len() && r.unrouted@[j] == k),
        forall|j: int| 0 <= j < r.unrouted@.len() ==> r.unrouted@[j] < reads@.len(),
)]
pub fn route(
    tenants: &[Tenant],
    reads: &[RuleRead],
    runs: &[StatusStrategy],
    wide: bool,
) -> Routes {
    let mut reached: Vec<Vec<usize>> = Vec::new();
    let mut unrouted: Vec<usize> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= reads@.len(),
            reached@.len() == k,
            forall|m: int|
                0 <= m < k ==> routes_rule(#[trigger] reached@[m]@, tenants@, reads@[m], runs@, wide),
            forall|j: int, l: int| 0 <= j < l < unrouted@.len() ==> unrouted@[j] < unrouted@[l],
            forall|j: int| 0 <= j < unrouted@.len() ==> unrouted@[j] < k,
            forall|m: int|
                0 <= m < k ==> ((#[trigger] reached@[m]@).len() == 0 <==> exists|j: int|
                    0 <= j < unrouted@.len() && unrouted@[j] == m),
        decreases reads@.len() - k,
    ))]
    while k < reads.len() {
        let read = &reads[k];
        let these = match read.strategy {
            Some(rule) => reaching(tenants, &read.listed, rule, runs, wide),
            None => Vec::new(),
        };
        proof_decl! { let ghost before = unrouted@; }
        let none = these.is_empty();
        if none {
            unrouted.push(k);
        }
        reached.push(these);
        proof! {
            assert forall|m: int|
                0 <= m < k + 1 implies ((#[trigger] reached@[m]@).len() == 0 <==> exists|j: int|
                0 <= j < unrouted@.len() && unrouted@[j] == m) by {
                if m < k {
                    if exists|j: int| 0 <= j < before.len() && before[j] == m {
                        let j = choose|j: int| 0 <= j < before.len() && before[j] == m;
                        assert(unrouted@[j] == m);
                    }
                    if exists|j: int| 0 <= j < unrouted@.len() && unrouted@[j] == m {
                        let j = choose|j: int| 0 <= j < unrouted@.len() && unrouted@[j] == m;
                        assert(j < before.len());
                        assert(before[j] == m);
                    }
                } else if none {
                    assert(unrouted@[before.len() as int] == m);
                } else {
                    assert(forall|j: int| 0 <= j < unrouted@.len() ==> unrouted@[j] != m);
                }
            }
        }
        k += 1;
    }
    Routes { reached, unrouted }
}

/// The planned rules by tenant name ([`route_by_name`]): the shape of the
/// deploy's and the dry run's targets before the tenants and rules are named.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ByTenant {
    /// The tenants some rule reaches, as indices, each once, in the order
    /// the rules first reach them (names one rule reaches first come in
    /// that rule's tenant order, which the proof leaves open).
    pub tenants: Vec<usize>,
    /// For each of `tenants`, the rules that reach it, as indices, in order,
    /// each once.
    pub rules: Vec<Vec<usize>>,
    /// The rules, in order, that reach no tenant.
    pub unrouted: Vec<usize>,
}

/// Whether `v` holds `x` ([`contains_index`]).
#[verus_spec(r => ensures r == contains_index(v@, x as int))]
fn holds_index(v: &[usize], x: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= v@.len(),
            forall|j: int| 0 <= j < i ==> v@[j] != x,
        decreases v@.len() - i,
    ))]
    while i < v.len() {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

/// The rules of `reached` (each rule's tenants) that reach the tenant `t`,
/// in order, each once.
#[verus_spec(r =>
    ensures
        increasing(r@),
        forall|j: int| 0 <= j < r@.len() ==> r@[j] < reached@.len(),
        forall|k: int|
            0 <= k < reached@.len() ==> (contains_index(r@, k) <==> contains_index(#[trigger] reached@[k]@, t as int)),
)]
fn rules_reaching(reached: &[Vec<usize>], t: usize) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= reached@.len(),
            increasing(out@),
            forall|j: int| 0 <= j < out@.len() ==> out@[j] < k,
            forall|m: int| 0 <= m < k ==> (contains_index(out@, m) <==> contains_index(#[trigger] reached@[m]@, t as int)),
        decreases reached@.len() - k,
    ))]
    while k < reached.len() {
        proof_decl! { let ghost before = out@; }
        let here = holds_index(reached[k].as_slice(), t);
        if here {
            out.push(k);
        }
        proof! {
            assert forall|m: int| 0 <= m < k + 1 implies (contains_index(out@, m) <==> contains_index(
                #[trigger] reached@[m]@,
                t as int,
            )) by {
                if contains_index(out@, m) {
                    let j = choose|j: int| 0 <= j < out@.len() && out@[j] == m;
                    if j < before.len() {
                        assert(before[j] == m);
                        assert(contains_index(before, m));
                    }
                }
                if m < k && contains_index(before, m) {
                    let j = choose|j: int| 0 <= j < before.len() && before[j] == m;
                    assert(out@[j] == m);
                }
                if m == k && here {
                    assert(out@[before.len() as int] == k);
                }
            }
        }
        k += 1;
    }
    out
}

/// The tenants `reached` names, each once, in the order the rules first
/// reach them (`first_no_later`), and only those; each below `bound` when
/// every one `reached` names is.
#[expect(
    clippy::too_many_lines,
    reason = "the proof's invariants and steps are most of its lines"
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_spec(r =>
    with
        Ghost(bound): Ghost<int>
    requires
        forall|k: int, i: int|
            0 <= k < reached@.len() && 0 <= i < reached@[k]@.len() ==> #[trigger] reached@[k]@[i]
                < bound,
    ensures
        forall|a: int, b: int| 0 <= a < b < r@.len() ==> r@[a] != r@[b],
        forall|k: int, i: int|
            #![trigger reached@[k]@[i]]
            0 <= k < reached@.len() && 0 <= i < reached@[k]@.len() ==> contains_index(
                r@,
                reached@[k]@[i] as int,
            ),
        forall|a: int| 0 <= a < r@.len() ==> #[trigger] r@[a] < bound,
        forall|a: int| 0 <= a < r@.len() ==> #[trigger] named_by_some(reached@, r@[a] as int),
        forall|a: int, b: int|
            #![trigger r@[a], r@[b]]
            0 <= a < b < r@.len() ==> first_no_later(reached@, r@[a] as int, r@[b] as int),
)]
fn first_reached(reached: &[Vec<usize>]) -> Vec<usize> {
    let mut order: Vec<usize> = Vec::new();
    // The rule at which each of `order` was first named, for the proof.
    proof_decl! { let ghost mut from: Seq<usize> = Seq::empty(); }
    proof_decl! { let ghost mut at: Seq<usize> = Seq::empty(); }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= reached@.len(),
            forall|k2: int, i: int|
                0 <= k2 < reached@.len() && 0 <= i < reached@[k2]@.len() ==> #[trigger] reached@[k2]@[i]
                    < bound,
            forall|a: int, b: int| 0 <= a < b < order@.len() ==> order@[a] != order@[b],
            forall|m: int, i: int|
                #![trigger reached@[m]@[i]]
                0 <= m < k && 0 <= i < reached@[m]@.len() ==> contains_index(order@, reached@[m]@[i] as int),
            forall|a: int| 0 <= a < order@.len() ==> #[trigger] order@[a] < bound,
            from.len() == order@.len(),
            at.len() == order@.len(),
            forall|a: int|
                #![trigger order@[a]]
                #![trigger from[a]]
                #![trigger at[a]]
                0 <= a < order@.len() ==> 0 <= (from[a] as int) < k && (at[a] as int) < reached@[(
                    from[a] as int)]@.len() && reached@[(from[a] as int)]@[(at[a] as int)] == order@[a],
            forall|a: int, b: int|
                #![trigger order@[a], order@[b]]
                #![trigger from[a], order@[b]]
                0 <= a < b < order@.len() ==> !named_before(reached@, order@[b] as int, (from[a] as int)),
        decreases reached@.len() - k,
    ))]
    while k < reached.len() {
        let these = reached[k].as_slice();
        proof! {
            assert forall|a: int|
                #![trigger order@[a]]
                0 <= a < order@.len() implies 0 <= (from[a] as int) <= k && (at[a] as int)
                < reached@[(from[a] as int)]@.len() && reached@[(from[a] as int)]@[(at[a] as int)]
                == order@[a] by {
                assert(0 <= (from[a] as int) < k);
            }
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= k < reached@.len(),
                these@ == reached@[k as int]@,
                0 <= i <= these@.len(),
                forall|k2: int, i2: int|
                    0 <= k2 < reached@.len() && 0 <= i2 < reached@[k2]@.len()
                        ==> #[trigger] reached@[k2]@[i2] < bound,
                forall|a: int, b: int| 0 <= a < b < order@.len() ==> order@[a] != order@[b],
                forall|m: int, i2: int|
                    #![trigger reached@[m]@[i2]]
                    0 <= m < k && 0 <= i2 < reached@[m]@.len() ==> contains_index(
                        order@,
                        reached@[m]@[i2] as int,
                    ),
                forall|i2: int| 0 <= i2 < i ==> contains_index(order@, #[trigger] these@[i2] as int),
                forall|a: int| 0 <= a < order@.len() ==> #[trigger] order@[a] < bound,
                from.len() == order@.len(),
                at.len() == order@.len(),
                forall|a: int|
                    #![trigger order@[a]]
                    #![trigger from[a]]
                    #![trigger at[a]]
                    0 <= a < order@.len() ==> 0 <= (from[a] as int) <= k && (at[a] as int) < reached@[(
                    from[a] as int)]@.len() && reached@[(from[a] as int)]@[(at[a] as int)] == order@[a],
                forall|a: int, b: int|
                    #![trigger order@[a], order@[b]]
                    #![trigger from[a], order@[b]]
                    0 <= a < b < order@.len() ==> !named_before(reached@, order@[b] as int, (from[a] as int)),
            decreases these@.len() - i,
        ))]
        while i < these.len() {
            let t = these[i];
            proof_decl! { let ghost before = order@; }
            if !holds_index(order.as_slice(), t) {
                order.push(t);
                proof_decl! { let ghost old_from = from; }
                proof_decl! { let ghost old_at = at; }
                proof! {
                    from = from.push(k);
                    at = at.push(i);
                }
                proof! {
                    assert(t < bound) by {
                        assert(reached@[k as int]@[i as int] == t);
                    }
                    assert forall|x: int|
                        #![trigger contains_index(before, x)]
                        contains_index(before, x) implies contains_index(order@, x) by {
                        let j = choose|j: int| 0 <= j < before.len() && before[j] == x;
                        assert(order@[j] == x);
                    }
                    assert(contains_index(order@, t as int)) by {
                        assert(order@[before.len() as int] == t);
                    }
                    assert(contains_index(reached@[k as int]@, t as int)) by {
                        assert(reached@[k as int]@[i as int] == t);
                    }
                    // No rule before this one names `t`: it would be listed.
                    assert forall|m2: int| 0 <= m2 < k implies !contains_index(
                        #[trigger] reached@[m2]@,
                        t as int,
                    ) by {
                        if contains_index(reached@[m2]@, t as int) {
                            let i2 = choose|i2: int|
                                0 <= i2 < reached@[m2]@.len() && reached@[m2]@[i2] == t;
                            assert(contains_index(before, reached@[m2]@[i2] as int));
                        }
                    }
                    assert forall|a: int|
                        #![trigger order@[a]]
                        0 <= a < order@.len() implies 0 <= (from[a] as int) <= k && contains_index(
                        reached@[(from[a] as int)]@,
                        order@[a] as int,
                    ) by {
                        if a < before.len() {
                            assert(order@[a] == before[a]);
                            assert(from[a] == old_from[a]);
                            assert(at[a] == old_at[a]);
                        }
                    }
                    assert forall|a: int, b: int|
                        #![trigger order@[a], order@[b]]
                        0 <= a < b < order@.len() implies !named_before(
                        reached@,
                        order@[b] as int,
                        (from[a] as int),
                    ) by {
                        assert(order@[a] == before[a]);
                        assert(from[a] == old_from[a]);
                        if b == before.len() {
                            if named_before(reached@, t as int, (from[a] as int)) {
                                let m2 = choose|m2: int|
                                    0 <= m2 < (from[a] as int) && #[trigger] contains_index(
                                        reached@[m2]@,
                                        t as int,
                                    );
                                assert(!contains_index(reached@[m2]@, t as int));
                            }
                        } else {
                            assert(order@[b] == before[b]);
                        }
                    }
                };
            }
            i += 1;
        }
        proof! {
            assert forall|m: int, i2: int|
                #![trigger reached@[m]@[i2]]
                0 <= m < k + 1 && 0 <= i2 < reached@[m]@.len() implies contains_index(
                order@,
                reached@[m]@[i2] as int,
            ) by {
                if m == k {
                    assert(reached@[m]@[i2] == these@[i2]);
                }
            }
        }
        k += 1;
    }
    proof! {
        assert forall|a: int| 0 <= a < order@.len() implies #[trigger] named_by_some(
            reached@,
            order@[a] as int,
        ) by {
            let m = from[a] as int;
            assert(reached@[m]@[(at[a] as int)] == order@[a]);
            assert(contains_index(reached@[m]@, order@[a] as int));
        }
        assert forall|a: int, b: int|
            #![trigger order@[a], order@[b]]
            0 <= a < b < order@.len() implies first_no_later(
            reached@,
            order@[a] as int,
            order@[b] as int,
        ) by {
            let m = from[a] as int;
            assert(reached@[m]@[(at[a] as int)] == order@[a]);
            assert(contains_index(reached@[m]@, order@[a] as int));
            assert(!named_before(reached@, order@[b] as int, (from[a] as int)));
        }
    }
    order
}

/// The first tenant named as `tenants[t]` is.
#[verus_spec(r => requires t < tenants@.len(), ensures is_rep(tenants@, t as int, r as int))]
fn first_of_name(tenants: &[Tenant], t: usize) -> usize {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= t < tenants@.len(),
            forall|i: int| 0 <= i < j ==> !#[trigger] same_name(tenants@, i, t as int),
        decreases t - j,
    ))]
    while j < t {
        if tenants[j].name.as_str() == tenants[t].name.as_str() {
            return j;
        }
        j += 1;
    }
    t
}

/// Each rule's tenants, each replaced by the first tenant of its name.
#[verus_spec(r =>
    requires
        forall|k: int, i: int|
            0 <= k < reached@.len() && 0 <= i < reached@[k]@.len() ==> #[trigger] reached@[k]@[i]
                < tenants@.len(),
    ensures
        r@.len() == reached@.len(),
        forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k])@.len() == reached@[k]@.len(),
        forall|k: int, i: int|
            #![trigger r@[k]@[i]]
            0 <= k < r@.len() && 0 <= i < r@[k]@.len() ==> is_rep(
                tenants@,
                reached@[k]@[i] as int,
                r@[k]@[i] as int,
            ),
)]
fn by_rep(reached: &[Vec<usize>], tenants: &[Tenant]) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= reached@.len(),
            out@.len() == k,
            forall|k2: int, i: int|
                0 <= k2 < reached@.len() && 0 <= i < reached@[k2]@.len() ==> #[trigger] reached@[k2]@[i]
                    < tenants@.len(),
            forall|m: int| 0 <= m < k ==> (#[trigger] out@[m])@.len() == reached@[m]@.len(),
            forall|m: int, i: int|
                #![trigger out@[m]@[i]]
                0 <= m < k && 0 <= i < out@[m]@.len() ==> is_rep(
                    tenants@,
                    reached@[m]@[i] as int,
                    out@[m]@[i] as int,
                ),
        decreases reached@.len() - k,
    ))]
    while k < reached.len() {
        let these = reached[k].as_slice();
        let mut reps: Vec<usize> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= k < reached@.len(),
                these@ == reached@[k as int]@,
                0 <= i <= these@.len(),
                reps@.len() == i,
                forall|k2: int, i2: int|
                    0 <= k2 < reached@.len() && 0 <= i2 < reached@[k2]@.len()
                        ==> #[trigger] reached@[k2]@[i2] < tenants@.len(),
                forall|i2: int|
                    0 <= i2 < i ==> is_rep(tenants@, these@[i2] as int, #[trigger] reps@[i2] as int),
            decreases these@.len() - i,
        ))]
        while i < these.len() {
            proof! {
                assert(these@[i as int] == reached@[k as int]@[i as int]);
            }
            reps.push(first_of_name(tenants, these[i]));
            i += 1;
        }
        proof_decl! { let ghost before = out@; }
        out.push(reps);
        proof! {
            assert forall|m: int, i2: int|
                #![trigger out@[m]@[i2]]
                0 <= m < k + 1 && 0 <= i2 < out@[m]@.len() implies is_rep(
                tenants@,
                reached@[m]@[i2] as int,
                out@[m]@[i2] as int,
            ) by {
                if m < k {
                    assert(out@[m] == before[m]);
                } else {
                    assert(out@[m]@ == reps@);
                    assert(is_rep(tenants@, these@[i2] as int, reps@[i2] as int));
                }
            }
            assert forall|m: int| 0 <= m < k + 1 implies (#[trigger] out@[m])@.len()
                == reached@[m]@.len() by {
                if m < k {
                    assert(out@[m] == before[m]);
                }
            }
        }
        k += 1;
    }
    out
}

/// Where the planned rules `reads` go, by tenant name ([`route`] grouped,
/// #2937): each name some rule reaches, once (its first tenant's index), in
/// the order the rules first reach them (ties, names one rule reaches first,
/// in that rule's tenant order: not proved), with exactly the rules that reach a
/// tenant of that name, in order, each once; every rule that reaches no
/// tenant (or cannot be read) listed once, in order, in `unrouted`. No rule
/// is left out: a rule is under each name it reaches, or unrouted.
#[expect(
    clippy::too_many_lines,
    reason = "the proof's invariants and steps are most of its lines"
)]
#[verus_verify(rlimit(40))]
#[verus_spec(r =>
    ensures
        r.tenants@.len() == r.rules@.len(),
        forall|a: int| 0 <= a < r.tenants@.len() ==> is_rep(tenants@, #[trigger] r.tenants@[a] as int, r.tenants@[a] as int),
        forall|a: int, b: int|
            #![trigger r.tenants@[a], r.tenants@[b]]
            0 <= a < b < r.tenants@.len() ==> !same_name(tenants@, r.tenants@[a] as int, r.tenants@[b] as int),
        forall|a: int, b: int|
            #![trigger r.tenants@[a], r.tenants@[b]]
            0 <= a < b < r.tenants@.len() ==> name_first_no_later(tenants@, reads@, r.tenants@[a] as int, r.tenants@[b] as int, runs@, wide),
        forall|g: int| 0 <= g < r.rules@.len() ==> increasing(#[trigger] r.rules@[g]@),
        forall|g: int, j: int|
            0 <= g < r.rules@.len() && 0 <= j < r.rules@[g]@.len() ==> #[trigger] r.rules@[g]@[j]
                < reads@.len(),
        forall|g: int, k: int|
            #![trigger r.rules@[g], reads@[k]]
            0 <= g < r.rules@.len() && 0 <= k < reads@.len() ==> (contains_index(r.rules@[g]@, k)
                <==> reaches_name(tenants@, reads@[k], r.tenants@[g] as int, runs@, wide)),
        forall|k: int, t: int|
            0 <= k < reads@.len() && #[trigger] rule_reaches(tenants@, reads@[k], t, runs@, wide)
                ==> exists|g: int| 0 <= g < r.tenants@.len() && #[trigger] same_name(tenants@, r.tenants@[g] as int, t),
        increasing(r.unrouted@),
        forall|j: int| 0 <= j < r.unrouted@.len() ==> r.unrouted@[j] < reads@.len(),
        forall|k: int|
            #![trigger reads@[k]]
            0 <= k < reads@.len() ==> (contains_index(r.unrouted@, k) <==> reaches_none(
                tenants@,
                reads@[k],
                runs@,
                wide,
            )),
)]
pub fn route_by_name(
    tenants: &[Tenant],
    reads: &[RuleRead],
    runs: &[StatusStrategy],
    wide: bool,
) -> ByTenant {
    let routes = route(tenants, reads, runs, wide);
    proof_decl! { let ghost reached = routes.reached@; }
    proof! {
        lemma_reached_per_tenant(tenants@, reads@, reached, runs@, wide);
    }
    let reps = by_rep(routes.reached.as_slice(), tenants);
    proof_decl! { let ghost rs = reps@; }
    proof! {
        assert forall|k: int, i: int|
            0 <= k < rs.len() && 0 <= i < rs[k]@.len() implies #[trigger] rs[k]@[i] < tenants@.len() by {
            assert(is_rep(tenants@, reached[k]@[i] as int, rs[k]@[i] as int));
        }
    }
    proof_with! { Ghost(tenants@.len() as int) }
    let order = first_reached(reps.as_slice());
    // The first-named tenants `order` holds, each its own first.
    proof! {
        assert forall|a: int| 0 <= a < order@.len() implies is_rep(
            tenants@,
            #[trigger] order@[a] as int,
            order@[a] as int,
        ) by {
            assert(named_by_some(rs, order@[a] as int));
            let m = choose|m: int| 0 <= m < rs.len() && #[trigger] contains_index(rs[m]@, order@[a] as int);
            let i = choose|i: int| 0 <= i < rs[m]@.len() && rs[m]@[i] == order@[a];
            let t = reached[m]@[i] as int;
            assert(is_rep(tenants@, t, rs[m]@[i] as int));
            assert forall|j: int| 0 <= j < order@[a] implies !#[trigger] same_name(
                tenants@,
                j,
                order@[a] as int,
            ) by {
                assert(!same_name(tenants@, j, t));
            }
        }
        assert forall|k: int, x: int|
            0 <= k < reads@.len() && is_rep(tenants@, x, x) implies (contains_index(rs[k]@, x)
            <==> #[trigger] reaches_name(tenants@, reads@[k], x, runs@, wide)) by {
            assert forall|i: int| 0 <= i < rs[k]@.len() implies is_rep(
                tenants@,
                reached[k]@[i] as int,
                #[trigger] rs[k]@[i] as int,
            ) by {}
            assert forall|t: int| (contains_index(reached[k]@, t) <==> #[trigger] rule_reaches(
                tenants@,
                reads@[k],
                t,
                runs@,
                wide,
            )) by {
                if contains_index(reached[k]@, t) {
                    let i = choose|i: int| 0 <= i < reached[k]@.len() && reached[k]@[i] == t;
                    assert(reached[k]@[i] < tenants@.len());
                }
            }
            lemma_rep_names(tenants@, reads@, reached, rs, runs@, wide, k, x);
        }
    }
    let mut rules: Vec<Vec<usize>> = Vec::new();
    let mut g = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= g <= order@.len(),
            rules@.len() == g,
            rs == reps@,
            rs.len() == reads@.len(),
            forall|a: int| 0 <= a < g ==> increasing(#[trigger] rules@[a]@),
            forall|a: int, j: int|
                0 <= a < g && 0 <= j < rules@[a]@.len() ==> #[trigger] rules@[a]@[j] < reads@.len(),
            forall|a: int, k: int|
                #![trigger rules@[a], rs[k]]
                0 <= a < g && 0 <= k < reads@.len() ==> (contains_index(rules@[a]@, k)
                    <==> contains_index(rs[k]@, order@[a] as int)),
        decreases order@.len() - g,
    ))]
    while g < order.len() {
        let these = rules_reaching(reps.as_slice(), order[g]);
        proof_decl! { let ghost old_rules = rules@; }
        rules.push(these);
        proof! {
            assert forall|a: int, k: int|
                #![trigger rules@[a], rs[k]]
                0 <= a < g + 1 && 0 <= k < reads@.len() implies (contains_index(rules@[a]@, k)
                <==> contains_index(rs[k]@, order@[a] as int)) by {
                if a == g {
                    assert(rules@[a] == these);
                } else {
                    assert(rules@[a] == old_rules[a]);
                }
            }
        }
        g += 1;
    }
    proof! {
        assert forall|g2: int, k: int|
            #![trigger rules@[g2], reads@[k]]
            0 <= g2 < rules@.len() && 0 <= k < reads@.len() implies (contains_index(rules@[g2]@, k)
            <==> reaches_name(tenants@, reads@[k], order@[g2] as int, runs@, wide)) by {
            assert(contains_index(rules@[g2]@, k) <==> contains_index(rs[k]@, order@[g2] as int));
            assert(is_rep(tenants@, order@[g2] as int, order@[g2] as int));
        }
        assert forall|a: int, b: int|
            #![trigger order@[a], order@[b]]
            0 <= a < b < order@.len() implies !same_name(tenants@, order@[a] as int, order@[b] as int) by {
            lemma_rep(tenants@, order@[a] as int, order@[b] as int, order@[a] as int, order@[b] as int);
        }
        assert forall|a: int, b: int|
            #![trigger order@[a], order@[b]]
            0 <= a < b < order@.len() implies name_first_no_later(tenants@, reads@, order@[a] as int, order@[b] as int, runs@, wide) by {
            assert(first_no_later(rs, order@[a] as int, order@[b] as int));
            let m = choose|m: int|
                0 <= m < rs.len() && #[trigger] contains_index(rs[m]@, order@[a] as int) && !named_before(rs, order@[b] as int, m);
            assert(is_rep(tenants@, order@[a] as int, order@[a] as int));
            assert(is_rep(tenants@, order@[b] as int, order@[b] as int));
            assert(reaches_name(tenants@, reads@[m], order@[a] as int, runs@, wide));
            assert forall|k2: int| 0 <= k2 < m implies !#[trigger] reaches_name(tenants@, reads@[k2], order@[b] as int, runs@, wide) by {
                if reaches_name(tenants@, reads@[k2], order@[b] as int, runs@, wide) {
                    assert(contains_index(rs[k2]@, order@[b] as int));
                }
            }
        }
        assert forall|k: int, t: int|
            0 <= k < reads@.len() && #[trigger] rule_reaches(tenants@, reads@[k], t, runs@, wide)
                implies exists|g2: int| 0 <= g2 < order@.len() && #[trigger] same_name(tenants@, order@[g2] as int, t) by {
            assert(contains_index(reached[k]@, t));
            let i = choose|i: int| 0 <= i < reached[k]@.len() && reached[k]@[i] == t;
            assert(is_rep(tenants@, t, rs[k]@[i] as int));
            assert(contains_index(order@, rs[k]@[i] as int));
            let g2 = choose|g2: int| 0 <= g2 < order@.len() && order@[g2] == rs[k]@[i];
            assert(same_name(tenants@, order@[g2] as int, t));
        }
        assert forall|k: int|
            #![trigger reads@[k]]
            0 <= k < reads@.len() implies (contains_index(routes.unrouted@, k) <==> reaches_none(
            tenants@,
            reads@[k],
            runs@,
            wide,
        )) by {
            assert(reached[k]@.len() == 0 <==> exists|j: int|
                0 <= j < routes.unrouted@.len() && routes.unrouted@[j] == k);
            if reached[k]@.len() > 0 {
                let t = reached[k]@[0] as int;
                assert(contains_index(reached[k]@, t));
                assert(rule_reaches(tenants@, reads@[k], t, runs@, wide));
            } else {
                assert forall|t: int| !#[trigger] rule_reaches(tenants@, reads@[k], t, runs@, wide) by {
                    if rule_reaches(tenants@, reads@[k], t, runs@, wide) {
                        assert(contains_index(reached[k]@, t));
                    }
                }
            }
        }
    }
    ByTenant {
        tenants: order,
        rules,
        unrouted: routes.unrouted,
    }
}

impl Tenant {
    /// The plan's view of a configured tenant: the strategies it names (a
    /// list, or one string, trimmed and in any case), every deployable one
    /// when it names none.
    pub fn from_config(tenant: &ConfigTenant) -> Self {
        let named = |names: &[&str]| -> RunStrategies {
            crate::strategy::DEPLOYABLE
                .into_iter()
                .filter(|strategy| {
                    names
                        .iter()
                        .any(|text| text.trim().eq_ignore_ascii_case(strategy.name()))
                })
                .collect()
        };
        let strategies = match &tenant.strategies {
            Strategies::List(items) => {
                let items: Vec<&str> = items.iter().map(String::as_str).collect();
                named(&items)
            }
            Strategies::One(text) => named(&[text.as_str()]),
            Strategies::Unset => crate::strategy::DEPLOYABLE.to_vec(),
        };
        Self {
            name: tenant.name.clone(),
            strategies,
            manual: tenant.manual,
        }
    }
}

/// The tenants a rule block lists under `tenants`.
pub fn listed_tenants(block: &Json) -> Vec<String> {
    crate::deploy::strings(block.get("tenants"))
}

/// The tenants a rule's block reaches: those listed by
/// the block when it lists any, else every tenant that is not `manual`, each
/// when it accepts a run strategy that deploys the block's status
/// ([`reaching`], proved, #2618).
pub fn rule_tenants<'t>(
    tenants: &'t [Tenant],
    block: &Json,
    strategy: StatusStrategy,
    runs: &[StatusStrategy],
    wide: bool,
) -> Vec<&'t Tenant> {
    reaching(tenants, &listed_tenants(block), strategy, runs, wide)
        .into_iter()
        .filter_map(|at| tenants.get(at))
        .collect()
}

/// Why [`rule_tenants`] reaches no tenant of `platform` for a block of
/// `status` (strategy `strategy`): no tenant accepts the strategy, or the
/// block's `tenants` list names none that does, or those that do are
/// `manual` and the block lists none (#1653).
pub fn unrouted_reason(
    platform: &str,
    tenants: &[Tenant],
    block: &Json,
    status: &str,
    strategy: StatusStrategy,
    runs: &[StatusStrategy],
    wide: bool,
) -> String {
    let takes = |tenant: &&Tenant| tenant.takes(strategy, runs, wide);
    let strategy = strategy.name();
    let accepting: Vec<&Tenant> = tenants.iter().filter(takes).collect();
    let listed = matches!(block.get("tenants"), Some(Json::Array(items)) if !items.is_empty());
    if accepting.is_empty() {
        format!("not sent: no {platform} tenant takes its status {status} ({strategy} strategy)")
    } else if listed {
        format!(
            "not sent: its tenants list names no {platform} tenant that takes its status \
             {status} ({strategy} strategy)"
        )
    } else {
        format!(
            "not sent: the {platform} tenants that take its status {status} ({strategy} \
             strategy) are manual, and its tenants list does not name them"
        )
    }
}

/// Why a planned rule the workspace's index does not hold is not sent: the
/// run routes a rule by the block the index reads (#2618).
pub const UNREAD_REASON: &str = "not sent: the workspace index holds no rule with this uuid";

/// Each platform's tenants and the rules each takes, in the deployment's
/// order (`deploy`'s and the dry run's targets).
pub type Targets = IndexMap<String, IndexMap<String, Vec<String>>>;

/// A rule no tenant of a platform takes: (platform, uuid, reason).
pub type Unrouted = Vec<(String, String, String)>;

/// Why a rule reaches no tenant: the status the routing read (its block
/// is read again for a rule that reaches none, so a run keeps no copy of
/// every rule's block), or the reason it could not read them.
enum Unread {
    /// The rule's status on the platform and its strategy.
    Block {
        status: String,
        strategy: StatusStrategy,
    },
    /// The index does not hold it, or its status maps to no strategy.
    Reason(String),
}

/// Where the rules of `deployment` go, per platform but those of `skip`
/// (the dry run reports tenantless platforms on their own): each rule to
/// the tenants it reaches, or in the unrouted rules with why. The deploy
/// sends and the dry run previews this one routing (#2936, #2937): a rule
/// the index does not hold, or whose status names no strategy, reaches no
/// tenant and is listed, never dropped (#2618), and the status is read as
/// the plan selected it (a number is its text). Proved
/// ([`route_by_name`]): every rule is under exactly the tenant names it
/// reaches, each once and in the rules' order, or unrouted, once.
pub fn targets(
    workspace: &opentide_workspace::Workspace,
    owned: &crate::Owned,
    deployment: &IndexMap<String, Vec<String>>,
    skip: &[&String],
    runs: &[StatusStrategy],
    wide: bool,
) -> (Targets, Unrouted) {
    let index = workspace.index();
    let mut targets: Targets = IndexMap::new();
    let mut unrouted: Unrouted = Vec::new();
    for (platform, uuids) in deployment {
        if skip.contains(&platform) {
            continue;
        }
        let tenants: Vec<Tenant> = tenants(&owned.config, &PlatformKey::new(platform))
            .iter()
            .map(Tenant::from_config)
            .collect();
        // The rule's block on the platform; `None` when the index does not
        // hold the rule.
        let block_of = |uuid: &String| -> Option<Json> {
            let rule = index.get("rule", uuid).and_then(|object| object.root())?;
            Some(
                Json::from_node(rule)
                    .get("configurations")
                    .and_then(|configurations| configurations.get(platform))
                    .cloned()
                    .unwrap_or(Json::Null),
            )
        };
        let unread = |reason: String| {
            let read = RuleRead {
                listed: Vec::new(),
                strategy: None,
            };
            (read, Unread::Reason(reason))
        };
        let read = |uuid: &String| -> (RuleRead, Unread) {
            let Some(block) = block_of(uuid) else {
                return unread(UNREAD_REASON.to_owned());
            };
            // The status as the plan read it (`select`): a number is its text.
            let status = crate::deploy::status(&block).unwrap_or_default();
            match owned.statuses.strategy(&status) {
                Ok(strategy) => {
                    let read = RuleRead {
                        listed: listed_tenants(&block),
                        strategy: Some(strategy),
                    };
                    (read, Unread::Block { status, strategy })
                }
                Err(error) => unread(format!("not sent: {error}")),
            }
        };
        let (reads, why): (Vec<RuleRead>, Vec<Unread>) = uuids.iter().map(read).unzip();
        // Proved (`route_by_name`): one entry a tenant name some rule
        // reaches, in the order the rules first reach them, with exactly the
        // rules that reach a tenant of that name, in order, each once; every
        // other rule unrouted, once. Two tenants of one name (no check
        // refuses them) share one entry.
        let routes = route_by_name(&tenants, &reads, runs, wide);
        let per_tenant: IndexMap<String, Vec<String>> = routes
            .tenants
            .iter()
            .zip(&routes.rules)
            .filter_map(|(&at, rules)| {
                let named = rules
                    .iter()
                    .filter_map(|&k| uuids.get(k))
                    .map(|uuid| canonical_uuid(uuid))
                    .collect();
                Some((tenants.get(at)?.name.clone(), named))
            })
            .collect();
        let listed = routes
            .unrouted
            .iter()
            .filter_map(|&at| Some((uuids.get(at)?, why.get(at)?)));
        for (uuid, unread) in listed {
            let reason = match unread {
                Unread::Reason(reason) => reason.clone(),
                Unread::Block { status, strategy } => {
                    let block = block_of(uuid).unwrap_or(Json::Null);
                    unrouted_reason(platform, &tenants, &block, status, *strategy, runs, wide)
                }
            };
            unrouted.push((platform.clone(), canonical_uuid(uuid), reason));
        }
        targets.insert(platform.clone(), per_tenant);
    }
    (targets, unrouted)
}

/// One rule on one tenant (`PlannedChange`).
// Its `action` is a `&'static str`, which Verus gives no `Clone` spec; no proof
// clones a change.
#[cfg_attr(verus_keep_ghost, verifier::allow(autoderive_clone_without_spec))]
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Change {
    /// The platform.
    pub platform: String,
    /// The tenant; `None` when the platform has none.
    pub tenant: Option<String>,
    /// The rule's UUID.
    pub uuid: String,
    /// Its name.
    pub name: String,
    /// The block's status.
    pub status: String,
    /// `create`, `update`, `upsert`, `disable`, `delete` or `adopt`.
    pub action: &'static str,
    /// A dry run could not compile it.
    pub fails: bool,
    /// A rule whose file is gone, retired by `deploy --prune` (#1713): its
    /// `action` is `delete` and its `status` the one its file last had.
    pub retired: bool,
    /// A retired rule whose file is still there, and no longer selects the
    /// tenant (#4719).
    pub deselected: bool,
}

/// The actions, in tally order, with their words in a plan. `adopt` (#4228):
/// a rule with no recorded id on a platform that looks it up by its opentide
/// marker at deploy time, then creates it or adopts the one it finds.
pub const ACTIONS: [(&str, &str); 6] = [
    ("create", "to create"),
    ("update", "to update"),
    ("upsert", "to create or update"),
    ("disable", "to disable"),
    ("delete", "to delete"),
    ("adopt", "to create or adopt"),
];

/// The actions a plan names only when it has one (its message and its
/// `summary`): no plan of a workspace without them changes.
const SHOWN_WHEN_PLANNED: [&str; 2] = ["upsert", "adopt"];

impl Change {
    /// The entry of the result's `changes` list.
    pub fn to_json(&self) -> Json {
        let mut row = Object::new();
        row.insert("platform".into(), self.platform.clone().into());
        row.insert(
            "tenant".into(),
            self.tenant.clone().map_or(Json::Null, Json::Str),
        );
        row.insert("uuid".into(), self.uuid.clone().into());
        row.insert("name".into(), self.name.clone().into());
        row.insert("status".into(), self.status.clone().into());
        row.insert("action".into(), self.action.into());
        if self.fails {
            row.insert("fails".into(), Json::Bool(true));
        }
        if self.retired {
            row.insert("retired".into(), Json::Bool(true));
        }
        if self.deselected {
            row.insert("deselected".into(), Json::Bool(true));
        }
        Json::Object(row)
    }
}

/// The external id the deployment state holds for a rule on a tenant: `None`
/// when the shard is absent or cannot be used.
pub fn state_id(
    fs: &dyn FileSystem,
    workspace: &Path,
    uuid: &str,
    platform: &str,
    tenant: &str,
) -> Option<String> {
    state_ids(fs, workspace, uuid)?
        .get(platform)?
        .get(tenant.trim())
        .filter(|id| !id.is_empty())
        .cloned()
}

/// [`state_id`], or, for a run that records its bindings in the inflight id
/// record (*records*: a pull or merge request run,
/// [`crate::state_plan::Settings::records_inflight`]), the record's binding
/// when the shard has none: the record is read after the shard
/// (deployment-state 1.23, "Who reads it").
pub fn bound_id(
    fs: &dyn FileSystem,
    workspace: &Path,
    uuid: &str,
    platform: &str,
    tenant: &str,
    records: bool,
) -> Option<String> {
    if !records {
        return state_id(fs, workspace, uuid, platform, tenant);
    }
    opentide_workspace::state::inflight::seen_id(fs, workspace, uuid, platform, tenant, true)
        .ok()
        .flatten()
}

/// Every external id the deployment state holds for a rule, by platform
/// then tenant, in the shard's order: `None` when the shard is absent or
/// cannot be used (another spelling of it exists, its schema or UUID is
/// not the rule's, a platform stores no ids, an id is not text, a tenant
/// key is blank or padded).
pub fn state_ids(
    fs: &dyn FileSystem,
    workspace: &Path,
    uuid: &str,
) -> Option<IndexMap<String, IndexMap<String, String>>> {
    let canonical = canonical_uuid(uuid);
    let dir = workspace.join(".opentide/states/deployment");
    let names: Vec<String> = fs
        .read_dir(&dir)
        .ok()?
        .into_iter()
        .map(|entry| entry.name.clone())
        .collect();
    let file = format!("{canonical}.json");
    // Another spelling of the same rule's shard makes the state unusable.
    let variants = names.iter().any(|name| {
        let stem = name
            .len()
            .checked_sub(5)
            .and_then(|at| name.split_at_checked(at))
            .filter(|(_, suffix)| suffix.eq_ignore_ascii_case(".json"))
            .map(|(stem, _)| stem);
        name != &file && stem.is_some_and(|stem| canonical_uuid(stem) == canonical)
    });
    if variants || !names.contains(&file) {
        return None;
    }
    let bytes = fs.read(&dir.join(&file)).ok()?;
    let payload: Json = serde_json::from_slice(&bytes).ok()?;
    if payload.get("schema")?.as_str()? != "deployment.state::1.0"
        || payload.get("object_uuid")?.as_str()? != canonical
    {
        return None;
    }
    let mut found = IndexMap::new();
    for (name, tenants) in payload.get("platforms")?.as_object()? {
        if !opentide_workspace::state::stores_ids(name) {
            return None;
        }
        let sysdig = name == opentide_workspace::state::sysdig::PLATFORM;
        let mut ids = IndexMap::new();
        for (key, id) in tenants.as_object()? {
            let id = if sysdig {
                // A Sysdig binding is an object (the rule id, its name and
                // policies, #3448), read as the workspace reads it.
                let value = serde_json::to_value(id).ok()?;
                opentide_workspace::state::sysdig::read(&value).ok()?.0
            } else {
                id.as_str()?.to_owned()
            };
            if key.trim().is_empty() || key.trim() != key {
                return None;
            }
            ids.insert(key.clone(), id);
        }
        found.insert(name.clone(), ids);
    }
    Some(found)
}

/// What a change does: `delete` only for a status that maps to
/// `DELETION` and `disable` only for one that maps to `DISABLEMENT`
/// ([`action_of`], proved, #2618). `known` (the deployment state's id) is
/// read only for a change that creates or updates on a tenant of a
/// platform whose ids the state keeps.
pub fn action(
    statuses: &Statuses,
    platform: &str,
    has_tenant: bool,
    status: &str,
    known: &dyn Fn() -> Option<String>,
) -> &'static str {
    let strategy = statuses.strategy(status).ok();
    // A platform plugin records the ids its platform gives, as the built-in
    // platforms whose external id the deployment state keeps do (UC-4.5b).
    let stores_ids = opentide_workspace::state::stores_ids(platform);
    let lookup = !strategy.is_some_and(retiring) && stores_ids && has_tenant;
    action_of(
        strategy,
        stores_ids,
        has_tenant,
        lookup && known().is_some(),
    )
    .name()
}

/// Whether the rule of *block* is addressed by its uuid on *platform*, though
/// the platform keeps ids: a HarfangLab Sigma rule (harfanglab-1.0 1.18), which
/// keeps no deployment state and never adopts; a YARA file's id is the tenant's.
/// The `sigma` key decides first, as the block's kind does.
#[must_use]
pub fn keeps_no_id(platform: &str, block: Option<&Json>) -> bool {
    let has = |kind: &str| {
        block
            .and_then(|block| block.get(kind))
            .is_some_and(|value| !value.is_null())
    };
    platform == crate::harfanglab::PLATFORM && (has("sigma") || !has("yara"))
}

/// [`action`] for a rule [`keeps_no_id`] says is addressed by its uuid:
/// `upsert`, `disable` or `delete`.
#[must_use]
pub fn action_by_uuid(statuses: &Statuses, has_tenant: bool, status: &str) -> &'static str {
    action_of(statuses.strategy(status).ok(), false, has_tenant, false).name()
}

/// What a change does on a platform.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Action {
    /// `create`.
    Create,
    /// `update`.
    Update,
    /// `upsert`: create or update, on a platform whose ids the state does
    /// not keep.
    Upsert,
    /// `disable`.
    Disable,
    /// `delete`.
    Delete,
}

#[verus_verify]
impl Action {
    /// Its word in a plan (`ACTIONS`).
    pub fn name(self) -> &'static str {
        match self {
            Action::Create => "create",
            Action::Update => "update",
            Action::Upsert => "upsert",
            Action::Disable => "disable",
            Action::Delete => "delete",
        }
    }
}

/// What a change of a rule whose status maps to `strategy` does, on a
/// platform whose ids the state keeps (`stores_ids`) or not, on a tenant
/// (`has_tenant`) or not, the state knowing its id (`known`) or not:
/// `Delete` exactly under `DELETION`, `Disable` exactly under
/// `DISABLEMENT`; otherwise `Upsert` where no id is kept, `Update` where
/// the state knows the id on a tenant, else `Create`.
#[verus_spec(r =>
    ensures
        (r == Action::Delete) == (strategy == Some(StatusStrategy::Deletion)),
        (r == Action::Disable) == (strategy == Some(StatusStrategy::Disablement)),
        strategy != Some(StatusStrategy::Deletion) && strategy != Some(StatusStrategy::Disablement)
            ==> r == (if !stores_ids {
            Action::Upsert
        } else if has_tenant && known {
            Action::Update
        } else {
            Action::Create
        }),
)]
pub fn action_of(
    strategy: Option<StatusStrategy>,
    stores_ids: bool,
    has_tenant: bool,
    known: bool,
) -> Action {
    match strategy {
        Some(StatusStrategy::Deletion) => return Action::Delete,
        Some(StatusStrategy::Disablement) => return Action::Disable,
        _ => {}
    }
    if !stores_ids {
        Action::Upsert
    } else if has_tenant && known {
        Action::Update
    } else {
        Action::Create
    }
}

/// *action* (from [`action`]) on a platform that adopts by marker (#4228,
/// deployment-state row 7): a `create` of a rule with no recorded id on a
/// tenant (`known` none) is `adopt`, which the deploy decides by looking the
/// rule up. A `disable` or `delete` with no recorded id (row 4) keeps its
/// action, so drift and verification read it as the removal it is (drift
/// skips it, #3477); the deploy still looks it up. Any other action is as it
/// is.
pub fn adopting(
    action: &'static str,
    adopts: bool,
    has_tenant: bool,
    known: &dyn Fn() -> Option<String>,
) -> &'static str {
    if adopts && has_tenant && action == "create" && known().is_none() {
        "adopt"
    } else {
        action
    }
}

/// The environment variable that lets a deploy change more rules on one
/// tenant than `max_changed_rules` allows, as `--allow-bulk` does.
pub const ALLOW_BULK_ENV: &str = "OPENTIDE_ALLOW_BULK";

/// The most rules a deploy may change on one tenant without being asked:
/// `deployment.max_changed_rules` of the configuration, or the default when it
/// sets none (or something that is not a whole number from 0). `0` is no
/// limit.
pub fn max_changed_rules(config: &Config) -> usize {
    let default = usize::try_from(DEFAULT_MAX_CHANGED_RULES).unwrap_or_default();
    config
        .deployment
        .max_changed_rules
        .map_or(default, |limit| usize::try_from(limit).unwrap_or(default))
}

/// A tenant a deploy would change more rules on than `max_changed_rules`
/// allows.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bulk {
    /// The platform.
    pub platform: String,
    /// The tenant.
    pub tenant: String,
    /// The rules the run would create, update, disable or delete there.
    pub changes: usize,
}

/// Whether two changes are on the same tenant of the same platform.
#[verus_spec(r => requires b.tenant is Some, ensures r == on(*a, b.platform@, b.tenant->Some_0@))]
fn same_tenant(a: &Change, b: &Change) -> bool {
    match (&a.tenant, &b.tenant) {
        (Some(x), Some(y)) => a.platform == b.platform && *x == *y,
        _ => false,
    }
}

/// The tenant of `firsts` that `changes[i]` is on, if any: `keys` are their
/// platforms and tenants, and `candidates` every one of them whose tenant
/// has `changes[i]`'s name (those of other names are not looked at).
#[verus_spec(r =>
    with
        Ghost(keys): Ghost<Seq<(Seq<char>, Seq<char>)>>
    requires
        i < changes@.len(),
        changes@[i as int].tenant is Some,
        keys.len() == firsts@.len(),
        forall|h: int|
            0 <= h < firsts@.len() ==> #[trigger] firsts@[h] < changes@.len()
                && changes@[firsts@[h] as int].tenant is Some && keys[h] == key_of(
                changes@[firsts@[h] as int],
            ),
        forall|m: int| 0 <= m < candidates@.len() ==> #[trigger] candidates@[m] < firsts@.len(),
        forall|h: int|
            0 <= h < firsts@.len() && (#[trigger] keys[h]).1 == changes@[i as int].tenant->Some_0@
                ==> candidates@.contains(h as usize),
    ensures
        r matches Some(g) ==> g < firsts@.len() && on(
            changes@[i as int],
            keys[g as int].0,
            keys[g as int].1,
        ),
        r is None ==> forall|h: int|
            0 <= h < firsts@.len() ==> !on(changes@[i as int], (#[trigger] keys[h]).0, keys[h].1),
)]
fn find_tenant(
    changes: &[Change],
    firsts: &[usize],
    candidates: &[usize],
    i: usize,
) -> Option<usize> {
    // A position in `firsts` fits a `usize`.
    let _tenants = firsts.len();
    let mut m = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= m <= candidates@.len(),
            i < changes@.len(),
            keys.len() == firsts@.len(),
            forall|h: int|
                0 <= h < firsts@.len() ==> #[trigger] firsts@[h] < changes@.len()
                    && changes@[firsts@[h] as int].tenant is Some && keys[h] == key_of(
                    changes@[firsts@[h] as int],
                ),
            firsts@.len() == _tenants,
            forall|n: int| 0 <= n < candidates@.len() ==> #[trigger] candidates@[n] < firsts@.len(),
            forall|h: int|
                0 <= h < firsts@.len() && (#[trigger] keys[h]).1 == changes@[i as int].tenant->Some_0@
                    ==> candidates@.contains(h as usize),
            forall|n: int|
                0 <= n < m ==> !on(
                    changes@[i as int],
                    keys[(#[trigger] candidates@[n]) as int].0,
                    keys[candidates@[n] as int].1,
                ),
        decreases candidates@.len() - m,
    ))]
    while m < candidates.len() {
        let g = candidates[m];
        if same_tenant(&changes[i], &changes[firsts[g]]) {
            return Some(g);
        }
        m += 1;
    }
    proof! {
        assert forall|h: int| 0 <= h < firsts@.len() implies !on(changes@[i as int], (#[trigger] keys[h]).0, keys[h].1) by {
            if on(changes@[i as int], keys[h].0, keys[h].1) {
                assert(candidates@.contains(h as usize));
                let n = choose|n: int| 0 <= n < candidates@.len() && candidates@[n] == h as usize;
                assert(!on(changes@[i as int], keys[candidates@[n] as int].0, keys[candidates@[n] as int].1));
            }
        }
    }
    None
}

/// `named` with the tenant `h` of `firsts`, named `tenant`, noted: each
/// name to the tenants of `firsts[..h + 1]` that have it.
#[expect(
    clippy::ptr_arg,
    reason = "Verus specifies `String::clone`, which the key needs"
)]
#[expect(
    clippy::manual_unwrap_or_default,
    reason = "with `unwrap_or_default` the folder walk's proof went past its rlimit"
)]
#[verus_spec(
    with
        Ghost(keys): Ghost<Seq<(Seq<char>, Seq<char>)>>
    requires
        old(named).well_formed(),
        keys.len() == h + 1,
        keys[h as int].1 == tenant@,
        forall|t: Seq<char>, m: int|
            old(named)@.contains_key(t) && 0 <= m < old(named)@[t]@.len() ==> #[trigger] old(named)@[t]@[m] < h,
        forall|g: int|
            0 <= g < h ==> old(named)@.contains_key((#[trigger] keys[g]).1) && old(named)@[keys[g].1]@.contains(
                g as usize,
            ),
    ensures
        final(named).well_formed(),
        forall|t: Seq<char>, m: int|
            final(named)@.contains_key(t) && 0 <= m < final(named)@[t]@.len() ==> #[trigger] final(named)@[t]@[m] < h
                + 1,
        forall|g: int|
            0 <= g < h + 1 ==> final(named)@.contains_key((#[trigger] keys[g]).1) && final(named)@[keys[g].1]@.contains(
                g as usize,
            ),
)]
fn note_tenant(named: &mut StringHashMap<Vec<usize>>, tenant: &String, h: usize) {
    proof_decl! { let ghost before = named@; }
    let mut list = match named.insert(tenant.clone(), Vec::new()) {
        Some(list) => list,
        None => Vec::new(),
    };
    proof_decl! { let ghost old_list = list@; }
    list.push(h);
    named.insert(tenant.clone(), list);
    proof! {
        let t = tenant@;
        assert(named@ =~= before.insert(t, list));
        assert(before.contains_key(t) ==> old_list == before[t]@);
        assert(!before.contains_key(t) ==> old_list.len() == 0);
        assert(list@ == old_list.push(h));
        assert forall|t2: Seq<char>, m: int|
            named@.contains_key(t2) && 0 <= m < named@[t2]@.len() implies #[trigger] named@[t2]@[m] < h + 1 by {
            if t2 == t {
                if m < old_list.len() {
                    assert(named@[t2]@[m] == before[t]@[m]);
                }
            } else {
                assert(named@[t2] == before[t2]);
            }
        }
        assert forall|g: int| 0 <= g < h + 1 implies named@.contains_key((#[trigger] keys[g]).1)
            && named@[keys[g].1]@.contains(g as usize) by {
            if g == h {
                assert(list@[old_list.len() as int] == g as usize);
            } else {
                assert(before.contains_key(keys[g].1));
                assert(before[keys[g].1]@.contains(g as usize));
                if keys[g].1 == t {
                    let m = choose|m: int| 0 <= m < old_list.len() && old_list[m] == g as usize;
                    assert(list@[m] == g as usize);
                } else {
                    assert(named@[keys[g].1] == before[keys[g].1]);
                }
            }
        }
    };
}

/// The tenants `changes` changes more than `limit` rules on, in the order the
/// plan reaches them: the dry run counts every row of the plan, as the real run
/// does, which learns a rule fails only as it sends. A platform with no tenant
/// has none to name. `limit` 0 allows any number.
///
/// Proved (#2618): it names exactly the tenants with more than `limit`
/// changes, each once, with its count (`changes_on`); `limit` 0 names none.
#[expect(
    clippy::too_many_lines,
    reason = "the proof's invariants and steps are most of its lines"
)]
// The routing proofs beside it (#2937) give the solver more to read.
#[verus_verify(rlimit(30))]
#[verus_spec(r =>
    ensures
        limit == 0 ==> r@.len() == 0,
        forall|k: int|
            0 <= k < r@.len() ==> (#[trigger] r@[k]).changes == changes_on(
                changes@,
                r@[k].platform@,
                r@[k].tenant@,
            ) && r@[k].changes > limit,
        forall|j: int, k: int|
            0 <= j < k < r@.len() ==> bulk_key(#[trigger] r@[j]) != bulk_key(#[trigger] r@[k]),
        limit > 0 ==> forall|i: int|
            0 <= i < changes@.len() && (#[trigger] changes@[i]).tenant is Some && changes_on(
                changes@,
                changes@[i].platform@,
                changes@[i].tenant->Some_0@,
            ) > limit ==> exists|k: int|
                0 <= k < r@.len() && bulk_key(#[trigger] r@[k]) == key_of(changes@[i]),
)]
pub fn bulk(changes: &[Change], limit: usize) -> Vec<Bulk> {
    let mut over: Vec<Bulk> = Vec::new();
    if limit == 0 {
        return over;
    }
    // The first change on each tenant, in order, and the changes on it so far.
    let mut firsts: Vec<usize> = Vec::new();
    let mut counts: Vec<usize> = Vec::new();
    proof_decl! { let ghost mut keys: Seq<(Seq<char>, Seq<char>)> = Seq::empty(); }
    // Each tenant's name, to the tenants of `firsts` that have it (one per
    // platform with a tenant of that name): a change is compared with
    // those only, not with every tenant.
    let mut named: StringHashMap<Vec<usize>> = StringHashMap::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= changes@.len(),
            firsts@.len() == counts@.len(),
            keys.len() == firsts@.len(),
            forall|h: int|
                0 <= h < firsts@.len() ==> #[trigger] firsts@[h] < changes@.len()
                    && changes@[firsts@[h] as int].tenant is Some && keys[h] == key_of(
                    changes@[firsts@[h] as int],
                ),
            forall|g: int, h: int| 0 <= g < h < keys.len() ==> #[trigger] keys[g] != #[trigger] keys[h],
            forall|h: int|
                0 <= h < counts@.len() ==> #[trigger] counts@[h] == changes_on(
                    changes@.take(i as int),
                    keys[h].0,
                    keys[h].1,
                ),
            forall|j: int|
                0 <= j < i && (#[trigger] changes@[j]).tenant is Some ==> exists|h: int|
                    0 <= h < keys.len() && #[trigger] keys[h] == key_of(changes@[j]),
            named.well_formed(),
            forall|t: Seq<char>, m: int|
                named@.contains_key(t) && 0 <= m < named@[t]@.len() ==> #[trigger] named@[t]@[m] < firsts@.len(),
            forall|h: int|
                0 <= h < firsts@.len() ==> named@.contains_key((#[trigger] keys[h]).1) && named@[keys[h].1]@.contains(
                    h as usize,
                ),
        decreases changes@.len() - i,
    ))]
    while i < changes.len() {
        proof_decl! { let ghost old_counts = counts@; }
        proof_decl! { let ghost old_keys = keys; }
        if let Some(tenant) = &changes[i].tenant {
            let found = {
                let none: Vec<usize> = Vec::new();
                let candidates = match named.get(tenant.as_str()) {
                    Some(candidates) => candidates,
                    None => &none,
                };
                proof! {
                    assert forall|h: int|
                        0 <= h < firsts@.len() && (#[trigger] keys[h]).1 == changes@[i as int].tenant->Some_0@
                            implies candidates@.contains(h as usize) by {
                        assert(named@.contains_key(keys[h].1));
                    }
                    assert forall|m: int| 0 <= m < candidates@.len() implies #[trigger] candidates@[m] < firsts@.len() by {
                        assert(named@.contains_key(tenant@));
                    }
                }
                proof_with! { Ghost(keys) }
                find_tenant(changes, firsts.as_slice(), candidates.as_slice(), i)
            };
            match found {
                Some(g) => {
                    proof! {
                        lemma_changes_on(changes@.take(i as int), keys[g as int].0, keys[g as int].1);
                    }
                    counts.set(g, counts[g] + 1);
                }
                None => {
                    proof! {
                        let key = key_of(changes@[i as int]);
                        lemma_changes_on(changes@.take(i as int), key.0, key.1);
                        if changes_on(changes@.take(i as int), key.0, key.1) > 0 {
                            let j = choose|j: int|
                                0 <= j < i && on(#[trigger] changes@.take(i as int)[j], key.0, key.1);
                            assert(changes@.take(i as int)[j] == changes@[j]);
                            let h = choose|h: int| 0 <= h < keys.len() && #[trigger] keys[h] == key_of(changes@[j]);
                            assert(on(changes@[i as int], keys[h].0, keys[h].1));
                        }
                    }
                    let h = firsts.len();
                    firsts.push(i);
                    counts.push(1);
                    proof! {
                        keys = keys.push(key_of(changes@[i as int]));
                    };
                    proof_with! { Ghost(keys) }
                    note_tenant(&mut named, tenant, h);
                }
            }
        }
        proof! {
            assert forall|h: int|
                0 <= h < counts@.len() implies #[trigger] counts@[h] == changes_on(
                changes@.take(i + 1),
                keys[h].0,
                keys[h].1,
            ) by {
                lemma_changes_on_step(changes@, i as int, keys[h].0, keys[h].1);
                if h < old_counts.len() {
                    assert(keys[h] == old_keys[h]);
                }
            }
            assert forall|j: int|
                0 <= j < i + 1 && (#[trigger] changes@[j]).tenant is Some implies exists|h: int|
                0 <= h < keys.len() && #[trigger] keys[h] == key_of(changes@[j]) by {
                if j < i {
                    let h = choose|h: int| 0 <= h < old_keys.len() && #[trigger] old_keys[h] == key_of(changes@[j]);
                    assert(keys[h] == old_keys[h]);
                } else if keys.len() == old_keys.len() + 1 {
                    assert(keys[old_keys.len() as int] == key_of(changes@[j]));
                } else {
                    let g = choose|g: int| 0 <= g < keys.len() && on(changes@[i as int], #[trigger] keys[g].0, keys[g].1);
                    assert(keys[g] == key_of(changes@[j]));
                }
            }
        }
        i += 1;
    }
    proof! { assert(changes@.take(changes@.len() as int) == changes@); }
    proof_decl! { let ghost mut picked: Seq<int> = Seq::empty(); }
    let mut g = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < limit,
            0 <= g <= firsts@.len(),
            firsts@.len() == counts@.len(),
            keys.len() == firsts@.len(),
            forall|h: int|
                0 <= h < firsts@.len() ==> #[trigger] firsts@[h] < changes@.len()
                    && changes@[firsts@[h] as int].tenant is Some && keys[h] == key_of(
                    changes@[firsts@[h] as int],
                ),
            forall|f: int, h: int| 0 <= f < h < keys.len() ==> #[trigger] keys[f] != #[trigger] keys[h],
            forall|h: int|
                0 <= h < counts@.len() ==> #[trigger] counts@[h] == changes_on(
                    changes@,
                    keys[h].0,
                    keys[h].1,
                ),
            // `over` is the tenants of `firsts[..g]` over the limit, in order.
            picked.len() == over@.len(),
            forall|k: int|
                0 <= k < over@.len() ==> 0 <= #[trigger] picked[k] < g && bulk_key(over@[k])
                    == keys[picked[k]] && over@[k].changes == counts@[picked[k]]
                    && over@[k].changes > limit,
            forall|j: int, k: int| 0 <= j < k < over@.len() ==> #[trigger] picked[j] < #[trigger] picked[k],
            forall|h: int|
                0 <= h < g && #[trigger] counts@[h] > limit ==> exists|k: int|
                    0 <= k < over@.len() && #[trigger] picked[k] == h,
        decreases firsts@.len() - g,
    ))]
    while g < firsts.len() {
        if counts[g] > limit {
            let first = &changes[firsts[g]];
            let tenant = match &first.tenant {
                Some(tenant) => tenant.clone(),
                None => String::new(),
            };
            proof_decl! { let ghost old_picked = picked; }
            over.push(Bulk {
                platform: first.platform.clone(),
                tenant,
                changes: counts[g],
            });
            proof! {
                picked = picked.push(g as int);
                assert forall|h: int|
                    0 <= h < g + 1 && #[trigger] counts@[h] > limit implies exists|k: int|
                    0 <= k < over@.len() && #[trigger] picked[k] == h by {
                    if h < g {
                        let k = choose|k: int| 0 <= k < old_picked.len() && #[trigger] old_picked[k] == h;
                        assert(picked[k] == old_picked[k]);
                    } else {
                        assert(picked[old_picked.len() as int] == h);
                    }
                }
            };
        }
        g += 1;
    }
    proof! {
        assert forall|i: int|
            0 <= i < changes@.len() && (#[trigger] changes@[i]).tenant is Some && changes_on(
                changes@,
                changes@[i].platform@,
                changes@[i].tenant->Some_0@,
            ) > limit implies exists|k: int|
            0 <= k < over@.len() && bulk_key(#[trigger] over@[k]) == key_of(changes@[i]) by {
            let h = choose|h: int| 0 <= h < keys.len() && #[trigger] keys[h] == key_of(changes@[i]);
            assert(counts@[h] > limit);
            let k = choose|k: int| 0 <= k < over@.len() && #[trigger] picked[k] == h;
            assert(bulk_key(over@[k]) == key_of(changes@[i]));
        }
        assert forall|j: int, k: int|
            0 <= j < k < over@.len() implies bulk_key(#[trigger] over@[j]) != bulk_key(#[trigger] over@[k]) by {
            assert(picked[j] < picked[k]);
            assert(keys[picked[j]] != keys[picked[k]]);
        }
        assert forall|k: int|
            0 <= k < over@.len() implies (#[trigger] over@[k]).changes == changes_on(
            changes@,
            over@[k].platform@,
            over@[k].tenant@,
        ) && over@[k].changes > limit by {
            let h = picked[k];
            assert(counts@[h] == changes_on(changes@, keys[h].0, keys[h].1));
            assert(bulk_key(over@[k]) == keys[h]);
        }
    }
    over
}

/// The files under `parts` (each a list of names, appended to `found`): the
/// `.yaml` and `.yml` files of each folder down to `MAX_DEPTH` names, links
/// not followed.
///
/// Proved (#2653): what it lists and finds is `walked_from` the start: each
/// folder listed once and each file found once (an entry whose name an
/// earlier entry of the same listing has is skipped), a folder entered only
/// as a `Folder` entry of a folder listed (never a `Link`) and never deeper
/// than `MAX_DEPTH` names; each listing is what `folders` list there (one
/// that cannot be listed has no entries); and nothing is left out
/// (`complete_from`): of each listing's entries, the first of each name,
/// every `Folder` within `MAX_DEPTH` names is listed and every `Yaml` file
/// found. It ends (`decreases` the depth left).
///
/// The work bound (#2653): the folders it lists, in order, are the folders
/// of the walk (`log`, a ghost record of each `Folders::list`), which has
/// no duplicates: each folder is listed at most once.
#[expect(
    clippy::too_many_lines,
    reason = "the proof's steps are most of its lines"
)]
// The routing proofs in this module (#2937) give the solver more to read:
// at the default rlimit this walk's proof runs out (seen on #3119).
#[verus_verify(rlimit(20))]
#[verus_spec(walked =>
    with
        Tracked(log): Tracked<&mut Seq<Seq<Seq<char>>>>
    requires
        old(parts)@.len() <= MAX_DEPTH,
    ensures
        *final(log) == *old(log) + walked@.0,
        final(parts)@ == old(parts)@,
        final(found)@.len() >= old(found)@.len(),
        final(found)@.subrange(0, old(found)@.len() as int) == old(found)@,
        walked_from(
            path(old(parts)@),
            walked@.0,
            walked@.1,
            paths(final(found)@.subrange(old(found)@.len() as int, final(found)@.len() as int)),
        ),
        walked@.1 == listings_of(folders, walked@.0),
        walked@.0.len() > 0 && walked@.0[0] == path(old(parts)@),
        complete_from(
            walked@.0,
            walked@.1,
            paths(final(found)@.subrange(old(found)@.len() as int, final(found)@.len() as int)),
            0,
        ),
    decreases MAX_DEPTH - old(parts)@.len(),
)]
pub fn walk_folders_logged<F: Folders>(
    folders: &F,
    parts: &mut Vec<String>,
    found: &mut Vec<Vec<String>>,
) -> Ghost<FolderWalk> {
    proof_decl! { let ghost start = path(parts@); }
    proof_decl! { let ghost base = found@.len() as int; }
    proof_decl! { let ghost first = found@; }
    let Some(entries) = verus_exec_expr!(folders.list(parts.as_slice(), Tracked(&mut *log))) else {
        proof_decl! { let ghost listed: Seq<Seq<Seq<char>>> = seq![start]; }
        proof_decl! { let ghost listings: Seq<Seq<Listed>> = seq![Seq::empty()]; }
        proof! {
            assert(paths(found@.subrange(base, found@.len() as int)) =~= Seq::<
                Seq<Seq<char>>,
            >::empty());
            assert(found@.subrange(0, base) =~= found@);
            assert(start.subrange(0, start.len() as int) =~= start);
            assert(listed.no_duplicates());
            assert(listings =~= listings_of(folders, listed));
            assert(*log =~= *old(log) + listed);
        }
        return verus_exec_expr!(Ghost((listed, listings)));
    };
    proof_decl! { let ghost mut listed: Seq<Seq<Seq<char>>> = seq![start]; }
    proof_decl! { let ghost mut listings: Seq<Seq<Listed>> = seq![entries@]; }
    let mut names = StringHashSet::new();
    let mut k = 0;
    proof! {
        assert(found@.subrange(0, base) =~= found@);
        assert(paths(found@.subrange(base, found@.len() as int)) =~= Seq::<
            Seq<Seq<char>>,
        >::empty());
        assert(start.subrange(0, start.len() as int) =~= start);
        assert(listed.no_duplicates());
        assert(listings =~= listings_of(folders, listed));
        assert(*log =~= *old(log) + listed);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= entries@.len(),
            path(parts@) == start,
            parts@ == old(parts)@,
            parts@.len() <= MAX_DEPTH,
            found@.len() >= base,
            base == first.len(),
            found@.subrange(0, base) == first,
            first == old(found)@,
            names.well_formed(),
            listed.len() > 0,
            listed[0] == start,
            listings[0] == entries@,
            walked_from(start, listed, listings, paths(found@.subrange(base, found@.len() as int))),
            forall|i: int|
                #![trigger listed[i]]
                1 <= i < listed.len() ==> listed[i].len() > start.len() && names@.contains(
                    listed[i][start.len() as int],
                ),
            forall|i: int|
                #![trigger found@[i]]
                base <= i < found@.len() ==> path(found@[i]@).len() > start.len()
                    && names@.contains(path(found@[i]@)[start.len() as int]),
            listings == listings_of(folders, listed),
            *log == *old(log) + listed,
            forall|t: Seq<char>| #[trigger]
                names@.contains(t) <==> exists|j: int|
                    0 <= j < k && (#[trigger] entries@[j]).name@ == t,
            complete_from(listed, listings, paths(found@.subrange(base, found@.len() as int)), 1),
            forall|j: int|
                0 <= j < k && first_named(entries@, j) ==> #[trigger] entry_walked(
                    listed,
                    listings,
                    paths(found@.subrange(base, found@.len() as int)),
                    0,
                    j,
                ),
        decreases entries@.len() - k,
    ))]
    while k < entries.len() {
        let entry = &entries[k];
        proof_decl! { let ghost old_names = names@; }
        proof_decl! { let ghost old_found = found@; }
        proof_decl! { let ghost old_listed = listed; }
        proof_decl! { let ghost old_listings = listings; }
        proof_decl! { let ghost name = entry.name@; }
        if names.contains(entry.name.as_str()) {
            proof! {
                assert forall|i: int|
                    #![trigger listed[i]]
                    1 <= i < listed.len() implies listed[i].len() > start.len() && names@.contains(
                    listed[i][start.len() as int],
                ) by {
                    assert(old_names.contains(listed[i][start.len() as int]));
                }
                assert forall|i: int| #![trigger found@[i]] base <= i < found@.len() implies path(
                    found@[i]@,
                ).len() > start.len() && names@.contains(path(found@[i]@)[start.len() as int]) by {
                    assert(old_names.contains(path(found@[i]@)[start.len() as int]));
                }
                assert(entries@[k as int].name@ == name);
                assert(!first_named(entries@, k as int)) by {
                    let j = choose|j: int| 0 <= j < k && (#[trigger] entries@[j]).name@ == name;
                    assert(entries@[j].name@ == entries@[k as int].name@);
                }
                assert forall|t: Seq<char>| #[trigger]
                    names@.contains(t) <==> exists|j: int|
                        0 <= j < k + 1 && (#[trigger] entries@[j]).name@ == t by {
                    if exists|j: int| 0 <= j < k + 1 && (#[trigger] entries@[j]).name@ == t {
                        let j = choose|j: int|
                            0 <= j < k + 1 && (#[trigger] entries@[j]).name@ == t;
                        if j == k {
                            assert(t == name);
                        }
                    }
                    if names@.contains(t) {
                        let j = choose|j: int| 0 <= j < k && (#[trigger] entries@[j]).name@ == t;
                        assert(0 <= j < k + 1);
                    }
                }
            }
        } else {
            names.insert(entry.name.clone());
            proof! {
                assert(entries@[k as int].name@ == name);
                assert(first_named(entries@, k as int)) by {
                    assert forall|j: int| 0 <= j < k implies (#[trigger] entries@[j]).name@
                        != entries@[k as int].name@ by {
                        if entries@[j].name@ == name {
                            assert(old_names.contains(name));
                        }
                    }
                }
                assert forall|t: Seq<char>| #[trigger]
                    names@.contains(t) <==> exists|j: int|
                        0 <= j < k + 1 && (#[trigger] entries@[j]).name@ == t by {
                    if exists|j: int| 0 <= j < k + 1 && (#[trigger] entries@[j]).name@ == t {
                        let j = choose|j: int|
                            0 <= j < k + 1 && (#[trigger] entries@[j]).name@ == t;
                        if j < k {
                            assert(old_names.contains(t));
                        }
                    }
                    if names@.contains(t) && t != name {
                        assert(old_names.contains(t));
                        let j = choose|j: int| 0 <= j < k && (#[trigger] entries@[j]).name@ == t;
                        assert(0 <= j < k + 1);
                    }
                    if t == name {
                        assert(entries@[k as int].name@ == t);
                    }
                }
            }
            if matches!(entry.kind, Kind::Folder) && parts.len() < MAX_DEPTH {
                proof_decl! { let ghost old_parts = parts@; }
                parts.push(entry.name.clone());
                proof! {
                    lemma_path_push(old_parts, entry.name);
                }
                proof_decl! { let ghost before_log = *log; }
                proof_with! { Tracked(&mut *log) }
                let _child = walk_folders_logged(folders, parts, found);
                parts.pop();
                proof! {
                    assert(parts@ =~= old_parts);
                    let child_start = start.push(name);
                    let sub = _child@.0;
                    let sub_listings = _child@.1;
                    let files = paths(found@.subrange(base, found@.len() as int));
                    let old_files = paths(old_found.subrange(base, old_found.len() as int));
                    let new_files = paths(
                        found@.subrange(old_found.len() as int, found@.len() as int),
                    );
                    assert(found@.subrange(base, found@.len() as int) =~= old_found.subrange(
                        base,
                        old_found.len() as int,
                    ) + found@.subrange(old_found.len() as int, found@.len() as int));
                    assert(files =~= old_files + new_files);
                    assert(found@.subrange(0, base) =~= found@.subrange(
                        0,
                        old_found.len() as int,
                    ).subrange(0, base));
                    assert forall|i: int| 0 <= i < old_found.len() implies #[trigger] found@[i]
                        == old_found[i] by {
                        assert(found@[i] == found@.subrange(0, old_found.len() as int)[i]);
                    }
                    listed = old_listed + sub;
                    listings = old_listings + sub_listings;
                    assert(listings[0] == entries@);
                    assert(listed[0] == start);
                    assert(lists(entries@, name, Kind::Folder)) by {
                        assert(entries@[k as int].name@ == name);
                    }
                    assert(child_start.drop_last() =~= start);
                    // Each listed once.
                    assert forall|i: int, j: int|
                        0 <= i < listed.len() && 0 <= j < listed.len() && i != j implies listed[i]
                        != listed[j] by {
                        if i < old_listed.len() && j < old_listed.len() {
                            assert(listed[i] == old_listed[i] && listed[j] == old_listed[j]);
                        } else if i >= old_listed.len() && j >= old_listed.len() {
                            assert(listed[i] == sub[i - old_listed.len()]);
                            assert(listed[j] == sub[j - old_listed.len()]);
                        } else {
                            let a = if i < old_listed.len() {
                                i
                            } else {
                                j
                            };
                            let b = if i < old_listed.len() {
                                j
                            } else {
                                i
                            };
                            assert(listed[b] == sub[b - old_listed.len()]);
                            lemma_through(start, name, sub[b - old_listed.len()]);
                            assert(listed[a] == old_listed[a]);
                            if a > 0 {
                                assert(old_names.contains(old_listed[a][start.len() as int]));
                            }
                        }
                    }
                    // Each file once.
                    assert forall|i: int, j: int|
                        0 <= i < files.len() && 0 <= j < files.len() && i != j implies files[i]
                        != files[j] by {
                        if i < old_files.len() && j < old_files.len() {
                            assert(files[i] == old_files[i] && files[j] == old_files[j]);
                        } else if i >= old_files.len() && j >= old_files.len() {
                            assert(files[i] == new_files[i - old_files.len()]);
                            assert(files[j] == new_files[j - old_files.len()]);
                        } else {
                            let a = if i < old_files.len() {
                                i
                            } else {
                                j
                            };
                            let b = if i < old_files.len() {
                                j
                            } else {
                                i
                            };
                            assert(files[b] == new_files[b - old_files.len()]);
                            lemma_through(start, name, new_files[b - old_files.len()]);
                            assert(files[a] == old_files[a]);
                            assert(old_files[a] == path(old_found[base + a]@));
                            assert(old_names.contains(
                                path(old_found[base + a]@)[start.len() as int],
                            ));
                        }
                    }
                    assert forall|i: int| 0 <= i < listed.len() implies under(
                        start,
                        #[trigger] listed[i],
                    ) && listed[i].len() <= MAX_DEPTH by {
                        if i >= old_listed.len() {
                            assert(listed[i] == sub[i - old_listed.len()]);
                            lemma_through(start, name, sub[i - old_listed.len()]);
                        } else {
                            assert(listed[i] == old_listed[i]);
                        }
                    }
                    assert forall|i: int|
                        0 <= i < listed.len() && #[trigger] listed[i]
                            != start implies listed[i].len() > start.len() && from_listing(
                        listed,
                        listings,
                        listed[i],
                        Kind::Folder,
                    ) by {
                        let q = listed[i];
                        if i >= old_listed.len() {
                            assert(q == sub[i - old_listed.len()]);
                            lemma_through(start, name, q);
                            if q == child_start {
                                assert(listed[0] == q.drop_last());
                            } else {
                                lemma_from_listing(
                                    old_listed,
                                    old_listings,
                                    sub,
                                    sub_listings,
                                    q,
                                    Kind::Folder,
                                );
                            }
                        } else {
                            assert(q == old_listed[i]);
                            lemma_from_listing(
                                old_listed,
                                old_listings,
                                sub,
                                sub_listings,
                                q,
                                Kind::Folder,
                            );
                        }
                    }
                    assert forall|i: int| 0 <= i < files.len() implies under(
                        start,
                        #[trigger] files[i],
                    ) && files[i].len() > start.len() && from_listing(
                        listed,
                        listings,
                        files[i],
                        Kind::Yaml,
                    ) by {
                        if i >= old_files.len() {
                            assert(files[i] == new_files[i - old_files.len()]);
                            lemma_through(start, name, files[i]);
                            lemma_from_listing(
                                old_listed,
                                old_listings,
                                sub,
                                sub_listings,
                                files[i],
                                Kind::Yaml,
                            );
                        } else {
                            assert(files[i] == old_files[i]);
                            lemma_from_listing(
                                old_listed,
                                old_listings,
                                sub,
                                sub_listings,
                                files[i],
                                Kind::Yaml,
                            );
                        }
                    }
                    assert forall|i: int|
                        #![trigger listed[i]]
                        1 <= i < listed.len() implies listed[i].len() > start.len()
                        && names@.contains(listed[i][start.len() as int]) by {
                        if i >= old_listed.len() {
                            assert(listed[i] == sub[i - old_listed.len()]);
                            lemma_through(start, name, listed[i]);
                        } else {
                            assert(listed[i] == old_listed[i]);
                            assert(old_names.contains(old_listed[i][start.len() as int]));
                        }
                    }
                    assert forall|i: int|
                        #![trigger found@[i]]
                        base <= i < found@.len() implies path(found@[i]@).len() > start.len()
                        && names@.contains(path(found@[i]@)[start.len() as int]) by {
                        if i >= old_found.len() {
                            let n = i - old_found.len();
                            assert(new_files[n] == path(found@[i]@));
                            lemma_through(start, name, path(found@[i]@));
                        } else {
                            assert(found@[i] == old_found[i]);
                            assert(old_names.contains(path(old_found[i]@)[start.len() as int]));
                        }
                    }
                    // Each folder listed is in the log.
                    assert(*log =~= *old(log) + listed);
                    // What `folders` list, and nothing left out.
                    assert(listings_of(folders, listed) =~= listings_of(folders, old_listed)
                        + listings_of(folders, sub));
                    assert forall|i: int, j: int|
                        1 <= i < listed.len() && 0 <= j < listings[i].len() && first_named(
                            listings[i],
                            j,
                        ) implies #[trigger] entry_walked(listed, listings, files, i, j) by {
                        if i < old_listed.len() {
                            assert(listings[i] == old_listings[i]);
                            assert(entry_walked(old_listed, old_listings, old_files, i, j));
                            lemma_walked_extend(
                                old_listed,
                                old_listings,
                                old_files,
                                sub,
                                sub_listings,
                                new_files,
                                i,
                                j,
                            );
                        } else {
                            let n = i - old_listed.len();
                            assert(listings[i] == sub_listings[n]);
                            assert(entry_walked(sub, sub_listings, new_files, n, j));
                            lemma_walked_shift(
                                old_listed,
                                old_listings,
                                old_files,
                                sub,
                                sub_listings,
                                new_files,
                                n,
                                j,
                            );
                        }
                    }
                    assert forall|j: int|
                        0 <= j < k + 1 && first_named(entries@, j) implies #[trigger] entry_walked(
                        listed,
                        listings,
                        files,
                        0,
                        j,
                    ) by {
                        if j < k {
                            assert(entry_walked(old_listed, old_listings, old_files, 0, j));
                            lemma_walked_extend(
                                old_listed,
                                old_listings,
                                old_files,
                                sub,
                                sub_listings,
                                new_files,
                                0,
                                j,
                            );
                        } else {
                            assert(listed[old_listed.len() as int] == sub[0]);
                            assert(sub[0] == child_start);
                            assert(listed.contains(child_start));
                            assert(listings[0][j].name@ == name);
                        }
                    }
                }
            } else if matches!(entry.kind, Kind::Yaml) {
                let all = joined(parts, &entry.name);
                found.push(all);
                proof! {
                    lemma_path_push(parts@, entry.name);
                    let q = start.push(name);
                    let files = paths(found@.subrange(base, found@.len() as int));
                    let old_files = paths(old_found.subrange(base, old_found.len() as int));
                    assert(found@.subrange(base, found@.len() as int) =~= old_found.subrange(
                        base,
                        old_found.len() as int,
                    ).push(all));
                    assert(files =~= old_files.push(q));
                    assert(found@.subrange(0, base) =~= old_found.subrange(0, base));
                    assert(q.subrange(0, start.len() as int) =~= start);
                    assert(q.drop_last() =~= start);
                    assert(through(start, q, name));
                    assert(lists(entries@, name, Kind::Yaml)) by {
                        assert(entries@[k as int].name@ == name);
                    }
                    assert(from_listing(listed, listings, q, Kind::Yaml)) by {
                        assert(listed[0] == q.drop_last());
                    }
                    assert forall|i: int, j: int|
                        0 <= i < files.len() && 0 <= j < files.len() && i != j implies files[i]
                        != files[j] by {
                        if i < old_files.len() && j < old_files.len() {
                            assert(files[i] == old_files[i] && files[j] == old_files[j]);
                        } else {
                            let a = if i < old_files.len() {
                                i
                            } else {
                                j
                            };
                            assert(files[a] == old_files[a]);
                            assert(old_files[a] == path(old_found[base + a]@));
                            assert(old_names.contains(
                                path(old_found[base + a]@)[start.len() as int],
                            ));
                        }
                    }
                    assert forall|i: int| 0 <= i < files.len() implies under(
                        start,
                        #[trigger] files[i],
                    ) && files[i].len() > start.len() && from_listing(
                        listed,
                        listings,
                        files[i],
                        Kind::Yaml,
                    ) by {
                        if i < old_files.len() {
                            assert(files[i] == old_files[i]);
                        }
                    }
                    assert forall|i: int|
                        #![trigger listed[i]]
                        1 <= i < listed.len() implies listed[i].len() > start.len()
                        && names@.contains(listed[i][start.len() as int]) by {
                        assert(old_names.contains(listed[i][start.len() as int]));
                    }
                    assert forall|i: int|
                        #![trigger found@[i]]
                        base <= i < found@.len() implies path(found@[i]@).len() > start.len()
                        && names@.contains(path(found@[i]@)[start.len() as int]) by {
                        if i < old_found.len() {
                            assert(found@[i] == old_found[i]);
                            assert(old_names.contains(path(old_found[i]@)[start.len() as int]));
                        } else {
                            assert(found@[i] == all);
                        }
                    }
                    // Nothing left out: the file is found.
                    assert(old_files + seq![q] =~= files);
                    assert forall|i: int, j: int|
                        1 <= i < listed.len() && 0 <= j < listings[i].len() && first_named(
                            listings[i],
                            j,
                        ) implies #[trigger] entry_walked(listed, listings, files, i, j) by {
                        assert(entry_walked(listed, listings, old_files, i, j));
                        lemma_contains_concat(
                            old_files,
                            seq![q],
                            listed[i].push(listings[i][j].name@),
                        );
                    }
                    assert forall|j: int|
                        0 <= j < k + 1 && first_named(entries@, j) implies #[trigger] entry_walked(
                        listed,
                        listings,
                        files,
                        0,
                        j,
                    ) by {
                        if j < k {
                            assert(entry_walked(listed, listings, old_files, 0, j));
                            lemma_contains_concat(
                                old_files,
                                seq![q],
                                listed[0].push(listings[0][j].name@),
                            );
                        } else {
                            assert(files[old_files.len() as int] == q);
                            assert(listings[0][j].name@ == name);
                        }
                    }
                }
            } else {
                proof! {
                    assert forall|i: int|
                        #![trigger listed[i]]
                        1 <= i < listed.len() implies listed[i].len() > start.len()
                        && names@.contains(listed[i][start.len() as int]) by {
                        assert(old_names.contains(listed[i][start.len() as int]));
                    }
                    assert forall|i: int|
                        #![trigger found@[i]]
                        base <= i < found@.len() implies path(found@[i]@).len() > start.len()
                        && names@.contains(path(found@[i]@)[start.len() as int]) by {
                        assert(old_names.contains(path(found@[i]@)[start.len() as int]));
                    }
                    // A link, another file or a folder past `MAX_DEPTH`: none walked.
                    assert(start.len() == parts@.len());
                    assert(listings[0][k as int] == entries@[k as int]);
                    assert(entry_walked(
                        listed,
                        listings,
                        paths(found@.subrange(base, found@.len() as int)),
                        0,
                        k as int,
                    ));
                }
            }
        }
        k += 1;
    }
    proof! {
        let files = paths(found@.subrange(base, found@.len() as int));
        assert forall|i: int, j: int|
            0 <= i < listed.len() && 0 <= j < listings[i].len() && first_named(
                listings[i],
                j,
            ) implies #[trigger] entry_walked(listed, listings, files, i, j) by {
            if i == 0 {
                assert(listings[0] == entries@);
            }
        }
    }
    verus_exec_expr!(Ghost((listed, listings)))
}

/// The files under `parts` (`walk_folders_logged`, its log of the folders
/// listed dropped).
#[verus_spec(walked =>
    requires
        old(parts)@.len() <= MAX_DEPTH,
    ensures
        final(parts)@ == old(parts)@,
        final(found)@.len() >= old(found)@.len(),
        final(found)@.subrange(0, old(found)@.len() as int) == old(found)@,
        walked_from(
            path(old(parts)@),
            walked@.0,
            walked@.1,
            paths(final(found)@.subrange(old(found)@.len() as int, final(found)@.len() as int)),
        ),
        walked@.1 == listings_of(folders, walked@.0),
        walked@.0.len() > 0 && walked@.0[0] == path(old(parts)@),
        complete_from(
            walked@.0,
            walked@.1,
            paths(final(found)@.subrange(old(found)@.len() as int, final(found)@.len() as int)),
            0,
        ),
)]
pub fn walk_folders<F: Folders>(
    folders: &F,
    parts: &mut Vec<String>,
    found: &mut Vec<Vec<String>>,
) -> Ghost<FolderWalk> {
    proof_decl! { let tracked mut log: Seq<Seq<Seq<char>>> = Seq::tracked_empty(); }
    proof_with! { Tracked(&mut log) }
    walk_folders_logged(folders, parts, found)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// What `Disk::list` lists at `path`: not modelled.
uninterp spec fn disk_listing(disk: &Disk<'_>, path: Seq<Seq<char>>) -> Option<Seq<Listed>>;

impl Folders for Disk<'_> {
    closed spec fn listing(&self, path: Seq<Seq<char>>) -> Option<Seq<Listed>> {
        disk_listing(self, path)
    }

    /// Trusted: a function of the path (nothing changes the folders during
    /// a walk; a folder changed meanwhile is read as it is then).
    #[verifier::external_body]
    fn list(&self, parts: &[String], Tracked(log): Tracked<&mut Seq<Seq<Seq<char>>>>) -> (r: Option<
        Vec<Listed>,
    >) {
        self.entries(parts)
    }
}

// `Folders` and its impls stay here: Verus refuses `with` on trait methods.
/// The folders a walk lists, by their path of names below the start.
pub trait Folders {
    /// The entries of the folder at `path`, `None` when it cannot be
    /// listed: a function of the path.
    spec fn listing(&self, path: Seq<Seq<char>>) -> Option<Seq<Listed>>;

    /// The entries of the folder at `parts` (`listing`); `None` when it
    /// cannot be listed. `log` (ghost, erased from builds) records the
    /// folder listed.
    fn list(&self, parts: &[String], Tracked(log): Tracked<&mut Seq<Seq<Seq<char>>>>) -> (r: Option<
        Vec<Listed>,
    >)
        ensures
            listed_as(r, self.listing(path(parts@))),
            *final(log) == old(log).push(path(parts@)),
    ;
}

/// Whether `r` is `listing`, its entries as a `Vec`.
pub open spec fn listed_as(r: Option<Vec<Listed>>, listing: Option<Seq<Listed>>) -> bool {
    match r {
        Some(entries) => listing == Some(entries@),
        None => listing is None,
    }
}

/// The entries a walk reads of a listing: none when it cannot be listed.
pub open spec fn entries_of(listing: Option<Seq<Listed>>) -> Seq<Listed> {
    match listing {
        Some(entries) => entries,
        None => Seq::empty(),
    }
}

/// What `folders` list of each of `listed`, in order (`entries_of`).
pub open spec fn listings_of<F: Folders>(folders: &F, listed: Seq<Seq<Seq<char>>>) -> Seq<
    Seq<Listed>,
> {
    listed.map_values(|q: Seq<Seq<char>>| entries_of(folders.listing(q)))
}

/// Whether entry `k` of `listing` is the first of its name there.
pub open spec fn first_named(listing: Seq<Listed>, k: int) -> bool {
    forall|j: int| 0 <= j < k ==> (#[trigger] listing[j]).name@ != listing[k].name@
}

/// Whether entry `k` of the listing of `listed[i]` is walked: as a
/// `Folder` within `MAX_DEPTH` names, listed; as a `Yaml` file, found.
pub open spec fn entry_walked(
    listed: Seq<Seq<Seq<char>>>,
    listings: Seq<Seq<Listed>>,
    files: Seq<Seq<Seq<char>>>,
    i: int,
    k: int,
) -> bool {
    let q = listed[i].push(listings[i][k].name@);
    &&& (listings[i][k].kind == Kind::Folder && listed[i].len() < MAX_DEPTH) ==> listed.contains(q)
    &&& listings[i][k].kind == Kind::Yaml ==> files.contains(q)
}

/// Whether the walk left nothing out from `lo` on: of each listed folder's
/// entries, each one the first of its name, a `Folder` within `MAX_DEPTH`
/// is listed and a `Yaml` file found (`entry_walked`).
pub open spec fn complete_from(
    listed: Seq<Seq<Seq<char>>>,
    listings: Seq<Seq<Listed>>,
    files: Seq<Seq<Seq<char>>>,
    lo: int,
) -> bool {
    forall|i: int, k: int|
        lo <= i < listed.len() && 0 <= k < listings[i].len() && first_named(listings[i], k)
            ==> #[trigger] entry_walked(listed, listings, files, i, k)
}

/// The folders a walk listed, as paths of names, and each one's listing.
pub type FolderWalk = (Seq<Seq<Seq<char>>>, Seq<Seq<Listed>>);

/// The path of names `parts` spells.
pub open spec fn path(parts: Seq<String>) -> Seq<Seq<char>> {
    parts.map_values(|name: String| name@)
}

/// The paths of `found`, each a list of names.
pub open spec fn paths(found: Seq<Vec<String>>) -> Seq<Seq<Seq<char>>> {
    found.map_values(|parts: Vec<String>| path(parts@))
}

/// Whether the path `q` is `start` or below it.
pub open spec fn under(start: Seq<Seq<char>>, q: Seq<Seq<char>>) -> bool {
    start.len() <= q.len() && q.subrange(0, start.len() as int) == start
}

/// Whether `listing` has an entry `name` of kind `kind`.
pub open spec fn lists(listing: Seq<Listed>, name: Seq<char>, kind: Kind) -> bool {
    exists|k: int|
        0 <= k < listing.len() && (#[trigger] listing[k]).name@ == name && listing[k].kind == kind
}

/// Whether `q` is an entry of kind `kind` in the listing of a folder in
/// `listed` (whose listing is `listings` at the same place).
pub open spec fn from_listing(
    listed: Seq<Seq<Seq<char>>>,
    listings: Seq<Seq<Listed>>,
    q: Seq<Seq<char>>,
    kind: Kind,
) -> bool {
    exists|j: int|
        0 <= j < listed.len() && #[trigger] listed[j] == q.drop_last() && lists(
            listings[j],
            q.last(),
            kind,
        )
}

/// Whether `listed`, with `listings[i]` the listing of `listed[i]`, and
/// `files` are a walk of the folders from `start`: each folder listed once
/// and each file found once; every folder at most `MAX_DEPTH` names deep
/// and, but `start`, a `Folder` entry of a folder listed (never a `Link`);
/// every file a `Yaml` entry of a folder listed.
pub open spec fn walked_from(
    start: Seq<Seq<char>>,
    listed: Seq<Seq<Seq<char>>>,
    listings: Seq<Seq<Listed>>,
    files: Seq<Seq<Seq<char>>>,
) -> bool {
    &&& listed.len() == listings.len()
    &&& listed.no_duplicates()
    &&& files.no_duplicates()
    &&& forall|i: int|
        0 <= i < listed.len() ==> under(start, #[trigger] listed[i]) && listed[i].len() <= MAX_DEPTH
    &&& forall|i: int|
        0 <= i < listed.len() && #[trigger] listed[i] != start ==> listed[i].len() > start.len()
            && from_listing(listed, listings, listed[i], Kind::Folder)
    &&& forall|i: int|
        0 <= i < files.len() ==> under(start, #[trigger] files[i]) && files[i].len() > start.len()
            && from_listing(listed, listings, files[i], Kind::Yaml)
}

/// Whether `q` is below `start` through its entry `name`.
pub open spec fn through(start: Seq<Seq<char>>, q: Seq<Seq<char>>, name: Seq<char>) -> bool {
    under(start, q) && q.len() > start.len() && q[start.len() as int] == name
}

/// The path of `parts` with `name` after them.
proof fn lemma_path_push(parts: Seq<String>, name: String)
    ensures
        path(parts.push(name)) == path(parts).push(name@),
{
    assert(path(parts.push(name)) =~= path(parts).push(name@));
}

/// A path below `start` and `name` is below `start` through `name`.
proof fn lemma_through(start: Seq<Seq<char>>, name: Seq<char>, q: Seq<Seq<char>>)
    requires
        under(start.push(name), q),
    ensures
        through(start, q, name),
{
    let child = start.push(name);
    assert(q.subrange(0, start.len() as int) =~= child.subrange(0, start.len() as int));
    assert(child.subrange(0, start.len() as int) =~= start);
    assert(q[start.len() as int] == q.subrange(0, child.len() as int)[start.len() as int]);
}

/// An entry of a listing in `listed` is one in any walk that extends it on
/// either side.
proof fn lemma_from_listing(
    listed: Seq<Seq<Seq<char>>>,
    listings: Seq<Seq<Listed>>,
    more: Seq<Seq<Seq<char>>>,
    more_listings: Seq<Seq<Listed>>,
    q: Seq<Seq<char>>,
    kind: Kind,
)
    requires
        listed.len() == listings.len(),
        more.len() == more_listings.len(),
    ensures
        from_listing(listed, listings, q, kind) ==> from_listing(
            listed + more,
            listings + more_listings,
            q,
            kind,
        ),
        from_listing(more, more_listings, q, kind) ==> from_listing(
            listed + more,
            listings + more_listings,
            q,
            kind,
        ),
{
    let all = listed + more;
    let all_listings = listings + more_listings;
    if from_listing(listed, listings, q, kind) {
        let j = choose|j: int|
            0 <= j < listed.len() && #[trigger] listed[j] == q.drop_last() && lists(
                listings[j],
                q.last(),
                kind,
            );
        assert(all[j] == listed[j] && all_listings[j] == listings[j]);
    }
    if from_listing(more, more_listings, q, kind) {
        let j = choose|j: int|
            0 <= j < more.len() && #[trigger] more[j] == q.drop_last() && lists(
                more_listings[j],
                q.last(),
                kind,
            );
        assert(all[listed.len() + j] == more[j]);
        assert(all_listings[listed.len() + j] == more_listings[j]);
    }
}

/// What `a` holds, `a + b` holds; what `b` holds too.
proof fn lemma_contains_concat<T>(a: Seq<T>, b: Seq<T>, x: T)
    ensures
        a.contains(x) ==> (a + b).contains(x),
        b.contains(x) ==> (a + b).contains(x),
{
    if a.contains(x) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert((a + b)[i] == x);
    }
    if b.contains(x) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        assert((a + b)[a.len() + i] == x);
    }
}

/// An entry walked stays walked when the walk goes on.
proof fn lemma_walked_extend(
    listed: Seq<Seq<Seq<char>>>,
    listings: Seq<Seq<Listed>>,
    files: Seq<Seq<Seq<char>>>,
    more: Seq<Seq<Seq<char>>>,
    more_listings: Seq<Seq<Listed>>,
    more_files: Seq<Seq<Seq<char>>>,
    i: int,
    k: int,
)
    requires
        listed.len() == listings.len(),
        0 <= i < listed.len(),
        entry_walked(listed, listings, files, i, k),
    ensures
        entry_walked(listed + more, listings + more_listings, files + more_files, i, k),
{
    assert((listed + more)[i] == listed[i]);
    assert((listings + more_listings)[i] == listings[i]);
    let q = listed[i].push(listings[i][k].name@);
    lemma_contains_concat(listed, more, q);
    lemma_contains_concat(files, more_files, q);
}

/// An entry a later part of the walk walked is walked in the whole.
proof fn lemma_walked_shift(
    listed: Seq<Seq<Seq<char>>>,
    listings: Seq<Seq<Listed>>,
    files: Seq<Seq<Seq<char>>>,
    more: Seq<Seq<Seq<char>>>,
    more_listings: Seq<Seq<Listed>>,
    more_files: Seq<Seq<Seq<char>>>,
    i: int,
    k: int,
)
    requires
        listed.len() == listings.len(),
        more.len() == more_listings.len(),
        0 <= i < more.len(),
        entry_walked(more, more_listings, more_files, i, k),
    ensures
        entry_walked(
            listed + more,
            listings + more_listings,
            files + more_files,
            listed.len() + i,
            k,
        ),
{
    assert((listed + more)[listed.len() + i] == more[i]);
    assert((listings + more_listings)[listed.len() + i] == more_listings[i]);
    let q = more[i].push(more_listings[i][k].name@);
    lemma_contains_concat(listed, more, q);
    lemma_contains_concat(files, more_files, q);
}

/// Whether a block's `tenants` list names `name`.
pub open spec fn names(listed: Seq<String>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < listed.len() && (#[trigger] listed[i])@ == name
}

/// Whether a block that lists `listed` selects a tenant named `name`: the
/// block names it, or the block names none and the tenant is not `manual`
/// (`deployment.toml`'s `tenants` and `manual`).
pub open spec fn selects(name: Seq<char>, manual: bool, listed: Seq<String>) -> bool {
    if listed.len() > 0 {
        names(listed, name)
    } else {
        !manual
    }
}

/// Whether `tenant` takes a rule of `rule` in a run of `runs`: it accepts
/// one of the runs (`strategies`), and that run deploys the rule, or the
/// run is `--wide`, which deploys any.
pub open spec fn takes(
    tenant: Tenant,
    rule: StatusStrategy,
    runs: Seq<StatusStrategy>,
    wide: bool,
) -> bool {
    exists|i: int|
        0 <= i < runs.len() && holds(tenant.strategies@, #[trigger] runs[i]) && (wide
            || deploys_spec(rule, runs[i]))
}

/// Whether a rule block that lists `listed`, of strategy `rule`, reaches
/// `tenant` in a run of `runs`: the block selects it and it takes the rule.
pub open spec fn reaches(
    tenant: Tenant,
    listed: Seq<String>,
    rule: StatusStrategy,
    runs: Seq<StatusStrategy>,
    wide: bool,
) -> bool {
    selects(tenant.name@, tenant.manual, listed) && takes(tenant, rule, runs, wide)
}

/// Whether `reached` is exactly the tenants a block reaches, in order, each
/// once: strictly increasing indices of `tenants`, holding `i` exactly when
/// the block reaches `tenants[i]`.
pub open spec fn reaching_exactly(
    reached: Seq<usize>,
    tenants: Seq<Tenant>,
    listed: Seq<String>,
    rule: StatusStrategy,
    runs: Seq<StatusStrategy>,
    wide: bool,
) -> bool {
    &&& forall|j: int, k: int| 0 <= j < k < reached.len() ==> reached[j] < reached[k]
    &&& forall|j: int| 0 <= j < reached.len() ==> reached[j] < tenants.len()
    &&& forall|i: int|
        0 <= i < tenants.len() ==> (#[trigger] reaches(tenants[i], listed, rule, runs, wide)
            <==> exists|j: int| 0 <= j < reached.len() && reached[j] == i)
}

/// Whether `reached` routes the rule `read` as `deployment.toml` says: to
/// exactly the tenants it reaches, each once, or, unread, to none.
pub open spec fn routes_rule(
    reached: Seq<usize>,
    tenants: Seq<Tenant>,
    read: RuleRead,
    runs: Seq<StatusStrategy>,
    wide: bool,
) -> bool {
    match read.strategy {
        Some(rule) => reaching_exactly(reached, tenants, read.listed@, rule, runs, wide),
        None => reached.len() == 0,
    }
}

/// Whether `v` holds `x`.
pub open spec fn contains_index(v: Seq<usize>, x: int) -> bool {
    exists|j: int| 0 <= j < v.len() && v[j] == x
}

/// Whether `v` is strictly increasing: in order, each value once.
pub open spec fn increasing(v: Seq<usize>) -> bool {
    forall|j: int, l: int| 0 <= j < l < v.len() ==> v[j] < v[l]
}

/// Whether the rule `read` reaches `tenants[t]` in a run of `runs`: the
/// routing read it, and its block reaches that tenant.
pub open spec fn rule_reaches(
    tenants: Seq<Tenant>,
    read: RuleRead,
    t: int,
    runs: Seq<StatusStrategy>,
    wide: bool,
) -> bool {
    &&& 0 <= t < tenants.len()
    &&& match read.strategy {
        Some(rule) => reaches(tenants[t], read.listed@, rule, runs, wide),
        None => false,
    }
}

/// Whether the rule `read` reaches no tenant of `tenants` in a run of `runs`.
pub open spec fn reaches_none(
    tenants: Seq<Tenant>,
    read: RuleRead,
    runs: Seq<StatusStrategy>,
    wide: bool,
) -> bool {
    forall|t: int| !#[trigger] rule_reaches(tenants, read, t, runs, wide)
}

/// Whether some rule before `m` names `x`.
pub open spec fn named_before(reached: Seq<Vec<usize>>, x: int, m: int) -> bool {
    exists|m2: int| 0 <= m2 < m && #[trigger] contains_index(reached[m2]@, x)
}

/// Whether some rule of `reached` names `x`.
pub open spec fn named_by_some(reached: Seq<Vec<usize>>, x: int) -> bool {
    exists|m: int| 0 <= m < reached.len() && #[trigger] contains_index(reached[m]@, x)
}

/// Whether `x` is named first no later than `y`: some rule names `x` before
/// any rule names `y`.
pub open spec fn first_no_later(reached: Seq<Vec<usize>>, x: int, y: int) -> bool {
    exists|m: int|
        0 <= m < reached.len() && #[trigger] contains_index(reached[m]@, x) && !named_before(
            reached,
            y,
            m,
        )
}

/// Each index in `reached[k]` is a tenant's, and it is there exactly when
/// `reads[k]` reaches that tenant: [`route`]'s contract read per tenant.
proof fn lemma_reached_per_tenant(
    tenants: Seq<Tenant>,
    reads: Seq<RuleRead>,
    reached: Seq<Vec<usize>>,
    runs: Seq<StatusStrategy>,
    wide: bool,
)
    requires
        reached.len() == reads.len(),
        forall|k: int|
            0 <= k < reads.len() ==> routes_rule(
                #[trigger] reached[k]@,
                tenants,
                reads[k],
                runs,
                wide,
            ),
    ensures
        forall|k: int, i: int|
            0 <= k < reads.len() && 0 <= i < reached[k]@.len() ==> #[trigger] reached[k]@[i]
                < tenants.len(),
        forall|k: int, t: int|
            0 <= k < reads.len() ==> (contains_index(reached[k]@, t) <==> #[trigger] rule_reaches(
                tenants,
                reads[k],
                t,
                runs,
                wide,
            )),
{
    assert forall|k: int, i: int|
        0 <= k < reads.len() && 0 <= i < reached[k]@.len() implies #[trigger] reached[k]@[i]
        < tenants.len() by {
        assert(routes_rule(reached[k]@, tenants, reads[k], runs, wide));
    }
    assert forall|k: int, t: int| 0 <= k < reads.len() implies (contains_index(reached[k]@, t)
        <==> #[trigger] rule_reaches(tenants, reads[k], t, runs, wide)) by {
        assert(routes_rule(reached[k]@, tenants, reads[k], runs, wide));
        match reads[k].strategy {
            Some(rule) => {
                if 0 <= t < tenants.len() {
                    assert(reaches(tenants[t], reads[k].listed@, rule, runs, wide) <==> exists|
                        j: int,
                    |
                        0 <= j < reached[k]@.len() && reached[k]@[j] == t);
                } else if contains_index(reached[k]@, t) {
                    let j = choose|j: int| 0 <= j < reached[k]@.len() && reached[k]@[j] == t;
                    assert(reached[k]@[j] < tenants.len());
                }
            },
            None => {},
        }
    }
}

/// Whether tenants `a` and `b` have one name.
pub open spec fn same_name(tenants: Seq<Tenant>, a: int, b: int) -> bool {
    tenants[a].name@ == tenants[b].name@
}

/// Whether `r` is the first tenant named as `t` is.
pub open spec fn is_rep(tenants: Seq<Tenant>, t: int, r: int) -> bool {
    &&& 0 <= r <= t < tenants.len()
    &&& same_name(tenants, r, t)
    &&& forall|j: int| 0 <= j < r ==> !#[trigger] same_name(tenants, j, t)
}

/// Whether the rule `read` reaches a tenant named as `tenants[n]` is.
pub open spec fn reaches_name(
    tenants: Seq<Tenant>,
    read: RuleRead,
    n: int,
    runs: Seq<StatusStrategy>,
    wide: bool,
) -> bool {
    exists|t: int| #[trigger] same_name(tenants, t, n) && rule_reaches(tenants, read, t, runs, wide)
}

/// Whether some rule of `reads` reaches the name of `x` before any rule
/// reaches the name of `y`.
pub open spec fn name_first_no_later(
    tenants: Seq<Tenant>,
    reads: Seq<RuleRead>,
    x: int,
    y: int,
    runs: Seq<StatusStrategy>,
    wide: bool,
) -> bool {
    exists|k: int|
        0 <= k < reads.len() && #[trigger] reaches_name(tenants, reads[k], x, runs, wide) && forall|
            k2: int,
        |
            0 <= k2 < k ==> !#[trigger] reaches_name(tenants, reads[k2], y, runs, wide)
}

/// Two tenants have one first-named tenant exactly when they have one name.
proof fn lemma_rep(tenants: Seq<Tenant>, t: int, u: int, rt: int, ru: int)
    requires
        is_rep(tenants, t, rt),
        is_rep(tenants, u, ru),
    ensures
        (rt == ru) == same_name(tenants, t, u),
{
    if same_name(tenants, t, u) {
        if rt < ru {
            assert(same_name(tenants, rt, u));
        } else if ru < rt {
            assert(same_name(tenants, ru, t));
        }
    }
}

/// A rule names a first-named tenant `x` among its tenants' reps exactly
/// when it reaches a tenant named as `x` is.
proof fn lemma_rep_names(
    tenants: Seq<Tenant>,
    reads: Seq<RuleRead>,
    reached: Seq<Vec<usize>>,
    reps: Seq<Vec<usize>>,
    runs: Seq<StatusStrategy>,
    wide: bool,
    k: int,
    x: int,
)
    requires
        0 <= k < reads.len(),
        reached.len() == reads.len(),
        reps.len() == reads.len(),
        reps[k]@.len() == reached[k]@.len(),
        is_rep(tenants, x, x),
        forall|i: int|
            0 <= i < reps[k]@.len() ==> is_rep(
                tenants,
                reached[k]@[i] as int,
                #[trigger] reps[k]@[i] as int,
            ),
        forall|i: int| 0 <= i < reached[k]@.len() ==> #[trigger] reached[k]@[i] < tenants.len(),
        forall|t: int|
            (contains_index(reached[k]@, t) <==> #[trigger] rule_reaches(
                tenants,
                reads[k],
                t,
                runs,
                wide,
            )),
    ensures
        contains_index(reps[k]@, x) <==> reaches_name(tenants, reads[k], x, runs, wide),
{
    if contains_index(reps[k]@, x) {
        let i = choose|i: int| 0 <= i < reps[k]@.len() && reps[k]@[i] == x;
        let t = reached[k]@[i] as int;
        lemma_rep(tenants, t, x, x, x);
        assert(contains_index(reached[k]@, t));
        assert(rule_reaches(tenants, reads[k], t, runs, wide));
        assert(same_name(tenants, t, x));
    }
    if reaches_name(tenants, reads[k], x, runs, wide) {
        let t = choose|t: int| #[trigger]
            same_name(tenants, t, x) && rule_reaches(tenants, reads[k], t, runs, wide);
        assert(contains_index(reached[k]@, t));
        let i = choose|i: int| 0 <= i < reached[k]@.len() && reached[k]@[i] == t;
        let r = reps[k]@[i] as int;
        assert(is_rep(tenants, t, r));
        lemma_rep(tenants, t, x, r, x);
        assert(reps[k]@[i] == x);
    }
}

/// Whether `change` is one on the tenant `tenant` of `platform`.
pub open spec fn on(change: Change, platform: Seq<char>, tenant: Seq<char>) -> bool {
    &&& change.platform@ == platform
    &&& change.tenant is Some
    &&& change.tenant->Some_0@ == tenant
}

/// The platform and tenant a change is on (when it names a tenant).
pub open spec fn key_of(change: Change) -> (Seq<char>, Seq<char>) {
    (change.platform@, change.tenant->Some_0@)
}

/// The platform and tenant a `Bulk` row names.
pub open spec fn bulk_key(row: Bulk) -> (Seq<char>, Seq<char>) {
    (row.platform@, row.tenant@)
}

/// How many of `changes` are on the tenant `tenant` of `platform`.
pub open spec fn changes_on(changes: Seq<Change>, platform: Seq<char>, tenant: Seq<char>) -> nat
    decreases changes.len(),
{
    if changes.len() == 0 {
        0
    } else {
        changes_on(changes.drop_last(), platform, tenant) + if on(
            changes.last(),
            platform,
            tenant,
        ) {
            1nat
        } else {
            0nat
        }
    }
}

/// No more changes on a tenant than changes, and none unless one is on it.
proof fn lemma_changes_on(changes: Seq<Change>, platform: Seq<char>, tenant: Seq<char>)
    ensures
        changes_on(changes, platform, tenant) <= changes.len(),
        changes_on(changes, platform, tenant) > 0 ==> exists|j: int|
            0 <= j < changes.len() && on(#[trigger] changes[j], platform, tenant),
    decreases changes.len(),
{
    if changes.len() > 0 {
        let rest = changes.drop_last();
        lemma_changes_on(rest, platform, tenant);
        if changes_on(rest, platform, tenant) > 0 {
            let j = choose|j: int| 0 <= j < rest.len() && on(#[trigger] rest[j], platform, tenant);
            assert(changes[j] == rest[j]);
        }
        if on(changes.last(), platform, tenant) {
            assert(changes[changes.len() - 1] == changes.last());
        }
    }
}

/// One more change counts on its own tenant only.
proof fn lemma_changes_on_step(changes: Seq<Change>, i: int, platform: Seq<char>, tenant: Seq<char>)
    requires
        0 <= i < changes.len(),
    ensures
        changes_on(changes.take(i + 1), platform, tenant) == changes_on(
            changes.take(i),
            platform,
            tenant,
        ) + if on(changes[i], platform, tenant) {
            1nat
        } else {
            0nat
        },
{
    assert(changes.take(i + 1).drop_last() =~= changes.take(i));
    assert(changes.take(i + 1).last() == changes[i]);
}

} // verus!

impl Bulk {
    /// `{platform, tenant, changes}`.
    pub fn to_json(&self) -> Json {
        let mut row = Object::new();
        row.insert("platform".into(), self.platform.clone().into());
        row.insert("tenant".into(), self.tenant.clone().into());
        row.insert(
            "changes".into(),
            Json::Int(i64::try_from(self.changes).unwrap_or(i64::MAX)),
        );
        Json::Object(row)
    }
}

/// The `bulk` of a result: the `limit` and each tenant over it.
pub fn bulk_json(over: &[Bulk], limit: usize) -> Json {
    let mut found = Object::new();
    found.insert(
        "limit".into(),
        Json::Int(i64::try_from(limit).unwrap_or(i64::MAX)),
    );
    found.insert(
        "tenants".into(),
        Json::Array(over.iter().map(Bulk::to_json).collect()),
    );
    Json::Object(found)
}

/// What a deploy that would change more than `limit` rules on the tenants
/// `over` says: each tenant with its count, and how to go on.
pub fn bulk_message(over: &[Bulk], limit: usize) -> String {
    let tenants = over
        .iter()
        .map(|found| {
            format!(
                "{} tenant '{}' would change {} (the limit is {limit})",
                found.platform,
                found.tenant,
                plural(found.changes, "rule"),
            )
        })
        .collect::<Vec<_>>()
        .join("; ");
    format!(
        "{tenants}. A change this wide is usually a migration, rename or reformat: check the diff, \
         then pass --allow-bulk (or set {ALLOW_BULK_ENV}=1 in CI), or raise max_changed_rules under \
         [deployment] in deployment.toml"
    )
}

/// Changes per action, every action present; a change that would fail counts
/// under none.
pub fn tally(changes: &[Change]) -> IndexMap<&'static str, usize> {
    ACTIONS
        .iter()
        .map(|(action, _)| {
            (
                *action,
                changes
                    .iter()
                    .filter(|change| !change.fails && change.action == *action)
                    .count(),
            )
        })
        .collect()
}

/// `Plan: 1 to create, 0 to update, 0 to disable, 0 to delete`.
pub fn message(changes: &[Change]) -> String {
    let counts = tally(changes);
    let mut parts: Vec<String> = ACTIONS
        .iter()
        .filter(|(action, _)| !SHOWN_WHEN_PLANNED.contains(action) || counts[action] > 0)
        .map(|(action, words)| format!("{} {words}", counts[action]))
        .collect();
    let failing = changes.iter().filter(|change| change.fails).count();
    if failing > 0 {
        parts.push(format!("{failing} would fail"));
    }
    format!("Plan: {}", parts.join(", "))
}

/// The plan's JSON `summary`.
pub fn summary(changes: &[Change], platforms: usize, tenants: usize) -> Json {
    let mut out = Object::new();
    for (action, count) in tally(changes) {
        out.insert(action.into(), Json::Int(as_int(count)));
    }
    out.insert("platforms".into(), Json::Int(as_int(platforms)));
    out.insert("tenants".into(), Json::Int(as_int(tenants)));
    let failing = changes.iter().filter(|change| change.fails).count();
    if failing > 0 {
        out.insert("fail".into(), Json::Int(as_int(failing)));
    }
    Json::Object(out)
}

/// `1 platform, 0 tenants` (`plan_scope`).
pub fn scope_text(platforms: usize, tenants: usize) -> String {
    format!(
        "{}, {}",
        plural(platforms, "platform"),
        plural(tenants, "tenant")
    )
}

fn as_int(count: usize) -> i64 {
    i64::try_from(count).unwrap_or(i64::MAX)
}

/// The variable a configuration value names when it is `$NAME` or `${NAME}`
/// as a whole (`env_reference`).
pub fn env_reference(value: &str) -> Option<&str> {
    let name = value.strip_prefix('$')?;
    let name = match name.strip_prefix('{') {
        Some(braced) => braced.strip_suffix('}')?,
        None => name,
    };
    let mut chars = name.chars();
    let first = chars.next()?;
    if !(first.is_ascii_alphabetic() || first == '_')
        || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return None;
    }
    Some(name)
}

/// The unset variables the `setup` of the planned `(platform, tenant)` pairs
/// name, in plan order then each `setup`'s key order, each once. A tenant
/// the plan sends nothing to (another strategy's, another platform's) needs
/// none.
pub fn unset_variables(
    config: &Config,
    planned: &[(&str, &str)],
    is_set: &dyn Fn(&str) -> bool,
) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    for (platform, name) in planned {
        for tenant in tenants(config, &PlatformKey::new(platform)) {
            if tenant.name != *name {
                continue;
            }
            let Json::Object(setup) = &tenant.setup else {
                continue;
            };
            for value in setup.values() {
                if let Some(name) = value.as_str().and_then(env_reference)
                    && !is_set(name)
                    && !names.iter().any(|known| known == name)
                {
                    names.push(name.to_owned());
                }
            }
        }
    }
    names
}

/// `a real deploy would need $A and $B, which are unset`
/// counting past three.
pub fn unset_warning(names: &[String]) -> String {
    let shown: Vec<String> = names.iter().map(|name| format!("${name}")).collect();
    if shown.len() > 3 {
        return format!(
            "a real deploy would need {} variables that are unset: {} and {} more; opentide \
             doctor lists them by tenant",
            shown.len(),
            shown[..3].join(", "),
            shown.len() - 3
        );
    }
    let listed = match shown.as_slice() {
        [one] => one.clone(),
        [rest @ .., last] => format!("{} and {last}", rest.join(", ")),
        [] => String::new(),
    };
    let which = if shown.len() == 1 {
        "which is unset"
    } else {
        "which are unset"
    };
    format!("a real deploy would need {listed}, {which}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use StatusStrategy::{Deletion, Inert, Preview, Release, Universal};

    fn json(yaml: &str) -> Json {
        Json::from_node(
            opentide_schema::node::load(yaml)
                .unwrap()
                .root_node()
                .unwrap(),
        )
    }

    fn change_on(platform: &str, tenant: Option<&str>, uuid: &str, fails: bool) -> Change {
        Change {
            platform: platform.to_owned(),
            tenant: tenant.map(str::to_owned),
            uuid: uuid.to_owned(),
            name: uuid.to_owned(),
            status: "STAGING".to_owned(),
            action: "upsert",
            fails,
            retired: false,
            deselected: false,
        }
    }

    /// The configuration of the YAML `yaml`, as the tree resolves.
    fn config(yaml: &str) -> Config {
        Config::from_tree(&json(yaml)).unwrap()
    }

    /// #4682: a rules folder that is there and cannot be listed is named as
    /// a file, which does not read, so a run refuses rather than find no rule.
    #[test]
    fn a_rules_folder_that_cannot_be_listed_is_not_an_empty_one() {
        struct Unlistable;
        impl FileSystem for Unlistable {
            fn read(&self, _: &Path) -> std::io::Result<Vec<u8>> {
                Err(std::io::ErrorKind::PermissionDenied.into())
            }
            fn kind(&self, _: &Path) -> std::io::Result<opentide_workspace::fs::EntryKind> {
                Ok(opentide_workspace::fs::EntryKind::Dir)
            }
            fn read_dir(&self, _: &Path) -> std::io::Result<Vec<opentide_workspace::fs::DirEntry>> {
                Err(std::io::ErrorKind::PermissionDenied.into())
            }
            fn resolve(&self, path: &Path) -> PathBuf {
                path.to_path_buf()
            }
        }
        let rules = Path::new("/ws/objects/rules");
        let scope = local_scope(&Unlistable, rules, "objects/rules");
        assert_eq!(scope.files, [rules.to_path_buf()]);
        assert!(read_object_file(&Unlistable, rules).is_err());
        let missing = opentide_workspace::MemoryFs::new();
        assert!(
            local_scope(&missing, rules, "objects/rules")
                .files
                .is_empty()
        );
    }

    #[test]
    fn a_runs_strategies_are_named_in_order() {
        let named = |runs: &[StatusStrategy]| {
            run_names(&SelectOptions {
                runs,
                wide: false,
                keep_deprecated: false,
                enabled: &[],
                folder: "rules",
                log: false,
            })
        };
        assert_eq!(named(&[]), "none");
        assert_eq!(named(&[Preview]), "PREVIEW");
        assert_eq!(named(&[Preview, Release]), "PREVIEW, RELEASE");
    }

    /// The limit is the configuration's, 50 when it names none, and an unusable
    /// value is not read as "no limit": the configuration does not load.
    #[test]
    fn the_bulk_limit_is_the_configurations_and_fifty_without_one() {
        assert_eq!(max_changed_rules(&config("statuses: []\n")), 50);
        assert_eq!(
            max_changed_rules(&config(
                "deployment: {deployment: {max_changed_rules: 7}}\n"
            )),
            7
        );
        assert_eq!(
            max_changed_rules(&config(
                "deployment: {deployment: {max_changed_rules: 0}}\n"
            )),
            0
        );
        assert_eq!(
            max_changed_rules(&config("deployment: {deployment: {}}\n")),
            50
        );
        for unusable in ["-3", "many"] {
            let error = Config::from_tree(&json(&format!(
                "deployment: {{deployment: {{max_changed_rules: {unusable}}}}}\n"
            )))
            .unwrap_err();
            assert_eq!(error.file, "deployment.toml");
            assert_eq!(error.key, "deployment.max_changed_rules");
        }
    }

    /// The count is per platform and tenant: the same tenant name on two
    /// platforms is two tenants; a change over the limit is the one more than
    /// it; a change that would fail, and one with no tenant, is not counted.
    #[test]
    fn the_bulk_guard_counts_the_changes_of_each_tenant() {
        let mut changes = Vec::new();
        for n in 0..3 {
            changes.push(change_on("splunk", Some("lab"), &format!("s{n}"), false));
            changes.push(change_on("sentinel", Some("lab"), &format!("e{n}"), false));
        }
        changes.push(change_on("splunk", Some("prod"), "p0", false));
        changes.push(change_on("splunk", None, "none", false));
        // At the limit is allowed; one more is not.
        assert_eq!(bulk(&changes, 3), Vec::new());
        let over = bulk(&changes, 2);
        assert_eq!(
            over,
            vec![
                Bulk {
                    platform: "splunk".to_owned(),
                    tenant: "lab".to_owned(),
                    changes: 3,
                },
                Bulk {
                    platform: "sentinel".to_owned(),
                    tenant: "lab".to_owned(),
                    changes: 3,
                },
            ]
        );
        // A rule a dry run knows would fail still counts, as it does in a real
        // run; 0 is no limit.
        changes.push(change_on("splunk", Some("lab"), "s3", true));
        assert_eq!(bulk(&changes, 3).len(), 1);
        assert_eq!(bulk(&changes, 0), Vec::new());
        assert_eq!(
            bulk_json(&over, 2).to_compact(),
            r#"{"limit":2,"tenants":[{"platform":"splunk","tenant":"lab","changes":3},{"platform":"sentinel","tenant":"lab","changes":3}]}"#
        );
    }

    /// The message names each tenant, its count and the limit, and every way
    /// on.
    #[test]
    fn the_bulk_message_names_the_tenants_and_the_way_on() {
        let over = [
            Bulk {
                platform: "splunk".to_owned(),
                tenant: "lab".to_owned(),
                changes: 1,
            },
            Bulk {
                platform: "sentinel".to_owned(),
                tenant: "prod".to_owned(),
                changes: 120,
            },
        ];
        let message = bulk_message(&over, 0);
        for part in [
            "splunk tenant 'lab' would change 1 rule (the limit is 0)",
            "sentinel tenant 'prod' would change 120 rules (the limit is 0)",
            "--allow-bulk",
            "OPENTIDE_ALLOW_BULK=1",
            "max_changed_rules",
        ] {
            assert!(message.contains(part), "{part}: {message}");
        }
    }

    /// A rule file the plan cannot read says why in the words it always
    /// did, and each way is its own variant.
    #[test]
    fn a_rule_file_that_is_not_one_mapping_says_what_it_is() {
        let fs = opentide_workspace::MemoryFs::new();
        fs.write("/ws/empty.yaml", "");
        fs.write("/ws/bad.yaml", "a: [1, 2\n");
        fs.write("/ws/list.yaml", "- a\n- b\n");
        let read = |name: &str| read_object_file(&fs, &PathBuf::from(format!("/ws/{name}")));
        assert_eq!(read("empty.yaml").unwrap_err(), ObjectFileProblem::Empty);
        assert_eq!(
            read("empty.yaml").unwrap_err().to_string(),
            "the file is empty"
        );
        assert!(matches!(
            read("bad.yaml").unwrap_err(),
            ObjectFileProblem::Invalid(_)
        ));
        assert!(matches!(
            read("missing.yaml").unwrap_err(),
            ObjectFileProblem::Unreadable(_)
        ));
        // A list is read, and the plan refuses it as the file's problem.
        let scope = Scope {
            files: vec![PathBuf::from("/ws/list.yaml")],
            nested: Vec::new(),
        };
        let options = SelectOptions {
            runs: &[],
            wide: false,
            keep_deprecated: false,
            enabled: &[],
            folder: "rules",
            log: false,
        };
        let refused = select(
            &Statuses(Vec::new(), None),
            &scope,
            &|path: &Path| read_object_file(&fs, path),
            &options,
        );
        let Err(PlanError::ObjectFile { problem, .. }) = refused else {
            panic!("{refused:?}");
        };
        assert_eq!(
            problem.to_string(),
            "the file holds a sequence, not one mapping of keys"
        );
    }

    /// A rule file without a name or a uuid fails the plan, naming the file
    /// and what it lacks.
    #[test]
    fn a_rule_without_a_name_or_uuid_names_its_file() {
        let fail = |yaml: &'static str| {
            let read = move |_: &Path| -> Result<NodeRef, ObjectFileProblem> {
                let document = opentide_schema::node::load(yaml).unwrap();
                Ok(document.root_ref().unwrap())
            };
            let scope = Scope {
                files: vec![PathBuf::from("rules/r.yaml")],
                nested: Vec::new(),
            };
            let options = SelectOptions {
                runs: &[Preview],
                wide: false,
                keep_deprecated: false,
                enabled: &[],
                folder: "rules",
                log: false,
            };
            match select(&Statuses(Vec::new(), None), &scope, &read, &options) {
                Err(PlanError::Failed(message)) => message,
                other => panic!("{other:?}"),
            }
        };
        assert_eq!(
            fail("metadata: {uuid: u}\n").replace('\\', "/"),
            "rules/r.yaml: rule has no name"
        );
        assert_eq!(
            fail("name: R\n").replace('\\', "/"),
            "rules/r.yaml: rule has no uuid"
        );
    }

    #[test]
    fn tenants_are_skipped_when_unlisted_or_manual() {
        let listed = ["a".to_owned()];
        assert_eq!(tenant_skip_reason("a", true, &listed), None);
        assert_eq!(
            tenant_skip_reason("b", false, &listed),
            Some("not listed by the rule")
        );
        assert_eq!(
            tenant_skip_reason("m", true, &[]),
            Some("manual tenant: only rules that list it under tenants reach it")
        );
        assert_eq!(tenant_skip_reason("m", false, &[]), None);
    }

    #[test]
    fn tenants_take_the_rules_their_strategies_deploy() {
        let tenant =
            |yaml: &str| Tenant::from_config(&ConfigTenant::from_json(&json(yaml)).unwrap());
        let preview = tenant("{name: p, strategies: [preview]}");
        let release = tenant("{name: r, strategies: [' RELEASE ']}");
        let manual = tenant("{name: m, manual: true}");
        let one = tenant("{name: o, strategies: ' preview '}");
        assert_eq!(one.strategies, vec![Preview]);
        assert_eq!(manual.strategies, vec![Preview, Release]);
        let all = [preview, release, manual];
        let names = |found: Vec<&Tenant>| found.iter().map(|t| t.name.clone()).collect::<Vec<_>>();
        let block = json("{status: X}");
        assert_eq!(
            names(rule_tenants(&all, &block, Preview, &[Preview], false)),
            ["p"]
        );
        assert_eq!(
            names(rule_tenants(
                &all,
                &block,
                Universal,
                &[Preview, Release],
                false
            )),
            ["p", "r"]
        );
        assert_eq!(
            names(rule_tenants(&all, &block, Deletion, &[Release], false)),
            ["r"]
        );
        let listed = json("{status: X, tenants: [m]}");
        assert_eq!(
            names(rule_tenants(&all, &listed, Preview, &[Preview], false)),
            ["m"]
        );
    }

    /// The folder walk keeps `.yaml` and `.yml` files and nothing else: not
    /// another extension, not a name without one.
    #[test]
    fn the_walk_lists_yaml_and_yml_files_only() {
        let fs = opentide_workspace::MemoryFs::new();
        for name in ["a.yaml", "b.yml", "c.txt", "d", "e.yaml.bak"] {
            fs.write(format!("/ws/rules/{name}"), "name: x\n");
        }
        let rules = Path::new("/ws/rules");
        let scope = local_scope(&fs, rules, "objects/rules");
        assert_eq!(scope.files, [rules.join("a.yaml"), rules.join("b.yml")]);
        assert!(scope.nested.is_empty());
    }

    fn statuses() -> Statuses {
        Statuses(
            vec![
                ("STAGING".to_owned(), Preview),
                ("RETIRED".to_owned(), Deletion),
            ],
            None,
        )
    }

    /// `known` (the state's id) is read only for a change that creates or
    /// updates on a tenant of a platform whose ids the state keeps; a change
    /// that retires a rule, or one on a platform without ids or a tenant,
    /// never reads it.
    #[test]
    fn the_state_is_asked_only_for_a_create_or_update_on_a_tenant() {
        use std::cell::Cell;
        let asked = Cell::new(0);
        let known = || {
            asked.set(asked.get() + 1);
            Some("42".to_owned())
        };
        let statuses = statuses();
        // Ids are kept (SentinelOne), a tenant, a live status: the id is read.
        assert_eq!(
            action(&statuses, "sentinel_one", true, "STAGING", &known),
            "update"
        );
        assert_eq!(asked.replace(0), 1);
        // No tenant: nothing to look up, so a create.
        assert_eq!(
            action(&statuses, "sentinel_one", false, "STAGING", &known),
            "create"
        );
        assert_eq!(asked.replace(0), 0);
        // Sentinel keeps no ids: an upsert, whatever the state holds.
        assert_eq!(
            action(&statuses, "sentinel", true, "STAGING", &known),
            "upsert"
        );
        assert_eq!(asked.replace(0), 0);
        assert_eq!(
            action(&statuses, "sentinel", false, "STAGING", &known),
            "upsert"
        );
        assert_eq!(asked.replace(0), 0);
        // A retiring status deletes without reading the state.
        assert_eq!(
            action(&statuses, "sentinel_one", true, "RETIRED", &known),
            "delete"
        );
        assert_eq!(asked.replace(0), 0);
        assert_eq!(
            action(&statuses, "sentinel", true, "RETIRED", &known),
            "delete"
        );
        assert_eq!(asked.replace(0), 0);
    }

    /// The words of a plan's "not sent" line, one per reason (#1653).
    #[test]
    fn an_unrouted_rule_says_why_no_tenant_takes_it() {
        let tenant =
            |yaml: &str| Tenant::from_config(&ConfigTenant::from_json(&json(yaml)).unwrap());
        let preview = tenant("{name: p, strategies: [preview]}");
        let manual = tenant("{name: m, manual: true}");
        let plain = json("{status: X}");
        let listed = json("{status: X, tenants: [other]}");
        let reason = |tenants: &[Tenant], block: &Json| {
            unrouted_reason("splunk", tenants, block, "X", Release, &[Release], false)
        };
        assert_eq!(
            reason(std::slice::from_ref(&preview), &plain),
            "not sent: no splunk tenant takes its status X (RELEASE strategy)"
        );
        assert_eq!(
            reason(&[], &listed),
            "not sent: no splunk tenant takes its status X (RELEASE strategy)"
        );
        assert_eq!(
            reason(std::slice::from_ref(&manual), &listed),
            "not sent: its tenants list names no splunk tenant that takes its status X \
             (RELEASE strategy)"
        );
        assert_eq!(
            reason(std::slice::from_ref(&manual), &plain),
            "not sent: the splunk tenants that take its status X (RELEASE strategy) are \
             manual, and its tenants list does not name them"
        );
    }

    #[test]
    fn plan_messages_count_each_action() {
        let change = |action: &'static str, fails: bool| Change {
            platform: "sentinel".into(),
            tenant: None,
            uuid: "u".into(),
            name: "n".into(),
            status: "S".into(),
            action,
            fails,
            retired: false,
            deselected: false,
        };
        let changes = [
            change("create", false),
            change("upsert", false),
            change("upsert", true),
        ];
        assert_eq!(
            message(&changes),
            "Plan: 1 to create, 0 to update, 1 to create or update, 0 to disable, 0 to delete, 1 \
             would fail"
        );
        assert_eq!(
            summary(&changes, 2, 1).to_compact(),
            r#"{"create":1,"update":0,"upsert":1,"disable":0,"delete":0,"adopt":0,"platforms":2,"tenants":1,"fail":1}"#
        );
        assert_eq!(
            message(&[]),
            "Plan: 0 to create, 0 to update, 0 to disable, 0 to delete"
        );
        assert_eq!(scope_text(1, 0), "1 platform, 0 tenants");
    }

    #[test]
    fn unset_variables_are_named_once() {
        assert_eq!(env_reference("$A_1"), Some("A_1"));
        assert_eq!(env_reference("${B}"), Some("B"));
        assert_eq!(env_reference("$uP3r-S3cret!"), None);
        assert_eq!(env_reference("$1"), None);
        assert_eq!(
            unset_warning(&["A".into(), "B".into()]),
            "a real deploy would need $A and $B, which are unset"
        );
        assert_eq!(
            unset_warning(&["A".into()]),
            "a real deploy would need $A, which is unset"
        );
        assert_eq!(
            unset_warning(&["A".into(), "B".into(), "C".into(), "D".into()]),
            "a real deploy would need 4 variables that are unset: $A, $B, $C and 1 more; \
             opentide doctor lists them by tenant"
        );
    }

    #[test]
    fn the_state_is_read_only_from_the_one_canonical_shard() {
        let fs = opentide_workspace::MemoryFs::new();
        let uuid = "0000000a-0000-4000-8000-00000000000b";
        let shard = format!(
            "{{\"schema\": \"deployment.state::1.0\", \"object_uuid\": \"{uuid}\", \
             \"platforms\": {{\"crowdstrike\": {{\"t\": \"42\"}}}}}}"
        );
        let dir = "/ws/.opentide/states/deployment";
        fs.write(format!("{dir}/{uuid}.json"), shard.clone());
        fs.write(format!("{dir}/\u{212a}é.json"), "{}");
        // #1946: names whose last five bytes split a character are skipped.
        fs.write(format!("{dir}/é😀"), "{}");
        fs.write(format!("{dir}/a😀"), "{}");
        let root = Path::new("/ws");
        assert_eq!(
            state_id(&fs, root, uuid, "crowdstrike", "t").as_deref(),
            Some("42")
        );
        assert_eq!(state_id(&fs, root, uuid, "crowdstrike", "other"), None);
        assert_eq!(state_id(&fs, root, uuid, "sentinel_one", "t"), None);
        // Another spelling of the same rule's shard makes the state unusable.
        fs.write(format!("{dir}/{}.JSON", uuid.to_uppercase()), shard);
        assert_eq!(state_id(&fs, root, uuid, "crowdstrike", "t"), None);
    }

    /// A tenant key that is blank or padded makes the shard unusable.
    #[test]
    fn a_blank_or_padded_tenant_key_makes_the_state_unusable() {
        let fs = opentide_workspace::MemoryFs::new();
        let uuid = "0000000a-0000-4000-8000-00000000000d";
        let path = format!("/ws/.opentide/states/deployment/{uuid}.json");
        let shard = |tenants: &str| {
            format!(
                "{{\"schema\": \"deployment.state::1.0\", \"object_uuid\": \"{uuid}\", \
                 \"platforms\": {{\"crowdstrike\": {tenants}}}}}"
            )
        };
        let root = Path::new("/ws");
        fs.write(&path, shard(r#"{"t": "42", "u": "43"}"#));
        let ids = state_ids(&fs, root, uuid).unwrap();
        assert_eq!(ids.len(), 1);
        let tenants: Vec<(&str, &str)> = ids["crowdstrike"]
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();
        assert_eq!(tenants, [("t", "42"), ("u", "43")]);
        for tenants in [r#"{"t": "42", " u": "43"}"#, r#"{"t": "42", "": "43"}"#] {
            fs.write(&path, shard(tenants));
            assert_eq!(state_ids(&fs, root, uuid), None, "{tenants}");
        }
    }

    /// A state file is read only when both its schema and its uuid are the
    /// expected ones.
    #[test]
    fn a_state_of_another_schema_or_object_is_unusable() {
        let fs = opentide_workspace::MemoryFs::new();
        let uuid = "0000000a-0000-4000-8000-00000000000d";
        let path = format!("/ws/.opentide/states/deployment/{uuid}.json");
        let root = Path::new("/ws");
        let shard = |schema: &str, object: &str| {
            format!(
                "{{\"schema\": \"{schema}\", \"object_uuid\": \"{object}\", \
                 \"platforms\": {{\"crowdstrike\": {{\"t\": \"42\"}}}}}}"
            )
        };
        fs.write(&path, shard("deployment.state::1.0", uuid));
        assert!(state_ids(&fs, root, uuid).is_some());
        let other = "0000000a-0000-4000-8000-00000000000e";
        for (schema, object) in [
            ("deployment.state::2.0", uuid),
            ("deployment.state::1.0", other),
        ] {
            fs.write(&path, shard(schema, object));
            assert_eq!(state_ids(&fs, root, uuid), None, "{schema} {object}");
        }
    }

    /// Each legacy vendor-id key of a block is found, and no other key.
    #[test]
    fn the_legacy_keys_are_rule_id_its_bundle_and_its_namespaced_forms() {
        let rule = json(
            "configurations:\n  sentinel:\n    rule_id: a\n    rule_id_bundle: b\n    \
             rule_id::lab: c\n    rule_ids: d\n    name: e\n  splunk: 3\n",
        );
        let keys = legacy_keys(&rule);
        let found: Vec<(&str, &str)> = keys.iter().map(|(p, k)| (p.as_str(), k.as_str())).collect();
        assert_eq!(
            found,
            [
                ("sentinel", "rule_id"),
                ("sentinel", "rule_id_bundle"),
                ("sentinel", "rule_id::lab")
            ]
        );
        assert!(legacy_keys(&json("name: x\n")).is_empty());
    }

    /// A Sysdig binding is the object deploy writes: its rule id is the one
    /// the plan reads; a bare id makes the shard unusable (#3448).
    #[test]
    fn a_sysdig_binding_s_id_is_read_from_its_object() {
        let fs = opentide_workspace::MemoryFs::new();
        let uuid = "0000000a-0000-4000-8000-00000000000c";
        let path = format!("/ws/.opentide/states/deployment/{uuid}.json");
        let shard = |binding: &str| {
            format!(
                "{{\"schema\": \"deployment.state::1.0\", \"object_uuid\": \"{uuid}\", \
                 \"platforms\": {{\"sysdig\": {{\"t\": {binding}}}}}}}"
            )
        };
        let root = Path::new("/ws");
        fs.write(
            &path,
            shard(r#"{"id": "42", "name": "Shell", "policies": [7]}"#),
        );
        assert_eq!(
            state_id(&fs, root, uuid, "sysdig", "t").as_deref(),
            Some("42")
        );
        fs.write(&path, shard(r#""42""#));
        assert_eq!(state_id(&fs, root, uuid, "sysdig", "t"), None);
        fs.write(&path, shard(r#"{"id": "42", "policies": [7]}"#));
        assert_eq!(state_id(&fs, root, uuid, "sysdig", "t"), None);
    }

    /// The compiler's JSON reading of "enabled" agrees with the model's rule,
    /// whether the configuration says `systems` (0.x) or `platforms` (#1935).
    #[test]
    fn enabled_agrees_with_the_resolved_configuration_for_systems_and_platforms() {
        use opentide_schema::configuration::resolve::{Folder, Instance, resolve};
        let configure = |files: &[(&str, &str)], folders: &[&str]| {
            let folder = Folder {
                path: "/w/.opentide/configurations".to_owned(),
                files: files
                    .iter()
                    .map(|(path, text)| ((*path).to_owned(), (*text).to_owned()))
                    .collect(),
                folders: folders.iter().map(|name| (*name).to_owned()).collect(),
            };
            resolve(&Instance {
                workspace: Some(&folder),
                ..Instance::default()
            })
            .unwrap()
        };
        let by_systems = configure(
            &[(
                "systems.toml",
                "[sentinel.platform]\nenabled = true\n[acme.platform]\nenabled = true\n\
                 [splunk]\nenabled = true\n",
            )],
            &[],
        );
        let by_platforms = configure(
            &[
                ("platforms/sentinel.toml", "[platform]\nenabled = true\n"),
                ("platforms/acme.toml", "[platform]\nenabled = true\n"),
                ("platforms/splunk.toml", "enabled = true\n"),
            ],
            &["platforms"],
        );
        for resolved in [by_systems, by_platforms] {
            let config = Config::from_tree(&Json::from_node(resolved.tree.node())).unwrap();
            let model: Vec<&str> = resolved
                .enabled_platforms()
                .into_iter()
                .map(opentide_schema::platforms::PlatformId::as_str)
                .collect();
            assert_eq!(model, ["sentinel"]);
            assert_eq!(enabled(&config), model);
            assert_eq!(
                enabled_with(&config, &["acme".to_owned()]),
                ["sentinel", "acme"]
            );
            assert!(resolved.platform_enabled("acme"));
        }
    }

    #[test]
    fn a_plugins_platform_is_planned_when_enabled_and_its_id_read_from_state() {
        let config = Config::from_tree(
            &serde_json::from_str::<Json>(
                r#"{"platforms": {"acme": {"platform": {"enabled": true}}, "other": {"platform": {"enabled": false}}, "sentinel": {"platform": {"enabled": true}}}}"#,
            )
            .unwrap(),
        )
        .unwrap();
        let plugins = ["other".to_owned(), "acme".to_owned(), "sentinel".to_owned()];
        assert_eq!(enabled_with(&config, &plugins), ["sentinel", "acme"]);
        assert_eq!(enabled(&config), ["sentinel"]);
        let fs = opentide_workspace::MemoryFs::new();
        let uuid = "0000000a-0000-4000-8000-00000000000b";
        fs.write(
            format!("/ws/.opentide/states/deployment/{uuid}.json"),
            format!(
                "{{\"schema\": \"deployment.state::1.0\", \"object_uuid\": \"{uuid}\", \
                 \"platforms\": {{\"acme\": {{\"lab\": \"acme-rule-17\"}}}}}}"
            ),
        );
        assert_eq!(
            state_id(&fs, Path::new("/ws"), uuid, "acme", "lab").as_deref(),
            Some("acme-rule-17")
        );
    }

    #[test]
    fn nested_files_are_named_up_to_five() {
        let nested: Vec<String> = (0..7)
            .map(|n| format!("objects/rules/x/{n}.yaml"))
            .collect();
        let warning = nested_warning(&nested, "objects/rules");
        assert!(warning.starts_with("7 rule file(s) in subfolders of objects/rules"));
        assert!(warning.ends_with("objects/rules/x/4.yaml, +2 more"));
        // Five are all named, with nothing left to count.
        let warning = nested_warning(&nested[..5], "objects/rules");
        assert!(warning.starts_with("5 rule file(s)"), "{warning}");
        assert!(warning.ends_with("objects/rules/x/4.yaml"), "{warning}");
    }

    /// #2593: a linked folder under the rules folder is not read, so two
    /// links to `.` read two folders, not 2^40 (the kernel's link limit).
    /// The disk counts its listings and refuses past a thousand, so a walk
    /// that follows links fails here instead of running for hours.
    #[cfg(unix)]
    #[test]
    fn linked_folders_are_not_walked() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        use opentide_workspace::fs::{DirEntry, EntryKind};

        struct Counted(AtomicUsize);
        impl FileSystem for Counted {
            fn read(&self, path: &Path) -> std::io::Result<Vec<u8>> {
                opentide_workspace::OsFs.read(path)
            }
            fn kind(&self, path: &Path) -> std::io::Result<EntryKind> {
                opentide_workspace::OsFs.kind(path)
            }
            fn read_dir(&self, path: &Path) -> std::io::Result<Vec<DirEntry>> {
                if self.0.fetch_add(1, Ordering::Relaxed) >= 1_000 {
                    return Err(std::io::Error::other("too many listings"));
                }
                opentide_workspace::OsFs.read_dir(path)
            }
            fn resolve(&self, path: &Path) -> PathBuf {
                opentide_workspace::OsFs.resolve(path)
            }
        }

        let dir = tempfile::tempdir().unwrap();
        let rules = dir.path().join("objects/rules");
        std::fs::create_dir_all(rules.join("sub")).unwrap();
        std::fs::write(rules.join("a.yaml"), "name: a\n").unwrap();
        std::fs::write(rules.join("sub/b.yaml"), "name: b\n").unwrap();
        std::os::unix::fs::symlink(".", rules.join("one")).unwrap();
        std::os::unix::fs::symlink(".", rules.join("two")).unwrap();
        let fs = Counted(AtomicUsize::new(0));
        let scope = local_scope(&fs, &rules, "objects/rules");
        assert_eq!(
            fs.0.load(Ordering::Relaxed),
            2,
            "the rules folder and sub are listed, the links are not"
        );
        assert_eq!(scope.files, [rules.join("a.yaml")]);
        assert_eq!(scope.nested, ["objects/rules/sub/b.yaml"]);
    }

    /// #3489: a file read twice through one cache is read and parsed once,
    /// and a file that does not read keeps its problem.
    #[test]
    fn a_cache_reads_each_file_once() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        use opentide_workspace::fs::{DirEntry, EntryKind};

        struct Counted(AtomicUsize);
        impl FileSystem for Counted {
            fn read(&self, path: &Path) -> std::io::Result<Vec<u8>> {
                self.0.fetch_add(1, Ordering::Relaxed);
                opentide_workspace::OsFs.read(path)
            }
            fn kind(&self, path: &Path) -> std::io::Result<EntryKind> {
                opentide_workspace::OsFs.kind(path)
            }
            fn read_dir(&self, path: &Path) -> std::io::Result<Vec<DirEntry>> {
                opentide_workspace::OsFs.read_dir(path)
            }
            fn resolve(&self, path: &Path) -> PathBuf {
                opentide_workspace::OsFs.resolve(path)
            }
        }

        let dir = tempfile::tempdir().unwrap();
        let good = dir.path().join("a.yaml");
        let missing = dir.path().join("gone.yaml");
        std::fs::write(&good, "name: a\n").unwrap();
        let fs = Counted(AtomicUsize::new(0));
        let cache = ReadCache::default();
        assert!(cache.read(&fs, &good).is_ok());
        assert!(cache.read(&fs, &good).is_ok());
        assert_eq!(fs.0.load(Ordering::Relaxed), 1, "the second read is cached");
        let first = cache.read(&fs, &missing);
        assert!(matches!(first, Err(ObjectFileProblem::Unreadable(_))));
        assert_eq!(cache.read(&fs, &missing), first);
        assert_eq!(fs.0.load(Ordering::Relaxed), 2, "a failure is cached too");
    }

    /// A rule with no recorded id on a tenant of a platform that adopts plans
    /// `adopt` for a create; a disable or a delete keeps its action, which
    /// drift and verification key on; nothing else changes.
    #[test]
    fn a_rule_with_no_id_on_an_adopting_platform_plans_adopt() {
        let asked = std::cell::Cell::new(0);
        let none = || {
            asked.set(asked.get() + 1);
            None
        };
        let some = || Some("42".to_owned());
        assert_eq!(adopting("create", true, true, &none), "adopt");
        assert_eq!(adopting("create", true, true, &some), "create");
        assert_eq!(adopting("create", false, true, &none), "create");
        assert_eq!(adopting("create", true, false, &none), "create");
        assert_eq!(asked.replace(0), 1);
        // The id is read only once the rest says adopt.
        for action in ["update", "upsert", "disable", "delete"] {
            assert_eq!(adopting(action, true, true, &none), action, "{action}");
        }
        assert_eq!(asked.get(), 0);
    }

    /// `adopt` is counted, and named in the plan's message only when a plan
    /// has one; the JSON summary always has it (stable keys).
    #[test]
    fn a_plan_names_adopt_only_when_it_has_one() {
        let change = |action: &'static str, fails: bool| Change {
            platform: "sentinel_one".into(),
            tenant: Some("lab".into()),
            uuid: "u".into(),
            name: "n".into(),
            status: "STAGING".into(),
            action,
            fails,
            retired: false,
            deselected: false,
        };
        let without = [change("create", false)];
        assert_eq!(
            message(&without),
            "Plan: 1 to create, 0 to update, 0 to disable, 0 to delete"
        );
        assert_eq!(summary(&without, 1, 1).get("adopt"), Some(&Json::Int(0)));
        assert_eq!(tally(&without)["adopt"], 0);
        let with = [
            change("adopt", false),
            change("adopt", false),
            change("adopt", true),
            change("create", false),
        ];
        assert_eq!(
            message(&with),
            "Plan: 1 to create, 0 to update, 0 to disable, 0 to delete, 2 to create or adopt, \
             1 would fail"
        );
        assert_eq!(summary(&with, 1, 1).get("adopt"), Some(&Json::Int(2)));
        assert_eq!(summary(&with, 1, 1).get("create"), Some(&Json::Int(1)));
        assert_eq!(tally(&with)["adopt"], 2);
    }

    /// The text of every event logged while `run` runs.
    fn logged<T>(run: impl FnOnce() -> T) -> (T, Vec<String>) {
        use std::sync::{Arc, Mutex};

        #[derive(Clone, Default)]
        struct Events(Arc<Mutex<Vec<String>>>);
        impl tracing::Subscriber for Events {
            fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
                true
            }
            fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
                tracing::span::Id::from_u64(1)
            }
            fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
            fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
            fn event(&self, event: &tracing::Event<'_>) {
                struct Text(String);
                impl tracing::field::Visit for Text {
                    fn record_debug(
                        &mut self,
                        field: &tracing::field::Field,
                        value: &dyn std::fmt::Debug,
                    ) {
                        self.0.push_str(&format!("{}={value:?} ", field.name()));
                    }
                }
                let mut text = Text(String::new());
                event.record(&mut text);
                self.0.lock().unwrap().push(text.0);
            }
            fn enter(&self, _: &tracing::span::Id) {}
            fn exit(&self, _: &tracing::span::Id) {}
        }

        let events = Events::default();
        let out = tracing::subscriber::with_default(events.clone(), run);
        let text = events.0.lock().unwrap().clone();
        (out, text)
    }

    /// A RELEASE run of the rule files `rules` on Sentinel, `INERT` rules
    /// being DRAFT and `UNIVERSAL` ones LIVE.
    fn selected(rules: &[&str], nested: &[&str], log: bool) -> (Selection, Vec<String>) {
        let fs = opentide_workspace::MemoryFs::new();
        let mut scope = Scope::default();
        for (n, text) in rules.iter().enumerate() {
            let path = PathBuf::from(format!("/ws/objects/rules/{n}.yaml"));
            fs.write(&path, *text);
            scope.files.push(path);
        }
        scope.nested = nested.iter().map(|name| (*name).to_owned()).collect();
        let statuses = Statuses(
            vec![("DRAFT".to_owned(), Inert), ("LIVE".to_owned(), Universal)],
            None,
        );
        let enabled = ["sentinel".to_owned()];
        let read = |path: &Path| read_object_file(&fs, path);
        logged(|| {
            select(
                &statuses,
                &scope,
                &read,
                &SelectOptions {
                    runs: &[Release],
                    wide: false,
                    keep_deprecated: false,
                    enabled: &enabled,
                    folder: "objects/rules",
                    log,
                },
            )
            .unwrap()
        })
    }

    const LIVE: &str = "configurations: {sentinel: {status: LIVE}}\n";

    /// A top-level `uuid` is the rule's, whatever `metadata.uuid` says.
    #[test]
    fn a_top_level_uuid_comes_before_the_metadatas() {
        let rule = format!("name: a\nuuid: top\nmetadata: {{uuid: below}}\n{LIVE}");
        let (selection, _) = selected(&[&rule], &[], false);
        assert_eq!(selection.platforms["sentinel"], ["top"]);
    }

    /// A name that is not text is named as it is written.
    #[test]
    fn a_name_that_is_a_number_is_named_as_written() {
        let rule = "name: 42\nuuid: u\nconfigurations: {sentinel: {status: DRAFT}}\n";
        let (selection, _) = selected(&[rule], &[], false);
        assert_eq!(selection.skipped[0].rule, "42");
    }

    /// The warning for a block no run strategy deploys says so: no run.
    #[test]
    fn a_status_no_run_deploys_is_logged_as_deployed_by_no_run() {
        let rule = "name: a\nuuid: u\nconfigurations: {sentinel: {status: DRAFT}}\n";
        let (_, events) = selected(&[rule], &[], true);
        let skipped: Vec<&String> = events
            .iter()
            .filter(|event| event.contains("rule_skipped_for_strategy"))
            .collect();
        assert_eq!(skipped.len(), 1, "{events:?}");
        assert!(skipped[0].contains("deployed_by=\"no run\""), "{skipped:?}");
        let (_, quiet) = selected(&[rule], &[], false);
        assert_eq!(quiet, Vec::<String>::new());
    }

    /// A rule with a vendor id on it is logged with the key that carries it.
    #[test]
    fn a_vendor_id_on_a_rule_is_logged_with_its_key() {
        let held = "name: a\nuuid: held\n\
                    configurations: {sentinel: {status: LIVE, rule_id: 7, rule_id_bundle: 8}}\n";
        let other = format!("name: b\nuuid: other\n{LIVE}");
        let (_, events) = selected(&[held, &other], &[], true);
        let refused: Vec<&String> = events
            .iter()
            .filter(|event| event.contains("code=\"external_id_in_rule\""))
            .collect();
        assert_eq!(refused.len(), 1, "{events:?}");
        assert!(
            refused[0].contains(
                "rule held still carries vendor ids on the rule (configurations.sentinel.rule_id, \
                 configurations.sentinel.rule_id_bundle); deploy reads them only from .opentide/states/deployment/"
            ),
            "{refused:?}"
        );
        let (selection, quiet) = selected(&[held, &other], &[], false);
        assert_eq!(selection.refused, ["held"]);
        assert_eq!(quiet, Vec::<String>::new());
    }

    /// Rule files in subfolders are counted and named in the log.
    #[test]
    fn nested_rule_files_are_logged_with_their_count() {
        let nested = ["objects/rules/sub/a.yaml", "objects/rules/sub/b.yaml"];
        let (_, events) = selected(&[], &nested, true);
        assert_eq!(events.len(), 1, "{events:?}");
        for part in [
            "deploy_nested_rules_skipped",
            "count=2",
            "objects/rules/sub/a.yaml",
            "objects/rules/sub/b.yaml",
        ] {
            assert!(events[0].contains(part), "{part}: {events:?}");
        }
        let (selection, quiet) = selected(&[], &nested, false);
        assert_eq!(selection.warnings.len(), 1);
        assert_eq!(quiet, Vec::<String>::new());
    }

    /// A state shard that names a platform which stores no ids is not used,
    /// for any platform in it.
    #[test]
    fn a_shard_naming_a_platform_without_ids_is_unusable() {
        const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        let fs = opentide_workspace::MemoryFs::new();
        let shard = |platforms: &str| {
            fs.write(
                format!("/ws/.opentide/states/deployment/{UUID}.json"),
                format!(
                    r#"{{"schema":"deployment.state::1.0","object_uuid":"{UUID}","platforms":{{{platforms}}}}}"#
                ),
            );
        };
        let id = || state_id(&fs, Path::new("/ws"), UUID, "crowdstrike", "lab");
        shard(r#""crowdstrike":{"lab":"1"}"#);
        assert_eq!(id().as_deref(), Some("1"));
        shard(r#""crowdstrike":{"lab":"1"},"sentinel":{"lab":"2"}"#);
        assert_eq!(id(), None);
    }

    /// A rules folder whose listing names a file twice (a folder changed while
    /// it was read) selects the file once.
    #[test]
    fn a_name_listed_twice_is_one_rule_file() {
        use opentide_workspace::fs::{DirEntry, EntryKind};

        struct Twice;
        impl FileSystem for Twice {
            fn read(&self, _: &Path) -> std::io::Result<Vec<u8>> {
                Ok(b"name: a\n".to_vec())
            }
            fn kind(&self, path: &Path) -> std::io::Result<EntryKind> {
                Ok(if path.ends_with("a.yaml") {
                    EntryKind::File
                } else {
                    EntryKind::Dir
                })
            }
            fn read_dir(&self, _: &Path) -> std::io::Result<Vec<DirEntry>> {
                let entry = DirEntry {
                    name: "a.yaml".to_owned(),
                    file_name: "a.yaml".into(),
                    kind: EntryKind::File,
                    symlink: false,
                };
                Ok(vec![entry.clone(), entry])
            }
            fn resolve(&self, path: &Path) -> PathBuf {
                path.to_path_buf()
            }
        }

        let rules = Path::new("/ws/objects/rules");
        let scope = local_scope(&Twice, rules, "objects/rules");
        assert_eq!(scope.files, [rules.join("a.yaml")]);
        assert!(scope.nested.is_empty());
    }
}

#[cfg(test)]
mod bound_id_tests {
    use opentide_workspace::OsFs;
    use opentide_workspace::state::inflight::{Change, DeploymentRecord, Forge};
    use opentide_workspace::state::shard::{ExternalId, Shard};

    use super::bound_id;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    /// The shard's id wins; the record's is read only for a run that
    /// records, and only where the shard has none.
    #[test]
    fn the_record_is_read_after_the_shard_and_only_when_asked() {
        let dir = tempfile::tempdir().unwrap();
        let ws = dir.path();
        let id = |tenant: &str, records: bool| {
            bound_id(&OsFs, ws, UUID, "sentinel_one", tenant, records)
        };
        assert_eq!(id("lab", true), None);
        let mut record = DeploymentRecord::load(&OsFs, ws, UUID).unwrap();
        let change = Change {
            forge: Forge::GitLab,
            number: 3,
            url: "https://gitlab.com/o/r/-/merge_requests/3".to_owned(),
            version: Some(2),
            recorded_at: "2026-12-21T10:15:00+00:00".to_owned(),
            merged: false,
        };
        record
            .bind("sentinel_one", "lab", &ExternalId::Int(41), change)
            .unwrap();
        record.save(&OsFs).unwrap();
        assert_eq!(id("lab", true).as_deref(), Some("41"));
        assert_eq!(id("lab", false), None);
        assert_eq!(id("other", true), None);
        let mut shard = Shard::load(&OsFs, ws, UUID).unwrap();
        shard
            .set("sentinel_one", "lab", &ExternalId::Int(7))
            .unwrap();
        shard.save(&OsFs).unwrap();
        assert_eq!(id("lab", true).as_deref(), Some("7"));
        assert_eq!(id("lab", false).as_deref(), Some("7"));
    }
}
