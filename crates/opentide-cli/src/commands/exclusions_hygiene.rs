//! `opentide exclusions hygiene`: the nightly job of the exclusions
//! (specifications `specs/exclusions.md`, "The hygiene job").
//!
//! In this order: **re-arm** (`--rearm`), a narrowed `RELEASE` deploy
//! ([`super::deploy_send`]) of every (rule, platform, tenant) whose record of
//! applied exclusions differs from the entries that apply today; **warn**, the
//! entries near or past their `expires`; **clean up** (`--remove-expired`), the
//! expired entries deleted from the rule files and `exclusions.toml`
//! ([`opentide_schema::migration::expired`]); and **report**. Without the two
//! flags nothing is written anywhere. `--unused` adds the entries that removed
//! nothing, measured on the tenants (`exclusions_unused`).
//!
//! The command opens no issue and no pull request: the pipeline
//! `opentide setup ci --exclusions` writes does, with the forge's own token, as
//! the drift job does.
//!
//! Verus: out of scope (rule 4): a command's I/O, over the workspace's files, its tenants and the deploy.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use opentide_compile::config::Tenant as ConfigTenant;
use opentide_compile::exclusions::{self as compiled, hygiene};
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Owned, dry_run, plan};
use opentide_connectors::Registry;
use opentide_core::codes::EXCLUSION_STATE_UNREADABLE;
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::Workspace;
use opentide_workspace::state::exclusions::{Applied, Record, STATE_DIR};

use super::deploy_send::{self, Lines};
use super::drift::{self, markdown::code};
use super::exclusions_unused::{self, Unused};
use super::result::{ExitCode, Status};
use super::{Block, Report, placement};
use crate::env::Env;
use crate::envelope::Failure;
use crate::json::{Json, Object};
use crate::render::text::Text;

/// The command path.
pub const COMMAND: &str = "exclusions hygiene";

/// `status` and the start of `failure.code` of a run that found a stale target
/// and did not re-arm.
pub const STALE: &str = "stale";
/// `status` of a run in which some re-arm failed.
pub const REARM_FAILED: &str = "rearm_failed";
/// `status` of a run that could not judge: usage, configuration, a record that
/// does not read. No re-arm is made.
pub const ERROR: &str = "error";

/// `failure.code` of [`STALE`].
pub const EXCLUSIONS_STALE: &str = "exclusions_stale";
/// `failure.code` of [`REARM_FAILED`].
pub const EXCLUSIONS_REARM_FAILED: &str = "exclusions_rearm_failed";
/// The first line of the Markdown report: the issue the pipeline keeps is found
/// by it.
pub const MARKER: &str = opentide_compile::ci::EXCLUSIONS_MARKER;

/// The command's arguments.
#[derive(Clone, Debug, Default)]
pub struct Args {
    /// `--rearm`: deploy every stale target.
    pub rearm: bool,
    /// `--allow-bulk`: let a re-arm change more than `max_changed_rules`.
    pub allow_bulk: bool,
    /// `--remove-expired`: delete the expired entries from the files.
    pub remove_expired: bool,
    /// `--forget <platform>/<tenant>/<rule uuid>`: drop from the record the
    /// expired entries of a target no deploy reaches, once a person removed
    /// them on the tenant.
    pub forget: Vec<String>,
    /// `--unused <window>`: list the entries that removed nothing over it.
    pub unused: Option<String>,
    /// `--format`: `text` (default), `markdown` or `json` (the report alone).
    pub format: Option<String>,
    /// `--output`: where `--format`'s report is written instead of stdout.
    pub output: Option<String>,
}

/// What the command reads besides its arguments.
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// `--proxy`.
    pub proxy: Option<&'a str>,
    /// The running opentide's version, for the report's footer.
    pub version: &'a str,
    /// Whether Ctrl-C was pressed.
    pub interrupted: &'a (dyn Fn() -> bool + Sync),
    /// The run's time: its UTC date is read once, here.
    pub now: jiff::Timestamp,
    /// Where a re-arm's lines go.
    pub lines: Lines,
    /// `--debug`.
    pub debug: bool,
}

impl std::fmt::Debug for Context<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Context")
            .field("repo", &self.repo)
            .field("cwd", &self.cwd)
            .finish_non_exhaustive()
    }
}

/// What came of one target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Outcome {
    /// Stale, and no re-arm was asked.
    Stale,
    /// Deployed by this run.
    Rearmed,
    /// The re-arm failed.
    Failed,
    /// Holds an expired entry that a `RELEASE` deploy must not reach: the rule
    /// is not one it deploys there, or the tenant no longer holds it.
    Left,
}

impl Outcome {
    const fn as_str(self) -> &'static str {
        match self {
            Outcome::Stale => "stale",
            Outcome::Rearmed => "rearmed",
            Outcome::Failed => "failed",
            Outcome::Left => "left",
        }
    }
}

/// One stale (rule, platform, tenant).
#[derive(Clone, Debug)]
struct Target {
    platform: String,
    tenant: String,
    uuid: String,
    rule: String,
    result: Outcome,
    differences: Vec<(String, hygiene::Change)>,
    error: Option<String>,
    /// Whether no `RELEASE` deploy can reach it, so `--forget` is how it
    /// clears.
    forgettable: bool,
}

impl Target {
    fn key(&self) -> (String, String, String) {
        (
            self.platform.clone(),
            self.tenant.clone(),
            self.uuid.clone(),
        )
    }

    fn json(&self) -> Json {
        let mut row = Object::new();
        row.insert("platform".into(), self.platform.as_str().into());
        row.insert("tenant".into(), self.tenant.as_str().into());
        row.insert("uuid".into(), self.uuid.as_str().into());
        row.insert("rule".into(), self.rule.as_str().into());
        row.insert("result".into(), self.result.as_str().into());
        row.insert(
            "differences".into(),
            Json::Array(
                self.differences
                    .iter()
                    .map(|(name, change)| {
                        Json::object([
                            ("name", Json::str(name)),
                            ("change", Json::str(change.as_str())),
                        ])
                    })
                    .collect(),
            ),
        );
        if let Some(error) = &self.error {
            row.insert("error".into(), error.as_str().into());
        }
        Json::Object(row)
    }
}

/// What the run found and did.
#[derive(Debug, Default)]
struct Findings {
    targets: Vec<Target>,
    warned: hygiene::Warned,
    /// `--remove-expired`: the entries removed, by file.
    removed: Option<Vec<(String, Vec<String>)>>,
    /// `--forget`: the entries dropped from the records, by target.
    forgotten: Vec<(String, Vec<String>)>,
    /// `--unused`: what the backtest found, when it ran.
    unused: Option<Unused>,
}

impl Findings {
    fn of(&self, result: Outcome) -> usize {
        self.targets.iter().filter(|t| t.result == result).count()
    }

    /// The entries `--unused` found to have removed nothing.
    fn candidates(&self) -> impl Iterator<Item = &hygiene::Entry> {
        self.unused.iter().flat_map(|unused| &unused.entries)
    }

    /// Whether the job's issue stays open: an entry to renew or remove, or a
    /// target the job could not bring up to date.
    fn open_issue(&self) -> bool {
        !self.warned.expiring.is_empty()
            || !self.warned.over_lifetime.is_empty()
            || self.candidates().next().is_some()
            || self.targets.iter().any(|t| t.result != Outcome::Rearmed)
    }
}

/// Runs `opentide exclusions hygiene`.
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    let environment = opentide_connectors::Environment::from_pairs(cx.env.iter());
    run_with(args, cx, &crate::plugins::registry(&environment))
}

/// [`run`] over the platforms of `registry` (the built-in ones, or a test's
/// scripted ones).
pub fn run_with(args: &Args, cx: &Context<'_>, registry: &Registry) -> Report {
    match judged(args, cx, registry) {
        Ok(report) => report,
        Err(report) => as_error(*report),
    }
}

/// A report of a run that could not judge: status `error`, exit 2.
fn as_error(mut report: Report) -> Report {
    report.outcome.exit_code = ExitCode::Usage;
    report.outcome.status = Status::Other(ERROR.to_owned());
    report
}

pub(super) fn refused(command: &str, code: &str, message: impl Into<String>) -> Box<Report> {
    Box::new(Report::failed(
        command,
        ExitCode::Usage,
        Failure::new(code, message.into()),
    ))
}

fn usage_error(args: &Args) -> Option<Report> {
    if let Some(format) = args.format.as_deref()
        && !drift::FORMATS.contains(&format)
    {
        return Some(Report::usage(
            COMMAND,
            format!(
                "--format must be one of {}, not {format}",
                drift::FORMATS.join(", ")
            ),
            "usage_invalid_choice",
            "--format",
            Some(format),
            &drift::FORMATS,
        ));
    }
    if args.allow_bulk && !args.rearm {
        return Some(Report::usage(
            COMMAND,
            "--allow-bulk lets a re-arm change many rules: give --rearm with it",
            "usage_conflicting_options",
            "--allow-bulk",
            None,
            &[],
        ));
    }
    args.unused.as_deref().and_then(exclusions_unused::check)
}

/// The workspace of an `opentide exclusions` run, or why it cannot be judged.
pub(super) fn open(
    command: &str,
    repo: Option<&str>,
    env: &Env,
    cwd: &Path,
    now: jiff::Timestamp,
) -> Result<(Workspace, Owned), Box<Report>> {
    let (_, options) = placement(repo, env, cwd);
    if let Some(report) = super::no_workspace(command, repo, env, cwd) {
        return Err(Box::new(report));
    }
    let workspace = super::open_for(command, options)?;
    let owned =
        judged_by(&workspace, now).map_err(|(code, message)| refused(command, &code, message))?;
    Ok((workspace, owned))
}

/// What judges the exclusions of `workspace` on the date of `now`, or the
/// code and message of why nothing does.
pub(crate) fn judged_by(
    workspace: &Workspace,
    now: jiff::Timestamp,
) -> Result<Owned, (String, String)> {
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .map_err(|error| (error.code().to_owned(), error.to_string()))?
    .with_today(compiled::day(now));
    if let Some(fault) = owned.config.exclusions.fault() {
        return Err((opentide_core::codes::EXCLUSION_INVALID.to_owned(), fault));
    }
    Ok(owned)
}

/// Every record of applied exclusions, by rule UUID. One that does not read
/// stops the run: what a tenant holds would be a guess.
pub(crate) fn records(root: &Path) -> Result<BTreeMap<String, Record>, String> {
    let unreadable = |file: &str, why: &dyn std::fmt::Display| {
        format!(
            "{STATE_DIR}/{file} does not read: {why}. Restore it from git, or delete it so that \
             the next run re-arms its rule"
        )
    };
    let folder = root.join(STATE_DIR);
    let entries = match opentide_workspace::fs::list(&folder) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(BTreeMap::new()),
        Err(error) => return Err(unreadable("", &error)),
    };
    let mut found = BTreeMap::new();
    for entry in entries {
        let path = entry.into_path();
        let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        let Some(uuid) = name.strip_suffix(".json") else {
            continue;
        };
        let bytes = std::fs::read(&path).map_err(|error| unreadable(name, &error))?;
        let record = Record::parse(&bytes, uuid).map_err(|error| unreadable(name, &error))?;
        found.insert(uuid.to_owned(), record);
    }
    Ok(found)
}

/// The rules a deploy would send: the files directly in the rules folder.
pub(crate) fn deployable(workspace: &Workspace) -> Vec<(String, PathBuf, opentide_compile::Rule)> {
    let (folder, _) = dry_run::rules_folder(workspace);
    let mut rules: Vec<(String, PathBuf, opentide_compile::Rule)> = workspace
        .index()
        .rules()
        .filter(|object| object.path.parent() == Some(folder.as_path()))
        .filter_map(|object| {
            let file = object
                .path
                .strip_prefix(workspace.root())
                .map(opentide_workspace::index::posix)
                .ok();
            let rule = opentide_compile::Rule::new(object.root()?, file);
            Some((rule.uuid.clone(), object.path.clone(), rule))
        })
        .collect();
    rules.sort_by(|a, b| a.1.cmp(&b.1));
    rules
}

/// What no `RELEASE` deploy reaches (`reached`) and still holds an expired
/// entry. A tenant that is no longer configured, or takes no `RELEASE` run, is
/// not the job's to change.
fn unreached(
    owned: &Owned,
    records: &BTreeMap<String, Record>,
    platforms: &[String],
    reached: &BTreeSet<(String, String, String)>,
    unjudged: &BTreeSet<(String, String)>,
    names: &BTreeMap<&str, &str>,
) -> Vec<Target> {
    let today = owned.today;
    let mut targets = Vec::new();
    for (uuid, record) in records {
        for (platform, tenants) in &record.platforms {
            if !platforms.contains(platform) {
                continue;
            }
            for table in plan::tenants(&owned.config, &PlatformKey::new(platform)) {
                let tenant = plan::Tenant::from_config(table);
                if !tenant.accepts(StatusStrategy::Release, &[StatusStrategy::Release])
                    || reached.contains(&(platform.clone(), tenant.name.clone(), uuid.clone()))
                {
                    continue;
                }
                let applied = tenants
                    .get(tenant.name.trim())
                    .map_or(&[][..], Vec::as_slice);
                let differences: Vec<(String, hygiene::Change)> = applied
                    .iter()
                    .filter(|entry| {
                        entry
                            .expires
                            .as_deref()
                            .is_some_and(|e| hygiene::days_left(e, today) < Some(0))
                    })
                    .map(|entry| (entry.name.clone(), hygiene::Change::Expired))
                    .collect();
                if differences.is_empty() {
                    continue;
                }
                // A rule whose tenants could not be worked out may still be
                // one a deploy reaches: nothing of it is to forget.
                let forgettable = !unjudged.contains(&(platform.clone(), uuid.clone()));
                let mut error = "no RELEASE deploy reaches it: the rule is not one a RELEASE run \
                                 sends to this tenant. Remove the exclusion there by hand"
                    .to_owned();
                if forgettable {
                    error.push_str(&format!(
                        ", then run opentide exclusions hygiene --forget \
                         \"{platform}/{}/{uuid}\" and commit the record",
                        tenant.name
                    ));
                }
                targets.push(Target {
                    platform: platform.clone(),
                    tenant: tenant.name,
                    uuid: uuid.clone(),
                    rule: names.get(uuid.as_str()).copied().unwrap_or(uuid).to_owned(),
                    result: Outcome::Left,
                    differences,
                    error: Some(error),
                    forgettable,
                });
            }
        }
    }
    targets
}

/// Drops from the records the expired entries of each target `named`
/// (`<platform>/<tenant>/<rule uuid>`), which must be one of `findings` that no
/// deploy reaches: a record a deploy can still correct is the deploy's to
/// write. Every name is checked before any record is written.
fn forget(
    named: &[String],
    root: &Path,
    records: &BTreeMap<String, Record>,
    findings: &mut Findings,
) -> Result<(), Box<Report>> {
    let mut chosen = BTreeSet::new();
    for name in named {
        let parts = name.split_once('/').and_then(|(platform, rest)| {
            let (tenant, uuid) = rest.rsplit_once('/')?;
            Some((platform, tenant, uuid))
        });
        let at = parts.and_then(|(platform, tenant, uuid)| {
            findings.targets.iter().position(|target| {
                target.forgettable
                    && target.platform == platform
                    && target.tenant == tenant
                    && target.uuid == uuid
            })
        });
        let Some(at) = at else {
            return Err(Box::new(Report::usage(
                COMMAND,
                format!(
                    "--forget {name}: not a target that holds an expired exclusion no RELEASE \
                     deploy reaches. Give <platform>/<tenant>/<rule uuid> as the report names one"
                ),
                "usage_invalid_value",
                "--forget",
                Some(name),
                &[],
            )));
        };
        chosen.insert(at);
    }
    for &at in &chosen {
        let target = &findings.targets[at];
        let Some(record) = records.get(&target.uuid) else {
            continue;
        };
        let expired = |entry: &Applied| {
            target
                .differences
                .iter()
                .any(|(name, _)| *name == entry.name)
        };
        let kept = record
            .get(&target.platform, &target.tenant)
            .iter()
            .filter(|entry| !expired(entry))
            .cloned()
            .collect();
        opentide_workspace::state::exclusions::write(
            &opentide_workspace::fs::OsFs,
            root,
            &target.uuid,
            &target.platform,
            &target.tenant,
            kept,
        )
        .map_err(|error| refused(COMMAND, "command_failed", error.to_string()))?;
        findings.forgotten.push((
            format!("{}/{}/{}", target.platform, target.tenant, target.uuid),
            target
                .differences
                .iter()
                .map(|(name, _)| name.clone())
                .collect(),
        ));
    }
    let mut at = 0;
    findings.targets.retain(|_| {
        at += 1;
        !chosen.contains(&(at - 1))
    });
    Ok(())
}

/// How what `tenant` holds differs from what applies to it today, or why the
/// entries do not compile.
fn judge(
    cx: &opentide_compile::Context<'_>,
    rule: &opentide_compile::rule::Rule,
    platform: PlatformId,
    tenant: &str,
    recorded: &[Applied],
    today: jiff::civil::Date,
) -> (Vec<(String, hygiene::Change)>, Option<String>) {
    match compiled::compiled_block(cx, rule, platform, tenant) {
        Ok(entries) => (
            hygiene::differences(recorded, &hygiene::applied(entries), today),
            None,
        ),
        Err(findings) => {
            let messages: Vec<String> = findings.into_iter().map(|f| f.message).collect();
            (Vec::new(), Some(messages.join("; ")))
        }
    }
}

/// The stale targets: each tenant a `RELEASE` deploy sends a rule to whose
/// record differs from what applies today, then each recorded expired entry
/// that no such deploy reaches.
fn stale(
    workspace: &Workspace,
    owned: &Owned,
    records: &BTreeMap<String, Record>,
    warnings: &mut Vec<String>,
) -> Vec<Target> {
    let rules = deployable(workspace);
    let names: BTreeMap<&str, &str> = rules
        .iter()
        .map(|(uuid, _, rule)| (uuid.as_str(), rule.name.as_str()))
        .collect();
    let cx = owned.context(workspace.index());
    let today = owned.today;
    let mut targets = Vec::new();
    let mut reached: BTreeSet<(String, String, String)> = BTreeSet::new();
    let mut unjudged: BTreeSet<(String, String)> = BTreeSet::new();
    let platforms = plan::enabled_with(&owned.config, &crate::plugins::plugin_ids());
    for platform in &platforms {
        let Some(id) = PlatformId::parse(platform) else {
            continue;
        };
        let tables: Vec<&ConfigTenant> = plan::tenants(&owned.config, &PlatformKey::new(platform))
            .iter()
            .collect();
        for (uuid, _, rule) in &rules {
            if rule.block(platform).is_none() {
                continue;
            }
            let batches = super::validate_live::block_strategy(rule, platform, &cx).and_then(
                |(_, strategy)| {
                    if strategy == StatusStrategy::Deletion {
                        return Ok(Vec::new());
                    }
                    super::validate_live::batches(
                        platform,
                        std::slice::from_ref(uuid),
                        &tables,
                        &[StatusStrategy::Release],
                        false,
                        workspace,
                        &cx,
                    )
                },
            );
            let batches = match batches {
                Ok(batches) => batches,
                Err(error) => {
                    unjudged.insert((platform.clone(), uuid.clone()));
                    warnings.push(format!(
                        "{}: its exclusions were not judged: {error}",
                        rule.name
                    ));
                    continue;
                }
            };
            for batch in batches {
                let tenant = batch.tenant.name;
                reached.insert((platform.clone(), tenant.clone(), uuid.clone()));
                let Some(sent) = batch.rules.first() else {
                    continue;
                };
                let recorded = records
                    .get(uuid)
                    .map_or(&[][..], |record| record.get(platform, &tenant));
                let (differences, error) = judge(&cx, &sent.rule, id, &tenant, recorded, today);
                if differences.is_empty() && error.is_none() {
                    continue;
                }
                targets.push(Target {
                    platform: platform.clone(),
                    tenant,
                    uuid: uuid.clone(),
                    rule: rule.name.clone(),
                    result: Outcome::Stale,
                    differences,
                    error,
                    forgettable: false,
                });
            }
        }
    }
    targets.extend(unreached(
        owned, records, &platforms, &reached, &unjudged, &names,
    ));
    targets.sort_by_key(Target::key);
    targets
}

/// Sorts the `pending` targets by what the read-back found: those the tenant
/// holds, grouped by the tenant to deploy, and the others marked `left` or
/// `failed`.
fn held(
    comparison: &drift::Comparison,
    targets: &mut [Target],
    pending: Vec<usize>,
) -> IndexMap<(String, String), Vec<usize>> {
    let mut groups: IndexMap<(String, String), Vec<usize>> = IndexMap::new();
    for at in pending {
        let target = &mut targets[at];
        let found = comparison.findings.iter().find(|finding| {
            finding.expected.kind == drift::RULE
                && finding.expected.platform == target.platform
                && finding.expected.tenant == target.tenant
                && finding.expected.uuid == target.uuid
        });
        let reason = found.and_then(|finding| finding.reason.clone());
        match found.map(|finding| finding.state) {
            Some("in_sync" | "drifted" | "inflight" | "lingering") => groups
                .entry((target.platform.clone(), target.tenant.clone()))
                .or_default()
                .push(at),
            Some("missing" | "not_deployed") => {
                target.result = Outcome::Left;
                target.error = Some(
                    "the tenant does not hold the rule, and a re-arm creates none: its next \
                     deploy applies the exclusions"
                        .to_owned(),
                );
            }
            _ => {
                target.result = Outcome::Failed;
                target.error =
                    target.error.take().or(reason).or_else(|| {
                        Some("the rule could not be read back from the tenant".to_owned())
                    });
            }
        }
    }
    groups
}

/// Deploys the stale targets, one narrowed `RELEASE` deploy per tenant. A rule
/// the tenant does not hold is left: a re-arm makes no create.
fn rearm(
    args: &Args,
    cx: &Context<'_>,
    registry: &Registry,
    targets: &mut [Target],
    warnings: &mut Vec<String>,
) -> Result<(), Box<Report>> {
    let pending: Vec<usize> = (0..targets.len())
        .filter(|at| targets[*at].result == Outcome::Stale)
        .collect();
    if pending.is_empty() {
        return Ok(());
    }
    let distinct = |of: fn(&Target) -> &String| {
        pending
            .iter()
            .map(|at| of(&targets[*at]).clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>()
    };
    let compare = drift::Args {
        platforms: distinct(|target| &target.platform),
        tenants: distinct(|target| &target.tenant),
        strategies: vec!["RELEASE".to_owned()],
        kinds: vec![drift::RULE.to_owned()],
        only: pending.iter().map(|at| targets[*at].key()).collect(),
        ..drift::Args::default()
    };
    let comparison = drift::compare(
        &compare,
        &drift::Context {
            repo: cx.repo,
            env: cx.env,
            cwd: cx.cwd,
            proxy: cx.proxy,
            version: cx.version,
            interrupted: cx.interrupted,
            now: cx.now,
        },
        registry,
    )
    .map_err(|mut report| {
        COMMAND.clone_into(&mut report.outcome.command);
        report
    })?;
    let groups = held(&comparison, targets, pending);
    warnings.extend(comparison.warnings);
    for ((platform, tenant), group) in groups {
        if (cx.interrupted)() {
            for at in group {
                targets[at].result = Outcome::Failed;
                targets[at].error = Some("the run was interrupted".to_owned());
            }
            continue;
        }
        let narrowed = deploy_send::Args {
            strategies: vec!["RELEASE".to_owned()],
            uuids: group.iter().map(|at| targets[*at].uuid.clone()).collect(),
            platform: Some(platform),
            tenants: vec![tenant.clone()],
            allow_bulk: args.allow_bulk,
            // Naming the rules also keeps status promotion off: a re-arm
            // never rewrites a rule file.
            ..deploy_send::Args::default()
        };
        let sent = deploy_send::run(
            &narrowed,
            &deploy_send::Context {
                repo: cx.repo,
                env: cx.env,
                cwd: cx.cwd,
                proxy: cx.proxy,
                interrupted: cx.interrupted,
                now: cx.now,
                registry,
                lines: cx.lines.clone(),
                debug: cx.debug,
            },
        );
        settle(targets, &group, &tenant, &sent);
    }
    Ok(())
}

/// What the deploy's rows say of each target of `group`.
fn settle(targets: &mut [Target], group: &[usize], tenant: &str, sent: &deploy_send::Sent) {
    let empty = Vec::new();
    let rows = sent
        .result
        .get("results")
        .and_then(Json::as_array)
        .unwrap_or(&empty);
    for at in group {
        let target = &mut targets[*at];
        let text = |row: &Json, key: &str| row.get(key).and_then(Json::as_str).map(str::to_owned);
        let own: Vec<&Json> = rows
            .iter()
            .filter(|row| {
                row.get("tenant").and_then(Json::as_str) == Some(tenant)
                    && row.get("id").and_then(Json::as_str) == Some(&target.uuid)
            })
            .collect();
        let failed = own
            .iter()
            .find(|row| text(row, "status").as_deref() != Some("deployed"));
        if let Some(row) = failed {
            target.result = Outcome::Failed;
            target.error = text(row, "error")
                .or_else(|| text(row, "reason"))
                .or_else(|| Some("the deploy did not send it".to_owned()));
        } else if own.is_empty() {
            target.result = Outcome::Failed;
            target.error = sent
                .result
                .message
                .clone()
                .filter(|_| sent.result.exit != ExitCode::Success)
                .or_else(|| Some("the deploy sent nothing for it".to_owned()));
        } else {
            target.result = Outcome::Rearmed;
            target.error = None;
        }
    }
}

/// Every exclusion written, in the rules and in `exclusions.toml`, that is in
/// use (not `enabled: false`), each with the uuid of its rule.
fn entries(workspace: &Workspace, owned: &Owned) -> Vec<(Option<String>, hygiene::Entry)> {
    let mut found = Vec::new();
    for (uuid, _, rule) in deployable(workspace) {
        for platform in plan::enabled_with(&owned.config, &crate::plugins::plugin_ids()) {
            let Some(id) = PlatformId::parse(&platform) else {
                continue;
            };
            let written = rule
                .block(&platform)
                .and_then(|block| block.get("exclusions"))
                .filter(|written| !written.is_null());
            // A list that does not read is `validate`'s to report.
            for entry in compiled::read(written, id).unwrap_or_default() {
                if entry.enabled {
                    found.push((
                        Some(uuid.clone()),
                        hygiene::Entry {
                            owner: entry.owner,
                            expires: entry.expires,
                            name: entry.name,
                            rule: Some(rule.name.clone()),
                            platform: Some(platform.clone()),
                        },
                    ));
                }
            }
        }
    }
    for entry in &owned.config.exclusions.entries {
        if entry.enabled {
            found.push((
                None,
                hygiene::Entry {
                    owner: entry.owner.clone(),
                    expires: entry.expires.clone(),
                    name: entry.name.clone(),
                    rule: None,
                    platform: None,
                },
            ));
        }
    }
    found
}

/// Deletes the expired entries from the rule files and the workspace's
/// `exclusions.toml`. A file that cannot be edited is left and named.
fn remove_expired(
    workspace: &Workspace,
    today: jiff::civil::Date,
    warnings: &mut Vec<String>,
) -> Vec<(String, Vec<String>)> {
    use opentide_schema::migration::expired;
    let root = workspace.root();
    let own = root
        .join(".opentide/configurations")
        .join(opentide_schema::configuration::exclusions::FILE);
    let files = deployable(workspace)
        .into_iter()
        .map(|(_, path, _)| (path, true))
        .chain(own.is_file().then_some((own.clone(), false)));
    let mut changed = Vec::new();
    for (path, is_rule) in files {
        let shown = path
            .strip_prefix(root)
            .map_or_else(|_| path.clone(), Path::to_path_buf);
        let shown = opentide_workspace::index::posix(&shown);
        let edited = std::fs::read_to_string(&path)
            .map_err(|error| error.to_string())
            .and_then(|text| {
                let (bom, body) = match text.strip_prefix('\u{feff}') {
                    Some(body) => ("\u{feff}", body),
                    None => ("", text.as_str()),
                };
                let removed = if is_rule {
                    expired::rule(body, today)?
                } else {
                    expired::file(body, today)?
                };
                let Some(removed) = removed else {
                    return Ok(None);
                };
                opentide_workspace::fs::write_durable(&path, format!("{bom}{}", removed.text))
                    .map_err(|error| error.to_string())?;
                Ok(Some(
                    removed.entries.into_iter().map(|(_, name)| name).collect(),
                ))
            });
        match edited {
            Ok(Some(names)) => changed.push((shown, names)),
            Ok(None) => {}
            Err(error) => warnings.push(format!(
                "{shown}: its expired exclusions were not removed: {error}"
            )),
        }
    }
    changed
}

fn judged(args: &Args, cx: &Context<'_>, registry: &Registry) -> Result<Report, Box<Report>> {
    if let Some(usage) = usage_error(args) {
        return Err(Box::new(usage));
    }
    let (workspace, owned) = open(COMMAND, cx.repo, cx.env, cx.cwd, cx.now)?;
    let records = records(workspace.root())
        .map_err(|message| refused(COMMAND, EXCLUSION_STATE_UNREADABLE, message))?;
    let mut warnings = Vec::new();
    let written = entries(&workspace, &owned);
    let mut findings = Findings {
        targets: stale(&workspace, &owned, &records, &mut warnings),
        warned: hygiene::warned(
            written.iter().map(|(_, entry)| entry.clone()).collect(),
            owned.today,
            owned.config.exclusions.settings,
        ),
        removed: None,
        forgotten: Vec::new(),
        unused: None,
    };
    forget(&args.forget, workspace.root(), &records, &mut findings)?;
    if args.rearm {
        rearm(args, cx, registry, &mut findings.targets, &mut warnings)?;
    }
    // After the re-arm, which must not wait for it. A backtest that cannot run
    // changes nothing else of the job.
    if let Some(window) = &args.unused {
        match exclusions_unused::measure(window, cx, registry, &workspace, &owned, written) {
            Ok(unused) => findings.unused = Some(unused),
            Err(why) => warnings.push(format!(
                "--unused: what the exclusions removed was not measured: {why}"
            )),
        }
    }
    if args.remove_expired {
        findings.removed = Some(remove_expired(&workspace, owned.today, &mut warnings));
    }
    crate::app::release(workspace);
    let mut report = report(args, cx, &findings);
    report.warnings.extend(warnings);
    Ok(report)
}

/// The run's status, exit code, failure and message.
fn verdict(args: &Args, findings: &Findings) -> (Status, ExitCode, Option<Failure>, String) {
    let counted = |count: usize, one: &str| super::counted(count, one);
    let not_rearmed = findings.of(Outcome::Failed) + findings.of(Outcome::Left);
    if args.rearm && not_rearmed > 0 {
        let message = format!("{} could not be re-armed", counted(not_rearmed, "target"));
        return (
            Status::Other(REARM_FAILED.to_owned()),
            ExitCode::Failure,
            Some(Failure::new(EXCLUSIONS_REARM_FAILED, message.clone())),
            message,
        );
    }
    let stale = findings.targets.len();
    if !args.rearm && stale > 0 {
        let message = format!(
            "{} stale: run with --rearm to deploy the exclusions that apply today",
            counted(stale, "target")
        );
        return (
            Status::Other(STALE.to_owned()),
            ExitCode::Failure,
            Some(Failure::new(EXCLUSIONS_STALE, message.clone())),
            message,
        );
    }
    let message = match findings.of(Outcome::Rearmed) {
        0 => "No target is stale".to_owned(),
        rearmed => format!("{} re-armed", counted(rearmed, "target")),
    };
    (Status::Passed, ExitCode::Success, None, message)
}

fn entry_json(entry: &hygiene::Entry) -> Json {
    let optional = |value: &Option<String>| value.as_deref().map_or(Json::Null, Json::str);
    Json::object([
        ("name", Json::str(&entry.name)),
        ("owner", Json::str(&entry.owner)),
        ("expires", optional(&entry.expires)),
        ("rule", optional(&entry.rule)),
        ("platform", optional(&entry.platform)),
    ])
}

/// `entries`, grouped by owner in the order given (they are sorted by owner).
fn by_owner(entries: &[hygiene::Entry]) -> IndexMap<&str, Vec<&hygiene::Entry>> {
    let mut owners: IndexMap<&str, Vec<&hygiene::Entry>> = IndexMap::new();
    for entry in entries {
        owners.entry(&entry.owner).or_default().push(entry);
    }
    owners
}

fn owners_json(entries: &[hygiene::Entry]) -> Json {
    Json::Array(
        by_owner(entries)
            .into_iter()
            .map(|(owner, entries)| {
                Json::object([
                    ("owner", Json::str(owner)),
                    (
                        "entries",
                        Json::Array(entries.into_iter().map(entry_json).collect()),
                    ),
                ])
            })
            .collect(),
    )
}

fn data(args: &Args, findings: &Findings) -> Vec<(String, Json)> {
    let mut data = vec![
        ("rearm".to_owned(), Json::from(args.rearm)),
        (
            "targets".to_owned(),
            Json::Array(findings.targets.iter().map(Target::json).collect()),
        ),
        (
            "expiring".to_owned(),
            owners_json(&findings.warned.expiring),
        ),
        (
            "over_lifetime".to_owned(),
            owners_json(&findings.warned.over_lifetime),
        ),
        ("expired".to_owned(), owners_json(&findings.warned.expired)),
        ("open_issue".to_owned(), Json::from(findings.open_issue())),
    ];
    if let Some(unused) = &findings.unused {
        data.push((
            "unused".to_owned(),
            Json::object([
                ("window", Json::str(&unused.window)),
                ("owners", owners_json(&unused.entries)),
                ("not_judged", Json::from(unused.not_judged)),
            ]),
        ));
    }
    if !findings.forgotten.is_empty() {
        data.push((
            "forgotten".to_owned(),
            Json::Array(
                findings
                    .forgotten
                    .iter()
                    .map(|(target, names)| {
                        Json::object([
                            ("target", Json::str(target)),
                            ("names", Json::Array(names.iter().map(Json::str).collect())),
                        ])
                    })
                    .collect(),
            ),
        ));
    }
    if let Some(removed) = &findings.removed {
        data.push((
            "removed".to_owned(),
            Json::Array(
                removed
                    .iter()
                    .map(|(file, names)| {
                        Json::object([
                            ("file", Json::str(file)),
                            ("names", Json::Array(names.iter().map(Json::str).collect())),
                        ])
                    })
                    .collect(),
            ),
        ));
    }
    data
}

/// One entry as a line: its name, where it is written and when it ends.
fn entry_line(entry: &hygiene::Entry, mark: fn(&str) -> String) -> String {
    let place = match (&entry.rule, &entry.platform) {
        (Some(rule), Some(platform)) => format!("{} on {platform}", mark(rule)),
        _ => mark(opentide_schema::configuration::exclusions::FILE),
    };
    let expires = entry
        .expires
        .as_deref()
        .map_or_else(String::new, |date| format!(", expires {date}"));
    format!("{} in {place}{expires}", mark(&entry.name))
}

fn target_line(target: &Target, mark: fn(&str) -> String) -> String {
    let why = target
        .differences
        .iter()
        .map(|(name, change)| format!("{} {}", mark(name), change.as_str()))
        .collect::<Vec<_>>()
        .join(", ");
    let mut line = format!(
        "{}: {} on {}/{}",
        target.result.as_str(),
        mark(&target.rule),
        target.platform,
        mark(&target.tenant),
    );
    if !why.is_empty() {
        line.push_str(&format!(" ({why})"));
    }
    if let Some(error) = &target.error {
        line.push_str(&format!(": {}", mark(error)));
    }
    line
}

/// The sections of the report, each a heading and its lines; empty ones are
/// left out. `mark` wraps every text a workspace or a tenant wrote.
fn sections(findings: &Findings, mark: fn(&str) -> String) -> Vec<(String, Vec<String>)> {
    let mut out = vec![(
        "Targets".to_owned(),
        findings
            .targets
            .iter()
            .map(|target| target_line(target, mark))
            .collect::<Vec<_>>(),
    )];
    let mut lists = vec![
        ("Expiring soon".to_owned(), &findings.warned.expiring),
        (
            "Further than max_lifetime".to_owned(),
            &findings.warned.over_lifetime,
        ),
        ("Expired".to_owned(), &findings.warned.expired),
    ];
    if let Some(unused) = &findings.unused {
        lists.push((
            format!("Removed nothing in {}, consider deleting", unused.window),
            &unused.entries,
        ));
    }
    for (title, entries) in lists {
        for (owner, entries) in by_owner(entries) {
            out.push((
                format!("{title}: {}", mark(owner)),
                entries
                    .into_iter()
                    .map(|entry| entry_line(entry, mark))
                    .collect(),
            ));
        }
    }
    if let Some(unused) = findings.unused.as_ref().filter(|u| u.not_judged > 0) {
        out.push((
            "Not judged".to_owned(),
            vec![format!(
                "{}: the backtest does not tell whether they removed anything. opentide backtest \
                 --all --as-deployed --exclusions --window {} says why",
                super::counted(unused.not_judged, "exclusion"),
                unused.window
            )],
        ));
    }
    if !findings.forgotten.is_empty() {
        out.push((
            "Forgotten".to_owned(),
            findings
                .forgotten
                .iter()
                .map(|(target, names)| {
                    let names = names.iter().map(|n| mark(n)).collect::<Vec<_>>().join(", ");
                    format!("{}: {names}", mark(target))
                })
                .collect(),
        ));
    }
    if let Some(removed) = &findings.removed {
        out.push((
            "Removed".to_owned(),
            removed
                .iter()
                .map(|(file, names)| {
                    let names = names.iter().map(|n| mark(n)).collect::<Vec<_>>().join(", ");
                    format!("{}: {names}", mark(file))
                })
                .collect(),
        ));
    }
    out.retain(|(_, lines)| !lines.is_empty());
    out
}

/// The Markdown report, the body of the job's issue.
fn markdown(findings: &Findings, message: &str, version: &str) -> String {
    let mut text = format!("{MARKER}\n# opentide exclusions\n\n{message}.\n");
    for (title, lines) in sections(findings, code) {
        text.push_str(&format!("\n## {title}\n\n"));
        for line in lines {
            text.push_str(&format!("- {line}\n"));
        }
    }
    text.push_str(&format!(
        "\nGenerated by `opentide exclusions hygiene` {version}.\n"
    ));
    text
}

/// The text modes' body.
fn body(findings: &Findings) -> Vec<Block> {
    let mut lines = Vec::new();
    for (title, rows) in sections(findings, str::to_owned) {
        lines.push(Text::plain(&title));
        lines.extend(rows.iter().map(|row| Text::plain(&format!("  {row}"))));
    }
    if lines.is_empty() {
        Vec::new()
    } else {
        vec![Block::Lines(lines)]
    }
}

fn report(args: &Args, cx: &Context<'_>, findings: &Findings) -> Report {
    let (status, exit_code, failure, message) = verdict(args, findings);
    let mut report = Report::completed(COMMAND, data(args, findings));
    report.outcome.status = status;
    report.outcome.exit_code = exit_code;
    report.outcome.failure = failure;
    report.outcome.message.clone_from(&message);
    let text = match args.format.as_deref() {
        Some("markdown") => Some(markdown(findings, &message, cx.version)),
        Some("json") => {
            let mut document = Object::new();
            document.insert("status".into(), report.outcome.status.as_str().into());
            document.extend(data(args, findings));
            Some(format!("{}\n", Json::Object(document).to_pretty(2)))
        }
        _ => None,
    };
    match (text, args.output.as_deref()) {
        (Some(text), Some(output)) => {
            match super::findings::write_report(Path::new(output), cx.cwd, &text) {
                Ok(path) => {
                    report
                        .outcome
                        .data
                        .insert("output".into(), Json::str(path.to_string_lossy().as_ref()));
                }
                Err(error) => {
                    return as_error(Report::failed(
                        COMMAND,
                        ExitCode::Usage,
                        Failure::new(
                            "output_not_written",
                            format!("{output} could not be written: {error}"),
                        ),
                    ));
                }
            }
            report.body = body(findings);
        }
        (Some(text), None) => report.whole_stdout = Some(text),
        (None, _) => report.body = body(findings),
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A candidate alone keeps the issue open: nothing else says the entry is
    /// one to look at. A count of what was not judged does not.
    #[test]
    fn an_exclusion_that_removed_nothing_keeps_the_issue_open() {
        let mut findings = Findings {
            unused: Some(Unused {
                window: "30d".into(),
                entries: Vec::new(),
                not_judged: 2,
            }),
            ..Findings::default()
        };
        assert!(!findings.open_issue());
        if let Some(unused) = &mut findings.unused {
            unused.entries.push(hygiene::Entry {
                owner: "soc".into(),
                expires: None,
                name: "idle".into(),
                rule: Some("One".into()),
                platform: Some("sentinel".into()),
            });
        }
        assert!(findings.open_issue());
        assert_eq!(
            sections(&findings, str::to_owned)[0],
            (
                "Removed nothing in 30d, consider deleting: soc".to_owned(),
                vec!["idle in One on sentinel".to_owned()]
            )
        );
    }

    #[test]
    fn a_context_debugs_as_its_repository_and_directory_alone() {
        let env = Env::from_pairs([("SENTINEL_CLIENT_SECRET", "a-stand-in-secret")]);
        let never = || false;
        let cx = Context {
            repo: Some("ws"),
            env: &env,
            cwd: Path::new("here"),
            proxy: Some("http://user:pass@proxy.invalid"),
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::UNIX_EPOCH,
            lines: Lines {
                sink: std::sync::Arc::new(std::sync::Mutex::new(std::io::sink())),
                console: crate::render::outcome::Console {
                    colour: crate::render::text::Colour::None,
                    width: None,
                },
                silent: true,
                quiet: true,
                progress: false,
                terminal: false,
                live: None,
            },
            debug: false,
        };
        assert_eq!(
            format!("{cx:?}"),
            r#"Context { repo: Some("ws"), cwd: "here", .. }"#
        );
    }

    fn idle(name: &str) -> hygiene::Entry {
        hygiene::Entry {
            owner: "soc".into(),
            expires: None,
            name: name.into(),
            rule: None,
            platform: None,
        }
    }

    fn target(result: Outcome) -> Target {
        Target {
            platform: "sentinel".into(),
            tenant: "lab".into(),
            uuid: "u".into(),
            rule: "One".into(),
            result,
            differences: Vec::new(),
            error: None,
            forgettable: false,
        }
    }

    #[test]
    fn each_thing_to_look_at_keeps_the_issue_open_by_itself() {
        let mut expiring = Findings::default();
        expiring.warned.expiring.push(idle("a"));
        assert!(expiring.open_issue());
        let mut long = Findings::default();
        long.warned.over_lifetime.push(idle("a"));
        assert!(long.open_issue());
        let with = |result| Findings {
            targets: vec![target(result)],
            ..Findings::default()
        };
        assert!(with(Outcome::Failed).open_issue());
        assert!(!with(Outcome::Rearmed).open_issue());
    }

    #[test]
    fn a_section_with_nothing_to_say_is_left_out() {
        let unused = |not_judged| Findings {
            unused: Some(Unused {
                window: "30d".into(),
                entries: Vec::new(),
                not_judged,
            }),
            ..Findings::default()
        };
        assert_eq!(sections(&unused(0), str::to_owned), []);
        let found = sections(&unused(2), str::to_owned);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].0, "Not judged");

        let forgotten = Findings {
            forgotten: vec![("sentinel/lab/u".into(), vec!["a".into(), "b".into()])],
            ..Findings::default()
        };
        assert_eq!(
            sections(&forgotten, str::to_owned),
            [(
                "Forgotten".to_owned(),
                vec!["sentinel/lab/u: a, b".to_owned()]
            )]
        );
    }

    #[test]
    fn the_text_body_holds_each_heading_and_its_lines() {
        assert!(body(&Findings::default()).is_empty());
        let mut findings = Findings::default();
        findings.warned.expired.push(idle("old"));
        let found = body(&findings);
        let [Block::Lines(lines)] = found.as_slice() else {
            panic!("{found:?}");
        };
        assert_eq!(
            format!("{lines:?}"),
            format!(
                "{:?}",
                [
                    Text::plain("Expired: soc"),
                    Text::plain("  old in exclusions.toml")
                ]
            )
        );
    }
}
