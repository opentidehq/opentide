//! Deploy verification (RFC 0034): once every platform was sent to, each rule
//! the run wrote is read back from its tenant with the platform's drift
//! read-back and held to the body the dry run compiles for it.
//!
//! The step never writes. A rule the tenant holds as sent is `verified`; one
//! it does not is read again, together with the other rejected rules of the
//! run, 1, 2, 4, 8 and 15 s later ([`window`]: 30 s), because a tenant may
//! serve a read from a replica or an index refreshed after the write. A rule
//! still rejected after the window is `unverified`: reported, never written
//! again. A read that failed is `unreadable`; a platform with no read-back
//! (a plugin's) is `unsupported`. None of these changes the run's exit code,
//! unless `--strict` asks it to ([`Verification::apply`]).
//!
//! The expectation is `opentide drift`'s ([`drift::expectations`],
//! [`drift::with_compiled`]) from a dry run narrowed to the rules the run
//! wrote, made after the writes; the reads are drift's too
//! ([`drift::read_tenant`]), on the tenant opened as the deploy opened it.

use super::verdict::RowStatus;
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::Arc;
use std::time::Duration;

use anstyle::{AnsiColor, Style};
use indexmap::IndexMap;
use opentide_compile::dry_run::{self, Request};
use opentide_compile::plan::Change;
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::Auditor;
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::{Environment, Registry};
use opentide_workspace::{OsFs, Workspace};

use super::super::drift::{
    self, Expected, GraylogVersions, NO_FIELD_IDENTIFIED, Opened, Reads, tenant_setup,
};
use super::super::result::{CommandResult, ExitCode, Status};
use super::log::verb;
use super::{Args, Context, RuleResult};
use crate::json::{Json, Object};
use crate::render::glyphs;
use crate::render::progress::plural;
use crate::render::text::Text;

/// `failure.code` of a `--strict` run that wrote a rule its tenant does not
/// hold as sent.
pub const UNVERIFIED: &str = "deploy_unverified";
/// `failure.code` of a `--strict` run that could not read a rule back, and
/// found none rejected.
pub const UNREADABLE: &str = "verify_unreadable";
/// The warning of rules on a platform with no read-back; never a failure.
pub const UNSUPPORTED: &str = "verify_unsupported";

/// The most rules and paths a warning or a text line names.
const NAMED: usize = 5;

/// How long a tenant may take to hold a rule as it was sent, before the rule
/// is `unverified`. The one place a platform's window is set: a platform's
/// spec may change its value, with evidence. 30 s for every platform today,
/// the plugins' included.
pub(super) const fn window(_platform: &str) -> Duration {
    Duration::from_secs(30)
}

/// The waits before each re-read within *window*: 1, 2, 4 and 8 s, then
/// what is left (15 s of 30), so that they add up to *window*.
pub(super) fn waits(window: Duration) -> Vec<Duration> {
    let mut left = window;
    let mut step = Duration::from_secs(1);
    let mut waits = Vec::new();
    while !left.is_zero() {
        let wait = step.min(left);
        waits.push(wait);
        left -= wait;
        step *= 2;
    }
    waits
}

/// How verification waits between two reads of a rejected rule: really, with
/// Ctrl-C watched, or as a caller says (a test that must not sleep, or that
/// changes what the tenant holds while the run "waits").
#[derive(Clone, Default)]
pub struct Pace(Option<Arc<dyn Fn(Duration) + Send + Sync>>);

impl Pace {
    /// A pace that calls *wait* with each wait instead of sleeping it.
    pub fn new(wait: impl Fn(Duration) + Send + Sync + 'static) -> Self {
        Self(Some(Arc::new(wait)))
    }

    /// Waits *duration*; `false` when Ctrl-C ended the wait.
    fn wait(&self, duration: Duration, interrupted: &(dyn Fn() -> bool + Sync)) -> bool {
        if let Some(wait) = &self.0 {
            wait(duration);
            return !interrupted();
        }
        let slice = Duration::from_millis(100);
        let started = std::time::Instant::now();
        while let Some(left) = duration.checked_sub(started.elapsed()) {
            if interrupted() {
                return false;
            }
            std::thread::sleep(left.min(slice));
        }
        !interrupted()
    }
}

impl std::fmt::Debug for Pace {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(if self.0.is_some() {
            "Pace(set)"
        } else {
            "Pace"
        })
    }
}

/// What a rule's verification found.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Verdict {
    /// The tenant holds the rule as sent (a deleted one: not at all).
    Verified,
    /// It does not, after the window: its differences (masked, shortened,
    /// without `secrets` paths), and why there are none when there are none
    /// (`no_field_identified`, `missing`, `lingering`).
    Unverified {
        differences: Vec<Json>,
        reason: Option<&'static str>,
    },
    /// The read failed: why, masked.
    Unreadable(String),
    /// The platform has no read-back.
    Unsupported,
}

impl Verdict {
    /// The word `verification` carries.
    pub(super) fn name(&self) -> &'static str {
        match self {
            Self::Verified => "verified",
            Self::Unverified { .. } => "unverified",
            Self::Unreadable(_) => "unreadable",
            Self::Unsupported => "unsupported",
        }
    }
}

/// How many rules of a run each verdict covers (`summary.verification`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Counts {
    pub(super) verified: usize,
    pub(super) unverified: usize,
    pub(super) unreadable: usize,
    pub(super) unsupported: usize,
}

impl Counts {
    pub(super) fn to_json(self) -> Json {
        Json::object([
            ("verified", Json::from(self.verified)),
            ("unverified", Json::from(self.unverified)),
            ("unreadable", Json::from(self.unreadable)),
            ("unsupported", Json::from(self.unsupported)),
        ])
    }
}

/// What the step did, for the result.
#[derive(Debug, Default)]
pub(super) struct Verification {
    pub(super) counts: Counts,
    /// `deploy_unverified: …`, `verify_unreadable: …`, `verify_unsupported: …`.
    pub(super) warnings: Vec<String>,
}

impl Verification {
    /// The `failure.code` `--strict` makes of what was found, if anything.
    fn strict_code(&self) -> Option<&'static str> {
        if self.counts.unverified > 0 {
            Some(UNVERIFIED)
        } else if self.counts.unreadable > 0 {
            Some(UNREADABLE)
        } else {
            None
        }
    }

    /// Adds the step's warnings to *result*, and under `--strict` fails a run
    /// that wrote a rule it could not verify: exit 1, `failure.code`
    /// `deploy_unverified`, or `verify_unreadable` when only reads failed. A
    /// run that already failed keeps its own failure. `verify_unsupported`
    /// never fails a run.
    pub(super) fn apply(&self, result: &mut CommandResult, strict: bool) {
        result.warnings.extend(self.warnings.iter().cloned());
        let Some(code) = self.strict_code().filter(|_| strict) else {
            return;
        };
        if result.status.is_failed() {
            return;
        }
        let found: Vec<String> = [
            (self.counts.unverified, "unverified"),
            (self.counts.unreadable, "unreadable"),
        ]
        .into_iter()
        .filter(|(count, _)| *count > 0)
        .map(|(count, word)| format!("{count} {word}"))
        .collect();
        let message = format!(
            "Deployment verification failed ({}) {} {}",
            found.join(", "),
            glyphs::SEPARATOR,
            result.message.as_deref().unwrap_or_default()
        );
        result.status = Status::Failed;
        result.exit = ExitCode::Failure;
        result.message = Some(message.trim_end().to_owned());
        result.failure.code = Some(code.to_owned());
    }
}

/// The ids of the rules the plan deletes, read from deployment state before
/// anything is sent: a delete drops its state entry, so the id to ask the
/// tenant for is gone after it. A pull or merge request run (*records*) reads
/// the inflight id record after the shard. Keyed by platform, tenant and rule.
pub(super) fn captured(
    changes: &[Change],
    root: &Path,
    records: bool,
) -> HashMap<(String, String, String), String> {
    changes
        .iter()
        .filter(|change| change.action == "delete")
        .filter(|change| opentide_workspace::state::stores_ids(&change.platform))
        .filter_map(|change| {
            let tenant = change.tenant.as_deref()?;
            let id = opentide_compile::plan::bound_id(
                &OsFs,
                root,
                &change.uuid,
                &change.platform,
                tenant,
                records,
            )?;
            Some((
                (
                    change.platform.clone(),
                    tenant.to_owned(),
                    change.uuid.clone(),
                ),
                id,
            ))
        })
        .collect()
}

/// What the step reads of the run.
pub(super) struct Verifying<'a> {
    pub(super) args: &'a Args,
    pub(super) cx: &'a Context<'a>,
    pub(super) workspace: &'a Workspace,
    pub(super) owned: &'a opentide_compile::Owned,
    pub(super) runs: &'a [StatusStrategy],
    /// [`captured`], before the run sent anything.
    pub(super) before: &'a HashMap<(String, String, String), String>,
}

/// Whether the step reads *result* back: a rule row the run wrote.
fn eligible(result: &RuleResult) -> bool {
    result.status == RowStatus::Deployed
        && result.tenant.is_some()
        && result.definition.is_none()
        && result.splunk_macro.is_none()
        && matches!(
            result.action.as_deref(),
            Some("create" | "update" | "upsert" | "disable" | "delete")
        )
}

/// One rule being verified.
struct Row {
    /// Its place in the run's results.
    at: usize,
    platform: String,
    tenant: String,
    /// What the tenant is held to; `None` when no expectation could be made
    /// (`verdict` says why).
    expected: Option<Expected>,
    /// Final once set.
    verdict: Option<Verdict>,
    /// What the last read rejected, while the window is open.
    rejected: Option<drift::Finding>,
}

/// A tenant's reads: the connection, made once for every pass.
struct Tenants<'a> {
    v: &'a Verifying<'a>,
    environment: Environment,
    registry: &'a Registry,
    versions: GraylogVersions<'a>,
    /// The ids the run addressed HarfangLab's YARA files by, keyed as
    /// [`captured`]'s.
    addressed: HashMap<(String, String, String), String>,
    opened: HashMap<(String, String), Result<Opened, opentide_connectors::connector::AuditError>>,
}

impl<'a> Tenants<'a> {
    fn new(v: &'a Verifying<'a>, results: &[RuleResult]) -> Self {
        Self {
            v,
            environment: Environment::from_pairs(v.cx.env.iter()),
            registry: v.cx.registry,
            versions: GraylogVersions::new(v.owned, host(v.cx)),
            addressed: results
                .iter()
                .filter_map(|result| {
                    let key = (
                        result.platform.clone(),
                        result.tenant.clone()?,
                        result.id.clone(),
                    );
                    Some((key, result.addressed.clone()?))
                })
                .collect(),
            opened: HashMap::new(),
        }
    }

    /// *rows* (all of one tenant) read once more: one finding each.
    fn read(&mut self, platform: &str, tenant: &str, rules: &[&Expected]) -> Vec<drift::Finding> {
        let v = self.v;
        let host = host(v.cx);
        let Some(auditor) = auditor(self.registry, platform) else {
            return rules.iter().map(|rule| drift::unsupported(rule)).collect();
        };
        if (host.interrupted)() {
            return drift::unchecked(rules, "not_reached", "interrupted");
        }
        let key = (platform.to_owned(), tenant.to_owned());
        if !self.opened.contains_key(&key) {
            // As the deploy opened it: a plugin's credentials must all be
            // set, a built-in platform's are read as they were.
            let mode = if crate::plugins::is_plugin(platform) {
                Resolve::Required
            } else {
                Resolve::Counting
            };
            let setup = tenant_setup(v.owned, platform, tenant);
            let opened = Opened::open(
                platform,
                tenant,
                &setup,
                &self.environment,
                mode,
                host.proxy,
            );
            self.opened.insert(key.clone(), opened);
        }
        let opened = match &self.opened[&key] {
            Ok(opened) => opened,
            Err(error) => return drift::unchecked(rules, "not_reached", &error.reason()),
        };
        let root = v.workspace.root();
        let before = v.before;
        let addressed = &self.addressed;
        // The ids the run went by: a pull or merge request run's are in the
        // inflight id record (#4647).
        let records =
            super::records_inflight(root, v.runs, v.args.persist_state_externally, v.cx.env);
        let recorded =
            |rule: &Expected| drift::seen_remote_id(root, rule, records).unwrap_or_default();
        let id_of = |rule: &Expected| -> Option<String> {
            // A Sigma rule is at its uuid, whatever id a YARA file of the rule left.
            let sigma = rule.platform == opentide_compile::harfanglab::PLATFORM
                && matches!(
                    opentide_connectors::harfanglab::expectation(&rule.body),
                    Some((opentide_compile::harfanglab::Kind::Sigma, _))
                );
            if rule.action == "delete" && !sigma {
                let key = (
                    rule.platform.clone(),
                    rule.tenant.clone(),
                    rule.uuid.clone(),
                );
                // The state no longer holds it; a platform that keeps no ids
                // addresses the rule by its uuid.
                addressed
                    .get(&key)
                    .or_else(|| before.get(&key))
                    .cloned()
                    .or_else(|| recorded(rule))
            } else {
                recorded(rule)
            }
        };
        drift::read_tenant(
            opened,
            &Reads {
                auditor,
                root,
                records,
                host,
                shards: None,
                versions: &self.versions,
                id_of: &id_of,
                platform,
                tenant,
            },
            rules,
        )
    }
}

fn host<'a>(cx: &'a Context<'a>) -> drift::Host<'a> {
    drift::Host {
        env: cx.env,
        proxy: cx.proxy,
        interrupted: cx.interrupted,
    }
}

fn auditor<'a>(registry: &'a Registry, platform: &str) -> Option<&'a dyn Auditor> {
    registry
        .get(platform)
        .and_then(opentide_connectors::Platform::auditor)
}

/// The expectation of each rule the run wrote: the dry run's body for a
/// write, nothing but the absence for a delete. `Err`: why the dry run could
/// not be made.
fn plan_of(
    v: &Verifying<'_>,
    results: &[RuleResult],
    rows: &[usize],
) -> Result<Vec<Expected>, String> {
    let written: Vec<&RuleResult> = rows
        .iter()
        .map(|at| &results[*at])
        .filter(|result| result.action.as_deref() != Some("delete"))
        .collect();
    if written.is_empty() {
        return Ok(Vec::new());
    }
    let mut uuids: Vec<String> = Vec::new();
    let mut platforms: Vec<String> = Vec::new();
    for result in &written {
        if !uuids.contains(&result.id) {
            uuids.push(result.id.clone());
        }
        if !platforms.contains(&result.platform) {
            platforms.push(result.platform.clone());
        }
    }
    let cx = v.cx;
    let request = Request {
        // The sender refuses a rule whose record did not fold.
        refused: std::collections::BTreeMap::new(),
        // The ids the deploy went by: a pull or merge request run's record.
        records_inflight: super::records_inflight(
            v.workspace.root(),
            v.runs,
            v.args.persist_state_externally,
            cx.env,
        ),
        strategies: v.runs.iter().map(|run| run.name().to_owned()).collect(),
        all: false,
        uuids,
        files: Vec::new(),
        platform: None,
        platforms,
        wide: v.args.wide,
        // The rules the run wrote are in the plan whatever their status.
        keep_deprecated: Some(true),
        removed_plan: None,
        cwd: cx.cwd.to_path_buf(),
        plugins: crate::plugins::plugin_ids(),
    };
    let env = |name: &str| cx.env.get(name).map(str::to_owned);
    let root = v.workspace.root().to_path_buf();
    let changed =
        |rules: &Path, folder: &str| dry_run::git_scope(&root, cx.cwd, &env, rules, folder);
    let is_set = |name: &str| cx.env.get(name).is_some();
    let outcome = dry_run::run(v.workspace, v.owned, &request, &changed, &is_set);
    if let Some(error) = plan_failure(&outcome) {
        return Err(error);
    }
    Ok(drift::expectations(&outcome.payload))
}

/// Why the dry run behind the plan failed, if it did: a usage failure or any
/// exit but 0, in the dry run's own message.
fn plan_failure(outcome: &dry_run::Outcome) -> Option<String> {
    if outcome.usage.is_none() && outcome.exit_code == 0 {
        return None;
    }
    Some(
        outcome
            .payload
            .get("message")
            .and_then(Json::as_str)
            .unwrap_or("the plan could not be made")
            .to_owned(),
    )
}

/// Verifies every rule of *results* the run wrote, filling in each row's
/// verdict, and says how it went. Prints the step's lines.
pub(super) fn run(v: &Verifying<'_>, results: &mut [RuleResult]) -> Verification {
    let at: Vec<usize> = (0..results.len())
        .filter(|at| eligible(&results[*at]))
        .collect();
    if at.is_empty() {
        return Verification::default();
    }
    let planned = plan_of(v, results, &at);
    let mut tenants = Tenants::new(v, results);
    let mut rows: Vec<Row> = at
        .iter()
        .map(|at| expectation(v, &mut tenants, &planned, &results[*at], *at))
        .collect();
    // Each auditor forgets what an earlier run read before this one reads any
    // tenant.
    begin_runs(&tenants, rows.iter().filter(|row| row.verdict.is_none()));
    pass(&mut tenants, &mut rows, None);
    reread(v, &mut tenants, &mut rows);
    // Whatever is still rejected after the window is unverified.
    for row in &mut rows {
        if let Some(finding) = row.rejected.take() {
            row.verdict = Some(unverified(&finding));
        }
    }
    let counts = count(&rows);
    announce(v, results, &rows);
    let warnings = warnings(results, &rows);
    for row in rows {
        results[row.at].verification = row.verdict;
    }
    Verification { counts, warnings }
}

/// *rule*'s row: what its tenant is held to.
fn expectation(
    v: &Verifying<'_>,
    tenants: &mut Tenants<'_>,
    planned: &Result<Vec<Expected>, String>,
    result: &RuleResult,
    at: usize,
) -> Row {
    let (platform, tenant) = (
        result.platform.clone(),
        result.tenant.clone().unwrap_or_default(),
    );
    let mut row = Row {
        at,
        platform,
        tenant,
        expected: None,
        verdict: None,
        rejected: None,
    };
    if auditor(tenants.registry, &row.platform).is_none() {
        row.verdict = Some(Verdict::Unsupported);
        return row;
    }
    let action = result.action.clone().unwrap_or_default();
    let found = if action == "delete" {
        // A delete is held to the rule's absence: no body to compile, and the
        // file may be gone (`--prune`).
        Ok(Expected {
            platform: row.platform.clone(),
            tenant: row.tenant.clone(),
            uuid: result.id.clone(),
            name: result.name.clone(),
            status: String::new(),
            action: action.clone(),
            body: absent_body(v, result),
            compiled: None,
            kind: drift::RULE,
            key: None,
            policies: None,
        })
    } else {
        match planned {
            Ok(planned) => planned
                .iter()
                .find(|rule| {
                    rule.platform == row.platform
                        && rule.tenant == row.tenant
                        && rule.uuid == result.id
                })
                .cloned()
                .map(|mut rule| {
                    // What the run did, whatever the plan reads now that the
                    // state holds the write.
                    rule.action.clone_from(&action);
                    // A stop bound the run left on the rule is not a difference.
                    if let Some(stop) = &result.kept_stop {
                        rule.body = opentide_connectors::crowdstrike::with_stop(&rule.body, stop);
                    }
                    rule
                })
                .ok_or_else(|| "the rule's expected body is not in the plan".to_owned()),
            Err(message) => Err(format!(
                "the expected bodies could not be compiled: {message}"
            )),
        }
    };
    match found {
        Ok(rule) => {
            // The ids the run went by, as its reads do ([`Tenants::read`]).
            let records = super::records_inflight(
                v.workspace.root(),
                v.runs,
                v.args.persist_state_externally,
                v.cx.env,
            );
            row.expected = Some(drift::with_compiled(
                rule,
                v.workspace,
                v.owned,
                tenants.registry,
                &tenants.versions,
                records,
            ));
        }
        Err(reason) => row.verdict = Some(Verdict::Unreadable(reason)),
    }
    row
}

/// What a delete is held to: nothing. A HarfangLab rule is read back by its
/// kind: a YARA file where the run addressed one or the rule's block is one,
/// else a Sigma rule (a retired rule's file is gone, or its block is not the
/// one deleted). A Splunk rule's
/// earlier names the run kept on purpose are listed under `kept`: they are
/// not the deleted rule (#4594, deployment 1.22).
fn absent_body(v: &Verifying<'_>, result: &RuleResult) -> Json {
    use opentide_compile::harfanglab::{Kind, PLATFORM, request_body};
    if result.platform == opentide_compile::splunk::PLATFORM && !result.kept_copies.is_empty() {
        let mut body = opentide_compile::json::Object::new();
        body.insert(
            "kept".to_owned(),
            Json::Array(result.kept_copies.iter().map(Json::str).collect()),
        );
        return Json::Object(body);
    }
    if result.platform != PLATFORM {
        return Json::Null;
    }
    let yara_block = || {
        let object = v.workspace.index().get("rule", &result.id)?;
        let rule = opentide_compile::Rule::new(object.root()?, None);
        let block = rule.block(PLATFORM)?;
        Some(!opentide_compile::plan::keeps_no_id(PLATFORM, Some(block)))
    };
    let kind =
        if result.addressed.is_some() || (result.retired.is_none() && yara_block() == Some(true)) {
            Kind::Yara
        } else {
            Kind::Sigma
        };
    request_body(kind, None)
}

/// `begin_run` on the auditor of each platform of *rows*.
fn begin_runs<'r>(tenants: &Tenants<'_>, rows: impl Iterator<Item = &'r Row>) {
    let platforms: std::collections::BTreeSet<&str> =
        rows.map(|row| row.platform.as_str()).collect();
    for platform in platforms {
        if let Some(auditor) = auditor(tenants.registry, platform) {
            auditor.begin_run();
        }
    }
}

/// Reads each row that has no verdict (and is in *only*, when given), once,
/// tenant by tenant: an accepted read is final, a rejected one stays open, a failed one
/// is final.
fn pass(tenants: &mut Tenants<'_>, rows: &mut [Row], only: Option<&HashSet<usize>>) {
    let mut by_tenant: IndexMap<(String, String), Vec<usize>> = IndexMap::new();
    for (position, row) in rows.iter().enumerate() {
        if to_read(row, position, only) {
            by_tenant
                .entry((row.platform.clone(), row.tenant.clone()))
                .or_default()
                .push(position);
        }
    }
    for ((platform, tenant), positions) in by_tenant {
        let rules: Vec<&Expected> = positions
            .iter()
            .filter_map(|position| rows[*position].expected.as_ref())
            .collect();
        let findings = tenants.read(&platform, &tenant, &rules);
        for (position, finding) in positions.into_iter().zip(findings) {
            let row = &mut rows[position];
            match finding.state {
                "in_sync" => {
                    row.rejected = None;
                    row.verdict = Some(Verdict::Verified);
                }
                "drifted" | "missing" | "lingering" => row.rejected = Some(finding),
                "not_deployed" => {
                    row.rejected = None;
                    row.verdict = Some(Verdict::Unreadable(
                        "no vendor id recorded in deployment state".to_owned(),
                    ));
                }
                "unsupported" => {
                    row.rejected = None;
                    row.verdict = Some(Verdict::Unsupported);
                }
                _ => {
                    row.rejected = None;
                    row.verdict = Some(Verdict::Unreadable(
                        finding.reason.unwrap_or_else(|| "unreadable".to_owned()),
                    ));
                }
            }
        }
    }
}

/// Whether *row*, at *position*, is read by a pass: it has no verdict yet, an
/// expectation to read against, and is in *only* when that is given.
fn to_read(row: &Row, position: usize, only: Option<&HashSet<usize>>) -> bool {
    row.verdict.is_none()
        && row.expected.is_some()
        && only.is_none_or(|only| only.contains(&position))
}

/// The window: the rules still rejected are read again together, after each
/// wait of their platform's window, until each is accepted, fails to read or
/// has no wait left. Ctrl-C ends it, the rules still open `unreadable`.
fn reread(v: &Verifying<'_>, tenants: &mut Tenants<'_>, rows: &mut [Row]) {
    let schedule: HashMap<String, Vec<Duration>> = rows
        .iter()
        .map(|row| (row.platform.clone(), waits(window(&row.platform))))
        .collect();
    let interrupted = v.cx.interrupted;
    let mut step = 0;
    loop {
        // A platform whose window is spent keeps its rejections.
        let wait_for = |row: &Row| {
            row.rejected
                .as_ref()
                .and_then(|_| {
                    schedule
                        .get(&row.platform)
                        .and_then(|waits| waits.get(step))
                })
                .copied()
        };
        let Some(wait) = rows.iter().filter_map(wait_for).max() else {
            return;
        };
        let open = rows.iter().filter(|row| wait_for(row).is_some()).count();
        let ended = interrupted() || {
            v.cx.lines.line(
                &Text::styled(
                    &format!(
                        "  {} not held as sent yet: reading again in {}s",
                        plural(open, "rule", None),
                        wait.as_secs()
                    ),
                    &Style::new().dimmed(),
                ),
                false,
            );
            !v.args.pace.wait(wait, interrupted)
        };
        if ended {
            for row in rows.iter_mut().filter(|row| wait_for(row).is_some()) {
                row.rejected = None;
                row.verdict = Some(Verdict::Unreadable("interrupted".to_owned()));
            }
            return;
        }
        let reading: HashSet<usize> = rows
            .iter()
            .enumerate()
            .filter(|(_, row)| wait_for(row).is_some())
            .map(|(position, _)| position)
            .collect();
        // A cached listing (Bitdefender's) is read afresh.
        begin_runs(
            tenants,
            rows.iter()
                .enumerate()
                .filter(|(position, _)| reading.contains(position))
                .map(|(_, row)| row),
        );
        pass(tenants, rows, Some(&reading));
        step += 1;
    }
}

/// The verdict of a rule the tenant still rejects.
fn unverified(finding: &drift::Finding) -> Verdict {
    let differences: Vec<Json> = finding
        .differences
        .iter()
        .map(|difference| {
            Json::object([
                ("path", Json::str(&difference.path)),
                ("kind", Json::str(difference.kind.name())),
                (
                    "expected",
                    difference.expected.clone().unwrap_or(Json::Null),
                ),
                (
                    "observed",
                    difference.observed.clone().unwrap_or(Json::Null),
                ),
            ])
        })
        .collect();
    let reason = differences.is_empty().then_some(match finding.state {
        "missing" => "missing",
        "lingering" => "lingering",
        _ => NO_FIELD_IDENTIFIED,
    });
    Verdict::Unverified {
        differences,
        reason,
    }
}

fn count(rows: &[Row]) -> Counts {
    let mut counts = Counts::default();
    for verdict in rows.iter().filter_map(|row| row.verdict.as_ref()) {
        match verdict {
            Verdict::Verified => counts.verified += 1,
            Verdict::Unverified { .. } => counts.unverified += 1,
            Verdict::Unreadable(_) => counts.unreadable += 1,
            Verdict::Unsupported => counts.unsupported += 1,
        }
    }
    counts
}

/// `Rule name (platform / tenant)`.
fn named(result: &RuleResult) -> String {
    format!(
        "{} ({} / {})",
        result.name,
        result.platform,
        result.tenant.as_deref().unwrap_or_default()
    )
}

/// The names of *named* up to [`NAMED`], then `and N more`.
fn listed(names: &[String]) -> String {
    let mut list = names
        .iter()
        .take(NAMED)
        .cloned()
        .collect::<Vec<_>>()
        .join(", ");
    if names.len() > NAMED {
        list.push_str(&format!(" and {} more", names.len() - NAMED));
    }
    list
}

/// The warnings of the step: one for each verdict that is not `verified`.
fn warnings(results: &[RuleResult], rows: &[Row]) -> Vec<String> {
    let of = |wanted: &str| -> Vec<(&RuleResult, Option<&Verdict>)> {
        rows.iter()
            .filter(|row| row.verdict.as_ref().is_some_and(|v| v.name() == wanted))
            .map(|row| (&results[row.at], row.verdict.as_ref()))
            .collect()
    };
    let mut warnings = Vec::new();
    let unverified = of("unverified");
    if !unverified.is_empty() {
        let names: Vec<String> = unverified.iter().map(|(result, _)| named(result)).collect();
        warnings.push(format!(
            "{UNVERIFIED}: {} accepted by the tenant but not held as sent: {}; the differences are \
             in results[].differences. Nothing was written again",
            plural(names.len(), "rule was", Some("rules were")),
            listed(&names)
        ));
    }
    let unreadable = of("unreadable");
    if !unreadable.is_empty() {
        let names: Vec<String> = unreadable
            .iter()
            .map(|(result, verdict)| match verdict {
                Some(Verdict::Unreadable(reason)) => format!("{}: {reason}", named(result)),
                _ => named(result),
            })
            .collect();
        warnings.push(format!(
            "{UNREADABLE}: {} could not be read back, so not counted as verified: {}",
            plural(names.len(), "rule", None),
            listed(&names)
        ));
    }
    let unsupported = of("unsupported");
    if !unsupported.is_empty() {
        let mut platforms: Vec<&str> = unsupported
            .iter()
            .map(|(result, _)| result.platform.as_str())
            .collect();
        platforms.sort_unstable();
        platforms.dedup();
        warnings.push(format!(
            "{UNSUPPORTED}: {} on {} cannot be read back, so not counted as verified",
            plural(unsupported.len(), "rule", None),
            platforms.join(", ")
        ));
    }
    warnings
}

/// The step's lines, one for each rule, in the run's order.
fn announce(v: &Verifying<'_>, results: &[RuleResult], rows: &[Row]) {
    let lines = &v.cx.lines;
    let mut shown: Vec<&Row> = rows.iter().filter(|row| row.verdict.is_some()).collect();
    shown.sort_by_key(|row| row.at);
    if shown.is_empty() {
        return;
    }
    lines.line(&Text::default(), false);
    let bold = Style::new().bold();
    lines.line(
        &Text::styled(
            &format!("Verifying {}", plural(shown.len(), "rule", None)),
            &bold,
        ),
        false,
    );
    for row in shown {
        let Some(verdict) = &row.verdict else {
            continue;
        };
        for line in lines_of(&results[row.at], verdict) {
            lines.line(&line, false);
        }
    }
}

/// `✓ name updated · verified`, `! name updated · unverified` and the paths
/// that differ, `! name updated · unreadable (reason)`, `· name updated ·
/// not verifiable`.
fn lines_of(result: &RuleResult, verdict: &Verdict) -> Vec<Text> {
    let (mark, style, tail) = match verdict {
        Verdict::Verified => (
            glyphs::OK,
            AnsiColor::Green.on_default(),
            "verified".to_owned(),
        ),
        Verdict::Unverified { .. } => (
            glyphs::WARNING,
            AnsiColor::Yellow.on_default().bold(),
            "unverified".to_owned(),
        ),
        Verdict::Unreadable(reason) => (
            glyphs::WARNING,
            AnsiColor::Yellow.on_default().bold(),
            format!("unreadable ({reason})"),
        ),
        Verdict::Unsupported => (
            glyphs::SEPARATOR,
            Style::new().dimmed(),
            "not verifiable".to_owned(),
        ),
    };
    let mut line = Text::plain("  ");
    line.append(mark, &style);
    line.push_str(&format!(
        " {} {} {} ",
        result.name,
        verb(result),
        glyphs::SEPARATOR
    ));
    line.append(&tail, &style);
    let mut lines = vec![line];
    if let Verdict::Unverified {
        differences,
        reason,
    } = verdict
    {
        let paths: Vec<&str> = differences
            .iter()
            .filter_map(|difference| difference.get("path").and_then(Json::as_str))
            .collect();
        let detail = if paths.is_empty() {
            reason.unwrap_or(NO_FIELD_IDENTIFIED).to_owned()
        } else {
            let mut shown = paths
                .iter()
                .take(NAMED)
                .copied()
                .collect::<Vec<_>>()
                .join(", ");
            if paths.len() > NAMED {
                shown.push_str(&format!(" and {} more", paths.len() - NAMED));
            }
            shown
        };
        let dim = Style::new().dimmed();
        let mut line = Text::styled("      differs: ", &dim);
        crate::render::code::append_message(&mut line, &detail, &dim, None);
        lines.push(line);
    }
    lines
}

impl RuleResult {
    /// The members a rule row adds for verification: `verified` on every
    /// rule row, `verification` once it ran, and the difference or the reason.
    pub(super) fn verification_members(&self) -> Vec<(&'static str, Json)> {
        if self.definition.is_some() || self.splunk_macro.is_some() {
            return Vec::new();
        }
        let verified = match &self.verification {
            Some(Verdict::Verified) => Json::Bool(true),
            Some(Verdict::Unverified { .. }) => Json::Bool(false),
            _ => Json::Null,
        };
        let mut members = vec![("verified", verified)];
        if let Some(verdict) = &self.verification {
            members.push(("verification", Json::str(verdict.name())));
            match verdict {
                Verdict::Unverified {
                    differences,
                    reason,
                } => {
                    members.push(("differences", Json::Array(differences.clone())));
                    if let Some(reason) = reason {
                        members.push(("verify_reason", Json::str(*reason)));
                    }
                }
                Verdict::Unreadable(reason) => members.push(("verify_reason", Json::str(reason))),
                Verdict::Verified | Verdict::Unsupported => {}
            }
        }
        members
    }
}

/// The summary's `verification` member: present when a rule was read back, so
/// a run that wrote nothing (every rule failed, or only skips) has none.
pub(super) fn summary(summary: &mut Object, counts: Counts) {
    if counts.verified + counts.unverified + counts.unreadable + counts.unsupported == 0 {
        return;
    }
    summary.insert("verification".into(), counts.to_json());
}

#[cfg(test)]
mod tests {
    use super::*;

    fn outcome(exit_code: i32, usage: bool, message: Option<&str>) -> dry_run::Outcome {
        let mut payload = Object::new();
        if let Some(message) = message {
            payload.insert("message".into(), message.into());
        }
        dry_run::Outcome {
            payload,
            exit_code,
            summary: None,
            outcome_kind: None,
            outcome_line: None,
            usage: usage.then_some(dry_run::Usage {
                code: dry_run::UsageCode::InvalidValue,
                argument: None,
                suggestion: None,
            }),
            refused: Vec::new(),
        }
    }

    #[test]
    fn a_plan_fails_on_a_usage_failure_or_any_exit_but_zero() {
        assert_eq!(plan_failure(&outcome(0, false, Some("fine"))), None);
        assert_eq!(
            plan_failure(&outcome(1, false, Some("no workspace"))),
            Some("no workspace".to_owned())
        );
        assert_eq!(
            plan_failure(&outcome(0, true, Some("bad option"))),
            Some("bad option".to_owned())
        );
        assert_eq!(
            plan_failure(&outcome(2, true, None)),
            Some("the plan could not be made".to_owned())
        );
    }

    fn row(verdict: Option<Verdict>, expected: bool) -> Row {
        Row {
            at: 0,
            platform: "splunk".into(),
            tenant: "t".into(),
            expected: expected.then(|| Expected {
                platform: "splunk".into(),
                tenant: "t".into(),
                uuid: "u".into(),
                name: "n".into(),
                status: String::new(),
                action: "create".into(),
                body: Json::Null,
                compiled: None,
                kind: drift::RULE,
                key: None,
                policies: None,
            }),
            verdict,
            rejected: None,
        }
    }

    #[test]
    fn a_pass_reads_an_open_row_with_an_expectation_in_only() {
        let only: HashSet<usize> = [3].into();
        assert!(to_read(&row(None, true), 0, None));
        assert!(to_read(&row(None, true), 3, Some(&only)));
        assert!(!to_read(&row(None, true), 2, Some(&only)));
        // A verdict is final, whatever else holds.
        assert!(!to_read(
            &row(Some(Verdict::Verified), true),
            3,
            Some(&only)
        ));
        assert!(!to_read(&row(Some(Verdict::Verified), true), 0, None));
        // With no expectation there is nothing to read against.
        assert!(!to_read(&row(None, false), 3, Some(&only)));
        assert!(!to_read(&row(None, false), 0, None));
    }

    #[test]
    fn the_list_names_five_then_counts_the_rest() {
        let names = |n: usize| (1..=n).map(|i| format!("r{i}")).collect::<Vec<_>>();
        assert_eq!(listed(&names(0)), "");
        assert_eq!(listed(&names(5)), "r1, r2, r3, r4, r5");
        assert_eq!(listed(&names(6)), "r1, r2, r3, r4, r5 and 1 more");
        assert_eq!(listed(&names(8)), "r1, r2, r3, r4, r5 and 3 more");
    }

    #[test]
    fn a_real_wait_is_true_unless_ctrl_c_ends_it() {
        let pace = Pace::default();
        assert!(pace.wait(Duration::ZERO, &|| false));
        assert!(!pace.wait(Duration::ZERO, &|| true));
        // Ctrl-C after the wait has run out: still `false`.
        let calls = std::sync::atomic::AtomicUsize::new(0);
        let late = || calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst) > 0;
        assert!(!pace.wait(Duration::from_millis(1), &late));
    }

    #[test]
    fn a_wait_a_caller_makes_is_true_unless_ctrl_c_ended_it() {
        let waited = Arc::new(std::sync::Mutex::new(Vec::new()));
        let sink = Arc::clone(&waited);
        let pace = Pace::new(move |wait| sink.lock().unwrap().push(wait));
        assert!(pace.wait(Duration::from_secs(3), &|| false));
        assert!(!pace.wait(Duration::from_secs(5), &|| true));
        assert_eq!(
            *waited.lock().unwrap(),
            [Duration::from_secs(3), Duration::from_secs(5)]
        );
    }

    /// The wait between two reads ends at once when the run is interrupted,
    /// and says so.
    #[test]
    fn an_interrupted_wait_ends_and_says_so() {
        let started = std::time::Instant::now();
        let went_on = super::Pace::default().wait(std::time::Duration::from_secs(5), &|| true);
        assert!(!went_on);
        assert!(started.elapsed() < std::time::Duration::from_secs(1));
    }

    #[test]
    fn a_pace_says_whether_it_was_set() {
        assert_eq!(format!("{:?}", super::Pace::default()), "Pace");
        assert_eq!(format!("{:?}", super::Pace::new(|_| {})), "Pace(set)");
    }
}
