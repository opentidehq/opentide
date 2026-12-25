//! `opentide drift fix`: the comparison of `opentide drift`, then each
//! finding resolved in a direction (specifications `specs/drift.md`,
//! "Directions" and "Fix mode").
//!
//! It lives in a module of its own so that `opentide drift`
//! ([`super::drift`]) holds no writer: the comparison is
//! [`super::drift::compare`], and what is written, is written here.
//!
//! - **Direction.** Per finding: `--to` when given (it wins over any policy),
//!   else the drift policy (`.opentide/configurations/drift.toml`, read by
//!   [`drift::compare`], through the seam [`Policy`]), else none. A finding
//!   whose differences resolve to both directions is a `conflict`; `--only`
//!   leaves the other direction out (`excluded`).
//! - **Toward the tenant** is `opentide deploy`, narrowed to exactly the
//!   drifted objects of one tenant ([`super::deploy_send`] with its `tenants`
//!   `definitions` and `splunk_macros` narrowing): rules and memberships by
//!   the rule's uuid, Falco definitions by their key on the tenant, Splunk
//!   search macros by their identity on the tenant. Nothing else writes to a
//!   tenant, so preflight, the write check, `max_changed_rules`, the
//!   strategies and the refusals all apply.
//! - **Toward the repository** is the write-back engine
//!   ([`opentide_compile::write_back`], staged by [`super::drift_fix_repository`]):
//!   one plan over every finding that resolves that way, gated by
//!   `opentide validate` on an overlay of the workspace, applied first. When it
//!   is not applied, no deploy of the run starts, and a deploy that would send
//!   an object the run does not resolve does not start either (`not_attempted`).
//!
//! Without `--yes` nothing is written anywhere.

use std::path::Path;

use indexmap::IndexMap;
use opentide_connectors::Registry;
use opentide_connectors::splunk::kinds as splunk_kinds;
use opentide_connectors::splunk::macros::Identity;
use opentide_connectors::sysdig::kinds as sysdig_kinds;
use opentide_workspace::sysdig_falco::{Key, Kind};

use super::deploy_send::{self, Lines, NOT_ATTEMPTED, Sent};
use super::drift::{self, Finding};
use super::drift_fix_repository as repository;
use super::result::{ExitCode, Status};
use super::{Block, Report};
use crate::env::Env;
use crate::envelope::{Failure, NextAction, code};
use crate::json::{Json, Object};
use crate::render::text::Text;

/// The command path.
pub const COMMAND: &str = "drift fix";

/// `failure.code` of a run in which some finding had no direction, or held a
/// value the repository cannot express, or is a state 1.0 only reports.
pub const DRIFT_UNRESOLVED: &str = "drift_unresolved";
/// `failure.code` of a run in which a deploy or a write-back failed.
pub const DRIFT_FIX_FAILED: &str = "drift_fix_failed";
/// `failure.code` of a write-back that would fail `opentide validate`.
pub const DRIFT_FIX_INVALID: &str = "drift_fix_invalid";

/// The `reason_code`s the command itself gives a fix, beside the write-back
/// engine's ([`opentide_compile::write_back::CODES`]), with what each says.
/// `docs/cli/drift.md` lists every one; a test holds the two together.
pub const REASON_CODES: &[(&str, &str)] = &[
    (
        "definition_key_unknown",
        "a Falco definition's or a Splunk search macro's key was not understood, so it cannot be deployed",
    ),
    (
        "definition_unresolved",
        "the deploy would send an object that this run does not resolve (excluded, no direction, conflict, not expressible, reported, or not written)",
    ),
    (
        "delete_not_given",
        "removing an object's block from the repository needs `--delete`",
    ),
    (
        "deploy_failed",
        "the deploy refused or failed to send the object",
    ),
    (
        "deploy_sent_nothing",
        "the deploy sent nothing for the object",
    ),
    (
        "full_run_needed",
        "a lingering Falco definition is deleted only by a full run, which `drift fix` does not start",
    ),
    (
        "held_by_inflight_record",
        "a Falco definition or Splunk search macro only the tenant's inflight record binds: the pull request's staging run fixes it",
    ),
    (
        "not_compared",
        "the deploy would send an object that was not compared: `--kind` left its kind out, or it could not be read",
    ),
    (
        "interrupted",
        "the run was interrupted before this deploy started",
    ),
    (
        "status_is_a_decision",
        "keeping a lingering object means choosing a status, which is a person's decision",
    ),
    (
        "stopped_after_failure",
        "an earlier tenant's deploy failed, so this one was not attempted",
    ),
    (
        "workspace_changed",
        "a file changed between the plan and the write, so nothing was written",
    ),
    (
        "write_back_failed",
        "the write-back failed to land, so no deploy of the run started",
    ),
    (
        "write_back_invalid",
        "the write-back would fail `opentide validate`, so nothing was written and no deploy of the run started",
    ),
    (
        "write_failed",
        "a file could not be written (what was written before it was put back)",
    ),
    (
        "write_refused",
        "the write-back was refused before anything was written",
    ),
];

/// The status of a dry run in which every finding has a planned action.
pub const PLANNED: &str = "planned";

/// How a finding is resolved (specifications `specs/drift.md`,
/// "Directions"): the one type of the drift policy, which `--to`, `--only`
/// and the report spell with `tenant` and `repository`.
pub use opentide_connectors::drift::policy::Direction;

/// `--to`: the direction of every finding of the run, or none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum To {
    /// Resolve every finding in this direction.
    Direction(Direction),
    /// List the findings without fixing any.
    Report,
}

impl To {
    /// The value *text* names: `tenant`, `repository` or `report`.
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "report" => Some(Self::Report),
            other => Direction::parse(other).map(Self::Direction),
        }
    }
}

/// The seam of the drift policy (`.opentide/configurations/drift.toml`,
/// specifications "The drift policy"): the direction a rule of the policy
/// gives one difference of an object, `None` for `report` or no rule.
///
/// `path` is the difference's path ([`opentide_connectors::drift::Difference::path`]), `None` for a
/// finding that carries none (`missing`, `lingering`, `not_deployed`, or a
/// drifted object with no field identified): those take the direction of the
/// object's kind, platform and tenant. `--to` never reaches the policy: the
/// run wins.
pub trait Policy {
    /// The direction for the difference at *path* of a *kind* object of
    /// *platform* on *tenant*.
    fn direction(
        &self,
        kind: &str,
        platform: &str,
        tenant: &str,
        path: Option<&str>,
    ) -> Option<Direction>;
}

/// No policy: without `--to`, every finding has no direction (the default of
/// the spec).
#[derive(Clone, Copy, Debug, Default)]
pub struct NoPolicy;

impl Policy for NoPolicy {
    fn direction(&self, _: &str, _: &str, _: &str, _: Option<&str>) -> Option<Direction> {
        None
    }
}

/// The file a write-back changed, and the paths it changed in it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WrittenFile {
    /// The file, relative to the workspace.
    pub path: String,
    /// The paths of its fields (`tenants.setup.policies[0].name`).
    pub paths: Vec<String>,
}

/// What a fix does for a finding (`data.fixes[].action`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    /// A narrowed deploy of the object.
    Deploy,
    /// A write-back to the workspace.
    WriteBack,
    /// A narrowed deploy that deletes the object, as its status asks.
    Delete,
    /// Nothing: the finding is only reported.
    Report,
}

impl Action {
    /// The word the document uses.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Deploy => "deploy",
            Self::WriteBack => "write_back",
            Self::Delete => "delete",
            Self::Report => "report",
        }
    }
}

/// What came of a finding (`data.fixes[].result`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resolved {
    /// A dry run: this is what would be done.
    Planned,
    /// Done.
    Applied,
    /// A deploy or a write-back failed.
    Failed,
    /// The repository cannot hold the value.
    NotExpressible,
    /// No rule and no `--to` gives the finding a direction.
    NoDirection,
    /// Its differences resolve to both directions: nothing is fixed.
    Conflict,
    /// The direction applies, but 1.0 only reports this state.
    Reported,
    /// `--only` leaves its direction out.
    Excluded,
    /// Its deploy did not start: the write-back it follows was not applied,
    /// or the deploy would send an object the run does not resolve.
    NotAttempted,
}

impl Resolved {
    /// The word the document uses.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Planned => "planned",
            Self::Applied => "applied",
            Self::Failed => "failed",
            Self::NotExpressible => "not_expressible",
            Self::NoDirection => "no_direction",
            Self::Conflict => "conflict",
            Self::Reported => "reported",
            Self::Excluded => "excluded",
            Self::NotAttempted => "not_attempted",
        }
    }

    /// Whether the finding stays unresolved, which makes the run
    /// `drift_unresolved` (except under `--to report`).
    #[must_use]
    pub const fn unresolved(self) -> bool {
        matches!(
            self,
            Self::NoDirection
                | Self::Conflict
                | Self::NotExpressible
                | Self::Reported
                | Self::NotAttempted
        )
    }
}

/// One finding's fix: `data.fixes[]`.
#[derive(Clone, Debug, PartialEq)]
pub struct Fix {
    /// The finding, by its place in the comparison's findings.
    pub finding: usize,
    /// The direction it resolves to.
    pub direction: Option<Direction>,
    /// What is done.
    pub action: Action,
    /// What came of it.
    pub result: Resolved,
    /// A write-back's files.
    pub files: Vec<WrittenFile>,
    /// The deploy's own rows for the objects a tenant fix sent.
    pub deploy: Vec<Json>,
    /// Why, in a sentence, for `not_expressible`, `reported`, `failed` and
    /// `not_attempted`.
    pub reason: Option<String>,
    /// The stable `snake_case` code of why, for the same results.
    pub reason_code: Option<String>,
}

impl Fix {
    fn new(finding: usize, direction: Option<Direction>, action: Action, result: Resolved) -> Self {
        Self {
            finding,
            direction,
            action,
            result,
            files: Vec::new(),
            deploy: Vec::new(),
            reason: None,
            reason_code: None,
        }
    }

    fn with_reason(mut self, code: &str, reason: &str) -> Self {
        self.reason_code = Some(code.to_owned());
        self.reason = Some(reason.to_owned());
        self
    }
}

/// The command's arguments.
#[derive(Clone, Debug, Default)]
pub struct Args {
    /// What `opentide drift` takes: `--platform`, `--tenant`, `--strategy`,
    /// `--kind`, `--format`, `--output`. `--allow-drift` is not a fix's.
    pub compare: drift::Args,
    /// `--to`.
    pub to: Option<To>,
    /// `--only`.
    pub only: Option<Direction>,
    /// `--delete`.
    pub delete: bool,
    /// `--yes`: write. Without it the run is a dry run.
    pub yes: bool,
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
    /// The running opentide's version, for the Markdown's footer.
    pub version: &'a str,
    /// Whether Ctrl-C was pressed.
    pub interrupted: &'a (dyn Fn() -> bool + Sync),
    /// The current time, for the deploy (Carbon Black's report stamp, Splunk's
    /// clock).
    pub now: jiff::Timestamp,
    /// Where the deploy's lines go.
    pub lines: Lines,
    /// `--debug`.
    pub debug: bool,
}

impl Context<'_> {
    fn drift(&self) -> drift::Context<'_> {
        drift::Context {
            repo: self.repo,
            env: self.env,
            cwd: self.cwd,
            proxy: self.proxy,
            version: self.version,
            interrupted: self.interrupted,
            now: self.now,
        }
    }
}

/// Runs `opentide drift fix` with the platforms of the workspace (the
/// built-in ones, then the plugins), the drift policy of `drift.toml` and no
/// write-back engine yet.
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    let registry =
        crate::plugins::registry(&opentide_connectors::Environment::from_pairs(cx.env.iter()));
    run_with(args, cx, &registry, None)
}

/// The policy [`drift::compare`] loaded from `drift.toml`, as the seam.
struct Loaded<'a>(&'a opentide_connectors::drift::policy::Policy);

impl Policy for Loaded<'_> {
    fn direction(
        &self,
        kind: &str,
        platform: &str,
        tenant: &str,
        path: Option<&str>,
    ) -> Option<Direction> {
        self.0.direction_of(kind, platform, tenant, path)
    }
}

/// Runs `opentide drift fix`: each object read back through its platform in
/// `registry` and deployed through it, each finding resolved as *policy* and
/// the run say, the repository written by the write-back engine.
pub fn run_with(
    args: &Args,
    cx: &Context<'_>,
    registry: &Registry,
    policy: Option<&dyn Policy>,
) -> Report {
    run_with_fs(args, cx, registry, policy, &opentide_workspace::OsFs)
}

/// [`run_with`] writing the repository through *fs*: the disk, in the command;
/// a test's, to see a write that fails to land.
pub fn run_with_fs(
    args: &Args,
    cx: &Context<'_>,
    registry: &Registry,
    policy: Option<&dyn Policy>,
    fs: &dyn opentide_workspace::WriteFs,
) -> Report {
    // `--only` picks a direction among those a run resolves to: with `--to
    // report` none is resolved, so it names nothing.
    if args.to == Some(To::Report) && args.only.is_some() {
        return Report::usage(
            COMMAND,
            "--only cannot be used with --to report: a run that fixes nothing has no \
             direction to keep",
            code::USAGE_ERROR,
            "--only",
            args.only.map(Direction::as_str),
            &["tenant", "repository"],
        );
    }
    let drift::Comparison {
        findings,
        warnings,
        policy: loaded,
    } = match drift::compare(&args.compare, &cx.drift(), registry) {
        Ok(comparison) => comparison,
        Err(report) => return rename(*report),
    };
    // A policy the caller gives (a test's) stands in for the file's.
    let from_file = Loaded(&loaded);
    let policy: &dyn Policy = policy.unwrap_or(&from_file);
    let mut fixes = resolve(&findings, args, policy);
    // The write-back first: one plan over every finding that resolves toward
    // the repository, gated by `validate`, applied before any deploy starts.
    let mut staged = match repository::stage(args, cx, policy, &findings, &mut fixes) {
        Ok(staged) => staged,
        Err(report) => return rename(*report),
    };
    if args.yes {
        repository::apply_write_back(&mut staged, &mut fixes, fs);
    }
    let sent = match repository::sent_with(cx, &findings, &fixes, &staged) {
        Ok(sent) => sent,
        Err(report) => return rename(*report),
    };
    repository::allow_list(args, &findings, &mut fixes, &staged, &sent);
    if args.yes {
        apply(&findings, &mut fixes, args, cx, registry);
    }
    let mut report = report(
        args,
        cx,
        policy,
        &findings,
        &fixes,
        staged.invalid.as_deref(),
    );
    report.warnings.extend(warnings);
    report
}

/// *report*, which `opentide drift`'s code made, as `drift fix`'s.
fn rename(mut report: Report) -> Report {
    COMMAND.clone_into(&mut report.outcome.command);
    report
}

// ---------------------------------------------------------------- direction

/// The direction one difference of *finding* resolves to (`path` its path,
/// `None` for a finding with none): `--to` when given, else the policy. A
/// direction the finding's kind does not support is no direction.
pub(super) fn difference_direction(
    args: &Args,
    policy: &dyn Policy,
    finding: &Finding,
    path: Option<&str>,
) -> Option<Direction> {
    let expected = &finding.expected;
    let direction = match args.to {
        Some(To::Report) => None,
        Some(To::Direction(direction)) => Some(direction),
        None => policy.direction(expected.kind, &expected.platform, &expected.tenant, path),
    };
    direction.filter(|direction| direction.supported_by(expected.kind))
}

/// How a finding's differences resolve.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    /// `--to report`: listed, never fixed.
    Reported,
    /// No difference resolves to a direction.
    Unset,
    /// Every difference that has a direction has this one.
    One(Direction),
    /// Some resolve to `tenant` and some to `repository`.
    Conflict,
    /// `--to` names a direction the kind does not support.
    Unsupported,
}

/// Resolves *finding*: the directions of its differences, ignoring those
/// that resolve to `report` ("One direction per object").
fn verdict(args: &Args, policy: &dyn Policy, finding: &Finding) -> Verdict {
    if args.to == Some(To::Report) {
        return Verdict::Reported;
    }
    if let Some(To::Direction(direction)) = args.to
        && !direction.supported_by(finding.expected.kind)
    {
        return Verdict::Unsupported;
    }
    let paths: Vec<Option<&str>> = if finding.differences.is_empty() {
        vec![None]
    } else {
        finding
            .differences
            .iter()
            .map(|difference| Some(difference.path.as_str()))
            .collect()
    };
    let mut directions: Vec<Direction> = Vec::new();
    for path in paths {
        if let Some(direction) = difference_direction(args, policy, finding, path)
            && !directions.contains(&direction)
        {
            directions.push(direction);
        }
    }
    match directions.as_slice() {
        [] => Verdict::Unset,
        [one] => Verdict::One(*one),
        _ => Verdict::Conflict,
    }
}

/// Whether *finding* is one a fix resolves: an object that drifted, is
/// missing, lingers or was never deployed. An object that was not compared
/// (`unreadable`, `not_reached`, `unsupported`) is neither compared nor fixed.
fn resolvable(finding: &Finding) -> bool {
    finding.is_drift()
}

/// What each finding resolves to, before anything is sent: the plan of a
/// dry run, and of the run that follows it.
#[must_use]
pub fn resolve(findings: &[Finding], args: &Args, policy: &dyn Policy) -> Vec<Fix> {
    findings
        .iter()
        .enumerate()
        .filter(|(_, finding)| resolvable(finding))
        .map(|(index, finding)| resolve_one(index, finding, args, policy))
        .collect()
}

fn resolve_one(index: usize, finding: &Finding, args: &Args, policy: &dyn Policy) -> Fix {
    match verdict(args, policy, finding) {
        Verdict::Reported => Fix::new(index, None, Action::Report, Resolved::Reported),
        Verdict::Unset | Verdict::Unsupported => {
            Fix::new(index, None, Action::Report, Resolved::NoDirection)
        }
        Verdict::Conflict => Fix::new(index, None, Action::Report, Resolved::Conflict),
        Verdict::One(direction) => {
            let mut fix = by_state(index, finding, direction, args);
            if args.only.is_some_and(|only| only != direction) {
                fix.result = Resolved::Excluded;
            }
            fix
        }
    }
}

/// What the table of "Missing, lingering and unmanaged objects" says for a
/// finding in *direction*.
fn by_state(index: usize, finding: &Finding, direction: Direction, args: &Args) -> Fix {
    let only_reported = |code: &str, reason: &str| {
        Fix::new(index, Some(direction), Action::Report, Resolved::Reported)
            .with_reason(code, reason)
    };
    match (direction, finding.state) {
        // An object only the tenant's inflight record binds is a pull
        // request's staging copy: a deploy from here, which reads the state
        // file alone, would create a second one (deployment-state "Drift").
        (Direction::Tenant, "drifted" | "missing")
            if finding.info.contains(&super::drift::STAGED) =>
        {
            only_reported(
                "held_by_inflight_record",
                "the inflight record holds it, not the state file: the pull request's staging \
                 run fixes it",
            )
        }
        (Direction::Tenant, "drifted" | "missing") => {
            Fix::new(index, Some(direction), Action::Deploy, Resolved::Planned)
        }
        (Direction::Tenant, "lingering")
            if finding.expected.kind == sysdig_kinds::FALCO_DEFINITION =>
        {
            only_reported(
                "full_run_needed",
                "a lingering definition is deleted by a full run: opentide deploy --strategy RELEASE",
            )
        }
        (Direction::Tenant, "lingering") => {
            Fix::new(index, Some(direction), Action::Delete, Resolved::Planned)
        }
        (Direction::Repository, "drifted") if finding.differences.is_empty() => Fix::new(
            index,
            Some(direction),
            Action::WriteBack,
            Resolved::NotExpressible,
        )
        .with_reason(
            "no_field_identified",
            "no field was identified, so there is nothing to write back",
        ),
        // Planned here, settled by the write-back stage.
        (Direction::Repository, "drifted") => {
            Fix::new(index, Some(direction), Action::WriteBack, Resolved::Planned)
        }
        (Direction::Repository, "missing") if args.delete => {
            Fix::new(index, Some(direction), Action::WriteBack, Resolved::Planned)
        }
        (Direction::Repository, "missing") => only_reported(
            "delete_not_given",
            "removing the object's block from the repository needs --delete",
        ),
        (Direction::Repository, "lingering") => only_reported(
            "status_is_a_decision",
            "keeping a lingering object means choosing a status, which is a person's decision",
        ),
        (_, _) => only_reported(
            "not_deployed",
            "never deployed, or its deployment state was lost: a create would leave a second copy",
        ),
    }
}

// ------------------------------------------------------------------ writing

/// One tenant's narrowed deploy: the objects a fix names on it.
#[derive(Default)]
struct Group {
    uuids: Vec<String>,
    definitions: Vec<(String, Key)>,
    splunk_macros: Vec<(String, Identity)>,
    fixes: Vec<usize>,
}

/// The id a deploy's result row names the object of *finding* by: a rule's
/// uuid, a Falco entry's `kind/name[/append]`, a Splunk search macro's
/// `splunk_macro/<app>/<stanza>`.
fn row_id(finding: &Finding) -> Option<String> {
    let expected = &finding.expected;
    if expected.kind == splunk_kinds::SEARCH_MACRO {
        let identity = splunk_kinds::identity_of(expected.key.as_ref()?)?;
        return Some(format!(
            "{}/{}/{}",
            super::deploy_macros::KIND,
            identity.app,
            identity.stanza()
        ));
    }
    if expected.kind == sysdig_kinds::FALCO_DEFINITION {
        let key = definition_key(finding)?;
        Some(format!(
            "{}/{}{}",
            key.kind.as_str(),
            key.name,
            if key.append { "/append" } else { "" }
        ))
    } else {
        Some(expected.uuid.clone()).filter(|uuid| !uuid.is_empty())
    }
}

/// The Falco key a finding names (`{kind, name, append}`).
fn definition_key(finding: &Finding) -> Option<Key> {
    let key = finding.expected.key.as_ref()?;
    Some(Key {
        kind: Kind::parse(key.get("kind")?.as_str()?)?,
        name: key.get("name")?.as_str()?.to_owned(),
        append: key.get("append")?.as_bool()?,
    })
}

/// The narrowed deploys of the fixes toward the tenant, one run per tenant:
/// each fix is `applied`, or `failed` with why, and carries the deploy's own
/// rows. After a run fails, the tenants not yet reached are left as they were.
fn apply(
    findings: &[Finding],
    fixes: &mut [Fix],
    args: &Args,
    cx: &Context<'_>,
    registry: &Registry,
) {
    let mut groups: IndexMap<(String, String), Group> = IndexMap::new();
    for (position, fix) in fixes.iter_mut().enumerate() {
        if fix.result != Resolved::Planned || !matches!(fix.action, Action::Deploy | Action::Delete)
        {
            continue;
        }
        let finding = &findings[fix.finding];
        let expected = &finding.expected;
        let group = groups
            .entry((expected.platform.clone(), expected.tenant.clone()))
            .or_default();
        if expected.kind == sysdig_kinds::FALCO_DEFINITION {
            let Some(key) = definition_key(finding) else {
                fix.result = Resolved::Failed;
                fix.reason = Some("the definition's key was not understood".to_owned());
                fix.reason_code = Some("definition_key_unknown".to_owned());
                continue;
            };
            group.definitions.push((expected.tenant.clone(), key));
        } else if expected.kind == splunk_kinds::SEARCH_MACRO {
            let Some(identity) = expected.key.as_ref().and_then(splunk_kinds::identity_of) else {
                fix.result = Resolved::Failed;
                fix.reason = Some("the search macro's key was not understood".to_owned());
                fix.reason_code = Some("definition_key_unknown".to_owned());
                continue;
            };
            group
                .splunk_macros
                .push((expected.tenant.clone(), identity));
        } else if !group.uuids.contains(&expected.uuid) {
            group.uuids.push(expected.uuid.clone());
        }
        group.fixes.push(position);
    }
    let strategies = drift::run_strategies(&args.compare);
    let mut stopped = false;
    for ((platform, tenant), group) in groups {
        if group.fixes.is_empty() {
            continue;
        }
        // A deploy that did not start is `not_attempted`, not `failed`: only
        // one that ran and failed is. A stop for a failure and a stop for
        // Ctrl-C say which.
        let interrupted = (cx.interrupted)();
        if stopped || interrupted {
            let (code, reason) = if stopped {
                ("stopped_after_failure", NOT_ATTEMPTED)
            } else {
                (
                    "interrupted",
                    "the run was interrupted before this deploy started",
                )
            };
            for position in group.fixes {
                fixes[position].result = Resolved::NotAttempted;
                fixes[position].reason = Some(reason.to_owned());
                fixes[position].reason_code = Some(code.to_owned());
            }
            continue;
        }
        let narrowed = deploy_send::Args {
            strategies: strategies.clone(),
            uuids: group.uuids,
            platform: Some(platform),
            // No `keep_deprecated`: a fix's run is never `--all`, so its
            // default (`!all`, `deploy_send::routing`) keeps a deprecated rule.
            // No `skip_promotion`: a fix never rewrites a rule file, and a run
            // that names its rules (`uuids`, `definitions`) never promotes
            // (`deploy_send::reading::promotes`).
            tenants: vec![tenant.clone()],
            definitions: group.definitions,
            splunk_macros: group.splunk_macros,
            // No `verify`: a fix reports its own rows and has no channel for
            // verification warnings, and a read-back window of up to 30 s per
            // tenant would pass unannounced. The next `opentide drift` is the
            // check that the fix held (RFC 0034 verifies `deploy`'s runs).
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
        let rows = rows_of(&sent, &tenant);
        for position in group.fixes {
            let finding = &findings[fixes[position].finding];
            settle(&mut fixes[position], finding, &sent, &rows);
            stopped |= fixes[position].result == Resolved::Failed;
        }
    }
}

/// The result rows of *tenant* in a narrowed deploy's result.
fn rows_of(sent: &Sent, tenant: &str) -> Vec<Json> {
    sent.result
        .get("results")
        .and_then(Json::as_array)
        .map(|rows| {
            rows.iter()
                .filter(|row| row.get("tenant").and_then(Json::as_str) == Some(tenant))
                .cloned()
                .collect()
        })
        .unwrap_or_default()
}

/// What came of *fix* in the run that sent it: its own rows, each `deployed`
/// or not. A deploy that refused the run (`deploy_bulk_refused`, a workspace
/// that would not open) has no row, and its message is the reason.
fn settle(fix: &mut Fix, finding: &Finding, sent: &Sent, rows: &[Json]) {
    let id = row_id(finding);
    fix.deploy = rows
        .iter()
        .filter(|row| row.get("id").and_then(Json::as_str) == id.as_deref())
        .cloned()
        .collect();
    let failed_row = fix
        .deploy
        .iter()
        .find(|row| row.get("status").and_then(Json::as_str) != Some("deployed"));
    if let Some(row) = failed_row {
        let why = ["error", "reason"]
            .iter()
            .find_map(|key| row.get(key).and_then(Json::as_str))
            .unwrap_or("the deploy did not send it");
        fix.reason = Some(why.to_owned());
        fix.reason_code = Some("deploy_failed".to_owned());
        fix.result = Resolved::Failed;
    } else if fix.deploy.is_empty() {
        fix.reason = Some(
            sent.result
                .message
                .clone()
                .filter(|_| sent.result.exit != ExitCode::Success)
                .unwrap_or_else(|| "the deploy sent nothing for it".to_owned()),
        );
        fix.reason_code = Some("deploy_sent_nothing".to_owned());
        fix.result = Resolved::Failed;
    } else {
        fix.result = Resolved::Applied;
    }
}

// ------------------------------------------------------------------- report

/// How many fixes are in *result*.
fn count(fixes: &[Fix], result: Resolved) -> usize {
    fixes.iter().filter(|fix| fix.result == result).count()
}

/// `1 fix`, `2 fixes`, `3 findings`: `fix` is the one noun here that an `s`
/// does not make plural.
fn things(count: usize, one: &str) -> String {
    let plural = (one == "fix").then_some("fixes");
    crate::render::progress::plural(count, one, plural)
}

/// The run's status, exit code, failure and message (specifications
/// `specs/drift.md`, "Fix mode"). When several apply, the first of
/// `drift_fix_failed`, `drift_fix_invalid`, `drift_incomplete`,
/// `drift_unresolved` wins; a comparison that compared nothing is `skipped`;
/// a dry run with a planned action is `planned`.
#[must_use]
pub fn outcome(
    args: &Args,
    findings: &[Finding],
    fixes: &[Fix],
    invalid: Option<&str>,
) -> (Status, ExitCode, Option<Failure>, String) {
    let unchecked = findings
        .iter()
        .filter(|finding| finding.is_unchecked())
        .count();
    let checked = findings
        .iter()
        .filter(|finding| !finding.is_unchecked() && finding.state != "unsupported")
        .count();
    let failed = count(fixes, Resolved::Failed);
    let unresolved = if args.to == Some(To::Report) {
        0
    } else {
        fixes.iter().filter(|fix| fix.result.unresolved()).count()
    };
    let fail = |code: &str, message: String| {
        (
            if code == DRIFT_UNRESOLVED {
                Status::Issues
            } else {
                Status::Failed
            },
            ExitCode::Failure,
            Some(Failure::new(code, message.clone())),
            message,
        )
    };
    if failed > 0 {
        let applied = count(fixes, Resolved::Applied);
        fail(
            DRIFT_FIX_FAILED,
            format!(
                "{} failed, {} applied; what landed is reported, the rest is left as it was",
                things(failed, "fix"),
                things(applied, "other")
            ),
        )
    } else if let Some(message) = invalid {
        fail(DRIFT_FIX_INVALID, message.to_owned())
    } else if unchecked > 0 {
        fail(
            drift::DRIFT_INCOMPLETE,
            format!(
                "{} could not be read back, so they were neither compared nor fixed",
                things(unchecked, "object")
            ),
        )
    } else if unresolved > 0 {
        fail(
            DRIFT_UNRESOLVED,
            format!(
                "{} could not be resolved: no direction, a conflict, a value the repository \
                 cannot express, a state that is only reported, or a deploy that did not start",
                things(unresolved, "finding")
            ),
        )
    } else if checked == 0 {
        (
            Status::Skipped,
            ExitCode::Success,
            None,
            "No object could be compared: no tenant with a read-back is configured".to_owned(),
        )
    } else if args.to == Some(To::Report) {
        let drift = fixes.len();
        (
            Status::Passed,
            ExitCode::Success,
            None,
            format!("{} listed, none fixed", things(drift, "finding")),
        )
    } else if !args.yes && count(fixes, Resolved::Planned) > 0 {
        (
            Status::Other(PLANNED.to_owned()),
            ExitCode::Success,
            None,
            format!(
                "{} planned; nothing was written (pass --yes to apply)",
                things(count(fixes, Resolved::Planned), "fix")
            ),
        )
    } else if fixes.is_empty() {
        (
            Status::Passed,
            ExitCode::Success,
            None,
            format!("{} in sync with the repository", things(checked, "object")),
        )
    } else {
        (
            Status::Passed,
            ExitCode::Success,
            None,
            format!(
                "{} applied, {} left out",
                things(count(fixes, Resolved::Applied), "fix"),
                things(count(fixes, Resolved::Excluded), "finding")
            ),
        )
    }
}

/// `data.fixes[]`: one entry per finding a fix resolves.
fn fix_json(finding: &Finding, fix: &Fix) -> Json {
    let expected = &finding.expected;
    let mut row = Object::new();
    row.insert("kind".into(), Json::str(expected.kind));
    if let Some(key) = &expected.key {
        row.insert("key".into(), key.clone());
    } else {
        row.insert("uuid".into(), Json::str(&expected.uuid));
    }
    row.insert("platform".into(), Json::str(&expected.platform));
    row.insert("tenant".into(), Json::str(&expected.tenant));
    row.insert("state".into(), Json::str(finding.state));
    row.insert(
        "direction".into(),
        fix.direction
            .map_or(Json::Null, |direction| Json::str(direction.as_str())),
    );
    row.insert("action".into(), Json::str(fix.action.name()));
    row.insert("result".into(), Json::str(fix.result.name()));
    if fix.action == Action::WriteBack {
        row.insert(
            "files".into(),
            Json::Array(
                fix.files
                    .iter()
                    .map(|file| {
                        Json::object([
                            ("path", Json::str(&file.path)),
                            (
                                "paths",
                                Json::Array(file.paths.iter().map(Json::str).collect()),
                            ),
                        ])
                    })
                    .collect(),
            ),
        );
    }
    if !fix.deploy.is_empty() {
        row.insert("deploy".into(), Json::Array(fix.deploy.clone()));
    }
    if let Some(code) = &fix.reason_code {
        row.insert("reason_code".into(), Json::str(code));
    }
    if let Some(reason) = &fix.reason {
        row.insert("reason".into(), Json::str(reason));
    }
    Json::Object(row)
}

/// The run's report.
fn report(
    args: &Args,
    cx: &Context<'_>,
    policy: &dyn Policy,
    findings: &[Finding],
    fixes: &[Fix],
    invalid: Option<&str>,
) -> Report {
    let mut data = drift::document_with(findings, &args.compare.kinds, &|finding, difference| {
        difference_direction(args, policy, finding, Some(&difference.path)).map(Direction::as_str)
    });
    data.insert(
        "fixes".into(),
        Json::Array(
            fixes
                .iter()
                .map(|fix| fix_json(&findings[fix.finding], fix))
                .collect(),
        ),
    );
    let mut report = Report::completed(COMMAND, data.clone());
    report.outcome.summary = data
        .get("summary")
        .and_then(Json::as_object)
        .cloned()
        .unwrap_or_default();
    let (status, exit, failure, message) = outcome(args, findings, fixes, invalid);
    report.outcome.status = status;
    report.outcome.exit_code = exit;
    report.outcome.failure = failure;
    report.outcome.message = message;
    if fixes.iter().any(|fix| {
        fix.reason
            .as_deref()
            .is_some_and(|reason| reason.contains("full run"))
    }) {
        report.outcome.next_actions.push(NextAction::new(
            "opentide deploy --strategy RELEASE --dry-run",
            "preview the full run that deletes the lingering definitions",
        ));
    }
    let text = match args.compare.format.as_deref() {
        Some("markdown") => Some(markdown(args, cx, findings, fixes)),
        Some("json") => Some(crate::json::document_text(&Json::Object(data), true)),
        _ => None,
    };
    match (text, args.compare.output.as_deref()) {
        (Some(text), Some(output)) => {
            match super::findings::write_report(Path::new(output), cx.cwd, &text) {
                Ok(path) => {
                    report
                        .outcome
                        .data
                        .insert("output".into(), Json::str(path.to_string_lossy().as_ref()));
                }
                Err(error) => {
                    return Report::failed(
                        COMMAND,
                        ExitCode::Usage,
                        Failure::new(
                            "output_not_written",
                            format!("{output} could not be written: {error}"),
                        ),
                    );
                }
            }
            report.body = text_body(findings, fixes);
        }
        (Some(text), None) => report.whole_stdout = Some(text),
        (None, _) => report.body = text_body(findings, fixes),
    }
    report
}

/// What names a finding's object in a line: a rule's name and uuid, another
/// kind's key.
pub(super) fn label(finding: &Finding) -> String {
    let expected = &finding.expected;
    match &expected.key {
        Some(key) => format!(
            "{} {}",
            expected.kind,
            crate::json::document_text(key, false).trim()
        ),
        None => format!("{} ({})", expected.name, expected.uuid),
    }
}

/// The text modes' body: one line per fix.
fn text_body(findings: &[Finding], fixes: &[Fix]) -> Vec<Block> {
    let lines: Vec<Text> = fixes
        .iter()
        .map(|fix| {
            let finding = &findings[fix.finding];
            Text::plain(&format!(
                "{:<15} {:<10} {:<10} {}/{}  {}",
                fix.result.name(),
                fix.action.name(),
                fix.direction.map_or("-", Direction::as_str),
                finding.expected.platform,
                finding.expected.tenant,
                label(finding)
            ))
        })
        .collect();
    if lines.is_empty() {
        Vec::new()
    } else {
        vec![Block::Lines(lines)]
    }
}

/// The Markdown report: the comparison's, then the fixes table, then a
/// footer that says what was written.
fn markdown(args: &Args, cx: &Context<'_>, findings: &[Finding], fixes: &[Fix]) -> String {
    let applied = count(fixes, Resolved::Applied);
    let footer = if args.yes {
        format!(
            "Generated by `opentide drift fix` {}. {} deployed to tenants.",
            cx.version,
            crate::render::progress::plural(applied, "object", None)
        )
    } else {
        format!(
            "Generated by `opentide drift fix` {}. A dry run: nothing was written to any tenant \
             or to the repository.",
            cx.version
        )
    };
    let mut section = String::new();
    if !fixes.is_empty() {
        section.push_str(
            "## Fixes\n\n| Object | Tenant | Direction | Action | Result |\n|---|---|---|---|---|\n",
        );
        for fix in fixes {
            let finding = &findings[fix.finding];
            section.push_str(&format!(
                "| {} | {}/{} | {} | {} | {} |\n",
                drift::markdown::code_span(&label(finding)),
                finding.expected.platform,
                finding.expected.tenant,
                fix.direction.map_or("none", Direction::as_str),
                fix.action.name(),
                fix.result.name()
            ));
        }
        section.push('\n');
    }
    drift::markdown::render_with(findings, &section, &footer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commands::drift::Expected;
    use crate::commands::result::CommandResult;
    use opentide_connectors::drift::{Difference, Kind as DifferenceKind};

    fn finding(kind: &'static str, state: &'static str, paths: &[&str]) -> Finding {
        Finding {
            expected: Expected {
                platform: "sysdig".into(),
                tenant: "eu3".into(),
                uuid: if kind == drift::RULE || kind == sysdig_kinds::POLICY_MEMBERSHIP {
                    "u-1".into()
                } else {
                    String::new()
                },
                name: "n".into(),
                status: String::new(),
                action: "update".into(),
                body: Json::Null,
                compiled: None,
                kind,
                key: (kind == sysdig_kinds::FALCO_DEFINITION).then(|| {
                    Json::object([
                        ("kind", Json::str("list")),
                        ("name", Json::str("ci")),
                        ("append", Json::Bool(false)),
                    ])
                }),
                policies: None,
            },
            remote_id: Some("1".into()),
            state,
            differences: paths
                .iter()
                .map(|path| Difference {
                    path: (*path).into(),
                    kind: DifferenceKind::Changed,
                    expected: None,
                    observed: None,
                })
                .collect(),
            reason: None,
            info: Vec::new(),
            inflight: None,
            held: None,
            compiled_exclusions: false,
        }
    }

    fn to(direction: Direction) -> Args {
        Args {
            to: Some(To::Direction(direction)),
            ..Args::default()
        }
    }

    fn one(finding: Finding, args: &Args) -> Fix {
        let fixes = resolve(&[finding], args, &NoPolicy);
        assert_eq!(fixes.len(), 1);
        fixes.into_iter().next().unwrap()
    }

    fn shape(fix: &Fix) -> (Option<Direction>, Action, Resolved) {
        (fix.direction, fix.action, fix.result)
    }

    #[test]
    fn toward_the_tenant_each_state_has_its_own_action() {
        let tenant = to(Direction::Tenant);
        let table = [
            ("drifted", Action::Deploy, Resolved::Planned),
            ("missing", Action::Deploy, Resolved::Planned),
            ("lingering", Action::Delete, Resolved::Planned),
            ("not_deployed", Action::Report, Resolved::Reported),
        ];
        for (state, action, result) in table {
            let fix = one(finding(drift::RULE, state, &["a"]), &tenant);
            assert_eq!(
                shape(&fix),
                (Some(Direction::Tenant), action, result),
                "{state}"
            );
        }
    }

    #[test]
    fn a_lingering_definition_is_reported_with_the_full_run_that_deletes_it() {
        let fix = one(
            finding(sysdig_kinds::FALCO_DEFINITION, "lingering", &[]),
            &to(Direction::Tenant),
        );
        assert_eq!(
            shape(&fix),
            (Some(Direction::Tenant), Action::Report, Resolved::Reported)
        );
        assert!(
            fix.reason
                .unwrap()
                .contains("opentide deploy --strategy RELEASE")
        );
    }

    #[test]
    fn toward_the_repository_each_state_has_its_own_action() {
        let repository = to(Direction::Repository);
        let fix = one(finding(drift::RULE, "drifted", &["a"]), &repository);
        assert_eq!(
            shape(&fix),
            (
                Some(Direction::Repository),
                Action::WriteBack,
                Resolved::Planned
            )
        );
        // No field was identified: nothing to write back.
        let fix = one(finding(drift::RULE, "drifted", &[]), &repository);
        assert_eq!(fix.result, Resolved::NotExpressible);
        assert_eq!(fix.action, Action::WriteBack);
        for state in ["lingering", "not_deployed", "missing"] {
            let fix = one(finding(drift::RULE, state, &[]), &repository);
            assert_eq!(
                shape(&fix),
                (
                    Some(Direction::Repository),
                    Action::Report,
                    Resolved::Reported
                ),
                "{state}"
            );
            assert!(fix.reason.is_some(), "{state}");
        }
        // A block is removed only with --delete.
        let mut delete = repository.clone();
        delete.delete = true;
        let fix = one(finding(drift::RULE, "missing", &[]), &delete);
        assert_eq!(
            shape(&fix),
            (
                Some(Direction::Repository),
                Action::WriteBack,
                Resolved::Planned
            )
        );
        // ... and --delete changes nothing else.
        let fix = one(finding(drift::RULE, "lingering", &[]), &delete);
        assert_eq!(fix.result, Resolved::Reported);
    }

    #[test]
    fn a_drifted_finding_is_planned_toward_the_repository_and_a_removal_only_with_delete() {
        let mut args = to(Direction::Repository);
        let findings = [
            finding(drift::RULE, "drifted", &["a"]),
            finding(drift::RULE, "missing", &[]),
            finding(drift::RULE, "lingering", &[]),
        ];
        let fixes = resolve(&findings, &args, &NoPolicy);
        // The write-back stage settles the planned write-backs.
        assert_eq!(
            shape(&fixes[0]),
            (
                Some(Direction::Repository),
                Action::WriteBack,
                Resolved::Planned
            )
        );
        // A removal needs `--delete`; without it the object is reported.
        assert_eq!(fixes[1].result, Resolved::Reported);
        assert_eq!(fixes[1].reason_code.as_deref(), Some("delete_not_given"));
        assert_eq!(fixes[2].result, Resolved::Reported);
        assert_eq!(
            fixes[2].reason_code.as_deref(),
            Some("status_is_a_decision")
        );
        args.delete = true;
        let fixes = resolve(&findings, &args, &NoPolicy);
        assert_eq!(
            shape(&fixes[1]),
            (
                Some(Direction::Repository),
                Action::WriteBack,
                Resolved::Planned
            )
        );
        assert_eq!(fixes[2].result, Resolved::Reported);
    }

    #[test]
    fn a_policy_name_is_resolved_toward_the_repository_only() {
        let name = finding(sysdig_kinds::POLICY_NAME, "drifted", &["name"]);
        let fix = one(name.clone(), &to(Direction::Tenant));
        assert_eq!(shape(&fix), (None, Action::Report, Resolved::NoDirection));
        let fix = one(name, &to(Direction::Repository));
        assert_eq!(fix.result, Resolved::Planned);
        assert!(Direction::Repository.supported_by(sysdig_kinds::POLICY_NAME));
        assert!(!Direction::Tenant.supported_by(sysdig_kinds::POLICY_NAME));
        assert!(Direction::Tenant.supported_by(drift::RULE));
    }

    #[test]
    fn what_was_not_compared_or_is_in_sync_has_no_fix() {
        let findings: Vec<Finding> = [
            "in_sync",
            "inflight",
            "unreadable",
            "not_reached",
            "unsupported",
        ]
        .into_iter()
        .map(|state| finding(drift::RULE, state, &[]))
        .collect();
        assert!(resolve(&findings, &to(Direction::Tenant), &NoPolicy).is_empty());
    }

    #[test]
    fn without_a_direction_a_finding_has_none_and_to_report_lists_it() {
        let drifted = finding(drift::RULE, "drifted", &["a"]);
        let fix = one(drifted.clone(), &Args::default());
        assert_eq!(shape(&fix), (None, Action::Report, Resolved::NoDirection));
        let report = Args {
            to: Some(To::Report),
            ..Args::default()
        };
        let fix = one(drifted, &report);
        assert_eq!(shape(&fix), (None, Action::Report, Resolved::Reported));
    }

    /// A policy that answers by path: `a` the tenant, `b` the repository,
    /// `c` report, nothing else.
    struct Paths;

    impl Policy for Paths {
        fn direction(
            &self,
            kind: &str,
            platform: &str,
            tenant: &str,
            path: Option<&str>,
        ) -> Option<Direction> {
            assert_eq!((kind, platform, tenant), ("rule", "sysdig", "eu3"));
            match path {
                Some("a") => Some(Direction::Tenant),
                Some("b") => Some(Direction::Repository),
                None => Some(Direction::Tenant),
                _ => None,
            }
        }
    }

    fn by_policy(paths: &[&str], state: &'static str) -> Fix {
        let fixes = resolve(
            &[finding(drift::RULE, state, paths)],
            &Args::default(),
            &Paths,
        );
        fixes.into_iter().next().unwrap()
    }

    #[test]
    fn the_policy_decides_per_difference_and_report_is_ignored() {
        assert_eq!(
            by_policy(&["a"], "drifted").direction,
            Some(Direction::Tenant)
        );
        assert_eq!(
            by_policy(&["b"], "drifted").direction,
            Some(Direction::Repository)
        );
        assert_eq!(
            by_policy(&["a", "c"], "drifted").direction,
            Some(Direction::Tenant)
        );
        assert_eq!(by_policy(&["c"], "drifted").result, Resolved::NoDirection);
        // Both directions: nothing is fixed.
        let fix = by_policy(&["a", "b"], "drifted");
        assert_eq!(shape(&fix), (None, Action::Report, Resolved::Conflict));
        // The same direction twice is not a conflict.
        assert_eq!(by_policy(&["a", "a"], "drifted").result, Resolved::Planned);
        // A finding without a path takes the direction of its kind.
        assert_eq!(by_policy(&[], "missing").direction, Some(Direction::Tenant));
        assert_eq!(by_policy(&[], "lingering").action, Action::Delete);
    }

    #[test]
    fn to_wins_over_the_policy_and_ignores_it() {
        struct Never;
        impl Policy for Never {
            fn direction(&self, _: &str, _: &str, _: &str, _: Option<&str>) -> Option<Direction> {
                panic!("the policy is not asked when --to is given");
            }
        }
        let fixes = resolve(
            &[finding(drift::RULE, "drifted", &["a", "b"])],
            &to(Direction::Repository),
            &Never,
        );
        assert_eq!(fixes[0].direction, Some(Direction::Repository));
    }

    #[test]
    fn only_excludes_the_other_direction_and_nothing_else() {
        let findings = [
            finding(drift::RULE, "drifted", &["a"]),
            finding(drift::RULE, "drifted", &["b"]),
            finding(drift::RULE, "drifted", &["c"]),
        ];
        let mut args = Args {
            only: Some(Direction::Tenant),
            ..Args::default()
        };
        let fixes = resolve(&findings, &args, &Paths);
        let results: Vec<Resolved> = fixes.iter().map(|fix| fix.result).collect();
        assert_eq!(
            results,
            [Resolved::Planned, Resolved::Excluded, Resolved::NoDirection]
        );
        // The direction an excluded finding has is kept.
        assert_eq!(fixes[1].direction, Some(Direction::Repository));
        assert_eq!(fixes[1].action, Action::WriteBack);
        args.only = Some(Direction::Repository);
        let fixes = resolve(&findings, &args, &Paths);
        assert_eq!(fixes[0].result, Resolved::Excluded);
        assert_eq!(fixes[1].result, Resolved::Planned);
    }

    #[test]
    fn what_is_unresolved_is_what_the_table_says() {
        for (result, unresolved) in [
            (Resolved::NoDirection, true),
            (Resolved::Conflict, true),
            (Resolved::NotExpressible, true),
            (Resolved::Reported, true),
            (Resolved::NotAttempted, true),
            (Resolved::Planned, false),
            (Resolved::Applied, false),
            (Resolved::Failed, false),
            (Resolved::Excluded, false),
        ] {
            assert_eq!(result.unresolved(), unresolved, "{}", result.name());
        }
    }

    #[test]
    fn the_words_round_trip() {
        assert_eq!(Direction::parse("tenant"), Some(Direction::Tenant));
        assert_eq!(Direction::parse("repository"), Some(Direction::Repository));
        assert_eq!(Direction::parse("report"), None);
        assert_eq!(To::parse("report"), Some(To::Report));
        assert_eq!(To::parse("tenant"), Some(To::Direction(Direction::Tenant)));
        assert_eq!(To::parse("x"), None);
        assert_eq!(Direction::Tenant.as_str(), "tenant");
        assert_eq!(Direction::Repository.as_str(), "repository");
        let actions = [
            (Action::Deploy, "deploy"),
            (Action::WriteBack, "write_back"),
            (Action::Delete, "delete"),
            (Action::Report, "report"),
        ];
        for (action, word) in actions {
            assert_eq!(action.name(), word);
        }
        let results = [
            (Resolved::Planned, "planned"),
            (Resolved::Applied, "applied"),
            (Resolved::Failed, "failed"),
            (Resolved::NotExpressible, "not_expressible"),
            (Resolved::NoDirection, "no_direction"),
            (Resolved::Conflict, "conflict"),
            (Resolved::Reported, "reported"),
            (Resolved::Excluded, "excluded"),
            (Resolved::NotAttempted, "not_attempted"),
        ];
        for (result, word) in results {
            assert_eq!(result.name(), word);
        }
    }

    fn fix_of(result: Resolved) -> Fix {
        Fix::new(0, Some(Direction::Tenant), Action::Deploy, result)
    }

    fn plain(state: &'static str) -> Finding {
        finding(drift::RULE, state, &[])
    }

    fn run_outcome(
        args: &Args,
        findings: &[Finding],
        results: &[Resolved],
    ) -> (Status, ExitCode, Option<String>, String) {
        let fixes: Vec<Fix> = results.iter().copied().map(fix_of).collect();
        let (status, exit, failure, message) = outcome(args, findings, &fixes, None);
        (status, exit, failure.map(|failure| failure.code), message)
    }

    #[test]
    fn a_deploy_that_did_not_start_makes_the_run_unresolved_and_the_gate_outranks_it() {
        let drifted = [plain("drifted")];
        let (status, exit, code, _) =
            run_outcome(&Args::default(), &drifted, &[Resolved::NotAttempted]);
        assert_eq!(
            (status, exit, code.as_deref()),
            (Status::Issues, ExitCode::Failure, Some("drift_unresolved"))
        );
        // `drift_fix_invalid` outranks `drift_unresolved` and `drift_incomplete`,
        // and `drift_fix_failed` outranks it.
        let fixes = [
            fix_of(Resolved::NotAttempted),
            fix_of(Resolved::NoDirection),
        ];
        let (status, exit, failure, message) = outcome(
            &Args::default(),
            &[plain("drifted"), plain("unreadable")],
            &fixes,
            Some("the write-back would fail validate"),
        );
        assert_eq!(
            (status, exit, failure.map(|f| f.code)),
            (
                Status::Failed,
                ExitCode::Failure,
                Some("drift_fix_invalid".to_owned())
            )
        );
        assert_eq!(message, "the write-back would fail validate");
        let (.., failure, _) = outcome(
            &Args::default(),
            &drifted,
            &[fix_of(Resolved::Failed)],
            Some("invalid"),
        );
        assert_eq!(failure.unwrap().code, "drift_fix_failed");
    }

    #[test]
    fn the_exit_table_and_its_precedence() {
        let yes = Args {
            yes: true,
            ..Args::default()
        };
        let dry = Args::default();
        let drifted = [plain("drifted")];
        // A dry run with a planned action.
        let (status, exit, code, message) = run_outcome(&dry, &drifted, &[Resolved::Planned]);
        assert_eq!(
            (status, exit, code),
            (Status::Other("planned".into()), ExitCode::Success, None)
        );
        assert!(
            message.contains("1 fix planned") && message.contains("--yes"),
            "{message}"
        );
        // Applied with --yes.
        let (status, exit, code, message) = run_outcome(&yes, &drifted, &[Resolved::Applied]);
        assert_eq!(
            (status, exit, code),
            (Status::Passed, ExitCode::Success, None)
        );
        assert!(message.contains("1 fix applied"), "{message}");
        // Nothing drifted.
        let (status, exit, _, message) = run_outcome(&dry, &[plain("in_sync")], &[]);
        assert_eq!((status, exit), (Status::Passed, ExitCode::Success));
        assert!(message.contains("1 object in sync"), "{message}");
        // Nothing could be compared.
        let (status, exit, code, _) = run_outcome(&dry, &[plain("unsupported")], &[]);
        assert_eq!(
            (status, exit, code),
            (Status::Skipped, ExitCode::Success, None)
        );
        let (status, ..) = run_outcome(&dry, &[], &[]);
        assert_eq!(status, Status::Skipped);
        // Unresolved.
        let (status, exit, code, _) = run_outcome(&dry, &drifted, &[Resolved::NoDirection]);
        assert_eq!(
            (status, exit, code.as_deref()),
            (Status::Issues, ExitCode::Failure, Some("drift_unresolved"))
        );
        // Excluded findings are not unresolved.
        let (status, exit, ..) = run_outcome(&dry, &drifted, &[Resolved::Excluded]);
        assert_eq!((status, exit), (Status::Passed, ExitCode::Success));
        // Not read.
        let both = [plain("drifted"), plain("unreadable")];
        let (status, exit, code, _) = run_outcome(&dry, &both, &[Resolved::NoDirection]);
        assert_eq!(
            (status, exit, code.as_deref()),
            (Status::Failed, ExitCode::Failure, Some("drift_incomplete"))
        );
        // A failed fix wins over everything.
        let (status, exit, code, message) = run_outcome(
            &yes,
            &both,
            &[Resolved::Failed, Resolved::NoDirection, Resolved::Applied],
        );
        assert_eq!(
            (status, exit, code.as_deref()),
            (Status::Failed, ExitCode::Failure, Some("drift_fix_failed"))
        );
        assert!(
            message.contains("1 fix failed") && message.contains("1 other applied"),
            "{message}"
        );
    }

    #[test]
    fn to_report_passes_unless_an_object_could_not_be_read() {
        let report = Args {
            to: Some(To::Report),
            ..Args::default()
        };
        let drifted = [plain("drifted"), plain("drifted")];
        let (status, exit, code, message) =
            run_outcome(&report, &drifted, &[Resolved::Reported, Resolved::Reported]);
        assert_eq!(
            (status, exit, code),
            (Status::Passed, ExitCode::Success, None)
        );
        assert!(message.contains("2 findings listed"), "{message}");
        let (_, exit, code, _) = run_outcome(
            &report,
            &[plain("drifted"), plain("not_reached")],
            &[Resolved::Reported],
        );
        assert_eq!(
            (exit, code.as_deref()),
            (ExitCode::Failure, Some("drift_incomplete"))
        );
    }

    #[test]
    fn a_planned_run_that_was_applied_is_not_planned() {
        // With --yes a `Planned` result left over (a write-back the engine
        // planned) is not a plan: the run's status is not `planned`.
        let yes = Args {
            yes: true,
            ..Args::default()
        };
        let (status, ..) = run_outcome(&yes, &[plain("drifted")], &[Resolved::Planned]);
        assert_eq!(status, Status::Passed);
    }

    fn sent(rows: Json, exit: ExitCode, message: Option<&str>) -> Sent {
        let mut result = CommandResult {
            exit,
            message: message.map(str::to_owned),
            ..CommandResult::default()
        };
        result.data.insert("results".into(), rows);
        Sent { result }
    }

    fn deploy_row(tenant: &str, id: &str, status: &str, error: Option<&str>) -> Json {
        Json::object([
            ("tenant", Json::str(tenant)),
            ("id", Json::str(id)),
            ("status", Json::str(status)),
            ("error", error.map_or(Json::Null, Json::str)),
        ])
    }

    #[test]
    fn a_fix_is_settled_by_its_own_rows() {
        let finding = plain("drifted");
        let rows = [
            deploy_row("eu3", "u-1", "deployed", None),
            deploy_row("eu3", "u-2", "failed", Some("boom")),
        ];
        let sent = sent(
            Json::Array(rows.to_vec()),
            ExitCode::Failure,
            Some("the run failed"),
        );
        let mut fix = fix_of(Resolved::Planned);
        settle(&mut fix, &finding, &sent, &rows);
        assert_eq!(fix.result, Resolved::Applied);
        assert_eq!(fix.deploy, vec![rows[0].clone()], "only its own row");
        assert!(fix.reason.is_none());
        // Its row failed: the row's error is the reason.
        let mut failed = plain("drifted");
        failed.expected.uuid = "u-2".into();
        let mut fix = fix_of(Resolved::Planned);
        settle(&mut fix, &failed, &sent, &rows);
        assert_eq!(
            (fix.result, fix.reason.as_deref()),
            (Resolved::Failed, Some("boom"))
        );
        // A row that was skipped is not a fix.
        let skipped = [deploy_row("eu3", "u-1", "skipped", None)];
        let mut fix = fix_of(Resolved::Planned);
        settle(&mut fix, &finding, &sent_ok(&skipped), &skipped);
        assert_eq!(fix.result, Resolved::Failed);
        assert!(fix.reason.is_some());
    }

    fn sent_ok(rows: &[Json]) -> Sent {
        sent(Json::Array(rows.to_vec()), ExitCode::Success, None)
    }

    #[test]
    fn a_deploy_that_sent_nothing_for_a_fix_fails_it_with_the_deploys_message() {
        let finding = plain("drifted");
        let refused = sent(
            Json::Array(Vec::new()),
            ExitCode::Usage,
            Some("Nothing was sent. too many"),
        );
        let mut fix = fix_of(Resolved::Planned);
        settle(&mut fix, &finding, &refused, &[]);
        assert_eq!(fix.result, Resolved::Failed);
        assert_eq!(fix.reason.as_deref(), Some("Nothing was sent. too many"));
        // A run that succeeded and sent nothing for it says so, whatever its
        // message.
        let empty = sent(Json::Array(Vec::new()), ExitCode::Success, Some("fine"));
        let mut fix = fix_of(Resolved::Planned);
        settle(&mut fix, &finding, &empty, &[]);
        assert_eq!(
            fix.reason.as_deref(),
            Some("the deploy sent nothing for it")
        );
    }

    #[test]
    fn rows_are_the_tenants_own() {
        let rows = Json::Array(vec![
            deploy_row("eu3", "a", "deployed", None),
            deploy_row("us2", "b", "deployed", None),
        ]);
        let found = rows_of(&sent_ok(&[]), "eu3");
        assert!(found.is_empty());
        let mut result = CommandResult::default();
        result.data.insert("results".into(), rows);
        let found = rows_of(&Sent { result }, "us2");
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].get("id").and_then(Json::as_str), Some("b"));
    }

    #[test]
    fn a_definition_is_named_by_its_key_and_a_rule_by_its_uuid() {
        let definition = finding(sysdig_kinds::FALCO_DEFINITION, "drifted", &[]);
        assert_eq!(row_id(&definition).as_deref(), Some("list/ci"));
        let key = definition_key(&definition).unwrap();
        assert_eq!(
            (key.kind, key.name.as_str(), key.append),
            (Kind::List, "ci", false)
        );
        let mut appended = definition.clone();
        appended.expected.key = Some(Json::object([
            ("kind", Json::str("macro")),
            ("name", Json::str("hook")),
            ("append", Json::Bool(true)),
        ]));
        assert_eq!(row_id(&appended).as_deref(), Some("macro/hook/append"));
        // A key that does not read is no key.
        let mut broken = definition;
        broken.expected.key = Some(Json::object([("kind", Json::str("rule"))]));
        assert!(definition_key(&broken).is_none());
        assert!(row_id(&broken).is_none());
        broken.expected.key = None;
        assert!(definition_key(&broken).is_none());
        assert_eq!(row_id(&plain("drifted")).as_deref(), Some("u-1"));
        let mut bare = plain("drifted");
        bare.expected.uuid = String::new();
        assert!(row_id(&bare).is_none());
    }

    #[test]
    fn a_fix_is_written_with_its_key_direction_action_and_result() {
        let finding = plain("drifted");
        let mut fix = Fix::new(
            0,
            Some(Direction::Repository),
            Action::WriteBack,
            Resolved::Planned,
        );
        fix.files = vec![WrittenFile {
            path: "f.toml".into(),
            paths: vec!["a.b".into()],
        }];
        fix.reason = Some("why".into());
        let json = fix_json(&finding, &fix);
        let text = |key: &str| json.get(key).and_then(Json::as_str).map(str::to_owned);
        assert_eq!(text("kind").as_deref(), Some("rule"));
        assert_eq!(text("uuid").as_deref(), Some("u-1"));
        assert!(json.get("key").is_none());
        assert_eq!(text("platform").as_deref(), Some("sysdig"));
        assert_eq!(text("tenant").as_deref(), Some("eu3"));
        assert_eq!(text("state").as_deref(), Some("drifted"));
        assert_eq!(text("direction").as_deref(), Some("repository"));
        assert_eq!(text("action").as_deref(), Some("write_back"));
        assert_eq!(text("result").as_deref(), Some("planned"));
        assert_eq!(text("reason").as_deref(), Some("why"));
        let files = json.get("files").and_then(Json::as_array).unwrap();
        assert_eq!(files[0].get("path").and_then(Json::as_str), Some("f.toml"));
        assert!(json.get("deploy").is_none());
        // A definition carries its key, not a uuid; a tenant fix has no files.
        let definition = finding_of_definition();
        let json = fix_json(&definition, &fix_of(Resolved::NoDirection));
        assert!(json.get("uuid").is_none());
        assert_eq!(
            json.get("key")
                .and_then(|key| key.get("name"))
                .and_then(Json::as_str),
            Some("ci")
        );
        assert_eq!(json.get("direction").and_then(Json::as_str), Some("tenant"));
        assert!(json.get("files").is_none());
        assert!(json.get("reason").is_none());
        let mut with_rows = fix_of(Resolved::Applied);
        with_rows.deploy = vec![deploy_row("eu3", "u-1", "deployed", None)];
        assert!(fix_json(&finding, &with_rows).get("deploy").is_some());
        let none = Fix::new(0, None, Action::Report, Resolved::Conflict);
        assert_eq!(
            fix_json(&finding, &none).get("direction"),
            Some(&Json::Null)
        );
    }

    fn finding_of_definition() -> Finding {
        finding(sysdig_kinds::FALCO_DEFINITION, "drifted", &[])
    }

    #[test]
    fn no_policy_gives_no_direction() {
        assert_eq!(NoPolicy.direction("rule", "sysdig", "t", Some("p")), None);
    }

    /// The words of `source` that are `snake_case` identifiers of two or more
    /// parts, outside its tests.
    fn words(source: &str) -> Vec<String> {
        let code = source.split("#[cfg(test)]").next().unwrap();
        // Comments (which quote codes in prose) and escaped quotes are not
        // literals' edges.
        let code: String = code
            .lines()
            .map(|line| line.split("//").next().unwrap_or_default())
            .collect::<Vec<_>>()
            .join("\n")
            .replace("\\\"", "");
        code.split('"')
            .skip(1)
            .step_by(2)
            .filter(|word| {
                word.contains('_')
                    && word.bytes().all(|b| b.is_ascii_lowercase() || b == b'_')
                    && !word.starts_with('_')
            })
            .map(str::to_owned)
            .collect()
    }

    #[test]
    fn every_reason_code_the_command_can_give_is_listed_and_documented() {
        const NOT_CODES: &[&str] = &[
            "drift_fix_failed",
            "drift_fix_invalid",
            "drift_incomplete",
            "drift_unresolved",
            "in_sync",
            "no_direction",
            "not_attempted",
            "not_expressible",
            "not_reached",
            "output_not_written",
            "reason_code",
            "write_back",
            "sysdig_falco_definition",
            "sysdig_policy_membership",
            "sysdig_policy_name",
            "policy_id",
        ];
        let listed: Vec<&str> = REASON_CODES.iter().map(|(code, _)| *code).collect();
        let engine: Vec<&str> = opentide_compile::write_back::CODES
            .iter()
            .map(|(code, _)| *code)
            .collect();
        for source in [
            include_str!("drift_fix.rs"),
            include_str!("drift_fix_repository.rs"),
        ] {
            for word in words(source) {
                assert!(
                    listed.contains(&word.as_str())
                        || engine.contains(&word.as_str())
                        || NOT_CODES.contains(&word.as_str()),
                    "`{word}` is in the command's source and is neither a listed code nor a known word"
                );
            }
        }
        // No code is listed twice, and the engine's are not redefined here.
        for code in &listed {
            assert_eq!(listed.iter().filter(|other| *other == code).count(), 1);
            assert!(!engine.contains(code), "{code}");
            // Each is given somewhere.
            let quoted = format!("\"{code}\"");
            let uses = [
                include_str!("drift_fix.rs"),
                include_str!("drift_fix_repository.rs"),
            ]
            .iter()
            .map(|source| {
                source
                    .split("#[cfg(test)]")
                    .next()
                    .unwrap()
                    .matches(&quoted)
                    .count()
            })
            .sum::<usize>();
            assert!(
                uses >= 2,
                "`{code}` is listed and the command never gives it"
            );
        }
        // The page lists every code, the engine's and the command's.
        let page = include_str!("../../../../docs/cli/drift.md");
        for code in listed.iter().chain(engine.iter()) {
            assert!(
                page.contains(&format!("| `{code}` |")),
                "docs/cli/drift.md does not list `{code}`"
            );
        }
    }
}
