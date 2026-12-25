//! `opentide drift`: the rules each tenant holds, compared with the rules
//! the repository would deploy there, and every difference reported.
//!
//! The expected state is the dry run's (`opentide_compile::dry_run`): every
//! rule (`--all`) under both strategies (`PREVIEW` and `RELEASE`), its
//! DISABLEMENT and DELETION blocks kept, each compiled for each tenant it
//! reaches, as `opentide deploy --dry-run` shows it. The remote id is the
//! one a deploy addresses: the rule's UUID, or the vendor id deployment
//! state records. Each rule is then read back through its platform's
//! [`Auditor`], which makes only the read, and decides by the platform's
//! unchanged check (`opentide_connectors::drift`): a
//! rule is in sync exactly when the next deploy would send it nothing.
//!
//! Nothing is written to a tenant. A platform with no read-back is reported
//! `supported: false`, never as a pass. A run that fails for any cause but
//! drift (a configuration that does not load, a plan that fails, a report
//! that cannot be written) exits 2: exit 1 always means a finished
//! comparison. The report prints as text, as the
//! `--json` document, or as Markdown (`--format markdown`) for an issue's
//! body, to stdout or to `--output`.

use std::path::Path;

use indexmap::IndexMap;
use opentide_compile::dry_run::{self, Request};
use opentide_compile::exclusions as compiled_exclusions;
use opentide_compile::{Owned, Rule, datadog, preview, write_back};
use opentide_connectors::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, Auditor, Expect, Held, TenantContext,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::drift::Difference;
use opentide_connectors::drift::policy::{Direction, Policy};
use opentide_connectors::{Environment, Registry};
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::state::shard::StateError;
use opentide_workspace::{OsFs, Workspace};
use tokio_util::sync::CancellationToken;

use super::interrupt::watched;
use super::result::{ExitCode, Status};
use super::{Block, Report, placement};
use crate::env::Env;
use crate::envelope::{Failure, NextAction};
use crate::json::{Json, Object};
use crate::render::text::Text;

pub mod inflight;
mod kinds;
pub(crate) use kinds::STAGED;
pub mod markdown;
pub mod split;

/// The command path.
pub const COMMAND: &str = "drift";

/// `failure.code` of a run that found drift.
pub const DRIFT_FOUND: &str = "drift_found";
/// The note of a `drifted` finding with no difference listed.
pub const NO_FIELD_IDENTIFIED: &str = "no_field_identified";
/// `failure.code` of a run that could not read some tenant or rule, and
/// found no drift in what it read.
pub const DRIFT_INCOMPLETE: &str = "drift_incomplete";

/// `--format`'s values.
pub const FORMATS: [&str; 3] = ["text", "markdown", "json"];

/// The object kinds drift compares (RFC 0024 section 12): a platform
/// registers each kind it deploys. `rule` is every platform's; Sysdig's three
/// others (`sysdig_falco_definition`, `sysdig_policy_membership`,
/// `sysdig_policy_name`) and Splunk's search macros (`splunk_search_macro`)
/// join it with their reads, unchanged checks and parity fixtures.
///
/// The one list, the drift policy's too: `drift.toml` names a kind of it.
pub const KINDS: [&str; 5] = opentide_connectors::drift::policy::KINDS;

/// The kind of a deployed rule.
pub const RULE: &str = opentide_connectors::drift::policy::RULE;

/// The command's arguments.
#[derive(Clone, Debug, Default)]
pub struct Args {
    /// `--platform`: only these platforms (the union); every platform when
    /// empty. A platform given twice counts once.
    pub platforms: Vec<String>,
    /// `--tenant`: only these tenants (by name).
    pub tenants: Vec<String>,
    /// `--strategy`: only the tenants that accept these strategies
    /// (`PREVIEW`, `RELEASE`); both when empty, or `all`.
    pub strategies: Vec<String>,
    /// `--kind`: only these object kinds ([`KINDS`]); every registered kind
    /// when empty.
    pub kinds: Vec<String>,
    /// `--format`: `text` (default), `markdown` or `json` (the report
    /// alone, without the envelope).
    pub format: Option<String>,
    /// `--output`: where `--format`'s report is written instead of stdout.
    pub output: Option<String>,
    /// `--allow-drift`: drift is reported and exits 0 (a run that could not
    /// read a tenant still exits 1).
    pub allow_drift: bool,
    /// `inflight_max_age`: days after which an inflight shard is stale
    /// ([`inflight::STALE_INFLIGHT`]); `None` takes the drift policy's
    /// (`drift.toml`'s `inflight_max_age`, [`inflight::DEFAULT_MAX_AGE`] unless
    /// it sets one).
    pub inflight_max_age: Option<u32>,
    /// Only these (platform, tenant, rule uuid) rules; every rule when
    /// empty. No option spells it: `opentide exclusions hygiene` narrows the
    /// read before a re-arm with it.
    pub only: Vec<(String, String, String)>,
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
    /// The run's time: its UTC date, read once here, is the one the expected
    /// bodies compile their exclusions for.
    pub now: jiff::Timestamp,
}

impl Context<'_> {
    /// What a read of a tenant needs of the run.
    pub(crate) fn host(&self) -> Host<'_> {
        Host {
            env: self.env,
            proxy: self.proxy,
            interrupted: self.interrupted,
        }
    }
}

/// What reading a tenant needs of the command that reads it: the
/// environment, the proxy and Ctrl-C. `opentide drift` and `opentide deploy`
/// (its verification, [`super::deploy_send`]) each have their own context and
/// lend these three to the same reads.
#[derive(Clone, Copy)]
pub(crate) struct Host<'a> {
    /// The environment.
    pub(crate) env: &'a Env,
    /// `--proxy`.
    pub(crate) proxy: Option<&'a str>,
    /// Whether Ctrl-C was pressed.
    pub(crate) interrupted: &'a (dyn Fn() -> bool + Sync),
}

/// One rule on one tenant, as the dry run plans it.
#[derive(Clone, Debug, PartialEq)]
pub struct Expected {
    /// The platform.
    pub platform: String,
    /// The tenant's name.
    pub tenant: String,
    /// The rule's UUID.
    pub uuid: String,
    /// The rule's name.
    pub name: String,
    /// The rule's status in the repository.
    pub status: String,
    /// The plan's action: `create`, `update`, `disable` or `delete`.
    pub action: String,
    /// The compiled body for the tenant (`null` for a delete).
    pub body: Json,
    /// What the platform's deploy hands its deployer, for a platform whose
    /// dry-run `body` is not enough to read the rule back with (Carbon Black
    /// Cloud). Never printed: a report shows differences only.
    pub compiled: Option<Json>,
    /// The object's kind: `rule`, or another of [`KINDS`].
    pub kind: &'static str,
    /// The key a report names an object of another kind by (a Falco entry's
    /// `{kind, name, append}`, a policy's id); `None` for a rule, which its
    /// `uuid` names.
    pub key: Option<Json>,
    /// The policy ids the rule's block names (Sysdig), when it names any.
    pub policies: Option<Vec<i64>>,
}

/// What drift found of one rule on one tenant.
#[derive(Clone, Debug, PartialEq)]
pub struct Finding {
    /// The rule, as expected.
    pub expected: Expected,
    /// The id the tenant was asked for.
    pub remote_id: Option<String>,
    /// The verdict: an `AuditState`'s name, or `not_deployed` (no vendor
    /// id recorded), `unreadable` (the read failed), `not_reached` (the
    /// tenant was not opened) or `unsupported` (no read-back).
    pub state: &'static str,
    /// The fields that differ, for `drifted`.
    pub differences: Vec<Difference>,
    /// Why, for `unreadable`, `not_reached`, `not_deployed` and
    /// `unsupported`: a class and a status with a fixed message, never the
    /// vendor's text or a request's URL.
    pub reason: Option<String>,
    /// The codes that qualify the finding and are information, not drift
    /// (`sysdig_policy_unrecorded`).
    pub info: Vec<&'static str>,
    /// The pull request whose inflight shard the tenant holds
    /// (`inflight`), or whose version it matched neither of (`drifted`).
    pub inflight: Option<inflight::Change>,
    /// What the tenant held, unmasked, for `drifted`: the body each
    /// difference's path resolves in, which a write-back toward the repository
    /// reads. It can hold a secret, so it is never part of a report
    /// ([`Held`] prints a placeholder and does not serialise).
    pub held: Option<Held>,
    /// The tenant's query may hold compiled exclusions, so no field they
    /// compile into is written back toward the repository.
    pub compiled_exclusions: bool,
}

impl Finding {
    /// Whether the finding is drift: the tenant does not hold what the
    /// repository says.
    pub fn is_drift(&self) -> bool {
        matches!(
            self.state,
            "drifted" | "missing" | "lingering" | "not_deployed"
        )
    }

    /// The codes that qualify the finding: `no_field_identified` when the
    /// deploy's check rejects the rule and the profile finds no field that
    /// differs (`drifted`, with no differences).
    pub fn notes(&self) -> Vec<&'static str> {
        let mut notes = Vec::new();
        if self.state == "drifted" && self.differences.is_empty() {
            notes.push(NO_FIELD_IDENTIFIED);
        }
        notes.extend(self.info.iter().copied());
        notes
    }

    /// Whether the report lists the finding: every one that is not in sync,
    /// and one that is, with a note that is information
    /// (`sysdig_policy_unrecorded`).
    pub fn is_listed(&self) -> bool {
        self.state != "in_sync" || !self.info.is_empty()
    }

    /// Whether the rule could not be checked although it should have been.
    pub fn is_unchecked(&self) -> bool {
        matches!(self.state, "unreadable" | "not_reached")
    }

    /// Whether the field at *path* has a reverse mapping toward the
    /// repository for this finding's kind and platform (a difference's
    /// `expressible`).
    pub fn expressible(&self, path: &str) -> bool {
        !(self.compiled_exclusions
            && write_back::compiles_exclusions(&self.expected.platform, path))
            && write_back::Kind::parse(self.expected.kind)
                .is_some_and(|kind| write_back::expressible(kind, &self.expected.platform, path))
    }

    /// The finding as the document holds it.
    pub fn to_json(&self) -> Json {
        self.to_json_with(&|_| None)
    }

    /// The finding as the document holds it, each difference's `direction`
    /// being what *direction* says of it (`tenant`, `repository`), `null` for
    /// none: the direction that would apply under the run's `--to` and the
    /// drift policy.
    pub fn to_json_with(&self, direction: &dyn Fn(&Difference) -> Option<&'static str>) -> Json {
        let mut row = Object::new();
        row.insert("kind".into(), Json::str(self.expected.kind));
        row.insert("platform".into(), Json::str(&self.expected.platform));
        row.insert("tenant".into(), Json::str(&self.expected.tenant));
        if let Some(key) = &self.expected.key {
            // An object of another kind is named by its own key.
            row.insert("key".into(), key.clone());
        } else {
            row.insert("uuid".into(), Json::str(&self.expected.uuid));
            row.insert("name".into(), Json::str(&self.expected.name));
            row.insert("status".into(), Json::str(&self.expected.status));
            row.insert(
                "expect".into(),
                Json::str(expect_name(&self.expected.action)),
            );
        }
        row.insert(
            "remote_id".into(),
            self.remote_id.as_deref().map_or(Json::Null, Json::str),
        );
        row.insert("state".into(), Json::str(self.state));
        row.insert(
            "differences".into(),
            Json::Array(
                self.differences
                    .iter()
                    .map(|difference| {
                        let mut json = difference.to_json();
                        if let Json::Object(members) = &mut json {
                            if let Some(direction) = direction(difference) {
                                members.insert("direction".into(), Json::str(direction));
                            }
                            members.insert(
                                "expressible".into(),
                                Json::Bool(self.expressible(&difference.path)),
                            );
                        }
                        json
                    })
                    .collect(),
            ),
        );
        row.insert(
            "inflight".into(),
            self.inflight
                .as_ref()
                .map_or(Json::Null, inflight::Change::to_json),
        );
        row.insert(
            "notes".into(),
            Json::Array(self.notes().into_iter().map(Json::str).collect()),
        );
        row.insert(
            "reason".into(),
            self.reason.as_deref().map_or(Json::Null, Json::str),
        );
        Json::Object(row)
    }
}

/// What the plan's action expects of the tenant.
pub fn expect_name(action: &str) -> &'static str {
    match action {
        "delete" => "absent",
        "disable" => "disabled",
        _ => "enabled",
    }
}

/// The states a report counts, in the order it prints them.
pub const STATES: [&str; 9] = [
    "in_sync",
    "inflight",
    "drifted",
    "missing",
    "lingering",
    "not_deployed",
    "unreadable",
    "not_reached",
    "unsupported",
];

/// The rules the dry run's `payload` plans, each with its compiled body for
/// its tenant, in the plan's order.
pub fn expectations(payload: &Object) -> Vec<Expected> {
    let empty = Vec::new();
    let changes = payload
        .get("changes")
        .and_then(Json::as_array)
        .unwrap_or(&empty);
    let payloads = payload.get("payloads").and_then(Json::as_object);
    changes
        .iter()
        .filter_map(|change| {
            let text = |key: &str| change.get(key).and_then(Json::as_str).map(str::to_owned);
            let (platform, tenant, uuid) = (text("platform")?, text("tenant")?, text("uuid")?);
            let item = payloads
                .and_then(|payloads| payloads.get(&platform))
                .and_then(Json::as_array)
                .and_then(|items| {
                    items
                        .iter()
                        .find(|item| item.get("uuid").and_then(Json::as_str) == Some(&uuid))
                });
            let body = item.map_or(Json::Null, |item| body_for(item, &tenant));
            // The policy ids the block names (Sysdig's item shows them beside
            // its body), when it names any.
            let item_policies = item
                .and_then(|item| item.get("policies"))
                .and_then(Json::as_array)
                .map(|ids| ids.iter().filter_map(Json::as_i64).collect::<Vec<i64>>());
            Some(Expected {
                platform,
                tenant,
                name: text("name").unwrap_or_default(),
                status: text("status").unwrap_or_default(),
                action: text("action").unwrap_or_default(),
                uuid,
                body,
                compiled: None,
                kind: RULE,
                key: None,
                policies: item_policies,
            })
        })
        .collect()
}

/// The body a payload's item compiles for `tenant`: its `bodies` entry for
/// the tenant, else its `api_request`; a `{"method", "path", "body"}`
/// request is its `body`.
fn body_for(item: &Json, tenant: &str) -> Json {
    let entry = item
        .get("bodies")
        .and_then(|bodies| bodies.get(tenant))
        .or_else(|| item.get("api_request"))
        .cloned()
        .unwrap_or(Json::Null);
    match entry.get("body") {
        Some(body) if entry.get("method").is_some() || entry.get("path").is_some() => body.clone(),
        _ => entry,
    }
}

/// The id a deploy addresses the rule by on the tenant, as a run sees it:
/// the vendor id deployment state records, for a platform that keeps one;
/// the rule's UUID otherwise. Where the inflight id record is state too
/// (*records*: a tenant that accepts only `PREVIEW`, deployment-state 1.23,
/// "Drift", or the run that writes the record), its binding after the
/// shard's ([`opentide_workspace::state::inflight::seen_id`]).
///
/// # Errors
///
/// *records*, and the shard or the record does not read: what the tenant
/// holds the rule under is not known.
pub(crate) fn seen_remote_id(
    root: &Path,
    expected: &Expected,
    records: bool,
) -> Result<Option<String>, StateError> {
    let uuid = || Some(expected.uuid.clone());
    if !opentide_workspace::state::stores_ids(&expected.platform) {
        return Ok(uuid());
    }
    let recorded = if records {
        opentide_workspace::state::inflight::seen_id(
            &OsFs,
            root,
            &expected.uuid,
            &expected.platform,
            &expected.tenant,
            true,
        )?
    } else {
        opentide_compile::plan::state_id(
            &OsFs,
            root,
            &expected.uuid,
            &expected.platform,
            &expected.tenant,
        )
    };
    let recorded = || recorded.clone();
    // HarfangLab keeps a YARA file's id alone: a Sigma rule is addressed by
    // its uuid. A YARA file with no recorded id is read under its uuid, which
    // the tenant never keeps as a file's id, and the auditor finds it by its
    // marker (harfanglab-1.0, "Drift read-back"). A deletion read back names
    // no kind: the recorded id, else the uuid (one with no recorded id has no
    // write at all, `[]`).
    if expected.platform == opentide_compile::harfanglab::PLATFORM {
        use opentide_compile::harfanglab::Kind;
        return Ok(
            match opentide_connectors::harfanglab::expectation(&expected.body) {
                Some((Kind::Sigma, _)) => uuid(),
                Some((Kind::Yara, _)) => recorded().or_else(uuid),
                None if expected.action == "delete" => recorded().or_else(uuid),
                None => recorded(),
            },
        );
    }
    Ok(recorded())
}

/// Whether *rule* is a HarfangLab YARA rule read under *id* with no binding: its uuid, which
/// the tenant never keeps as a file's id ([`seen_remote_id`]), so the auditor finds the file by its
/// marker.
pub(crate) fn unbound_yara(rule: &Expected, id: &str) -> bool {
    use opentide_compile::harfanglab::{Kind, PLATFORM};
    rule.platform == PLATFORM
        && id == rule.uuid
        && !matches!(
            opentide_connectors::harfanglab::expectation(&rule.body),
            Some((Kind::Sigma, _))
        )
}

/// The id a report names *rule* by, read under *id*: the binding, or the id opentide derives
/// on a platform that assigns none (drift.md, "Remote id"). An unbound HarfangLab YARA rule
/// ([`unbound_yara`]) has none until its lookup finds a file (`Audit::found`).
fn reported_id(rule: &Expected, id: &str) -> Option<String> {
    (!unbound_yara(rule, id)).then(|| id.to_owned())
}

/// Runs `opentide drift` with the built-in platforms.
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    let environment = Environment::from_pairs(cx.env.iter());
    run_with(args, cx, &opentide_connectors::builtin_with(&environment))
}

/// The usage error `args` is, when it is one: a `--format` or a `--kind` that
/// is not one of its values.
fn usage_error(args: &Args) -> Option<Report> {
    if let Some(format) = args.format.as_deref()
        && !FORMATS.contains(&format)
    {
        return Some(Report::usage(
            COMMAND,
            format!(
                "--format must be one of {}, not {format}",
                FORMATS.join(", ")
            ),
            "usage_invalid_choice",
            "--format",
            Some(format),
            &FORMATS,
        ));
    }
    if let Some(kind) = args
        .kinds
        .iter()
        .find(|kind| !KINDS.contains(&kind.as_str()))
    {
        return Some(Report::usage(
            COMMAND,
            format!(
                "--kind must be one of the registered kinds ({}), not {kind}",
                KINDS.join(", ")
            ),
            "usage_invalid_choice",
            "--kind",
            Some(kind),
            &KINDS,
        ));
    }
    None
}

/// `--tenant` names that no platform in scope configures: a typo would
/// otherwise compare nothing and pass, as `opentide query` and `backtest`
/// refuse it.
///
/// # Errors
///
/// The usage error (exit 2, `--tenant`) naming the first unknown tenant, the
/// closest configured one when there is one, and the configured ones.
fn check_tenants(args: &Args, owned: &Owned, registry: &Registry) -> Result<(), Box<Report>> {
    let mut ids: Vec<&str> = opentide_schema::platforms::PlatformId::ALL
        .into_iter()
        .map(opentide_schema::platforms::PlatformId::as_str)
        .collect();
    ids.extend(registry.ids());
    ids.sort_unstable();
    ids.dedup();
    let mut configured: Vec<&str> = ids
        .into_iter()
        .filter(|id| args.platforms.is_empty() || args.platforms.iter().any(|name| name == id))
        .flat_map(|id| owned.config.tenants(id))
        .map(|tenant| tenant.name.as_str())
        .collect();
    configured.sort_unstable();
    configured.dedup();
    let Some(unknown) = args
        .tenants
        .iter()
        .find(|name| !configured.contains(&name.as_str()))
    else {
        return Ok(());
    };
    Err(Box::new(Report::usage(
        COMMAND,
        format!(
            "no tenant named {unknown:?} on the platforms in scope; configured: {}",
            if configured.is_empty() {
                "none".to_owned()
            } else {
                configured.join(", ")
            }
        ),
        "usage_invalid_value",
        "--tenant",
        Some(unknown),
        &configured,
    )))
}

/// What *workspace* owns (its vocabularies and configuration), or the report of
/// why it cannot be read.
fn owned_of(workspace: &Workspace) -> Result<Owned, Box<Report>> {
    Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .map_err(|error| {
        Box::new(Report::failed(
            COMMAND,
            ExitCode::Usage,
            Failure::new(error.code(), error.to_string()),
        ))
    })
}

/// The drift policy of *workspace*: its `drift.toml`, layered with the parent
/// instance's. One that does not read, or is ambiguous, stops the run before
/// anything is compared (`drift_policy_invalid`, exit 2).
fn load_policy(workspace: &Workspace) -> Result<Policy, Box<Report>> {
    Policy::load(
        workspace.fs().as_ref(),
        &workspace.configuration().folders,
        &crate::plugins::plugin_ids(),
    )
    .map_err(|invalid| Box::new(policy_invalid(workspace.root(), &invalid)))
}

/// The days after which an inflight shard is stale: the run's own, else the
/// policy's `inflight_max_age`, narrowed to the `u32` the shard check counts
/// in. A number of days beyond it is as good as it, so the narrowing
/// saturates and nothing overflows.
fn max_age(args: &Args, policy: &Policy) -> u32 {
    args.inflight_max_age
        .unwrap_or_else(|| u32::try_from(policy.inflight_max_age()).unwrap_or(u32::MAX))
}

/// The report of a drift policy that is invalid, exit 2: the failure names each
/// fault at its file, line and column, and `diagnostics` holds them as
/// `opentide validate` reports them. *root* is the workspace's.
pub fn policy_invalid(
    root: &Path,
    invalid: &opentide_connectors::drift::policy::Invalid,
) -> Report {
    use opentide_connectors::drift::policy::{CODE, FILE};
    use opentide_workspace::validate::line_and_column;
    let mut messages = Vec::new();
    let mut diagnostics = Vec::new();
    for issue in &invalid.issues {
        let file = issue.file.clone().unwrap_or_else(|| root.join(FILE));
        let text = std::fs::read_to_string(&file).unwrap_or_default();
        let span = issue.span.clone().unwrap_or(0..0);
        let (line, column) = line_and_column(&text, span.start);
        let (end_line, end_column) = line_and_column(&text, span.end);
        let shown = file
            .strip_prefix(root)
            .map_or_else(|_| file.clone(), Path::to_path_buf)
            .to_string_lossy()
            .replace('\\', "/");
        messages.push(format!("{shown}:{line}:{column}: {}", issue.message));
        diagnostics.push(Json::object([
            ("code", Json::str(CODE)),
            ("severity", Json::str("error")),
            (
                "message",
                Json::str(format!("drift.toml: {}", issue.message)),
            ),
            ("path", Json::str(&shown)),
            ("file_path", Json::str(file.to_string_lossy().as_ref())),
            ("line", Json::from(line)),
            ("column", Json::from(column)),
            ("end_line", Json::from(end_line)),
            ("end_column", Json::from(end_column)),
            (
                "explain",
                Json::str("opentide explain drift_policy_invalid"),
            ),
        ]));
    }
    let mut report = Report::failed(
        COMMAND,
        ExitCode::Usage,
        Failure::new(CODE, messages.join("; ")),
    );
    report
        .outcome
        .data
        .insert("diagnostics".to_owned(), Json::Array(diagnostics));
    report
}

/// Runs `opentide drift`, each rule read back through its platform in
/// `registry` (the built-in platforms, or a test's scripted ones).
pub fn run_with(args: &Args, cx: &Context<'_>, registry: &Registry) -> Report {
    match compare(args, cx, registry) {
        Ok(comparison) => {
            let mut report = report(args, cx, &comparison.findings, &comparison.policy);
            report.warnings.extend(comparison.warnings);
            report
        }
        Err(report) => *report,
    }
}

/// The strategies the comparison runs the dry run under: `--strategy`'s, or
/// both when it names none (or `all`).
pub fn run_strategies(args: &Args) -> Vec<String> {
    if args.strategies.is_empty() || args.strategies.iter().any(|s| s == "all") {
        vec!["PREVIEW".into(), "RELEASE".into()]
    } else {
        args.strategies.clone()
    }
}

/// What [`compare`] found: one [`Finding`] per object read, and the warnings
/// the run raised on the way (an inflight shard that could not be planned),
/// which the report of `drift` and of `drift fix` both carry.
#[derive(Debug)]
pub struct Comparison {
    /// One per expected object, and per held object nothing expects.
    pub findings: Vec<Finding>,
    /// Warnings for the report.
    pub warnings: Vec<String>,
    /// The drift policy (`drift.toml`) the run was held to: the direction of
    /// each finding's differences.
    pub policy: Policy,
}

/// The rules' reads began the run for the platform they read; a run with no
/// Sysdig rule begins it here, before any tenant is read for another kind.
fn begin_sysdig_run(rules: &[Expected], registry: &Registry) {
    if !rules
        .iter()
        .any(|rule| rule.platform == PlatformId::Sysdig.as_str())
        && let Some(auditor) = registry
            .get(PlatformId::Sysdig.as_str())
            .and_then(|connector| connector.auditor())
    {
        auditor.begin_run();
    }
}

/// The comparison `opentide drift` makes, without its report: every expected
/// object read back from its tenant, one [`Finding`] each. An `Err` is the
/// report of a run that kept the comparison from running (a usage error, a
/// workspace that does not load, a plan that fails). Reads only: `opentide
/// drift fix` (`super::drift_fix`) starts from the same comparison.
///
/// # Errors
///
/// The report of the run that could not compare.
pub fn compare(
    args: &Args,
    cx: &Context<'_>,
    registry: &Registry,
) -> Result<Comparison, Box<Report>> {
    if let Some(usage) = usage_error(args) {
        return Err(Box::new(usage));
    }
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = match super::open_for(COMMAND, options) {
        Ok(workspace) => workspace,
        Err(refused) => return Err(Box::new(not_a_comparison(*refused))),
    };
    let policy = load_policy(&workspace)?;
    let owned = owned_of(&workspace)?.with_today(compiled_exclusions::day(cx.now));
    let platforms = distinct(&args.platforms);
    check_tenants(args, &owned, registry)?;
    // No `cwd`: the plan reads it to resolve a selection's relative `--file`
    // values, and drift selects by no uuid or file; and to shorten the paths
    // in its `warnings`, and drift reads none of them (`plan_failure` reads
    // the usage, `message`, `code` and `diagnostics`; `expectations` reads
    // `changes` and `payloads`). Should drift ever show the plan's warnings,
    // set it: an empty `cwd` would show their paths whole.
    let request = Request {
        records_inflight: false,
        strategies: run_strategies(args),
        all: true,
        platforms: platforms.clone(),
        keep_deprecated: Some(true),
        plugins: crate::plugins::plugin_ids(),
        ..Request::default()
    };
    let env = |name: &str| cx.env.get(name).map(str::to_owned);
    let root = workspace.root().to_path_buf();
    let changed =
        |rules: &Path, folder: &str| dry_run::git_scope(&root, cx.cwd, &env, rules, folder);
    let is_set = |name: &str| cx.env.get(name).is_some();
    let outcome = dry_run::run(&workspace, &owned, &request, &changed, &is_set);
    if outcome.usage.is_some() || (outcome.exit_code != 0 && !only_rules_failed(&outcome)) {
        return Err(Box::new(plan_failure(&outcome)));
    }
    let versions = GraylogVersions::new(&owned, cx.host());
    // A rule that did not compile for its platform is reported on each of its tenants, and the
    // rest is compared (#4223): the selection is split before anything is read.
    let (expected, not_compiled_findings) = split_selection(
        &outcome.payload,
        |rule| in_scope(args, &platforms, rule),
        |rule| compared(rule, &workspace, &owned, registry, &versions),
    );
    let (not_compiled_findings, mut warnings) =
        carried(&outcome, compares(&args.kinds, RULE), not_compiled_findings)?;
    // The shards of open pull requests, on the tenants that accept only
    // PREVIEW: each rule with one is expected a second time.
    let plan = inflight::Plan {
        workspace: &workspace,
        owned: &owned,
        request: &request,
        scope: &changed,
        is_set: &is_set,
        now: cx.now,
        max_age: max_age(args, &policy),
    };
    let shards = read_shards(args, &plan, &expected, registry, &versions);
    // `--kind` narrows what is read; a rule's memberships are planned from
    // the same dry run whether or not its body is compared.
    let mut rules: Vec<Expected> = if compares(&args.kinds, RULE) {
        expected.clone()
    } else {
        Vec::new()
    };
    // A rule only a shard holds is expected where the shard applies.
    rules.extend(
        shards
            .added()
            .into_iter()
            .filter(|rule| on_platforms(&platforms, rule)),
    );
    let mut findings = audit_all(&rules, &owned, &workspace, cx, registry, &shards, &versions);
    settle_added(&mut findings, &shards);
    findings.extend(not_compiled_findings);
    // A stale shard is said beside the finding of its rule, whatever the
    // state (a rule never deployed has one too).
    for finding in &mut findings {
        if shards.is_stale(&finding.expected) {
            finding.info.push(inflight::STALE_INFLIGHT);
        }
    }
    let strategies = status_strategies(&request.strategies);
    let others = kinds::items(
        &kinds::Scope {
            selected: &args.kinds,
            only_platforms: &platforms,
            tenants: &args.tenants,
            strategies: &strategies,
            env: cx.env,
        },
        &workspace,
        &owned,
        &root,
        &expected,
    );
    if !others.is_empty() {
        begin_sysdig_run(&rules, registry);
        findings.extend(kinds::audit(&others, &owned, cx, registry));
    }
    note_exclusions(&mut findings, &workspace, &owned, &mut warnings);
    crate::app::release(workspace);
    warnings.extend(shards.warnings);
    Ok(Comparison {
        findings,
        warnings,
        policy,
    })
}

/// What exclusions say of each rule's finding (drift, "The expectation"):
/// whether the tenant's query may hold compiled ones, and the note
/// `exclusion_expired` on a drifted rule whose record holds an entry that no
/// longer applies on the run's date.
fn note_exclusions(
    findings: &mut [Finding],
    workspace: &Workspace,
    owned: &Owned,
    warnings: &mut Vec<String>,
) {
    use compiled_exclusions::hygiene;
    let index = workspace.index();
    let cx = owned.context(index);
    for finding in findings.iter_mut().filter(|f| f.expected.kind == RULE) {
        let (platform, tenant) = (&finding.expected.platform, &finding.expected.tenant);
        let Some(id) = PlatformId::parse(platform).filter(|id| compiled_exclusions::compiles(*id))
        else {
            continue;
        };
        let Some((object, root)) = index
            .get("rule", &finding.expected.uuid)
            .and_then(|object| Some((object, object.root()?)))
        else {
            continue;
        };
        finding.compiled_exclusions = compiled_exclusions::may_be_held_compiled(
            &owned.config.exclusions,
            workspace.fs().as_ref(),
            workspace.root(),
            &Json::from_node(root),
            &finding.expected.uuid,
            id,
            tenant,
        );
        if finding.state != "drifted" {
            continue;
        }
        let recorded = match compiled_exclusions::recorded(
            workspace.fs().as_ref(),
            workspace.root(),
            &finding.expected.uuid,
            platform,
            tenant,
        ) {
            Ok(recorded) => recorded,
            Err(error) => {
                warnings.push(format!(
                    "{}: its record of applied exclusions does not read: {error}",
                    finding.expected.name
                ));
                continue;
            }
        };
        let rule = Rule::new(root, Some(object.path.to_string_lossy().into_owned()));
        // A block that does not compile has no drifted finding.
        let Ok(now) = compiled_exclusions::compiled_block(&cx, &rule, id, tenant) else {
            continue;
        };
        let gone = hygiene::differences(&recorded, &hygiene::applied(now), owned.today)
            .iter()
            .any(|(_, change)| {
                matches!(change, hygiene::Change::Expired | hygiene::Change::Removed)
            });
        if gone {
            finding.info.push(opentide_core::codes::EXCLUSION_EXPIRED);
        }
    }
}

/// A rule only a shard holds (a new rule of an open pull request) has the
/// shard's expectation alone: held as the shard has it, it is `inflight`;
/// held otherwise, `drifted` against the shard; not held, not drift: the pull
/// request's rule was not deployed, which is no finding. A read that failed
/// stays as it is.
fn settle_added(findings: &mut Vec<Finding>, shards: &inflight::Inflight) {
    findings.retain_mut(|finding| {
        let Some(shard) = shards
            .of(&finding.expected)
            .filter(|alternative| alternative.added)
        else {
            return true;
        };
        match finding.state {
            "in_sync" => {
                finding.state = "inflight";
                finding.inflight = Some(shard.change.clone());
                // Held is for `drifted` alone: nothing is written back from an
                // inflight finding.
                finding.held = None;
                true
            }
            "drifted" => {
                finding.inflight = Some(shard.change.clone());
                true
            }
            "missing" | "not_deployed" => false,
            _ => true,
        }
    });
}

/// The strategies a run asks for, as the plan names them.
fn status_strategies(names: &[String]) -> Vec<opentide_compile::strategy::StatusStrategy> {
    names
        .iter()
        .filter_map(|name| match name.as_str() {
            "PREVIEW" => Some(opentide_compile::strategy::StatusStrategy::Preview),
            "RELEASE" => Some(opentide_compile::strategy::StatusStrategy::Release),
            _ => None,
        })
        .collect()
}

/// The inflight shards of the workspace, planned and ready to be read against:
/// none when the run does not compare rules.
fn read_shards(
    args: &Args,
    plan: &inflight::Plan<'_>,
    expected: &[Expected],
    registry: &Registry,
    versions: &GraylogVersions<'_>,
) -> inflight::Inflight {
    if !compares(&args.kinds, RULE) {
        return inflight::Inflight::default();
    }
    inflight::read(plan, expected, |overlaid, planned| {
        planned
            .into_iter()
            .filter(|rule| args.tenants.is_empty() || args.tenants.contains(&rule.tenant))
            .map(|rule| compared(rule, overlaid, plan.owned, registry, versions))
            .collect()
    })
}

/// Whether the run compares *kind*: `--kind` names it, or names none.
fn compares(selected: &[String], kind: &str) -> bool {
    selected.is_empty() || selected.iter().any(|name| name == kind)
}

/// Whether *rule* is on a platform the run was asked for (all, when none).
fn on_platforms(platforms: &[String], rule: &Expected) -> bool {
    platforms.is_empty() || platforms.contains(&rule.platform)
}

/// Whether *rule* is on a tenant and a platform the run was asked for.
fn in_scope(args: &Args, platforms: &[String], rule: &Expected) -> bool {
    (args.tenants.is_empty() || args.tenants.contains(&rule.tenant))
        && on_platforms(platforms, rule)
        && (args.only.is_empty()
            || args.only.iter().any(|(platform, tenant, uuid)| {
                *platform == rule.platform && *tenant == rule.tenant && *uuid == rule.uuid
            }))
}

/// `platforms` without a repeat, in the order first given.
fn distinct(platforms: &[String]) -> Vec<String> {
    let mut seen: Vec<String> = Vec::new();
    for platform in platforms {
        if !seen.contains(platform) {
            seen.push(platform.clone());
        }
    }
    seen
}

/// The kinds a platform registers: every platform's `rule`, Sysdig's three
/// others and Splunk's search macros.
fn registered(platform: &str) -> Vec<&'static str> {
    KINDS
        .into_iter()
        .filter(|kind| {
            opentide_connectors::drift::policy::platform_of(kind)
                .is_none_or(|home| home == platform)
        })
        .collect()
}

/// *rule* with what its platform's read-back needs beyond the dry run's body.
///
/// When its auditor asks ([`Auditor::wants_compiled`]): the body a deploy hands
/// the deployer, compiled as the dry run compiles the rule for its tenant.
/// Carbon Black Cloud is the one auditor that asks, so the compile called is
/// its own ([`preview::carbon_black_body`]); another platform that asks adds
/// its compile here.
///
/// A Graylog rule's body depends on the version the tenant runs, which a dry
/// run does not ask (it compiles for the newest): the body is compiled again
/// for the version a deploy would read from the tenant ([`GraylogVersions`],
/// [`preview::graylog_body`]).
///
/// A Datadog rule whose queries name other rules is compiled again with the ids
/// the tenant's deployment state records for them, the inflight id record's too
/// when the run reads it (*records*, as [`seen_remote_id`]): the dry run shows
/// `<rule:UUID>`, which would never equal the held query ([`preview::datadog_body`],
/// #4722).
pub(crate) fn with_compiled(
    mut rule: Expected,
    workspace: &Workspace,
    owned: &Owned,
    registry: &Registry,
    versions: &GraylogVersions<'_>,
    records: bool,
) -> Expected {
    // A disable's body is `isEnabled` alone, and a delete has none: neither
    // names a rule.
    if rule.platform == datadog::PLATFORM && rule.body.get("queries").is_some() {
        let index = workspace.index();
        let cx = owned.context(index);
        let compiled = rule_file(workspace, &rule.uuid)
            .filter(|file| !datadog::referenced_rules(file).is_empty())
            .and_then(|file| {
                let root = workspace.root();
                let ids = datadog::recorded_ids(&OsFs, root, &rule.tenant, &file, records);
                preview::datadog_body(&cx, &file, &rule.tenant, &ids)
            });
        if let Some(body) = compiled {
            rule.body = body;
        }
        return rule;
    }
    if rule.platform == GRAYLOG && !rule.body.is_null() {
        // A tenant whose version cannot be read keeps the dry run's body: the
        // tenant is then not read either ([`audit_tenant`]).
        if let Ok(version) = versions.of(&rule.tenant) {
            let index = workspace.index();
            let cx = owned.context(index);
            let compiled = rule_file(workspace, &rule.uuid)
                .and_then(|file| preview::graylog_body(&cx, &file, &rule.tenant, version));
            if let Some(body) = compiled {
                rule.body = body;
            }
        }
        return rule;
    }
    let asks = registry
        .get(&rule.platform)
        .and_then(|platform| platform.auditor())
        .is_some_and(Auditor::wants_compiled);
    if !asks {
        return rule;
    }
    let index = workspace.index();
    let cx = owned.context(index);
    rule.compiled = rule_file(workspace, &rule.uuid)
        .and_then(|file| preview::carbon_black_body(&cx, &file, &rule.tenant));
    rule
}

/// *rule* as drift compares it: [`with_compiled`], with the inflight id records
/// of the tenants whose state they are.
fn compared(
    rule: Expected,
    workspace: &Workspace,
    owned: &Owned,
    registry: &Registry,
    versions: &GraylogVersions<'_>,
) -> Expected {
    let records = inflight::takes_shards(owned, &rule.platform, &rule.tenant);
    with_compiled(rule, workspace, owned, registry, versions, records)
}

/// The rule *uuid* of *workspace*, from its file.
fn rule_file(workspace: &Workspace, uuid: &str) -> Option<Rule> {
    let object = workspace.index().get("rule", uuid)?;
    let path = object.path.to_string_lossy().into_owned();
    Some(Rule::new(object.root()?, Some(path)))
}

/// The error of the first inflight id record that does not read among the
/// rules a Datadog *rule* names, when the tenant's state is the record too
/// (*records*): a deploy refuses the rule with it, and which ids the held
/// query should name is not known.
fn unreadable_reference(
    workspace: &Workspace,
    rule: &Expected,
    records: bool,
) -> Option<StateError> {
    if rule.platform != datadog::PLATFORM || rule.body.get("queries").is_none() {
        return None;
    }
    let file = rule_file(workspace, &rule.uuid)?;
    datadog::unreadable_record(&OsFs, workspace.root(), &rule.tenant, &file, records)
}

/// The platform whose body depends on the version the tenant runs.
const GRAYLOG: &str = opentide_schema::platforms::PlatformId::Graylog.as_str();

/// The version each Graylog tenant runs, read once per run the way
/// `opentide deploy` reads it before any write
/// ([`opentide_connectors::graylog::Graylog::read_version`]), when a rule
/// of the tenant first needs it.
pub(crate) struct GraylogVersions<'a> {
    owned: &'a Owned,
    host: Host<'a>,
    environment: Environment,
    read: std::cell::RefCell<
        IndexMap<String, Result<opentide_compile::graylog::Version, AuditError>>,
    >,
}

impl<'a> GraylogVersions<'a> {
    pub(crate) fn new(owned: &'a Owned, host: Host<'a>) -> Self {
        Self {
            owned,
            host,
            environment: Environment::from_pairs(host.env.iter()),
            read: std::cell::RefCell::default(),
        }
    }

    /// The version `tenant` runs, or why it is not known: the tenant cannot
    /// be opened, or answers its version with a refusal (a version below the
    /// one opentide deploys to included).
    pub(crate) fn of(
        &self,
        tenant: &str,
    ) -> Result<opentide_compile::graylog::Version, AuditError> {
        if let Some(read) = self.read.borrow().get(tenant) {
            return *read;
        }
        let read = self.read_from(tenant);
        self.read.borrow_mut().insert(tenant.to_owned(), read);
        read
    }

    fn read_from(&self, tenant: &str) -> Result<opentide_compile::graylog::Version, AuditError> {
        let setup = opentide_compile::plan::tenants(&self.owned.config, &PlatformKey::new(GRAYLOG))
            .iter()
            .find(|table| table.name == tenant)
            .and_then(|table| table.setup.as_object().cloned())
            .unwrap_or_default();
        let (connected, http) = opentide_connectors::deploy_connection(
            GRAYLOG,
            tenant,
            &setup,
            &self.environment,
            Resolve::Required,
            self.host.proxy,
        )
        .map_err(|error| AuditError::of(&error))?;
        let cancel = CancellationToken::new();
        let context = TenantContext {
            tenant: &connected,
            http: &http,
            cancel: &cancel,
        };
        let ran = opentide_connectors::runtime::sync_call(|| {
            opentide_connectors::runtime::block_on(watched(
                async { Ok(opentide_connectors::graylog::Graylog::read_version(context).await) },
                &cancel,
                self.host.interrupted,
            ))
        });
        match ran {
            Ok(Ok(Ok(Ok(version)))) => Ok(version),
            Ok(Ok(Ok(Err(error)))) => Err(error
                .connector
                .as_deref()
                .map_or_else(|| AuditError::new(AuditFailure::Refused), AuditError::of)),
            Ok(Ok(Err(error))) => Err(AuditError::of(&error)),
            Ok(Err(_)) | Err(_) => Err(AuditError::new(AuditFailure::Crashed)),
        }
    }
}

/// The dry run's failure, with its own `failure.code`, exit 2: a usage error
/// keeps its `usage_*` code and the option at fault, a rule file that does not
/// read its `yaml_parse`, any other failure the code its payload or its first
/// diagnostic names, and `command_failed` when it names none.
fn plan_failure(outcome: &dry_run::Outcome) -> Report {
    let message = outcome
        .payload
        .get("message")
        .and_then(Json::as_str)
        .unwrap_or("the plan could not be made")
        .to_owned();
    let failure = if let Some(usage) = &outcome.usage {
        let mut failure = Failure::new(usage.code.as_str(), message);
        failure.argument = usage.argument.map(str::to_owned);
        failure.suggestion.clone_from(&usage.suggestion);
        failure
    } else {
        let first = outcome
            .payload
            .get("diagnostics")
            .and_then(Json::as_array)
            .and_then(|items| items.first())
            .and_then(|item| item.get("code"))
            .and_then(Json::as_str);
        let code = outcome
            .payload
            .get("code")
            .and_then(Json::as_str)
            .or(first)
            .unwrap_or(super::COMMAND_FAILED);
        Failure::new(code, format!("drift needs the deploy plan: {message}"))
    };
    Report::failed(COMMAND, ExitCode::Usage, failure)
}

/// The rules of the plan's *payload* that are *wanted*, split before anything is read (#4223,
/// [`split::split`]): those that compiled, to compare, in order and with what deploy compiles
/// (*compiled*), and one `unreadable` finding ("rule not compiled (<code>)")
/// for each pair that did not.
fn split_selection(
    payload: &Object,
    wanted: impl Fn(&Expected) -> bool,
    compiled: impl Fn(Expected) -> Expected,
) -> (Vec<Expected>, Vec<Finding>) {
    let selected: Vec<Expected> = expectations(payload)
        .into_iter()
        .filter(|rule| wanted(rule))
        .collect();
    let failures = not_compiled(payload, &selected);
    let fails: Vec<bool> = failures.iter().map(Option::is_some).collect();
    let routed = split::split(&fails);
    let mut selected: Vec<Option<Expected>> = selected.into_iter().map(Some).collect();
    let not_compiled_findings: Vec<Finding> = routed
        .failed
        .iter()
        .filter_map(|index| {
            let rule = selected.get_mut(*index)?.take()?;
            let code = failures.get(*index).cloned().flatten()?;
            unchecked(
                &[&rule],
                "unreadable",
                &format!("rule not compiled ({code})"),
            )
            .pop()
        })
        .collect();
    let expected = routed
        .compare
        .iter()
        .filter_map(|index| selected.get_mut(*index)?.take())
        .map(compiled)
        .collect();
    (expected, not_compiled_findings)
}

/// The not-compiled findings the run reports (none when it does not compare rules) and their
/// warnings, or the failed plan when a rule did not compile and no finding carries it.
///
/// The run may be in sync only when no change of the whole plan failed to compile and no rule
/// was refused ([`split::Split::may_be_in_sync`]), whatever the selection: a failure no finding
/// carries (a rule with no tenant, or one `--tenant` or `--kind` leaves out) stops the run as a
/// failed plan, exit 2, instead of letting it pass (#4223).
fn carried(
    outcome: &dry_run::Outcome,
    compares_rules: bool,
    findings: Vec<Finding>,
) -> Result<(Vec<Finding>, Vec<String>), Box<Report>> {
    let findings = if compares_rules { findings } else { Vec::new() };
    if !split::split(&plan_fails(&outcome.payload)).may_be_in_sync(outcome.refused.len())
        && findings.is_empty()
    {
        return Err(Box::new(plan_failure(outcome)));
    }
    let warnings = not_compiled_warnings(&outcome.payload, &findings);
    Ok((findings, warnings))
}

/// Whether each change of the plan's *payload*, in its order, failed to compile (`fails`).
fn plan_fails(payload: &Object) -> Vec<bool> {
    payload
        .get("changes")
        .and_then(Json::as_array)
        .map(|changes| {
            changes
                .iter()
                .map(|change| change.get("fails").is_some_and(Json::is_true))
                .collect()
        })
        .unwrap_or_default()
}

/// The compiler's message for each rule *reported* not compiled, with the rule's file, from the
/// plan's diagnostics: a finding's reason is the fixed `rule not compiled (<code>)`.
fn not_compiled_warnings(payload: &Object, reported: &[Finding]) -> Vec<String> {
    let empty = Vec::new();
    let mut warnings: Vec<String> = Vec::new();
    for diagnostic in payload
        .get("diagnostics")
        .and_then(Json::as_array)
        .unwrap_or(&empty)
    {
        let Some(uuid) = text(diagnostic, "uuid") else {
            continue;
        };
        if !reported.iter().any(|finding| finding.expected.uuid == uuid) {
            continue;
        }
        let warning = format!(
            "{}: rule not compiled for {}: {}",
            text(diagnostic, "path").unwrap_or(uuid),
            text(diagnostic, "platform").unwrap_or_default(),
            text(diagnostic, "message").unwrap_or_default(),
        );
        if !warnings.contains(&warning) {
            warnings.push(warning);
        }
    }
    warnings
}

/// Whether a plan that failed failed only because rules did not compile for their platform: each
/// such rule's change is marked `fails`, and no rule was refused before it was planned. Drift then
/// reports those rules and compares the rest (#4223); any other failure keeps the comparison from
/// running.
pub(crate) fn only_rules_failed(outcome: &dry_run::Outcome) -> bool {
    outcome.refused.is_empty()
        && outcome
            .payload
            .get("changes")
            .and_then(Json::as_array)
            .is_some_and(|changes| {
                changes
                    .iter()
                    .any(|change| change.get("fails").is_some_and(Json::is_true))
            })
}

/// Why each of *selected* did not compile, in its order: the code of the platform's payload item
/// of a change the plan marks `fails` (`compile_failed` when it names none), `None` for a rule
/// that compiled.
pub fn not_compiled(payload: &Object, selected: &[Expected]) -> Vec<Option<String>> {
    let empty = Vec::new();
    let changes = payload
        .get("changes")
        .and_then(Json::as_array)
        .unwrap_or(&empty);
    let payloads = payload.get("payloads").and_then(Json::as_object);
    selected
        .iter()
        .map(|rule| {
            let fails = changes.iter().any(|change| {
                text(change, "platform") == Some(rule.platform.as_str())
                    && text(change, "tenant") == Some(rule.tenant.as_str())
                    && text(change, "uuid") == Some(rule.uuid.as_str())
                    && change.get("fails").is_some_and(Json::is_true)
            });
            fails.then(|| {
                payloads
                    .and_then(|payloads| payloads.get(&rule.platform))
                    .and_then(Json::as_array)
                    .and_then(|items| {
                        items.iter().find(|item| {
                            item.get("uuid").and_then(Json::as_str) == Some(rule.uuid.as_str())
                        })
                    })
                    .and_then(|item| item.get("code"))
                    .and_then(Json::as_str)
                    .filter(|code| !code.is_empty())
                    .unwrap_or(opentide_compile::rule::CompileCode::Failed.as_str())
                    .to_owned()
            })
        })
        .collect()
}

/// The text member *key* of *change*.
fn text<'a>(change: &'a Json, key: &str) -> Option<&'a str> {
    change.get(key).and_then(Json::as_str)
}

/// A run that kept the comparison from running exits 2, never with drift's
/// code 1 (RFC 0024 section 8.2).
fn not_a_comparison(mut report: Report) -> Report {
    if report.outcome.exit_code == ExitCode::Failure {
        report.outcome.exit_code = ExitCode::Usage;
    }
    report
}

/// Reads back every expected rule, tenant by tenant.
fn audit_all(
    expected: &[Expected],
    owned: &Owned,
    workspace: &Workspace,
    cx: &Context<'_>,
    registry: &Registry,
    shards: &inflight::Inflight,
    versions: &GraylogVersions<'_>,
) -> Vec<Finding> {
    let root = workspace.root();
    let host = cx.host();
    let environment = Environment::from_pairs(host.env.iter());
    let mut by_tenant: IndexMap<(String, String), Vec<&Expected>> = IndexMap::new();
    let mut findings = Vec::new();
    for rule in expected {
        let records = inflight::takes_shards(owned, &rule.platform, &rule.tenant);
        let seen = seen_remote_id(root, rule, records)
            .and_then(|id| unreadable_reference(workspace, rule, records).map_or(Ok(id), Err));
        let id = match seen {
            Ok(id) => id,
            // What the tenant holds the rule under, or what its query should
            // name, is not known: nothing is read for it.
            Err(error) => {
                findings.extend(unchecked(
                    &[rule],
                    "unreadable",
                    &format!("{} ({})", error.message, error.code),
                ));
                continue;
            }
        };
        // A disable or a delete with no id recorded: nothing is known to
        // exist there, and the plan sends nothing.
        if matches!(rule.action.as_str(), "delete" | "disable") && id.is_none() {
            continue;
        }
        by_tenant
            .entry((rule.platform.clone(), rule.tenant.clone()))
            .or_default()
            .push(rule);
    }
    // Each auditor forgets what an earlier run read before this run reads any
    // tenant.
    let platforms: std::collections::BTreeSet<&str> = by_tenant
        .keys()
        .map(|(platform, _)| platform.as_str())
        .collect();
    for platform in platforms {
        if let Some(auditor) = registry
            .get(platform)
            .and_then(|connector| connector.auditor())
        {
            auditor.begin_run();
        }
    }
    for ((platform, tenant), rules) in by_tenant {
        let auditor = registry
            .get(&platform)
            .and_then(|connector| connector.auditor());
        let Some(auditor) = auditor else {
            findings.extend(rules.into_iter().map(unsupported));
            continue;
        };
        let setup = tenant_setup(owned, &platform, &tenant);
        findings.extend(audit_tenant(
            &platform,
            &tenant,
            &setup,
            &rules,
            auditor,
            &environment,
            (root, inflight::takes_shards(owned, &platform, &tenant)),
            host,
            shards,
            versions,
        ));
    }
    findings
}

/// The finding of a rule on a platform with no read-back.
pub(crate) fn unsupported(rule: &Expected) -> Finding {
    Finding {
        expected: rule.clone(),
        remote_id: None,
        state: "unsupported",
        differences: Vec::new(),
        // The state says it; the report's text explains it.
        info: Vec::new(),
        inflight: None,
        held: None,
        reason: None,
        compiled_exclusions: false,
    }
}

/// The `setup` table of *tenant* of *platform* in the configuration.
pub(crate) fn tenant_setup(
    owned: &Owned,
    platform: &str,
    tenant: &str,
) -> opentide_core::json::Object {
    opentide_compile::plan::tenants(&owned.config, &PlatformKey::new(platform))
        .iter()
        .find(|table| table.name == tenant)
        .and_then(|table| table.setup.as_object().cloned())
        .unwrap_or_default()
}

/// The findings of *rules* that were not read: each in *state*, for *reason*.
pub(crate) fn unchecked(rules: &[&Expected], state: &'static str, reason: &str) -> Vec<Finding> {
    rules
        .iter()
        .map(|rule| Finding {
            expected: (*rule).clone(),
            remote_id: None,
            state,
            differences: Vec::new(),
            info: Vec::new(),
            inflight: None,
            held: None,
            reason: Some(reason.to_owned()),
            compiled_exclusions: false,
        })
        .collect()
}

/// A tenant's connection, opened as a deploy opens it: the client, the
/// resolved credentials and the identifiers a report masks.
pub(crate) struct Opened {
    connected: opentide_connectors::Tenant,
    http: opentide_connectors::HttpClient,
    cancel: CancellationToken,
    identifiers: Vec<String>,
}

impl Opened {
    /// Opens *tenant* of *platform*; why it cannot be is the read's reason.
    ///
    /// # Errors
    ///
    /// The class of the failure, when the tenant's settings or credentials
    /// do not make a connection.
    pub(crate) fn open(
        platform: &str,
        tenant: &str,
        setup: &opentide_core::json::Object,
        environment: &Environment,
        mode: Resolve,
        proxy: Option<&str>,
    ) -> Result<Self, AuditError> {
        let (connected, http) = opentide_connectors::deploy_connection(
            platform,
            tenant,
            setup,
            environment,
            mode,
            proxy,
        )
        .map_err(|error| AuditError::of(&error))?;
        let identifiers = identifiers(&connected);
        Ok(Self {
            connected,
            http,
            cancel: CancellationToken::new(),
            identifiers,
        })
    }

    fn context(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.connected,
            http: &self.http,
            cancel: &self.cancel,
        }
    }
}

/// What the reads of one tenant share, beyond the tenant itself.
pub(crate) struct Reads<'a> {
    pub(crate) auditor: &'a dyn Auditor,
    pub(crate) root: &'a Path,
    /// Whether the tenant's state is the inflight id record too, read after
    /// the shard ([`seen_remote_id`]); for a deploy's verification, when the
    /// run records its ids there.
    pub(crate) records: bool,
    pub(crate) host: Host<'a>,
    /// The inflight shards a `drifted` rule is compared with too; none for a
    /// deploy's verification.
    pub(crate) shards: Option<&'a inflight::Inflight>,
    pub(crate) versions: &'a GraylogVersions<'a>,
    /// The id a rule is read under on the tenant; `None`: no id is recorded
    /// (`not_deployed`).
    pub(crate) id_of: &'a dyn Fn(&Expected) -> Option<String>,
    pub(crate) platform: &'a str,
    pub(crate) tenant: &'a str,
}

/// One tenant: opened as a deploy opens it, then each rule read back.
#[expect(
    clippy::too_many_arguments,
    reason = "one tenant's inputs, each its own; a struct would only rename them"
)]
fn audit_tenant(
    platform: &str,
    tenant: &str,
    setup: &opentide_core::json::Object,
    rules: &[&Expected],
    auditor: &dyn Auditor,
    environment: &Environment,
    (root, records): (&Path, bool),
    host: Host<'_>,
    shards: &inflight::Inflight,
    versions: &GraylogVersions<'_>,
) -> Vec<Finding> {
    if (host.interrupted)() {
        return unchecked(rules, "not_reached", "interrupted");
    }
    let opened = match Opened::open(
        platform,
        tenant,
        setup,
        environment,
        Resolve::Required,
        host.proxy,
    ) {
        Ok(opened) => opened,
        Err(error) => return unchecked(rules, "not_reached", &error.reason()),
    };
    // A record that does not read was reported before the tenant was opened.
    let id_of = |rule: &Expected| seen_remote_id(root, rule, records).unwrap_or_default();
    read_tenant(
        &opened,
        &Reads {
            auditor,
            root,
            records,
            host,
            shards: Some(shards),
            versions,
            id_of: &id_of,
            platform,
            tenant,
        },
        rules,
    )
}

/// Each of *rules* read back on the opened tenant, in order. A failure of the
/// tenant ends its reads: the rules after it are `not_reached`.
pub(crate) fn read_tenant(opened: &Opened, reads: &Reads<'_>, rules: &[&Expected]) -> Vec<Finding> {
    let ids: Vec<&str> = opened.identifiers.iter().map(String::as_str).collect();
    let mut findings = Vec::new();
    // Why the rest of the tenant is not read: a failure of the tenant, or a
    // stop, ends the reads, and no further request is made to it.
    let mut halted: Option<String> = None;
    // A Graylog tenant whose version a deploy could not read is not compared
    // with a body compiled for another: its rules are not read.
    if reads.platform == GRAYLOG
        && rules.iter().any(|rule| !rule.body.is_null())
        && let Err(error) = reads.versions.of(reads.tenant)
    {
        halted = Some(opentide_connectors::drift::mask(&error.reason(), &ids));
    }
    for rule in rules {
        let Some(id) = (reads.id_of)(rule) else {
            findings.push(Finding {
                expected: (*rule).clone(),
                remote_id: None,
                state: "not_deployed",
                differences: Vec::new(),
                // The state says it; the report's text explains it.
                info: Vec::new(),
                inflight: None,
                held: None,
                reason: None,
                compiled_exclusions: false,
            });
            continue;
        };
        // Deploy sends nothing for a YARA rule to disable or delete with no recorded id on a
        // tenant that names no YARA source: nothing is known to exist there, as for any rule
        // to disable or delete with no binding.
        if matches!(rule.action.as_str(), "delete" | "disable")
            && unbound_yara(rule, &id)
            && !opentide_connectors::harfanglab::names_yara_source(opened.context())
        {
            continue;
        }
        if let Some(reason) = &halted {
            findings.push(Finding {
                expected: (*rule).clone(),
                // The binding, or the id opentide derives, as for a rule that was read; none
                // for a rule only a lookup would find, which was not read.
                remote_id: reported_id(rule, &id),
                state: "not_reached",
                differences: Vec::new(),
                info: Vec::new(),
                inflight: None,
                held: None,
                reason: Some(reason.clone()),
                compiled_exclusions: false,
            });
            continue;
        }
        findings.push(match read_rule(opened, reads, &ids, rule, &id) {
            Ok(finding) => finding,
            Err(error) => {
                let (finding, stop) = unread(rule, id, error, &ids);
                if stop.is_some() {
                    halted = stop;
                }
                finding
            }
        });
    }
    findings
}

/// *rule* read from the tenant under *id* and compared with the committed
/// object; one that is `drifted` on a tenant that takes shards is compared
/// with the shard's version too ([`reconcile`]).
fn read_rule(
    opened: &Opened,
    reads: &Reads<'_>,
    identifiers: &[&str],
    rule: &Expected,
    id: &str,
) -> Result<Finding, AuditError> {
    let context = opened.context();
    let recorded = recorded_of(reads, rule);
    let request = request_for(rule, id);
    let Audit {
        found,
        state,
        differences,
        held,
    } = read_one(
        reads.auditor,
        context,
        &request,
        recorded.as_ref(),
        &opened.cancel,
        reads.host,
    )?;
    let mut finding = Finding {
        expected: rule.clone(),
        remote_id: found.or_else(|| reported_id(rule, id)),
        state: state.name(),
        differences: differences
            .iter()
            .map(|difference| difference.masked(identifiers))
            .collect(),
        info: read_notes(reads.auditor, context, &request, &opened.cancel, reads.host),
        inflight: None,
        held,
        reason: None,
        compiled_exclusions: false,
    };
    // A tenant that compared something and rejected the committed object
    // (`drifted`, `missing` or `lingering`) may hold the pull request's
    // version instead (a restored rule, a deleted one); held as neither, it
    // is drift.
    if matches!(finding.state, "drifted" | "missing" | "lingering")
        && let Some(shard) = reads
            .shards
            .and_then(|shards| shards.of(rule))
            .filter(|shard| !shard.added)
    {
        let recorded = recorded_of(reads, &shard.expected);
        let held = read_one(
            reads.auditor,
            context,
            &request_for(&shard.expected, id),
            recorded.as_ref(),
            &opened.cancel,
            reads.host,
        );
        reconcile(&mut finding, &shard.change, held, identifiers);
    }
    Ok(finding)
}

/// What the platform's check is asked of *rule* on the tenant under *id*.
pub(crate) fn request_for(rule: &Expected, id: &str) -> AuditRequest {
    AuditRequest {
        uuid: Some(rule.uuid.clone()),
        rule_id: id.to_owned(),
        expect: if rule.action == "delete" {
            Expect::Absent
        } else {
            Expect::Present
        },
        disabled: rule.action == "disable",
        body: rule.body.clone(),
        compiled: rule.compiled.clone(),
    }
}

/// Settles a `drifted` *finding* (against the committed object) by what the
/// tenant holds against the shard's expectation (*held*): the shard's
/// version is `inflight` (the committed differences stay, as the spec says),
/// and a body that is neither stays `drifted` with the shard's differences
/// beside the committed ones. A read of the shard's side that did not answer
/// with a verdict leaves the committed finding as it is.
fn reconcile(
    finding: &mut Finding,
    change: &inflight::Change,
    held: Result<Audit, AuditError>,
    identifiers: &[&str],
) {
    let Ok(Audit {
        state, differences, ..
    }) = held
    else {
        return;
    };
    match state.name() {
        "in_sync" => {
            finding.state = "inflight";
            finding.inflight = Some(change.clone());
            // Held is for `drifted` alone: what the tenant holds is the pull
            // request's version, not drift to write back.
            finding.held = None;
        }
        "drifted" => {
            finding.inflight = Some(inflight::Change {
                differences: Some(
                    differences
                        .iter()
                        .map(|difference| difference.masked(identifiers))
                        .collect(),
                ),
                ..change.clone()
            });
        }
        _ => {}
    }
}

/// The finding for a rule whose read failed: `not_reached` when the failure is
/// the tenant's, with why the rest of the tenant is not read, else
/// `unreadable`. The reason is the error's class and status, masked.
fn unread(
    rule: &Expected,
    id: String,
    error: AuditError,
    identifiers: &[&str],
) -> (Finding, Option<String>) {
    let reason = opentide_connectors::drift::mask(&error.reason(), identifiers);
    let stop = error.class == AuditFailure::Cancelled || error.stops_the_tenant();
    let finding = Finding {
        expected: rule.clone(),
        remote_id: reported_id(rule, &id),
        state: if stop { "not_reached" } else { "unreadable" },
        differences: Vec::new(),
        info: Vec::new(),
        inflight: None,
        held: None,
        reason: Some(reason.clone()),
        compiled_exclusions: false,
    };
    (finding, stop.then_some(reason))
}

/// The setup keys whose values name the tenant's account: a subscription, a
/// resource group, a workspace, a site, a space, a key. A key matches when it
/// holds one of these.
const IDENTIFIER_KEYS: [&str; 17] = [
    "subscription",
    "resource_group",
    "workspace",
    "tenant_id",
    "client_id",
    "account",
    "project",
    "space",
    "customer",
    "org",
    "site",
    "url",
    "api_key",
    "app_key",
    "token",
    "secret",
    "password",
];

/// The identifiers of a tenant a report masks wherever they appear in a
/// printed value ([`opentide_connectors::drift::mask`]): the resolved values of
/// its identifier setup keys ([`IDENTIFIER_KEYS`]) of at least four
/// characters, never the `$NAME` of a variable, and never a setting such as a
/// tag.
fn identifiers(tenant: &opentide_connectors::Tenant) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for (key, credential) in &tenant.setup {
        let key = key.to_ascii_lowercase();
        if !IDENTIFIER_KEYS.iter().any(|part| key.contains(part)) {
            continue;
        }
        if let Some(secret) = credential.secret() {
            let value = secret.expose();
            if value.chars().count() >= 4 {
                found.push(value.to_owned());
            }
        }
    }
    found.sort();
    found.dedup();
    found
}

/// What deployment state records beside the rule's id on the tenant of
/// *reads*, for the platform whose verdict needs it (Sysdig: the policies
/// deploy recorded for the rule), from the binding the tenant's id is read
/// from ([`seen_remote_id`]); `None` for the others, and when no readable
/// binding holds it. Read only.
fn recorded_of(
    reads: &Reads<'_>,
    rule: &Expected,
) -> Option<opentide_workspace::state::sysdig::Recorded> {
    recorded_in(
        reads.root,
        reads.platform,
        reads.tenant,
        rule,
        reads.records,
    )
}

/// [`recorded_of`] *rule* on *tenant* of *platform*, the inflight id record
/// read after the shard when the tenant's state is the record too
/// (*records*).
pub(crate) fn recorded_in(
    root: &Path,
    platform: &str,
    tenant: &str,
    rule: &Expected,
    records: bool,
) -> Option<opentide_workspace::state::sysdig::Recorded> {
    if platform != opentide_workspace::state::sysdig::PLATFORM {
        return None;
    }
    opentide_workspace::state::inflight::seen_sysdig(&OsFs, root, &rule.uuid, tenant, records)
        .ok()
        .flatten()
        .map(|binding| binding.recorded)
}

/// One read, on the shared runtime, Ctrl-C watched.
fn read_one(
    auditor: &dyn Auditor,
    context: TenantContext<'_>,
    request: &AuditRequest,
    recorded: Option<&opentide_workspace::state::sysdig::Recorded>,
    cancel: &CancellationToken,
    host: Host<'_>,
) -> Result<Audit, AuditError> {
    let ran = opentide_connectors::runtime::sync_call(|| {
        opentide_connectors::runtime::block_on(watched(
            async { Ok(auditor.audit_recorded(context, request, recorded).await) },
            cancel,
            host.interrupted,
        ))
    });
    match ran {
        Ok(Ok(Ok(result))) => result,
        Ok(Ok(Err(error))) => Err(AuditError::of(&error)),
        Ok(Err(_)) | Err(_) => Err(AuditError::new(AuditFailure::Crashed)),
    }
}

/// The notes the auditor reads beside a verdict ([`Auditor::notes`]), on the shared runtime,
/// Ctrl-C watched: none when the read fails, crashes or is stopped, as they never decide a
/// state.
fn read_notes(
    auditor: &dyn Auditor,
    context: TenantContext<'_>,
    request: &AuditRequest,
    cancel: &CancellationToken,
    host: Host<'_>,
) -> Vec<&'static str> {
    let ran = opentide_connectors::runtime::sync_call(|| {
        opentide_connectors::runtime::block_on(watched(
            async { Ok(auditor.notes(context, request).await) },
            cancel,
            host.interrupted,
        ))
    });
    match ran {
        Ok(Ok(Ok(notes))) => notes,
        _ => Vec::new(),
    }
}

/// One read of any kind, on the shared runtime, Ctrl-C watched: *start*
/// begins the auditor's future.
fn read_with<'a, T: Send + 'a>(
    start: impl FnOnce(
        &CancellationToken,
    ) -> opentide_connectors::connector::BoxFuture<'a, Result<T, AuditError>>,
    cancel: &CancellationToken,
    cx: &Context<'_>,
) -> Result<T, AuditError> {
    let read = start(cancel);
    let ran = opentide_connectors::runtime::sync_call(|| {
        opentide_connectors::runtime::block_on(watched(
            async { Ok(read.await) },
            cancel,
            cx.interrupted,
        ))
    });
    match ran {
        Ok(Ok(Ok(result))) => result,
        Ok(Ok(Err(error))) => Err(AuditError::of(&error)),
        Ok(Err(_)) | Err(_) => Err(AuditError::new(AuditFailure::Crashed)),
    }
}

/// How many findings are in each state, in [`STATES`]' order.
pub fn counts(findings: &[Finding]) -> IndexMap<&'static str, usize> {
    let mut counts: IndexMap<&'static str, usize> =
        STATES.iter().map(|state| (*state, 0)).collect();
    for finding in findings {
        *counts.entry(finding.state).or_default() += 1;
    }
    counts
}

/// The report's document: `summary` (the objects counted by state),
/// `platforms` (each with the kinds compared) and `findings` (every object
/// that is not in sync).
pub fn document(findings: &[Finding], selected: &[String]) -> Object {
    document_with(findings, selected, &|_, _| None)
}

/// [`document`], each difference of each finding carrying the `direction`
/// that *direction* gives it.
pub fn document_with(
    findings: &[Finding],
    selected: &[String],
    direction: &dyn Fn(&Finding, &Difference) -> Option<&'static str>,
) -> Object {
    let mut data = Object::new();
    let counts = counts(findings);
    let mut summary = Object::new();
    summary.insert("objects".into(), Json::from(findings.len()));
    for (state, count) in &counts {
        summary.insert((*state).into(), Json::from(*count));
    }
    data.insert("summary".into(), Json::Object(summary));
    let mut platforms: IndexMap<&str, (bool, Vec<&str>)> = IndexMap::new();
    for finding in findings {
        let entry = platforms
            .entry(finding.expected.platform.as_str())
            .or_insert((finding.state != "unsupported", Vec::new()));
        if !entry.1.contains(&finding.expected.tenant.as_str()) {
            entry.1.push(&finding.expected.tenant);
        }
    }
    data.insert(
        "platforms".into(),
        Json::Array(
            platforms
                .into_iter()
                .map(|(platform, (supported, tenants))| {
                    let mut row = Object::new();
                    row.insert("platform".into(), Json::str(platform));
                    row.insert("supported".into(), Json::Bool(supported));
                    row.insert(
                        "kinds".into(),
                        Json::Array(
                            registered(platform)
                                .into_iter()
                                .filter(|kind| compares(selected, kind))
                                .map(Json::str)
                                .collect(),
                        ),
                    );
                    row.insert(
                        "tenants".into(),
                        Json::Array(tenants.into_iter().map(Json::str).collect()),
                    );
                    Json::Object(row)
                })
                .collect(),
        ),
    );
    data.insert(
        "findings".into(),
        Json::Array(
            findings
                .iter()
                .filter(|finding| finding.is_listed())
                .map(|finding| finding.to_json_with(&|difference| direction(finding, difference)))
                .collect(),
        ),
    );
    data
}

/// The run's status, exit code, failure and message (specifications
/// `specs/drift.md`, *Exit codes*). Drift comes first: `drift_found`, exit 1,
/// or exit 0 with `--allow-drift`. With `--allow-drift` a run that could not
/// read some object is never a pass, drift or not: it is `drift_incomplete`,
/// exit 1. Without drift, objects that could not be read are
/// `drift_incomplete`, and a run that compared nothing is `skipped`.
fn outcome(
    args: &Args,
    drift: usize,
    unchecked: usize,
    checked: usize,
) -> (Status, ExitCode, Option<Failure>, String) {
    let objects = |count: usize| crate::render::progress::plural(count, "object", None);
    if drift > 0 && !(args.allow_drift && unchecked > 0) {
        let message = format!("{} out of step with the repository", objects(drift));
        (
            Status::Issues,
            if args.allow_drift {
                ExitCode::Success
            } else {
                ExitCode::Failure
            },
            // The envelope's `failure` is `null` exactly when the exit is 0, so
            // `--allow-drift` reports the drift in `status` and `message` only.
            (!args.allow_drift).then(|| Failure::new(DRIFT_FOUND, message.clone())),
            message,
        )
    } else if unchecked > 0 {
        let message = if drift > 0 {
            format!(
                "{} could not be read back, and {} out of step with the repository",
                objects(unchecked),
                objects(drift)
            )
        } else {
            format!(
                "{} could not be read back; {} in sync",
                objects(unchecked),
                crate::render::progress::plural(checked, "other", None)
            )
        };
        (
            Status::Failed,
            ExitCode::Failure,
            Some(Failure::new(DRIFT_INCOMPLETE, message.clone())),
            message,
        )
    } else if checked == 0 {
        (
            Status::Skipped,
            ExitCode::Success,
            None,
            "No object could be compared: no tenant with a read-back is configured".to_owned(),
        )
    } else {
        (
            Status::Passed,
            ExitCode::Success,
            None,
            format!("{} in sync with the repository", objects(checked)),
        )
    }
}

/// The run's report, from its findings.
fn report(args: &Args, cx: &Context<'_>, findings: &[Finding], policy: &Policy) -> Report {
    // Each difference carries the direction the drift policy gives it
    // (`null`: report).
    let data = document_with(findings, &args.kinds, &|finding, difference| {
        let expected = &finding.expected;
        policy
            .direction_of(
                expected.kind,
                &expected.platform,
                &expected.tenant,
                Some(&difference.path),
            )
            .map(Direction::as_str)
    });
    let drift = findings.iter().filter(|finding| finding.is_drift()).count();
    let unchecked = findings
        .iter()
        .filter(|finding| finding.is_unchecked())
        .count();
    let checked = findings
        .iter()
        .filter(|finding| !finding.is_unchecked() && finding.state != "unsupported")
        .count();
    let markdown = markdown::render(findings, cx.version);
    let mut report = Report::completed(COMMAND, data.clone());
    report.outcome.summary = data
        .get("summary")
        .and_then(Json::as_object)
        .cloned()
        .unwrap_or_default();
    let (status, exit, failure, message) = outcome(args, drift, unchecked, checked);
    report.outcome.status = status;
    report.outcome.exit_code = exit;
    report.outcome.failure = failure;
    report.outcome.message = message;
    if drift > 0 {
        report.outcome.next_actions.push(NextAction::new(
            "opentide deploy --strategy RELEASE --all --dry-run",
            "preview what a deploy would put back on the drifted tenants",
        ));
    }
    let text = match args.format.as_deref() {
        Some("markdown") => Some(markdown),
        Some("json") => Some(crate::json::document_text(&Json::Object(data), true)),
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
            report.body = text_body(findings);
        }
        (Some(text), None) => report.whole_stdout = Some(text),
        (None, _) => report.body = text_body(findings),
    }
    report
}

/// The text modes' body: one line per rule that is not in sync, and its
/// fields.
fn text_body(findings: &[Finding]) -> Vec<Block> {
    let mut lines = Vec::new();
    for finding in findings.iter().filter(|finding| finding.state != "in_sync") {
        let rule = &finding.expected;
        lines.push(Text::plain(&format!(
            "{:<12} {}/{}  {} ({})",
            finding.state, rule.platform, rule.tenant, rule.name, rule.uuid
        )));
        for difference in &finding.differences {
            lines.push(Text::plain(&format!(
                "             {} {}",
                difference.kind.name(),
                difference.path
            )));
        }
        if let Some(reason) = &finding.reason
            && finding.state != "unsupported"
        {
            let mut line = Text::plain("             ");
            crate::render::code::append_message(&mut line, reason, &anstyle::Style::new(), None);
            lines.push(line);
        }
    }
    if lines.is_empty() {
        Vec::new()
    } else {
        vec![Block::Lines(lines)]
    }
}

#[cfg(test)]
mod policy_tests {
    use super::*;

    fn policy(text: &str) -> Policy {
        Policy::parse(text, &[]).unwrap()
    }

    /// The days of a stale shard come from `drift.toml`, 14 without it, and
    /// the run's own wins; a key beyond `u32` saturates instead of wrapping.
    #[test]
    fn the_days_of_a_stale_shard_come_from_the_policy() {
        let args = Args::default();
        assert_eq!(
            max_age(&args, &Policy::default()),
            inflight::DEFAULT_MAX_AGE
        );
        assert_eq!(max_age(&args, &policy("inflight_max_age = 7")), 7);
        assert_eq!(max_age(&args, &policy("inflight_max_age = 1")), 1);
        let own = Args {
            inflight_max_age: Some(3),
            only: Vec::new(),
            ..Args::default()
        };
        assert_eq!(max_age(&own, &policy("inflight_max_age = 7")), 3);
        let big = |days: &str| max_age(&args, &policy(&format!("inflight_max_age = {days}")));
        assert_eq!(big("4294967295"), u32::MAX);
        // One more than `u32` is not 0, and `i64::MAX` is no overflow.
        assert_eq!(big("4294967296"), u32::MAX);
        assert_eq!(big("9223372036854775807"), u32::MAX);
    }

    #[test]
    fn the_default_days_are_the_policys_default() {
        assert_eq!(
            u64::from(inflight::DEFAULT_MAX_AGE),
            opentide_connectors::drift::policy::DEFAULT_INFLIGHT_MAX_AGE
        );
    }
}

#[cfg(test)]
mod strategy_tests {
    use super::status_strategies;
    use opentide_compile::strategy::StatusStrategy;

    /// The plan names the run's strategies; each is read back in its order,
    /// and a name that is no run strategy is none.
    #[test]
    fn the_runs_strategies_are_read_from_the_plans_names() {
        let names = |names: &[&str]| -> Vec<String> {
            names.iter().map(|name| (*name).to_owned()).collect()
        };
        assert_eq!(
            status_strategies(&names(&["RELEASE", "PREVIEW"])),
            [StatusStrategy::Release, StatusStrategy::Preview]
        );
        assert_eq!(
            status_strategies(&names(&["RELEASE"])),
            [StatusStrategy::Release]
        );
        assert_eq!(
            status_strategies(&names(&["UNIVERSAL", "PREVIEW", "release"])),
            [StatusStrategy::Preview]
        );
        assert_eq!(status_strategies(&[]), []);
    }
}

#[cfg(test)]
mod finding_tests {
    use super::*;

    fn finding(remote_id: Option<&str>) -> Finding {
        Finding {
            expected: Expected {
                platform: "sentinel".into(),
                tenant: "prod".into(),
                uuid: "00000000-0000-4000-8000-000000000001".into(),
                name: "Rule one".into(),
                status: "PRODUCTION".into(),
                action: "update".into(),
                body: Json::Null,
                compiled: None,
                kind: RULE,
                key: None,
                policies: None,
            },
            remote_id: remote_id.map(str::to_owned),
            state: "missing",
            differences: Vec::new(),
            reason: None,
            info: Vec::new(),
            inflight: None,
            held: None,
            compiled_exclusions: false,
        }
    }

    /// The document row of a finding holds what the report is read by: its
    /// object, the id asked for and the verdict, each direction `null`.
    #[test]
    fn a_finding_is_its_document_row() {
        let row = finding(Some("abc")).to_json();
        let members = row.as_object().expect("a finding is an object");
        assert_eq!(members.get("kind"), Some(&Json::str(RULE)));
        assert_eq!(members.get("platform"), Some(&Json::str("sentinel")));
        assert_eq!(members.get("tenant"), Some(&Json::str("prod")));
        assert_eq!(members.get("remote_id"), Some(&Json::str("abc")));
        assert_eq!(members.get("state"), Some(&Json::str("missing")));
        assert_eq!(members.get("expect"), Some(&Json::str("enabled")));
        let row = finding(None).to_json();
        assert_eq!(
            row.as_object().and_then(|members| members.get("remote_id")),
            Some(&Json::Null)
        );
    }

    /// Each difference's `expressible` says whether its field has a reverse
    /// mapping toward the repository for the finding's kind and platform:
    /// true for a mapped field, false for the enabled state, a field with no
    /// mapping, and a kind the write-back does not know.
    #[test]
    fn a_differences_expressible_is_whether_its_field_has_a_reverse_mapping() {
        let differs = |path: &str| Difference {
            path: path.into(),
            kind: opentide_connectors::drift::Kind::Changed,
            expected: Some(Json::str("a")),
            observed: Some(Json::str("b")),
        };
        let expressible = |finding: &Finding| -> Vec<Json> {
            let row = finding.to_json();
            row.as_object()
                .and_then(|members| members.get("differences"))
                .and_then(Json::as_array)
                .expect("a finding lists its differences")
                .iter()
                .map(|difference| {
                    difference
                        .as_object()
                        .and_then(|members| members.get("expressible"))
                        .cloned()
                        .expect("each difference says whether it is expressible")
                })
                .collect()
        };
        let mut rule = finding(Some("abc"));
        rule.state = "drifted";
        rule.differences = vec![
            differs("properties.severity"),
            differs("properties.enabled"),
            differs("properties.lastModifiedUtc"),
        ];
        assert_eq!(
            expressible(&rule),
            [Json::Bool(true), Json::Bool(false), Json::Bool(false)]
        );
        let mut search_macro = rule.clone();
        search_macro.expected.platform = "splunk".into();
        search_macro.expected.kind = "splunk_search_macro";
        search_macro.differences = [
            "definition",
            "args",
            "iseval",
            "sharing",
            "owner",
            "disabled",
        ]
        .into_iter()
        .map(differs)
        .collect();
        assert_eq!(
            expressible(&search_macro),
            [true, true, true, true, false, false].map(Json::Bool)
        );
        let mut unknown = rule;
        unknown.expected.kind = "no_such_kind";
        unknown.differences = vec![differs("properties.severity")];
        assert_eq!(expressible(&unknown), [Json::Bool(false)]);
    }
}

#[cfg(test)]
mod scope_tests {
    use super::*;

    fn json(text: &str) -> Json {
        serde_json::from_str(text).expect("the test's JSON")
    }

    /// A rule the plan marks failed on a tenant is not compiled there, with the payload item's own
    /// code (`compile_failed` when it names none); a rule on another tenant, another platform or
    /// with another uuid, and a change that compiled, are compiled (#4223).
    #[test]
    fn a_rule_is_not_compiled_where_the_plan_marks_it_failed_with_its_code() {
        let rule = |platform: &str, tenant: &str, uuid: &str| Expected {
            platform: platform.into(),
            tenant: tenant.into(),
            uuid: uuid.into(),
            name: "Rule".into(),
            status: "PRODUCTION".into(),
            action: "update".into(),
            body: Json::Null,
            compiled: None,
            kind: RULE,
            key: None,
            policies: None,
        };
        let payload = Json::parse(
            r#"{"changes": [
                {"platform": "sentinel", "tenant": "prod", "uuid": "u1", "fails": true},
                {"platform": "sentinel", "tenant": "prod", "uuid": "u2", "fails": false},
                {"platform": "splunk", "tenant": "prod", "uuid": "u3", "fails": true}
            ],
            "payloads": {
                "sentinel": [{"uuid": "u1", "status": "failed", "code": "compile_missing_field"}],
                "splunk": [{"uuid": "u3", "status": "failed"}]
            }}"#,
        )
        .unwrap();
        let payload = payload.as_object().unwrap();
        let found = not_compiled(
            payload,
            &[
                rule("sentinel", "prod", "u1"),
                rule("sentinel", "lab", "u1"),
                rule("sentinel", "prod", "u2"),
                rule("splunk", "prod", "u3"),
                rule("splunk", "prod", "u1"),
            ],
        );
        assert_eq!(
            found,
            [
                Some("compile_missing_field".to_owned()),
                None,
                None,
                Some("compile_failed".to_owned()),
                None,
            ]
        );
    }

    /// A rule is on the platforms a run names, or on any when it names none.
    #[test]
    fn a_rule_is_on_the_platforms_named_or_on_any_when_none_is() {
        let rule = |platform: &str| Expected {
            platform: platform.into(),
            tenant: "prod".into(),
            uuid: "00000000-0000-4000-8000-000000000001".into(),
            name: "Rule one".into(),
            status: "PRODUCTION".into(),
            action: "update".into(),
            body: Json::Null,
            compiled: None,
            kind: RULE,
            key: None,
            policies: None,
        };
        let named = ["sentinel".to_owned(), "splunk".to_owned()];
        assert!(on_platforms(&named, &rule("splunk")));
        assert!(!on_platforms(&named, &rule("sysdig")));
        assert!(on_platforms(&[], &rule("sysdig")));
    }

    /// An item's body for a tenant: its `bodies` entry, else its
    /// `api_request`; the `body` of a request that names its method or path,
    /// and an entry that names neither whole, its own `body` member included.
    #[test]
    fn a_body_is_the_requests_body_only_when_the_entry_is_a_request() {
        let item = json(
            r#"{"bodies": {"eu": {"method": "PUT", "body": {"q": "eu"}},
                           "us": {"path": "/rules/1", "body": {"q": "us"}}},
                "api_request": {"body": {"q": "plain"}, "name": "x"}}"#,
        );
        assert_eq!(body_for(&item, "eu"), json(r#"{"q": "eu"}"#));
        assert_eq!(body_for(&item, "us"), json(r#"{"q": "us"}"#));
        assert_eq!(
            body_for(&item, "dr"),
            json(r#"{"body": {"q": "plain"}, "name": "x"}"#)
        );
        assert_eq!(body_for(&json("{}"), "eu"), Json::Null);
    }
}

#[cfg(test)]
#[path = "drift/harfanglab_id_tests.rs"]
mod harfanglab_id_tests;

#[cfg(test)]
mod not_compiled_tests {
    use super::*;

    #[test]
    fn a_rule_not_compiled_is_warned_about_once_and_only_when_a_finding_carries_it() {
        let rule = unsupported(&Expected {
            platform: "datadog".into(),
            tenant: "eu".into(),
            uuid: "u-1".into(),
            name: "n".into(),
            status: String::new(),
            action: "update".into(),
            body: Json::Null,
            compiled: None,
            kind: RULE,
            key: None,
            policies: None,
        });
        let diagnostic = |uuid: Option<&str>| {
            let mut members = vec![
                ("platform", Json::str("datadog")),
                ("message", Json::str("no query")),
                ("path", Json::str("objects/rules/a.yaml")),
            ];
            members.extend(uuid.map(|uuid| ("uuid", Json::str(uuid))));
            Json::object(members)
        };
        let mut payload = Object::new();
        payload.put(
            "diagnostics".to_owned(),
            Json::Array(vec![
                diagnostic(None),
                diagnostic(Some("u-2")),
                diagnostic(Some("u-1")),
                diagnostic(Some("u-1")),
            ]),
        );
        assert_eq!(
            not_compiled_warnings(&payload, &[rule]),
            ["objects/rules/a.yaml: rule not compiled for datadog: no query"]
        );
    }
}
