//! `opentide drift` (specifications `drift-1.0`, RFC 0024): each rule the
//! repository deploys, read back from every tenant it reaches, and every
//! rule that is not what the next deploy would leave there reported.
//!
//! The expectation is the dry run's (`opentide_compile::dry_run`): every rule
//! (`--all`) under `PREVIEW` and `RELEASE` (or `--strategy`), DISABLEMENT and
//! DELETION blocks kept, compiled for each tenant as `opentide deploy
//! --dry-run` shows it. The remote id is the one a deploy addresses: the
//! binding deployment state records on a platform whose tenants assign ids,
//! the rule's UUID otherwise; drift keeps no ids of its own. Each rule is
//! read through its platform's [`Reader`], which makes only the read a
//! deploy makes before it writes and compares with that deploy's own
//! unchanged check: a rule is `in_sync` exactly when the next deploy would
//! send it nothing.
//!
//! Nothing is written to a tenant. A platform without a read-back is
//! `unsupported`, never in sync. The report prints as text, as the `--json`
//! document, or as Markdown (`--format markdown`) for an issue's body, to
//! stdout or to `--output`.

use std::path::Path;

use indexmap::IndexMap;
use opentide_compile::Owned;
use opentide_compile::dry_run::{self, Request};
use opentide_connectors::connector::TenantContext;
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::drift::{self as read_back, Difference, Expect, Reader};
use opentide_connectors::{ConnectorError, Environment, Registry};
use opentide_schema::platforms::PlatformKey;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::OsFs;
use tokio_util::sync::CancellationToken;

use super::interrupt::watched;
use super::result::{ExitCode, Status};
use super::{Block, Report, placement};
use crate::env::Env;
use crate::envelope::{Failure, NextAction};
use crate::json::{Json, Object};
use crate::render::text::Text;

pub mod markdown;

/// The command path.
pub const COMMAND: &str = "drift";

/// `failure.code` of a run that found drift.
pub const DRIFT_FOUND: &str = "drift_found";
/// `failure.code` of a run that found no drift, but could not read some
/// rules.
pub const DRIFT_INCOMPLETE: &str = "drift_incomplete";

/// `--format`'s values.
pub const FORMATS: [&str; 3] = ["text", "markdown", "json"];

/// The longest value a report prints, in characters (drift-1.0, Credentials
/// and redaction): a longer one is cut and ends with `…`.
pub const VALUE_CHARS: usize = 240;

/// The states a report counts, in the order it prints them (drift-1.0,
/// States).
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

/// The states that are drift: the tenant does not hold what the repository
/// says.
pub const DRIFT_STATES: [&str; 4] = ["drifted", "missing", "lingering", "not_deployed"];

/// The states of a rule that should have been compared and was not.
pub const UNCHECKED_STATES: [&str; 2] = ["unreadable", "not_reached"];

/// The command's arguments.
#[derive(Clone, Debug, Default)]
pub struct Args {
    /// `--strategy`: the strategies whose tenants are read; both `PREVIEW`
    /// and `RELEASE` when empty.
    pub strategies: Vec<String>,
    /// `--platform`: only these platforms.
    pub platforms: Vec<String>,
    /// `--tenant`: only these tenants (by name).
    pub tenants: Vec<String>,
    /// `--format`: `text` (default), `markdown` or `json` (the report
    /// alone, without the envelope).
    pub format: Option<String>,
    /// `--output`: where `--format`'s report is written instead of stdout.
    pub output: Option<String>,
    /// `--allow-drift`: drift is reported and exits 0 (a run that could not
    /// read a rule still exits 1).
    pub allow_drift: bool,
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
    /// What the plan's action expects of the tenant.
    pub expect: Expect,
    /// The plan could not compile the rule for the tenant (`fails`).
    pub fails: bool,
    /// The compiled body for the tenant (`null` for a delete).
    pub body: Json,
}

/// What drift found of one rule on one tenant.
#[derive(Clone, Debug, PartialEq)]
pub struct Finding {
    /// The rule, as expected.
    pub expected: Expected,
    /// The id the tenant was asked for.
    pub remote_id: Option<String>,
    /// The verdict: one of [`STATES`].
    pub state: &'static str,
    /// The paths that differ, for `drifted`.
    pub differences: Vec<Difference>,
    /// Why, for `unreadable`, `not_reached`, `not_deployed` and
    /// `unsupported`.
    pub reason: Option<String>,
}

/// *value* as a report prints it: whole when its text is at most
/// [`VALUE_CHARS`] characters, else that text cut, ending with `…`.
pub fn cut(value: &Json) -> Json {
    let text = match value {
        Json::Str(text) => text.clone(),
        other => other.to_compact(),
    };
    if text.chars().count() <= VALUE_CHARS {
        return value.clone();
    }
    let mut cut: String = text.chars().take(VALUE_CHARS).collect();
    cut.push('…');
    Json::Str(cut)
}

/// A difference as the document holds it: its path, kind and both values,
/// each [`cut`].
pub fn difference_json(difference: &Difference) -> Json {
    let value = |value: Option<&Json>| value.map_or(Json::Null, cut);
    let mut row = Object::new();
    row.insert("path".into(), Json::str(&difference.path));
    row.insert("kind".into(), Json::str(difference.kind.name()));
    row.insert("expected".into(), value(difference.expected.as_ref()));
    row.insert("observed".into(), value(difference.observed.as_ref()));
    Json::Object(row)
}

impl Finding {
    /// Whether the finding is drift.
    pub fn is_drift(&self) -> bool {
        DRIFT_STATES.contains(&self.state)
    }

    /// Whether the rule should have been compared and was not.
    pub fn is_unchecked(&self) -> bool {
        UNCHECKED_STATES.contains(&self.state)
    }

    /// The finding as the document holds it.
    pub fn to_json(&self) -> Json {
        let text = |value: Option<&str>| value.map_or(Json::Null, Json::str);
        let mut row = Object::new();
        row.insert("platform".into(), Json::str(&self.expected.platform));
        row.insert("tenant".into(), Json::str(&self.expected.tenant));
        row.insert("uuid".into(), Json::str(&self.expected.uuid));
        row.insert("name".into(), Json::str(&self.expected.name));
        row.insert("status".into(), Json::str(&self.expected.status));
        row.insert("expect".into(), Json::str(self.expected.expect.name()));
        row.insert("remote_id".into(), text(self.remote_id.as_deref()));
        row.insert("state".into(), Json::str(self.state));
        row.insert(
            "differences".into(),
            Json::Array(self.differences.iter().map(difference_json).collect()),
        );
        row.insert("inflight".into(), Json::Null);
        row.insert("reason".into(), text(self.reason.as_deref()));
        Json::Object(row)
    }
}

/// What a plan's action expects: a delete expects the rule gone, a disable
/// turned off, anything else (create, update, upsert) deployed and enabled.
pub fn expect_of(action: &str) -> Expect {
    match action {
        "delete" => Expect::Absent,
        "disable" => Expect::Disabled,
        _ => Expect::Enabled,
    }
}

/// The rules the dry run's `payload` plans, each with its compiled body for
/// its tenant, in the plan's order; a rule planned twice for one tenant
/// (one run per strategy) once.
pub fn expectations(payload: &Object) -> Vec<Expected> {
    let empty = Vec::new();
    let changes = payload
        .get("changes")
        .and_then(Json::as_array)
        .unwrap_or(&empty);
    let payloads = payload.get("payloads").and_then(Json::as_object);
    let mut found: Vec<Expected> = Vec::new();
    for change in changes {
        let text = |key: &str| change.get(key).and_then(Json::as_str).map(str::to_owned);
        let (Some(platform), Some(tenant), Some(uuid)) =
            (text("platform"), text("tenant"), text("uuid"))
        else {
            continue;
        };
        if found
            .iter()
            .any(|seen| seen.platform == platform && seen.tenant == tenant && seen.uuid == uuid)
        {
            continue;
        }
        let body = payloads
            .and_then(|payloads| payloads.get(&platform))
            .and_then(Json::as_array)
            .and_then(|items| {
                items
                    .iter()
                    .find(|item| item.get("uuid").and_then(Json::as_str) == Some(uuid.as_str()))
            })
            .map_or(Json::Null, |item| body_for(item, &tenant));
        found.push(Expected {
            name: text("name").unwrap_or_default(),
            status: text("status").unwrap_or_default(),
            expect: expect_of(text("action").as_deref().unwrap_or_default()),
            fails: change.get("fails") == Some(&Json::Bool(true)),
            platform,
            tenant,
            uuid,
            body,
        });
    }
    found
}

/// The body a payload's item compiles for *tenant*: its `bodies` entry for
/// the tenant, else its `api_request`; a request written as `{"method",
/// "path", "body"}` is its `body`.
pub fn body_for(item: &Json, tenant: &str) -> Json {
    let entry = item
        .get("bodies")
        .and_then(|bodies| bodies.get(tenant))
        .or_else(|| item.get("api_request"))
        .cloned()
        .unwrap_or(Json::Null);
    match entry.get("body") {
        Some(body) if entry.get("method").is_some() => body.clone(),
        _ => entry,
    }
}

/// The id a deploy addresses the rule by on the tenant: the binding
/// deployment state records, for a platform whose tenants assign ids; the
/// rule's UUID otherwise.
fn remote_id(root: &Path, expected: &Expected) -> Option<String> {
    if opentide_workspace::state::stores_ids(&expected.platform) {
        opentide_compile::plan::state_id(
            &OsFs,
            root,
            &expected.uuid,
            &expected.platform,
            &expected.tenant,
        )
    } else {
        Some(expected.uuid.clone())
    }
}

/// Runs `opentide drift` with the built-in platforms.
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    let environment = Environment::from_pairs(cx.env.iter());
    run_with(args, cx, &opentide_connectors::builtin_with(&environment))
}

/// Runs `opentide drift`, each rule read back through its platform in
/// *registry* (the built-in platforms, or a test's scripted ones).
pub fn run_with(args: &Args, cx: &Context<'_>, registry: &Registry) -> Report {
    if let Some(format) = args.format.as_deref()
        && !FORMATS.contains(&format)
    {
        return Report::usage(
            COMMAND,
            format!(
                "--format must be one of {}, not {format}",
                FORMATS.join(", ")
            ),
            "usage_invalid_choice",
            "--format",
            Some(format),
            &FORMATS,
        );
    }
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = match super::open_for(COMMAND, options) {
        Ok(workspace) => workspace,
        Err(refused) => return *refused,
    };
    let owned = match Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    ) {
        Ok(owned) => owned,
        Err(error) => {
            return Report::failed(
                COMMAND,
                ExitCode::Failure,
                Failure::new(error.code(), error.to_string()),
            );
        }
    };
    let strategies = if args.strategies.is_empty() {
        vec!["PREVIEW".to_owned(), "RELEASE".to_owned()]
    } else {
        args.strategies.clone()
    };
    let request = Request {
        strategies,
        all: true,
        platform: match args.platforms.as_slice() {
            [one] => Some(one.clone()),
            _ => None,
        },
        keep_deprecated: Some(true),
        cwd: cx.cwd.to_path_buf(),
        plugins: crate::plugins::plugin_ids(),
        ..Request::default()
    };
    let env = |name: &str| cx.env.get(name).map(str::to_owned);
    let root = workspace.root().to_path_buf();
    let changed =
        |rules: &Path, folder: &str| dry_run::git_scope(&root, cx.cwd, &env, rules, folder);
    let is_set = |name: &str| cx.env.get(name).is_some();
    let outcome = dry_run::run(&workspace, &owned, &request, &changed, &is_set);
    if outcome.exit_code != 0 {
        let message = outcome
            .payload
            .get("message")
            .and_then(Json::as_str)
            .unwrap_or("the deploy plan could not be made")
            .to_owned();
        return plan_failed(&outcome, &message);
    }
    let expected: Vec<Expected> = expectations(&outcome.payload)
        .into_iter()
        .filter(|rule| args.platforms.is_empty() || args.platforms.contains(&rule.platform))
        .filter(|rule| args.tenants.is_empty() || args.tenants.contains(&rule.tenant))
        .collect();
    let findings = read_all(&expected, &owned.config, &root, cx, registry);
    crate::app::release(workspace);
    report(args, cx, &findings)
}

/// The report of a run whose deploy plan failed: a usage error (exit 2) with
/// the option at fault and its closest value, as `deploy` reports it, or the
/// plan's failure (exit 1).
fn plan_failed(outcome: &dry_run::Outcome, message: &str) -> Report {
    let message = format!("drift needs the deploy plan: {message}");
    match &outcome.usage {
        Some(usage) => {
            let mut failure = Failure::new(usage.code.as_str(), message);
            failure.argument = usage.argument.map(str::to_owned);
            failure.suggestion.clone_from(&usage.suggestion);
            Report::failed(COMMAND, ExitCode::Usage, failure)
        }
        None => Report::failed(
            COMMAND,
            ExitCode::Failure,
            Failure::new(super::COMMAND_FAILED, message),
        ),
    }
}

/// A finding no read decided: *state*, for *reason*.
fn unread(
    rule: &Expected,
    remote_id: Option<String>,
    state: &'static str,
    reason: &str,
) -> Finding {
    Finding {
        expected: rule.clone(),
        remote_id,
        state,
        differences: Vec::new(),
        reason: Some(reason.to_owned()),
    }
}

/// The reason of a rule whose platform has no read-back.
fn unsupported(platform: &str) -> String {
    format!("{platform} has no drift read-back yet: its rules are not compared (supported: false)")
}

/// The reason of a rule with no binding on a platform that assigns ids.
pub const NOT_DEPLOYED: &str = "deployment state records no id for the rule on this tenant: it \
     was never deployed, or its state was lost (a deploy would create it, possibly beside a copy \
     the tenant already has)";

/// The reason of a rule the plan could not compile for its tenant.
pub const NOT_COMPILED: &str = "the rule does not compile for this tenant (see opentide deploy \
     --dry-run): drift cannot say what a deploy would send";

/// Reads back every expected rule, tenant by tenant.
fn read_all(
    expected: &[Expected],
    config: &opentide_compile::config::Config,
    root: &Path,
    cx: &Context<'_>,
    registry: &Registry,
) -> Vec<Finding> {
    let environment = Environment::from_pairs(cx.env.iter());
    let mut by_tenant: IndexMap<(String, String), Vec<&Expected>> = IndexMap::new();
    for rule in expected {
        by_tenant
            .entry((rule.platform.clone(), rule.tenant.clone()))
            .or_default()
            .push(rule);
    }
    let mut findings = Vec::new();
    for ((platform, tenant), rules) in by_tenant {
        let Some(reader) = registry
            .get(&platform)
            .and_then(|connector| connector.drift_reader())
        else {
            let reason = unsupported(&platform);
            findings.extend(
                rules
                    .into_iter()
                    .map(|rule| unread(rule, None, "unsupported", &reason)),
            );
            continue;
        };
        let setup = opentide_compile::plan::tenants(config, &PlatformKey::new(&platform))
            .iter()
            .find(|table| table.name == tenant)
            .and_then(|table| table.setup.as_object().cloned())
            .unwrap_or_default();
        let place = Place {
            platform: &platform,
            tenant: &tenant,
            setup: &setup,
            environment: &environment,
            root,
        };
        findings.extend(read_tenant(&place, &rules, reader, cx));
    }
    findings
}

/// Where one tenant's rules are read.
struct Place<'a> {
    platform: &'a str,
    tenant: &'a str,
    setup: &'a opentide_core::json::Object,
    environment: &'a Environment,
    root: &'a Path,
}

/// What each rule of one tenant needs read, before the tenant is opened:
/// its remote id, or the finding no read can change (`not_deployed`, a rule
/// that does not compile), or nothing to find (a disable or a delete of a
/// rule no binding records).
fn planned(place: &Place<'_>, rule: &Expected) -> Option<Result<String, Finding>> {
    if rule.fails {
        return Some(Err(unread(rule, None, "unreadable", NOT_COMPILED)));
    }
    match remote_id(place.root, rule) {
        Some(id) => Some(Ok(id)),
        None if rule.expect == Expect::Enabled => {
            Some(Err(unread(rule, None, "not_deployed", NOT_DEPLOYED)))
        }
        None => None,
    }
}

/// One tenant: opened as a deploy opens it, then each rule read back.
fn read_tenant(
    place: &Place<'_>,
    rules: &[&Expected],
    reader: &dyn Reader,
    cx: &Context<'_>,
) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mut to_read: Vec<(&Expected, String)> = Vec::new();
    for rule in rules {
        match planned(place, rule) {
            Some(Ok(id)) => to_read.push((rule, id)),
            Some(Err(finding)) => findings.push(finding),
            None => {}
        }
    }
    if to_read.is_empty() {
        return findings;
    }
    let none_read = |reason: &str| -> Vec<Finding> {
        to_read
            .iter()
            .map(|(rule, id)| unread(rule, Some(id.clone()), "not_reached", reason))
            .collect()
    };
    if (cx.interrupted)() {
        findings.extend(none_read("interrupted"));
        return findings;
    }
    let (connected, http) = match opentide_connectors::deploy_connection(
        place.platform,
        place.tenant,
        place.setup,
        place.environment,
        Resolve::Required,
        cx.proxy,
    ) {
        Ok(connection) => connection,
        Err(error) => {
            findings.extend(none_read(&error.to_string()));
            return findings;
        }
    };
    let cancel = CancellationToken::new();
    let context = TenantContext {
        tenant: &connected,
        http: &http,
        cancel: &cancel,
    };
    let mut stopped: Option<String> = None;
    for (rule, id) in to_read {
        if let Some(reason) = &stopped {
            findings.push(unread(rule, Some(id), "not_reached", reason));
            continue;
        }
        let request = read_back::Request {
            rule_id: id.clone(),
            expect: rule.expect,
            body: rule.body.clone(),
        };
        findings.push(match read_one(reader, context, &request, &cancel, cx) {
            Ok(drift) => Finding {
                expected: rule.clone(),
                remote_id: Some(id),
                state: drift.state.name(),
                differences: drift.differences,
                reason: None,
            },
            Err(error) => {
                // A tenant that stopped answering is not asked again.
                let state = if read_back::not_reached(&error) {
                    stopped = Some(error.to_string());
                    "not_reached"
                } else {
                    "unreadable"
                };
                unread(rule, Some(id), state, &error.to_string())
            }
        });
    }
    findings
}

/// One read, on the shared runtime, Ctrl-C watched.
fn read_one(
    reader: &dyn Reader,
    context: TenantContext<'_>,
    request: &read_back::Request,
    cancel: &CancellationToken,
    cx: &Context<'_>,
) -> Result<read_back::Drift, ConnectorError> {
    let ran = opentide_connectors::runtime::sync_call(|| {
        opentide_connectors::runtime::block_on(watched(
            reader.read(context, request),
            cancel,
            cx.interrupted,
        ))
    });
    let crashed = |message: String| ConnectorError::Crashed {
        platform: context.tenant.label.platform.clone(),
        tenant: context.tenant.label.tenant.clone(),
        message,
    };
    match ran {
        Ok(Ok(result)) => result,
        Ok(Err(error)) => Err(crashed(error.to_string())),
        Err(_) => Err(crashed("the read stopped unexpectedly".into())),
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

/// The report's document: `summary`, `platforms` and `findings` (every
/// rule that is not in sync).
pub fn document(findings: &[Finding]) -> Object {
    let mut data = Object::new();
    let mut summary = Object::new();
    summary.insert("rules".into(), Json::from(findings.len()));
    for (state, count) in counts(findings) {
        summary.insert(state.into(), Json::from(count));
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
                .filter(|finding| finding.state != "in_sync")
                .map(Finding::to_json)
                .collect(),
        ),
    );
    data
}

/// How a run ends (drift-1.0, Exit codes).
#[derive(Debug, PartialEq, Eq)]
pub struct Verdict {
    /// The envelope's `status`.
    pub status: Status,
    /// The exit code.
    pub exit: ExitCode,
    /// `failure.code`, when the run failed.
    pub failure: Option<&'static str>,
    /// The envelope's `message`.
    pub message: String,
}

/// The run's verdict from its counts (of *rules* findings): drift first,
/// then rules that could not be read, then a run that compared nothing.
pub fn verdict(
    allow_drift: bool,
    drift: usize,
    unchecked: usize,
    compared: usize,
    rules: usize,
) -> Verdict {
    let plural = crate::render::progress::plural;
    if drift > 0 {
        Verdict {
            status: Status::Issues,
            exit: if allow_drift {
                ExitCode::Success
            } else {
                ExitCode::Failure
            },
            failure: (!allow_drift).then_some(DRIFT_FOUND),
            message: format!(
                "{} out of step with the repository",
                plural(drift, "rule", None)
            ),
        }
    } else if unchecked > 0 {
        Verdict {
            status: Status::Failed,
            exit: ExitCode::Failure,
            failure: Some(DRIFT_INCOMPLETE),
            message: format!(
                "{} could not be read; {} in sync",
                plural(unchecked, "rule", None),
                plural(compared, "other", None)
            ),
        }
    } else if compared == 0 {
        Verdict {
            status: Status::Skipped,
            exit: ExitCode::Success,
            failure: None,
            message: if rules == 0 {
                "No rule to compare: the plan reads no rule on a tenant".to_owned()
            } else {
                format!(
                    "No rule could be compared: {} on platforms without a drift read-back",
                    plural(rules, "rule", None)
                )
            },
        }
    } else {
        Verdict {
            status: Status::Passed,
            exit: ExitCode::Success,
            failure: None,
            message: format!(
                "{} in sync with the repository",
                plural(compared, "rule", None)
            ),
        }
    }
}

/// The run's report, from its findings.
fn report(args: &Args, cx: &Context<'_>, findings: &[Finding]) -> Report {
    let data = document(findings);
    let drift = findings.iter().filter(|finding| finding.is_drift()).count();
    let unchecked = findings
        .iter()
        .filter(|finding| finding.is_unchecked())
        .count();
    let compared = findings
        .iter()
        .filter(|finding| matches!(finding.state, "in_sync" | "inflight"))
        .count();
    let mut report = Report::completed(COMMAND, data.clone());
    report.outcome.summary = data
        .get("summary")
        .and_then(Json::as_object)
        .cloned()
        .unwrap_or_default();
    let verdict = verdict(args.allow_drift, drift, unchecked, compared, findings.len());
    report.outcome.status = verdict.status;
    report.outcome.exit_code = verdict.exit;
    report.outcome.failure = verdict
        .failure
        .map(|code| Failure::new(code, verdict.message.clone()));
    report.outcome.message = verdict.message;
    if drift > 0 {
        report.outcome.next_actions.push(NextAction::new(
            "opentide deploy --strategy RELEASE --all --dry-run",
            "preview what a deploy would put back on the tenants out of step",
        ));
    }
    let text = match args.format.as_deref() {
        Some("markdown") => Some(markdown::render(findings, cx.version)),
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
                        ExitCode::Failure,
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
/// paths.
pub fn text_body(findings: &[Finding]) -> Vec<Block> {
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
        if let Some(reason) = finding
            .reason
            .as_deref()
            .filter(|_| finding.state != "unsupported")
        {
            lines.push(Text::plain(&format!("             {reason}")));
        }
    }
    if lines.is_empty() {
        Vec::new()
    } else {
        vec![Block::Lines(lines)]
    }
}

#[cfg(test)]
mod tests;
