//! The repository side of `opentide drift fix` (specifications `specs/drift.md`,
//! "Toward the repository", "Toward the tenant" and "Order"): the write-back
//! engine's one plan over every finding that resolves that way, its gate, its
//! application, and the rule that keeps a deploy from starting while what it
//! would send is not settled.
//!
//! - [`stage`] plans the write-back (`opentide_compile::write_back::plan`) and
//!   runs `opentide validate` on an overlay of the workspace with it applied
//!   (`apply_to_copy`), then sets each repository fix's result from what the
//!   engine says of its finding.
//! - [`apply_write_back`] (`--yes`) writes it, before anything is deployed.
//! - [`allow_list`] holds back the deploys that must not start: the
//!   write-back was not applied, or a deploy would send an object besides its
//!   own that the run does not settle.

use std::path::Path;

use opentide_compile::write_back::{
    self, ApplyError, GateOptions, Kind as WbKind, Outcome, State as WbState, Validated, Verdict,
    WriteBack,
};
use opentide_connectors::drift::REDACTED;
use opentide_connectors::sysdig::kinds as sysdig_kinds;
use opentide_workspace::OsFs;

use super::drift::{self, Finding};
use super::drift_fix::{
    Action, Args, COMMAND, Context, Direction, Fix, Policy, Resolved, WrittenFile,
    difference_direction,
};
use super::{Report, placement};
use crate::json::Json;
use crate::queries::EngineQueries;

/// What the write-back stage left for the later ones.
#[derive(Default)]
pub struct Staged {
    /// The plan, with the workspace's root and the validate gate's proof,
    /// when there is something to write and the gate passed.
    pending: Option<Pending>,
    /// The message of `drift_fix_invalid`, when the gate refused the
    /// write-back: nothing is written, and no deploy of the run starts.
    pub invalid: Option<String>,
    /// Why no deploy of the run starts, when the write-back is not applied:
    /// the reason code and the sentence.
    blocked: Option<(&'static str, String)>,
}

struct Pending {
    write_back: WriteBack,
    proof: Validated,
    /// The fix of each finding of the plan, by the plan's index.
    fixes: Vec<usize>,
}

/// The finding the engine reads of *finding*, with the paths of the
/// differences that resolve toward the repository.
fn engine_finding(
    args: &Args,
    policy: &dyn Policy,
    finding: &Finding,
) -> Option<write_back::Finding> {
    let expected = &finding.expected;
    let state = match finding.state {
        "drifted" => WbState::Drifted,
        "missing" => WbState::Missing,
        "lingering" => WbState::Lingering,
        "not_deployed" => WbState::NotDeployed,
        _ => return None,
    };
    let paths = finding
        .differences
        .iter()
        .filter(|difference| {
            difference_direction(args, policy, finding, Some(&difference.path))
                == Some(Direction::Repository)
        })
        .map(|difference| difference.path.clone())
        .collect();
    Some(write_back::Finding {
        kind: WbKind::parse(expected.kind)?,
        platform: expected.platform.clone(),
        tenant: expected.tenant.clone(),
        uuid: Some(expected.uuid.clone()).filter(|uuid| !uuid.is_empty()),
        key: expected.key.clone().unwrap_or(Json::Null),
        state,
        held: finding
            .held
            .as_ref()
            .map_or(Json::Null, |held| held.json().clone()),
        paths,
    })
}

/// The day a fix is made, for `metadata.modified`.
fn today(cx: &Context<'_>) -> String {
    jiff::tz::TimeZone::UTC
        .to_datetime(cx.now)
        .date()
        .to_string()
}

/// Plans the write-back of every fix toward the repository, gates it, and
/// sets those fixes' results.
///
/// # Errors
///
/// The workspace cannot be opened for the write-back: the cause's own code.
pub fn stage(
    args: &Args,
    cx: &Context<'_>,
    policy: &dyn Policy,
    findings: &[Finding],
    fixes: &mut [Fix],
) -> Result<Staged, Box<Report>> {
    let mut staged = Staged::default();
    let mut engine: Vec<write_back::Finding> = Vec::new();
    let mut positions: Vec<usize> = Vec::new();
    for (position, fix) in fixes.iter().enumerate() {
        if fix.action != Action::WriteBack || fix.result != Resolved::Planned {
            continue;
        }
        if let Some(found) = engine_finding(args, policy, &findings[fix.finding]) {
            engine.push(found);
            positions.push(position);
        }
    }
    if engine.is_empty() {
        return Ok(staged);
    }
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let ws = super::open(options).map_err(|message| Box::new(Report::error(COMMAND, message)))?;
    let write_back = write_back::plan(
        &ws,
        &engine,
        &write_back::Options {
            date: today(cx),
            delete: args.delete,
        },
    );
    let root = ws.root().to_path_buf();
    for (index, position) in positions.iter().enumerate() {
        let finding = &findings[fixes[*position].finding];
        settle(&mut fixes[*position], finding, &write_back, index, &root);
    }
    if write_back.files().is_empty() {
        return Ok(staged);
    }
    let options = GateOptions {
        query_check: Some(&EngineQueries),
        platform_configurations: crate::plugins::configurations(),
        drift_policy: Some(&opentide_connectors::drift::policy::Check),
    };
    let verdict = write_back::apply_to_copy(&write_back, &ws, &options);
    if let Some(proof) = verdict.proof.clone().filter(|_| verdict.valid) {
        staged.pending = Some(Pending {
            write_back,
            proof,
            fixes: positions,
        });
        return Ok(staged);
    }
    // The gate refused it: nothing is written, and no deploy starts. The
    // fixes stay as planned (the run is `drift_fix_invalid`, which a `failed`
    // fix would outrank), and the message names the findings that broke it.
    let message = invalid_message(&verdict, &positions, findings, fixes);
    staged.blocked = Some((
        "write_back_invalid",
        format!("the write-back would fail `opentide validate`: {message}"),
    ));
    staged.invalid = Some(message);
    Ok(staged)
}

/// The message of `drift_fix_invalid`: what failed, and which findings broke
/// it, with the first diagnostics.
fn invalid_message(
    verdict: &Verdict,
    positions: &[usize],
    findings: &[Finding],
    fixes: &[Fix],
) -> String {
    let mut message = String::from(
        "The write-back would fail `opentide validate`. Nothing was written to the workspace, \
         and no deploy started.",
    );
    if let Some(error) = &verdict.error {
        message.push_str(&format!(" {error}."));
    }
    if verdict.baseline_failed {
        message
            .push_str(" The workspace already fails `opentide validate`, so no finding is blamed.");
    }
    let blamed: Vec<String> = verdict
        .broke
        .iter()
        .filter_map(|index| positions.get(*index))
        .map(|position| super::drift_fix::label(&findings[fixes[*position].finding]))
        .collect();
    if !blamed.is_empty() {
        message.push_str(&format!(" It breaks validation: {}.", blamed.join("; ")));
    }
    if let Some(note) = &verdict.blame_note {
        message.push_str(&format!(" {note}"));
    }
    for diagnostic in verdict.diagnostics.iter().take(5) {
        message.push_str(&format!(" [{}]", diagnostic.code));
    }
    message
}

/// Sets *fix* (the engine's finding *index*) from what the engine says of it.
fn settle(fix: &mut Fix, finding: &Finding, write_back: &WriteBack, index: usize, root: &Path) {
    let files: Vec<WrittenFile> = write_back
        .files_of(index)
        .iter()
        .map(|file| WrittenFile {
            path: file
                .path
                .strip_prefix(root)
                .unwrap_or(&file.path)
                .to_string_lossy()
                .replace('\\', "/"),
            paths: file.paths.clone(),
        })
        .collect();
    fix.files = files;
    match write_back.outcome(index) {
        Outcome::Resolved => {}
        Outcome::NotExpressible { .. } => {
            let mut refused: Vec<&write_back::NotExpressible> = write_back
                .not_expressible
                .iter()
                .filter(|entry| entry.finding == index)
                .collect();
            // The first in the order of the finding's differences.
            refused.sort_by_key(|entry| {
                entry
                    .field
                    .as_ref()
                    .and_then(|field| finding.differences.iter().position(|d| &d.path == field))
                    .unwrap_or(usize::MAX)
            });
            fix.result = Resolved::NotExpressible;
            fix.reason_code = refused.first().map(|entry| entry.code.to_owned());
            fix.reason = Some(refusal_sentence(finding, &refused));
        }
        Outcome::Reported => {
            let entry = write_back
                .reported
                .iter()
                .find(|entry| entry.finding == index);
            fix.action = Action::Report;
            fix.result = Resolved::Reported;
            fix.reason_code = entry.map(|entry| entry.code.to_owned());
            fix.reason = entry.map(|entry| entry.reason.clone());
        }
    }
}

/// Whether the difference of *finding* at *path* is one the profile marks
/// `secrets`: its values print as the redaction.
fn is_secret(finding: &Finding, path: &str) -> bool {
    finding
        .differences
        .iter()
        .filter(|difference| difference.path == path)
        .any(|difference| {
            [&difference.expected, &difference.observed]
                .into_iter()
                .flatten()
                .any(|value| value.as_str() == Some(REDACTED))
        })
}

/// A sentence naming every refused field, except that a field at a secret
/// path is counted, never named.
fn refusal_sentence(finding: &Finding, refused: &[&write_back::NotExpressible]) -> String {
    let mut named = Vec::new();
    let mut secret = 0_usize;
    for entry in refused {
        match &entry.field {
            Some(field) if is_secret(finding, field) => secret += 1,
            Some(field) => named.push(format!("`{field}`: {}", entry.reason)),
            None => named.push(entry.reason.clone()),
        }
    }
    if secret > 0 {
        named.push(format!(
            "{} at a path that holds a secret, not named",
            crate::render::progress::plural(secret, "field", None)
        ));
    }
    format!("not written back: {}", named.join("; "))
}

/// Applies the write-back (`--yes`): what is written is `applied`; a failure
/// is `failed` with its code, and no deploy starts.
pub fn apply_write_back(staged: &mut Staged, fixes: &mut [Fix]) {
    let Some(pending) = staged.pending.take() else {
        return;
    };
    let result = write_back::apply(&pending.write_back, &OsFs, &pending.proof);
    match result {
        Ok(_) => {
            for (index, position) in pending.fixes.iter().enumerate() {
                let fix = &mut fixes[*position];
                if fix.result == Resolved::Planned
                    && pending.write_back.outcome(index) == Outcome::Resolved
                {
                    fix.result = Resolved::Applied;
                }
            }
        }
        Err(error) => {
            let reason = format!("the write-back could not be written: {error}");
            for (index, position) in pending.fixes.iter().enumerate() {
                let fix = &mut fixes[*position];
                // Only what was written is listed: nothing was, or it was put back.
                let wrote = !pending.write_back.files_of(index).is_empty();
                if wrote {
                    fix.files.clear();
                    fix.result = Resolved::Failed;
                    fix.reason_code = Some(
                        match error {
                            ApplyError::Changed(_) => "workspace_changed",
                            ApplyError::Io { .. } => "write_failed",
                            ApplyError::NotValidated | ApplyError::OutsideRoot(_) => {
                                "write_refused"
                            }
                        }
                        .to_owned(),
                    );
                    fix.reason = Some(reason.clone());
                }
            }
            staged.blocked = Some(("write_back_failed", reason));
        }
    }
}

/// Holds back the deploys that must not start. A deploy starts only if the
/// write-back was applied (or none was needed), and each object it sends
/// besides its own is, in this run, `in_sync`, `inflight`, sent by a deploy
/// that starts, or written back whole. Otherwise its fix is `not_attempted`:
/// the tenant keeps what it holds. A dry run marks the same fixes.
pub fn allow_list(args: &Args, findings: &[Finding], fixes: &mut [Fix], staged: &Staged) {
    let deploying = |fix: &Fix| matches!(fix.action, Action::Deploy | Action::Delete);
    if let Some((code, reason)) = &staged.blocked {
        for fix in fixes.iter_mut().filter(|fix| deploying(fix)) {
            if fix.result == Resolved::Planned {
                not_attempted(fix, code, reason);
            }
        }
        return;
    }
    // Holding one deploy back can hold others, which sent it: until nothing
    // changes.
    loop {
        let mut changed = false;
        for position in 0..fixes.len() {
            if !deploying(&fixes[position]) || fixes[position].result != Resolved::Planned {
                continue;
            }
            if let Some((code, reason)) = unsettled(args, findings, fixes, position) {
                not_attempted(&mut fixes[position], code, &reason);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn not_attempted(fix: &mut Fix, code: &str, reason: &str) {
    fix.result = Resolved::NotAttempted;
    fix.reason_code = Some(code.to_owned());
    fix.reason = Some(reason.to_owned());
}

/// Why the deploy of `fixes[position]` must not start, if it must not: an
/// object it sends besides its own is not settled.
fn unsettled(
    args: &Args,
    findings: &[Finding],
    fixes: &[Fix],
    position: usize,
) -> Option<(&'static str, String)> {
    let finding = &findings[fixes[position].finding];
    let expected = &finding.expected;
    let compared = |kind: &str| {
        args.compare.kinds.is_empty() || args.compare.kinds.iter().any(|name| name == kind)
    };
    let mut others: Vec<usize> = Vec::new();
    // A rule sends the Falco entries it names: those of the tenant.
    let sends_definitions = expected.platform == "sysdig"
        && matches!(expected.kind, drift::RULE | sysdig_kinds::POLICY_MEMBERSHIP);
    if sends_definitions && !compared(sysdig_kinds::FALCO_DEFINITION) {
        return Some((
            "not_compared",
            "the deploy would send the Falco entries the rule names, which `--kind` left out of \
             the comparison"
                .to_owned(),
        ));
    }
    for (index, other) in findings.iter().enumerate() {
        let theirs = &other.expected;
        if std::ptr::eq(other, finding) || theirs.platform != expected.platform {
            continue;
        }
        let definition_of_tenant = sends_definitions
            && theirs.kind == sysdig_kinds::FALCO_DEFINITION
            && theirs.tenant == expected.tenant;
        // A field of the rule or its block feeds every tenant it is deployed to.
        let same_rule = matches!(expected.kind, drift::RULE | sysdig_kinds::POLICY_MEMBERSHIP)
            && theirs.kind == drift::RULE
            && !expected.uuid.is_empty()
            && theirs.uuid == expected.uuid
            && theirs.tenant != expected.tenant;
        if definition_of_tenant || same_rule {
            others.push(index);
        }
    }
    for index in others {
        let other = &findings[index];
        if matches!(other.state, "in_sync" | "inflight") {
            continue;
        }
        if !other.is_drift() {
            // `unreadable`, `not_reached` or `unsupported`.
            return Some((
                "not_compared",
                format!(
                    "the deploy would send {}, which could not be compared",
                    super::drift_fix::label(other)
                ),
            ));
        }
        let settled = fixes.iter().any(|fix| {
            fix.finding == index
                && match fix.action {
                    Action::Deploy | Action::Delete => {
                        matches!(fix.result, Resolved::Planned | Resolved::Applied)
                    }
                    // Whole: a partly expressible finding is `not_expressible`.
                    Action::WriteBack => {
                        matches!(fix.result, Resolved::Planned | Resolved::Applied)
                    }
                    Action::Report => false,
                }
        });
        if !settled {
            return Some((
                "definition_unresolved",
                format!(
                    "the deploy would send {}, which this run does not resolve",
                    super::drift_fix::label(other)
                ),
            ));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commands::drift::Expected;

    /// One finding of *kind* on *tenant* of *platform*, of the rule *uuid*.
    fn finding(
        kind: &'static str,
        platform: &str,
        tenant: &str,
        uuid: &str,
        state: &'static str,
    ) -> Finding {
        Finding {
            expected: Expected {
                platform: platform.into(),
                tenant: tenant.into(),
                uuid: uuid.into(),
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
            remote_id: None,
            state,
            differences: Vec::new(),
            reason: None,
            info: Vec::new(),
            inflight: None,
            held: None,
        }
    }

    fn fix(finding: usize, action: Action, result: Resolved) -> Fix {
        Fix {
            finding,
            direction: Some(match action {
                Action::WriteBack => Direction::Repository,
                _ => Direction::Tenant,
            }),
            action,
            result,
            files: Vec::new(),
            deploy: Vec::new(),
            reason: None,
            reason_code: None,
        }
    }

    fn results(fixes: &[Fix]) -> Vec<(Resolved, Option<&str>)> {
        fixes
            .iter()
            .map(|fix| (fix.result, fix.reason_code.as_deref()))
            .collect()
    }

    fn kinds(names: &[&str]) -> Args {
        let mut args = Args::default();
        args.compare.kinds = names.iter().map(|name| (*name).to_owned()).collect();
        args
    }

    const RULE_A: &str = "00000000-0000-4000-8000-00000000000a";

    /// A Sysdig rule that drifted on `eu3`, and a Falco list of that tenant in *state*.
    fn rule_and_definition(state: &'static str) -> Vec<Finding> {
        vec![
            finding(drift::RULE, "sysdig", "eu3", RULE_A, "drifted"),
            finding(sysdig_kinds::FALCO_DEFINITION, "sysdig", "eu3", "", state),
        ]
    }

    #[test]
    fn a_write_back_that_was_not_applied_starts_no_deploy() {
        let findings = vec![
            finding(drift::RULE, "datadog", "eu", RULE_A, "drifted"),
            finding(drift::RULE, "datadog", "us", "other", "lingering"),
        ];
        let mut fixes = vec![
            fix(0, Action::Deploy, Resolved::Planned),
            fix(1, Action::Delete, Resolved::Planned),
        ];
        let staged = Staged {
            blocked: Some(("write_back_failed", "it failed".to_owned())),
            ..Staged::default()
        };
        allow_list(&Args::default(), &findings, &mut fixes, &staged);
        assert_eq!(
            results(&fixes),
            [
                (Resolved::NotAttempted, Some("write_back_failed")),
                (Resolved::NotAttempted, Some("write_back_failed"))
            ]
        );
        // Without it, nothing is held back.
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        allow_list(&Args::default(), &findings, &mut fixes, &Staged::default());
        assert_eq!(fixes[0].result, Resolved::Planned);
    }

    #[test]
    fn a_rule_deploy_waits_for_the_falco_entries_of_its_tenant_to_be_settled() {
        let unresolved = [
            Resolved::Excluded,
            Resolved::NoDirection,
            Resolved::Conflict,
            Resolved::NotExpressible,
            Resolved::Reported,
            Resolved::Failed,
        ];
        for result in unresolved {
            let findings = rule_and_definition("drifted");
            let mut fixes = vec![
                fix(0, Action::Deploy, Resolved::Planned),
                fix(1, Action::Report, result),
            ];
            allow_list(&Args::default(), &findings, &mut fixes, &Staged::default());
            assert_eq!(
                results(&fixes)[0],
                (Resolved::NotAttempted, Some("definition_unresolved")),
                "{result:?}"
            );
        }
        // The same entry in sync, deployed by this run, or written back whole
        // is settled, and the rule's deploy starts.
        let settled: [(&'static str, Option<Fix>); 4] = [
            ("in_sync", None),
            ("inflight", None),
            ("drifted", Some(fix(1, Action::Deploy, Resolved::Planned))),
            (
                "drifted",
                Some(fix(1, Action::WriteBack, Resolved::Applied)),
            ),
        ];
        for (state, other) in settled {
            let findings = rule_and_definition(state);
            let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
            fixes.extend(other);
            allow_list(&Args::default(), &findings, &mut fixes, &Staged::default());
            assert_eq!(fixes[0].result, Resolved::Planned, "{state}");
        }
        // Another tenant's entry is not sent by this rule.
        let mut findings = rule_and_definition("drifted");
        findings[1].expected.tenant = "us1".into();
        let mut fixes = vec![
            fix(0, Action::Deploy, Resolved::Planned),
            fix(1, Action::Report, Resolved::NoDirection),
        ];
        allow_list(&Args::default(), &findings, &mut fixes, &Staged::default());
        assert_eq!(fixes[0].result, Resolved::Planned);
    }

    #[test]
    fn an_entry_that_could_not_be_compared_or_was_left_out_of_the_comparison_is_not_compared() {
        for state in ["unreadable", "not_reached", "unsupported"] {
            let findings = rule_and_definition(state);
            let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
            allow_list(&Args::default(), &findings, &mut fixes, &Staged::default());
            assert_eq!(
                results(&fixes)[0],
                (Resolved::NotAttempted, Some("not_compared")),
                "{state}"
            );
        }
        // `--kind rule` leaves the entries a Sysdig rule names uncompared:
        // the deploy refuses, whatever else the run holds.
        let findings = vec![finding(drift::RULE, "sysdig", "eu3", RULE_A, "drifted")];
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        allow_list(&kinds(&["rule"]), &findings, &mut fixes, &Staged::default());
        assert_eq!(
            results(&fixes)[0],
            (Resolved::NotAttempted, Some("not_compared"))
        );
        // With the entries in the comparison, or on a platform that has none.
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        let both = kinds(&["rule", sysdig_kinds::FALCO_DEFINITION]);
        allow_list(&both, &findings, &mut fixes, &Staged::default());
        assert_eq!(fixes[0].result, Resolved::Planned);
        let findings = vec![finding(drift::RULE, "datadog", "eu", RULE_A, "drifted")];
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        allow_list(&kinds(&["rule"]), &findings, &mut fixes, &Staged::default());
        assert_eq!(fixes[0].result, Resolved::Planned);
    }

    #[test]
    fn a_rule_deploy_waits_for_the_same_rule_on_the_other_tenants() {
        let findings = vec![
            finding(drift::RULE, "datadog", "eu", RULE_A, "drifted"),
            finding(drift::RULE, "datadog", "us", RULE_A, "drifted"),
            finding(drift::RULE, "datadog", "ap", RULE_A, "in_sync"),
            // Another rule's finding on another tenant is not sent with it.
            finding(drift::RULE, "datadog", "au", "other", "drifted"),
        ];
        let mut fixes = vec![
            fix(0, Action::Deploy, Resolved::Planned),
            fix(1, Action::Report, Resolved::NoDirection),
            fix(3, Action::Report, Resolved::NoDirection),
        ];
        allow_list(&Args::default(), &findings, &mut fixes, &Staged::default());
        assert_eq!(
            results(&fixes)[0],
            (Resolved::NotAttempted, Some("definition_unresolved"))
        );
        // Settled: the other tenant's finding is deployed by this run.
        let mut fixes = vec![
            fix(0, Action::Deploy, Resolved::Planned),
            fix(1, Action::Deploy, Resolved::Planned),
        ];
        allow_list(&Args::default(), &findings, &mut fixes, &Staged::default());
        assert_eq!(fixes[0].result, Resolved::Planned);
        assert_eq!(fixes[1].result, Resolved::Planned);
    }

    #[test]
    fn holding_one_deploy_back_holds_back_the_deploy_that_sends_it() {
        // eu sends us and us sends ap, which is unresolved: us is held back,
        // and then eu, which sent the deploy that does not start.
        let findings = vec![
            finding(drift::RULE, "datadog", "eu", RULE_A, "drifted"),
            finding(drift::RULE, "datadog", "us", RULE_A, "drifted"),
            finding(drift::RULE, "datadog", "ap", RULE_A, "drifted"),
        ];
        let mut fixes = vec![
            fix(0, Action::Deploy, Resolved::Planned),
            fix(1, Action::Deploy, Resolved::Planned),
            fix(2, Action::Report, Resolved::Conflict),
        ];
        allow_list(&Args::default(), &findings, &mut fixes, &Staged::default());
        assert_eq!(fixes[0].result, Resolved::NotAttempted);
        assert_eq!(fixes[1].result, Resolved::NotAttempted);
        assert_eq!(fixes[2].result, Resolved::Conflict);
    }
}
