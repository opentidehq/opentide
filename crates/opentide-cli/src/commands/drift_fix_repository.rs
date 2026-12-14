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

/// The Falco entries each deploy of a Sysdig rule (or its memberships) sends
/// with it, by the finding's index: the entries the deploy's own plan sends
/// ([`super::deploy_definitions::entries_sent_with_rule`]). `None` for a rule
/// whose file does not read: every entry of the tenant is taken as sent.
#[derive(Default)]
pub struct Sent(std::collections::BTreeMap<usize, Option<std::collections::BTreeSet<String>>>);

impl Sent {
    /// The deploy of the finding *finding* sends the entries *names*.
    pub fn insert(&mut self, finding: usize, names: Option<std::collections::BTreeSet<String>>) {
        self.0.insert(finding, names);
    }
}

/// The entries each planned deploy of a Sysdig rule sends, asked of the
/// deploy's own planning.
///
/// # Errors
///
/// The workspace cannot be opened: the cause's own code.
pub fn sent_with(
    cx: &Context<'_>,
    findings: &[Finding],
    fixes: &[Fix],
) -> Result<Sent, Box<Report>> {
    let mut sent = Sent::default();
    let wanted: Vec<usize> = fixes
        .iter()
        .filter(|fix| fix.result == Resolved::Planned && matches!(fix.action, Action::Deploy))
        .map(|fix| fix.finding)
        .filter(|index| {
            let expected = &findings[*index].expected;
            expected.platform == "sysdig"
                && matches!(expected.kind, drift::RULE | sysdig_kinds::POLICY_MEMBERSHIP)
        })
        .collect();
    if wanted.is_empty() {
        return Ok(sent);
    }
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let ws = super::open(options).map_err(|message| Box::new(Report::error(COMMAND, message)))?;
    let owned = opentide_compile::Owned::new(
        &opentide_schema::vocab::Vocabularies::bundled(),
        &ws.configuration().resolved,
    )
    .map_err(|error| Box::new(Report::error(COMMAND, error.to_string())))?;
    for index in wanted {
        let expected = &findings[index].expected;
        sent.insert(
            index,
            super::deploy_definitions::entries_sent_with_rule(
                &ws,
                &owned,
                &expected.tenant,
                &expected.uuid,
            ),
        );
    }
    Ok(sent)
}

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
    // The gate refused it: nothing is written, and no deploy starts. Each
    // fix the refused write-back would have written is `not_attempted` (which
    // wins over `not_expressible` for a partly expressible finding, whose
    // reason still names its refused fields and whose files list what would
    // have been written); the findings that broke validation name the
    // diagnostics' codes.
    for (index, position) in positions.iter().enumerate() {
        let finding = &findings[fixes[*position].finding];
        let fix = &mut fixes[*position];
        if fix.files.is_empty() {
            continue;
        }
        let mut reason = String::from("the write-back would fail `opentide validate`");
        if verdict.broke.contains(&index) {
            let codes = diagnostic_codes(&verdict, finding, &fix.files);
            if !codes.is_empty() {
                reason.push_str(&format!(" at {}", codes.join(", ")));
            }
        }
        if fix.result == Resolved::NotExpressible
            && let Some(refused) = fix.reason.take()
        {
            reason.push_str(&format!("; {refused}"));
        }
        fix.result = Resolved::NotAttempted;
        fix.reason_code = Some("write_back_invalid".to_owned());
        fix.reason = Some(reason);
    }
    let message = invalid_message(&verdict, &positions, findings, fixes);
    staged.blocked = Some((
        "write_back_invalid",
        format!("the write-back would fail `opentide validate`: {message}"),
    ));
    staged.invalid = Some(message);
    Ok(staged)
}

/// The codes of the diagnostics that name *finding*'s object or one of its
/// files: codes only, never a message.
fn diagnostic_codes(verdict: &Verdict, finding: &Finding, files: &[WrittenFile]) -> Vec<String> {
    let mut codes: Vec<String> = Vec::new();
    for diagnostic in &verdict.diagnostics {
        let by_object =
            !finding.expected.uuid.is_empty() && diagnostic.object_uuid == finding.expected.uuid;
        let by_file = diagnostic.file_path.as_ref().is_some_and(|path| {
            files.iter().any(|file| {
                path.to_string_lossy()
                    .replace('\\', "/")
                    .ends_with(&file.path)
            })
        });
        if (by_object || by_file) && !codes.contains(&diagnostic.code) {
            codes.push(diagnostic.code.clone());
        }
    }
    codes.truncate(5);
    codes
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
pub fn allow_list(
    args: &Args,
    findings: &[Finding],
    fixes: &mut [Fix],
    staged: &Staged,
    sent: &Sent,
) {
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
            if let Some((code, reason)) = unsettled(args, findings, fixes, position, sent) {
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
    sent: &Sent,
) -> Option<(&'static str, String)> {
    let finding_index = fixes[position].finding;
    let finding = &findings[finding_index];
    let expected = &finding.expected;
    let compared = |kind: &str| {
        args.compare.kinds.is_empty() || args.compare.kinds.iter().any(|name| name == kind)
    };
    // The Falco entries the deploy's own plan sends with the rule: those it
    // names on the tenant. `None` for another object, which sends only itself.
    let names = sent.0.get(&finding_index)?;
    let is_sent = |other: &Finding| {
        let theirs = &other.expected;
        theirs.kind == sysdig_kinds::FALCO_DEFINITION
            && theirs.platform == expected.platform
            && theirs.tenant == expected.tenant
            && names.as_ref().is_none_or(|names| {
                theirs
                    .key
                    .as_ref()
                    .and_then(|key| key.get("name"))
                    .and_then(Json::as_str)
                    .is_some_and(|name| names.contains(name))
            })
    };
    // Entries the file holds that the deploy sends, with `--kind` leaving
    // Falco definitions out of the comparison: refused, not guessed at.
    let sends_any = names.as_ref().is_none_or(|names| !names.is_empty());
    if sends_any && !compared(sysdig_kinds::FALCO_DEFINITION) {
        return Some((
            "not_compared",
            "the deploy would send the Falco entries the rule names, which `--kind` left out of \
             the comparison"
                .to_owned(),
        ));
    }
    for (index, other) in findings.iter().enumerate() {
        if std::ptr::eq(other, finding) || !is_sent(other) {
            continue;
        }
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
                    // Whole: a partly expressible finding is `not_expressible`.
                    Action::Deploy | Action::Delete | Action::WriteBack => {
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

    fn sent(names: Option<&[&str]>) -> Sent {
        let mut sent = Sent::default();
        sent.insert(
            0,
            names.map(|names| names.iter().map(|name| (*name).to_owned()).collect()),
        );
        sent
    }

    fn run(args: &Args, findings: &[Finding], fixes: &mut [Fix], sent: &Sent) {
        allow_list(args, findings, fixes, &Staged::default(), sent);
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
        allow_list(
            &Args::default(),
            &findings,
            &mut fixes,
            &staged,
            &Sent::default(),
        );
        assert_eq!(
            results(&fixes),
            [
                (Resolved::NotAttempted, Some("write_back_failed")),
                (Resolved::NotAttempted, Some("write_back_failed"))
            ]
        );
        // Without it, nothing is held back.
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        run(&Args::default(), &findings, &mut fixes, &Sent::default());
        assert_eq!(fixes[0].result, Resolved::Planned);
    }

    #[test]
    fn a_rule_deploy_waits_for_the_falco_entries_its_own_plan_sends() {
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
            run(
                &Args::default(),
                &findings,
                &mut fixes,
                &sent(Some(&["ci"])),
            );
            assert_eq!(
                results(&fixes)[0],
                (Resolved::NotAttempted, Some("definition_unresolved")),
                "{result:?}"
            );
        }
        // An entry the deploy does not send (the rule does not name it) does
        // not hold it back, whatever the run does with the entry.
        let findings = rule_and_definition("drifted");
        let mut fixes = vec![
            fix(0, Action::Deploy, Resolved::Planned),
            fix(1, Action::Report, Resolved::NoDirection),
        ];
        run(
            &Args::default(),
            &findings,
            &mut fixes,
            &sent(Some(&["other"])),
        );
        assert_eq!(fixes[0].result, Resolved::Planned);
        // A rule whose file did not read sends every entry of the tenant.
        let mut fixes = vec![
            fix(0, Action::Deploy, Resolved::Planned),
            fix(1, Action::Report, Resolved::NoDirection),
        ];
        run(&Args::default(), &findings, &mut fixes, &sent(None));
        assert_eq!(fixes[0].result, Resolved::NotAttempted);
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
            run(
                &Args::default(),
                &findings,
                &mut fixes,
                &sent(Some(&["ci"])),
            );
            assert_eq!(fixes[0].result, Resolved::Planned, "{state}");
        }
        // Another tenant's entry is not sent by this deploy, and another
        // tenant's finding of the same rule is no object it sends: a narrowed
        // deploy reaches one tenant.
        let mut findings = rule_and_definition("drifted");
        findings[1].expected.tenant = "us1".into();
        findings.push(finding(drift::RULE, "sysdig", "us1", RULE_A, "drifted"));
        let mut fixes = vec![
            fix(0, Action::Deploy, Resolved::Planned),
            fix(1, Action::Report, Resolved::NoDirection),
            fix(2, Action::Report, Resolved::NoDirection),
        ];
        run(
            &Args::default(),
            &findings,
            &mut fixes,
            &sent(Some(&["ci"])),
        );
        assert_eq!(fixes[0].result, Resolved::Planned);
    }

    #[test]
    fn an_entry_that_could_not_be_compared_or_was_left_out_of_the_comparison_is_not_compared() {
        for state in ["unreadable", "not_reached", "unsupported"] {
            let findings = rule_and_definition(state);
            let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
            run(
                &Args::default(),
                &findings,
                &mut fixes,
                &sent(Some(&["ci"])),
            );
            assert_eq!(
                results(&fixes)[0],
                (Resolved::NotAttempted, Some("not_compared")),
                "{state}"
            );
        }
        // `--kind rule` leaves the entries a Sysdig rule names uncompared:
        // the deploy refuses when it sends any, whatever else the run holds.
        let findings = vec![finding(drift::RULE, "sysdig", "eu3", RULE_A, "drifted")];
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        run(
            &kinds(&["rule"]),
            &findings,
            &mut fixes,
            &sent(Some(&["ci"])),
        );
        assert_eq!(
            results(&fixes)[0],
            (Resolved::NotAttempted, Some("not_compared"))
        );
        // A rule that names no entry has nothing to compare.
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        run(&kinds(&["rule"]), &findings, &mut fixes, &sent(Some(&[])));
        assert_eq!(fixes[0].result, Resolved::Planned);
        // With the entries in the comparison, or on a platform that has none.
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        let both = kinds(&["rule", sysdig_kinds::FALCO_DEFINITION]);
        run(&both, &findings, &mut fixes, &sent(Some(&["ci"])));
        assert_eq!(fixes[0].result, Resolved::Planned);
        let findings = vec![finding(drift::RULE, "datadog", "eu", RULE_A, "drifted")];
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        run(&kinds(&["rule"]), &findings, &mut fixes, &Sent::default());
        assert_eq!(fixes[0].result, Resolved::Planned);
    }
}
