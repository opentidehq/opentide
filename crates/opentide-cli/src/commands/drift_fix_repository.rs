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

use std::path::{Path, PathBuf};

use opentide_compile::write_back::{
    self, ApplyError, GateOptions, Kind as WbKind, Outcome, State as WbState, Validated, Verdict,
    WriteBack,
};
use opentide_connectors::splunk::kinds as splunk_kinds;
use opentide_connectors::splunk::macros::Identity;
use opentide_connectors::sysdig::kinds as sysdig_kinds;

use super::drift::{self, Expected, Finding};
use super::drift_fix::{
    Action, Args, COMMAND, Context, Direction, Fix, Policy, Resolved, WrittenFile,
    difference_direction,
};
use super::{Report, placement};
use crate::json::Json;
use crate::queries::EngineQueries;

/// The objects each deploy of a rule sends with it, by the finding's index:
/// the Falco entries of a Sysdig rule (or its memberships), by name, the
/// entries the deploy's own plan sends
/// (`deploy_definitions::entries_sent_with_rule`); the search macros of a
/// Splunk rule, by `macro_name`, those the deploy's own plan writes with it
/// (`deploy_macros::macros_sent_with_rule`). `None` for a rule whose file
/// does not read: every object of the tenant is taken as sent.
#[derive(Default)]
pub struct Sent(std::collections::BTreeMap<usize, Option<std::collections::BTreeSet<String>>>);

impl Sent {
    /// The deploy of the finding *finding* sends the entries *names*.
    pub fn insert(&mut self, finding: usize, names: Option<std::collections::BTreeSet<String>>) {
        self.0.insert(finding, names);
    }
}

/// The platform whose rules send search macros.
const SPLUNK: &str = opentide_schema::platforms::PlatformId::Splunk.as_str();

/// A Splunk search macro as [`Sent`] names it: `<app>/<name>/<arity>`.
fn macro_name(identity: &Identity) -> String {
    format!("{}/{}/{}", identity.app, identity.name, identity.arity)
}

/// The objects each planned deploy of a Sysdig or Splunk rule sends, asked
/// of the deploy's own planning.
///
/// # Errors
///
/// The workspace cannot be opened: the cause's own code.
pub fn sent_with(
    cx: &Context<'_>,
    findings: &[Finding],
    fixes: &[Fix],
    staged: &Staged,
) -> Result<Sent, Box<Report>> {
    let mut sent = Sent::default();
    let wanted: Vec<usize> = fixes
        .iter()
        .filter(|fix| fix.result == Resolved::Planned && matches!(fix.action, Action::Deploy))
        .map(|fix| fix.finding)
        .filter(|index| {
            let expected = &findings[*index].expected;
            (expected.platform == "sysdig"
                && matches!(expected.kind, drift::RULE | sysdig_kinds::POLICY_MEMBERSHIP))
                || (expected.platform == SPLUNK && expected.kind == drift::RULE)
        })
        .collect();
    if wanted.is_empty() {
        return Ok(sent);
    }
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let mut ws =
        super::open(options).map_err(|message| Box::new(Report::error(COMMAND, message)))?;
    // A dry run plans the deploys on the workspace as the write-back would
    // leave it (the gate's overlay), as a run that applied it reads the disk.
    if let Some(pending) = &staged.pending {
        ws = write_back::overlay(&ws, &pending.write_back)
            .map_err(|message| Box::new(Report::error(COMMAND, message)))?;
    }
    let owned = opentide_compile::Owned::new(
        &opentide_schema::vocab::Vocabularies::bundled(),
        &ws.configuration().resolved,
    )
    .map_err(|error| Box::new(Report::error(COMMAND, error.to_string())))?;
    for index in wanted {
        let expected = &findings[index].expected;
        let names = if expected.platform == SPLUNK {
            super::deploy_macros::macros_sent_with_rule(
                &ws,
                &owned,
                cx.env,
                &expected.tenant,
                &expected.uuid,
            )
            .map(|identities| identities.iter().map(macro_name).collect())
        } else {
            super::deploy_definitions::entries_sent_with_rule(
                &ws,
                &owned,
                &expected.tenant,
                &expected.uuid,
            )
        };
        sent.insert(index, names);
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

/// A sentence naming every refused field, except that a field at a path the
/// platform's profile marks `secrets` is counted, never named. A refusal with
/// no field says what its code says, never the engine's own words, which may
/// carry a path.
fn refusal_sentence(finding: &Finding, refused: &[&write_back::NotExpressible]) -> String {
    let platform = finding.expected.platform.as_str();
    let mut named = Vec::new();
    let mut secret = 0_usize;
    for entry in refused {
        match &entry.field {
            Some(field) if opentide_connectors::drift::is_secret_path(platform, field) => {
                secret += 1;
            }
            Some(field) => named.push(format!("`{field}`: {}", entry.reason)),
            None => named.push(
                write_back::CODES
                    .iter()
                    .find(|(code, _)| *code == entry.code)
                    .map_or_else(|| entry.code.to_owned(), |(_, what)| (*what).to_owned()),
            ),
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
pub fn apply_write_back(
    staged: &mut Staged,
    fixes: &mut [Fix],
    fs: &dyn opentide_workspace::WriteFs,
) {
    let Some(pending) = staged.pending.take() else {
        return;
    };
    let result = write_back::apply(&pending.write_back, fs, &pending.proof);
    match result {
        Ok(_) => {
            for (index, position) in pending.fixes.iter().enumerate() {
                let fix = &mut fixes[*position];
                // `settle` left a fix `planned` exactly when the engine
                // resolves it whole: the outcome alone says what was written.
                if pending.write_back.outcome(index) == Outcome::Resolved {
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
                    // `files` lists what was written: nothing, or what could
                    // not be put back, which holds the new text.
                    let kept: &[PathBuf] = match &error {
                        ApplyError::Io { not_restored, .. } => not_restored,
                        _ => &[],
                    };
                    fix.files = still_written(std::mem::take(&mut fix.files), kept);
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

/// The files of *files* that hold the new text after a failed write: those
/// that could not be put back (`ApplyError::Io`'s `not_restored`), by their
/// path in the workspace.
fn still_written(files: Vec<WrittenFile>, not_restored: &[PathBuf]) -> Vec<WrittenFile> {
    files
        .into_iter()
        .filter(|file| {
            not_restored.iter().any(|path| {
                let path = path.to_string_lossy().replace('\\', "/");
                path == file.path || path.ends_with(&format!("/{}", file.path))
            })
        })
        .collect()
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
            // A delete sends nothing besides its own object.
            if fixes[position].action == Action::Delete {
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

/// Why the deploy of the rule *expected* must not start because `--kind`
/// left out of the comparison an object kind the deploy also writes: a
/// Splunk rule's search macros, a Sysdig rule's policy memberships or its
/// Falco entries. Refused, not guessed at.
fn left_out(
    expected: &Expected,
    sends_any: bool,
    compared: &dyn Fn(&str) -> bool,
) -> Option<(&'static str, String)> {
    // A Splunk rule's macros, with `--kind` leaving them out of the
    // comparison: refused, not guessed at.
    let splunk = expected.platform == SPLUNK;
    if splunk && sends_any && !compared(splunk_kinds::SEARCH_MACRO) {
        return Some((
            "not_compared",
            "the deploy would write the search macros the rule's query calls, which `--kind` \
             left out of the comparison"
                .to_owned(),
        ));
    }
    // A Sysdig rule's memberships, with `--kind` leaving them out of the
    // comparison: refused unless the rule joins no policy.
    if !splunk
        && expected
            .policies
            .as_ref()
            .is_none_or(|policies| !policies.is_empty())
        && !compared(sysdig_kinds::POLICY_MEMBERSHIP)
    {
        return Some((
            "not_compared",
            "the deploy would reconcile the rule's policy memberships, which `--kind` left out \
             of the comparison"
                .to_owned(),
        ));
    }
    // Entries the file holds that the deploy sends, with `--kind` leaving
    // Falco definitions out of the comparison: refused, not guessed at.
    if !splunk && sends_any && !compared(sysdig_kinds::FALCO_DEFINITION) {
        return Some((
            "not_compared",
            "the deploy would send the Falco entries the rule names, which `--kind` left out of \
             the comparison"
                .to_owned(),
        ));
    }
    None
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
        if theirs.platform != expected.platform || theirs.tenant != expected.tenant {
            return false;
        }
        match theirs.kind {
            splunk_kinds::SEARCH_MACRO => names.as_ref().is_none_or(|names| {
                theirs
                    .key
                    .as_ref()
                    .and_then(splunk_kinds::identity_of)
                    .is_some_and(|identity| names.contains(&macro_name(&identity)))
            }),
            sysdig_kinds::FALCO_DEFINITION => names.as_ref().is_none_or(|names| {
                theirs
                    .key
                    .as_ref()
                    .and_then(|key| key.get("name"))
                    .and_then(Json::as_str)
                    .is_some_and(|name| names.contains(name))
            }),
            // The rule's memberships are reconciled with it, and the names of
            // the policies it joins are set (a rule that names none is one
            // the tenant chose the policies of: any may be).
            sysdig_kinds::POLICY_MEMBERSHIP | drift::RULE => {
                !theirs.uuid.is_empty() && theirs.uuid == expected.uuid
            }
            sysdig_kinds::POLICY_NAME => {
                let id = theirs
                    .key
                    .as_ref()
                    .and_then(|key| key.get("policy_id"))
                    .and_then(Json::as_str)
                    .and_then(|id| id.parse::<i64>().ok());
                match (&expected.policies, id) {
                    (Some(policies), Some(id)) => policies.contains(&id),
                    _ => true,
                }
            }
            _ => false,
        }
    };
    let sends_any = names.as_ref().is_none_or(|names| !names.is_empty());
    if let Some(refusal) = left_out(expected, sends_any, &compared) {
        return Some(refusal);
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
    use crate::env::Env;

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
                key: match kind {
                    sysdig_kinds::FALCO_DEFINITION => Some(Json::object([
                        ("kind", Json::str("list")),
                        ("name", Json::str("ci")),
                        ("append", Json::Bool(false)),
                    ])),
                    sysdig_kinds::POLICY_NAME => {
                        Some(Json::object([("policy_id", Json::str("7"))]))
                    }
                    splunk_kinds::SEARCH_MACRO => Some(splunk_kinds::macro_key(&Identity::new(
                        "search", "outer", 1,
                    ))),
                    _ => None,
                },
                // A rule that joins no policy, unless a test says otherwise.
                policies: (kind == drift::RULE).then(Vec::new),
            },
            remote_id: None,
            state,
            differences: Vec::new(),
            reason: None,
            info: Vec::new(),
            inflight: None,
            held: None,
            compiled_exclusions: false,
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

    /// A Splunk rule that drifted on `prod`, and a search macro of that
    /// tenant in *state*.
    fn splunk_rule_and_macro(state: &'static str) -> Vec<Finding> {
        vec![
            finding(drift::RULE, "splunk", "prod", RULE_A, "drifted"),
            finding(splunk_kinds::SEARCH_MACRO, "splunk", "prod", "", state),
        ]
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "one workspace, then each case of the refusal in turn"
    )]
    fn a_splunk_rule_deploy_waits_for_the_macros_its_own_plan_writes() {
        let outer = macro_name(&Identity::new("search", "outer", 1));
        assert_eq!(outer, "search/outer/1");
        // The macro the rule calls is drifted and the run leaves it
        // unresolved: the rule's deploy does not start.
        for result in [
            Resolved::NoDirection,
            Resolved::Excluded,
            Resolved::NotExpressible,
        ] {
            let findings = splunk_rule_and_macro("drifted");
            let mut fixes = vec![
                fix(0, Action::Deploy, Resolved::Planned),
                fix(1, Action::Report, result),
            ];
            run(
                &Args::default(),
                &findings,
                &mut fixes,
                &sent(Some(&[&outer])),
            );
            assert_eq!(
                results(&fixes)[0],
                (Resolved::NotAttempted, Some("definition_unresolved")),
                "{result:?}"
            );
            assert!(
                fixes[0]
                    .reason
                    .as_deref()
                    .unwrap()
                    .contains("splunk_search_macro")
            );
        }
        // Another macro (another app, name or arity) is not sent with it.
        for other in ["search/outer/2", "soc/outer/1", "search/inner/1"] {
            let findings = splunk_rule_and_macro("drifted");
            let mut fixes = vec![
                fix(0, Action::Deploy, Resolved::Planned),
                fix(1, Action::Report, Resolved::NoDirection),
            ];
            run(
                &Args::default(),
                &findings,
                &mut fixes,
                &sent(Some(&[other])),
            );
            assert_eq!(fixes[0].result, Resolved::Planned, "{other}");
        }
        // Settled: in sync, deployed by this run, written back whole.
        for (state, settled) in [
            ("in_sync", None),
            ("drifted", Some(fix(1, Action::Deploy, Resolved::Planned))),
            (
                "drifted",
                Some(fix(1, Action::WriteBack, Resolved::Planned)),
            ),
        ] {
            let findings = splunk_rule_and_macro(state);
            let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
            fixes.extend(settled);
            run(
                &Args::default(),
                &findings,
                &mut fixes,
                &sent(Some(&[&outer])),
            );
            assert_eq!(fixes[0].result, Resolved::Planned, "{state}");
        }
        // A macro that could not be compared is not guessed at.
        let findings = splunk_rule_and_macro("unreadable");
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        run(
            &Args::default(),
            &findings,
            &mut fixes,
            &sent(Some(&[&outer])),
        );
        assert_eq!(
            results(&fixes)[0],
            (Resolved::NotAttempted, Some("not_compared"))
        );
        // A Splunk rule joins no Sysdig policy and sends no Falco entry:
        // `--kind rule` leaves out only what it sends, its macros.
        let findings = vec![finding(drift::RULE, "splunk", "prod", RULE_A, "drifted")];
        let mut with_policies = findings.clone();
        with_policies[0].expected.policies = None;
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        run(
            &kinds(&["rule"]),
            &with_policies,
            &mut fixes,
            &sent(Some(&[])),
        );
        assert_eq!(fixes[0].result, Resolved::Planned);
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        run(
            &kinds(&["rule"]),
            &findings,
            &mut fixes,
            &sent(Some(&[&outer])),
        );
        assert_eq!(
            results(&fixes)[0],
            (Resolved::NotAttempted, Some("not_compared"))
        );
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        run(
            &kinds(&["rule", "splunk_search_macro"]),
            &findings,
            &mut fixes,
            &sent(Some(&[&outer])),
        );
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

    #[test]
    fn a_rule_deploy_waits_for_the_memberships_and_the_policy_names_it_reconciles() {
        let mut findings = vec![
            finding(drift::RULE, "sysdig", "eu3", RULE_A, "drifted"),
            finding(
                sysdig_kinds::POLICY_MEMBERSHIP,
                "sysdig",
                "eu3",
                RULE_A,
                "drifted",
            ),
            finding(sysdig_kinds::POLICY_NAME, "sysdig", "eu3", "", "drifted"),
        ];
        findings[0].expected.policies = Some(vec![7]);
        // A fix that is planned is a deploy; one left alone is a report.
        let action_of = |result: Resolved| {
            if result == Resolved::Planned {
                Action::Deploy
            } else {
                Action::Report
            }
        };
        let unresolved = |findings: &[Finding], membership: Resolved, name: Resolved| {
            let mut fixes = vec![
                fix(0, Action::Deploy, Resolved::Planned),
                fix(1, action_of(membership), membership),
                fix(2, action_of(name), name),
            ];
            run(&Args::default(), findings, &mut fixes, &sent(Some(&[])));
            fixes[0].result
        };
        // Its membership, deployed with it, settles itself; one the run leaves
        // alone, or the name of a policy it joins, holds the deploy back.
        assert_eq!(
            unresolved(&findings, Resolved::NoDirection, Resolved::Planned),
            Resolved::NotAttempted
        );
        assert_eq!(
            unresolved(&findings, Resolved::Planned, Resolved::NoDirection),
            Resolved::NotAttempted
        );
        assert_eq!(
            unresolved(&findings, Resolved::Planned, Resolved::Planned),
            Resolved::Planned
        );
        // The name of a policy it does not join is not sent.
        findings[2].expected.key = Some(Json::object([("policy_id", Json::str("9"))]));
        assert_eq!(
            unresolved(&findings, Resolved::Planned, Resolved::NoDirection),
            Resolved::Planned
        );
        // A rule that names no policies is one the tenant chose them for: any
        // policy's name may be sent.
        findings[0].expected.policies = None;
        assert_eq!(
            unresolved(&findings, Resolved::Planned, Resolved::NoDirection),
            Resolved::NotAttempted
        );
        // `--kind rule` leaves the memberships out: refused, unless the rule
        // joins no policy.
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        run(
            &kinds(&["rule", sysdig_kinds::FALCO_DEFINITION]),
            &findings,
            &mut fixes,
            &sent(Some(&[])),
        );
        assert_eq!(
            results(&fixes)[0],
            (Resolved::NotAttempted, Some("not_compared"))
        );
        findings[0].expected.policies = Some(Vec::new());
        findings.truncate(1);
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        run(
            &kinds(&["rule", sysdig_kinds::FALCO_DEFINITION]),
            &findings,
            &mut fixes,
            &sent(Some(&[])),
        );
        assert_eq!(fixes[0].result, Resolved::Planned);
    }

    #[test]
    fn a_delete_sends_nothing_besides_its_own_object_so_other_drift_never_holds_it_back() {
        let findings = rule_and_definition("drifted");
        let mut fixes = vec![
            fix(0, Action::Delete, Resolved::Planned),
            fix(1, Action::Report, Resolved::NoDirection),
        ];
        run(
            &Args::default(),
            &findings,
            &mut fixes,
            &sent(Some(&["ci"])),
        );
        assert_eq!(fixes[0].result, Resolved::Planned);
        // A deploy of the same rule is held back by it.
        fixes[0].action = Action::Deploy;
        run(
            &Args::default(),
            &findings,
            &mut fixes,
            &sent(Some(&["ci"])),
        );
        assert_eq!(fixes[0].result, Resolved::NotAttempted);
    }

    /// A verdict that failed with *diagnostics*.
    fn failed_with(diagnostics: Vec<opentide_workspace::Diagnostic>) -> Verdict {
        Verdict {
            valid: false,
            diagnostics,
            broke: vec![0],
            error: None,
            baseline_failed: false,
            proof: None,
            blame_note: None,
        }
    }

    /// The codes a refused write-back names for a finding are those of the
    /// diagnostics about its object or one of the files it writes, each once
    /// and in order; another object's, another file's and a diagnostic about
    /// no object are left out.
    #[test]
    fn the_codes_of_a_refused_write_back_are_those_of_its_object_and_files() {
        use opentide_workspace::Diagnostic;
        let files = [WrittenFile {
            path: "objects/rules/a.yaml".to_owned(),
            paths: vec!["name".to_owned()],
        }];
        let verdict = failed_with(vec![
            Diagnostic::error("other_object", "m").object("other", "rule"),
            Diagnostic::error("by_object", "m").object(RULE_A, "rule"),
            Diagnostic::error("other_file", "m").file("/ws/objects/rules/b.yaml"),
            Diagnostic::error("no_object", "m"),
            Diagnostic::error("by_file", "m").file("/ws/objects/rules/a.yaml"),
            Diagnostic::error("by_object", "m")
                .object(RULE_A, "rule")
                .file("/ws/objects/rules/a.yaml"),
        ]);
        let rule = finding(drift::RULE, "sysdig", "eu3", RULE_A, "drifted");
        assert_eq!(
            diagnostic_codes(&verdict, &rule, &files),
            ["by_object", "by_file"]
        );
        // A finding of no object (a Falco entry) is never matched by the empty
        // object of a diagnostic about none: only by its files (the last
        // diagnostic names one, whatever its object).
        let entry = finding(
            sysdig_kinds::FALCO_DEFINITION,
            "sysdig",
            "eu3",
            "",
            "drifted",
        );
        assert_eq!(
            diagnostic_codes(&verdict, &entry, &files),
            ["by_file", "by_object"]
        );
        assert!(diagnostic_codes(&verdict, &entry, &[]).is_empty());
    }

    /// Another rule of the same tenant, and its memberships, are no object a
    /// rule's deploy sends: their drift does not hold it back.
    #[test]
    fn another_rules_drift_on_the_tenant_does_not_hold_a_rule_deploy_back() {
        const RULE_B: &str = "00000000-0000-4000-8000-00000000000b";
        for kind in [drift::RULE, sysdig_kinds::POLICY_MEMBERSHIP] {
            let findings = vec![
                finding(drift::RULE, "sysdig", "eu3", RULE_A, "drifted"),
                finding(kind, "sysdig", "eu3", RULE_B, "unreadable"),
            ];
            let mut fixes = vec![
                fix(0, Action::Deploy, Resolved::Planned),
                fix(1, Action::Report, Resolved::NoDirection),
            ];
            run(&Args::default(), &findings, &mut fixes, &sent(Some(&[])));
            assert_eq!(fixes[0].result, Resolved::Planned, "{kind}");
        }
        // The rule's own membership is: unread, it holds the deploy back.
        let findings = vec![
            finding(drift::RULE, "sysdig", "eu3", RULE_A, "drifted"),
            finding(
                sysdig_kinds::POLICY_MEMBERSHIP,
                "sysdig",
                "eu3",
                RULE_A,
                "unreadable",
            ),
        ];
        let mut fixes = vec![fix(0, Action::Deploy, Resolved::Planned)];
        run(&Args::default(), &findings, &mut fixes, &sent(Some(&[])));
        assert_eq!(
            results(&fixes)[0],
            (Resolved::NotAttempted, Some("not_compared"))
        );
    }

    #[test]
    fn after_a_failed_write_the_files_that_could_not_be_put_back_stay_listed() {
        let file = |path: &str| WrittenFile {
            path: path.to_owned(),
            paths: vec!["a".to_owned()],
        };
        let files = vec![file("objects/rules/a.yaml"), file("objects/rules/b.yaml")];
        let kept = still_written(files.clone(), &[PathBuf::from("/ws/objects/rules/b.yaml")]);
        assert_eq!(kept, vec![file("objects/rules/b.yaml")]);
        // Everything was put back: nothing was written. A file whose name only
        // ends the same is not the file.
        assert!(still_written(files.clone(), &[]).is_empty());
        assert!(still_written(files, &[PathBuf::from("/ws/xobjects/rules/a.yaml")]).is_empty());
    }

    /// The workspace's root, an empty directory: nothing in it reads.
    fn empty_workspace() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join(".opentide")).unwrap();
        dir
    }

    /// Each finding is settled by its own entry of the plan's `reported`, not
    /// by the first of another finding's.
    #[test]
    fn a_reported_finding_takes_the_code_and_reason_of_its_own_entry() {
        let dir = empty_workspace();
        let root = dir.path().to_string_lossy().into_owned();
        let (_, options) = placement(
            Some(&root),
            &Env::from_pairs(Vec::<(String, String)>::new()),
            dir.path(),
        );
        let ws = super::super::open(options).unwrap();
        let engine = |state| write_back::Finding {
            kind: WbKind::Rule,
            platform: "sysdig".to_owned(),
            tenant: "eu3".to_owned(),
            uuid: Some(RULE_A.to_owned()),
            key: Json::Null,
            state,
            held: Json::Null,
            paths: Vec::new(),
        };
        let plan = write_back::plan(
            &ws,
            &[engine(WbState::Lingering), engine(WbState::NotDeployed)],
            &write_back::Options {
                date: "2026-12-18".to_owned(),
                delete: false,
            },
        );
        let drifted = finding(drift::RULE, "sysdig", "eu3", RULE_A, "drifted");
        for (index, code) in [(0, "lingering"), (1, "not_deployed")] {
            let mut settled = fix(index, Action::WriteBack, Resolved::Planned);
            settle(&mut settled, &drifted, &plan, index, dir.path());
            assert_eq!(settled.result, Resolved::Reported, "{index}");
            assert_eq!(settled.action, Action::Report, "{index}");
            assert_eq!(settled.reason_code.as_deref(), Some(code), "{index}");
            let wanted = plan
                .reported
                .iter()
                .find(|entry| entry.code == code)
                .map(|entry| entry.reason.clone());
            assert_eq!(settled.reason, wanted, "{index}");
        }
    }

    /// A fix that is not a planned deploy sends nothing to ask about: only a
    /// planned deploy of a Sysdig rule or membership, or of a Splunk rule, has
    /// an entry.
    #[test]
    fn only_a_planned_deploy_of_a_rule_or_membership_asks_the_workspace_what_it_sends() {
        let env = Env::from_pairs(Vec::<(String, String)>::new());
        let never = || false;
        let missing = std::env::temp_dir().join("opentide-no-such-workspace-4060");
        let repo = missing.to_string_lossy().into_owned();
        let cx = Context {
            repo: Some(&repo),
            env: &env,
            cwd: &missing,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::from_second(0).unwrap(),
            lines: super::super::deploy_send::Lines {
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
        let findings = rule_and_definition("drifted");
        let staged = Staged::default();
        // A planned write-back, and a deploy that is not planned (applied,
        // reported): each sends nothing.
        for (action, result) in [
            (Action::WriteBack, Resolved::Planned),
            (Action::Deploy, Resolved::Applied),
            (Action::Deploy, Resolved::Reported),
        ] {
            let fixes = [fix(0, action, result)];
            let sent = sent_with(&cx, &findings, &fixes, &staged).unwrap();
            assert!(sent.0.is_empty(), "{action:?} {result:?}");
        }
        // A planned deploy asks: the workspace holds no such rule, so its
        // plan sends no object besides its own.
        let fixes = [fix(0, Action::Deploy, Resolved::Planned)];
        let sent = sent_with(&cx, &findings, &fixes, &staged).unwrap();
        assert_eq!(
            sent.0.get(&0),
            Some(&Some(std::collections::BTreeSet::new()))
        );
        // A Splunk rule's deploy asks too; a rule of a platform that sends
        // nothing with it does not.
        let findings = [
            finding(drift::RULE, SPLUNK, "prod", RULE_A, "drifted"),
            finding(drift::RULE, "sentinel", "prod", RULE_A, "drifted"),
        ];
        let fixes = [
            fix(0, Action::Deploy, Resolved::Planned),
            fix(1, Action::Deploy, Resolved::Planned),
        ];
        let sent = sent_with(&cx, &findings, &fixes, &staged).unwrap();
        assert_eq!(sent.0.keys().copied().collect::<Vec<_>>(), [0]);
        // Only a Sysdig rule or membership, or a Splunk rule, sends other
        // objects: a planned deploy of another platform's rule, or of a
        // Sysdig object that is neither, asks nothing.
        let others = [
            finding(drift::RULE, "sentinel", "eu", RULE_A, "drifted"),
            finding(
                sysdig_kinds::FALCO_DEFINITION,
                "sysdig",
                "eu3",
                RULE_A,
                "drifted",
            ),
            finding(
                sysdig_kinds::POLICY_NAME,
                "sysdig",
                "eu3",
                RULE_A,
                "drifted",
            ),
            finding(
                splunk_kinds::SEARCH_MACRO,
                "splunk",
                "prod",
                RULE_A,
                "drifted",
            ),
        ];
        let fixes: Vec<Fix> = (0..others.len())
            .map(|index| fix(index, Action::Deploy, Resolved::Planned))
            .collect();
        let sent = sent_with(&cx, &others, &fixes, &staged).unwrap();
        assert!(sent.0.is_empty());
    }

    #[test]
    fn a_refused_write_back_says_what_the_gate_could_not_do_and_why_nothing_is_blamed() {
        let verdict = Verdict {
            error: Some("the copy could not be opened".to_owned()),
            baseline_failed: true,
            blame_note: Some("only the first 32 were tried".to_owned()),
            broke: Vec::new(),
            ..failed_with(Vec::new())
        };
        assert_eq!(
            invalid_message(&verdict, &[], &[], &[]),
            "The write-back would fail `opentide validate`. Nothing was written to the \
             workspace, and no deploy started. the copy could not be opened. The workspace \
             already fails `opentide validate`, so no finding is blamed. only the first 32 \
             were tried"
        );
    }

    #[test]
    fn a_refusal_that_names_no_field_says_what_its_code_says() {
        let rule = finding(drift::RULE, "datadog", "eu", RULE_A, "drifted");
        let refused = |code: &'static str| write_back::NotExpressible {
            finding: 0,
            field: None,
            code,
            reason: "/srv/secret/path".to_owned(),
        };
        let (code, words) = write_back::CODES[0];
        let known = refused(code);
        assert_eq!(
            refusal_sentence(&rule, &[&known]),
            format!("not written back: {words}")
        );
        // A code with no words of its own is shown as it is.
        let unknown = refused("something_new");
        assert_eq!(
            refusal_sentence(&rule, &[&unknown]),
            "not written back: something_new"
        );
    }
}
