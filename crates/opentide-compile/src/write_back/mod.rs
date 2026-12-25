//! Drift's write-back engine, toward the repository (RFC 0024, drift 1.4,
//! *Toward the repository*): what the tenant holds becomes the workspace's
//! text, for the fields that have a reverse mapping, and nothing else.
//!
//! ```text
//! plan(workspace, findings, options) -> WriteBack { files, not_expressible, reported }
//! apply_to_copy(&WriteBack, workspace, validate)  -> Verdict   (validated, or nothing)
//! apply(&WriteBack, fs)                           -> Applied   (compare-and-swap per file)
//! ```
//!
//! * [`reverse`]: the 1:1 fields of a rule, per platform, each the inverse of
//!   the forward mapping that compiles it. A rule's edit is kept only when the
//!   rule, compiled again with the edit, holds what the tenant holds
//!   (the `check` module).
//! * [`yaml`] and [`toml`]: the edits, in place: comments, key order, quoting
//!   and indentation stay, and only the changed values are rewritten.
//! * [`version`]: an object's `metadata.modified` is the day of the fix and
//!   its `metadata.version` rises one step; a configuration file changes no
//!   object.
//! * [`gate`]: the whole write-back is applied to a copy of the workspace and
//!   the validate entry point runs on it; nothing is written when it fails.
//!
//! This module reads files through the workspace's [`FileSystem`] and writes
//! only in [`apply`], through a [`WriteFs`].
//!
//! [`FileSystem`]: opentide_workspace::FileSystem
//! [`WriteFs`]: opentide_workspace::WriteFs

pub mod gate;
pub mod reverse;
pub mod toml;
pub mod version;
pub mod yaml;

mod check;
pub mod splunk;
mod sysdig;

use opentide_schema::platforms::PlatformId;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use opentide_workspace::Workspace;

use crate::Json;

pub use gate::{Applied, ApplyError, GateOptions, Validated, Verdict, apply, apply_to_copy};

/// The workspace as the write-back would leave it: `ws` with the files written
/// over it on an overlay, the one the validate gate reads. What a deploy of
/// the same run would compile from.
///
/// # Errors
///
/// The overlaid workspace does not open.
pub fn overlay(ws: &Workspace, write_back: &WriteBack) -> Result<Workspace, String> {
    gate::overlay_workspace(ws, write_back.files())
}

/// Every code the engine gives a finding it does not write or only reports,
/// with what it says: the `reason_code` of a `drift fix` row.
pub const CODES: &[(&str, &str)] = &[
    ("bad_date", "the date the plan was given does not read"),
    ("bad_key", "the finding's key is not the form its kind has"),
    (
        "baseline_failed",
        "the rule does not compile for the tenant as it stands, so the edit cannot be compared with it",
    ),
    (
        "compiled_from_parts",
        "the platform compiles the field from parts of the block, or assembles it, so it is not a 1:1 field",
    ),
    (
        "config_unreadable",
        "the platform's configuration, or a modifier of it, cannot be read or applied",
    ),
    (
        "two_findings_one_field",
        "findings write one field with different values, so none of them is written",
    ),
    (
        "derived_field",
        "writing the field also changes another compiled field the tenant is not reported to differ in",
    ),
    ("duplicate_entry", "the entry is in the file more than once"),
    (
        "edit_failed",
        "the file cannot be edited in place (an anchor, a mixed line ending, a text it cannot hold)",
    ),
    (
        "enabled_state",
        "whether a rule is enabled follows its status, which choosing is a person's decision",
    ),
    (
        "field_unset",
        "neither the block nor a shared field sets it, and an unset key is not added",
    ),
    (
        "follows_enabled",
        "the tenant disabled the object; whether opentide deploys it is the entry's `enabled`, a person's decision",
    ),
    (
        "forward_normalises",
        "the forward mapping would not send the text as held, so it would not compile back to it",
    ),
    (
        "label_unset",
        "the policy's table has no `name` label, and an unset key is not added",
    ),
    (
        "layered_entry",
        "a configuration layer replaces the file's entries, so editing the file would not change what applies",
    ),
    (
        "lingering",
        "the object lingers: keeping it means choosing a status, a person's decision",
    ),
    (
        "membership_by_type",
        "the policy was chosen by type: the block sets no `policies`",
    ),
    (
        "missing",
        "the object is absent on the tenant and removing its block needs `--delete`",
    ),
    ("no_block", "the rule has no block for the platform"),
    ("no_change", "the repository already holds the value"),
    ("no_entry", "the file has no such entry"),
    (
        "no_field_identified",
        "the comparison found no field that differs",
    ),
    ("no_file", "the file the object lives in is not there"),
    ("no_object", "the repository has no such object"),
    ("no_policy", "the tenant has no such policy table"),
    (
        "no_reverse_mapping",
        "no 1:1 mapping writes this field back to the repository",
    ),
    ("no_tenant", "the tenant is not configured"),
    (
        "not_deployed",
        "never deployed: a create would leave a second copy",
    ),
    ("not_held", "the tenant holds no value at the path"),
    (
        "not_managed",
        "the field is not one opentide manages (a Splunk macro's owner is always `nobody`)",
    ),
    ("not_own_entry", "the held entry belongs to another rule"),
    (
        "not_recorded",
        "deployment state does not record the object, so it is not proved to be opentide's",
    ),
    (
        "outside_schema",
        "the held value is outside what the block's schema takes",
    ),
    (
        "platform_disabled",
        "the platform disabled the rule itself, which must not become `enabled: false`",
    ),
    (
        "policy_required",
        "writing the membership would empty the block's policies",
    ),
    (
        "round_trip",
        "compiling the written text does not give what the tenant holds",
    ),
    (
        "shared_block",
        "the block or its level is read by other tenants or rules, which would change too",
    ),
    (
        "shared_entry",
        "the entry names several tenants and is not split",
    ),
    (
        "shared_field",
        "the platform compiles the field from a rule-level field that other blocks read too",
    ),
    ("unplanned", "no step of the plan took the finding up"),
    (
        "unsettled",
        "an edit it needed was dropped with another finding's",
    ),
    (
        "version_dependent",
        "the held value's meaning depends on the server version, which the read-back does not carry",
    ),
];

/// The kind of object a finding is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    /// A rule.
    Rule,
    /// A Sysdig Falco macro or list.
    SysdigFalcoDefinition,
    /// A rule's membership of a Sysdig policy.
    SysdigPolicyMembership,
    /// A Sysdig policy's name.
    SysdigPolicyName,
    /// A Splunk search macro.
    SplunkSearchMacro,
}

impl Kind {
    /// The kind's name, as a report names it.
    pub fn name(self) -> &'static str {
        match self {
            Self::Rule => "rule",
            Self::SysdigFalcoDefinition => "sysdig_falco_definition",
            Self::SysdigPolicyMembership => "sysdig_policy_membership",
            Self::SysdigPolicyName => "sysdig_policy_name",
            Self::SplunkSearchMacro => "splunk_search_macro",
        }
    }

    /// The kind named `name`.
    pub fn parse(name: &str) -> Option<Self> {
        [
            Self::Rule,
            Self::SysdigFalcoDefinition,
            Self::SysdigPolicyMembership,
            Self::SysdigPolicyName,
            Self::SplunkSearchMacro,
        ]
        .into_iter()
        .find(|kind| kind.name() == name)
    }
}

/// The state of a finding that decides what a write-back does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    /// The tenant holds other values than the repository.
    Drifted,
    /// Expected on the tenant, absent.
    Missing,
    /// Expected absent, still there.
    Lingering,
    /// A tenant-assigned-id platform with no recorded id.
    NotDeployed,
}

/// One finding of the comparison, with what the tenant holds.
#[derive(Clone, Debug)]
pub struct Finding {
    /// The kind of object.
    pub kind: Kind,
    /// The platform.
    pub platform: String,
    /// The tenant.
    pub tenant: String,
    /// A rule's uuid; `None` for another kind.
    pub uuid: Option<String>,
    /// Another kind's key, as a report names it: `{kind, name, append}` of a
    /// Falco definition, `{policy_id}` of a policy's name, `{policy_id}` of a
    /// membership (the rule's uuid is `uuid`), `{app, name, arity}` of a
    /// Splunk search macro.
    pub key: Json,
    /// The state.
    pub state: State,
    /// What the tenant holds, unmasked and uncut: a rule's body as the
    /// read-back compares it; a definition's `{"condition"}` or `{"items"}`;
    /// a membership's `{"holds": bool}` (whether the policy holds the rule);
    /// a policy's `{"name"}`; a Splunk search macro's fields by name
    /// (`definition`, `args` a list, `iseval` a boolean, `sharing`, ...). `Json::Null` when nothing is held.
    pub held: Json,
    /// For a rule, the paths of the fields that differ
    /// (`drift::Difference::path`).
    pub paths: Vec<String>,
}

/// How a plan is made.
#[derive(Clone, Debug)]
pub struct Options {
    /// The day of the fix, `YYYY-MM-DD`: an object's `metadata.modified`
    /// becomes it. Injected, so a test is the same on every day.
    pub date: String,
    /// `--delete`: a `missing` rule that deployment state records loses its
    /// block.
    pub delete: bool,
}

/// What became of one finding ([`WriteBack::outcome`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Every field the finding names is written.
    Resolved,
    /// A field of the finding is not expressible (listed in
    /// [`WriteBack::not_expressible`]); `written` says whether the finding's
    /// other fields are written all the same.
    NotExpressible {
        /// Whether some of the finding's fields are in [`WriteBack::files`].
        written: bool,
    },
    /// The finding's state is only reported ([`WriteBack::reported`]).
    Reported,
}

/// A held value the repository cannot hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotExpressible {
    /// The finding (an index into the findings given to [`plan`]).
    pub finding: usize,
    /// The field, as the finding names it, when it is one field.
    pub field: Option<String>,
    /// The reason's code.
    pub code: &'static str,
    /// The reason, in words.
    pub reason: String,
}

/// A finding a write-back leaves as a report: its state is not one 1.0
/// resolves toward the repository.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reported {
    /// The finding.
    pub finding: usize,
    /// The reason's code.
    pub code: &'static str,
    /// The reason, in words.
    pub reason: String,
}

/// One file's change.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileEdit {
    /// The file, absolute.
    pub path: PathBuf,
    /// The object's uuid, when the file is an object; a configuration file
    /// is no object.
    pub object: Option<String>,
    /// What it changes: the paths written, `configurations.sentinel.query`,
    /// and with them `metadata.modified` and `metadata.version` for an
    /// object.
    pub paths: Vec<String>,
    /// The findings it resolves.
    pub findings: Vec<usize>,
    /// The text read.
    pub before: String,
    /// The text to write.
    pub after: String,
}

/// An edit of one file, for one or more findings.
#[derive(Clone, Debug)]
struct Intent {
    /// Its place among the plan's intents, which [`settle`] drops by.
    id: usize,
    findings: Vec<usize>,
    file: PathBuf,
    op: FileOp,
    /// What the compiled rule must hold once the edit is made.
    /// What the compiled rule must hold, for each tenant a finding of the
    /// edit names.
    checks: Vec<check::Check>,
}

#[derive(Clone, Debug, PartialEq)]
enum FileOp {
    Yaml(yaml::Op),
    Toml(toml::Op),
}

impl FileOp {
    fn path(&self) -> String {
        match self {
            Self::Yaml(op) => yaml::dotted(op.path()),
            Self::Toml(op) => toml::dotted(&op.path),
        }
    }
}

/// What a plan holds: the edits, and what it could not do.
#[derive(Clone, Debug)]
pub struct WriteBack {
    /// The workspace root.
    pub root: PathBuf,
    /// The day of the fix.
    pub date: String,
    /// The files to change, in path order (read through [`WriteBack::files`]).
    files: Vec<FileEdit>,
    /// The values the repository cannot hold. They are never written.
    pub not_expressible: Vec<NotExpressible>,
    /// The findings only reported.
    pub reported: Vec<Reported>,
    intents: Vec<Intent>,
    findings: usize,
    /// The tenant of each finding.
    tenants: Vec<String>,
    /// The intents [`settle`] dropped: no edit of the write-back.
    dropped: BTreeSet<usize>,
}

impl WriteBack {
    /// The files to change, in path order. Read-only: the proof [`apply`]
    /// takes is bound to them.
    pub fn files(&self) -> &[FileEdit] {
        &self.files
    }

    /// Whether nothing is to be written.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// The findings a file edit resolves.
    pub fn resolved(&self) -> BTreeSet<usize> {
        self.files
            .iter()
            .flat_map(|file| file.findings.iter().copied())
            .collect()
    }

    /// The edit of `finding`'s files, for a report's `files`:
    /// `[{"path", "paths"}]`.
    pub fn files_of(&self, finding: usize) -> Vec<&FileEdit> {
        self.files
            .iter()
            .filter(|file| file.findings.contains(&finding))
            .collect()
    }

    /// The edits again, with only the intents that resolve `finding`: what
    /// [`gate`] tries to find the finding that breaks validation.
    fn render_only(&self, ws: &Workspace, finding: usize) -> Rendered {
        // The edits the write-back holds, for this finding alone.
        let skip: BTreeSet<usize> = self
            .intents
            .iter()
            .filter(|intent| {
                !intent.findings.contains(&finding) || self.dropped.contains(&intent.id)
            })
            .map(|intent| intent.id)
            .collect();
        render(ws, &self.intents, &self.date, &skip)
    }

    /// What became of finding `index`: exactly one of the three.
    pub fn outcome(&self, index: usize) -> Outcome {
        let written = self.files.iter().any(|file| file.findings.contains(&index));
        if self
            .not_expressible
            .iter()
            .any(|entry| entry.finding == index)
        {
            Outcome::NotExpressible { written }
        } else if written {
            Outcome::Resolved
        } else {
            Outcome::Reported
        }
    }

    /// The number of findings the plan was made for.
    pub fn findings(&self) -> usize {
        self.findings
    }
}

/// `path`, with each `[]` the index `indexes` gives in turn; `None` for an
/// empty path or too few indexes.
fn bind(path: &[&str], indexes: &[usize]) -> Option<Vec<yaml::Seg>> {
    if path.is_empty() {
        return None;
    }
    let mut next = indexes.iter();
    path.iter()
        .map(|step| match *step {
            "[]" => next.next().map(|index| yaml::Seg::Index(*index)),
            key => Some(yaml::Seg::key(key)),
        })
        .collect()
}

/// Why no alert level reproduces the severity and risk score a tenant holds
/// for a block that sets no `risk`.
fn elastic_pair_reason(severity: Option<&str>, risk: Option<i64>) -> String {
    let derived =
        "the block sets no `risk`, so Kibana's `risk_score` is derived from the alert level";
    match (severity, risk) {
        (Some(severity), Some(risk)) => match reverse::elastic_derived_risk(severity) {
            Some(score) => format!(
                "{derived}: the tenant holds severity `{severity}` with risk_score {risk}, and no alert level derives that pair (`{severity}` derives {score})"
            ),
            None => format!(
                "{derived}: the tenant holds severity `{severity}`, which no alert level derives"
            ),
        },
        _ => format!("{derived}, and the tenant's severity or risk_score cannot be read"),
    }
}

/// The member of `json` at `path`.
fn walk<'a>(json: &'a Json, path: &[yaml::Seg]) -> Option<&'a Json> {
    path.iter().try_fold(json, |at, seg| match seg {
        yaml::Seg::Key(key) => at.get(key),
        yaml::Seg::Index(index) => at.as_array()?.get(*index),
    })
}

fn not_expressible(
    finding: usize,
    field: Option<&str>,
    code: &'static str,
    reason: String,
) -> NotExpressible {
    NotExpressible {
        finding,
        field: field.map(str::to_owned),
        code,
        reason,
    }
}

/// Whether the field at `path` of an object of `kind` on `platform` has a
/// reverse mapping toward the repository: a drift report's `expressible`.
///
/// It judges the field, not the value: a field that maps can still be
/// refused by [`plan`] for what the tenant holds in it (a value outside the
/// block's schema, a rule whose block is gone, an edit that does not compile
/// back to what is held), which `drift fix` reports as `not_expressible`.
#[must_use]
pub fn expressible(kind: Kind, platform: &str, path: &str) -> bool {
    match kind {
        Kind::Rule => {
            reverse::unwritable(platform, path).is_none()
                && reverse::refused(platform, path).is_none()
                && reverse::lookup(platform, path).is_some()
        }
        Kind::SysdigFalcoDefinition => matches!(path, "condition" | "items"),
        Kind::SysdigPolicyMembership => path == "ruleNames",
        Kind::SysdigPolicyName => path == "name",
        // A field with a mapping refuses only for want of a value.
        Kind::SplunkSearchMacro => matches!(splunk::reverse(path, None), Err(("not_held", _))),
    }
}

/// Whether exclusions compile into the field of a `platform` rule at `path`.
#[must_use]
pub fn compiles_exclusions(platform: &str, path: &str) -> bool {
    reverse::lookup(platform, path)
        .is_some_and(|(field, _)| field.parts.iter().any(|part| *part == ["exclusions"]))
}

/// Plans the write-back of `findings` into the workspace `ws`.
///
/// Nothing is written. A finding that has a field the repository cannot hold
/// has it listed in [`WriteBack::not_expressible`], and the rest of the
/// finding is still planned.
pub fn plan(ws: &Workspace, findings: &[Finding], options: &Options) -> WriteBack {
    let mut out = WriteBack {
        root: ws.root().to_path_buf(),
        date: options.date.clone(),
        files: Vec::new(),
        not_expressible: Vec::new(),
        reported: Vec::new(),
        intents: Vec::new(),
        findings: findings.len(),
        tenants: findings
            .iter()
            .map(|finding| finding.tenant.clone())
            .collect(),
        dropped: BTreeSet::new(),
    };
    if !version::is_date(&options.date) {
        for (index, _) in findings.iter().enumerate() {
            out.not_expressible.push(not_expressible(
                index,
                None,
                "bad_date",
                format!("`{}` is not a date, YYYY-MM-DD", options.date),
            ));
        }
        return out;
    }
    let mut planner = Planner {
        ws,
        options,
        out: &mut out,
        memberships: BTreeMap::new(),
    };
    for (index, finding) in findings.iter().enumerate() {
        planner.finding(index, finding);
    }
    planner.finish_memberships(findings);
    dedupe(&mut out);
    shared_tenants(ws, &mut out);
    for (id, intent) in out.intents.iter_mut().enumerate() {
        intent.id = id;
    }
    settle(ws, &mut out);
    account_for_every_finding(&mut out, findings.len());
    out
}

/// A rule's field written into a block that deploys to several tenants
/// changes what the next deploy sends to the others: it is written only when
/// every tenant of the platform has a finding that writes this value.
fn shared_tenants(ws: &Workspace, out: &mut WriteBack) {
    let mut kept = Vec::new();
    for intent in std::mem::take(&mut out.intents) {
        let Some(check) = intent.checks.first() else {
            kept.push(intent);
            continue;
        };
        let tenants = match tenant_names(ws, &check.platform) {
            Ok(tenants) => tenants,
            Err(why) => {
                // Without the configuration, whether the block is shared is
                // not known: nothing is written.
                let path = intent.op.path();
                for finding in &intent.findings {
                    out.not_expressible.push(not_expressible(
                        *finding,
                        Some(&path),
                        "config_unreadable",
                        format!("the tenants of {} cannot be read: {why}", check.platform),
                    ));
                }
                continue;
            }
        };
        let covered: BTreeSet<&str> = intent
            .findings
            .iter()
            .filter_map(|finding| out.tenants.get(*finding).map(String::as_str))
            .collect();
        if tenants.len() <= 1
            || tenants
                .iter()
                .all(|tenant| covered.contains(tenant.as_str()))
        {
            kept.push(intent);
            continue;
        }
        let path = intent.op.path();
        for finding in &intent.findings {
            out.not_expressible.push(not_expressible(
                *finding,
                Some(&path),
                "shared_block",
                format!(
                    "the block deploys to {} tenants of {}, and the next deploy would send this value to the others; only a value every tenant holds is written",
                    tenants.len(),
                    check.platform
                ),
            ));
        }
    }
    out.intents = kept;
}

/// Every finding ends in one of the three outcomes: one that no step took up
/// is listed as not expressible rather than left out.
fn account_for_every_finding(out: &mut WriteBack, count: usize) {
    for index in 0..count {
        let known = out.files.iter().any(|file| file.findings.contains(&index))
            || out
                .not_expressible
                .iter()
                .any(|entry| entry.finding == index)
            || out.reported.iter().any(|entry| entry.finding == index);
        if !known {
            out.not_expressible.push(not_expressible(
                index,
                None,
                "unplanned",
                "no edit was planned for the finding".to_owned(),
            ));
        }
    }
}

/// Two findings that write one path: the same value is one edit for both.
/// Another value is nobody's to write: every finding that writes the path is
/// not expressible (`shared_block` when they are different tenants' values of
/// one block, `two_findings_one_field` otherwise), whatever their order, and
/// each still writes its other fields.
fn dedupe(out: &mut WriteBack) {
    let mut kept: Vec<Intent> = Vec::new();
    let mut contested: Vec<(PathBuf, String, Vec<usize>)> = Vec::new();
    for intent in std::mem::take(&mut out.intents) {
        let path = intent.op.path();
        let same = kept
            .iter_mut()
            .find(|held| held.file == intent.file && held.op.path() == path);
        match same {
            None => kept.push(intent),
            Some(held) if held.op == intent.op => {
                held.checks.extend(intent.checks);
                for finding in intent.findings {
                    if !held.findings.contains(&finding) {
                        held.findings.push(finding);
                    }
                }
            }
            Some(held) => {
                let file = held.file.clone();
                let mut findings = intent.findings;
                findings.extend(held.findings.iter().copied());
                match contested
                    .iter_mut()
                    .find(|(f, p, _)| *f == file && *p == path)
                {
                    Some((_, _, all)) => all.extend(findings),
                    None => contested.push((file, path, findings)),
                }
            }
        }
    }
    let mut refused: BTreeMap<usize, Vec<(String, &str, &str)>> = BTreeMap::new();
    for (file, path, mut findings) in contested {
        // Whatever merged into the held edit before the disagreement was seen
        // is contested too.
        for held in kept
            .iter()
            .filter(|held| held.file == file && held.op.path() == path)
        {
            findings.extend(held.findings.iter().copied());
        }
        kept.retain(|held| !(held.file == file && held.op.path() == path));
        findings.sort_unstable();
        findings.dedup();
        let tenants: BTreeSet<&str> = findings
            .iter()
            .filter_map(|finding| out.tenants.get(*finding).map(String::as_str))
            .collect();
        let (code, why) = if tenants.len() == findings.len() && findings.len() > 1 {
            (
                "shared_block",
                "the block is read by several tenants that hold different values here, and a deploy would send the written one to the others; only a value every tenant holds is written",
            )
        } else {
            (
                "two_findings_one_field",
                "findings write this field with different values, so none of them is written",
            )
        };
        for finding in findings {
            refused
                .entry(finding)
                .or_default()
                .push((path.clone(), code, why));
        }
    }
    // One entry per finding, whose reason names every contested field.
    for (finding, groups) in refused {
        let (first, code, _) = &groups[0];
        let reason = groups
            .iter()
            .map(|(path, _, why)| format!("`{path}`: {why}"))
            .collect::<Vec<_>>()
            .join("; ");
        out.not_expressible
            .push(not_expressible(finding, Some(first), code, reason));
    }
    out.intents = kept;
}

/// Renders the edits, drops the ones that cannot be made or that do not
/// compile to what the tenant holds, and renders again. One field's failure
/// drops that field's edit only: the finding's other fields are still planned.
fn settle(ws: &Workspace, out: &mut WriteBack) {
    let mut skip: BTreeSet<usize> = BTreeSet::new();
    for _ in 0..4 {
        let rendered = render(ws, &out.intents, &out.date, &skip);
        let mut failed = rendered.failed;
        if failed.is_empty() {
            failed = check::round_trips(ws, &rendered.files, &out.intents, &skip, &out.date);
        }
        if failed.is_empty() {
            out.files = rendered.files;
            out.dropped = skip;
            return;
        }
        for (id, field, code, reason) in failed {
            skip.insert(id);
            let findings = out.intents.get(id).map(|intent| intent.findings.clone());
            for finding in findings.unwrap_or_default() {
                out.not_expressible.push(not_expressible(
                    finding,
                    field.as_deref(),
                    code,
                    reason.clone(),
                ));
            }
        }
    }
    // Four rounds did not settle: nothing is written, and each finding that
    // still had an edit says so.
    out.files = Vec::new();
    out.dropped = out.intents.iter().map(|intent| intent.id).collect();
    for intent in &out.intents {
        if skip.contains(&intent.id) {
            continue;
        }
        let path = intent.op.path();
        for finding in &intent.findings {
            out.not_expressible.push(not_expressible(
                *finding,
                Some(&path),
                "unsettled",
                "the edits did not settle: nothing was written".to_owned(),
            ));
        }
    }
}

/// The edits made, and the ones that could not be.
pub(crate) struct Rendered {
    pub(crate) files: Vec<FileEdit>,
    /// `(intent, field, code, reason)`.
    pub(crate) failed: Vec<(usize, Option<String>, &'static str, String)>,
}

/// Applies the intents not in `skip` (by [`Intent::id`]), file by file.
fn render(ws: &Workspace, intents: &[Intent], date: &str, skip: &BTreeSet<usize>) -> Rendered {
    let mut by_file: BTreeMap<&Path, Vec<&Intent>> = BTreeMap::new();
    for intent in intents {
        if skip.contains(&intent.id) {
            continue;
        }
        by_file.entry(&intent.file).or_default().push(intent);
    }
    let mut rendered = Rendered {
        files: Vec::new(),
        failed: Vec::new(),
    };
    for (file, intents) in by_file {
        let before = match read_text(ws, file) {
            Ok(text) => text,
            Err(why) => {
                fail_all(&mut rendered, &intents, "unreadable", why);
                continue;
            }
        };
        let object = object_of(ws, file);
        let Ok(after) = edit_file(&before, &intents, object.as_deref(), date) else {
            blame_ops(&mut rendered, &before, &intents, object.as_deref(), date);
            continue;
        };
        let mut paths: Vec<String> = intents.iter().map(|intent| intent.op.path()).collect();
        if object.is_some() {
            paths.push("metadata.modified".to_owned());
            paths.push("metadata.version".to_owned());
        }
        let mut findings: Vec<usize> = intents
            .iter()
            .flat_map(|intent| intent.findings.iter().copied())
            .collect();
        findings.sort_unstable();
        findings.dedup();
        // An edit that leaves the file as it is (the file already holds what
        // the tenant holds) is not a resolution; for an object, the version
        // bump alone is no edit either.
        let unchanged: Vec<&Intent> = intents
            .iter()
            .filter(|intent| {
                edit_file(&before, &[*intent], None, date).as_deref() == Ok(before.as_str())
            })
            .copied()
            .collect();
        if !unchanged.is_empty() {
            fail_all(
                &mut rendered,
                &unchanged,
                "no_change",
                "the file already holds what the tenant holds".to_owned(),
            );
            continue;
        }
        {
            rendered.files.push(FileEdit {
                path: file.to_path_buf(),
                object,
                paths,
                findings,
                before,
                after,
            });
        }
    }
    rendered
}

/// The edits of a file failed together: the ones that fail alone are named,
/// and when none does, they clash.
fn blame_ops(
    rendered: &mut Rendered,
    before: &str,
    intents: &[&Intent],
    object: Option<&str>,
    date: &str,
) {
    let mut bad = false;
    for intent in intents {
        if let Err(error) = edit_file(before, &[intent], object, date) {
            bad = true;
            fail_all(rendered, &[intent], "edit_failed", error);
        }
    }
    if !bad {
        fail_all(
            rendered,
            intents,
            "edit_failed",
            "the edits of the file touch the same text".to_owned(),
        );
    }
}

fn fail_all(rendered: &mut Rendered, intents: &[&Intent], code: &'static str, reason: String) {
    for intent in intents {
        rendered
            .failed
            .push((intent.id, Some(intent.op.path()), code, reason.clone()));
    }
}

fn read_text(ws: &Workspace, path: &Path) -> Result<String, String> {
    let bytes = ws
        .fs()
        .read(path)
        .map_err(|error| format!("{} cannot be read: {error}", path.display()))?;
    let text = String::from_utf8(bytes).map_err(|_| format!("{} is not UTF-8", path.display()))?;
    if text.starts_with('\u{feff}') {
        return Err(format!("{} starts with a byte order mark", path.display()));
    }
    Ok(text)
}

/// The uuid of the object `file` holds, when it is an object of the index.
fn object_of(ws: &Workspace, file: &Path) -> Option<String> {
    ws.index()
        .family("rule")
        .find(|object| object.path == file)
        .map(|object| object.uuid.clone())
}

/// One file's new text: the ops of `intents` and, for an object, the bump.
fn edit_file(
    before: &str,
    intents: &[&Intent],
    object: Option<&str>,
    date: &str,
) -> Result<String, String> {
    let yaml_ops: Vec<yaml::Op> = intents
        .iter()
        .filter_map(|intent| match &intent.op {
            FileOp::Yaml(op) => Some(op.clone()),
            FileOp::Toml(_) => None,
        })
        .collect();
    let toml_ops: Vec<toml::Op> = intents
        .iter()
        .filter_map(|intent| match &intent.op {
            FileOp::Toml(op) => Some(op.clone()),
            FileOp::Yaml(_) => None,
        })
        .collect();
    match (yaml_ops.is_empty(), toml_ops.is_empty()) {
        (true, true) => Ok(before.to_owned()),
        (false, true) => {
            let mut ops = yaml_ops;
            if object.is_some() {
                ops.extend(bump(before, date)?);
            }
            yaml::apply(before, &ops).map_err(|error| error.to_string())
        }
        (true, false) => toml::apply(before, &toml_ops).map_err(|error| error.to_string()),
        (false, false) => Err("a file is both YAML and TOML".to_owned()),
    }
}

/// The ops that make a write-back an edit of the object: `metadata.modified`
/// is `date`, `metadata.version` one step on.
fn bump(source: &str, date: &str) -> Result<Vec<yaml::Op>, String> {
    use opentide_schema::tree::Value as Tree;
    let document = opentide_schema::node::load(source).map_err(|error| error.to_string())?;
    let metadata = document
        .root_node()
        .and_then(|root| root.get("metadata"))
        .ok_or_else(|| "the object has no `metadata`".to_owned())?;
    let path = |key: &str| vec![yaml::Seg::key("metadata"), yaml::Seg::key(key)];
    let modified = metadata
        .get("modified")
        .ok_or_else(|| "the object has no `metadata.modified`".to_owned())?;
    if !matches!(modified.value(), Tree::Str(_)) {
        return Err("`metadata.modified` is not a date".to_owned());
    }
    let version = metadata
        .get("version")
        .ok_or_else(|| "the object has no `metadata.version`".to_owned())?;
    let next = match version.value() {
        Tree::Int(number) => yaml::Value::Int(
            version::next_int(number).ok_or_else(|| "`metadata.version` cannot rise".to_owned())?,
        ),
        Tree::Str(text) => yaml::Value::Scalar(version::next_semver(text).ok_or_else(|| {
            format!("`metadata.version` ({text}) is neither an integer nor a semantic version")
        })?),
        _ => {
            return Err(
                "`metadata.version` is neither an integer nor a semantic version".to_owned(),
            );
        }
    };
    Ok(vec![
        yaml::Op::Set {
            path: path("modified"),
            value: yaml::Value::Scalar(date.to_owned()),
        },
        yaml::Op::Set {
            path: path("version"),
            value: next,
        },
    ])
}

/// What the planner collects of memberships before it writes them.
#[derive(Default)]
struct Membership {
    file: PathBuf,
    current: Vec<i64>,
    wanted: Vec<i64>,
    findings: Vec<usize>,
}

struct Planner<'a> {
    ws: &'a Workspace,
    options: &'a Options,
    out: &'a mut WriteBack,
    memberships: BTreeMap<(String, String, String), Membership>,
}

impl Planner<'_> {
    fn refuse(
        &mut self,
        finding: usize,
        field: Option<&str>,
        code: &'static str,
        reason: impl Into<String>,
    ) {
        self.out
            .not_expressible
            .push(not_expressible(finding, field, code, reason.into()));
    }

    fn report(&mut self, finding: usize, code: &'static str, reason: impl Into<String>) {
        self.out.reported.push(Reported {
            finding,
            code,
            reason: reason.into(),
        });
    }

    fn finding(&mut self, index: usize, finding: &Finding) {
        match finding.kind {
            Kind::Rule => self.rule(index, finding),
            Kind::SysdigFalcoDefinition => sysdig::definition(self, index, finding),
            Kind::SysdigPolicyMembership => sysdig::membership(self, index, finding),
            Kind::SysdigPolicyName => sysdig::policy_name(self, index, finding),
            Kind::SplunkSearchMacro => splunk::search_macro(self, index, finding),
        }
    }

    fn finish_memberships(&mut self, _findings: &[Finding]) {
        sysdig::finish_memberships(self);
    }

    /// The block `configurations.<platform>` of a rule, as data.
    fn rule_data(&self, uuid: &str) -> Option<(PathBuf, Json)> {
        let object = self.ws.index().get("rule", uuid)?;
        let data = Json::from_node(object.root()?);
        Some((object.path.clone(), data))
    }

    fn rule(&mut self, index: usize, finding: &Finding) {
        let Some(uuid) = finding.uuid.as_deref() else {
            return self.refuse(index, None, "no_object", "the finding names no rule");
        };
        match finding.state {
            State::Drifted => {}
            State::Missing => return self.missing(index, finding, uuid),
            State::Lingering => {
                return self.report(
                    index,
                    "lingering",
                    "keeping a rule the repository asked to remove means choosing a status, which is a person's decision",
                );
            }
            State::NotDeployed => {
                return self.report(
                    index,
                    "not_deployed",
                    "the cause may be lost deployment state, and a create would leave a second copy on the tenant",
                );
            }
        }
        let Some((file, data)) = self.rule_data(uuid) else {
            return self.refuse(
                index,
                None,
                "no_object",
                format!("the workspace has no rule {uuid}"),
            );
        };
        let platform = finding.platform.as_str();
        let block = data.get("configurations").and_then(|c| c.get(platform));
        if finding.paths.is_empty() {
            return self.refuse(
                index,
                None,
                "no_field_identified",
                "the comparison found the rule drifted and names no field",
            );
        }
        let level_paths = match PlatformId::parse(platform) {
            Some(PlatformId::Elastic) => self.elastic_level(index, finding, (&file, &data, block)),
            Some(PlatformId::Harfanglab) => {
                self.harfanglab_response(index, finding, (&file, &data, block))
            }
            _ => Vec::new(),
        };
        for path in finding
            .paths
            .iter()
            .filter(|path| !level_paths.contains(path))
        {
            self.rule_field(index, finding, (&file, &data, block), path);
        }
    }

    /// HarfangLab's `global_state` and the agent flags that follow it: one edit of the block's
    /// `action` writes all three, so a flag that differs with `global_state` is checked against
    /// what the action compiles to, and is never written on its own. Returns the paths it handled
    /// (written or refused); with no `global_state` among the differences it handles none, and a
    /// flag that differs alone is refused as derived (`reverse::REFUSED`).
    fn harfanglab_response(
        &mut self,
        index: usize,
        finding: &Finding,
        context: (&Path, &Json, Option<&Json>),
    ) -> Vec<String> {
        let differs = |name: &str| finding.paths.iter().any(|path| path == name);
        if !differs("global_state") {
            return Vec::new();
        }
        let flags: Vec<(&str, &'static [&'static str])> = reverse::HARFANGLAB_FLAGS
            .iter()
            .filter(|(name, _)| differs(name))
            .copied()
            .collect();
        let mut handled = vec!["global_state".to_owned()];
        handled.extend(flags.iter().map(|(name, _)| (*name).to_owned()));
        let mut intent = match Self::field_intent(index, finding, context, "global_state") {
            Ok(intent) => intent,
            Err((code, reason)) => {
                for name in &handled {
                    self.refuse(index, Some(name), code, reason.clone());
                }
                return handled;
            }
        };
        for (name, compiled) in flags {
            let Some(held) = finding.held.get(name) else {
                let reason = format!("the tenant holds no `{name}`");
                for name in &handled {
                    self.refuse(index, Some(name), "not_held", reason.clone());
                }
                return handled;
            };
            intent.checks.push(check::Check {
                platform: finding.platform.clone(),
                tenant: finding.tenant.clone(),
                uuid: finding.uuid.clone().unwrap_or_default(),
                field: "action",
                compiled,
                indexes: Vec::new(),
                held: held.clone(),
                canon: None,
            });
        }
        self.out.intents.push(intent);
        handled
    }

    /// Elastic's `severity` and `risk_score` of a block that sets no `risk`:
    /// Kibana keeps them independent, but the compiler derives the score from
    /// the alert level, so one edit of the level writes both, and only when
    /// the tenant holds the pair that level derives. Returns the paths it
    /// handled (written or refused); a block that sets `risk` has both as
    /// fields of their own, handled one by one.
    fn elastic_level(
        &mut self,
        index: usize,
        finding: &Finding,
        (file, data, block): (&Path, &Json, Option<&Json>),
    ) -> Vec<String> {
        let Some(block) = block else {
            return Vec::new();
        };
        let sets_risk = ["risk", "risk.score"].iter().any(|path| {
            let at: Vec<yaml::Seg> = path.split('.').map(yaml::Seg::key).collect();
            walk(block, &at).and_then(Json::as_i64).is_some()
        });
        let differs = |name: &str| finding.paths.iter().any(|path| path == name);
        let (severity, risk) = (differs("severity"), differs("risk_score"));
        if sets_risk || !(severity || risk) {
            return Vec::new();
        }
        let handled: Vec<String> = ["severity", "risk_score"]
            .into_iter()
            .filter(|name| differs(name))
            .map(str::to_owned)
            .collect();
        let held_at = |name: &str| {
            reverse::split(name, false).and_then(|segs| reverse::json_at(&finding.held, &segs))
        };
        let (held_severity, held_risk) = (held_at("severity"), held_at("risk_score"));
        let level = match (
            held_severity.and_then(Json::as_str),
            held_risk.and_then(Json::as_i64),
        ) {
            (Some(severity), Some(risk)) => reverse::elastic_level(severity, risk),
            _ => None,
        };
        let refuse_all = |this: &mut Self, reason: String| {
            for name in &handled {
                this.refuse(index, Some(name), "derived_field", reason.clone());
            }
        };
        if !severity {
            refuse_all(
                self,
                "the block sets no `risk`, so Kibana's `risk_score` is derived from the alert level, and the tenant's severity is the one the rule compiles to: writing the score back would mean adding a `risk` key, which write-back never does".to_owned(),
            );
            return handled;
        }
        let Some(level) = level else {
            let reason = elastic_pair_reason(
                held_severity.and_then(Json::as_str),
                held_risk.and_then(Json::as_i64),
            );
            refuse_all(self, reason);
            return handled;
        };
        let (Some(field), Some(risk_field)) = (
            reverse::fields("elastic")
                .iter()
                .find(|f| f.id == "severity"),
            reverse::fields("elastic")
                .iter()
                .find(|f| f.id == "risk_score"),
        ) else {
            return Vec::new();
        };
        // The level the pair derives, in the block's schema's own names.
        let named = reverse::Field {
            shape: reverse::Shape::Name(reverse::ELASTIC_LEVELS),
            ..*field
        };
        let (target, value) = match Self::target(
            "elastic",
            (&named, &[]),
            (data, block),
            &Json::Str(level.to_owned()),
        ) {
            Ok(written) => written,
            Err((code, reason)) => {
                for name in &handled {
                    self.refuse(index, Some(name), code, reason.clone());
                }
                return handled;
            }
        };
        let check = |field: &reverse::Field, held: &Json| check::Check {
            platform: "elastic".to_owned(),
            tenant: finding.tenant.clone(),
            uuid: finding.uuid.clone().unwrap_or_default(),
            field: field.id,
            compiled: field.compiled,
            indexes: Vec::new(),
            held: held.clone(),
            canon: field.canon,
        };
        let (Some(held_severity), Some(held_risk)) = (held_severity, held_risk) else {
            return Vec::new();
        };
        self.out.intents.push(Intent {
            id: 0,
            findings: vec![index],
            file: file.to_path_buf(),
            op: FileOp::Yaml(yaml::Op::Set {
                path: target,
                value,
            }),
            checks: vec![check(field, held_severity), check(risk_field, held_risk)],
        });
        handled
    }

    fn rule_field(
        &mut self,
        index: usize,
        finding: &Finding,
        context: (&Path, &Json, Option<&Json>),
        path: &str,
    ) {
        let planned = match self.compiled_exclusion(finding, context.1, path) {
            Some(refusal) => Err(refusal),
            None => Self::field_intent(index, finding, context, path),
        };
        match planned {
            Ok(intent) => self.out.intents.push(intent),
            Err((code, reason)) => self.refuse(index, Some(path), code, reason),
        }
    }

    /// Why the held value of `path` is never written back when the tenant may
    /// hold a compiled exclusion in it: the block's own entries are a part of
    /// the field ([`reverse::Field::parts`]); this adds those of
    /// `exclusions.toml` and of the record of what the tenant was sent.
    fn compiled_exclusion(
        &self,
        finding: &Finding,
        data: &Json,
        path: &str,
    ) -> Option<(&'static str, String)> {
        let platform = PlatformId::parse(&finding.platform)?;
        (compiles_exclusions(&finding.platform, path)
            && crate::exclusions::may_be_held_compiled(
                &self.ws.configuration().resolved.exclusions,
                self.ws.fs().as_ref(),
                self.ws.root(),
                data,
                finding.uuid.as_deref().unwrap_or_default(),
                platform,
                &finding.tenant,
            ))
        .then(|| {
            (
                "compiled_from_parts",
                format!(
                    "`{path}` may hold compiled exclusions (the rule, `exclusions.toml` or the \
                     record of applied exclusions names one): writing it back would put them into \
                     the rule, so it is fixed toward the tenant"
                ),
            )
        })
    }

    /// The edit that writes the held value of `path` back, or why it cannot be.
    fn field_intent(
        index: usize,
        finding: &Finding,
        (file, data, block): (&Path, &Json, Option<&Json>),
        path: &str,
    ) -> Result<Intent, (&'static str, String)> {
        let platform = finding.platform.as_str();
        if let Some(refusal) =
            reverse::unwritable(platform, path).or_else(|| reverse::refused(platform, path))
        {
            return Err(refusal);
        }
        let block = block.ok_or_else(|| {
            (
                "no_block",
                format!("the rule has no `configurations.{platform}` block"),
            )
        })?;
        let (field, indexes) = reverse::lookup(platform, path).ok_or_else(|| {
            (
                "no_reverse_mapping",
                format!(
                    "`{path}` has no reverse mapping on {platform}: write-back writes only the fields with a 1:1 mapping, and this field has none"
                ),
            )
        })?;
        // A held entry keyed by an id (Carbon Black's IOCs) is the rule's own
        // only when the key is the rule's uuid.
        let own = finding.uuid.as_deref().unwrap_or_default();
        if field
            .keys_of(path)
            .into_iter()
            .any(|key| !key.eq_ignore_ascii_case(own))
        {
            return Err((
                "not_own_entry",
                format!("`{path}` is an entry that is not this rule's"),
            ));
        }
        for part in field.parts {
            let at = bind(part, &indexes);
            if at.as_deref().and_then(|at| walk(block, at)).is_some() {
                return Err((
                    "compiled_from_parts",
                    format!(
                        "the block's `{}` is part of what compiles `{}`",
                        part.join(".").replace(".[]", "[]"),
                        field.id
                    ),
                ));
            }
        }
        let held = reverse::split(path, false)
            .and_then(|segs| reverse::json_at(&finding.held, &segs))
            .ok_or_else(|| ("not_held", format!("the tenant holds no `{path}`")))?;
        let (target, value) = Self::target(platform, (field, &indexes), (data, block), held)?;
        Ok(Intent {
            id: 0,
            findings: vec![index],
            file: file.to_path_buf(),
            op: FileOp::Yaml(yaml::Op::Set {
                path: target,
                value,
            }),
            checks: vec![check::Check {
                platform: platform.to_owned(),
                tenant: finding.tenant.clone(),
                uuid: finding.uuid.clone().unwrap_or_default(),
                field: field.id,
                compiled: field.compiled,
                indexes: indexes.clone(),
                held: held.clone(),
                canon: field.canon,
            }],
        })
    }

    /// Where the field is written and what: the block's own field when it
    /// holds one, else the shared one the platform compiles from, when no
    /// other block of the rule reads it.
    fn target(
        platform: &str,
        (field, indexes): (&reverse::Field, &[usize]),
        (data, block): (&Json, &Json),
        held: &Json,
    ) -> Result<(Vec<yaml::Seg>, yaml::Value), (&'static str, String)> {
        let refuse = |refusal: reverse::Refusal| (refusal.code, refusal.reason);
        // The block's own field, in the first form the block writes it in:
        // a table or a list there is never written over (`severity: {default:
        // High}` is written at `severity.default`).
        let own = std::iter::once(field.block)
            .chain(field.alt.iter().copied())
            .filter_map(|form| bind(form, indexes))
            .find(|at| {
                walk(block, at).is_some_and(|value| {
                    !value.is_null()
                        && value.as_object().is_none()
                        && value.as_array().is_none()
                        && value.as_str().is_none_or(|text| !text.is_empty())
                })
            });
        if let Some(own) = own {
            let mut target = vec![yaml::Seg::key("configurations"), yaml::Seg::key(platform)];
            target.extend(own);
            return Ok((target, field.text(held).map_err(refuse)?));
        }
        // An indexed field (one of several cases or queries) is never read
        // from a level the rule's other entries share.
        let Some(shared) = field.shared.filter(|_| !field.block.contains(&"[]")) else {
            let (code, reason) = field.unset.unwrap_or((
                "field_unset",
                "neither the block nor a shared field sets it, and an unset key is not added",
            ));
            return Err((code, format!("{}: {reason}", field.id)));
        };
        let blocks = data
            .get("configurations")
            .and_then(Json::as_object)
            .map_or(0, |blocks| blocks.len());
        if blocks != 1 {
            return Err((
                "shared_field",
                format!(
                    "the platform compiles `{}` from `{}`, which the rule's other {} platform block(s) read too",
                    field.id,
                    shared.join("."),
                    blocks.saturating_sub(1)
                ),
            ));
        }
        let present = shared
            .iter()
            .try_fold(data, |at, key| at.get(key))
            .is_some_and(|value| value.as_str().is_some());
        if !present {
            return Err((
                "field_unset",
                format!(
                    "neither the block nor `{}` sets `{}`, and an unset key is not added",
                    shared.join("."),
                    field.id
                ),
            ));
        }
        Ok((
            shared.iter().map(|key| yaml::Seg::key(key)).collect(),
            field.shared_text(held).map_err(refuse)?,
        ))
    }

    /// `missing`: reported, or with `--delete` and a deployment state that
    /// records the object, the rule's block is removed.
    fn missing(&mut self, index: usize, finding: &Finding, uuid: &str) {
        if !self.options.delete {
            return self.report(
                index,
                "missing",
                "the rule is absent on the tenant; removing its block needs --delete",
            );
        }
        let platform = finding.platform.as_str();
        let recorded = crate::plan::state_id(
            self.ws.fs().as_ref(),
            self.ws.root(),
            uuid,
            platform,
            &finding.tenant,
        )
        .is_some();
        if !recorded {
            return self.report(
                index,
                "not_recorded",
                "deployment state does not record the rule on this tenant, so nothing proves opentide deployed it",
            );
        }
        let Some((file, data)) = self.rule_data(uuid) else {
            return self.refuse(
                index,
                None,
                "no_object",
                format!("the workspace has no rule {uuid}"),
            );
        };
        let blocks = data
            .get("configurations")
            .and_then(Json::as_object)
            .map_or(0, |blocks| blocks.len());
        if data
            .get("configurations")
            .and_then(|c| c.get(platform))
            .is_none()
        {
            return self.refuse(
                index,
                None,
                "no_block",
                format!("the rule has no `configurations.{platform}` block"),
            );
        }
        if blocks < 2 {
            return self.refuse(
                index,
                None,
                "only_block",
                "the block is the rule's only platform block; removing it would leave the rule no configuration",
            );
        }
        let tenants = self.tenants_of(platform);
        if tenants != 1 {
            return self.refuse(
                index,
                None,
                "shared_block",
                format!("the block deploys to {tenants} tenants of {platform}, and a block is not split per tenant"),
            );
        }
        self.out.intents.push(Intent {
            id: 0,
            findings: vec![index],
            file,
            op: FileOp::Yaml(yaml::Op::Remove {
                path: vec![yaml::Seg::key("configurations"), yaml::Seg::key(platform)],
            }),
            checks: Vec::new(),
        });
    }

    /// How many tenants the platform has in the workspace's configuration.
    fn tenants_of(&self, platform: &str) -> usize {
        let Ok(owned) = crate::Owned::new(
            &opentide_schema::vocab::Vocabularies::bundled(),
            &self.ws.configuration().resolved,
        ) else {
            return usize::MAX;
        };
        let key = opentide_schema::platforms::PlatformKey::new(platform);
        crate::plan::tenants(&owned.config, &key).len()
    }
}

/// The names of the tenants the platform has in the workspace's configuration.
fn tenant_names(ws: &Workspace, platform: &str) -> Result<Vec<String>, String> {
    let owned = crate::Owned::new(
        &opentide_schema::vocab::Vocabularies::bundled(),
        &ws.configuration().resolved,
    )
    .map_err(|error| error.to_string())?;
    let key = opentide_schema::platforms::PlatformKey::new(platform);
    Ok(crate::plan::tenants(&owned.config, &key)
        .iter()
        .map(|tenant| tenant.name.clone())
        .collect())
}

/// The tenants' reading of a Sysdig file, for the planner.
pub(crate) fn sysdig_file(ws: &Workspace) -> PathBuf {
    ws.root().join(opentide_workspace::sysdig_falco::FILE)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A field is expressible when its kind maps it back to the repository:
    /// a rule's 1:1 field, never its enabled state or a field compiled from
    /// parts; each other kind's own fields.
    #[test]
    fn a_field_is_expressible_when_its_kind_maps_it_back() {
        assert!(expressible(Kind::Rule, "sentinel", "properties.severity"));
        assert!(!expressible(Kind::Rule, "sentinel", "properties.enabled"));
        assert!(!expressible(
            Kind::Rule,
            "sentinel",
            "properties.lastModifiedUtc"
        ));
        assert!(!expressible(Kind::Rule, "sysdig", "condition"));
        assert!(!expressible(
            Kind::Rule,
            "no_such_platform",
            "properties.severity"
        ));
        for field in [
            "definition",
            "validation",
            "errormsg",
            "description",
            "args",
            "iseval",
            "sharing",
        ] {
            assert!(
                expressible(Kind::SplunkSearchMacro, "splunk", field),
                "{field}"
            );
        }
        for field in ["owner", "disabled", "name", "app"] {
            assert!(
                !expressible(Kind::SplunkSearchMacro, "splunk", field),
                "{field}"
            );
        }
        assert!(expressible(
            Kind::SysdigFalcoDefinition,
            "sysdig",
            "condition"
        ));
        assert!(expressible(Kind::SysdigFalcoDefinition, "sysdig", "items"));
        assert!(!expressible(
            Kind::SysdigFalcoDefinition,
            "sysdig",
            "append"
        ));
        assert!(expressible(
            Kind::SysdigPolicyMembership,
            "sysdig",
            "ruleNames"
        ));
        assert!(!expressible(Kind::SysdigPolicyMembership, "sysdig", "name"));
        assert!(expressible(Kind::SysdigPolicyName, "sysdig", "name"));
        assert!(!expressible(Kind::SysdigPolicyName, "sysdig", "ruleNames"));
    }

    #[test]
    fn exclusions_compile_into_a_query_and_not_into_a_severity() {
        assert!(compiles_exclusions("sentinel", "properties.query"));
        assert!(!compiles_exclusions("sentinel", "properties.severity"));
    }
    use opentide_workspace::{FileSystem, MemoryFs, Options as WsOptions, RootOptions};
    use std::sync::Arc;

    fn workspace(file: &str, text: &str) -> Workspace {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations/platforms");
        fs.create_dir("/ws/objects/rules");
        fs.write(file, text.to_owned());
        Workspace::open(
            fs as Arc<dyn FileSystem>,
            WsOptions {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap()
    }

    fn empty(findings: usize) -> WriteBack {
        WriteBack {
            root: PathBuf::from("/ws"),
            date: "2026-12-13".to_owned(),
            files: Vec::new(),
            not_expressible: Vec::new(),
            reported: Vec::new(),
            intents: Vec::new(),
            findings,
            tenants: vec!["a".to_owned(); findings],
            dropped: BTreeSet::new(),
        }
    }

    fn set(id: usize, finding: usize, key: &str, value: &str) -> Intent {
        Intent {
            id,
            findings: vec![finding],
            file: PathBuf::from("/ws/x.yaml"),
            op: FileOp::Yaml(yaml::Op::Set {
                path: vec![yaml::Seg::key(key)],
                value: yaml::Value::Text(value.to_owned()),
            }),
            checks: Vec::new(),
        }
    }

    fn check(tenant: &str) -> check::Check {
        check::Check {
            platform: "sentinel".to_owned(),
            tenant: tenant.to_owned(),
            uuid: "u".to_owned(),
            field: "query",
            compiled: &["q"],
            indexes: Vec::new(),
            held: Json::Str("v".to_owned()),
            canon: None,
        }
    }

    #[test]
    fn two_findings_writing_one_value_keep_a_check_for_each_tenant() {
        let mut out = empty(2);
        let mut first = set(0, 0, "a", "v");
        first.checks = vec![check("one")];
        let mut second = set(1, 1, "a", "v");
        second.findings = vec![1];
        second.checks = vec![check("two")];
        out.intents = vec![first, second];
        dedupe(&mut out);
        assert_eq!(out.intents.len(), 1);
        assert_eq!(out.intents[0].findings, [0, 1]);
        let tenants: Vec<&str> = out.intents[0]
            .checks
            .iter()
            .map(|c| c.tenant.as_str())
            .collect();
        assert_eq!(tenants, ["one", "two"]);
    }

    fn refusals(out: &WriteBack) -> Vec<(usize, Option<&str>, &str)> {
        out.not_expressible
            .iter()
            .map(|entry| (entry.finding, entry.field.as_deref(), entry.code))
            .collect()
    }

    fn ids(out: &WriteBack) -> Vec<usize> {
        out.intents.iter().map(|intent| intent.id).collect()
    }

    #[test]
    fn a_contested_field_refuses_only_the_findings_that_write_it_in_that_file() {
        let mut out = empty(4);
        let mut elsewhere = set(3, 3, "a", "w");
        elsewhere.file = PathBuf::from("/ws/y.yaml");
        out.intents = vec![
            set(0, 0, "a", "x"),
            set(1, 1, "a", "y"),
            // The same file at another path, and the same path in another file.
            set(2, 2, "b", "z"),
            elsewhere,
        ];
        dedupe(&mut out);
        assert_eq!(
            refusals(&out),
            [
                (0, Some("a"), "two_findings_one_field"),
                (1, Some("a"), "two_findings_one_field"),
            ]
        );
        assert_eq!(ids(&out), [2, 3]);
    }

    #[test]
    fn a_path_contested_in_two_files_is_refused_in_each() {
        let mut out = empty(4);
        let in_y = |id: usize, value: &str| {
            let mut intent = set(id, id, "a", value);
            intent.file = PathBuf::from("/ws/y.yaml");
            intent
        };
        out.intents = vec![
            set(0, 0, "a", "x"),
            set(1, 1, "a", "y"),
            in_y(2, "x"),
            in_y(3, "y"),
        ];
        dedupe(&mut out);
        let refused: Vec<usize> = refusals(&out)
            .iter()
            .map(|(finding, ..)| *finding)
            .collect();
        assert_eq!(refused, [0, 1, 2, 3]);
        assert_eq!(ids(&out), Vec::<usize>::new());
    }

    #[test]
    fn a_finding_that_merged_after_the_disagreement_is_contested_too() {
        let mut out = empty(3);
        out.tenants = vec!["one".to_owned(), "two".to_owned(), "three".to_owned()];
        out.intents = vec![
            set(0, 0, "a", "x"),
            set(1, 1, "a", "y"),
            set(2, 2, "a", "x"),
        ];
        dedupe(&mut out);
        // Three tenants, three findings: different tenants' values of one block.
        assert_eq!(
            refusals(&out),
            [
                (0, Some("a"), "shared_block"),
                (1, Some("a"), "shared_block"),
                (2, Some("a"), "shared_block"),
            ]
        );
        assert_eq!(ids(&out), Vec::<usize>::new());
    }

    #[test]
    fn one_finding_that_writes_a_field_two_ways_is_not_a_shared_block() {
        let mut out = empty(1);
        out.intents = vec![set(0, 0, "a", "x"), set(1, 0, "a", "y")];
        dedupe(&mut out);
        assert_eq!(refusals(&out), [(0, Some("a"), "two_findings_one_field")]);
        assert_eq!(ids(&out), Vec::<usize>::new());
        // Two findings of one tenant are not either.
        let mut out = empty(2);
        out.intents = vec![set(0, 0, "a", "x"), set(1, 1, "a", "y")];
        dedupe(&mut out);
        assert_eq!(
            refusals(&out),
            [
                (0, Some("a"), "two_findings_one_field"),
                (1, Some("a"), "two_findings_one_field"),
            ]
        );
    }

    #[test]
    fn blame_tries_only_the_edits_the_write_back_holds() {
        let ws = workspace("/ws/x.yaml", "a: 1\nb: 2\n");
        let mut out = empty(1);
        out.intents = vec![set(0, 0, "a", "x"), set(1, 0, "b", "y")];
        // The second edit was dropped by `settle`: it is no edit of the write-back.
        out.dropped = BTreeSet::from([1]);
        let rendered = out.render_only(&ws, 0);
        assert!(rendered.failed.is_empty());
        assert_eq!(rendered.files.len(), 1);
        assert_eq!(rendered.files[0].after, "a: x\nb: 2\n");
        // Without the drop both edits are made.
        out.dropped.clear();
        assert_eq!(out.render_only(&ws, 0).files[0].after, "a: x\nb: y\n");
    }

    #[test]
    fn a_platform_with_no_tenant_lists_none() {
        let ws = workspace("/ws/x.yaml", "a: 1\n");
        assert_eq!(tenant_names(&ws, "sentinel"), Ok(Vec::new()));
    }

    #[test]
    fn the_shared_level_is_refused_only_for_a_block_path_that_has_an_index() {
        const SHARED: &[&str] = &["response", "alert_severity"];
        let data =
            Json::parse(r#"{"configurations":{"p":{}},"response":{"alert_severity":"Low"}}"#)
                .unwrap();
        let block = Json::parse("{}").unwrap();
        let held = Json::Str("High".into());
        // The held path has an index (a wrapper the block does not use): the
        // shared level is still the field's.
        let plain = reverse::Field {
            shared: Some(SHARED),
            ..reverse::text_field("level", "t", &["x[].v"], &["x[@].v"], &["a"])
        };
        let (target, _) = Planner::target("p", (&plain, &[0]), (&data, &block), &held).unwrap();
        assert_eq!(target.len(), 2);
        // The block's own path takes the index: one of several entries never
        // reads a level its siblings share.
        let indexed = reverse::Field {
            shared: Some(SHARED),
            ..reverse::text_field("level", "t", &["x[].v"], &["x[@].v"], &["l", "[]", "v"])
        };
        let refused = Planner::target("p", (&indexed, &[0]), (&data, &block), &held).unwrap_err();
        assert_eq!(refused.0, "field_unset");
    }

    /// The snake_case words of a source that are neither codes nor one of
    /// these (a platform, a kind, a field's name, a path): a new one means a
    /// code that is not in [`CODES`], or a word to name here.
    const NOT_CODES: &[&str] = &[
        "alert_severity",
        "block_on_agent",
        "global_state",
        "google_secops",
        "hl_status",
        "microsoft_defender",
        "only_block",
        "policy_id",
        "quarantine_on_agent",
        "risk_score",
        "rule_confidence_override",
        "rule_level_override",
        "single_event",
        "splunk_search_macro",
        "sub_queries",
        "sub_query",
        "sysdig_falco_definition",
        "sysdig_policy_membership",
        "sysdig_policy_name",
    ];

    /// The string literals of Rust source, comments and char literals left
    /// out: `"..."` with its escapes, and raw strings (`r"..."`, `r#"..."#`).
    fn literals(source: &str) -> Vec<String> {
        let chars: Vec<char> = source.chars().collect();
        let mut out = Vec::new();
        let mut at = 0;
        while at < chars.len() {
            let here = chars[at];
            let next = chars.get(at + 1).copied();
            if here == '/' && next == Some('/') {
                while at < chars.len() && chars[at] != '\n' {
                    at += 1;
                }
            } else if here == '/' && next == Some('*') {
                let mut depth = 0;
                while at < chars.len() {
                    if chars[at] == '/' && chars.get(at + 1) == Some(&'*') {
                        depth += 1;
                        at += 2;
                    } else if chars[at] == '*' && chars.get(at + 1) == Some(&'/') {
                        depth -= 1;
                        at += 2;
                        if depth == 0 {
                            break;
                        }
                    } else {
                        at += 1;
                    }
                }
            } else if here == '\'' {
                // A char literal ('"', '\'', 'a') or a lifetime.
                if next == Some('\\') {
                    at += 2;
                    while at < chars.len() && chars[at] != '\'' {
                        at += 1;
                    }
                    at += 1;
                } else if chars.get(at + 2) == Some(&'\'') {
                    at += 3;
                } else {
                    at += 1;
                }
            } else if here == 'r' && matches!(next, Some('"' | '#')) {
                let mut hashes = 0;
                let mut end = at + 1;
                while chars.get(end) == Some(&'#') {
                    hashes += 1;
                    end += 1;
                }
                if chars.get(end) != Some(&'"') {
                    at += 1;
                    continue;
                }
                let close: String = std::iter::once('"')
                    .chain(std::iter::repeat_n('#', hashes))
                    .collect();
                let body: String = chars[end + 1..].iter().collect();
                let text = body
                    .split_once(&close)
                    .map_or(body.as_str(), |(text, _)| text);
                at = end + 1 + text.chars().count() + close.len();
                out.push(text.to_owned());
            } else if here == '"' {
                let mut text = String::new();
                at += 1;
                while at < chars.len() && chars[at] != '"' {
                    if chars[at] == '\\' {
                        at += 1;
                    }
                    if let Some(c) = chars.get(at) {
                        text.push(*c);
                    }
                    at += 1;
                }
                at += 1;
                out.push(text);
            } else {
                at += 1;
            }
        }
        out
    }

    #[test]
    fn the_literal_reader_handles_escapes_raw_strings_chars_and_comments() {
        let source = "let a = \"x_y\"; // \"in_comment\"\nlet b = r#\"raw_one\"#; let c = '\"'; let d = \"e\\\"s_c\"; /* \"block_c\" */ let f = r\"plain_r\";";
        assert_eq!(literals(source), ["x_y", "raw_one", "e\"s_c", "plain_r"]);
    }

    #[test]
    fn every_code_a_source_of_the_engine_names_is_listed() {
        // Every source file of the engine, not a chosen few.
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/write_back");
        let mut sources: Vec<String> = Vec::new();
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|ext| ext == "rs") {
                let text = std::fs::read_to_string(&path).unwrap();
                // The code, not the tests below it.
                sources.push(text.split("#[cfg(test)]").next().unwrap().to_owned());
            }
        }
        assert!(sources.len() >= 5, "{} sources", sources.len());
        let listed: BTreeSet<&str> = CODES.iter().map(|(code, _)| *code).collect();
        assert_eq!(listed.len(), CODES.len(), "a code is listed twice");
        // A word that is not a code must not be one: the list is for the rest.
        for word in NOT_CODES {
            assert!(
                !listed.contains(word),
                "`{word}` is a code, not a known word"
            );
        }
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut uses: BTreeMap<String, usize> = BTreeMap::new();
        for source in &sources {
            for literal in literals(source) {
                let word = !literal.is_empty()
                    && literal.bytes().all(|b| b.is_ascii_lowercase() || b == b'_')
                    && (literal.contains('_')
                        || ["lingering", "missing", "unplanned", "unsettled"]
                            .contains(&literal.as_str()));
                if word && !literal.starts_with('_') {
                    *uses.entry(literal.clone()).or_default() += 1;
                    seen.insert(literal);
                }
            }
        }
        for word in &seen {
            assert!(
                listed.contains(word.as_str()) || NOT_CODES.contains(&word.as_str()),
                "`{word}` is in the engine's sources and is neither a listed code nor a known word"
            );
        }
        // Each known word is still used, and each listed code is given by a
        // source besides the list itself.
        for word in NOT_CODES {
            assert!(
                seen.contains(*word),
                "`{word}` is not in any source any more"
            );
        }
        for (code, _) in CODES {
            assert!(
                uses.get(*code).copied().unwrap_or(0) >= 2,
                "`{code}` is listed and no source gives it"
            );
        }
    }
}
