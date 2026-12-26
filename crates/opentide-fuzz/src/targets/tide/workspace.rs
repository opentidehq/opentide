//! Lint, fixes and the index over generated workspaces (#2775).
//!
//! Each target draws a whole workspace ([`crate::generate::workspace`]: rules,
//! threats and objectives with the references between them, a configuration
//! folder, a `lint.toml`, files that are not objects) into a `MemoryFs` and
//! holds one surface to what it promises:
//!
//! - `lint`: the editor and the command line say the same ([`lint_check`]).
//! - `fix`: `validate --fix` edits only the values it names, what it writes
//!   parses, it never writes over a file that changed, and a second run changes
//!   nothing ([`fix_check`]); `lint --fix` renames files and nothing else.
//! - `index`: after any sequence of edits, creations, deletions and renames the
//!   workspace updated in place is the one a full load makes, its editor
//!   findings too; documents overlaid on an index give the index a full load
//!   makes ([`index_check`]).
//!
//! A target reads no mode byte: every byte is a choice of the generators, and
//! the bytes `0..` of a seed draw a small plain workspace.
//!
//! Each check fails through [`known::fail`] with a code of its own, named at
//! the head of its message (`lint_editor`, `lint_file_whole`, `fix_diff_applies`,
//! `fix_rewrite`, `lint_fix_converge`, `index_incremental`, `index_overlay`, ...),
//! so a `[[class]]` row of `known.toml` hides exactly the fault of one check.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use arbitrary::Unstructured;
use opentide_analysis::{MemoryWorkspace, analyze_blocks, workspace_index};
use opentide_schema::configuration::lint::parse_lint_config;
use opentide_schema::node;
use opentide_workspace::lint::{LintFinding, LintOptions, codes};
use opentide_workspace::validate::Options as ValidateOptions;
use opentide_workspace::{
    Change, Diagnostic as WorkspaceDiagnostic, FileSystem, MemoryFs, Workspace, fix,
};

use crate::Target;
use crate::generate::workspace::{
    self as generated, FAMILIES, Names, ROOT, Workspace as Generated, linked, set_uuid, uuid_of,
    valid_file_text,
};
use crate::generate::{Draw, config, objects::ObjectKind, render};
use crate::known;
use crate::oracles;

/// What a check reached: labels the tests and the saved seeds' names read, so
/// that a check that returns early on every input shows.
#[derive(Debug, Default, Clone)]
pub struct Reach(std::collections::BTreeSet<&'static str>);

impl Reach {
    fn mark(&mut self, label: &'static str) {
        self.0.insert(label);
    }

    /// Whether the check reached `label`.
    pub fn has(&self, label: &str) -> bool {
        self.0.contains(label)
    }

    /// Every label reached, in order.
    pub fn labels(&self) -> impl Iterator<Item = &'static str> + '_ {
        self.0.iter().copied()
    }
}

/// The targets of this module.
pub const TARGETS: &[Target] = &[
    Target {
        name: "lint",
        format: 1,
        run: lint_target,
    },
    Target {
        name: "fix",
        format: 1,
        run: fix_target,
    },
    Target {
        name: "index",
        format: 1,
        run: index_target,
    },
];

fn lint_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let workspace = generated::workspace(&mut Draw::new(u));
    lint_check(&workspace, &mut Reach::default());
    Ok(())
}

fn fix_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let workspace = generated::workspace(&mut Draw::new(u));
    fix_check(&workspace, &mut Reach::default());
    Ok(())
}

fn index_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let mut draw = Draw::new(u);
    let workspace = generated::workspace(&mut draw);
    index_check(&mut draw, &workspace, &mut Reach::default());
    Ok(())
}

/// Fails the check `code` with `message` (unless `known.toml` tolerates the
/// code for the running target) and returns from the caller.
macro_rules! check {
    ($code:literal, $cond:expr, $($arg:tt)+) => {
        if !$cond {
            known::fail($code, &format!($($arg)+));
            return;
        }
    };
}

/// `relative` under the workspace root, spelt as [`MemoryFs`] spells a path
/// (rebuilt from its components), so a path handed to the index and one the
/// filesystem lists are equal as text too: on Windows `Path::join` alone
/// leaves `/ws\objects/rules/a.yaml` where the filesystem has
/// `\ws\objects\rules\a.yaml`.
fn absolute(relative: &str) -> PathBuf {
    Path::new(ROOT).join(relative).components().collect()
}

fn text_of(fs: &MemoryFs, path: &Path) -> Option<String> {
    String::from_utf8(fs.read(path).ok()?).ok()
}

// --- lint ---------------------------------------------------------------------

/// The codes the editor keeps of lint's findings
/// (`Workspace::lint_file`).
const EDITOR_CODES: [&str; 4] = [
    codes::FILENAME,
    codes::METADATA,
    codes::REVIEWED_BEFORE_MODIFIED,
    codes::RECOMMENDED,
];

/// What two lint runs must agree on for a finding: its code, file, line and
/// severity. The messages are the frame's and the entry's own words.
fn key(finding: &LintFinding) -> (String, String, Option<usize>, String) {
    (
        finding.code().to_owned(),
        finding.path().to_owned(),
        finding.entry.yaml_line,
        finding.entry.severity.clone(),
    )
}

fn keys<'a>(
    findings: impl IntoIterator<Item = &'a LintFinding>,
) -> Vec<(String, String, Option<usize>, String)> {
    let mut keys: Vec<_> = findings.into_iter().map(key).collect();
    keys.sort();
    keys
}

/// The editor and the command line say the same, a file at a time and for the
/// whole workspace; every finding has a code and a place in its file; the
/// platform blocks' findings are the same through every entry point and lie
/// inside the text.
pub fn lint_check(generated: &Generated, reach: &mut Reach) {
    let fs = generated.fs();
    let Some(workspace) = generated::open(&fs) else {
        return;
    };
    reach.mark("opened");
    let report = run_lint(&workspace);
    let Ok(config) = parse_lint_config(workspace.configuration().resolved.get("lint")) else {
        reach.mark("refused");
        refused_check(&workspace, &report);
        return;
    };
    for finding in &report.findings {
        reach.mark(match finding.code() {
            codes::FILENAME => "filename-mismatch",
            codes::METADATA => "metadata",
            codes::RECOMMENDED => "recommended",
            codes::PARSE => "parse-error",
            "placeholder" => "placeholder",
            "nested_object_file" => "nested",
            _ => "other-finding",
        });
    }
    findings_check(&fs, &report);
    editor_check(&workspace, &report);
    reach.mark("editor-compared");
    files_check(generated, &workspace, &config, &report, reach);
    // The same findings twice: lint is a function of the files.
    check!(
        "lint_repeat",
        keys(&run_lint(&workspace).findings) == keys(&report.findings),
        "lint_repeat: a second run found something else"
    );
    blocks_check(generated, reach);
}

/// `opentide lint` on the workspace, as the command line runs it.
fn run_lint(workspace: &Workspace) -> opentide_workspace::lint::LintReport {
    workspace.lint(None, &lint_options())
}

/// The options of a lint run: paths are the workspace's own.
fn lint_options() -> LintOptions<'static> {
    LintOptions {
        cwd: PathBuf::from(ROOT),
        ..LintOptions::default()
    }
}

/// A `lint.toml` opentide cannot use refuses the run, and the editor says
/// nothing.
fn refused_check(workspace: &Workspace, report: &opentide_workspace::lint::LintReport) {
    check!(
        "lint_refused",
        report.exit_code == 2 && report.findings.is_empty(),
        "lint_refused: a lint.toml it cannot read gave exit {} and {} findings",
        report.exit_code,
        report.findings.len()
    );
    check!(
        "lint_refused_editor",
        workspace.editor_lint(None, None).is_empty(),
        "lint_refused_editor: the editor reported findings under a lint.toml that refuses the run"
    );
}

/// Every finding names a code and a file the workspace holds, on a line it has.
fn findings_check(fs: &MemoryFs, report: &opentide_workspace::lint::LintReport) {
    check!(
        "lint_exit",
        matches!(report.exit_code, 0 | 1),
        "lint_exit: exit {}",
        report.exit_code
    );
    for finding in &report.findings {
        check!(
            "lint_finding",
            !finding.code().is_empty() && !finding.entry.message.is_empty(),
            "lint_finding: a finding with no code or message: {finding:?}"
        );
        let path = finding.path();
        check!(
            "lint_finding_path",
            !path.starts_with('/') && !path.split('/').any(|step| step == ".."),
            "lint_finding_path: a finding's path leaves the workspace: {path}"
        );
        if let Some(line) = finding.entry.yaml_line
            && let Ok(bytes) = fs.read(&absolute(path))
        {
            let lines = bytes.split(|b| matches!(b, b'\r' | b'\n')).count() + 1;
            check!(
                "lint_finding_line",
                line < lines,
                "lint_finding_line: {} places {} at line {line} of {lines}",
                path,
                finding.code()
            );
        }
    }
}

/// The editor's findings, for every file at once, are the command line's of
/// the codes it keeps.
fn editor_check(workspace: &Workspace, report: &opentide_workspace::lint::LintReport) {
    let editor = keys(&workspace.editor_lint(None, None));
    let cli = keys(
        report
            .findings
            .iter()
            .filter(|finding| EDITOR_CODES.contains(&finding.code())),
    );
    check!(
        "lint_editor",
        editor == cli,
        "lint_editor: the editor and the command line differ:\n   editor: {editor:?}\n   cli: {cli:?}"
    );
}

/// One file: the editor's `lint_file` reads the file from the disk, the
/// workspace's editor lint from its parse, the command line's run from the
/// whole folder. All three say the same of it.
fn files_check(
    generated: &Generated,
    workspace: &Workspace,
    config: &opentide_schema::configuration::lint::LintConfig,
    report: &opentide_workspace::lint::LintReport,
    reach: &mut Reach,
) {
    for entry in generated.entries.iter().take(8) {
        let file = absolute(&entry.path);
        let alone = keys(&workspace.lint_file(config, &file, None));
        let whole = keys(
            report
                .findings
                .iter()
                .filter(|finding| finding.path() == entry.path)
                .filter(|finding| EDITOR_CODES.contains(&finding.code())),
        );
        check!(
            "lint_file_whole",
            alone == whole,
            "lint_file_whole: {} on its own and in the whole run differ:\n   alone: {alone:?}\n   whole: {whole:?}",
            entry.path
        );
        reach.mark("per-file");
        let in_editor = keys(&workspace.editor_lint(Some(std::slice::from_ref(&file)), None));
        check!(
            "lint_file_editor",
            in_editor == alone,
            "lint_file_editor: {} in the editor's workspace and on its own differ:\n   editor: {in_editor:?}\n   alone: {alone:?}",
            entry.path
        );
    }
}

/// What an object's platform blocks say, apart from the queries they carry:
/// the command line and the editor's host read it through `analyze_blocks`
/// (the host's index) and `block_diagnostics` (an index built here, the text
/// parsed once and not); the answers agree and every range lies in the text.
fn blocks_check(generated: &Generated, reach: &mut Reach) {
    let mut files: Vec<(String, String)> = generated
        .entries
        .iter()
        .filter_map(|entry| {
            Some((
                absolute(&entry.path).to_string_lossy().into_owned(),
                String::from_utf8(entry.bytes.clone()).ok()?,
            ))
        })
        .collect();
    if let Some(text) = generated.config.text("platforms/elastic.toml") {
        files.push((
            format!("{ROOT}/{}", opentide_analysis::ELASTIC_CONFIGURATION),
            text.to_owned(),
        ));
    }
    let host = MemoryWorkspace { files };
    let index = workspace_index(&host);
    for (path, text) in &host.files {
        if !Path::new(path)
            .extension()
            .is_some_and(|extension| extension == "yaml" || extension == "yml")
        {
            continue;
        }
        let via_host = analyze_blocks(&host, text);
        let direct = opentide_analysis::tide::block_diagnostics(text, &index);
        let stripped = opentide_core::strip_bom(text);
        check!(
            "lint_blocks",
            via_host.len() == direct.len(),
            "lint_blocks: {path}: analyze_blocks found {} and block_diagnostics {}",
            via_host.len(),
            direct.len()
        );
        oracles::same_codes(&via_host, &direct);
        if let Ok(document) = node::load(stripped) {
            let parsed = opentide_analysis::tide::block_diagnostics_parsed(text, &document, &index);
            check!(
                "lint_blocks_parsed",
                parsed.len() == direct.len(),
                "lint_blocks_parsed: {path}: the parse the host already made gave {} findings, the text {}",
                parsed.len(),
                direct.len()
            );
            oracles::same_codes(&parsed, &direct);
        }
        reach.mark("blocks");
        if !direct.is_empty() {
            reach.mark("block-finding");
        }
        let ranges: Vec<_> = direct.iter().map(|d| d.range).collect();
        oracles::ranges_valid(stripped, &ranges);
        for d in &direct {
            check!(
                "lint_blocks_shape",
                !d.code.is_empty() && !d.message.is_empty(),
                "lint_blocks_shape: {path}: a finding with no code or message: {d:?}"
            );
        }
    }
}

// --- fix ----------------------------------------------------------------------

/// The object files' paths and bytes of a workspace, in a stable order.
type Files = Vec<(String, Vec<u8>)>;

fn files_of(fs: &MemoryFs, generated: &Generated) -> Files {
    let mut files: Files = generated
        .entries
        .iter()
        .filter_map(|entry| Some((entry.path.clone(), fs.read(&absolute(&entry.path)).ok()?)))
        .collect();
    files.sort();
    files
}

/// The byte offset of 1-based `line`, `column` (code points) in `text`, lines
/// broken as LSP 3.17 breaks them (`\n`, `\r\n`, a lone `\r`): where a fix
/// change starts. A column is on its line: past its content is no place.
fn byte_at(text: &str, line: usize, column: usize) -> Option<usize> {
    let (start, end) = *opentide_core::text::line_bounds(text).get(line.checked_sub(1)?)?;
    let content = text.get(start..end)?;
    let column = column.checked_sub(1)?;
    content
        .char_indices()
        .nth(column)
        .map(|(at, _)| start + at)
        .or_else(|| (content.chars().count() == column).then_some(end))
}

/// `text` in lines, each with its break (`\r\n`, `\n` or a lone `\r`): the
/// harness's own, so a fault in the product's splitter is not shared.
fn lines_keeping_breaks(text: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let mut start = 0;
    let mut chars = text.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        let end = match c {
            '\n' => at + 1,
            '\r' if chars.peek().is_some_and(|(_, next)| *next == '\n') => {
                chars.next();
                at + 2
            }
            '\r' => at + 1,
            _ => continue,
        };
        lines.extend(text.get(start..end));
        start = end;
    }
    lines.extend(text.get(start..).filter(|rest| !rest.is_empty()));
    lines
}

/// A unified diff applied to `before`: the text it leads to, or why it does
/// not apply.
pub fn apply_diff(before: &str, diff: &str) -> Result<String, String> {
    let old = lines_keeping_breaks(before);
    let mut out = String::new();
    let mut at = 0usize;
    let mut lines = diff.split_inclusive('\n').peekable();
    // The file headers.
    while let Some(line) = lines.peek() {
        if line.starts_with("--- ") || line.starts_with("+++ ") {
            lines.next();
        } else {
            break;
        }
    }
    while let Some(header) = lines.next() {
        let Some(rest) = header.strip_prefix("@@ -") else {
            return Err(format!("expected a hunk header, found {header:?}"));
        };
        let old_range = rest.split(' ').next().unwrap_or_default();
        let (start, count) = match old_range.split_once(',') {
            Some((start, count)) => (start, count),
            None => (old_range, "1"),
        };
        let start: usize = start
            .parse()
            .map_err(|_| format!("hunk start in {header:?}"))?;
        let count: usize = count
            .parse()
            .map_err(|_| format!("hunk length in {header:?}"))?;
        // An empty old range starts after the line it names.
        let first = if count == 0 {
            start
        } else {
            start.saturating_sub(1)
        };
        if first < at || first > old.len() {
            return Err(format!(
                "hunk at line {start} is out of order or outside the text"
            ));
        }
        for line in &old[at..first] {
            out.push_str(line);
        }
        at = first;
        let mut seen = 0usize;
        while let Some(next) = lines.peek() {
            if next.starts_with("@@ ") || next.is_empty() {
                break;
            }
            let Some(line) = lines.next() else { break };
            let (tag, body) = line.split_at(1);
            // The hint after a line with no break: the line's break is not one.
            let marked = lines.peek().is_some_and(|n| n.starts_with('\\'));
            let content = if marked {
                body.strip_suffix('\n').unwrap_or(body)
            } else {
                body
            };
            match tag {
                " " | "-" => {
                    if old.get(at).copied() != Some(content) {
                        return Err(format!(
                            "{} line {} is {:?}, the diff has {content:?}",
                            if tag == " " { "context" } else { "removed" },
                            at + 1,
                            old.get(at)
                        ));
                    }
                    if tag == " " {
                        out.push_str(content);
                    }
                    at += 1;
                    seen += 1;
                }
                "+" => out.push_str(content),
                "\\" => {}
                other => return Err(format!("a diff line starts with {other:?}")),
            }
            if marked {
                lines.next();
            }
        }
        let _ = (seen, count);
    }
    for line in &old[at..] {
        out.push_str(line);
    }
    Ok(out)
}

/// `validate --fix` on a copy of the workspace: the files after it, and what
/// it changed.
fn fixed(generated: &Generated, files: &Files) -> Option<(Files, usize)> {
    let fs = fs_with(generated, files);
    let mut workspace = generated::open(&fs)?;
    let run = workspace
        .validate_fix(&*fs, &ValidateOptions::default(), false)
        .ok()?;
    Some((files_of(&fs, &with(generated, files)), run.changes.len()))
}

/// `generated` with its object files' bytes replaced by `files`.
fn with(generated: &Generated, files: &Files) -> Generated {
    let mut copy = generated.clone();
    for entry in &mut copy.entries {
        if let Some((_, bytes)) = files.iter().find(|(path, _)| *path == entry.path) {
            entry.bytes.clone_from(bytes);
        }
    }
    copy
}

fn fs_with(generated: &Generated, files: &Files) -> Arc<MemoryFs> {
    with(generated, files).fs()
}

/// What a `validate` of the workspace met of exclusions: the entries its
/// rules write, by the platform whose compiler is its own, the shared file, and
/// the findings on them.
fn mark_exclusions(generated: &Generated, diagnostics: &[&WorkspaceDiagnostic], reach: &mut Reach) {
    if generated.config.text("exclusions.toml").is_some() {
        reach.mark("shared-exclusion");
    }
    for entry in &generated.entries {
        let Some(document) = std::str::from_utf8(&entry.bytes)
            .ok()
            .and_then(|text| opentide_schema::node::load(text).ok())
        else {
            continue;
        };
        let blocks = document
            .root_node()
            .and_then(|root| root.get("configurations"));
        let Some(blocks) = blocks else {
            continue;
        };
        for (platform, label) in [
            ("sentinel", "own-exclusion"),
            ("splunk", "own-exclusion"),
            ("harfanglab", "sigma-exclusion"),
            ("sysdig", "falco-exclusion"),
            ("google_secops", "yaral-exclusion"),
        ] {
            if blocks
                .get(platform)
                .is_some_and(|block| block.get("exclusions").is_some())
            {
                reach.mark(label);
            }
        }
    }
    for diagnostic in diagnostics {
        reach.mark(match diagnostic.code.as_str() {
            "exclusion_expired" => "expired-exclusion",
            "exclusion_invalid" => "invalid-exclusion",
            "exclusion_field" | "exclusion_field_unknown" => "exclusion-field",
            "exclusion_unsupported" => "exclusion-unsupported",
            _ => continue,
        });
    }
}

/// `validate --fix` writes only the values it names, what it writes parses and
/// reads back as the same objects but for them, a stale plan is not written,
/// and fixing twice changes nothing; `lint --fix` renames files and changes no
/// byte.
pub fn fix_check(generated: &Generated, reach: &mut Reach) {
    let fs = generated.fs();
    let Some(workspace) = generated::open(&fs) else {
        return;
    };
    reach.mark("opened");
    let validation = workspace.validate(&ValidateOptions::default());
    let diagnostics: Vec<&WorkspaceDiagnostic> = validation
        .report
        .issues
        .iter()
        .chain(&validation.report.warnings)
        .collect();
    mark_exclusions(generated, &diagnostics, reach);
    safe_edits_check(&diagnostics);
    let offered: usize = diagnostics
        .iter()
        .map(|diagnostic| fix::safe_edits(diagnostic).len())
        .sum();
    if offered > 0 {
        reach.mark("safe-edits");
    }
    let plan = fix::plan(&*fs, diagnostics.iter().copied());
    if !plan.is_empty() {
        reach.mark("planned");
    }
    if plan.files.len() > 1 {
        reach.mark("planned-two-files");
    }
    check!(
        "fix_plan_count",
        plan.changes.len() <= offered,
        "fix_plan_count: {} changes planned from {offered} safe edits",
        plan.changes.len()
    );
    check!(
        "fix_diff_empty",
        plan.diff().is_empty() == plan.files.is_empty(),
        "fix_diff_empty: the plan has {} files and a {}-byte diff",
        plan.files.len(),
        plan.diff().len()
    );
    for (path, file) in &plan.files {
        if file.before.starts_with('\u{feff}') {
            reach.mark("planned-bom");
        }
        if file.before.contains("\r\n") {
            reach.mark("planned-crlf");
        }
        planned_file_check(&fs, &plan, path, file);
    }
    write_check(&fs, &plan);
    twice_check(generated, reach);
    lint_fix_check(generated, reach);
}

/// `safe_edits`: an unsafe fix, or a finding with no file, offers none; a safe
/// one offers its edits.
fn safe_edits_check(diagnostics: &[&WorkspaceDiagnostic]) {
    for diagnostic in diagnostics {
        let expected: &[opentide_workspace::TextEdit] =
            match (&diagnostic.fix, &diagnostic.file_path) {
                (Some(fix), Some(_)) if fix.safe => &fix.edits,
                _ => &[],
            };
        let edits = fix::safe_edits(diagnostic);
        check!(
            "fix_safe_edits",
            edits == expected,
            "fix_safe_edits: safe_edits of {} gave {} edits, its fix holds {}",
            diagnostic.code,
            edits.len(),
            expected.len()
        );
    }
}

/// One planned file: made from the text the file holds, its changes spans of
/// that text and the rest untouched, the result parses, and the diff leads
/// from one text to the other.
fn planned_file_check(
    fs: &MemoryFs,
    plan: &fix::FixPlan,
    path: &Path,
    file: &opentide_workspace::fix::PlannedFile,
) {
    let Some(current) = text_of(fs, path) else {
        known::fail(
            "fix_plan_text",
            &format!("fix_plan_text: {} is planned and unreadable", file.path),
        );
        return;
    };
    check!(
        "fix_plan_text",
        current == file.before,
        "fix_plan_text: the plan for {} was made from other text than the file holds",
        file.path
    );
    // The byte-order mark is no span of a fix: the file keeps it or lacks it.
    check!(
        "fix_bom",
        file.before.starts_with('\u{feff}') == file.after.starts_with('\u{feff}'),
        "fix_bom: {} {} a byte-order mark before its fixes and {} after",
        file.path,
        if file.before.starts_with('\u{feff}') {
            "had"
        } else {
            "had no"
        },
        if file.after.starts_with('\u{feff}') {
            "has one"
        } else {
            "has none"
        }
    );
    let before = opentide_core::strip_bom(&file.before);
    let after = opentide_core::strip_bom(&file.after);
    check!(
        "fix_parses",
        node::load(after).is_ok(),
        "fix_parses: {} does not parse after its fixes:\n{after}",
        file.path
    );
    // Each change is a span of the file as read; the rest is untouched.
    let mut edits: Vec<(opentide_core::ByteSpan, &str)> = Vec::new();
    for change in plan.changes.iter().filter(|c| c.file_path == *path) {
        let Some(start) = byte_at(before, change.line, change.column) else {
            known::fail(
                "fix_change_span",
                &format!(
                    "fix_change_span: {}:{}:{} is not in the file",
                    file.path, change.line, change.column
                ),
            );
            return;
        };
        let end = start + change.before.len();
        check!(
            "fix_change_span",
            before.get(start..end) == Some(change.before.as_str()),
            "fix_change_span: {}:{}:{} says it replaces `{}`, the file has `{}`",
            file.path,
            change.line,
            change.column,
            change.before,
            before.get(start..end).unwrap_or("<outside>")
        );
        edits.push((
            opentide_core::ByteSpan { start, end },
            change.after.as_str(),
        ));
    }
    edits.sort_by_key(|(span, _)| span.start);
    oracles::edits_in_spans(before, &edits, after);
    let diff = fix::unified_diff(&file.path, &file.before, &file.after);
    match apply_diff(&file.before, &diff) {
        Ok(applied) => check!(
            "fix_diff_applies",
            applied == file.after,
            "fix_diff_applies: the diff of {} applied to the file gives other text:\n{diff}",
            file.path
        ),
        Err(why) => known::fail(
            "fix_diff_applies",
            &format!(
                "fix_diff_applies: the diff of {} does not apply ({why}):\n{diff}",
                file.path
            ),
        ),
    }
}

/// A plan is written once: the files then hold other text than it was made
/// from, and it must not write over them again.
fn write_check(fs: &MemoryFs, plan: &fix::FixPlan) {
    let (written, failed) = plan.write(fs);
    check!(
        "fix_write",
        failed.is_empty() && written.files.len() == plan.files.len(),
        "fix_write: writing the plan failed: {failed:?}"
    );
    let now: Vec<Option<String>> = plan.files.keys().map(|path| text_of(fs, path)).collect();
    for (file, text) in plan.files.values().zip(&now) {
        check!(
            "fix_write_text",
            text.as_deref() == Some(file.after.as_str()),
            "fix_write_text: {} holds other text than the plan wrote",
            file.path
        );
    }
    let (again, refused) = plan.write(fs);
    check!(
        "fix_rewrite",
        again.files.is_empty() && refused.len() == plan.files.len(),
        "fix_rewrite: the same plan was written over files that changed: {} written, {} refused",
        again.files.len(),
        refused.len()
    );
    let after_again: Vec<Option<String>> =
        plan.files.keys().map(|path| text_of(fs, path)).collect();
    check!(
        "fix_refused",
        after_again == now,
        "fix_refused: a refused write changed a file"
    );
}

/// `validate --fix`: `--dry-run` writes nothing, a file that parsed still
/// parses, and fixing twice changes nothing.
fn twice_check(generated: &Generated, reach: &mut Reach) {
    let files = files_of(&generated.fs(), generated);
    let dry = generated.fs();
    if let Some(mut dry_ws) = generated::open(&dry)
        && let Ok(run) = dry_ws.validate_fix(&*dry, &ValidateOptions::default(), true)
    {
        check!(
            "fix_dry_run",
            files_of(&dry, generated) == files && run.diff.is_some(),
            "fix_dry_run: --dry-run wrote a file or gave no diff"
        );
    }
    let Some((once, changes)) = fixed(generated, &files) else {
        return;
    };
    check!(
        "fix_still_parses",
        once.iter().all(|(path, bytes)| {
            // A file that parsed before parses after.
            let was = files.iter().find(|(p, _)| p == path).map(|(_, b)| b);
            was.is_none_or(|was| {
                let loads = |bytes: &[u8]| node::load_bytes(bytes).is_ok();
                !loads(was) || loads(bytes)
            })
        }),
        "fix_still_parses: validate --fix left a file that parsed unreadable"
    );
    if changes > 0 {
        reach.mark("fixed");
    } else {
        check!(
            "fix_no_change",
            once == files,
            "fix_no_change: no change was reported and a file differs"
        );
    }
    oracles::idempotent(
        |files: &Files| fixed(generated, files).map_or_else(|| files.clone(), |(done, _)| done),
        &files,
    );
}

/// Whether three object files of one folder hold objects of one name.
fn shares_a_stem(generated: &Generated) -> bool {
    let mut by_name: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    for entry in generated
        .entries
        .iter()
        .filter(|entry| entry.kind.is_some())
    {
        if let Some(opentide_core::json::Json::Str(name)) =
            entry_value(generated, &entry.path).get("name")
        {
            let folder = entry.path.split('/').nth(1).unwrap_or_default();
            *by_name.entry(format!("{folder}/{name}")).or_default() += 1;
        }
    }
    by_name.values().any(|count| *count >= 3)
}

/// `lint --fix` renames files to their names and writes nothing else; run
/// again it fixes nothing.
/// The lint options of `--fix`: it fixes, and paths are the workspace's own.
fn fix_options() -> LintOptions<'static> {
    LintOptions {
        fix: true,
        ..lint_options()
    }
}

fn lint_fix_check(generated: &Generated, reach: &mut Reach) {
    let fs = generated.fs();
    let Some(workspace) = generated::open(&fs) else {
        return;
    };
    if parse_lint_config(workspace.configuration().resolved.get("lint")).is_err() {
        return;
    }
    let options = fix_options();
    let contents = |fs: &MemoryFs| -> Vec<Vec<u8>> {
        let mut all: Vec<Vec<u8>> = FAMILIES
            .iter()
            .flat_map(|(_, folder)| {
                let dir = Path::new(ROOT).join("objects").join(folder);
                fs.read_dir(&dir)
                    .map(|entries| {
                        entries
                            .into_iter()
                            .filter_map(|entry| fs.read(&dir.join(&entry.file_name)).ok())
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_default()
            })
            .collect();
        all.sort();
        all
    };
    let before = contents(&fs);
    let first = workspace.lint(Some(&*fs), &options);
    check!(
        "lint_fix_bytes",
        contents(&fs) == before,
        "lint_fix_bytes: --fix changed the bytes of a file, not only its name"
    );
    if shares_a_stem(generated) {
        reach.mark("shared-stem");
    }
    if first.findings.iter().any(|finding| {
        finding.code() == codes::FILENAME && finding.entry.message.contains("--fix skipped")
    }) {
        reach.mark("rename-skipped");
    }
    let renamed = first
        .findings
        .iter()
        .filter(|finding| finding.is_fixed())
        .count();
    if renamed > 0 {
        reach.mark("renamed");
    }
    check!(
        "lint_fix_count",
        first.fixed == renamed,
        "lint_fix_count: the report says {} fixed and {renamed} findings are",
        first.fixed
    );
    let Some(reopened) = generated::open(&fs) else {
        known::fail(
            "lint_fix_open",
            "lint_fix_open: the workspace does not open after --fix",
        );
        return;
    };
    let second = reopened.lint(Some(&*fs), &options);
    let left = |report: &opentide_workspace::lint::LintReport| {
        report
            .findings
            .iter()
            .filter(|finding| finding.code() == codes::FILENAME && !finding.is_fixed())
            .count()
    };
    // A run that fixed every name it found leaves nothing for the next. One
    // that skipped a name (its new name was taken) may fix it the next time, and
    // never leaves more than it did.
    let settled = if left(&first) == 0 {
        second.fixed == 0 && left(&second) == 0
    } else {
        left(&second) <= left(&first)
    };
    check!(
        "lint_fix_converge",
        settled,
        "lint_fix_converge: --fix renamed {} files and left {} name findings; a second run renamed {} and left {}: {:?}",
        first.fixed,
        left(&first),
        second.fixed,
        left(&second),
        second
            .findings
            .iter()
            .filter(|finding| finding.code() == codes::FILENAME)
            .map(|finding| (finding.path(), finding.entry.expected.as_deref()))
            .collect::<Vec<_>>()
    );
}

// --- index --------------------------------------------------------------------

/// The index of a workspace as one text: every object, signal, reference and
/// the rest, with the documents' source, for a comparison that names what
/// differs.
fn whole(workspace: &Workspace) -> String {
    format!("{:#?}", workspace.index())
}

/// The first line two texts differ at, for a failure message.
fn first_difference(a: &str, b: &str) -> String {
    let (mut left, mut right) = (a.lines(), b.lines());
    for number in 1.. {
        match (left.next(), right.next()) {
            (Some(x), Some(y)) if x == y => {}
            (x, y) => {
                return format!("line {number}:\n   incremental: {x:?}\n   full load:   {y:?}");
            }
        }
    }
    String::new()
}

/// What `Index::overlay` promises to match, one line each: the objects (with
/// a fingerprint of their documents), where they were read from, the signals
/// and who owns them, the references and the chaining; not the order the
/// registry met them in, nor the files read.
fn projection(index: &opentide_workspace::Index) -> Vec<String> {
    let mut lines: Vec<String> = Vec::new();
    for (family, members) in &index.objects {
        for object in members.values() {
            lines.push(format!(
                "object {family} {} {} #{:x}",
                object.uuid,
                object.path.display(),
                oracles::fingerprint(object.document.source().as_bytes())
            ));
        }
    }
    for (uuid, path) in &index.file_paths {
        lines.push(format!("file {uuid} {}", path.display()));
    }
    for signal in index.signals.values() {
        lines.push(format!(
            "signal {} owner {} #{:x}",
            signal.uuid,
            signal.owner,
            oracles::fingerprint(signal.node.node().to_string().as_bytes())
        ));
    }
    for reference in &index.references {
        lines.push(format!("reference {reference:?}"));
    }
    for (threat, relations) in &index.chaining {
        lines.push(format!("chaining {threat} {relations:?}"));
    }
    lines.sort();
    lines
}

/// The lines only one of two projections has, for a failure message.
fn difference(overlaid: &[String], loaded: &[String]) -> String {
    let only = |from: &[String], other: &[String]| -> Vec<String> {
        from.iter()
            .filter(|line| !other.contains(line))
            .map(|line| line.chars().take(200).collect())
            .collect()
    };
    format!(
        "\n   only in the overlaid index: {:#?}\n   only in a full load: {:#?}",
        only(overlaid, loaded),
        only(loaded, overlaid)
    )
}

/// The files that are object files of the workspace now, with the UUID each
/// holds: what an edit may keep or change.
#[derive(Default)]
struct Tracked {
    files: Vec<(String, Option<String>)>,
    names: Names,
}

impl Tracked {
    fn of(generated: &Generated) -> Self {
        let mut tracked = Self::default();
        for entry in &generated.entries {
            if let Some(kind) = entry.kind {
                tracked
                    .names
                    .add(kind, &entry_value(generated, &entry.path));
            }
            tracked.files.push((entry.path.clone(), entry.uuid.clone()));
        }
        tracked
    }
}

fn entry_value(generated: &Generated, path: &str) -> opentide_core::json::Json {
    // The tree the entry's text reads as: what a later reference names.
    generated
        .entries
        .iter()
        .find(|entry| entry.path == path)
        .and_then(|entry| {
            let text = String::from_utf8(entry.bytes.clone()).ok()?;
            let document = node::load(opentide_core::strip_bom(&text)).ok()?;
            Some(opentide_core::json::Json::from_node(document.root_node()?))
        })
        .unwrap_or_default()
}

/// The folders a file may be written in or moved to.
fn folder(draw: &mut Draw<'_, '_>) -> String {
    let (_, folder) = draw.pick(&FAMILIES);
    match draw.below(8) {
        0 => format!("objects/{folder}/team"),
        1 => "detections".to_owned(),
        2 => "notes".to_owned(),
        _ => format!("objects/{folder}"),
    }
}

/// Writes `bytes` at `path` (from the root): the change a watcher reports.
fn write_file(fs: &MemoryFs, path: &str, bytes: Vec<u8>) -> Change {
    let target = absolute(path);
    let created = !fs.is_file(&target);
    fs.write(&target, bytes);
    if created {
        Change::created(target)
    } else {
        Change::changed(target)
    }
}

/// An object file written: an edit of one that was there, or a new one.
fn write_object(draw: &mut Draw<'_, '_>, fs: &MemoryFs, tracked: &mut Tracked) -> Change {
    let (family, folder_name) = draw.pick(&FAMILIES);
    let kind = match family {
        "rule" if draw.flip() => ObjectKind::RuleV1_0,
        "rule" => ObjectKind::RuleV1_1,
        "threat" => ObjectKind::ThreatV1_0,
        _ => ObjectKind::ObjectiveV1_0,
    };
    let mut value = linked(draw, kind, &tracked.names);
    let existing: Vec<(String, Option<String>)> = tracked
        .files
        .iter()
        .filter(|(path, _)| path.starts_with(&format!("objects/{folder_name}/")))
        .cloned()
        .collect();
    let (path, keep) = if !existing.is_empty() && draw.chance(2, 3) {
        draw.pick_ref(&existing).clone()
    } else {
        let stem = draw.slug();
        (format!("objects/{folder_name}/{stem}.yaml"), None)
    };
    // Most edits keep the object the file was.
    if let Some(uuid) = keep
        && draw.chance(3, 4)
    {
        set_uuid(&mut value, &uuid);
    }
    let uuid = uuid_of(&value);
    tracked.names.add(kind, &value);
    let bytes = valid_file_text(draw, kind, value);
    tracked.files.retain(|(known, _)| *known != path);
    tracked.files.push((path.clone(), uuid));
    write_file(fs, &path, bytes)
}

/// A file or a whole folder deleted.
fn delete(draw: &mut Draw<'_, '_>, fs: &MemoryFs, tracked: &Tracked) -> Vec<Change> {
    let target = if tracked.files.is_empty() || draw.chance(1, 6) {
        let (_, name) = draw.pick(&FAMILIES);
        absolute(&format!("objects/{name}"))
    } else {
        absolute(&draw.pick_ref(&tracked.files).0)
    };
    if fs.remove(&target) {
        vec![Change::deleted(target)]
    } else {
        Vec::new()
    }
}

/// A file moved to another folder or another name.
fn rename(draw: &mut Draw<'_, '_>, fs: &MemoryFs, tracked: &mut Tracked) -> Vec<Change> {
    let Some((from, _)) = tracked
        .files
        .get(draw.below(tracked.files.len().max(1)))
        .cloned()
    else {
        return Vec::new();
    };
    let name = format!("{}.yaml", draw.slug());
    let to = format!("{}/{name}", folder(draw));
    if !fs.rename(absolute(&from), absolute(&to)) {
        return Vec::new();
    }
    if let Some(slot) = tracked.files.iter_mut().find(|(path, _)| *path == from) {
        slot.0.clone_from(&to);
    }
    Change::renamed(absolute(&from), absolute(&to)).to_vec()
}

/// `paths.toml` pointed elsewhere, or broken.
fn paths(draw: &mut Draw<'_, '_>, fs: &MemoryFs) -> Change {
    let text = match draw.below(4) {
        0 => "[paths.objects]\nrule = \"detections/\"\n",
        1 => "[paths.objects]\nrule = \"objects/rules/\"\n",
        2 => "[paths.objects]\nrule = \"objects/rules/team/\"\n",
        _ => "[paths.objects\n",
    };
    write_file(fs, ".opentide/configurations/paths.toml", text.into())
}

/// A file that is not an object, in an object folder.
fn garbage(draw: &mut Draw<'_, '_>, fs: &MemoryFs, tracked: &mut Tracked) -> Change {
    let (_, name) = draw.pick(&FAMILIES);
    let path = format!("objects/{name}/{}.yaml", draw.slug());
    let bytes: Vec<u8> = match draw.below(4) {
        0 => b"metadata: [unclosed\n".to_vec(),
        1 => b"\xff\xfe".to_vec(),
        2 => Vec::new(),
        _ => render::toml(&config::lint(draw)).into_bytes(),
    };
    tracked.files.retain(|(known, _)| *known != path);
    tracked.files.push((path.clone(), None));
    write_file(fs, &path, bytes)
}

/// One edit of the workspace in `fs`: the changes a watcher would report.
fn edit(
    draw: &mut Draw<'_, '_>,
    fs: &MemoryFs,
    tracked: &mut Tracked,
    reach: &mut Reach,
) -> Vec<Change> {
    match draw.below(11) {
        0..=4 => {
            reach.mark("write");
            vec![write_object(draw, fs, tracked)]
        }
        5 | 6 => {
            let changes = delete(draw, fs, tracked);
            if !changes.is_empty() {
                reach.mark("delete");
            }
            changes
        }
        7 | 8 => {
            let changes = rename(draw, fs, tracked);
            if !changes.is_empty() {
                reach.mark("rename");
            }
            changes
        }
        9 => {
            reach.mark("paths");
            vec![paths(draw, fs)]
        }
        _ => {
            reach.mark("garbage");
            vec![garbage(draw, fs, tracked)]
        }
    }
}

/// After any sequence of edits the workspace invalidated in place is the one
/// a full load makes, and so are its editor findings; only the files an edit
/// names were read again; documents overlaid on an index give the index a
/// full load makes.
pub fn index_check(draw: &mut Draw<'_, '_>, generated: &Generated, reach: &mut Reach) {
    let fs = generated.fs();
    let Some(mut workspace) = generated::open(&fs) else {
        return;
    };
    reach.mark("opened");
    let mut tracked = Tracked::of(generated);
    for _ in 0..=draw.below(10) {
        let changes = edit(draw, &fs, &mut tracked, reach);
        if changes.is_empty() {
            continue;
        }
        fs.reset_reads();
        let Ok(done) = workspace.invalidate(&changes) else {
            // The configuration can no longer be read: a full load refuses too.
            check!(
                "index_refused",
                generated::open(&fs).is_none(),
                "index_refused: invalidate refused after {changes:?} and a full load opens"
            );
            return;
        };
        reach.mark(if done.full {
            "full"
        } else if done.configuration {
            "configuration"
        } else {
            "in-place"
        });
        if !done.full && !done.configuration {
            for read in fs.reads().keys() {
                check!(
                    "index_reads",
                    changes.iter().any(|change| read.starts_with(&change.path)),
                    "index_reads: {} was read again, not among {changes:?}",
                    read.display()
                );
            }
        }
        let Some(fresh) = generated::open(&fs) else {
            known::fail(
                "index_open",
                &format!(
                    "index_open: after {changes:?} invalidate succeeded and a full load does not open"
                ),
            );
            return;
        };
        let (incremental, full) = (whole(&workspace), whole(&fresh));
        check!(
            "index_incremental",
            incremental == full,
            "index_incremental: after {changes:?} the index differs from a full load at {}",
            first_difference(&incremental, &full)
        );
        // What the editor reports on a workspace kept warm is what it reports
        // on one loaded afresh.
        let (kept, loaded) = (
            keys(&workspace.editor_lint(None, None)),
            keys(&fresh.editor_lint(None, None)),
        );
        check!(
            "index_lint",
            kept == loaded,
            "index_lint: after {changes:?} the editor's findings differ from a full load's:\n   kept: {kept:?}\n   fresh: {loaded:?}"
        );
        // And what `validate` reports.
        let (kept, loaded) = (issues(&workspace), issues(&fresh));
        check!(
            "index_validate",
            kept == loaded,
            "index_validate: after {changes:?} validate's findings differ from a full load's:\n   only kept: {:?}\n   only fresh: {:?}",
            kept.iter()
                .filter(|key| !loaded.contains(key))
                .collect::<Vec<_>>(),
            loaded
                .iter()
                .filter(|key| !kept.contains(key))
                .collect::<Vec<_>>()
        );
    }
    overlay_check(draw, &fs, &workspace, reach);
}

/// A `validate` finding: its code, file, line and field.
type IssueKey = (String, Option<PathBuf>, Option<usize>, Vec<String>);

/// What `validate` reports on a workspace: each finding's code, file, line and
/// field, sorted.
fn issues(workspace: &Workspace) -> Vec<IssueKey> {
    let validation = workspace.validate(&ValidateOptions::default());
    let mut keys: Vec<_> = validation
        .report
        .issues
        .iter()
        .chain(&validation.report.warnings)
        .map(|issue| {
            (
                issue.code.clone(),
                issue.file_path.clone(),
                issue.yaml_line,
                issue.field_path.clone(),
            )
        })
        .collect();
    keys.sort();
    keys
}

/// The kind of object an overlay writes into the family: a rule is a rule of the newest revision.
fn overlay_kind(family: &str) -> ObjectKind {
    match family {
        "rule" => ObjectKind::RuleV1_1,
        "threat" => ObjectKind::ThreatV1_0,
        _ => ObjectKind::ObjectiveV1_0,
    }
}

/// Whether a file written at `path` is where a full load reads it: it is a file already, or its
/// folder is there.
fn has_a_place(fs: &MemoryFs, path: &Path) -> bool {
    fs.is_file(path) || path.parent().is_some_and(|dir| fs.is_dir(dir))
}

/// Whether every signal the objectives define is in the index once: the count of the signals the
/// objective files list is the index's.
fn signals_are_defined_once(index: &opentide_workspace::Index) -> bool {
    let defined: usize = index
        .objects
        .get("objective")
        .into_iter()
        .flat_map(|members| members.values())
        .filter_map(|object| {
            let root = object.document.root_node()?;
            let signals = root.get("objective")?.get("signals")?;
            Some(signals.items().map_or(0, |items| items.len()))
        })
        .sum();
    defined == index.signals.len()
}

/// Puts new documents in an index the way the in-flight preview does
/// (`Index::overlay`, `rebuild_signals`, `refresh_references`): the index is
/// then the one a full load of the written files makes.
fn overlay_check(
    draw: &mut Draw<'_, '_>,
    fs: &Arc<MemoryFs>,
    workspace: &Workspace,
    reach: &mut Reach,
) {
    let mut index: opentide_workspace::Index = (**workspace.index()).clone();
    // With a UUID used twice the index keeps one of them and an overlay says
    // nothing about which.
    // A UUID in two families is kept once in `file_paths`, by discovery order.
    let objects: usize = index.objects.values().map(|members| members.len()).sum();
    if !index.duplicates.is_empty() || index.file_paths.len() != objects {
        return;
    }
    let mut names = Names::default();
    for (family, members) in &index.objects {
        for object in members.values() {
            let kind = overlay_kind(family);
            if let Some(root) = object.document.root_node() {
                names.add(kind, &opentide_core::json::Json::from_node(root));
            }
        }
    }
    let existing: Vec<(String, String, PathBuf)> = index
        .objects
        .iter()
        .flat_map(|(family, members)| {
            members
                .values()
                .map(move |object| (family.clone(), object.uuid.clone(), object.path.clone()))
        })
        .collect();
    for _ in 0..=draw.below(3) {
        // `paths.toml` can point a family anywhere: a new file is found only
        // where the folders are the defaults.
        let defaults = !fs.is_file(&absolute(".opentide/configurations/paths.toml"));
        let new = defaults && (existing.is_empty() || draw.chance(1, 4));
        if !new && existing.is_empty() {
            continue;
        }
        let (family, uuid, path) = if new {
            // A new object: a UUID nothing holds, in a file of its own.
            let (family, folder_name) = draw.pick(&FAMILIES);
            let uuid = draw.uuid();
            if index.file_paths.contains_key(&uuid) {
                continue;
            }
            let path = absolute(&format!("objects/{folder_name}/{}.yaml", draw.slug()));
            // A new object goes in a file of its own: writing over another
            // object's file would take that object out of the folder.
            if fs.is_file(&path) {
                continue;
            }
            (family.to_owned(), uuid, path)
        } else {
            draw.pick_ref(&existing).clone()
        };
        let kind = overlay_kind(&family);
        let mut value = linked(draw, kind, &names);
        set_uuid(&mut value, &uuid);
        let bytes = valid_file_text(draw, kind, value);
        let Ok(text) = String::from_utf8(bytes.clone()) else {
            continue;
        };
        let Ok(document) = node::load(opentide_core::strip_bom(&text)) else {
            continue;
        };
        // A new file takes the place a full load finds it at.
        if !has_a_place(fs, &path) {
            continue;
        }
        fs.write(&path, bytes);
        reach.mark(if new { "overlay-new" } else { "overlay" });
        index.overlay(&family, &uuid, path, Arc::new(document));
    }
    index.rebuild_signals();
    index.refresh_references();
    let Some(fresh) = generated::open(fs) else {
        return;
    };
    // A signal two objectives define belongs to one of them, by the order the
    // files are read in: an overlay has no such order to follow.
    if !signals_are_defined_once(fresh.index()) {
        return;
    }
    let (overlaid, loaded) = (projection(&index), projection(fresh.index()));
    check!(
        "index_overlay",
        overlaid == loaded,
        "index_overlay: the overlaid index differs from a full load:{}",
        difference(&overlaid, &loaded)
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate::workspace::spread;

    /// What `target` reaches on `bytes`.
    fn reach_of(target: &'static str, bytes: &[u8]) -> Reach {
        // Tolerant, as the random runs are: a fault `known.toml` lists does
        // not stop the seeds being written or read.
        let _scope = known::Scope::enter(target, false);
        let mut u = Unstructured::new(bytes);
        let mut draw = Draw::new(&mut u);
        let workspace = generated::workspace(&mut draw);
        let mut reach = Reach::default();
        match target {
            "lint" => lint_check(&workspace, &mut reach),
            "fix" => fix_check(&workspace, &mut reach),
            _ => index_check(&mut draw, &workspace, &mut reach),
        }
        reach
    }

    /// The labels each target must reach on some input of the spread: a
    /// label no input reaches is a check that never runs.
    const LABELS: &[(&str, &[&str])] = &[
        (
            "lint",
            &[
                "opened",
                "refused",
                "filename-mismatch",
                "metadata",
                "recommended",
                "parse-error",
                "placeholder",
                "nested",
                "editor-compared",
                "per-file",
                "blocks",
                "block-finding",
            ],
        ),
        (
            "fix",
            &[
                "opened",
                "safe-edits",
                "planned",
                "planned-two-files",
                "fixed",
                "renamed",
                "shared-stem",
                "rename-skipped",
                "planned-bom",
                "planned-crlf",
                "own-exclusion",
                "shared-exclusion",
                "expired-exclusion",
                "invalid-exclusion",
                "exclusion-field",
                "exclusion-unsupported",
                "sigma-exclusion",
                "falco-exclusion",
                "yaral-exclusion",
            ],
        ),
        (
            "index",
            &[
                "opened",
                "write",
                "delete",
                "rename",
                "paths",
                "garbage",
                "in-place",
                "configuration",
                "overlay",
                "overlay-new",
            ],
        ),
    ];

    #[test]
    fn the_spread_reaches_every_check() {
        for (target, labels) in LABELS {
            let mut reached = Reach::default();
            for seed in 0..400 {
                for label in reach_of(target, &spread(seed)).labels() {
                    reached.mark(label);
                }
                if labels.iter().all(|label| reached.has(label)) {
                    break;
                }
            }
            for label in *labels {
                assert!(
                    reached.has(label),
                    "{target}: no input of the spread reaches `{label}` (reached: {:?})",
                    reached.labels().collect::<Vec<_>>()
                );
            }
        }
    }

    /// A seed is named for what it reaches: `<label>` or `<label>-<n>`.
    #[test]
    fn every_seed_reaches_what_its_name_says() {
        let mut seen = 0;
        for target in ["lint", "fix", "index"] {
            let dir = crate::saved::crate_dir().join("seeds").join(target);
            for file in crate::saved::files(&dir) {
                let name = file
                    .file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned();
                let label = name
                    .trim_end_matches(|c: char| c.is_ascii_digit())
                    .trim_end_matches('-');
                let bytes = std::fs::read(&file).unwrap_or_default();
                let reach = reach_of(target, &bytes);
                assert!(
                    reach.has(label),
                    "seeds/{target}/{name} does not reach `{label}` (reached: {:?})",
                    reach.labels().collect::<Vec<_>>()
                );
                seen += 1;
            }
        }
        assert!(seen > 0, "no seed found");
    }

    /// Writes the seeds: for each label of each target, the shortest prefix
    /// of the first input of the spread that reaches it. Run it when the
    /// generators change (`cargo test -p opentide-fuzz -- --ignored write_seeds`),
    /// and bump a target's format if the bytes it reads change.
    #[test]
    #[ignore = "writes seeds/ in the crate: run by hand"]
    fn write_seeds() {
        for (target, labels) in LABELS {
            let dir = crate::saved::crate_dir().join("seeds").join(target);
            std::fs::create_dir_all(&dir).expect("seeds folder");
            for file in crate::saved::files(&dir) {
                std::fs::remove_file(file).expect("old seed");
            }
            for label in *labels {
                let mut written = 0;
                for seed in 0..400 {
                    let bytes = spread(seed);
                    if !reach_of(target, &bytes).has(label) {
                        continue;
                    }
                    // The shortest prefix that still reaches it.
                    let mut length = 16;
                    while length < bytes.len() && !reach_of(target, &bytes[..length]).has(label) {
                        length += 16;
                    }
                    let name = if written == 0 {
                        (*label).to_owned()
                    } else {
                        format!("{label}-{written}")
                    };
                    std::fs::write(dir.join(name), &bytes[..length.min(bytes.len())])
                        .expect("a seed");
                    written += 1;
                    if written == 2 {
                        break;
                    }
                }
                assert!(written > 0, "{target}: nothing reaches `{label}`");
            }
        }
    }

    #[test]
    fn a_diff_applies_to_the_text_it_was_made_from_and_not_to_another() {
        let before = "a: 1\nb: 2\nc: 3\nd: 4\ne: 5\nf: 6\ng: 7\nh: 8\ni: 9\nj: 10\n";
        let after = "a: 1\nb: 2\nc: 3\nd: four\ne: 5\nf: 6\ng: 7\nh: 8\ni: 9\nj: 10\nk: 11\n";
        let diff = fix::unified_diff("x.yaml", before, after);
        assert_eq!(apply_diff(before, &diff).as_deref(), Ok(after));
        // Another text: the context or the removed line does not match.
        assert!(apply_diff("a: 1\nb: 2\nc: 3\nd: 5\n", &diff).is_err());
        // No change, no diff, and the diff of nothing applies to nothing.
        assert_eq!(fix::unified_diff("x.yaml", before, before), "");
        assert_eq!(apply_diff(before, ""), Ok(before.to_owned()));
        // A final line with no break, and `\r\n` line ends.
        for (b, a) in [
            ("a: 1\nb: 2", "a: 1\nb: 3"),
            ("a: 1\r\nb: 2\r\n", "a: 1\r\nb: 3\r\n"),
            ("", "a: 1\n"),
            ("a: 1\n", ""),
            ("a: 1\nb: 2\n", "a: 1\nb: 2"),
        ] {
            let diff = fix::unified_diff("x.yaml", b, a);
            assert_eq!(
                apply_diff(b, &diff).as_deref(),
                Ok(a),
                "{b:?} to {a:?}:\n{diff}"
            );
        }
    }

    #[test]
    fn a_diff_that_leads_elsewhere_is_caught() {
        let before = "a: 1\nb: 2\n";
        let diff = fix::unified_diff("x.yaml", before, "a: 1\nb: 3\n");
        // The diff applies, to the text it names; it is not the text of another edit.
        assert_ne!(apply_diff(before, &diff).as_deref(), Ok("a: 1\nb: 4\n"));
        assert!(apply_diff(before, "@@ -1,2 +1,2 @@\n a: 1\n-b: 9\n+b: 3\n").is_err());
        assert!(apply_diff(before, "not a diff\n").is_err());
    }

    #[test]
    fn a_byte_is_found_by_line_and_code_point() {
        let text = "a: é\nbé: x\n";
        assert_eq!(byte_at(text, 1, 1), Some(0));
        assert_eq!(byte_at(text, 1, 4), Some(3));
        assert_eq!(byte_at(text, 2, 3), Some("a: é\nbé".len()));
        assert_eq!(byte_at(text, 3, 1), Some(text.len()));
        assert_eq!(byte_at(text, 4, 1), None);
        assert_eq!(byte_at(text, 1, 0), None);
        // The end of the text is a place a replacement can end at.
        assert_eq!(byte_at("ab", 1, 3), Some(2));
    }

    /// #3313: a lone `\r` and a `\r\n` end a line for the position of a fix change.
    #[test]
    fn a_byte_is_found_on_lines_ending_in_cr() {
        let text = "a: é\rbé: x\r\nc: 1\r";
        assert_eq!(byte_at(text, 2, 3), Some("a: é\rbé".len()));
        assert_eq!(byte_at(text, 3, 1), Some("a: é\rbé: x\r\n".len()));
        assert_eq!(byte_at(text, 3, 5), Some("a: é\rbé: x\r\nc: 1".len()));
        assert_eq!(byte_at(text, 4, 1), Some(text.len()));
        assert_eq!(byte_at(text, 5, 1), None);
        // Past a line's content is no place, the break included.
        assert_eq!(byte_at(text, 1, 6), None);
    }

    #[test]
    fn two_projections_that_differ_are_told_apart_and_named() {
        let mut one = opentide_workspace::Index::default();
        let two = opentide_workspace::Index::default();
        one.file_paths
            .insert("u".to_owned(), PathBuf::from("/ws/objects/rules/a.yaml"));
        let (left, right) = (projection(&one), projection(&two));
        assert_ne!(left, right);
        let told = difference(&left, &right);
        assert!(
            told.contains("a.yaml") && told.contains("only in a full load: []"),
            "{told}"
        );
        assert_eq!(
            projection(&two),
            projection(&opentide_workspace::Index::default())
        );
    }

    /// The workspaces of the spread that open, each with its generated form.
    fn spread_workspaces(
        seeds: std::ops::Range<u32>,
    ) -> Vec<(Generated, Arc<MemoryFs>, Workspace)> {
        seeds
            .filter_map(|seed| {
                let bytes = spread(seed);
                let mut u = Unstructured::new(&bytes);
                let mut draw = Draw::new(&mut u);
                let generated = generated::workspace(&mut draw);
                let fs = generated.fs();
                let workspace = generated::open(&fs)?;
                Some((generated, fs, workspace))
            })
            .collect()
    }

    #[test]
    fn the_keys_of_findings_are_their_places_sorted() {
        let mut checked = 0;
        for (_, _, workspace) in spread_workspaces(0..60) {
            let report = run_lint(&workspace);
            let got = keys(&report.findings);
            assert_eq!(got.len(), report.findings.len());
            assert!(got.windows(2).all(|pair| pair[0] <= pair[1]), "{got:?}");
            for finding in &report.findings {
                // What a finding is keyed by: its code, file, line and severity, as it says them.
                let wanted = (
                    finding.code().to_owned(),
                    finding.path().to_owned(),
                    finding.entry.yaml_line,
                    finding.entry.severity.clone(),
                );
                assert_eq!(key(finding), wanted);
                assert!(got.contains(&wanted), "{wanted:?}");
                assert!(!wanted.0.is_empty() && !wanted.1.is_empty(), "{wanted:?}");
                // Paths are shown from the working directory, which is the workspace root.
                assert!(wanted.1.starts_with("objects/"), "{wanted:?}");
            }
            if got.len() >= 2 {
                checked += 1;
            }
        }
        assert!(checked > 0, "no workspace of the spread has two findings");
    }

    #[test]
    fn the_issues_of_a_workspace_are_what_validate_reports_sorted() {
        let mut checked = 0;
        for (_, _, workspace) in spread_workspaces(0..60) {
            let validation = workspace.validate(&ValidateOptions::default());
            let want = validation.report.issues.len() + validation.report.warnings.len();
            let got = issues(&workspace);
            assert_eq!(got.len(), want);
            assert!(got.windows(2).all(|pair| pair[0] <= pair[1]), "{got:?}");
            if want > 0 {
                checked += 1;
                for issue in validation
                    .report
                    .issues
                    .iter()
                    .chain(&validation.report.warnings)
                {
                    assert!(
                        got.iter().any(|(code, ..)| *code == issue.code),
                        "{}",
                        issue.code
                    );
                }
            }
        }
        assert!(checked > 0, "no workspace of the spread has a finding");
    }

    #[test]
    fn lines_keep_their_breaks_whatever_they_are() {
        assert_eq!(
            lines_keeping_breaks("a\r\nb\rc\nd"),
            ["a\r\n", "b\r", "c\n", "d"]
        );
        assert_eq!(lines_keeping_breaks("\r\n\r\n"), ["\r\n", "\r\n"]);
        assert_eq!(lines_keeping_breaks("x\n"), ["x\n"]);
        assert_eq!(lines_keeping_breaks("é\r\nü"), ["é\r\n", "ü"]);
        assert!(lines_keeping_breaks("").is_empty());
    }

    #[test]
    fn the_first_difference_names_the_line_and_both_sides() {
        assert_eq!(
            first_difference("a\nb\nc", "a\nX\nc"),
            "line 2:\n   incremental: Some(\"b\")\n   full load:   Some(\"X\")"
        );
        assert_eq!(
            first_difference("a\nb", "a"),
            "line 2:\n   incremental: Some(\"b\")\n   full load:   None"
        );
        assert_eq!(
            first_difference("same", "same"),
            "line 2:\n   incremental: None\n   full load:   None"
        );
    }

    /// Every file under `dir`, with its text.
    fn files_under(fs: &MemoryFs, dir: &Path, into: &mut Vec<(PathBuf, String)>) {
        for entry in fs.read_dir(dir).unwrap_or_default() {
            let path = dir.join(&entry.name);
            if fs.is_dir(&path) {
                files_under(fs, &path, into);
            } else if let Ok(bytes) = fs.read(&path) {
                into.push((path, String::from_utf8_lossy(&bytes).into_owned()));
            }
        }
    }

    /// An overlay writes each object as a file of its own family: a rule's file is a rule.
    #[test]
    fn an_overlay_writes_each_family_its_own_kind_of_object() {
        let mut overlaid = 0;
        for seed in 0..120u32 {
            let bytes = spread(seed);
            let mut u = Unstructured::new(&bytes);
            let mut draw = Draw::new(&mut u);
            let generated = generated::workspace(&mut draw);
            let fs = generated.fs();
            let Some(workspace) = generated::open(&fs) else {
                continue;
            };
            let mut reach = Reach::default();
            let mut written = Vec::new();
            overlay_check(&mut draw, &fs, &workspace, &mut reach);
            files_under(&fs, Path::new(ROOT), &mut written);
            if reach.has("overlay") {
                overlaid += 1;
            }
            for (path, text) in &written {
                let path = path.to_string_lossy();
                if path.contains("/objects/rules/") && reach.has("overlay") {
                    assert!(!text.contains("objective::1.0"), "{path}: {text}");
                }
                if path.contains("/objects/objectives/") && reach.has("overlay") {
                    assert!(!text.contains("rule::1.1"), "{path}: {text}");
                }
            }
        }
        assert!(overlaid > 0, "no input of the spread overlays an object");
    }

    #[test]
    fn the_lint_options_name_the_workspace_as_the_working_directory() {
        let fix = fix_options();
        assert!(fix.fix);
        assert_eq!(fix.cwd, PathBuf::from(ROOT));
        // A plain run does not fix and is rooted in the same place.
        let plain = lint_options();
        assert!(!plain.fix);
        assert_eq!(plain.cwd, fix.cwd);
    }

    #[test]
    fn an_overlay_writes_each_family_its_own_kind() {
        assert_eq!(overlay_kind("rule"), ObjectKind::RuleV1_1);
        assert_eq!(overlay_kind("threat"), ObjectKind::ThreatV1_0);
        assert_eq!(overlay_kind("objective"), ObjectKind::ObjectiveV1_0);
        assert_eq!(overlay_kind("anything else"), ObjectKind::ObjectiveV1_0);
    }

    #[test]
    fn a_new_file_has_a_place_where_it_is_or_its_folder_is() {
        let fs = MemoryFs::new();
        fs.create_dir("/w/objects/rules");
        fs.write("/w/objects/rules/a.yaml", "x");
        assert!(
            has_a_place(&fs, Path::new("/w/objects/rules/a.yaml")),
            "a file that is there"
        );
        assert!(
            has_a_place(&fs, Path::new("/w/objects/rules/new.yaml")),
            "a new file in a folder"
        );
        assert!(
            !has_a_place(&fs, Path::new("/w/objects/missing/new.yaml")),
            "its folder is not there"
        );
        assert!(!has_a_place(&fs, Path::new("")), "no folder at all");
    }

    #[test]
    fn the_signals_of_the_objectives_are_counted_against_the_index() {
        let (mut once, mut other) = (0, 0);
        for (_, _, workspace) in spread_workspaces(0..200) {
            if signals_are_defined_once(workspace.index()) {
                once += 1;
            } else {
                other += 1;
            }
        }
        assert!(
            once > 0,
            "no workspace of the spread defines each signal once"
        );
        assert!(
            other > 0,
            "no workspace of the spread defines a signal twice"
        );
        // A signal is defined twice only by an input made to (4 of 200 workspaces of the spread).
        assert!(
            once > other * 10,
            "{once} define each signal once, {other} do not"
        );
    }

    /// The message `known::fail` panics with, when `f` fails a check.
    fn failure_of(f: impl FnOnce() + std::panic::UnwindSafe) -> Option<String> {
        let _scope = known::Scope::enter("lint", true);
        std::panic::catch_unwind(f).err().map(|payload| {
            payload
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| payload.downcast_ref::<&str>().map(|s| (*s).to_owned()))
                .unwrap_or_default()
        })
    }

    /// A report with findings, and the filesystem it was made over.
    fn report_with_findings() -> (Arc<MemoryFs>, opentide_workspace::lint::LintReport) {
        for (_, fs, workspace) in spread_workspaces(0..200) {
            let report = run_lint(&workspace);
            if report.findings.iter().any(|f| f.entry.yaml_line.is_some()) {
                return (fs, report);
            }
        }
        panic!("no workspace of the spread has a finding on a line");
    }

    #[test]
    fn the_findings_of_a_real_run_pass_and_a_report_that_is_wrong_is_refused() {
        let (fs, report) = report_with_findings();
        assert_eq!(failure_of(|| findings_check(&fs, &report)), None);
        let mut bad_exit = report.clone();
        bad_exit.exit_code = 2;
        let failed = failure_of(|| findings_check(&fs, &bad_exit)).expect("refused");
        assert!(failed.contains("lint_exit"), "{failed}");
        let mut no_message = report.clone();
        no_message.findings[0].entry.message.clear();
        let failed = failure_of(|| findings_check(&fs, &no_message)).expect("refused");
        assert!(failed.contains("lint_finding:"), "{failed}");
        for path in ["/etc/x.yaml", "objects/../x.yaml"] {
            let mut leaves = report.clone();
            leaves.findings[0].entry.path = path.to_owned();
            let failed = failure_of(|| findings_check(&fs, &leaves)).expect("refused");
            assert!(failed.contains("lint_finding_path"), "{path}: {failed}");
        }
    }

    #[test]
    fn a_finding_is_on_a_line_the_file_has_and_not_past_its_end() {
        let (_, report) = report_with_findings();
        let fs = MemoryFs::new();
        fs.create_dir("/ws/objects/rules");
        // Two breaks split the bytes in three; `lines` is that and one more.
        fs.write("/ws/objects/rules/a.yaml", "a: 1\nb: 2\n");
        let at = |line: usize| {
            let mut one = report.clone();
            one.findings.truncate(1);
            one.findings[0].entry.path = "objects/rules/a.yaml".to_owned();
            one.findings[0].entry.yaml_line = Some(line);
            one.exit_code = 0;
            failure_of(|| findings_check(&fs, &one))
        };
        assert_eq!(at(0), None);
        assert_eq!(at(1), None);
        assert_eq!(at(2), None);
        assert_eq!(at(3), None);
        let failed = at(4).expect("a line past the end is refused");
        assert!(failed.contains("lint_finding_line"), "{failed}");
        assert!(failed.contains("line 4 of 4"), "{failed}");
    }

    #[test]
    fn a_planned_file_made_from_other_text_than_the_file_holds_is_refused() {
        let fs = MemoryFs::new();
        fs.create_dir("/ws/objects/rules");
        fs.write("/ws/objects/rules/a.yaml", "a: 1\n");
        let plan = fix::FixPlan::default();
        let path = Path::new("/ws/objects/rules/a.yaml");
        let file = |before: &str, after: &str| opentide_workspace::fix::PlannedFile {
            path: "objects/rules/a.yaml".to_owned(),
            before: before.to_owned(),
            after: after.to_owned(),
        };
        // The file it was made from, and a result that parses: accepted.
        assert_eq!(
            failure_of(|| planned_file_check(&fs, &plan, path, &file("a: 1\n", "a: 1\n"))),
            None
        );
        let failed = failure_of(|| planned_file_check(&fs, &plan, path, &file("a: 2\n", "a: 2\n")))
            .expect("other text");
        assert!(failed.contains("fix_plan_text"), "{failed}");
        let failed = failure_of(|| {
            planned_file_check(&fs, &plan, Path::new("/ws/missing.yaml"), &file("", ""));
        })
        .expect("unreadable");
        assert!(failed.contains("planned and unreadable"), "{failed}");
        let failed =
            failure_of(|| planned_file_check(&fs, &plan, path, &file("a: 1\n", "\u{feff}a: 1\n")))
                .expect("a byte-order mark added");
        assert!(failed.contains("fix_bom"), "{failed}");
        let failed =
            failure_of(|| planned_file_check(&fs, &plan, path, &file("a: 1\n", "a: [1\n")))
                .expect("does not parse");
        assert!(failed.contains("fix_parses"), "{failed}");
    }

    /// The arm `garbage` takes on `bytes`: the draws before it, replayed.
    fn garbage_arm(bytes: &[u8]) -> usize {
        let mut u = Unstructured::new(bytes);
        let mut draw = Draw::new(&mut u);
        let _ = draw.pick(&FAMILIES);
        let _ = draw.slug();
        draw.below(4)
    }

    #[test]
    fn garbage_in_an_object_folder_is_the_kind_its_draw_names() {
        let mut arms = [0usize; 4];
        for seed in 0..300 {
            let bytes = spread(seed);
            let arm = garbage_arm(&bytes);
            arms[arm] += 1;
            let mut u = Unstructured::new(&bytes);
            let fs = MemoryFs::new();
            let mut tracked = Tracked::default();
            garbage(&mut Draw::new(&mut u), &fs, &mut tracked);
            let (path, _) = tracked.files.last().expect("the file is tracked");
            let written = fs.read(&absolute(path)).expect("the file is written");
            match arm {
                0 => assert_eq!(written, b"metadata: [unclosed\n", "seed {seed}"),
                1 => assert_eq!(written, b"\xff\xfe", "seed {seed}"),
                2 => assert_eq!(written, b"", "seed {seed}"),
                _ => assert!(
                    written != b"metadata: [unclosed\n" && written != b"\xff\xfe",
                    "seed {seed}"
                ),
            }
        }
        assert!(arms.iter().all(|n| *n > 0), "{arms:?}");
    }

    #[test]
    fn a_file_written_twice_over_one_path_is_tracked_once() {
        let bytes = spread(5);
        let fs = MemoryFs::new();
        let mut tracked = Tracked::default();
        for _ in 0..2 {
            let mut u = Unstructured::new(&bytes);
            garbage(&mut Draw::new(&mut u), &fs, &mut tracked);
        }
        assert_eq!(tracked.files.len(), 1, "{:?}", tracked.files);
        // Another path is kept beside it.
        tracked
            .files
            .push(("objects/rules/other.yaml".to_owned(), None));
        let mut u = Unstructured::new(&bytes);
        garbage(&mut Draw::new(&mut u), &fs, &mut tracked);
        assert_eq!(tracked.files.len(), 2);
    }

    #[test]
    fn a_plan_is_written_once_and_a_plan_that_cannot_be_written_is_reported() {
        let path = PathBuf::from("/ws/objects/rules/a.yaml");
        let mut plan = fix::FixPlan::default();
        plan.files.insert(
            path.clone(),
            opentide_workspace::fix::PlannedFile {
                path: "objects/rules/a.yaml".to_owned(),
                before: "a: 1\n".to_owned(),
                after: "a: 2\n".to_owned(),
            },
        );
        let fs = MemoryFs::new();
        fs.create_dir("/ws/objects/rules");
        fs.write(&path, "a: 1\n");
        assert_eq!(failure_of(|| write_check(&fs, &plan)), None);
        assert_eq!(text_of(&fs, &path).as_deref(), Some("a: 2\n"));
        // The file changed since the plan was made: the write is refused, and the check says so.
        let fs = MemoryFs::new();
        fs.create_dir("/ws/objects/rules");
        fs.write(&path, "a: 9\n");
        let failed = failure_of(|| write_check(&fs, &plan)).expect("a refused write");
        assert!(failed.contains("fix_write"), "{failed}");
        assert_eq!(text_of(&fs, &path).as_deref(), Some("a: 9\n"));
    }

    /// The text `paths` writes for each of its four draws.
    #[test]
    fn paths_toml_is_pointed_elsewhere_or_broken_as_the_draw_says() {
        let written = |byte: u8| {
            let fs = MemoryFs::new();
            fs.create_dir("/ws/.opentide/configurations");
            let bytes = [byte];
            let mut u = Unstructured::new(&bytes);
            let _ = paths(&mut Draw::new(&mut u), &fs);
            text_of(&fs, &absolute(".opentide/configurations/paths.toml")).expect("paths.toml")
        };
        assert_eq!(written(0), "[paths.objects]\nrule = \"detections/\"\n");
        assert_eq!(written(1), "[paths.objects]\nrule = \"objects/rules/\"\n");
        assert_eq!(
            written(2),
            "[paths.objects]\nrule = \"objects/rules/team/\"\n"
        );
        assert_eq!(written(3), "[paths.objects\n");
    }

    /// `block-finding` is a workspace whose files have findings, and `fixed` one that `--fix`
    /// changes: a workspace that is clean in either way does not reach them.
    #[test]
    fn a_clean_workspace_reaches_neither_a_block_finding_nor_a_fix() {
        let (mut clean_blocks, mut finding_blocks, mut unfixed, mut fixed) = (0, 0, 0, 0);
        for seed in 0..400 {
            let bytes = spread(seed);
            let lint = reach_of("lint", &bytes);
            if lint.has("blocks") {
                if lint.has("block-finding") {
                    finding_blocks += 1;
                } else {
                    clean_blocks += 1;
                }
            }
            let fix = reach_of("fix", &bytes);
            if fix.has("opened") {
                if fix.has("fixed") {
                    fixed += 1;
                } else {
                    unfixed += 1;
                }
            }
            if [finding_blocks, clean_blocks, fixed, unfixed]
                .iter()
                .all(|n| *n > 0)
            {
                break;
            }
        }
        assert!(
            finding_blocks > 0 && clean_blocks > 0,
            "{finding_blocks} {clean_blocks}"
        );
        assert!(fixed > 0 && unfixed > 0, "{fixed} {unfixed}");
    }
}
