//! `cargo xtask lsp parity --corpus faults`: the language server's published
//! diagnostics against `validate`'s findings (UC-2.6, #821).
//!
//! For each fault kind of `tests/corpora/faults.toml` that `opentide
//! validate` reports (its command is `validate` alone), the kind is applied
//! to a copy of the clean workspace, written to a scratch folder and:
//!
//! - validated by `opentide-workspace` (`validate --file` on the files the
//!   editor opens, the queries check off: the editor runs its own query
//!   analysis); a configuration that does not resolve stops `validate`, and
//!   the editor then checks no object either;
//! - served by `opentide-lsp` in this process ([`opentide_lsp::MessageSession`]),
//!   with the folder as its root, every object file that has a finding (and
//!   every target) opened.
//!
//! What the editor shows is `validate`'s findings, its queries check on the
//! query engines included, and lint's file name and metadata findings on the
//! same files (`lint::lint_file`, run here file by file: KG-03 and KG-05,
//! #926). Per file, the multiset of `(code, severity, range)` must be equal:
//! the range is the 1-based line and code-point columns (end exclusive)
//! converted here to LSP's 0-based lines and UTF-16 columns. For a
//! configuration file only the start line is compared: the two sides place
//! the columns differently. The editor may show more of the engine's own
//! analysis of the text than `validate` reports, which is taken out for the
//! codes `EDITOR_ONLY` lists and for no other. The platform blocks are not taken out of either side (UC-2.6, #821):
//! the editor has no check of its own on them, so a server that published
//! them fails the run, as does any other difference.
//!
//! A run that compares nothing is not a pass: a kind with no finding on
//! either side fails unless `NO_FINDING` lists it, as does a listed kind
//! that has one; a workspace that cannot be opened and a file the server does
//! not answer for are errors.

use crate::corpus::cli::{Scratch, corpora_dir, load_catalogue, write_workspace};
use crate::corpus::faults::{self, Kind};
use crate::corpus::generate;
use anyhow::{Context, Result, bail};
use clap::{Subcommand, ValueEnum};
use opentide_schema::configuration::lints::CATALOGUE;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

/// One finding as both sides are compared: code, severity, and the range
/// `(line, character)` to `(line, character)` in LSP's coordinates.
type Key = (String, String, (u32, u32), (u32, u32));

/// Why a fault kind has no finding to compare.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Silent {
    /// A known gap: nothing reports the fault.
    Gap,
    /// `validate`'s compile check reports it, which the editor does not run.
    Compile,
    /// The workspace cannot be opened, so nothing is checked.
    Unopenable,
}

/// The fault kinds with no finding to compare. The list is exact.
const NO_FINDING: &[(&str, Silent)] = &[
    ("gap-reviewed-in-future", Silent::Gap),
    ("gap-rule-status-unchecked", Silent::Gap),
    ("gap-unknown-block-tenant", Silent::Gap),
    ("gap-extra-configuration-file", Silent::Gap),
    ("compile-invalid-value-suppression", Silent::Compile),
    ("compile-missing-field-grouping", Silent::Compile),
    ("compile-empty-block-response", Silent::Compile),
    ("compile-failed-elastic-severity", Silent::Gap),
    ("config-retired-file", Silent::Unopenable),
    ("config-parse-visibility", Silent::Unopenable),
];

/// `lsp` commands.
#[derive(Subcommand)]
pub enum Cmd {
    /// For each fault kind `opentide validate` reports, the language server's
    /// published diagnostics must equal validate's findings, with lint's file
    /// name and metadata findings, file by file: codes, severities and ranges
    /// (code points converted to UTF-16)
    Parity {
        /// The one corpus there is
        #[arg(long, value_enum)]
        corpus: Corpus,
        /// Only these fault kinds
        #[arg(long, value_name = "ID", value_delimiter = ',')]
        only: Option<Vec<String>>,
        /// Keep the workspaces in DIR, which must not exist
        #[arg(long, value_name = "DIR")]
        keep: Option<PathBuf>,
    },
}

/// The workspaces compared.
#[derive(Clone, Copy, ValueEnum)]
pub enum Corpus {
    /// Each fault kind alone
    Faults,
}

/// Runs `lsp <command>`; the process exit status.
pub fn run(command: &Cmd) -> Result<u8> {
    let Cmd::Parity { only, keep, .. } = command;
    let only: Option<BTreeSet<String>> = only.as_ref().map(|ids| ids.iter().cloned().collect());
    parity(only.as_ref(), keep.clone())
}

/// Whether `kind` is what `opentide validate` alone reports.
fn compared(kind: &Kind) -> Result<(), String> {
    if kind.command != ["validate"] {
        return Err(format!("its command is `{}`", kind.command.join(" ")));
    }
    if !kind.env.is_empty() {
        return Err("it runs with its own environment".to_owned());
    }
    Ok(())
}

fn parity(only: Option<&BTreeSet<String>>, keep: Option<PathBuf>) -> Result<u8> {
    let catalogue = load_catalogue(&corpora_dir().join("faults.toml"))?;
    if let Some(only) = only {
        for id in only {
            if catalogue.kind(id).is_none() {
                bail!("--only: no fault kind `{id}`");
            }
        }
    }
    let base = generate::generate(&catalogue.base.options()?);
    let guard = Scratch::new("opentide-lsp-parity-", keep.as_deref())?;
    let scratch = guard.path.clone();
    let started = Instant::now();
    let (mut passed, mut failed, mut skipped) = (0usize, 0usize, 0usize);
    let mut findings = 0usize;
    let mut selected = Vec::new();
    for kind in &catalogue.kinds {
        if only.is_some_and(|only| !only.contains(&kind.id)) {
            continue;
        }
        if let Err(why) = compared(kind) {
            skipped += 1;
            if only.is_some() {
                println!("skip {:<48} {why}", kind.id);
            }
            continue;
        }
        selected.push(kind);
    }
    // Each kind is its own workspace and its own in-process server: they run
    // on every core, and are reported in the catalogue's order (#841).
    let outcomes = crate::parallel::in_order(&selected, |kind| -> Result<(usize, Vec<String>)> {
        let mut workspace = base.clone();
        let targets = faults::select(&workspace, kind, &BTreeSet::new())?;
        let target_paths = faults::apply(&mut workspace, kind, &targets)?;
        let dir = scratch.join(&kind.id);
        write_workspace(&workspace, &dir)?;
        let dir = dunce::canonicalize(&dir)
            .with_context(|| format!("cannot resolve {}", dir.display()))?;
        compare_kind(&kind.id, &dir, &target_paths)
    });
    for (kind, outcome) in selected.iter().zip(outcomes) {
        let (count, mut problems) = outcome?;
        findings += count;
        problems.extend(silence(&kind.id, count));
        if problems.is_empty() {
            passed += 1;
            println!("ok   {:<48} {count} finding(s)", kind.id);
        } else {
            failed += 1;
            println!("FAIL {:<48} {count} finding(s)", kind.id);
            for problem in &problems {
                println!("       - {problem}");
            }
        }
    }
    println!(
        "lsp parity --corpus faults: {passed} kinds equal, {failed} differ, {skipped} not \
         compared (not `validate` alone), {findings} findings compared, in {:.1} s",
        started.elapsed().as_secs_f64()
    );
    Ok(u8::from(failed > 0))
}

/// What is wrong with `kind` comparing `count` findings, by [`NO_FINDING`].
fn silence(kind: &str, count: usize) -> Option<String> {
    let listed = NO_FINDING.iter().any(|(id, _)| *id == kind);
    match (listed, count) {
        (false, 0) => Some("no finding was compared, and NO_FINDING does not list it".to_owned()),
        (true, 1..) => Some("NO_FINDING lists it, and it has findings".to_owned()),
        _ => None,
    }
}

/// `validate`'s findings on the workspace at `dir`, by file (absolute):
/// every object, or the `files` (`--file`) when some are named, as the
/// editor runs it on its open documents. An error when the configuration does
/// not resolve (`validate` stops; the editor checks no object).
type ByFile = BTreeMap<PathBuf, Vec<opentide_workspace::Diagnostic>>;

fn validate(dir: &Path, files: &[PathBuf]) -> Result<ByFile> {
    use opentide_workspace::validate::{Options, Selection};
    use opentide_workspace::{OsFs, RootOptions, Workspace};
    let workspace = Workspace::open(
        Arc::new(OsFs),
        opentide_workspace::Options {
            roots: RootOptions {
                repo: Some(dir.to_path_buf()),
                cwd: dir.to_path_buf(),
                ..RootOptions::default()
            },
        },
    )
    .map_err(|error| anyhow::anyhow!("cannot open {}: {error}", dir.display()))?;
    let selection = Selection {
        files: files.iter().map(|f| f.display().to_string()).collect(),
        ..Selection::default()
    };
    let run = workspace.validate(&Options {
        selection: (!files.is_empty()).then_some(&selection),
        query_check: Some(&opentide_cli::queries::EngineQueries),
        ..Options::default()
    });
    let mut by_file: ByFile = BTreeMap::new();
    for finding in run.report.issues.into_iter().chain(run.report.warnings) {
        if let Some(file) = finding.file_path.clone() {
            by_file.entry(file).or_default().push(finding);
        }
    }
    // Lint's file name and metadata findings on each file the editor opens,
    // with the workspace's `lint.toml`: one `lint_file` per file.
    if let Ok(config) = opentide_schema::configuration::lint::parse_lint_config(
        workspace.configuration().resolved.get("lint"),
    ) {
        for file in files {
            let found = workspace.lint_file(&config, file, None);
            for finding in found {
                let file = finding.diagnostic.file_path.clone().unwrap_or(file.clone());
                by_file.entry(file).or_default().push(finding.diagnostic);
            }
        }
    }
    Ok(by_file)
}

/// The UTF-16 offset of the code-point column `column` (from 1) of `line`,
/// the line's end when it is past it: the line's prefix of that many code
/// points, encoded as UTF-16 by the standard library and counted.
fn utf16(line: &str, column: usize) -> u32 {
    let prefix = line
        .char_indices()
        .nth(column.saturating_sub(1))
        .and_then(|(at, _)| line.split_at_checked(at))
        .map_or(line, |(prefix, _)| prefix);
    u32::try_from(prefix.encode_utf16().count()).unwrap_or(u32::MAX)
}

/// A `validate` finding in LSP's coordinates, computed here, apart from the
/// server's own conversion (`opentide-lsp`'s `checks::finding_range`). The
/// placement of a finding that lacks a line or an end is the contract
/// `docs/engine/EDITORS.md` states ("Tide diagnostics"), which both follow: a
/// finding without a line is at the start of the file; one with a column
/// and no end column on its own line is a point; otherwise a missing end
/// column is the end line's end.
fn expected(text: &str, finding: &opentide_workspace::Diagnostic) -> Key {
    let lines: Vec<&str> = text
        .split('\n')
        .map(|line| line.strip_suffix('\r').unwrap_or(line))
        .collect();
    let at = |line: usize| lines.get(line.saturating_sub(1)).copied().unwrap_or("");
    let severity = match finding.severity {
        opentide_workspace::Severity::Error => "error",
        opentide_workspace::Severity::Warning => "warning",
        opentide_workspace::Severity::Info => "hint",
        _ => "information",
    };
    let range = match finding.line.filter(|line| *line > 0) {
        None => ((0, 0), (0, 0)),
        Some(line) => {
            let end_line = finding.end_line.unwrap_or(line).max(line);
            let start = utf16(at(line), finding.column.unwrap_or(1));
            let end = match (finding.column, finding.end_column) {
                (_, Some(end)) => utf16(at(end_line), end),
                (Some(_), None) if end_line == line => start,
                _ => utf16(at(end_line), usize::MAX),
            };
            let l = |n: usize| u32::try_from(n - 1).unwrap_or(u32::MAX);
            ((l(line), start), (l(end_line), end))
        }
    };
    (finding.code.clone(), severity.to_owned(), range.0, range.1)
}

fn key_of(diagnostic: &Value) -> Key {
    let position = |p: &Value| {
        (
            u32::try_from(p["line"].as_u64().unwrap_or(0)).unwrap_or(u32::MAX),
            u32::try_from(p["character"].as_u64().unwrap_or(0)).unwrap_or(u32::MAX),
        )
    };
    let severity = match diagnostic["severity"].as_u64() {
        Some(1) => "error",
        Some(2) => "warning",
        Some(3) => "information",
        _ => "hint",
    };
    (
        diagnostic["code"].as_str().unwrap_or("").to_owned(),
        severity.to_owned(),
        position(&diagnostic["range"]["start"]),
        position(&diagnostic["range"]["end"]),
    )
}

/// The queries of `text`, analysed by the engine on their own, which the
/// server adds to `validate`'s findings (`validate`'s own queries check
/// covers them in UC-2.5). The object's platform blocks are not among them:
/// the editor has no check of its own on those (UC-2.6, #821), and
/// [`block_own`] holds the server to it.
fn engine_own(path: &Path, text: &str) -> Vec<Key> {
    let host = opentide_analysis::MemoryWorkspace {
        files: vec![(path.display().to_string(), text.to_owned())],
    };
    let response = opentide_analysis::analyze(
        &host,
        opentide_analysis::AnalyzeRequest {
            uri: path.display().to_string(),
            language: opentide_analysis::LanguageId::TideYaml,
            text: text.to_owned(),
        },
    );
    response
        .diagnostics
        .iter()
        .map(|d| key_of(&serde_json::to_value(lsp_shape(d)).unwrap_or(Value::Null)))
        .collect()
}

fn lsp_shape(d: &opentide_core::Diagnostic) -> Value {
    let severity = match d.severity {
        opentide_core::Severity::Error => 1,
        opentide_core::Severity::Warning => 2,
        // A lint's note is a Hint (specs/linting.md, "Levels").
        opentide_core::Severity::Information if CATALOGUE.lint(&d.code).is_some() => 4,
        opentide_core::Severity::Information => 3,
        opentide_core::Severity::Hint => 4,
    };
    json!({
        "code": d.code,
        "severity": severity,
        "range": {
            "start": { "line": d.range.start.line, "character": d.range.start.character },
            "end": { "line": d.range.end.line, "character": d.range.end.character },
        },
    })
}

/// What the engine reports on the platform blocks of `text`
/// (`opentide lint`'s advisories and the Sysdig block's own): nothing the
/// server may publish, since `validate` reports a block's constraints as the
/// object's schema check and the editor would then show one fault twice
/// (UC-2.6, #821). It is subtracted from neither side.
fn block_own(path: &Path, text: &str) -> Vec<Key> {
    let host = opentide_analysis::MemoryWorkspace {
        files: vec![(path.display().to_string(), text.to_owned())],
    };
    opentide_analysis::analyze_blocks(&host, text)
        .iter()
        .map(|d| key_of(&serde_json::to_value(lsp_shape(d)).unwrap_or(Value::Null)))
        .collect()
}

/// Which of [`block_own`]'s findings the server published for the file
/// (`published`) beyond what `validate` reports there (`validated`): none,
/// for a server that publishes `validate`'s findings. A block finding that
/// `validate` also reports, at the same place, under the same code (lint's
/// engine-worded `graylog_overlapping_window` and validate's advisory) is
/// the server's only when it shows up more often than `validate` has it.
fn published_blocks(path: &Path, text: &str, published: &[Key], validated: &[Key]) -> Vec<Key> {
    let count = |keys: &[Key], key: &Key| keys.iter().filter(|k| *k == key).count();
    block_own(path, text)
        .into_iter()
        .filter(|key| count(published, key) > count(validated, key))
        .collect()
}

/// The server's answer to the diagnostic request `id` among `messages`: an
/// error when there is none, or it holds no list of diagnostics.
fn answered(messages: &[Value], id: u64, file: &Path) -> Result<Vec<Value>> {
    messages
        .iter()
        .find(|message| message["id"] == id)
        .and_then(|message| message["result"]["items"].as_array())
        .cloned()
        .with_context(|| {
            format!(
                "the server gave no diagnostics for {}: {messages:?}",
                file.display()
            )
        })
}

/// `key` with its columns and end dropped, as a configuration file is compared.
fn line_only((code, severity, start, _): Key) -> Key {
    (code, severity, (start.0, 0), (start.0, 0))
}

/// The codes the editor shows and `validate` does not. Any other finding of
/// the server alone is a difference: `validate` may have lost it.
const EDITOR_ONLY: &[&str] = &[
    // Advice on a query that is valid.
    "microsoft_defender_unprojected_output",
    // A warning on the text of a Falco rule's output.
    "falco_output_syntax",
];

/// Takes out of `got` what the server shows beyond `want` that is the
/// engine's own analysis (`own`), for the [`EDITOR_ONLY`] codes.
fn without_own(got: &mut Vec<Key>, want: &[Key], mut own: Vec<Key>) {
    let take = |keys: &mut Vec<Key>, key: &Key| {
        keys.iter().position(|k| k == key).map(|at| keys.remove(at))
    };
    // What both sides have is validate's, not the server's extra.
    for found in want {
        take(&mut own, found);
    }
    for found in got.clone() {
        if EDITOR_ONLY.contains(&found.0.as_str())
            && !want.contains(&found)
            && take(&mut own, &found).is_some()
        {
            take(got, &found);
        }
    }
}

/// The URI the server knows `path` by.
fn uri(path: &Path) -> String {
    opentide_lsp::uri::path_to_uri(&path.display().to_string())
}

/// Each of `files`' text, and what the server, rooted at `dir`, answers for
/// it, by URI.
type Served = (BTreeMap<PathBuf, String>, BTreeMap<String, Vec<Value>>);

fn serve(dir: &Path, files: &BTreeSet<PathBuf>) -> Result<Served> {
    let mut session = opentide_lsp::MessageSession::new();
    let mut send = |message: Value| -> Vec<Value> {
        session
            .handle(&message.to_string())
            .iter()
            .filter_map(|text| serde_json::from_str(text).ok())
            .collect()
    };
    // A client that pulls: opening every file publishes nothing, and each
    // file's diagnostics are then asked for in one state of the workspace
    // (one `validate` run serves them all).
    send(json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": { "processId": null, "rootUri": uri(dir), "capabilities": {
            "textDocument": { "diagnostic": { "dynamicRegistration": false } },
            "workspace": { "diagnostics": { "refreshSupport": true } }
        } } }));
    send(json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }));
    let mut texts: BTreeMap<PathBuf, String> = BTreeMap::new();
    for file in files {
        let text = std::fs::read_to_string(file)
            .with_context(|| format!("cannot read {}", file.display()))?;
        let text = text.strip_prefix('\u{feff}').unwrap_or(&text).to_owned();
        send(json!({ "jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": uri(file), "languageId": "opentide-yaml",
                "version": 1, "text": text } } }));
        texts.insert(file.clone(), text);
    }
    let mut published: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    for (id, file) in (2..).zip(files) {
        let messages = send(json!({ "jsonrpc": "2.0", "id": id,
            "method": "textDocument/diagnostic",
            "params": { "textDocument": { "uri": uri(file) } } }));
        published.insert(uri(file), answered(&messages, id, file)?);
    }
    Ok((texts, published))
}

/// One kind's workspace: how many findings were compared, and every
/// difference.
fn compare_kind(kind: &str, dir: &Path, targets: &[String]) -> Result<(usize, Vec<String>)> {
    // The files a full run reports on, and the targets, are opened; what
    // the editor shows for them is `validate --file` on those files.
    let full = match validate(dir, &[]) {
        Ok(full) => full,
        Err(_) if NO_FINDING.contains(&(kind, Silent::Unopenable)) => return Ok((0, Vec::new())),
        Err(error) => return Err(error),
    };
    let mut files: BTreeSet<PathBuf> = full
        .keys()
        .filter(|file| {
            matches!(
                file.extension().and_then(|e| e.to_str()),
                Some("yaml" | "yml" | "toml")
            )
        })
        .cloned()
        .collect();
    files.extend(
        targets
            .iter()
            .map(|target| dir.join(target))
            .filter(|file| file.is_file() && file.starts_with(dir.join("objects"))),
    );
    // `validate --file` takes object files; a configuration file's findings are the full run's.
    let (configurations, opened): (Vec<PathBuf>, Vec<PathBuf>) = files
        .iter()
        .cloned()
        .partition(|file| file.extension().is_some_and(|e| e == "toml"));
    let mut by_file = validate(dir, &opened)?;
    for file in configurations {
        if let Some(found) = full.get(&file) {
            by_file.insert(file, found.clone());
        }
    }
    let (texts, published) = serve(dir, &files)?;
    let mut problems = Vec::new();
    let mut count = 0usize;
    for (file, text) in &texts {
        let mut want: Vec<Key> = by_file
            .get(file)
            .map(|found| found.iter().map(|f| expected(text, f)).collect())
            .unwrap_or_default();
        let mut got: Vec<Key> = published
            .get(&uri(file))
            .map(|items| items.iter().map(key_of).collect())
            .unwrap_or_default();
        without_own(&mut got, &want, engine_own(file, text));
        // The platform blocks are not taken out: a server that published
        // them shows them here, and as findings validate does not have.
        let blocks = published_blocks(file, text, &got, &want);
        if file.extension().is_some_and(|e| e == "toml") {
            want = want.into_iter().map(line_only).collect();
            got = got.into_iter().map(line_only).collect();
        }
        want.sort();
        got.sort();
        count += want.len();
        let shown = || file.strip_prefix(dir).unwrap_or(file).display().to_string();
        if !blocks.is_empty() {
            problems.push(format!(
                "{}: the server published the engine's own platform-block analysis {blocks:?} \
                 (UC-2.6, #821: the editor publishes validate's findings)",
                shown()
            ));
        }
        if want != got {
            let shown = shown();
            let missing: Vec<&Key> = want.iter().filter(|k| !got.contains(k)).collect();
            let extra: Vec<&Key> = got.iter().filter(|k| !want.contains(k)).collect();
            problems.push(format!(
                "{shown}: validate only {missing:?}; the server only {extra:?}"
            ));
        }
    }
    Ok((count, problems))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_finding_is_converted_to_utf16_independently() {
        let mut finding = opentide_workspace::Diagnostic::error("vocab_unknown", "x");
        finding.line = Some(2);
        finding.column = Some(3);
        finding.end_line = Some(2);
        finding.end_column = Some(5);
        let key = expected("a\n𝄞é€x\n", &finding);
        assert_eq!(key.2, (1, 3));
        assert_eq!(key.3, (1, 5));
        assert_eq!(key.1, "error");
        let mut placeless = opentide_workspace::Diagnostic::warning("nested_object_file", "x");
        placeless.line = None;
        assert_eq!(expected("a\n", &placeless).2, (0, 0));
    }

    /// The severities the editor shows, as this check expects them: a note is a
    /// Hint, an advisory an Information, and what the engine calls an
    /// Information is one unless it is a lint.
    #[test]
    fn each_level_has_the_severity_the_editor_shows() {
        use opentide_core::{Diagnostic, Position, Range, Severity};
        use opentide_workspace::Severity as Level;
        for (level, severity) in [
            (Level::Error, "error"),
            (Level::Warning, "warning"),
            (Level::Advisory, "information"),
            (Level::Info, "hint"),
        ] {
            let finding = opentide_workspace::Diagnostic::new("vocab_unknown", level, "x");
            assert_eq!(expected("a\n", &finding).1, severity);
        }
        for (code, severity, shown) in [
            ("kql_unscoped_search", Severity::Error, 1),
            ("kql_unscoped_search", Severity::Warning, 2),
            ("kql_unscoped_search", Severity::Information, 4),
            ("not_a_lint", Severity::Information, 3),
            ("not_a_lint", Severity::Hint, 4),
        ] {
            let start = Position::new(0, 0);
            let found = Diagnostic {
                severity,
                ..Diagnostic::error(code, "x", Range::new(start, start))
            };
            assert_eq!(lsp_shape(&found)["severity"], shown, "{code} {severity:?}");
        }
    }

    /// A server that published the engine's platform-block analysis is
    /// reported, whatever `validate` says (UC-2.6, #821).
    #[test]
    fn the_servers_own_platform_block_analysis_is_reported() {
        let rule = "name: Tuning\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  \
                    schema: rule::1.0\nconfigurations:\n  sysdig:\n    status: STAGING\n    \
                    append_to_rule: No Such Falco Rule\n    condition: proc.name = bash\n";
        let file = Path::new("objects/rules/tuning.yaml");
        let own = block_own(file, rule);
        let codes: Vec<&str> = own.iter().map(|(code, _, _, _)| code.as_str()).collect();
        assert_eq!(codes, ["falco_unknown_rule"], "{own:?}");
        assert_eq!(published_blocks(file, rule, &own, &[]), own);
        assert!(published_blocks(file, rule, &[], &[]).is_empty());
        // What validate reports at the same place is validate's.
        assert!(published_blocks(file, rule, &own, &own).is_empty());
    }

    /// Lint's engine-worded `graylog_overlapping_window` has the key of
    /// validate's advisory: the server publishing validate's is not the
    /// engine's block analysis.
    #[test]
    fn a_block_finding_validate_also_reports_is_validate_s() {
        let rule = "name: Overlap\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000002\n  \
                    schema: rule::1.0\nconfigurations:\n  graylog:\n    status: STAGING\n    \
                    schedule: {every: 5m, window: 15m}\n    query: 'EventID:1'\n";
        let file = Path::new("objects/rules/overlap.yaml");
        let own = block_own(file, rule);
        let codes: Vec<&str> = own.iter().map(|(code, _, _, _)| code.as_str()).collect();
        assert_eq!(codes, ["graylog_overlapping_window"], "{own:?}");
        assert!(published_blocks(file, rule, &own, &own).is_empty());
        let twice = [own.clone(), own.clone()].concat();
        assert_eq!(published_blocks(file, rule, &twice, &own), own);
    }

    #[test]
    fn a_kind_without_findings_is_listed_and_a_listed_one_has_none() {
        assert!(silence("uuid-invalid-rule", 0).is_some());
        assert!(silence("uuid-invalid-rule", 3).is_none());
        assert!(silence("config-retired-file", 0).is_none());
        assert!(silence("config-retired-file", 1).is_some());
    }

    #[test]
    fn every_listed_kind_is_a_compared_one_and_a_gap_has_no_code() {
        let catalogue = load_catalogue(&corpora_dir().join("faults.toml")).unwrap();
        for (id, _) in NO_FINDING {
            let kind = catalogue.kind(id).unwrap_or_else(|| panic!("no kind {id}"));
            assert!(compared(kind).is_ok(), "{id}");
        }
        for (id, why) in NO_FINDING {
            let codes = &catalogue.kind(id).unwrap().codes;
            assert_eq!(*why == Silent::Gap, codes.is_empty(), "{id}: {codes:?}");
        }
    }

    #[test]
    fn a_missing_answer_is_an_error_and_not_an_empty_one() {
        let file = Path::new("a.yaml");
        let answer = json!({ "id": 2, "result": { "items": [] } });
        assert!(answered(&[answer], 2, file).unwrap().is_empty());
        for messages in [
            vec![],
            vec![json!({ "id": 3, "result": { "items": [] } })],
            vec![json!({ "id": 2, "error": { "code": -32603 } })],
        ] {
            let error = answered(&messages, 2, file).unwrap_err().to_string();
            assert!(error.contains("no diagnostics for a.yaml"), "{error}");
        }
    }

    #[test]
    fn a_workspace_that_cannot_be_opened_is_an_error() {
        let dir = tempfile::tempdir().unwrap();
        let configurations = dir.path().join(".opentide/configurations");
        std::fs::create_dir_all(&configurations).unwrap();
        std::fs::write(configurations.join("visibility.toml"), "x = = 1\n").unwrap();
        let error = compare_kind("uuid-invalid-rule", dir.path(), &[]).unwrap_err();
        assert!(error.to_string().starts_with("cannot open"), "{error}");
        let listed = compare_kind("config-parse-visibility", dir.path(), &[]).unwrap();
        assert_eq!(listed, (0, Vec::new()));
    }

    #[test]
    fn only_validate_alone_is_compared() {
        let catalogue = load_catalogue(&corpora_dir().join("faults.toml")).unwrap();
        let lint = catalogue
            .kinds
            .iter()
            .find(|kind| kind.command.first().map(String::as_str) == Some("lint"))
            .unwrap();
        assert!(compared(lint).is_err());
        assert!(catalogue.kinds.iter().any(|kind| compared(kind).is_ok()));
    }

    fn parse(argv: &[&str]) -> Result<Cmd, clap::Error> {
        crate::parse_subcommand(argv)
    }

    #[test]
    fn the_editor_and_validate_agree_on_a_few_fault_kinds_and_the_rest_are_skipped() {
        let scratch = tempfile::tempdir().unwrap();
        let keep = scratch.path().join("kept");
        let only = [
            // An object's finding, a vocabulary's, a file that is not YAML
            // and a configuration that does not resolve.
            "uuid-invalid-rule",
            "vocab-unknown-tlp",
            "yaml-parse-rule",
            "config-schema-validation-platform",
            // Not `validate` alone: its own environment, another command.
            "cve-lookup-unavailable",
            "lint-placeholder",
        ]
        .join(",");
        let status = run(&parse(&[
            "parity",
            "--corpus",
            "faults",
            "--only",
            &only,
            "--keep",
            keep.to_str().unwrap(),
        ])
        .unwrap())
        .unwrap();
        assert_eq!(status, 0);
        // --keep keeps each compared kind's workspace, and only those.
        assert!(keep.join("uuid-invalid-rule").is_dir());
        assert!(keep.join("config-schema-validation-platform").is_dir());
        assert!(!keep.join("lint-placeholder").exists());
        // A kept folder is never written over.
        let error = run(&parse(&[
            "parity",
            "--corpus",
            "faults",
            "--only",
            "uuid-invalid-rule",
            "--keep",
            keep.to_str().unwrap(),
        ])
        .unwrap())
        .unwrap_err()
        .to_string();
        assert!(
            error.ends_with("exists; remove it or name another --keep"),
            "{error}"
        );
    }

    #[test]
    fn the_command_line_is_parity_on_the_fault_corpus() {
        assert!(parse(&[]).is_err());
        assert!(parse(&["diff"]).is_err());
        assert!(parse(&["parity", "--fast"]).is_err());
        assert!(parse(&["parity", "--only"]).is_err());
        assert!(parse(&["parity"]).is_err(), "no --corpus");
        assert!(parse(&["parity", "--corpus", "fixtures"]).is_err());
        let command = parse(&["parity", "--corpus", "faults", "--only", "no-such-kind"]).unwrap();
        assert_eq!(
            run(&command).unwrap_err().to_string(),
            "--only: no fault kind `no-such-kind`"
        );
    }

    #[test]
    fn utf16_columns_count_multi_byte_characters() {
        assert_eq!(utf16("é😀x", 1), 0);
        assert_eq!(utf16("é😀x", 2), 1);
        assert_eq!(utf16("é😀x", 3), 3);
        assert_eq!(utf16("é😀x", 9), 4);
    }
}
