//! `cargo xtask verify-scope`: no crate and no module leaves the Verus scope
//! question unanswered (#4115, `.agents/skills/verus/SKILL.md` section 1).
//!
//! Proofs are written where an author remembers to write them, so the gate
//! asks the question of every place a proof could be missing, and fails until
//! someone has answered it in the tree:
//!
//! - **Crates.** Every workspace package is in `xtask/verus.toml`'s
//!   `[crates] verified`, or has an entry in `[crates] unverified` with the
//!   rule of the five-rule test it fails (`rule = 1..5`) or the issue that
//!   plans its proofs (`pending = N`), and a one-line reason.
//! - **Modules.** Every `.rs` file under a verified crate's `src/` either
//!   holds a proof (`verus!`, `#[verus_spec]` or `#[verus_verify]`), or says
//!   in its first doc comment why it does not: `//! Verus: proved in #N`,
//!   `//! Verus: pending #N` or `//! Verus: out of scope (rule K): <reason>`.
//!   Generated files (`generated/`) and tests (`tests/`, `tests.rs`,
//!   `*_tests.rs`) are exempt. So is a file whose functions each answer for themselves.
//!
//! - **Functions.** Every function that decides something is proved or says why not, above it:
//!   [`crate::asked`]. Only printed until `[functions] enforce` is true.
//!
//! - **Invariants.** No code that Verus does not read builds or changes a type with an invariant:
//!   [`crate::invariants`]. Printed as the functions are.
//! - **`unsafe_code`.** The workspace forbids it; `opentide-spec` copies the table with `deny`
//!   and one module of Verus specifications allows it for a proof run (ADR 0021);
//!   [`crate::unsafe_gate`] fails on any other `allow` of the lint and on any `unsafe` in a
//!   normal build.
//!
//! The files that predate the gate are `[modules] baseline`, a sorted list
//! written once from the tree of the day. It **only shrinks**: an entry whose
//! file has since gained a proof or a classification, or no longer exists,
//! fails until it is removed, and `--update-baseline` removes such entries and
//! nothing else. A file it does not list and that has no classification fails,
//! and `--update-baseline` refuses to write while any does, so the list cannot
//! grow into a place to put the question off.

use crate::pin::Pin;
use anyhow::{Context, Result, bail};
use clap::Args;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// `cargo xtask verify-scope`'s arguments.
#[derive(Debug, Clone, Args)]
pub struct ScopeArgs {
    /// Remove the entries of `[modules] baseline` that no longer need one (a
    /// file that has since gained a proof or a classification, or is gone) and
    /// sort the rest. Refuses to write while the check has any other problem:
    /// the list only shrinks
    #[arg(long)]
    pub update_baseline: bool,
    /// Ask the functions that are new or changed since this git revision: name each that is
    /// neither proved nor says why not, and list the new answers for the review
    #[arg(long, value_name = "REV")]
    pub base: Option<String>,
    /// Also ask GitHub, with `gh`, whether each `pending #N` is an open issue (with `--base`, those
    /// of the new and changed functions)
    #[arg(long)]
    pub issues: bool,
    /// Also print where the functions of each crate are
    #[arg(long, conflicts_with = "base")]
    pub by_crate: bool,
    /// Also list the functions of this crate that are neither proved nor say why not
    #[arg(long, value_name = "CRATE", conflicts_with = "base")]
    pub unanswered: Option<String>,
}

/// A workspace package: its name and its `src/` directory from the root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Package {
    /// The package's name.
    pub name: String,
    /// `src/` of the package, from the workspace root, `/`-separated.
    pub src: String,
}

/// A source file of a verified crate: its path from the root and its text.
#[derive(Debug, Clone)]
pub struct Source {
    /// From the workspace root, `/`-separated.
    pub path: String,
    /// The file's text.
    pub text: String,
}

/// What a file's `//! Verus:` line says.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Class {
    /// `proved in #N`: the proof is in another file of the crate.
    Proved(u32),
    /// `pending #N`: in scope, proofs planned.
    Pending(u32),
    /// `out of scope (rule K): <reason>`.
    OutOfScope(u8, String),
}

/// The result of checking the modules of the verified crates.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct ModuleReport {
    /// Problems `--update-baseline` cannot fix: a file with no answer, a
    /// malformed line.
    pub blocking: Vec<String>,
    /// Problems `--update-baseline` fixes: an entry with no use left, a
    /// baseline out of order.
    pub fixable: Vec<String>,
    /// The baseline entries to drop.
    pub stale: BTreeSet<String>,
    /// Files checked (tests and generated files left out).
    pub files: usize,
    /// Files holding a proof.
    pub proved: usize,
    /// Files with no proof and a `//! Verus:` line, or functions that each answer.
    pub classified: usize,
    /// Files only the baseline excuses.
    pub grandfathered: usize,
}

impl ModuleReport {
    /// Every problem, the unfixable first.
    #[must_use]
    pub fn problems(&self) -> Vec<&str> {
        self.blocking
            .iter()
            .chain(&self.fixable)
            .map(String::as_str)
            .collect()
    }
}

/// The workspace packages of `cargo metadata --no-deps`, with their `src/`
/// directories relative to `root`.
pub fn packages(metadata_json: &str, root: &Path) -> Result<Vec<Package>> {
    #[derive(Deserialize)]
    struct Metadata {
        packages: Vec<Raw>,
    }
    #[derive(Deserialize)]
    struct Raw {
        name: String,
        manifest_path: PathBuf,
    }
    let metadata: Metadata =
        serde_json::from_str(metadata_json).context("parse the cargo metadata")?;
    let mut packages = Vec::new();
    for raw in metadata.packages {
        let dir = raw
            .manifest_path
            .parent()
            .and_then(|dir| dir.strip_prefix(root).ok())
            .with_context(|| format!("{}'s manifest is outside {}", raw.name, root.display()))?;
        packages.push(Package {
            name: raw.name,
            src: src_of(dir),
        });
    }
    packages.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(packages)
}

/// The `src` folder of a package in `dir` (relative to the workspace root), with `/` between its
/// components on every platform, as the baseline and the reports write paths.
fn src_of(dir: &Path) -> String {
    dir.join("src")
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/")
}

/// What is wrong with the crate table: a package with no answer, an entry
/// with no package or an incomplete answer. Empty when every package is
/// verified or classified.
#[must_use]
pub fn check_crates(pin: &Pin, packages: &[Package]) -> Vec<String> {
    let mut problems = Vec::new();
    let names: BTreeSet<&str> = packages.iter().map(|p| p.name.as_str()).collect();
    let verified: BTreeSet<&str> = pin.crates.verified.iter().map(String::as_str).collect();
    let mut seen = BTreeSet::new();
    for entry in &pin.crates.unverified {
        let name = entry.krate.as_str();
        if !seen.insert(name) {
            problems.push(format!("{name}: listed twice in [crates] unverified"));
            continue;
        }
        if !names.contains(name) {
            problems.push(format!(
                "{name}: in [crates] unverified, but no workspace package has that name"
            ));
        }
        if verified.contains(name) {
            problems.push(format!(
                "{name}: in both [crates] verified and [crates] unverified"
            ));
        }
        match (entry.rule, entry.pending) {
            (Some(rule), None) if !(1..=5).contains(&rule) => problems.push(format!(
                "{name}: rule = {rule} is not one of the five rules (1 to 5)"
            )),
            (Some(_), None) | (None, Some(_)) => {}
            (None, None) => problems.push(format!(
                "{name}: [crates] unverified gives neither `rule = 1..5` (the rule it fails) \
                 nor `pending = <issue>` (the issue that plans its proofs)"
            )),
            (Some(_), Some(_)) => problems.push(format!(
                "{name}: [crates] unverified gives both `rule` and `pending`: a crate fails a rule \
                 or has its proofs planned"
            )),
        }
        if entry.pending == Some(0) {
            problems.push(format!("{name}: pending = 0 is no issue"));
        }
        let reason = entry.reason.trim();
        if reason.is_empty() || reason.contains('\n') {
            problems.push(format!(
                "{name}: [crates] unverified needs a one-line reason"
            ));
        }
    }
    for package in packages {
        let name = package.name.as_str();
        if !verified.contains(name) && !seen.contains(name) {
            problems.push(format!(
                "{name}: neither in [crates] verified nor in [crates] unverified of xtask/verus.toml: \
                 prove it, or say which of the five rules it fails (`rule = 1..5`) or the issue that \
                 plans its proofs (`pending = <issue>`), with a one-line reason \
                 (.agents/skills/verus/SKILL.md section 1)"
            ));
        }
    }
    problems
}

/// Whether `path` (from the root, `/`-separated) is generated code or a test:
/// the gate does not ask them.
#[must_use]
pub fn exempt(path: &str) -> bool {
    let mut parts = path.split('/').peekable();
    while let Some(part) = parts.next() {
        if parts.peek().is_none() {
            return part == "tests.rs" || part.ends_with("_tests.rs");
        }
        if part == "generated" || part == "tests" {
            return true;
        }
    }
    false
}

/// Reads every non-exempt `.rs` file under the `src/` of each verified crate,
/// sorted by path.
pub fn read_sources(root: &Path, packages: &[Package], pin: &Pin) -> Result<Vec<Source>> {
    let mut paths = Vec::new();
    for name in &pin.crates.verified {
        let package = packages.iter().find(|p| &p.name == name).with_context(|| {
            format!("{name} is in [crates] verified, but is no workspace package")
        })?;
        collect(root, &package.src, &mut paths)?;
    }
    read_paths(root, paths)
}

/// Reads every non-exempt `.rs` file below `dir`, sorted by path.
pub fn sources_of(root: &Path, dir: &str) -> Result<Vec<Source>> {
    let mut paths = Vec::new();
    collect(root, dir, &mut paths)?;
    read_paths(root, paths)
}

/// Every `.rs` file under `dir` (from the root), those the gate does not ask ([`exempt`])
/// included: a name that looks like a test's is no reason to leave a proof out.
pub fn every_source_of(root: &Path, dir: &str) -> Result<Vec<Source>> {
    let mut paths = Vec::new();
    collect(root, dir, &mut paths)?;
    read_all(root, paths)
}

fn read_paths(root: &Path, mut paths: Vec<String>) -> Result<Vec<Source>> {
    paths.retain(|path| !exempt(path));
    read_all(root, paths)
}

fn read_all(root: &Path, mut paths: Vec<String>) -> Result<Vec<Source>> {
    paths.sort();
    paths.dedup();
    paths
        .into_iter()
        .map(|path| {
            let text = std::fs::read_to_string(root.join(&path))
                .with_context(|| format!("read {path}"))?;
            Ok(Source { path, text })
        })
        .collect()
}

/// Appends the `.rs` files below `dir` (from the root) to `out`.
fn collect(root: &Path, dir: &str, out: &mut Vec<String>) -> Result<()> {
    let entries = match std::fs::read_dir(root.join(dir)) {
        Ok(entries) => entries,
        // A crate with no `src/` has no module to ask.
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error).with_context(|| format!("read {dir}")),
    };
    for entry in entries {
        let entry = entry.with_context(|| format!("read {dir}"))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let path = format!("{dir}/{name}");
        let kind = entry.file_type().with_context(|| path.clone())?;
        if kind.is_dir() {
            collect(root, &path, out)?;
        } else if kind.is_file() && Path::new(&name).extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// Whether the text of a source file holds a proof: `verus!`, `verus_spec` or
/// `verus_verify` in its code (a comment that names them does not count).
#[must_use]
pub fn has_proof(text: &str) -> bool {
    text.lines().any(|line| {
        let code = code_of(line);
        code.contains("verus!") || code.contains("verus_spec") || code.contains("verus_verify")
    })
}

/// The part of `line` before a `//` comment (a `//` after a quote is left:
/// it may be inside a string).
fn code_of(line: &str) -> &str {
    match line.split_once("//") {
        Some((code, _)) if !code.contains('"') => code,
        _ => line,
    }
}

/// What the `//! Verus:` line of the first doc comment says: `Ok(None)` when
/// there is none, an error naming what is wrong when it is not one of the
/// three forms.
pub fn classification(text: &str) -> Result<Option<Class>, String> {
    let mut depth: i32 = 0;
    for line in text.lines() {
        let line = line.trim();
        if depth > 0 {
            depth += bracket_depth(line);
            continue;
        }
        if line.is_empty() {
            continue;
        }
        if let Some(doc) = line.strip_prefix("//!") {
            if let Some(verdict) = doc.trim().strip_prefix("Verus:") {
                return parse_class(verdict.trim()).map(Some);
            }
            continue;
        }
        if line.starts_with("//") && !line.starts_with("///") {
            continue;
        }
        if line.starts_with("#![") {
            depth = bracket_depth(line);
            continue;
        }
        break;
    }
    Ok(None)
}

fn bracket_depth(line: &str) -> i32 {
    let opened = line.matches('[').count();
    let closed = line.matches(']').count();
    i32::try_from(opened).unwrap_or(i32::MAX) - i32::try_from(closed).unwrap_or(i32::MAX)
}

fn parse_class(verdict: &str) -> Result<Class, String> {
    let forms = "write `//! Verus: proved in #N`, `//! Verus: pending #N` or \
                 `//! Verus: out of scope (rule K): <reason>` (K from 1 to 5)";
    let issue = |text: &str| text.parse::<u32>().ok().filter(|&n| n > 0);
    if let Some(number) = verdict.strip_prefix("proved in #") {
        return issue(number)
            .map(Class::Proved)
            .ok_or_else(|| format!("`//! Verus: {verdict}` names no issue: {forms}"));
    }
    if let Some(number) = verdict.strip_prefix("pending #") {
        return issue(number)
            .map(Class::Pending)
            .ok_or_else(|| format!("`//! Verus: {verdict}` names no issue: {forms}"));
    }
    if let Some(rest) = verdict.strip_prefix("out of scope (rule ")
        && let Some((rule, reason)) = rest.split_once("):")
        && let Ok(rule) = rule.parse::<u8>()
        && (1..=5).contains(&rule)
        && !reason.trim().is_empty()
    {
        return Ok(Class::OutOfScope(rule, reason.trim().to_owned()));
    }
    Err(format!(
        "`//! Verus: {verdict}` is not a classification: {forms}"
    ))
}

/// Holds the sources of the verified crates to the gate, against `baseline`.
#[must_use]
pub fn check_modules(baseline: &[String], sources: &[Source]) -> ModuleReport {
    let mut report = ModuleReport::default();
    let listed: BTreeSet<&str> = baseline.iter().map(String::as_str).collect();
    let mut sorted = baseline.to_vec();
    sorted.sort();
    sorted.dedup();
    if sorted != baseline {
        report.fixable.push(
            "[modules] baseline is not sorted, or lists a file twice: \
             `cargo xtask verify-scope --update-baseline` sorts it"
                .to_owned(),
        );
    }
    let mut known = BTreeSet::new();
    for source in sources {
        let path = source.path.as_str();
        known.insert(path);
        report.files += 1;
        let in_baseline = listed.contains(path);
        let class = match classification(&source.text) {
            Ok(class) => class,
            Err(error) => {
                report.blocking.push(format!("{path}: {error}"));
                continue;
            }
        };
        if has_proof(&source.text) {
            report.proved += 1;
            if in_baseline {
                report.stale.insert(path.to_owned());
                report.fixable.push(format!(
                    "{path}: holds a proof now: remove it from [modules] baseline"
                ));
            }
        } else if class.is_some() {
            report.classified += 1;
            if in_baseline {
                report.stale.insert(path.to_owned());
                report.fixable.push(format!(
                    "{path}: carries its `//! Verus:` line now: remove it from [modules] baseline"
                ));
            }
        } else if in_baseline {
            report.grandfathered += 1;
        } else {
            match crate::asked::each_answers(&source.text) {
                Ok(true) => report.classified += 1,
                Ok(false) => report.blocking.push(format!(
                    "{path}: no proof (`verus!`, `#[verus_spec]`, `#[verus_verify]`) and no `//! Verus:` \
                     line in its first doc comment: prove it, or say above each function that decides \
                     something `// unproved(<cause>): <reason>` or `// unproved(pending #N)` \
                     (.agents/skills/verus/SKILL.md section 1); the baseline does not take new files"
                )),
                Err(error) => report.blocking.push(format!("{path}: not read: {error:#}")),
            }
        }
    }
    for path in baseline {
        if !known.contains(path.as_str()) && report.stale.insert(path.clone()) {
            report.fixable.push(format!(
                "{path}: in [modules] baseline, but no such file is checked (gone, a test or \
                 generated file, or in a crate that is not verified): remove it"
            ));
        }
    }
    report
}

/// `text` (xtask/verus.toml) with `[modules]`'s baseline written as `entries`.
/// `[modules]` is the file's last table: everything below its header is the
/// baseline.
pub fn rewrite_baseline(text: &str, entries: &[String]) -> Result<String> {
    let Some(at) = text.lines().position(|line| line.trim() == "[modules]") else {
        bail!("xtask/verus.toml has no [modules] table");
    };
    let mut out: String = text.lines().take(at).fold(String::new(), |mut out, line| {
        out.push_str(line);
        out.push('\n');
        out
    });
    out.push_str("[modules]\nbaseline = [\n");
    for entry in entries {
        out.push_str(&format!("  \"{entry}\",\n"));
    }
    out.push_str("]\n");
    Ok(out)
}

/// How many problems of each kind a `verify-scope` run found.
#[derive(Debug, Clone, Copy)]
struct Found {
    /// A crate the pin does not place, or places twice.
    crates: usize,
    /// A module the baseline cannot answer for.
    blocking: usize,
    /// A baseline entry with no use left, which `--update-baseline` removes.
    fixable: usize,
    /// An `unsafe` the gate refuses.
    unsafe_code: usize,
    /// A function with no answer or a wrong one, once `[functions] enforce` is true.
    functions: usize,
}

impl Found {
    /// Whether nothing is wrong.
    fn passed(self) -> bool {
        self.fixable == 0 && self.nothing_else()
    }

    /// Whether `--update-baseline` would make the run pass: only entries it removes are wrong.
    fn baseline_fixes_it(self) -> bool {
        self.fixable > 0 && self.nothing_else()
    }

    /// Whether nothing is wrong that `--update-baseline` leaves.
    fn nothing_else(self) -> bool {
        self.crates == 0 && self.blocking == 0 && self.unsafe_code == 0 && self.functions == 0
    }
}

/// Runs `cargo xtask verify-scope`: whether the scope question is answered
/// everywhere. An error is a run that could not happen.
pub fn run(args: &ScopeArgs) -> Result<bool> {
    let metadata = crate::cargo_metadata()?;
    let root = crate::workspace_root(&metadata)?;
    let pin_path = root.join("xtask/verus.toml");
    let pin_text = crate::read(&pin_path)?;
    let pin = Pin::parse(&pin_text).with_context(|| format!("parse {}", pin_path.display()))?;
    let packages = packages(&metadata, &root)?;
    let crate_problems = check_crates(&pin, &packages);
    let sources = read_sources(&root, &packages, &pin)?;
    // It parses each file that is in no list.
    let report = crate::asked::deep(|| check_modules(&pin.modules.baseline, &sources))?;
    let unsafe_problems =
        crate::unsafe_gate::check(&crate::unsafe_gate::read_all(&root, &packages)?);
    for problem in crate_problems
        .iter()
        .map(String::as_str)
        .chain(report.problems())
        .chain(unsafe_problems.iter().map(String::as_str))
    {
        println!("verify-scope: {problem}");
    }
    let asked = crate::asked::run(
        &root,
        &packages,
        &pin,
        crate::asked::Options {
            base: args.base.as_deref(),
            issues: args.issues,
            by_crate: args.by_crate,
            unanswered: args.unanswered.as_deref(),
        },
    );
    let asked = match asked {
        Ok(asked) => asked,
        // While nothing is enforced, a run that cannot happen fails nothing either.
        Err(error) if !pin.functions.enforce && !args.update_baseline => crate::asked::Outcome {
            report: vec![format!("the functions could not be read: {error:#}")],
            ..crate::asked::Outcome::default()
        },
        Err(error) => return Err(error),
    };
    for line in asked.problems.iter().chain(&asked.report) {
        println!("verify-scope: {line}");
    }
    if !pin.functions.enforce && !asked.problems.is_empty() {
        println!(
            "verify-scope: the {} lines above about functions fail nothing yet \
             ([functions] enforce in xtask/verus.toml)",
            asked.problems.len()
        );
    }
    if args.update_baseline {
        return update_baseline(
            &pin_path,
            &pin_text,
            &pin,
            &crate_problems,
            &report,
            &asked.noes,
        );
    }
    let found = Found {
        crates: crate_problems.len(),
        blocking: report.blocking.len(),
        fixable: report.fixable.len(),
        unsafe_code: unsafe_problems.len(),
        functions: if pin.functions.enforce {
            asked.problems.len()
        } else {
            0
        },
    };
    let passed = found.passed();
    if passed {
        println!(
            "verify-scope: {} crates ({} verified, {} unverified); {} source files of the verified \
             crates: {} hold a proof, {} are classified, {} are in the baseline",
            packages.len(),
            pin.crates.verified.len(),
            pin.crates.unverified.len(),
            report.files,
            report.proved,
            report.classified,
            report.grandfathered
        );
    } else if found.baseline_fixes_it() {
        println!(
            "verify-scope: `cargo xtask verify-scope --update-baseline` removes the entries above"
        );
    }
    Ok(passed)
}

/// `--update-baseline`: removes what has no use left and lowers the budgets of `[functions.no]` to
/// `noes`, writes only when nothing else is wrong.
fn update_baseline(
    path: &Path,
    text: &str,
    pin: &Pin,
    crate_problems: &[String],
    report: &ModuleReport,
    noes: &BTreeMap<String, usize>,
) -> Result<bool> {
    if !crate_problems.is_empty() || !report.blocking.is_empty() {
        println!(
            "verify-scope: not updating the baseline while a crate or a file has no answer: \
             the baseline only shrinks"
        );
        return Ok(false);
    }
    let mut entries: Vec<String> = pin
        .modules
        .baseline
        .iter()
        .filter(|entry| !report.stale.contains(*entry))
        .cloned()
        .collect();
    entries.sort();
    entries.dedup();
    if entries.len() > pin.modules.baseline.len() {
        bail!("the baseline would grow: that is never what --update-baseline does");
    }
    let rewritten = crate::asked::lower_budgets(&rewrite_baseline(text, &entries)?, noes);
    let parsed = Pin::parse(&rewritten).context("the rewritten xtask/verus.toml does not parse")?;
    if parsed.modules.baseline != entries {
        bail!("the rewritten xtask/verus.toml does not hold the baseline it was given");
    }
    if rewritten == text {
        println!(
            "verify-scope: the baseline and the budgets need no change ({} entries)",
            entries.len()
        );
    } else {
        std::fs::write(path, rewritten).with_context(|| format!("write {}", path.display()))?;
        println!(
            "verify-scope: wrote {}: {} entries left, {} removed",
            path.display(),
            entries.len(),
            pin.modules.baseline.len() - entries.len()
        );
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A run passes with no problem of any kind, and suggests `--update-baseline` only when
    /// every problem is an entry it removes: each kind, alone, decides.
    #[test]
    fn a_run_passes_clean_and_suggests_the_baseline_update_only_for_stale_entries() {
        let none = Found {
            crates: 0,
            blocking: 0,
            fixable: 0,
            unsafe_code: 0,
            functions: 0,
        };
        assert!(none.passed());
        assert!(!none.baseline_fixes_it());
        let stale = Found { fixable: 2, ..none };
        assert!(!stale.passed());
        assert!(stale.baseline_fixes_it());
        for other in [
            Found { crates: 1, ..none },
            Found {
                blocking: 1,
                ..none
            },
            Found {
                unsafe_code: 1,
                ..none
            },
            Found {
                functions: 1,
                ..none
            },
        ] {
            assert!(!other.passed(), "{other:?}");
            assert!(!other.baseline_fixes_it(), "{other:?}");
            let with_stale = Found {
                fixable: 1,
                ..other
            };
            assert!(!with_stale.passed(), "{with_stale:?}");
            assert!(!with_stale.baseline_fixes_it(), "{with_stale:?}");
        }
    }

    const PIN: &str = r#"
[verus]
repository = "https://github.com/verus-lang/verus"
release = "0.1.abc"
commit = "abc"
sha256 = "00"
rust = "1.100.1"
z3 = "4.16.0"
vstd = "0.0.0-1"
verus_builtin = "0.0.0-0"

[verusfmt]
repository = "https://github.com/verus-lang/verusfmt"
version = "0.1.0"
sha256 = "00"

[verusdoc]
sha256 = "00"

[crates]
verified = ["a"]
unverified = [
  { crate = "b", rule = 4, reason = "wraps a parser outside" },
  { crate = "c", pending = 12, reason = "planned" },
]

[modules]
baseline = [
  "crates/a/src/old.rs",
]
"#;

    fn pin() -> Pin {
        Pin::parse(PIN).unwrap()
    }

    fn package(name: &str) -> Package {
        Package {
            name: name.to_owned(),
            src: format!("crates/{name}/src"),
        }
    }

    fn source(path: &str, text: &str) -> Source {
        Source {
            path: path.to_owned(),
            text: text.to_owned(),
        }
    }

    fn baseline(entries: &[&str]) -> Vec<String> {
        entries.iter().map(|&e| e.to_owned()).collect()
    }

    #[test]
    fn every_package_answered_passes() {
        let packages = [package("a"), package("b"), package("c")];
        assert_eq!(check_crates(&pin(), &packages), Vec::<String>::new());
    }

    #[test]
    fn a_crate_with_no_answer_fails() {
        let packages = [package("a"), package("b"), package("c"), package("d")];
        let problems = check_crates(&pin(), &packages);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].starts_with("d: neither in"), "{problems:?}");
    }

    #[test]
    fn an_entry_without_a_package_fails() {
        let packages = [package("a"), package("b")];
        let problems = check_crates(&pin(), &packages);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].starts_with("c: in [crates] unverified"));
    }

    #[test]
    fn an_entry_needs_one_verdict_and_a_reason() {
        let text = |entry: &str| {
            PIN.replace(
                r#"{ crate = "b", rule = 4, reason = "wraps a parser outside" },"#,
                entry,
            )
        };
        let packages = [package("a"), package("b"), package("c")];
        for (entry, expected) in [
            (r#"{ crate = "b", reason = "x" },"#, "neither"),
            (
                r#"{ crate = "b", rule = 4, pending = 3, reason = "x" },"#,
                "both",
            ),
            (r#"{ crate = "b", rule = 6, reason = "x" },"#, "rule = 6"),
            (r#"{ crate = "b", rule = 0, reason = "x" },"#, "rule = 0"),
            (
                r#"{ crate = "b", pending = 0, reason = "x" },"#,
                "pending = 0",
            ),
            (
                r#"{ crate = "b", rule = 1, reason = "  " },"#,
                "one-line reason",
            ),
            (r#"{ crate = "a", rule = 1, reason = "x" },"#, "both"),
            (
                r#"{ crate = "c", rule = 1, reason = "x" }, { crate = "b", rule = 1, reason = "x" },"#,
                "twice",
            ),
        ] {
            let pin = Pin::parse(&text(entry)).unwrap();
            let problems = check_crates(&pin, &packages);
            assert!(
                problems.iter().any(|p| p.contains(expected)),
                "{entry}: {problems:?}"
            );
        }
    }

    #[test]
    fn tests_and_generated_files_are_exempt() {
        for path in [
            "crates/a/src/generated/ast.rs",
            "crates/a/src/tests.rs",
            "crates/a/src/x/tests.rs",
            "crates/a/src/exabeam_tests.rs",
            "crates/a/src/tests/helpers.rs",
        ] {
            assert!(exempt(path), "{path}");
        }
        for path in [
            "crates/a/src/lib.rs",
            "crates/a/src/contests.rs",
            "crates/a/src/tests_of.rs",
            "crates/a/src/generate/ast.rs",
        ] {
            assert!(!exempt(path), "{path}");
        }
    }

    #[test]
    fn a_proof_is_found_in_code_not_in_a_comment() {
        assert!(has_proof("use vstd::prelude::*;\nverus! {\n}\n"));
        assert!(has_proof("#[verus_spec(r => ensures r > 0)]\nfn f() {}\n"));
        assert!(has_proof(
            "#[cfg_attr(verus_keep_ghost, verus_spec(decreases n))]\n"
        ));
        assert!(has_proof("#[verus_verify]\nstruct S;\n"));
        assert!(has_proof("fn f() {} // fine\nverus! { }\n"));
        assert!(!has_proof(
            "//! Not yet under `verus!`.\n// verus_spec later\nfn f() {}\n"
        ));
        assert!(!has_proof("fn f() { let _ = 1; } // verus_verify\n"));
    }

    #[test]
    fn the_three_forms_read() {
        assert_eq!(
            classification("//! Title.\n//! Verus: proved in #12\n"),
            Ok(Some(Class::Proved(12)))
        );
        assert_eq!(
            classification("//! Verus: pending #4119\n\nuse x;\n"),
            Ok(Some(Class::Pending(4119)))
        );
        assert_eq!(
            classification("//! Verus: out of scope (rule 5): mirrors a vendor table\n"),
            Ok(Some(Class::OutOfScope(
                5,
                "mirrors a vendor table".to_owned()
            )))
        );
    }

    #[test]
    fn the_line_is_found_after_attributes_and_comments_only_in_the_first_doc_comment() {
        let text = "// licence\n#![cfg_attr(\n    verus_keep_ghost,\n    feature(x)\n)]\n//! Verus: pending #3\n";
        assert_eq!(classification(text), Ok(Some(Class::Pending(3))));
        // After the first item it is no module doc.
        assert_eq!(classification("use x;\n//! Verus: pending #3\n"), Ok(None));
        assert_eq!(classification("//! Plain docs.\nfn f() {}\n"), Ok(None));
    }

    #[test]
    fn a_malformed_line_is_an_error_not_a_pass() {
        for line in [
            "//! Verus: proved in #",
            "//! Verus: proved in #0",
            "//! Verus: pending",
            "//! Verus: out of scope (rule 6): x",
            "//! Verus: out of scope (rule 0): x",
            "//! Verus: out of scope (rule 2):   ",
            "//! Verus: out of scope: x",
            "//! Verus: later",
        ] {
            assert!(classification(line).is_err(), "{line}");
        }
    }

    #[test]
    fn a_marker_after_two_slashes_in_a_string_is_still_code() {
        assert!(has_proof("fn f() { g(\"http://x\"); } verus! {}\n"));
    }

    #[test]
    fn each_file_is_counted_and_each_problem_listed_the_unfixable_first() {
        let sources = [
            source("crates/a/src/lib.rs", "verus! { }\n"),
            source("crates/a/src/x.rs", "//! Verus: pending #5\nfn f() {}\n"),
            source("crates/a/src/y.rs", "//! Verus: soon\n"),
        ];
        let report = check_modules(&baseline(&["crates/a/src/gone.rs"]), &sources);
        assert_eq!((report.files, report.proved, report.classified), (3, 1, 1));
        assert_eq!(
            report.problems(),
            [
                "crates/a/src/y.rs: `//! Verus: soon` is not a classification: write `//! Verus: \
                 proved in #N`, `//! Verus: pending #N` or `//! Verus: out of scope (rule K): \
                 <reason>` (K from 1 to 5)",
                "crates/a/src/gone.rs: in [modules] baseline, but no such file is checked (gone, a \
                 test or generated file, or in a crate that is not verified): remove it",
            ]
        );
    }

    #[test]
    fn a_folder_that_is_not_there_holds_nothing_and_a_file_in_its_place_is_an_error() {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
        assert!(sources_of(manifest, "no-such-folder").unwrap().is_empty());
        let error = sources_of(manifest, "Cargo.toml").unwrap_err();
        assert_eq!(error.to_string(), "read Cargo.toml");
    }

    #[test]
    fn a_proved_module_needs_nothing_and_a_classified_one_needs_no_proof() {
        let sources = [
            source("crates/a/src/lib.rs", "verus! { }\n"),
            source("crates/a/src/x.rs", "//! Verus: pending #5\nfn f() {}\n"),
            source("crates/a/src/old.rs", "fn f() {}\n"),
        ];
        let report = check_modules(&baseline(&["crates/a/src/old.rs"]), &sources);
        assert_eq!(report.problems(), Vec::<&str>::new());
        assert_eq!(
            (report.proved, report.classified, report.grandfathered),
            (1, 1, 1)
        );
    }

    #[test]
    fn a_new_module_with_no_proof_and_no_line_fails_and_the_baseline_is_no_escape() {
        let sources = [
            source("crates/a/src/lib.rs", "verus! { }\n"),
            source(
                "crates/a/src/new.rs",
                "//! Something.\nfn f(x: u8) -> bool { x > 1 }\n",
            ),
        ];
        let report = check_modules(&baseline(&[]), &sources);
        assert_eq!(report.blocking.len(), 1, "{report:?}");
        assert!(report.blocking[0].starts_with("crates/a/src/new.rs: no proof"));
        assert!(report.fixable.is_empty());
        assert!(report.stale.is_empty());
    }

    #[test]
    fn a_new_module_whose_functions_answer_or_decide_nothing_needs_no_line() {
        let sources = [
            source(
                "crates/a/src/consts.rs",
                "const A: u8 = 1;\nfn a() -> u8 { A }\n",
            ),
            source(
                "crates/a/src/new.rs",
                "// unproved(pending #5)\nfn f(x: u8) -> bool { x > 1 }\n",
            ),
        ];
        let report = check_modules(&baseline(&[]), &sources);
        assert_eq!(report.problems(), Vec::<&str>::new());
        assert_eq!(report.classified, 2);
    }

    #[test]
    fn a_malformed_line_blocks_even_a_baselined_file() {
        let sources = [source(
            "crates/a/src/old.rs",
            "//! Verus: soon\nfn f() {}\n",
        )];
        let report = check_modules(&baseline(&["crates/a/src/old.rs"]), &sources);
        assert_eq!(report.blocking.len(), 1, "{report:?}");
    }

    #[test]
    fn a_baseline_entry_with_no_use_left_fails_and_is_stale() {
        let sources = [
            source("crates/a/src/proved.rs", "verus! { }\n"),
            source("crates/a/src/said.rs", "//! Verus: proved in #9\n"),
            source("crates/a/src/lib.rs", "verus! { }\n"),
        ];
        let entries = baseline(&[
            "crates/a/src/gone.rs",
            "crates/a/src/proved.rs",
            "crates/a/src/said.rs",
        ]);
        let report = check_modules(&entries, &sources);
        assert!(report.blocking.is_empty(), "{report:?}");
        assert_eq!(report.fixable.len(), 3, "{report:?}");
        assert_eq!(report.stale.len(), 3);
    }

    #[test]
    fn an_unsorted_baseline_fails() {
        let sources = [
            source("crates/a/src/b.rs", "fn f() {}\n"),
            source("crates/a/src/c.rs", "fn f() {}\n"),
        ];
        let report = check_modules(
            &baseline(&["crates/a/src/c.rs", "crates/a/src/b.rs"]),
            &sources,
        );
        assert_eq!(report.fixable.len(), 1, "{report:?}");
        assert!(report.fixable[0].contains("not sorted"));
        assert!(report.blocking.is_empty());
    }

    #[test]
    fn rewrite_replaces_only_the_modules_table() {
        let kept = baseline(&["crates/a/src/x.rs"]);
        let text = rewrite_baseline(PIN, &kept).unwrap();
        assert!(text.starts_with(PIN.split("[modules]").next().unwrap()));
        assert_eq!(Pin::parse(&text).unwrap().modules.baseline, kept);
        assert_eq!(
            Pin::parse(&text).unwrap().crates.unverified.len(),
            2,
            "the crate table is untouched"
        );
        assert!(rewrite_baseline("[crates]\nverified = []\n", &kept).is_err());
    }

    #[test]
    fn packages_come_with_their_src_from_the_root() {
        let json = r#"{"packages": [
            {"name": "b", "manifest_path": "/w/crates/b/Cargo.toml"},
            {"name": "x", "manifest_path": "/w/xtask/verus/Cargo.toml"}
        ]}"#;
        let found = packages(json, Path::new("/w")).unwrap();
        assert_eq!(
            found,
            [
                Package {
                    name: "b".to_owned(),
                    src: "crates/b/src".to_owned()
                },
                Package {
                    name: "x".to_owned(),
                    src: "xtask/verus/src".to_owned()
                },
            ]
        );
        assert!(packages(json, Path::new("/other")).is_err());
    }

    #[test]
    fn this_workspace_answers_the_scope_question() {
        // xtask/verus/ is two levels below the workspace root.
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap();
        let pin = Pin::read(root).unwrap();
        let mut packages = Vec::new();
        for dir in ["crates", "bindings", "xtask"] {
            let mut manifests = vec![root.join(dir).join("Cargo.toml")];
            if dir == "xtask" {
                manifests.push(root.join("xtask/verus/Cargo.toml"));
            } else {
                manifests = std::fs::read_dir(root.join(dir))
                    .unwrap()
                    .map(|entry| entry.unwrap().path().join("Cargo.toml"))
                    .collect();
            }
            for manifest in manifests {
                let Ok(text) = std::fs::read_to_string(&manifest) else {
                    continue;
                };
                let table: toml::Table = toml::from_str(&text).unwrap();
                let Some(name) = table
                    .get("package")
                    .and_then(|p| p.get("name"))
                    .and_then(toml::Value::as_str)
                else {
                    continue;
                };
                // `/` between the components, as `packages` writes them: Windows' `\\` read no
                // baseline entry (#4123).
                let src = src_of(manifest.parent().unwrap().strip_prefix(root).unwrap());
                packages.push(Package {
                    name: name.to_owned(),
                    src,
                });
            }
        }
        assert_eq!(check_crates(&pin, &packages), Vec::<String>::new());
        let sources = read_sources(root, &packages, &pin).unwrap();
        assert!(sources.len() > 700, "{} files", sources.len());
        let report = check_modules(&pin.modules.baseline, &sources);
        assert_eq!(report.problems(), Vec::<&str>::new());
    }

    fn scratch_pin(name: &str, entries: &[&str]) -> (PathBuf, String) {
        let dir =
            std::env::temp_dir().join(format!("xtask-verus-scope-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("verus.toml");
        let text = rewrite_baseline(PIN, &baseline(entries)).unwrap();
        std::fs::write(&path, &text).unwrap();
        (path, text)
    }

    #[test]
    fn update_baseline_removes_what_has_no_use_left_and_never_adds() {
        let (path, text) = scratch_pin("shrink", &["crates/a/src/gone.rs", "crates/a/src/old.rs"]);
        let pin = Pin::parse(&text).unwrap();
        let sources = [source("crates/a/src/old.rs", "fn f() {}\n")];
        let report = check_modules(&pin.modules.baseline, &sources);
        assert!(update_baseline(&path, &text, &pin, &[], &report, &BTreeMap::new()).unwrap());
        let after = Pin::parse(&std::fs::read_to_string(&path).unwrap()).unwrap();
        assert_eq!(after.modules.baseline, baseline(&["crates/a/src/old.rs"]));

        // The budgets of `[functions.no]` are lowered in the same write.
        let (path, text) = scratch_pin("budgets", &[]);
        let text = text.replace(
            "[modules]",
            "[functions]\nenforce = false\n[functions.no]\na = 3\n\n[modules]",
        );
        let pin = Pin::parse(&text).unwrap();
        let noes = BTreeMap::from([("a".to_owned(), 2)]);
        let report = check_modules(&[], &[]);
        assert!(update_baseline(&path, &text, &pin, &[], &report, &noes).unwrap());
        let after = Pin::parse(&std::fs::read_to_string(&path).unwrap()).unwrap();
        assert_eq!(after.functions.no, noes);

        // A file with no answer blocks the write: the list does not grow.
        let (path, text) = scratch_pin("grow", &["crates/a/src/gone.rs"]);
        let pin = Pin::parse(&text).unwrap();
        let sources = [source(
            "crates/a/src/new.rs",
            "fn f(x: u8) -> bool { x > 1 }\n",
        )];
        let report = check_modules(&pin.modules.baseline, &sources);
        assert!(!update_baseline(&path, &text, &pin, &[], &report, &BTreeMap::new()).unwrap());
        assert_eq!(
            std::fs::read_to_string(&path).unwrap(),
            text,
            "nothing written"
        );

        // A crate with no answer blocks it too.
        let report = check_modules(&pin.modules.baseline, &[]);
        let crate_problems = vec!["d: neither".to_owned()];
        assert!(
            !update_baseline(
                &path,
                &text,
                &pin,
                &crate_problems,
                &report,
                &BTreeMap::new()
            )
            .unwrap()
        );
        assert_eq!(
            std::fs::read_to_string(&path).unwrap(),
            text,
            "nothing written"
        );
    }
}
