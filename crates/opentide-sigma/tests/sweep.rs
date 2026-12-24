//! A sweep of SigmaHQ's rules: every `.yml`/`.yaml`/`.sigma` file in the `rules*` folders of
//! `$SIGMA_SWEEP_DIR` must parse
//! without a syntax error and round-trip byte for byte. The repository carries no Sigma rules, so the
//! tests are ignored and read a checkout of SigmaHQ/sigma from the environment; run without it, or
//! over fewer than `MIN_RULES` files, they fail:
//!
//! ```text
//! SIGMA_SWEEP_DIR=/path/to/sigma cargo test -p opentide-sigma --test sweep -- --ignored --nocapture
//! ```

#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::path::{Path, PathBuf};

/// Fewer files than this is not SigmaHQ's rules (3807 in its `rules*` folders at the commit
/// `oracle.yml` pins).
const MIN_RULES: usize = 3_500;

fn sweep_dir() -> String {
    std::env::var("SIGMA_SWEEP_DIR").expect("SIGMA_SWEEP_DIR names a checkout of SigmaHQ/sigma")
}

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            collect(&path, out);
        } else if matches!(
            path.extension().and_then(|e| e.to_str()),
            Some("yml" | "yaml" | "sigma")
        ) {
            out.push(path);
        }
    }
}

/// The files under the `rules*` folders of `dir` (SigmaHQ's repository: its `deprecated`,
/// `unsupported`, `tests` and `.github` are no rules that pySigma loads; where there is no `rules*`
/// folder, the directory itself).
fn rule_files(dir: &str) -> Vec<PathBuf> {
    let roots: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| {
            path.is_dir()
                && path
                    .file_name()
                    .is_some_and(|name| name.to_string_lossy().starts_with("rules"))
        })
        .collect();
    let mut files = Vec::new();
    if roots.is_empty() {
        collect(Path::new(dir), &mut files);
    }
    for root in &roots {
        collect(root, &mut files);
    }
    files.sort();
    assert!(files.len() >= MIN_RULES, "{} files to sweep", files.len());
    files
}

#[test]
#[ignore = "needs a SigmaHQ/sigma checkout (SIGMA_SWEEP_DIR)"]
fn every_rule_parses() {
    let dir = sweep_dir();
    let files = rule_files(&dir);
    let (mut parsed, mut failed) = (0usize, Vec::new());
    for path in &files {
        let text = std::fs::read_to_string(path).unwrap();
        let (rebuilt, errors) = opentide_sigma::debug_roundtrip(&text);
        if rebuilt != text {
            failed.push(format!("{}: tree does not round-trip", path.display()));
        } else if errors > 0 {
            let first = opentide_sigma::debug_errors(&text);
            failed.push(format!(
                "{}: {}",
                path.display(),
                first.first().map_or(String::new(), |e| format!(
                    "{} at {:?}",
                    e.message,
                    e.gap.end()
                ))
            ));
        } else {
            parsed += 1;
        }
    }
    eprintln!(
        "swept {} files: {parsed} parsed, {} with errors",
        files.len(),
        failed.len()
    );
    for line in &failed {
        eprintln!("  {line}");
    }
    assert!(failed.is_empty(), "{} files failed", failed.len());
}

/// Every rule file ([`rule_files`]) of `$SIGMA_SWEEP_DIR` through the checks (`analyze`, the
/// standard dialect): the
/// number of files with an error and with a warning, and each code with its count and its first
/// file. SigmaHQ's rules all load in pySigma (its CI runs `sigma check` on them), so an error
/// here is a bug of a check or of the rule; the test lists them and fails on any.
///
/// ```text
/// SIGMA_SWEEP_DIR=/path/to/sigma cargo test -p opentide-sigma --test sweep -- --ignored --nocapture
/// ```
#[test]
#[ignore = "needs a SigmaHQ/sigma checkout (SIGMA_SWEEP_DIR)"]
fn every_rule_checks() {
    use opentide_core::Severity;
    use std::collections::BTreeMap;

    let dir = sweep_dir();
    let files = rule_files(&dir);
    // Code and severity -> (findings, files holding one, the first file and message).
    let mut codes: BTreeMap<(String, &str), (usize, usize, String)> = BTreeMap::new();
    let (mut with_error, mut with_warning, mut clean, mut total) = (0, 0, 0, 0);
    for path in &files {
        let text = std::fs::read_to_string(path).unwrap();
        total += 1;
        let diagnostics =
            opentide_sigma::analyze(&text, opentide_sigma::Dialect::Standard).diagnostics;
        let mut seen: Vec<(String, &str)> = Vec::new();
        for d in &diagnostics {
            let severity = match d.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
                _ => "hint",
            };
            let key = (d.code.clone(), severity);
            let entry = codes.entry(key.clone()).or_insert_with(|| {
                (
                    0,
                    0,
                    format!(
                        "{}:{}: {}",
                        path.strip_prefix(&dir).unwrap_or(path).display(),
                        d.range.start.line + 1,
                        d.message
                    ),
                )
            });
            entry.0 += 1;
            if !seen.contains(&key) {
                seen.push(key);
                entry.1 += 1;
            }
        }
        let has = |s: &str| seen.iter().any(|(_, sev)| *sev == s);
        with_error += usize::from(has("error"));
        with_warning += usize::from(has("warning"));
        clean += usize::from(seen.is_empty());
    }
    eprintln!(
        "checked {total} files: {with_error} with an error, {with_warning} with a warning, {clean} without a finding"
    );
    for ((code, severity), (findings, in_files, first)) in &codes {
        eprintln!("  {code} {severity}: {findings} findings in {in_files} files; first {first}");
    }
    assert_eq!(with_error, 0, "{with_error} files with an error");
}
