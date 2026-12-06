//! `triage <dir>`: the crashes of a folder grouped by signature, one minimised input each
//! (#2762).
//!
//! The inputs are the files of the folders given and of the folders named `crashes` under them,
//! whatever depth (a run's `crashes/`, a run's folder, a downloaded artifact of several). Each has the signature its sidecar says, or, with none, the one
//! a probe finds. The target is the sidecar's, or the one named by `--target`, or a folder's
//! name on the path that is a target. Per signature the smallest input is run again (a crash that no
//! longer happens is reported, not minimised), shrunk while it keeps its signature, and written to
//! `--out` as `<name>` with its `<name>.json`.

use crate::crashes;
use crate::guard::{self, Failure};
use crate::probe::{self, Budget};
use anyhow::{Context, Result, bail};
use serde::Serialize;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// What `triage` is given.
#[derive(Debug)]
pub struct Options {
    /// The engine, which runs the probes.
    pub exe: PathBuf,
    /// The folders to read.
    pub dirs: Vec<PathBuf>,
    /// The target of an input that names none.
    pub target: Option<String>,
    /// Where the minimised inputs go.
    pub out: PathBuf,
    /// The most probes to shrink one crash.
    pub max_probes: usize,
    /// The most time to shrink one crash.
    pub time: Duration,
    /// The resident-set cap of a probe, in megabytes.
    pub rss_limit_mb: u64,
}

/// One crash: what `triage` found of a signature.
#[derive(Debug, Serialize, PartialEq, Eq)]
pub struct Crash {
    /// The grouping key.
    pub signature: String,
    /// The failure's kind.
    pub kind: guard::Kind,
    /// The target.
    pub target: String,
    /// The panic's message as it was.
    pub message: String,
    /// Where it was, when it was a panic.
    pub location: Option<String>,
    /// The inputs of this signature found.
    pub inputs: Vec<PathBuf>,
    /// Whether the smallest input still fails with the signature.
    pub reproduces: bool,
    /// The size of the smallest input found.
    pub size: usize,
    /// The size after shrinking (`size` when it does not reproduce).
    pub minimised_size: usize,
    /// Where the minimised input is.
    pub minimised: PathBuf,
}

/// The target named by a folder on `path`, when it is one of `targets`.
fn target_in_path<'a>(path: &Path, targets: &[&'a str]) -> Option<&'a str> {
    path.components()
        .rev()
        .filter_map(|part| part.as_os_str().to_str())
        .find_map(|part| targets.iter().copied().find(|target| *target == part))
}

/// One signature's failure and its inputs with their sizes.
type Group = (Failure, Vec<(PathBuf, usize)>);

/// The inputs of `dir` itself and of every folder named `crashes` under it, at any depth: a run's
/// folder (`<out>/crashes`, and its corpus left alone) and an artifact of several are read
/// the same way.
fn walk(dir: &Path, top: bool, found: &mut Vec<PathBuf>) -> Result<()> {
    if top || dir.file_name().is_some_and(|name| name == "crashes") {
        found.extend(crashes::inputs(dir)?);
    }
    let mut folders = Vec::new();
    for entry in std::fs::read_dir(dir).with_context(|| dir.display().to_string())? {
        let path = entry?.path();
        if path.is_dir() {
            folders.push(path);
        }
    }
    folders.sort();
    for folder in folders {
        walk(&folder, false, found)?;
    }
    Ok(())
}

/// The crashes under `options.dirs`, grouped and minimised.
///
/// # Errors
/// When a folder cannot be read, or an input names no target.
pub fn triage(options: &Options, targets: &[&str]) -> Result<Vec<Crash>> {
    let mut files = Vec::new();
    for dir in &options.dirs {
        if !dir.is_dir() {
            bail!("{} is not a folder", dir.display());
        }
        walk(dir, true, &mut files)?;
    }
    // signature key -> (target, signature, inputs with their sizes)
    let mut groups: BTreeMap<(String, String), Group> = BTreeMap::new();
    for path in files {
        let size = usize::try_from(std::fs::metadata(&path)?.len()).unwrap_or(usize::MAX);
        let sidecar = guard::sidecar_of(&path).and_then(|path| guard::read(&path));
        let target = sidecar
            .as_ref()
            .map(|signature| signature.target.clone())
            .or_else(|| options.target.clone())
            .or_else(|| target_in_path(&path, targets).map(str::to_string))
            .with_context(|| {
                format!(
                    "{} has no signature and no target: name one with --target",
                    path.display()
                )
            })?;
        let signature = match sidecar {
            Some(signature) => signature,
            None => match probe::probe(&options.exe, &target, &path, options.rss_limit_mb)? {
                Some(signature) => signature,
                // It passes now: grouped under a key of its own, reported as not reproducing.
                None => Failure::new(
                    guard::Kind::Crash,
                    "does not fail any more",
                    None,
                    None,
                    &target,
                    &std::fs::read(&path)?,
                ),
            },
        };
        let group = groups
            .entry((target, signature.signature.clone()))
            .or_insert_with(|| (signature, Vec::new()));
        group.1.push((path, size));
    }
    std::fs::create_dir_all(&options.out).with_context(|| options.out.display().to_string())?;
    let mut crashes = Vec::new();
    for ((target, key), (signature, mut inputs)) in groups {
        inputs.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)));
        let (smallest, size) = inputs[0].clone();
        let bytes = std::fs::read(&smallest)?;
        let budget = Budget {
            probes: options.max_probes,
            time: options.time,
        };
        // Whether a candidate keeps the signature, through a probe of its own.
        let scratch = tempfile::tempdir().context("make a scratch directory")?;
        let candidate_path = scratch.path().join("candidate");
        let mut fails = |candidate: &[u8]| {
            std::fs::write(&candidate_path, candidate).is_ok()
                && probe::probe(&options.exe, &target, &candidate_path, options.rss_limit_mb)
                    .ok()
                    .flatten()
                    .is_some_and(|found| found.signature == key)
        };
        let reproduces = fails(&bytes);
        let minimised = if reproduces {
            probe::shrink(&bytes, budget, &mut fails).bytes
        } else {
            bytes.clone()
        };
        let mut result = Failure::new(
            signature.kind,
            &signature.message,
            signature.location.as_deref(),
            None,
            &target,
            &minimised,
        );
        result.signature.clone_from(&key);
        let written = options.out.join(&result.input);
        std::fs::write(&written, &minimised)?;
        std::fs::write(
            options.out.join(format!("{}.json", result.input)),
            serde_json::to_string(&result)?,
        )?;
        crashes.push(Crash {
            signature: key,
            kind: signature.kind,
            target,
            message: signature.message,
            location: signature.location,
            inputs: inputs.into_iter().map(|(path, _)| path).collect(),
            reproduces,
            size,
            minimised_size: minimised.len(),
            minimised: written,
        });
    }
    Ok(crashes)
}

/// `bytes` as text a terminal can show: printable ASCII as is, the rest as `\xNN`, `\n` and `\t`.
#[must_use]
pub fn escape(bytes: &[u8]) -> String {
    bytes
        .iter()
        .flat_map(|&byte| std::ascii::escape_default(byte))
        .map(char::from)
        .collect()
}

/// The report `triage` prints.
///
/// # Errors
/// When a minimised input cannot be read back.
pub fn render(crashes: &[Crash]) -> Result<String> {
    use std::fmt::Write;
    let mut text = String::new();
    let _ = writeln!(text, "triage: {} crash(es)", crashes.len());
    for crash in crashes {
        let _ = writeln!(
            text,
            "\n{} [{}] target {}",
            crash.signature,
            kind_name(crash.kind),
            crash.target
        );
        let _ = writeln!(text, "  inputs: {}", crash.inputs.len());
        if !crash.reproduces {
            let _ = writeln!(text, "  does not reproduce: the input passes now");
        }
        let _ = writeln!(
            text,
            "  minimised: {} -> {} bytes, {}",
            crash.size,
            crash.minimised_size,
            crash.minimised.display()
        );
        let bytes = std::fs::read(&crash.minimised)?;
        let shown: String = escape(&bytes).chars().take(400).collect();
        let _ = writeln!(text, "  input: {shown}");
    }
    Ok(text)
}

fn kind_name(kind: guard::Kind) -> &'static str {
    match kind {
        guard::Kind::Panic => "panic",
        guard::Kind::Timeout => "timeout",
        guard::Kind::OutOfMemory => "out-of-memory",
        guard::Kind::Crash => "crash",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_target_is_found_in_the_path() {
        let targets = ["kql", "spl"];
        assert_eq!(
            target_in_path(Path::new("/a/kql/crashes/x"), &targets),
            Some("kql")
        );
        assert_eq!(
            target_in_path(Path::new("/a/spl/kql/x"), &targets),
            Some("kql")
        );
        assert_eq!(target_in_path(Path::new("/a/b/x"), &targets), None);
    }

    #[test]
    fn bytes_are_shown_escaped() {
        assert_eq!(escape(b"a\n\x00\"\xff"), "a\\n\\x00\\\"\\xff");
    }

    #[test]
    fn the_runs_figures_under_stats_are_not_an_input_but_a_loose_file_is() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        std::fs::create_dir(dir.path().join("stats")).expect("a folder");
        std::fs::write(dir.path().join("stats/summary.json"), "{}").expect("a file");
        let mut found = Vec::new();
        walk(dir.path(), true, &mut found).expect("a walk");
        assert!(found.is_empty(), "{found:?}");
        // The layout this guards against: the same file at the top of the run's folder.
        std::fs::write(dir.path().join("summary.json"), "{}").expect("a file");
        walk(dir.path(), true, &mut found).expect("a walk");
        assert_eq!(found.len(), 1, "{found:?}");
    }

    #[test]
    fn a_folder_that_is_not_one_is_an_error() {
        let options = Options {
            exe: PathBuf::from("/nonexistent"),
            dirs: vec![PathBuf::from("/nonexistent/folder")],
            target: None,
            out: PathBuf::from("/nonexistent/out"),
            max_probes: 1,
            time: Duration::from_secs(1),
            rss_limit_mb: 0,
        };
        assert!(triage(&options, &[]).is_err());
    }
}
