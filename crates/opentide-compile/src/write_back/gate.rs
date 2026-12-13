//! Validated or nothing: the whole write-back is applied to a copy of the
//! workspace, and the validate entry point runs on the copy. A write-back that
//! fails it is not written, and the finding that broke it is named.

use std::collections::{BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_workspace::validate::{Options, Validation};
use opentide_workspace::{Diagnostic, FileSystem, MemoryFs, Workspace, WriteFs, fs::EntryKind};

use super::{FileEdit, WriteBack};

/// Proof that [`apply_to_copy`] validated a write-back: only a valid
/// [`Verdict`] yields one, and [`apply`] takes it, so nothing is written that
/// did not pass the gate. It names the write-back it was issued for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Validated {
    digest: u64,
}

/// A fingerprint of the files a write-back writes, and what it reads first.
fn digest(write_back: &WriteBack) -> u64 {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let mut hasher = DefaultHasher::new();
    for file in &write_back.files {
        file.path.hash(&mut hasher);
        file.before.hash(&mut hasher);
        file.after.hash(&mut hasher);
    }
    hasher.finish()
}

/// What validating the copy found.
#[derive(Clone, Debug)]
pub struct Verdict {
    /// Whether `validate` passed on the copy.
    pub valid: bool,
    /// What it reported: errors, and warnings that fail the run.
    pub diagnostics: Vec<Diagnostic>,
    /// The findings (indexes into the findings given to [`super::plan`]) whose
    /// edits break validation alone; empty when the copy passes, or when the
    /// workspace failed before the write-back.
    pub broke: Vec<usize>,
    /// Why no copy could be made or validated, when that is why it failed.
    pub error: Option<String>,
    /// The workspace failed `validate` before the write-back, so no finding is
    /// to blame for what the copy reports.
    pub baseline_failed: bool,
    /// The proof [`apply`] takes: `Some` exactly when `valid`.
    pub proof: Option<Validated>,
}

/// The folders a copy leaves out.
const SKIPPED: [&str; 4] = [".git", "node_modules", "target", ".venv"];

/// The largest file a copy takes (an object, a configuration, a state file).
const LARGEST: usize = 16 * 1024 * 1024;

/// A copy of `ws` in memory with `files` written over it, opened as a
/// workspace of its own. It is a faithful one: a symbolic link inside the
/// root is followed (a linked object is indexed, as in the workspace), a
/// folder is entered once, and a file over [`LARGEST`] fails the copy rather
/// than going missing from it.
pub(crate) fn copy_with(ws: &Workspace, files: &[FileEdit]) -> Result<Workspace, String> {
    let mem = Arc::new(MemoryFs::new());
    let source = ws.fs();
    let root = ws.root().to_path_buf();
    let inside = source.resolve(&root);
    let mut entered: HashSet<PathBuf> = HashSet::new();
    let mut stack: Vec<PathBuf> = vec![root.clone()];
    while let Some(dir) = stack.pop() {
        if !entered.insert(source.resolve(&dir)) {
            continue;
        }
        mem.create_dir(&dir);
        let entries = source
            .read_dir(&dir)
            .map_err(|error| format!("{} cannot be listed: {error}", dir.display()))?;
        for entry in entries {
            let path = dir.join(&entry.file_name);
            match entry.kind {
                // The folders a copy leaves out are the root's own.
                EntryKind::Dir if dir == root && SKIPPED.contains(&entry.name.as_str()) => {}
                // A linked folder is followed only when it lies inside the
                // root: one that leaves it is not the workspace's.
                EntryKind::Dir if entry.symlink && !source.resolve(&path).starts_with(&inside) => {}
                EntryKind::Dir => stack.push(path),
                EntryKind::File => {
                    let bytes = source
                        .read(&path)
                        .map_err(|error| format!("{} cannot be read: {error}", path.display()))?;
                    if bytes.len() > LARGEST {
                        return Err(format!(
                            "{} is over {} MiB: a copy would not hold it",
                            path.display(),
                            LARGEST / (1024 * 1024)
                        ));
                    }
                    mem.write(&path, bytes);
                }
                EntryKind::Other => {}
            }
        }
    }
    for file in files {
        mem.write(&file.path, file.after.clone().into_bytes());
    }
    Workspace::open(mem as Arc<dyn FileSystem>, ws.options().clone())
        .map_err(|error| format!("the copy does not open: {error}"))
}

/// `validate`'s run with the checks this crate can supply: every check but the
/// offline query engines (the command line passes its own).
pub fn default_validate(ws: &mut Workspace) -> Validation {
    let options = Options {
        check: None,
        selection: None,
        strict: false,
        queries: opentide_workspace::validate::QueriesMode::default(),
        query_check: None,
        cve_check: None,
        platform_configurations: None,
        compile_check: Some(&crate::validate::Compilers),
        memo: None,
        stop: None,
    };
    ws.validate(&options)
}

/// Applies `write_back` to a copy of `ws` and validates the copy with
/// `validate` (`opentide validate`'s own entry point; [`default_validate`]
/// where the host has no more).
pub fn apply_to_copy(
    write_back: &WriteBack,
    ws: &Workspace,
    validate: &dyn Fn(&mut Workspace) -> Validation,
) -> Verdict {
    if write_back.files.is_empty() {
        return Verdict {
            valid: true,
            diagnostics: Vec::new(),
            broke: Vec::new(),
            error: None,
            baseline_failed: false,
            proof: Some(Validated {
                digest: digest(write_back),
            }),
        };
    }
    let run = |files: &[FileEdit]| -> Result<Validation, String> {
        let mut copy = copy_with(ws, files)?;
        Ok(validate(&mut copy))
    };
    let validation = match run(&write_back.files) {
        Ok(validation) => validation,
        Err(error) => {
            return Verdict {
                valid: false,
                diagnostics: Vec::new(),
                broke: Vec::new(),
                error: Some(error),
                baseline_failed: false,
                proof: None,
            };
        }
    };
    if !validation.failed {
        return Verdict {
            valid: true,
            diagnostics: Vec::new(),
            broke: Vec::new(),
            error: None,
            baseline_failed: false,
            proof: Some(Validated {
                digest: digest(write_back),
            }),
        };
    }
    let diagnostics: Vec<Diagnostic> = validation
        .report
        .issues
        .iter()
        .chain(&validation.report.warnings)
        .cloned()
        .collect();
    // A workspace that failed before the write-back blames no finding.
    let baseline_failed = run(&[]).is_ok_and(|baseline| baseline.failed);
    let broke = if baseline_failed {
        Vec::new()
    } else {
        blame(write_back, ws, &diagnostics, &run)
    };
    Verdict {
        valid: false,
        diagnostics,
        broke,
        error: None,
        baseline_failed,
        proof: None,
    }
}

/// The findings that break validation when their edits are made alone,
/// among those whose files the diagnostics name.
fn blame(
    write_back: &WriteBack,
    ws: &Workspace,
    diagnostics: &[Diagnostic],
    run: &dyn Fn(&[FileEdit]) -> Result<Validation, String>,
) -> Vec<usize> {
    let named: BTreeSet<&Path> = diagnostics
        .iter()
        .filter_map(|diagnostic| diagnostic.file_path.as_deref())
        .collect();
    let mut candidates: BTreeSet<usize> = write_back
        .files
        .iter()
        .filter(|file| named.contains(file.path.as_path()))
        .flat_map(|file| file.findings.iter().copied())
        .collect();
    if candidates.is_empty() {
        candidates = write_back.resolved();
    }
    if candidates.len() == 1 {
        return candidates.into_iter().collect();
    }
    let mut broke = Vec::new();
    for finding in candidates.into_iter().take(32) {
        let rendered = write_back.render_only(ws, finding);
        if rendered.files.is_empty() {
            continue;
        }
        if run(&rendered.files).is_ok_and(|validation| validation.failed) {
            broke.push(finding);
        }
    }
    broke
}

/// What [`apply`] wrote.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Applied {
    /// The files written, in order.
    pub written: Vec<PathBuf>,
}

/// Why [`apply`] wrote nothing, or not everything.
#[derive(Debug)]
pub enum ApplyError {
    /// The proof was issued for another write-back, or none passed the gate.
    NotValidated,
    /// A file is no longer what the plan read: nothing was written.
    Changed(PathBuf),
    /// A write failed. The files written before it were put back, except the
    /// ones in `not_restored`, which hold the new text.
    Io {
        /// The file.
        path: PathBuf,
        /// The error.
        error: String,
        /// The files written before it that could not be put back.
        not_restored: Vec<PathBuf>,
    },
}

impl std::fmt::Display for ApplyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotValidated => f.write_str("the write-back did not pass the validate gate"),
            Self::Changed(path) => write!(f, "{} changed since the plan was made", path.display()),
            Self::Io {
                path,
                error,
                not_restored,
            } if not_restored.is_empty() => write!(
                f,
                "{} cannot be written: {error} (the files written before it were put back)",
                path.display()
            ),
            Self::Io {
                path,
                error,
                not_restored,
            } => write!(
                f,
                "{} cannot be written: {error}; these files could not be put back and hold the new text: {}",
                path.display(),
                not_restored
                    .iter()
                    .map(|path| path.display().to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}

impl std::error::Error for ApplyError {}

/// Writes the plan's files: each only while it still holds the text the plan
/// read, and all of them put back when one fails. `proof` is the
/// [`Verdict::proof`] of this very write-back: a write-back that did not pass
/// [`apply_to_copy`] cannot be written.
///
/// # Errors
///
/// [`ApplyError::NotValidated`] when `proof` was not issued for this
/// write-back; [`ApplyError::Changed`] when a file differs from the plan's
/// `before` (nothing is written); [`ApplyError::Io`] when a write fails.
pub fn apply(
    write_back: &WriteBack,
    fs: &dyn WriteFs,
    proof: &Validated,
) -> Result<Applied, ApplyError> {
    if proof.digest != digest(write_back) {
        return Err(ApplyError::NotValidated);
    }
    for file in &write_back.files {
        match fs.read(&file.path) {
            Ok(bytes) if bytes == file.before.as_bytes() => {}
            _ => return Err(ApplyError::Changed(file.path.clone())),
        }
    }
    let mut written: Vec<&FileEdit> = Vec::new();
    for file in &write_back.files {
        match fs.replace(&file.path, file.before.as_bytes(), file.after.as_bytes()) {
            Ok(()) => written.push(file),
            Err(error) => {
                // Every file written before is put back: a failed restore does
                // not stop the others, and is named.
                let not_restored: Vec<PathBuf> = written
                    .iter()
                    .filter(|done| {
                        fs.replace(&done.path, done.after.as_bytes(), done.before.as_bytes())
                            .is_err()
                    })
                    .map(|done| done.path.clone())
                    .collect();
                return Err(ApplyError::Io {
                    path: file.path.clone(),
                    error: error.to_string(),
                    not_restored,
                });
            }
        }
    }
    Ok(Applied {
        written: written.iter().map(|file| file.path.clone()).collect(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_workspace::{Options, RootOptions};

    fn workspace(extra: &[(&str, Vec<u8>)]) -> (Workspace, Arc<MemoryFs>) {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations/platforms");
        fs.create_dir("/ws/objects/rules");
        for (path, bytes) in extra {
            fs.write(path, bytes.clone());
        }
        let ws = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        (ws, fs)
    }

    #[test]
    fn the_skipped_folders_are_the_roots_own() {
        let (ws, _) = workspace(&[
            ("/ws/.git/HEAD", b"ref".to_vec()),
            ("/ws/target/x", b"t".to_vec()),
            ("/ws/objects/rules/nested/target/y", b"kept".to_vec()),
            ("/ws/objects/rules/nested/.git/z", b"kept".to_vec()),
            ("/ws/docs/node_modules/m", b"kept".to_vec()),
        ]);
        let copy = copy_with(&ws, &[]).unwrap();
        let has = |path: &str| copy.fs().read(Path::new(path)).is_ok();
        assert!(!has("/ws/.git/HEAD"));
        assert!(!has("/ws/target/x"));
        assert!(has("/ws/objects/rules/nested/target/y"));
        assert!(has("/ws/objects/rules/nested/.git/z"));
        assert!(has("/ws/docs/node_modules/m"));
    }

    #[test]
    fn a_file_over_the_limit_fails_the_copy_instead_of_going_missing() {
        let (ws, _) = workspace(&[("/ws/objects/rules/big.bin", vec![0; LARGEST + 1])]);
        let error = copy_with(&ws, &[]).map(|_| ()).unwrap_err();
        assert!(
            error.contains("big.bin") && error.contains("16 MiB"),
            "{error}"
        );
        let (ws, _) = workspace(&[("/ws/objects/rules/edge.bin", vec![0; LARGEST])]);
        assert!(
            copy_with(&ws, &[]).is_ok(),
            "a file of exactly the limit is copied"
        );
    }

    #[test]
    fn the_copy_holds_the_edits_over_the_files() {
        let (ws, _) = workspace(&[("/ws/a.txt", b"before".to_vec())]);
        let edit = FileEdit {
            path: PathBuf::from("/ws/a.txt"),
            object: None,
            paths: Vec::new(),
            findings: vec![0],
            before: "before".to_owned(),
            after: "after".to_owned(),
        };
        let copy = copy_with(&ws, &[edit]).unwrap();
        assert_eq!(copy.fs().read(Path::new("/ws/a.txt")).unwrap(), b"after");
        assert_eq!(ws.fs().read(Path::new("/ws/a.txt")).unwrap(), b"before");
    }
}
