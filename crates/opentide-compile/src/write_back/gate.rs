//! Validated or nothing: the whole write-back is laid over the workspace as an
//! overlay (no copy: reads go to the workspace, except the files written), and
//! the validate entry point runs on it. A write-back that
//! fails it is not written, and the finding that broke it is named.

use std::collections::{BTreeSet, HashMap};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_workspace::fs::{DirEntry, EntryKind};
use opentide_workspace::validate::{Options, PlatformConfigurations, QueryCheck, Validation};
use opentide_workspace::{Diagnostic, FileSystem, Workspace, WriteFs};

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

/// A filesystem that reads through to the workspace's own, except the files a
/// write-back writes, which read as their new text. It writes nothing, copies
/// nothing and follows no link of its own, so a workspace opened on it sees
/// what `opentide validate` would see once the write-back is made.
struct Overlay {
    inner: Arc<dyn FileSystem>,
    files: HashMap<PathBuf, Vec<u8>>,
}

impl FileSystem for Overlay {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        match self.files.get(path) {
            Some(bytes) => Ok(bytes.clone()),
            None => self.inner.read(path),
        }
    }

    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        self.inner.kind(path)
    }

    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        self.inner.read_dir(path)
    }

    fn resolve(&self, path: &Path) -> PathBuf {
        self.inner.resolve(path)
    }
}

/// `ws` with `files` written over it, opened as a workspace of its own on an
/// [`Overlay`].
pub(crate) fn overlay_workspace(ws: &Workspace, files: &[FileEdit]) -> Result<Workspace, String> {
    let overlay = Overlay {
        inner: Arc::clone(ws.fs()),
        files: files
            .iter()
            .map(|file| (file.path.clone(), file.after.clone().into_bytes()))
            .collect(),
    };
    Workspace::open(Arc::new(overlay), ws.options().clone())
        .map_err(|error| format!("the workspace with the write-back does not open: {error}"))
}

/// What the gate's validation may be given beyond what this crate runs itself:
/// the offline query engines and the plugin platforms' block checks, which
/// the command line owns. They narrow nothing: a check passed here is a check
/// `opentide validate` runs.
#[derive(Clone, Copy, Default)]
pub struct GateOptions<'a> {
    /// The query analysis; without one the queries check reports nothing.
    pub query_check: Option<&'a dyn QueryCheck>,
    /// The plugin platforms' block checks.
    pub platform_configurations: Option<&'a dyn PlatformConfigurations>,
}

impl GateOptions<'_> {
    /// `opentide validate`'s own entry point over `ws`.
    fn validate(&self, ws: &mut Workspace) -> Validation {
        let options = Options {
            check: None,
            selection: None,
            strict: false,
            queries: opentide_workspace::validate::QueriesMode::default(),
            query_check: self.query_check,
            cve_check: None,
            platform_configurations: self.platform_configurations,
            compile_check: Some(&crate::validate::Compilers),
            memo: None,
            stop: None,
        };
        ws.validate(&options)
    }
}

/// Validates `ws` as it would stand once `write_back` is made, with
/// `opentide validate`'s own entry point, and issues the proof [`apply`]
/// takes when it passes. Nothing is copied or written.
pub fn apply_to_copy(write_back: &WriteBack, ws: &Workspace, options: &GateOptions<'_>) -> Verdict {
    validate_with(write_back, ws, &|copy| options.validate(copy))
}

/// [`apply_to_copy`] with the validation given: the seam its own tests use,
/// never public, since a validation a caller supplies could say anything.
pub(crate) fn validate_with(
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
        let mut copy = overlay_workspace(ws, files)?;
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
    use opentide_workspace::{MemoryFs, Options as WsOptions, RootOptions};

    fn workspace(extra: &[(&str, Vec<u8>)]) -> (Workspace, Arc<MemoryFs>) {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations/platforms");
        fs.create_dir("/ws/objects/rules");
        for (path, bytes) in extra {
            fs.write(path, bytes.clone());
        }
        let ws = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            WsOptions {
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

    fn edit(path: &str, before: &str, after: &str) -> FileEdit {
        FileEdit {
            path: PathBuf::from(path),
            object: None,
            paths: Vec::new(),
            findings: vec![0],
            before: before.to_owned(),
            after: after.to_owned(),
        }
    }

    #[test]
    fn the_overlay_reads_the_edited_files_as_written_and_the_rest_as_they_are() {
        let (ws, fs) = workspace(&[
            ("/ws/a.txt", b"before".to_vec()),
            ("/ws/b.txt", b"same".to_vec()),
            ("/ws/objects/rules/big.bin", vec![0; 20 * 1024 * 1024]),
        ]);
        let overlaid = overlay_workspace(&ws, &[edit("/ws/a.txt", "before", "after")]).unwrap();
        let read = |path: &str| overlaid.fs().read(Path::new(path)).unwrap();
        assert_eq!(read("/ws/a.txt"), b"after");
        assert_eq!(read("/ws/b.txt"), b"same");
        assert_eq!(
            read("/ws/objects/rules/big.bin").len(),
            20 * 1024 * 1024,
            "no size limit"
        );
        // The workspace itself is untouched, and nothing was written.
        assert_eq!(ws.fs().read(Path::new("/ws/a.txt")).unwrap(), b"before");
        assert_eq!(fs.read(Path::new("/ws/a.txt")).unwrap(), b"before");
    }

    #[test]
    fn the_overlay_lists_and_resolves_as_the_workspace_does() {
        let (ws, _) = workspace(&[("/ws/objects/rules/x.yaml", b"a: 1".to_vec())]);
        let overlaid = overlay_workspace(&ws, &[]).unwrap();
        let names = |fs: &Arc<dyn FileSystem>| {
            let mut names: Vec<String> = fs
                .read_dir(Path::new("/ws/objects/rules"))
                .unwrap()
                .into_iter()
                .map(|entry| entry.name)
                .collect();
            names.sort();
            names
        };
        assert_eq!(names(overlaid.fs()), names(ws.fs()));
        assert_eq!(names(ws.fs()), ["x.yaml"]);
        assert_eq!(
            overlaid.fs().kind(Path::new("/ws/objects/rules")).unwrap(),
            EntryKind::Dir
        );
        assert_eq!(
            overlaid.fs().resolve(Path::new("/ws/a/../b")),
            ws.fs().resolve(Path::new("/ws/a/../b"))
        );
    }

    #[test]
    fn a_workspace_with_a_linked_rules_folder_keeps_its_rules_under_the_overlay() {
        use std::os::unix::fs::symlink;
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().join("ws");
        let legacy = dir.path().join("legacy/Detection Rules");
        std::fs::create_dir_all(root.join(".opentide/configurations/platforms")).unwrap();
        std::fs::create_dir_all(root.join("objects")).unwrap();
        std::fs::create_dir_all(&legacy).unwrap();
        for (name, uuid) in [("one.yaml", 1), ("two.yaml", 2)] {
            std::fs::write(
                legacy.join(name),
                format!(
                    "name: R{uuid}\nmetadata:\n  uuid: 00000000-0000-4000-8003-00000000000{uuid}\n  schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n"
                ),
            )
            .unwrap();
        }
        symlink(&legacy, root.join("objects/rules")).unwrap();
        let ws = Workspace::open(
            Arc::new(opentide_workspace::OsFs),
            WsOptions {
                roots: RootOptions {
                    repo: Some(root.clone()),
                    cwd: root.clone(),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        let before = ws.index().rules().count();
        assert_eq!(before, 2, "the workspace indexes both linked rules");
        let overlaid = overlay_workspace(&ws, &[]).unwrap();
        assert_eq!(overlaid.index().rules().count(), 2);
    }
}
