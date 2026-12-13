//! Validated or nothing: the whole write-back is applied to a copy of the
//! workspace, and the validate entry point runs on the copy. A write-back that
//! fails it is not written, and the finding that broke it is named.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_workspace::validate::{Options, Validation};
use opentide_workspace::{
    Diagnostic, FileSystem, MemoryFs, Workspace, WriteError, WriteFs, fs::EntryKind,
};

use super::{FileEdit, WriteBack};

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
}

/// The folders a copy leaves out.
const SKIPPED: [&str; 4] = [".git", "node_modules", "target", ".venv"];

/// The largest file a copy takes (an object, a configuration, a state file).
const LARGEST: usize = 16 * 1024 * 1024;

/// A copy of `ws` in memory with `files` written over it, opened as a
/// workspace of its own.
pub(crate) fn copy_with(ws: &Workspace, files: &[FileEdit]) -> Result<Workspace, String> {
    let mem = Arc::new(MemoryFs::new());
    let source = ws.fs();
    let mut stack: Vec<PathBuf> = vec![ws.root().to_path_buf()];
    while let Some(dir) = stack.pop() {
        mem.create_dir(&dir);
        let entries = source
            .read_dir(&dir)
            .map_err(|error| format!("{} cannot be listed: {error}", dir.display()))?;
        for entry in entries {
            let path = dir.join(&entry.file_name);
            if entry.symlink {
                continue;
            }
            match entry.kind {
                EntryKind::Dir if !SKIPPED.contains(&entry.name.as_str()) => stack.push(path),
                EntryKind::File => {
                    let bytes = source
                        .read(&path)
                        .map_err(|error| format!("{} cannot be read: {error}", path.display()))?;
                    if bytes.len() <= LARGEST {
                        mem.write(&path, bytes);
                    }
                }
                _ => {}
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
    let all = write_back.resolved();
    let mut broke = Vec::new();
    for finding in candidates.into_iter().take(32) {
        let skip: BTreeSet<usize> = all
            .iter()
            .copied()
            .filter(|other| *other != finding)
            .collect();
        let rendered = write_back.render_without(ws, &skip);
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
    /// A file is no longer what the plan read: nothing was written.
    Changed(PathBuf),
    /// A write failed. The files written before it were put back where
    /// `restored` says.
    Io {
        /// The file.
        path: PathBuf,
        /// The error.
        error: String,
        /// Whether the files written before were restored.
        restored: bool,
    },
}

impl std::fmt::Display for ApplyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Changed(path) => write!(f, "{} changed since the plan was made", path.display()),
            Self::Io {
                path,
                error,
                restored,
            } => write!(
                f,
                "{} cannot be written: {error}{}",
                path.display(),
                if *restored {
                    " (the files written before it were put back)"
                } else {
                    ""
                }
            ),
        }
    }
}

impl std::error::Error for ApplyError {}

/// Writes the plan's files: each only while it still holds the text the plan
/// read, and all of them put back when one fails.
///
/// # Errors
///
/// [`ApplyError::Changed`] when a file differs from the plan's `before`
/// (nothing is written); [`ApplyError::Io`] when a write fails.
pub fn apply(write_back: &WriteBack, fs: &dyn WriteFs) -> Result<Applied, ApplyError> {
    for file in &write_back.files {
        match fs.read(&file.path) {
            Ok(bytes) if bytes == file.before.as_bytes() => {}
            _ => return Err(ApplyError::Changed(file.path.clone())),
        }
    }
    let mut written: Vec<&FileEdit> = Vec::new();
    for file in &write_back.files {
        let result = fs.replace(&file.path, file.before.as_bytes(), file.after.as_bytes());
        match result {
            Ok(()) => written.push(file),
            Err(error) => {
                let restored = written.iter().all(|done| {
                    fs.replace(&done.path, done.after.as_bytes(), done.before.as_bytes())
                        .is_ok()
                });
                let error = match error {
                    WriteError::Changed => "the file changed".to_owned(),
                    WriteError::Io(error) => error.to_string(),
                };
                return Err(ApplyError::Io {
                    path: file.path.clone(),
                    error,
                    restored,
                });
            }
        }
    }
    Ok(Applied {
        written: written.iter().map(|file| file.path.clone()).collect(),
    })
}
