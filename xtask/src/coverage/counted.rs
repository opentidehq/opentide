//! Which measured lines count, and what became of each: it ran, it did not, or a reason beside it
//! says why it cannot (#5255). Both `coverage gate` (whole crates) and `coverage new` (the lines a
//! change adds) read this.

use super::fuzz::{LcovFile, parse_lcov};
use super::source::{Lines, Source};
use super::{Member, REASONS_TABLE};
use anyhow::{Context, Result};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use xtask_verus::reasons::{self, Form, Reason};

/// The causes a line may give. Anything else has a test to write, or goes.
pub const CAUSES: [&str; 3] = [
    // A type, an earlier check or an invariant rules it out, and the compiler cannot see it.
    "unreachable",
    // The process is killed or replaced there, before it can write its counts.
    "process-ends",
    // The machine has to fail in a way that no test can bring about.
    "machine",
];

/// The name the Python package's reasons are counted under: `opentide` is a crate.
pub const PYTHON: &str = "python";

const RUST: Form<'static> = Form {
    tag: "uncovered",
    causes: &CAUSES,
    pending: false,
    comment: "//",
};

/// A mistake in a source file, at a line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Problem {
    /// The file, as it was given.
    pub path: PathBuf,
    /// The line, from 1.
    pub line: u32,
    /// What is wrong.
    pub message: String,
}

/// The reasons of some files: how many each crate has, and what is wrong with one.
#[derive(Debug, Default)]
pub struct Reasons {
    /// Per crate that has any.
    pub counts: BTreeMap<String, usize>,
    /// Per cause.
    pub causes: BTreeMap<String, usize>,
    /// Those that do not read.
    pub problems: Vec<Problem>,
}

impl Reasons {
    fn add(&mut self, krate: &str, path: &Path, text: &str, form: &Form<'_>) {
        // Every form of the tag holds it, a near miss too.
        if !text.to_ascii_lowercase().contains(form.tag) {
            return;
        }
        let skip = if form.comment == RUST.comment {
            reasons::lines_in_literals(text)
        } else {
            BTreeSet::new()
        };
        for reason in reasons::read(text, form, &skip) {
            match reason {
                Ok(reason) => {
                    *self.counts.entry(krate.to_owned()).or_default() += 1;
                    if let reasons::Cause::Named(cause) = reason.cause {
                        *self.causes.entry(cause).or_default() += 1;
                    }
                }
                Err(wrong) => self.problems.push(Problem {
                    path: path.to_path_buf(),
                    line: number(wrong.line),
                    message: wrong.message,
                }),
            }
        }
    }
}

fn number(line: usize) -> u32 {
    u32::try_from(line).unwrap_or(u32::MAX)
}

/// Every reason in the members' Rust files and in the Python package at `python`.
///
/// # Errors
///
/// A folder or a file cannot be read.
pub fn all_reasons(members: &[Member], python: &Path) -> Result<Reasons> {
    let mut found = Reasons::default();
    for member in members {
        let nested: Vec<&Path> = members
            .iter()
            .map(|other| other.dir.as_path())
            .filter(|dir| *dir != member.dir && dir.starts_with(&member.dir))
            .collect();
        for path in files_under(&member.dir, "rs", &nested)? {
            found.add(&member.name, &path, &read(&path)?, &RUST);
        }
    }
    let form = Form {
        comment: "#",
        ..RUST
    };
    for path in files_under(python, "py", &[])? {
        found.add(PYTHON, &path, &read(&path)?, &form);
    }
    Ok(found)
}

fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("read {}", path.display()))
}

/// The files under `dir` with the extension, sorted, without the folders in `skip` and those no
/// source of ours is in.
fn files_under(dir: &Path, extension: &str, skip: &[&Path]) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    let mut folders = vec![dir.to_path_buf()];
    while let Some(folder) = folders.pop() {
        let entries =
            std::fs::read_dir(&folder).with_context(|| format!("list {}", folder.display()))?;
        for entry in entries {
            let entry = entry.with_context(|| format!("list {}", folder.display()))?;
            let path = entry.path();
            // Not a link's target: `file_type` does not follow one.
            let kind = entry
                .file_type()
                .with_context(|| format!("read {}", path.display()))?;
            let hidden = entry.file_name().to_string_lossy().starts_with('.');
            let built = ["target", "node_modules", "__pycache__"]
                .iter()
                .any(|name| entry.file_name() == *name);
            if kind.is_dir() && !hidden && !built && !skip.contains(&path.as_path()) {
                folders.push(path);
            } else if kind.is_file() && path.extension().is_some_and(|found| found == extension) {
                found.push(path);
            }
        }
    }
    found.sort();
    Ok(found)
}

/// One measured file: the lines that count, by what became of them.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Counted {
    /// Lines a test ran.
    pub ran: BTreeSet<u32>,
    /// Lines no test ran, with a reason above them.
    pub excused: BTreeSet<u32>,
    /// Lines no test ran, with none.
    pub missed: BTreeSet<u32>,
    /// The files and folders of the modules it declares for tests only.
    pub(super) test_places: Vec<PathBuf>,
    /// The reasons that excuse nothing, or a line that runs.
    pub problems: Vec<Problem>,
}

/// Sorts a file's measured lines: `lines` holds each with how often it ran. A reason on a line
/// that `lines` does not know is not judged: the run did not compile that code.
///
/// # Errors
///
/// `text` is not Rust.
pub fn count(path: &Path, text: &str, lines: &BTreeMap<u32, u64>) -> Result<Counted> {
    let source = Source::parse(text).with_context(|| format!("read {}", path.display()))?;
    let shape = source.shape();
    let in_tests = |line: u32| shape.tests.iter().any(|item| item.contains(&line));
    let mut counted = Counted::default();
    for (&line, &times) in lines {
        // A line past the file's end or without code is llvm-cov's, not ours.
        if !shape.code.contains(&line) || in_tests(line) {
            continue;
        }
        if times > 0 {
            counted.ran.insert(line);
        } else {
            counted.missed.insert(line);
        }
    }
    if text.contains(RUST.tag) {
        let skip = reasons::lines_in_literals(text);
        for reason in reasons::read(text, &RUST, &skip).into_iter().flatten() {
            let below = source.below(number(reason.last_line));
            if let Err(message) = counted.excuse(below.as_ref(), in_tests) {
                counted.problems.push(problem(path, &reason, message));
            }
        }
    }
    for module in &shape.test_modules {
        counted.test_places.extend(module.places(path));
    }
    Ok(counted)
}

fn problem(path: &Path, reason: &Reason, message: String) -> Problem {
    Problem {
        path: path.to_path_buf(),
        line: number(reason.line),
        message,
    }
}

impl Counted {
    /// Takes the lines of `below`, what a reason stands above, as excused; or says why the reason
    /// is wrong.
    fn excuse(
        &mut self,
        below: Option<&Lines>,
        in_tests: impl Fn(u32) -> bool,
    ) -> Result<(), String> {
        let Some(below) = below else {
            return Err("this reason stands above no code".to_owned());
        };
        let (first, last) = (*below.start(), *below.end());
        if in_tests(first) {
            return Err("test code is not counted, and needs no reason".to_owned());
        }
        // The first line may run, as `if broken {` does, and the last, which closes it.
        if let Some(line) = self
            .ran
            .range(first..=last)
            .find(|&&line| line != first && line != last)
        {
            return Err(format!(
                "line {line}, which this reason excuses, runs: put the reason above the lines \
                 that cannot, or remove it"
            ));
        }
        let missed: Vec<u32> = self.missed.range(first..=last).copied().collect();
        if missed.is_empty() {
            if self.ran.range(first..=last).next().is_some() {
                return Err("the code below this reason runs: remove the reason".to_owned());
            }
            // Already excused by a reason around this one, or not compiled in this run.
            return if self.excused.range(first..=last).next().is_some() {
                Err("a reason above already excuses this code: remove one".to_owned())
            } else {
                Ok(())
            };
        }
        for line in missed {
            self.missed.remove(&line);
            self.excused.insert(line);
        }
        Ok(())
    }
}

/// The counts of the LCOV `reports`, added up, with each file's path in the workspace at `root`.
/// `measured_in` is the workspace's path where the tests ran, when it is another.
///
/// # Errors
///
/// A report cannot be read, or holds no counts.
pub fn measured(
    reports: &[PathBuf],
    measured_in: Option<&Path>,
    root: &Path,
) -> Result<BTreeMap<PathBuf, LcovFile>> {
    let mut all: BTreeMap<PathBuf, LcovFile> = BTreeMap::new();
    for report in reports {
        let files = parse_lcov(&read(report)?)
            .with_context(|| format!("parse {} as LCOV", report.display()))?;
        // An empty report is a run that failed, not one with nothing to say.
        anyhow::ensure!(!files.is_empty(), "{} holds no counts", report.display());
        for (path, file) in files {
            let path = measured_in
                .and_then(|there| path.strip_prefix(there).ok())
                .map_or_else(|| path.clone(), |inside| root.join(inside));
            let sum = all.entry(path).or_default();
            for (line, times) in file.lines {
                let ran = sum.lines.entry(line).or_default();
                *ran = ran.saturating_add(times);
            }
        }
    }
    Ok(all)
}

/// The measured files that count.
#[derive(Debug, Default)]
pub struct Files {
    /// By path, without those that hold test code only.
    pub counted: BTreeMap<PathBuf, Counted>,
    /// The files and folders that hold test code only.
    tests: Vec<PathBuf>,
}

impl Files {
    /// Whether `path` holds test code only, by its folder or by the module that declares it.
    pub fn is_test(&self, members: &[Member], path: &Path) -> bool {
        in_test_folder(members, path) || self.tests.iter().any(|place| path.starts_with(place))
    }
}

/// Sorts the lines of every measured file.
///
/// # Errors
///
/// A measured file is not in this checkout, or is not Rust: the counts are another commit's.
pub fn count_all(members: &[Member], measured: &BTreeMap<PathBuf, LcovFile>) -> Result<Files> {
    let counted: Vec<(PathBuf, Counted)> = measured
        .par_iter()
        .filter(|(path, _)| !in_test_folder(members, path))
        .map(|(path, file)| {
            let text = read(path).context(
                "the counts are of another checkout: measure this one, or pass --measured-in",
            )?;
            Ok((path.clone(), count(path, &text, &file.lines)?))
        })
        .collect::<Result<_>>()?;
    let mut files = Files {
        counted: BTreeMap::new(),
        tests: counted
            .iter()
            .flat_map(|(_, file)| file.test_places.clone())
            .collect(),
    };
    for (path, file) in counted {
        if !files.is_test(members, &path) {
            files.counted.insert(path, file);
        }
    }
    Ok(files)
}

/// Whether `path` is in a member's `tests`, `benches` or `examples`.
fn in_test_folder(members: &[Member], path: &Path) -> bool {
    super::member_of(members, path)
        .and_then(|member| path.strip_prefix(&member.dir).ok())
        .and_then(|inside| inside.components().next())
        .is_some_and(|top| {
            ["tests", "benches", "examples"]
                .iter()
                .any(|name| top.as_os_str() == *name)
        })
}

/// What `coverage reasons` found.
#[derive(Debug)]
pub struct Checked {
    /// What it prints on success and on failure.
    pub summary: String,
    /// One line per mistake.
    pub errors: Vec<String>,
}

/// Holds the reasons to their form and to each crate's budget.
pub fn check(found: &Reasons, budget: &BTreeMap<String, usize>, root: &Path) -> Checked {
    let mut errors: Vec<String> = found
        .problems
        .iter()
        .map(|problem| problem.shown(root))
        .collect();
    errors.extend(reasons::over_budget(budget, &found.counts, REASONS_TABLE));
    let total: usize = found.counts.values().sum();
    let causes: Vec<String> = found
        .causes
        .iter()
        .map(|(cause, count)| format!("{count} {cause}"))
        .collect();
    let causes = if causes.is_empty() {
        String::new()
    } else {
        format!(" ({})", causes.join(", "))
    };
    Checked {
        summary: format!("{total} reasons why code cannot run{causes}"),
        errors,
    }
}

impl Problem {
    /// `path:line: message`, the path from `root`.
    pub fn shown(&self, root: &Path) -> String {
        let path = super::fuzz::relative(root, &self.path);
        format!("{path}:{}: {}", self.line, self.message)
    }
}

/// `lines` as ranges, for a message: `3-5, 9`.
pub fn ranges(lines: impl IntoIterator<Item = u32>) -> String {
    let lines: Vec<u32> = lines.into_iter().collect();
    super::fuzz::compact(&lines)
        .iter()
        .map(|&[first, last]| {
            if first == last {
                first.to_string()
            } else {
                format!("{first}-{last}")
            }
        })
        .collect::<Vec<_>>()
        .join(", ")
}
