//! `cargo xtask coverage`: every line of the workspace's Rust is run by a test, or says beside it
//! why it cannot be (#5255, epic #5254). The rule is in docs/internal/test-strength.md.
//!
//! - `gate` holds each crate of a whole run's LCOV report to its floor in `xtask/coverage.toml`.
//! - `new` holds the lines a change adds to the rule itself ([`added`]).
//! - `reasons` checks the reasons and their budgets, with no run at all ([`counted`]).
//!
//! Which lines count is [`source`]'s to say, and what became of them [`counted`]'s. This module
//! holds the policy and the gate.

pub mod added;
pub mod counted;
pub mod fuzz;
pub mod source;

use counted::{Counted, Problem};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// Where the budgets of reasons are, for a message.
pub const REASONS_TABLE: &str = "[reasons] of xtask/coverage.toml";

/// The floors, as `xtask/coverage.toml` writes them.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    /// The crates that are not at 100% yet, with the percentage of their lines that is held. A
    /// crate without one is held to 100.
    #[serde(default)]
    pub floor: BTreeMap<String, u8>,
    /// How many reasons each crate has why a line cannot run; none is 0.
    #[serde(default)]
    pub reasons: BTreeMap<String, usize>,
    /// The crates that hold only ghost code, which no run measures.
    #[serde(default)]
    pub ghost: Vec<Ghost>,
    /// The fuzz reach gates (`cargo xtask coverage gate --fuzz`, #2763).
    #[serde(default)]
    pub fuzz: Option<fuzz::FuzzPolicy>,
}

/// A crate declared ghost-only: every line of it is Verus ghost code, which a
/// normal build erases, so the run measures none. It passes while the run
/// measures no line of code for it, and fails the moment one is measured.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Ghost {
    /// The package name.
    #[serde(rename = "crate")]
    pub krate: String,
    /// Why nothing of the crate is measured.
    pub reason: String,
}

impl Policy {
    /// Reads `xtask/coverage.toml`.
    ///
    /// # Errors
    ///
    /// The text is not TOML of that shape.
    pub fn parse(text: &str) -> Result<Self, toml::de::Error> {
        toml::from_str(text)
    }

    /// The percentage of its lines `krate` is held to.
    pub fn floor_of(&self, krate: &str) -> u8 {
        self.floor.get(krate).copied().unwrap_or(100)
    }

    /// The names of the ghost-only crates.
    pub fn ghosts(&self) -> BTreeSet<&str> {
        self.ghost
            .iter()
            .map(|ghost| ghost.krate.as_str())
            .collect()
    }
}

/// A mistake in the policy itself: the gate does not run on a policy that
/// has one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolicyError {
    /// A floor of 100 or more: no entry means 100.
    FloorNotBelow100 {
        /// The crate.
        krate: String,
        /// The value written.
        floor: u8,
    },
    /// A name in one of the tables that is not a workspace member: a typo, or
    /// a crate that was removed.
    Stale {
        /// The table.
        table: &'static str,
        /// The name.
        krate: String,
    },
    /// A crate declared ghost-only that also has a floor: it cannot be both.
    GhostAndFloor {
        /// The crate.
        krate: String,
    },
    /// A ghost-only crate named twice.
    DuplicateGhost {
        /// The crate.
        krate: String,
    },
    /// The fuzz ratchet or a fuzz floor above 100 points.
    FuzzOutOfRange {
        /// `ratchet`, or the crate.
        what: String,
        /// The value written.
        points: u8,
    },
}

impl fmt::Display for PolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FloorNotBelow100 { krate, floor } => write!(
                f,
                "`{krate}` has a floor of {floor}%: a crate without one is held to 100%, so remove it"
            ),
            Self::Stale { table, krate } => write!(
                f,
                "`[{table}]` names `{krate}`, which is not a workspace member it can hold: remove \
                 the entry"
            ),
            Self::GhostAndFloor { krate } => write!(
                f,
                "`{krate}` is declared ghost-only and also has a floor: remove one of the two"
            ),
            Self::DuplicateGhost { krate } => {
                write!(f, "the policy declares `{krate}` ghost-only more than once")
            }
            Self::FuzzOutOfRange { what, points } => write!(
                f,
                "`[fuzz]` `{what}` is {points}: a ratchet or a floor is 0 to 100 points"
            ),
        }
    }
}

/// A workspace member: its name and the directory of its manifest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    /// The package name.
    pub name: String,
    /// The directory that holds its `Cargo.toml`.
    pub dir: PathBuf,
    /// The files a build of it starts from.
    pub targets: Vec<Target>,
}

/// A root file of a crate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Target {
    /// Its path.
    pub path: PathBuf,
    /// Whether it is a test, a bench or an example.
    pub test: bool,
}

/// The part of `cargo metadata --format-version 1 --no-deps` the gate reads.
#[derive(Debug, Deserialize)]
struct Metadata {
    packages: Vec<Package>,
    workspace_members: Vec<String>,
}

#[derive(Debug, Deserialize)]
struct Package {
    id: String,
    name: String,
    manifest_path: PathBuf,
    #[serde(default)]
    targets: Vec<PackageTarget>,
}

#[derive(Debug, Deserialize)]
struct PackageTarget {
    kind: Vec<String>,
    src_path: PathBuf,
}

/// The workspace members `cargo metadata` lists, by name.
///
/// # Errors
///
/// The text is not that JSON document.
pub fn members(metadata_json: &str) -> Result<Vec<Member>, serde_json::Error> {
    let metadata: Metadata = serde_json::from_str(metadata_json)?;
    let mut members: Vec<Member> = metadata
        .packages
        .into_iter()
        .filter(|package| metadata.workspace_members.contains(&package.id))
        .map(|package| Member {
            name: package.name,
            dir: package
                .manifest_path
                .parent()
                .map(Path::to_path_buf)
                .unwrap_or_default(),
            targets: package
                .targets
                .into_iter()
                .map(|target| Target {
                    path: source::normal(&target.src_path),
                    test: target
                        .kind
                        .iter()
                        .any(|kind| ["test", "bench", "example"].contains(&kind.as_str())),
                })
                .collect(),
        })
        .collect();
    members.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(members)
}

/// The member whose directory holds `path`: the deepest, when one is nested in another's.
pub fn member_of<'m>(members: &'m [Member], path: &Path) -> Option<&'m Member> {
    members
        .iter()
        .filter(|member| path.starts_with(&member.dir))
        .max_by_key(|member| member.dir.components().count())
}

/// One source file's line counts, as llvm-cov sums them (the fuzz reach reads these).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileLines {
    /// The absolute path llvm-cov reports.
    pub path: PathBuf,
    /// Lines with code.
    pub count: u64,
    /// Lines with code that ran.
    pub covered: u64,
}

#[derive(Debug, Deserialize)]
struct Export {
    data: Vec<ExportData>,
}

#[derive(Debug, Deserialize)]
struct ExportData {
    files: Vec<ExportFile>,
}

#[derive(Debug, Deserialize)]
struct ExportFile {
    filename: PathBuf,
    summary: ExportSummary,
}

#[derive(Debug, Deserialize)]
struct ExportSummary {
    lines: ExportCount,
}

#[derive(Debug, Deserialize)]
struct ExportCount {
    count: u64,
    covered: u64,
}

/// Reads the JSON export `cargo llvm-cov report --json` writes (llvm-cov's
/// `llvm.coverage.json.export`; `--summary-only` is enough).
///
/// # Errors
///
/// The text is not that document.
pub fn files(export_json: &str) -> Result<Vec<FileLines>, serde_json::Error> {
    let export: Export = serde_json::from_str(export_json)?;
    Ok(export
        .data
        .into_iter()
        .flat_map(|data| data.files)
        .map(|file| FileLines {
            path: file.filename,
            count: file.summary.lines.count,
            covered: file.summary.lines.covered,
        })
        .collect())
}

/// One crate's line in the report.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Row {
    /// The package name.
    pub krate: String,
    /// The percentage of its lines it is held to.
    pub floor: u8,
    /// Whether it is declared ghost-only.
    pub ghost: bool,
    /// Lines a test ran.
    pub ran: u64,
    /// Lines that did not run and say why they cannot.
    pub excused: u64,
    /// Lines that did not run and do not.
    pub missed: u64,
}

/// How far under a measure its floor stays, in tenths of a percent. Tests that draw at random or
/// race a clock run a few lines on some nights and not on others: up to 0.1% of a large crate
/// between nightlies of the same code, and 0.8% of opentide-fuzz-engine (#5255).
const SLACK: u64 = 2;

impl Row {
    fn lines(&self) -> u64 {
        self.ran + self.excused + self.missed
    }

    fn held(&self) -> u64 {
        self.ran + self.excused
    }

    /// What is wrong with the crate, if anything is.
    pub fn failure(&self) -> Option<String> {
        let krate = &self.krate;
        match (self.ghost, self.lines()) {
            (true, 0) => None,
            (true, _) => Some(format!(
                "`{krate}` is declared ghost-only but the run measured lines of code in it: \
                 remove its `[[ghost]]` entry"
            )),
            // A crate does not pass by having nothing measured.
            (false, 0) => Some(format!(
                "no line of `{krate}` was measured: its tests did not run, or it has no code \
                 and takes a `[[ghost]]` entry"
            )),
            // held / lines >= floor / 100, in integers.
            (false, lines) => (u128::from(self.held()) * 100
                < u128::from(lines) * u128::from(self.floor))
            .then(|| {
                format!(
                    "`{krate}` is below its floor of {}%: {} of its lines neither run in a test \
                     nor say why they cannot",
                    self.floor, self.missed
                )
            }),
        }
    }

    /// The floor that fits what the crate reached, when its own is lower: whole percent, with
    /// [`SLACK`] left under the measure, or 100 when nothing is missed.
    fn may_rise_to(&self) -> Option<u8> {
        let reached = if self.missed == 0 {
            100
        } else {
            (self.held() * 1000)
                .checked_div(self.lines())?
                .saturating_sub(SLACK)
                / 10
        };
        u8::try_from(reached)
            .ok()
            .filter(|&reached| !self.ghost && reached > self.floor)
    }
}

/// What the gate found.
#[derive(Debug, Default)]
pub struct Report {
    /// One row per workspace member, by name.
    pub rows: Vec<Row>,
    /// Measured files under no member's directory (none in a run of
    /// this workspace; reported so that a path mismatch cannot pass quietly).
    pub outside: Vec<PathBuf>,
    /// Reasons that excuse nothing, or a line that runs.
    pub problems: Vec<Problem>,
}

impl Report {
    /// Whether every crate meets its floor, every file was placed and every reason holds.
    pub fn passed(&self) -> bool {
        self.outside.is_empty()
            && self.problems.is_empty()
            && self.rows.iter().all(|row| row.failure().is_none())
    }

    /// The report as Markdown: a table for the job summary, then one line
    /// per failure.
    pub fn markdown(&self, root: &Path) -> String {
        let mut out = String::from(
            "## Rust line coverage per crate\n\n\
             | Crate | Lines | Run | Cannot run | Not run | Coverage | Floor | Result |\n\
             |-------|------:|----:|-----------:|--------:|---------:|------:|--------|\n",
        );
        let mut total = Row::default();
        for row in &self.rows {
            total.ran += row.ran;
            total.excused += row.excused;
            total.missed += row.missed;
            let result = match (row.failure(), row.ghost) {
                (Some(_), _) => "**fail**",
                (None, true) => "pass: ghost code only",
                (None, false) => "pass",
            };
            let _ = writeln!(
                out,
                "| `{}` | {} | {} | {} | {} | {} | {}% | {result} |",
                row.krate,
                row.lines(),
                row.ran,
                row.excused,
                row.missed,
                percent(row.held(), row.lines()),
                row.floor
            );
        }
        let _ = writeln!(
            out,
            "| **workspace** | {} | {} | {} | {} | {} | | |",
            total.lines(),
            total.ran,
            total.excused,
            total.missed,
            percent(total.held(), total.lines())
        );
        let rises: Vec<String> = self
            .rows
            .iter()
            .filter_map(|row| Some(format!("`{}` = {}", row.krate, row.may_rise_to()?)))
            .collect();
        if !rises.is_empty() {
            let _ = writeln!(
                out,
                "\nFloors that can rise (`[floor]` of xtask/coverage.toml; at 100 the entry goes): \
                 {}",
                rises.join(", ")
            );
        }
        for path in &self.outside {
            let _ = writeln!(
                out,
                "\nerror: `{}` is under no workspace member's directory",
                path.display()
            );
        }
        for problem in &self.problems {
            let _ = writeln!(out, "\nerror: {}", problem.shown(root));
        }
        for failure in self.rows.iter().filter_map(Row::failure) {
            let _ = writeln!(out, "\nerror: {failure}");
        }
        if self.passed() {
            out.push_str("\nEvery crate meets its floor.\n");
        }
        out
    }
}

/// A percentage with two decimals, rounded down so that a crate just under
/// its floor never prints as meeting it.
fn percent(covered: u64, count: u64) -> String {
    if count == 0 {
        return "n/a".to_owned();
    }
    let hundredths = u128::from(covered) * 10_000 / u128::from(count);
    format!("{}.{:02}%", hundredths / 100, hundredths % 100)
}

/// Checks the policy against the workspace's members: every error, in order.
pub fn check_policy(policy: &Policy, members: &[Member]) -> Vec<PolicyError> {
    let names: BTreeSet<&str> = members.iter().map(|m| m.name.as_str()).collect();
    let stale = |table: &'static str, krate: &str| PolicyError::Stale {
        table,
        krate: krate.to_owned(),
    };
    let mut errors = Vec::new();
    for (krate, &floor) in &policy.floor {
        if floor >= 100 {
            errors.push(PolicyError::FloorNotBelow100 {
                krate: krate.clone(),
                floor,
            });
        }
        if !names.contains(krate.as_str()) {
            errors.push(stale("floor", krate));
        }
    }
    for krate in policy.reasons.keys() {
        if krate != counted::PYTHON && !names.contains(krate.as_str()) {
            errors.push(stale("reasons", krate));
        }
    }
    let mut seen = BTreeSet::new();
    for ghost in &policy.ghost {
        if !seen.insert(ghost.krate.as_str()) {
            errors.push(PolicyError::DuplicateGhost {
                krate: ghost.krate.clone(),
            });
        }
        if policy.floor.contains_key(&ghost.krate) {
            errors.push(PolicyError::GhostAndFloor {
                krate: ghost.krate.clone(),
            });
        }
        if !names.contains(ghost.krate.as_str()) {
            errors.push(stale("ghost", &ghost.krate));
        }
    }
    if let Some(fuzz) = &policy.fuzz {
        if fuzz.ratchet > 100 {
            errors.push(PolicyError::FuzzOutOfRange {
                what: "ratchet".to_owned(),
                points: fuzz.ratchet,
            });
        }
        for (krate, &floor) in &fuzz.floor {
            if floor > 100 {
                errors.push(PolicyError::FuzzOutOfRange {
                    what: krate.clone(),
                    points: floor,
                });
            }
            // The harness has no reach of its own.
            if krate == fuzz::HARNESS || !names.contains(krate.as_str()) {
                errors.push(stale("fuzz.floor", krate));
            }
        }
    }
    errors
}

/// Sums the counted lines per member and compares each sum with its floor. Run
/// [`check_policy`] first: this trusts the policy.
pub fn gate(policy: &Policy, members: &[Member], files: &BTreeMap<PathBuf, Counted>) -> Report {
    let ghosts = policy.ghosts();
    let mut rows: BTreeMap<&str, Row> = members
        .iter()
        .map(|member| {
            let row = Row {
                krate: member.name.clone(),
                floor: policy.floor_of(&member.name),
                ghost: ghosts.contains(member.name.as_str()),
                ..Row::default()
            };
            (member.name.as_str(), row)
        })
        .collect();
    let mut report = Report::default();
    for (path, file) in files {
        report.problems.extend(file.problems.iter().cloned());
        let Some(row) = member_of(members, path).and_then(|m| rows.get_mut(m.name.as_str())) else {
            report.outside.push(path.clone());
            continue;
        };
        row.ran += file.ran.len() as u64;
        row.excused += file.excused.len() as u64;
        row.missed += file.missed.len() as u64;
    }
    report.rows = rows.into_values().collect();
    report
}

/// The lines of `krate` that no test runs and that give no reason, one file a line, as Markdown.
pub fn missed_lines(
    krate: &str,
    members: &[Member],
    files: &BTreeMap<PathBuf, Counted>,
    root: &Path,
) -> String {
    let mut out = format!("\n## Lines of `{krate}` that no test runs\n\n");
    for (path, file) in files {
        if !file.missed.is_empty() && member_of(members, path).is_some_and(|m| m.name == krate) {
            let _ = writeln!(
                out,
                "- {}: {}",
                fuzz::relative(root, path),
                counted::ranges(file.missed.iter().copied())
            );
        }
    }
    out
}

#[cfg(test)]
mod tests;
