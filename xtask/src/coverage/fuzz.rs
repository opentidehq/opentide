//! `cargo xtask coverage fuzz`, and the gates and the gap list that read its
//! output (epic #2759, #2763): how deep the fuzz targets reach into each
//! workspace crate.
//!
//! The replay of `opentide-fuzz` (every saved input of every target, no random
//! one) runs under `cargo llvm-cov nextest`, once for all targets and once for
//! each. Two kinds of file come out:
//!
//! - `reach.json` ([`Reach`]): per crate, its lines and the lines the whole
//!   replay reached, with the same sums `cargo llvm-cov report` gives, and per
//!   file the ranges of lines reached;
//! - `reach-by-target/<target>.json` ([`TargetMap`]): the lines one target's
//!   inputs reach, as file → line ranges.
//!
//! [`gate_reach`] holds `reach.json` to the floors and the ratchet of
//! `xtask/coverage.toml`'s `[fuzz]` table, and [`gaps`] lists, per crate, the
//! files whose lines the test suite reaches and the replay does not. Like its
//! parent, the module computes from text; only [`measure`] runs a process.

use anyhow::{Context, Result, bail};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::{FileLines, Member, percent};

/// The harness crate: its own lines (the replay's tests) are not reach into
/// the code under test, so no output counts them.
pub const HARNESS: &str = "opentide-fuzz";

/// What a `reach.json` file's `version` is.
const VERSION: u32 = 1;

/// How many files a crate's gap list holds.
pub const TOP: usize = 20;

/// The `[fuzz]` table of `xtask/coverage.toml`.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FuzzPolicy {
    /// How many points a crate's reach may fall below the previous
    /// `reach.json`'s.
    pub ratchet: u8,
    /// A crate's floor, in percent of its lines: the first measured value,
    /// rounded down, and only ever raised.
    #[serde(default)]
    pub floor: BTreeMap<String, u8>,
}

/// Lines as `[first, last]` pairs, both reached, in order, none touching the
/// next.
pub type Ranges = Vec<[u32; 2]>;

/// The lines `ranges` hold.
fn expand(ranges: &[[u32; 2]]) -> BTreeSet<u32> {
    ranges
        .iter()
        .flat_map(|&[first, last]| first..=last)
        .collect()
}

/// Sorted line numbers as ranges: `[1, 2, 3, 7, 9, 10]` is `[[1, 3], [7, 7], [9, 10]]`.
/// Two lines are one range only when no number lies between them.
pub fn compact(lines: &[u32]) -> Ranges {
    let mut sorted: Vec<u32> = lines.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    let mut ranges: Ranges = Vec::new();
    for line in sorted {
        match ranges.last_mut() {
            Some([_, last]) if last.checked_add(1) == Some(line) => *last = line,
            _ => ranges.push([line, line]),
        }
    }
    ranges
}

/// One source file of an LCOV report: the execution count of each line that
/// holds code.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LcovFile {
    /// Line number → times it ran.
    pub lines: BTreeMap<u32, u64>,
}

impl LcovFile {
    /// Lines that ran.
    pub fn reached(&self) -> Vec<u32> {
        self.lines
            .iter()
            .filter(|&(_, &count)| count > 0)
            .map(|(&line, _)| line)
            .collect()
    }
}

/// Reads LCOV text (`cargo llvm-cov report --lcov`): `SF:` opens a file, each
/// `DA:<line>,<count>[,<checksum>]` is a line of code, anything else is
/// skipped. A file named twice is merged.
///
/// # Errors
///
/// A `DA:` line that is not two numbers, or one before any `SF:`.
pub fn parse_lcov(text: &str) -> Result<BTreeMap<PathBuf, LcovFile>> {
    let mut files: BTreeMap<PathBuf, LcovFile> = BTreeMap::new();
    let mut current: Option<PathBuf> = None;
    for (number, line) in text.lines().enumerate() {
        if let Some(path) = line.strip_prefix("SF:") {
            let path = PathBuf::from(path);
            files.entry(path.clone()).or_default();
            current = Some(path);
        } else if let Some(data) = line.strip_prefix("DA:") {
            let mut fields = data.split(',');
            let parsed = (
                fields.next().and_then(|s| s.parse::<u32>().ok()),
                fields.next().and_then(|s| s.parse::<u64>().ok()),
            );
            let (Some(line_number), Some(count)) = parsed else {
                bail!(
                    "lcov line {}: `{line}` is not DA:<line>,<count>",
                    number + 1
                );
            };
            let Some(path) = &current else {
                bail!("lcov line {}: a DA: line before any SF:", number + 1);
            };
            if let Some(file) = files.get_mut(path) {
                let times = file.lines.entry(line_number).or_default();
                *times = times.saturating_add(count);
            }
        } else if line == "end_of_record" {
            current = None;
        }
    }
    Ok(files)
}

/// A file's path relative to the workspace root, with `/` separators; the
/// path itself when it is not under the root.
pub(super) fn relative(root: &Path, path: &Path) -> String {
    let path = path.strip_prefix(root).unwrap_or(path);
    path.components()
        .map(|c| c.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}

/// Where the paths of a run are placed: the workspace root and its members.
#[derive(Clone, Debug)]
pub struct Scope {
    /// The workspace root (cargo metadata's `workspace_root`).
    pub root: PathBuf,
    /// Members, deepest directory first, the harness left out.
    members: Vec<Member>,
}

impl Scope {
    /// The scope of `members` under `root`, without the crates named in
    /// `exclude`.
    pub fn new(root: PathBuf, members: &[Member], exclude: &[&str]) -> Self {
        let mut members: Vec<Member> = members.to_vec();
        members.sort_by_key(|m| std::cmp::Reverse(m.dir.components().count()));
        Self {
            root,
            members: members
                .into_iter()
                .filter(|m| !exclude.contains(&m.name.as_str()))
                .collect(),
        }
    }

    /// The crate whose directory holds `path`: the deepest, so a member
    /// nested in another takes its own files. `path` is absolute, or relative
    /// to the root.
    fn owner(&self, path: &Path) -> Option<&Member> {
        let absolute = if path.is_absolute() {
            path.to_path_buf()
        } else {
            self.root.join(path)
        };
        self.members.iter().find(|m| absolute.starts_with(&m.dir))
    }
}

/// The lines of one source file the replay reached.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FileReach {
    /// Lines with code.
    pub lines: u64,
    /// Lines that ran.
    pub reached: u64,
    /// The lines that ran, as ranges.
    pub ranges: Ranges,
}

/// The lines of one crate the replay reached.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrateReach {
    /// Lines with code, summed over its files.
    pub lines: u64,
    /// Lines that ran.
    pub reached: u64,
    /// Each file with code, by its path from the workspace root.
    pub files: BTreeMap<String, FileReach>,
}

/// `reach.json`: what the whole replay reached, per workspace crate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Reach {
    /// The format of this file: 1.
    pub version: u32,
    /// Crates with measured lines, by package name.
    pub crates: BTreeMap<String, CrateReach>,
}

impl Reach {
    /// Reads a `reach.json`.
    ///
    /// # Errors
    ///
    /// The text is not that document, or is a version this build does not read.
    pub fn parse(text: &str) -> Result<Self> {
        let reach: Self = serde_json::from_str(text).context("not a reach.json document")?;
        if reach.version != VERSION {
            bail!(
                "reach.json is version {}; this xtask reads version {VERSION}",
                reach.version
            );
        }
        reach.validate()?;
        Ok(reach)
    }

    /// Checks what a hand-edited or truncated file would break: a crate's
    /// sums are its files' sums, a file reached no more lines than it has,
    /// and its ranges are in order and never touch.
    fn validate(&self) -> Result<()> {
        for (name, krate) in &self.crates {
            let lines: u64 = krate.files.values().map(|f| f.lines).sum();
            let reached: u64 = krate.files.values().map(|f| f.reached).sum();
            if (lines, reached) != (krate.lines, krate.reached) {
                bail!(
                    "reach.json: `{name}` says {} / {} lines but its files hold {reached} / {lines}",
                    krate.reached,
                    krate.lines
                );
            }
            for (path, file) in &krate.files {
                if file.reached > file.lines {
                    bail!(
                        "reach.json: {path} reached {} of {} lines",
                        file.reached,
                        file.lines
                    );
                }
                let mut next = 0u32;
                for &[first, last] in &file.ranges {
                    if first < next || first > last {
                        bail!("reach.json: {path} has ranges out of order or overlapping");
                    }
                    next = last.saturating_add(2);
                }
            }
        }
        Ok(())
    }

    /// The document, pretty-printed with a final newline.
    ///
    /// # Errors
    ///
    /// Never in practice: the document is strings and numbers.
    pub fn to_json(&self) -> Result<String> {
        let mut text = serde_json::to_string_pretty(self)?;
        text.push('\n');
        Ok(text)
    }
}

/// `reach.json` from one run's two exports: the sums are those of
/// `cargo llvm-cov report --json --summary-only` (`summary`), the line ranges
/// those of `--lcov` (`lcov`). The two count lines a little differently, so a
/// file's ranges need not hold exactly `reached` lines.
///
/// # Errors
///
/// A file under no workspace member.
pub fn build_reach(
    scope: &Scope,
    summary: &[FileLines],
    lcov: &BTreeMap<PathBuf, LcovFile>,
) -> Result<Reach> {
    let mut crates: BTreeMap<String, CrateReach> = BTreeMap::new();
    let mut outside = Vec::new();
    for file in summary {
        let Some(member) = scope.owner(&file.path) else {
            if unplaced(scope, &file.path) {
                outside.push(file.path.display().to_string());
            }
            continue;
        };
        if file.count == 0 {
            continue;
        }
        // The ranges are lcov's view of the lines that ran; llvm-cov's JSON
        // summary counts lines differently (a line in a macro expansion, a
        // line of a region), so the sums come from the summary alone.
        let ranges = match lcov.get(&file.path) {
            Some(lcov_file) => compact(&lcov_file.reached()),
            // A file that ran lines and has no lcov entry is a path the two
            // exports spell differently: empty ranges would make `gaps` call
            // every line of it a gap.
            None if file.covered > 0 => bail!(
                "{}: {} lines ran in the summary, but the lcov report has no such file",
                file.path.display(),
                file.covered
            ),
            None => Vec::new(),
        };
        let entry = crates.entry(member.name.clone()).or_default();
        entry.lines += file.count;
        entry.reached += file.covered;
        entry.files.insert(
            relative(&scope.root, &file.path),
            FileReach {
                lines: file.count,
                reached: file.covered,
                ranges,
            },
        );
    }
    if !outside.is_empty() {
        bail!(
            "files under no workspace member's directory: {}",
            outside.join(", ")
        );
    }
    Ok(Reach {
        version: VERSION,
        crates,
    })
}

/// Whether `path` is under the directory of the excluded harness crate. The
/// scope forgets the harness's members, so this is a name check on the
/// conventional place.
fn is_harness_file(scope: &Scope, path: &Path) -> bool {
    path.starts_with(scope.root.join("crates").join(HARNESS))
}

/// A file no crate owns and that is not the harness's: a path mismatch or
/// generated code, which both outputs refuse alike.
fn unplaced(scope: &Scope, path: &Path) -> bool {
    scope.owner(path).is_none() && !is_harness_file(scope, path)
}

/// `reach-by-target/<target>.json`: the lines one target's inputs reach.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TargetMap {
    /// The format of this file: 1.
    pub version: u32,
    /// The target.
    pub target: String,
    /// Source file, by its path from the workspace root → the lines that ran.
    pub files: BTreeMap<String, Ranges>,
}

/// One target's map from the LCOV report of its run alone. Files with no line
/// that ran, and the harness's, are left out.
///
/// # Errors
///
/// A file under no workspace member, as [`build_reach`] refuses.
pub fn target_map(
    scope: &Scope,
    target: &str,
    lcov: &BTreeMap<PathBuf, LcovFile>,
) -> Result<TargetMap> {
    let mut files = BTreeMap::new();
    for (path, file) in lcov {
        if scope.owner(path).is_none() {
            if unplaced(scope, path) {
                bail!("{}: under no workspace member's directory", path.display());
            }
            continue;
        }
        let ranges = compact(&file.reached());
        if !ranges.is_empty() {
            files.insert(relative(&scope.root, path), ranges);
        }
    }
    Ok(TargetMap {
        version: VERSION,
        target: target.to_owned(),
        files,
    })
}

// ----- the gate -----

/// One crate's line in the fuzz gate's report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReachRow {
    /// The package name.
    pub krate: String,
    /// `(lines, reached)` now; `None` when the run measured none.
    pub now: Option<(u64, u64)>,
    /// `(lines, reached)` in the previous `reach.json`.
    pub before: Option<(u64, u64)>,
    /// The crate's floor, in percent.
    pub floor: Option<u8>,
    /// Why the crate fails, when it does.
    pub failure: Option<String>,
}

impl ReachRow {
    /// Whether the crate passes both gates.
    pub fn passed(&self) -> bool {
        self.failure.is_none()
    }

    /// Whether the crate's reach is lower than before, within the ratchet or not.
    fn fell(&self) -> bool {
        match (self.now, self.before) {
            (Some((cn, cc)), Some((pn, pc))) if cn > 0 && pn > 0 => {
                i128::from(cc) * i128::from(pn) < i128::from(pc) * i128::from(cn)
            }
            (None, Some(_)) => true,
            _ => false,
        }
    }
}

/// What the fuzz gate found.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReachReport {
    /// One row per crate of the run, of the previous run or of the floors.
    pub rows: Vec<ReachRow>,
    /// The ratchet, in points.
    pub ratchet: u8,
    /// Whether a previous `reach.json` was compared.
    pub compared: bool,
}

impl ReachReport {
    /// Whether every crate passes.
    pub fn passed(&self) -> bool {
        self.rows.iter().all(ReachRow::passed)
    }

    /// The report as Markdown: a table for the job summary, the crates that
    /// fell, then one line per failure.
    pub fn markdown(&self) -> String {
        let mut out = String::from(
            "## Fuzz reach per crate\n\n\
             | Crate | Lines reached | Reach | Floor | Previous | Result |\n\
             |-------|--------------:|------:|------:|---------:|--------|\n",
        );
        for row in &self.rows {
            let (lines, reach) = row.now.map_or_else(
                || ("0 / 0".to_owned(), "n/a".to_owned()),
                |(count, covered)| (format!("{covered} / {count}"), percent(covered, count)),
            );
            let before = row
                .before
                .map_or_else(String::new, |(count, covered)| percent(covered, count));
            let floor = row.floor.map_or_else(String::new, |f| format!("{f}%"));
            let result = match (&row.failure, row.fell()) {
                (Some(_), _) => "**fail**",
                (None, true) => "pass, fell within the ratchet",
                (None, false) => "pass",
            };
            let _ = writeln!(
                out,
                "| `{}` | {lines} | {reach} | {floor} | {before} | {result} |",
                row.krate
            );
        }
        let fell: Vec<&ReachRow> = self.rows.iter().filter(|row| row.fell()).collect();
        if self.compared {
            if fell.is_empty() {
                out.push_str("\nNo crate fell since the previous run.\n");
            } else {
                let _ = writeln!(
                    out,
                    "\nCrates that fell since the previous run (the ratchet allows {} points):\n",
                    self.ratchet
                );
                for row in fell {
                    let now = row
                        .now
                        .map_or_else(|| "not measured".to_owned(), |(n, c)| percent(c, n));
                    let before = row.before.map_or_else(String::new, |(n, c)| percent(c, n));
                    let _ = writeln!(out, "- `{}`: {before} to {now}", row.krate);
                }
            }
        } else {
            out.push_str("\nNo previous reach.json: the ratchet was not checked.\n");
        }
        let failed: Vec<&ReachRow> = self.rows.iter().filter(|row| !row.passed()).collect();
        if failed.is_empty() {
            out.push_str("\nEvery crate meets its floor and the ratchet.\n");
        } else {
            for row in failed {
                if let Some(failure) = &row.failure {
                    let _ = writeln!(out, "\nerror: `{}` {failure}", row.krate);
                }
            }
        }
        out
    }
}

/// Holds `current` to the floors and, with `previous`, to the ratchet. Run
/// the policy's check first: this trusts it.
pub fn gate_reach(policy: &FuzzPolicy, current: &Reach, previous: Option<&Reach>) -> ReachReport {
    let measured = |reach: &Reach, name: &str| {
        reach
            .crates
            .get(name)
            .filter(|c| c.lines > 0)
            .map(|c| (c.lines, c.reached))
    };
    let mut names: BTreeSet<&str> = current.crates.keys().map(String::as_str).collect();
    names.extend(policy.floor.keys().map(String::as_str));
    if let Some(previous) = previous {
        names.extend(previous.crates.keys().map(String::as_str));
    }
    let mut rows = Vec::new();
    for name in names {
        let now = measured(current, name);
        let before = previous.and_then(|p| measured(p, name));
        let floor = policy.floor.get(name).copied();
        let mut failure = None;
        match now {
            None => {
                if floor.is_some() || before.is_some() {
                    failure = Some(
                        "has no line measured, but has a floor or was measured before: \
                         the replay no longer reaches it"
                            .to_owned(),
                    );
                }
            }
            Some((count, covered)) => {
                if let Some(floor) = floor
                    && u128::from(covered) * 100 < u128::from(count) * u128::from(floor)
                {
                    failure = Some(format!(
                        "reaches {} of its lines, below its floor of {floor}%",
                        percent(covered, count)
                    ));
                }
                if failure.is_none()
                    && let Some((before_count, before_covered)) = before
                {
                    // The fall in points exceeds the ratchet:
                    // 100 * (pc/pn - cc/cn) > ratchet, in integers.
                    let fall = i128::from(before_covered) * i128::from(count)
                        - i128::from(covered) * i128::from(before_count);
                    if 100 * fall
                        > i128::from(policy.ratchet) * i128::from(before_count) * i128::from(count)
                    {
                        failure = Some(format!(
                            "fell from {} to {}, more than the ratchet's {} points",
                            percent(before_covered, before_count),
                            percent(covered, count),
                            policy.ratchet
                        ));
                    }
                }
            }
        }
        rows.push(ReachRow {
            krate: name.to_owned(),
            now,
            before,
            floor,
            failure,
        });
    }
    ReachReport {
        rows,
        ratchet: policy.ratchet,
        compared: previous.is_some(),
    }
}

// ----- the gap list -----

/// A source file the test suite reaches more of than the replay does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gap {
    /// Its path from the workspace root.
    pub file: String,
    /// Lines the suite ran and the replay did not.
    pub gap: u64,
    /// Lines the suite ran.
    pub suite: u64,
    /// Lines the replay ran.
    pub replay: u64,
}

/// A file that holds tests, not code under test: the suite's lines in it can
/// never be the replay's.
fn is_test_file(path: &str) -> bool {
    let name = path.rsplit('/').next().unwrap_or(path);
    path.split('/')
        .any(|part| matches!(part, "tests" | "benches" | "examples"))
        || name == "tests.rs"
        || name.ends_with("_tests.rs")
}

/// Per crate, the top `top` files by lines the suite ran and the replay did
/// not (`suite` is the LCOV report of the test suite's run, `reach` the
/// replay's `reach.json`), most first, ties by path. Crates with no gap are
/// left out.
///
/// # Errors
///
/// None of the suite's files is in `reach.json`: the two are not of one
/// checkout.
pub fn gaps(
    scope: &Scope,
    reach: &Reach,
    suite: &BTreeMap<PathBuf, LcovFile>,
    top: usize,
) -> Result<BTreeMap<String, Vec<Gap>>> {
    let replayed: BTreeMap<&str, BTreeSet<u32>> = reach
        .crates
        .values()
        .flat_map(|c| c.files.iter())
        .map(|(path, file)| (path.as_str(), expand(&file.ranges)))
        .collect();
    let mut per_crate: BTreeMap<String, Vec<Gap>> = BTreeMap::new();
    let mut matched = false;
    for (path, file) in suite {
        let Some(member) = scope.owner(path) else {
            continue;
        };
        let file_name = relative(&scope.root, path);
        if is_test_file(&file_name) {
            continue;
        }
        let ran: BTreeSet<u32> = file.reached().into_iter().collect();
        if ran.is_empty() {
            continue;
        }
        let none = BTreeSet::new();
        let replay = match replayed.get(file_name.as_str()) {
            Some(lines) => {
                matched = true;
                lines
            }
            None => &none,
        };
        let gap = ran.difference(replay).count() as u64;
        if gap > 0 {
            per_crate.entry(member.name.clone()).or_default().push(Gap {
                file: file_name,
                gap,
                suite: ran.len() as u64,
                replay: ran.intersection(replay).count() as u64,
            });
        }
    }
    if !matched {
        bail!(
            "no file of the suite's report is in reach.json: are they from one checkout \
             (paths are matched from the workspace root, {})?",
            scope.root.display()
        );
    }
    for list in per_crate.values_mut() {
        list.sort_by(|a, b| b.gap.cmp(&a.gap).then_with(|| a.file.cmp(&b.file)));
        list.truncate(top);
    }
    Ok(per_crate)
}

/// The gap list as Markdown for the job summary.
pub fn gaps_markdown(gaps: &BTreeMap<String, Vec<Gap>>, top: usize) -> String {
    let mut out = format!(
        "## Fuzz gaps: lines the test suite reaches and the replay does not\n\n\
         Per crate, the top {top} files. \"Replay\" counts the suite's lines the replay also ran.\n"
    );
    if gaps.is_empty() {
        out.push_str("\nNo gap: the replay reaches every line the test suite does.\n");
        return out;
    }
    let mut order: Vec<(&String, u64)> = gaps
        .iter()
        .map(|(name, list)| (name, list.iter().map(|g| g.gap).sum()))
        .collect();
    order.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(b.0)));
    for (name, total) in order {
        let _ = writeln!(
            out,
            "\n### `{name}` ({total} lines in the files below)\n\n\
             | File | Gap | Suite | Replay |\n|------|----:|------:|-------:|"
        );
        for gap in &gaps[name] {
            let _ = writeln!(
                out,
                "| `{}` | {} | {} | {} |",
                gap.file, gap.gap, gap.suite, gap.replay
            );
        }
    }
    out
}

// ----- the measurement -----

/// What `cargo xtask coverage fuzz` was asked.
#[derive(Clone, Debug)]
pub struct MeasureArgs {
    /// Where `reach.json` and `reach-by-target/` go.
    pub out: PathBuf,
    /// A grown corpus, one folder a target (`OPENTIDE_FUZZ_CORPUS`); used
    /// when it exists.
    pub corpus: Option<PathBuf>,
    /// The targets to measure alone: every target of the harness, or those the
    /// user named.
    pub targets: Vec<String>,
}

/// Runs `cargo llvm-cov <args>`, with `envs`, in the workspace.
fn llvm_cov(root: &Path, envs: &[(&str, String)], args: &[&str]) -> Result<()> {
    let mut command = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
    command.arg("llvm-cov").args(args).current_dir(root);
    for (key, value) in envs {
        command.env(key, value);
    }
    let status = command.status().context(
        "run cargo llvm-cov (cargo install cargo-llvm-cov, and the llvm-tools-preview component)",
    )?;
    if !status.success() {
        bail!("`cargo llvm-cov {}` failed ({status})", args.join(" "));
    }
    Ok(())
}

/// The corpus folder as an absolute path.
///
/// A corpus that was asked for and is not there is a typo: a seeds-only reach
/// would look like a fall against a grown corpus's (the harness refuses it the
/// same way).
///
/// # Errors
///
/// The path is not a directory.
pub fn absolute_corpus(corpus: &Path) -> Result<PathBuf> {
    match std::fs::canonicalize(corpus) {
        Ok(path) if path.is_dir() => Ok(path),
        _ => bail!(
            "--corpus / OPENTIDE_FUZZ_CORPUS names {}, which is not a directory",
            corpus.display()
        ),
    }
}

/// The environment of one replay run: `target` alone or, `None`, every target.
fn replay_envs(args: &MeasureArgs, target: Option<&str>) -> Vec<(&'static str, String)> {
    let mut envs = vec![
        // Coverage must not move with random inputs (coverage.yml).
        ("ARBTEST_BUDGET_MS", "0".to_owned()),
        // One profile file pool per binary, merged online, not one per test
        // process (coverage.yml: the disk).
        (
            "LLVM_PROFILE_FILE_NAME",
            "opentide-fuzz-%4m.profraw".to_owned(),
        ),
    ];
    if let Some(corpus) = &args.corpus {
        envs.push(("OPENTIDE_FUZZ_CORPUS", corpus.display().to_string()));
    }
    if let Some(target) = target {
        envs.push(("OPENTIDE_FUZZ_TARGET", target.to_owned()));
    }
    envs
}

/// The nextest filterset that keeps `target`'s two tests of the replay binary
/// (`<target>_saved`, `<target>_random`) and nothing else, `None` for every
/// target.
///
/// The binary also holds checks that run inputs of several targets whatever
/// `OPENTIDE_FUZZ_TARGET` says (the known inputs of `known.toml`, the
/// harness's own mechanics): left in, their lines (the yara parser, the
/// language server) would be in every target's map, and no target's reach
/// would be narrower than the union of theirs (#3056).
fn replay_filter(target: Option<&str>) -> Option<String> {
    target.map(|name| format!("test(={name}_saved) | test(={name}_random)"))
}

/// The arguments of `cargo llvm-cov` for one replay: the whole replay binary, or
/// only the tests `filter` keeps.
fn replay_args(filter: Option<&str>) -> Vec<String> {
    let mut args: Vec<String> = [
        "nextest",
        "--no-report",
        "--package",
        HARNESS,
        "--test",
        "replay",
    ]
    .map(str::to_owned)
    .into();
    if let Some(filter) = filter {
        args.extend(["-E".to_owned(), filter.to_owned()]);
    }
    args
}

/// The replay, instrumented, over `target` alone or, `None`, over every target.
fn replay(root: &Path, args: &MeasureArgs, target: Option<&str>) -> Result<()> {
    let envs = replay_envs(args, target);
    let command = replay_args(replay_filter(target).as_deref());
    let command: Vec<&str> = command.iter().map(String::as_str).collect();
    llvm_cov(root, &envs, &command)
}

/// Runs the replay for each target and for all of them, and writes `reach.json`
/// and `reach-by-target/<target>.json` under `args.out`.
///
/// One instrumented build serves every run: only the environment differs. The
/// run over every target is last, so its profiles stay where
/// `cargo llvm-cov report` reads them: `reach.json`'s figure for a crate is the
/// figure `cargo llvm-cov report -p <crate>` prints afterwards.
///
/// # Errors
///
/// A run failed, or its exports do not agree.
pub fn measure(args: &MeasureArgs, root: &Path, members: &[Member]) -> Result<Reach> {
    // The replay's tests run from the harness crate's folder, so a relative
    // corpus path would name another folder there: it goes down absolute.
    let resolved = MeasureArgs {
        corpus: args.corpus.as_deref().map(absolute_corpus).transpose()?,
        ..args.clone()
    };
    let args = &resolved;
    let scope = Scope::new(root.to_path_buf(), members, &[HARNESS]);
    // Only this run's maps: one from a target since removed, or from an
    // earlier run, must not sit beside them.
    let by_target = args.out.join("reach-by-target");
    if by_target.is_dir() {
        std::fs::remove_dir_all(&by_target)
            .with_context(|| format!("clear {}", by_target.display()))?;
    }
    std::fs::create_dir_all(&by_target)
        .with_context(|| format!("create {}", by_target.display()))?;
    let lcov_file = args.out.join("replay.lcov");
    let lcov_file_text = lcov_file.display().to_string();

    llvm_cov(root, &[], &["clean", "--workspace"])?;
    for target in &args.targets {
        eprintln!("coverage fuzz: target {target}");
        replay(root, args, Some(target))?;
        llvm_cov(
            root,
            &[],
            &["report", "--lcov", "--output-path", &lcov_file_text],
        )?;
        let text = std::fs::read_to_string(&lcov_file)
            .with_context(|| format!("read {}", lcov_file.display()))?;
        let map = target_map(&scope, target, &parse_lcov(&text)?)?;
        let mut json = serde_json::to_string_pretty(&map)?;
        json.push('\n');
        let path = by_target.join(format!("{target}.json"));
        std::fs::write(&path, json).with_context(|| format!("write {}", path.display()))?;
        llvm_cov(root, &[], &["clean", "--profraw-only"])?;
    }

    eprintln!("coverage fuzz: every target");
    replay(root, args, None)?;
    let summary_file = args.out.join("replay-summary.json");
    llvm_cov(
        root,
        &[],
        &[
            "report",
            "--json",
            "--summary-only",
            "--output-path",
            &summary_file.display().to_string(),
        ],
    )?;
    llvm_cov(
        root,
        &[],
        &["report", "--lcov", "--output-path", &lcov_file_text],
    )?;
    let summary = super::files(
        &std::fs::read_to_string(&summary_file)
            .with_context(|| format!("read {}", summary_file.display()))?,
    )
    .context("parse llvm-cov's JSON export")?;
    let lcov = parse_lcov(
        &std::fs::read_to_string(&lcov_file)
            .with_context(|| format!("read {}", lcov_file.display()))?,
    )?;
    let reach = build_reach(&scope, &summary, &lcov)?;
    let path = args.out.join("reach.json");
    std::fs::write(&path, reach.to_json()?).with_context(|| format!("write {}", path.display()))?;
    Ok(reach)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn member(name: &str, dir: &str) -> Member {
        Member {
            name: name.to_owned(),
            dir: PathBuf::from(dir),
            targets: Vec::new(),
        }
    }

    fn scope() -> Scope {
        Scope::new(
            PathBuf::from("/w"),
            &[
                member("kql", "/w/crates/kql"),
                member("core", "/w/crates/core"),
                member(HARNESS, "/w/crates/opentide-fuzz"),
            ],
            &[HARNESS],
        )
    }

    fn lcov(text: &str) -> BTreeMap<PathBuf, LcovFile> {
        parse_lcov(text).unwrap()
    }

    fn file(path: &str, count: u64, covered: u64) -> FileLines {
        FileLines {
            path: PathBuf::from(path),
            count,
            covered,
        }
    }

    // ----- compaction -----

    #[test]
    fn lines_compact_to_ranges_that_never_touch() {
        assert_eq!(compact(&[]), Ranges::new());
        assert_eq!(compact(&[5]), vec![[5, 5]]);
        assert_eq!(compact(&[1, 2, 3, 7, 9, 10]), vec![[1, 3], [7, 7], [9, 10]]);
        // Unsorted and repeated input is the same set.
        assert_eq!(
            compact(&[10, 2, 9, 1, 2, 3, 7, 7]),
            compact(&[1, 2, 3, 7, 9, 10])
        );
        // The largest line neither wraps nor merges.
        assert_eq!(
            compact(&[u32::MAX - 1, u32::MAX]),
            vec![[u32::MAX - 1, u32::MAX]]
        );
        assert_eq!(expand(&compact(&[4, 5, 8])), BTreeSet::from([4, 5, 8]));
    }

    const LCOV: &str = "\
TN:
SF:/w/crates/kql/src/lib.rs
FN:3,f
FNDA:2,f
DA:3,2
DA:4,2
DA:5,0
DA:6,1,abcdef
DA:9,7
end_of_record
SF:/w/crates/core/src/a.rs
DA:1,0
DA:2,0
end_of_record
";

    #[test]
    fn lcov_gives_each_file_its_lines_and_those_that_ran() {
        let files = lcov(LCOV);
        let kql = &files[Path::new("/w/crates/kql/src/lib.rs")];
        assert_eq!(kql.lines.len(), 5);
        assert_eq!(kql.reached(), vec![3, 4, 6, 9]);
        assert_eq!(compact(&kql.reached()), vec![[3, 4], [6, 6], [9, 9]]);
        assert!(
            files[Path::new("/w/crates/core/src/a.rs")]
                .reached()
                .is_empty()
        );
    }

    #[test]
    fn lcov_merges_a_file_named_twice_and_refuses_a_broken_line() {
        let files =
            lcov("SF:/a.rs\nDA:1,0\nend_of_record\nSF:/a.rs\nDA:1,3\nDA:2,0\nend_of_record\n");
        assert_eq!(
            files[Path::new("/a.rs")].lines,
            BTreeMap::from([(1, 3), (2, 0)])
        );
        let full = format!("SF:/a.rs\nDA:1,{}\nDA:1,1\n", u64::MAX);
        let files = parse_lcov(&full).unwrap();
        assert_eq!(files[Path::new("/a.rs")].lines[&1], u64::MAX);
        assert!(parse_lcov("SF:/a.rs\nDA:x,1\n").is_err());
        assert!(parse_lcov("SF:/a.rs\nDA:1\n").is_err());
        assert!(parse_lcov("DA:1,1\n").is_err());
    }

    #[test]
    fn a_targets_map_is_file_to_ranges_without_the_harness_or_untouched_files() {
        let report = lcov(&format!(
            "{LCOV}SF:/w/crates/opentide-fuzz/tests/replay.rs\nDA:1,1\nend_of_record\n\
             SF:/w/crates/kql/src/b.rs\nDA:1,0\nend_of_record\n"
        ));
        let map = target_map(&scope(), "kql", &report).unwrap();
        assert_eq!(map.target, "kql");
        assert_eq!(
            map.files,
            BTreeMap::from([(
                "crates/kql/src/lib.rs".to_owned(),
                vec![[3, 4], [6, 6], [9, 9]]
            )])
        );
        let json = serde_json::to_string(&map).unwrap();
        assert_eq!(
            json,
            r#"{"version":1,"target":"kql","files":{"crates/kql/src/lib.rs":[[3,4],[6,6],[9,9]]}}"#
        );
    }

    // ----- reach.json -----

    #[test]
    fn reach_sums_per_crate_and_keeps_each_files_ranges() {
        let summary = [
            file("/w/crates/kql/src/lib.rs", 5, 4),
            file("/w/crates/core/src/a.rs", 2, 0),
            file("/w/crates/core/src/empty.rs", 0, 0),
            file("/w/crates/opentide-fuzz/src/lib.rs", 9, 9),
        ];
        let reach = build_reach(&scope(), &summary, &lcov(LCOV)).unwrap();
        assert_eq!(
            reach.crates.len(),
            2,
            "the harness is not a crate of the reach"
        );
        let kql = &reach.crates["kql"];
        assert_eq!((kql.lines, kql.reached), (5, 4));
        assert_eq!(
            kql.files["crates/kql/src/lib.rs"],
            FileReach {
                lines: 5,
                reached: 4,
                ranges: vec![[3, 4], [6, 6], [9, 9]]
            }
        );
        let core = &reach.crates["core"];
        assert_eq!((core.lines, core.reached), (2, 0));
        assert!(!core.files.contains_key("crates/core/src/empty.rs"));
        // And it reads back as it was written.
        assert_eq!(Reach::parse(&reach.to_json().unwrap()).unwrap(), reach);
    }

    #[test]
    fn reach_takes_sums_from_the_summary_and_refuses_files_outside_every_crate() {
        // The summary counts 6 lines where lcov has 5: the summary's sum stands.
        let reach = build_reach(
            &scope(),
            &[file("/w/crates/kql/src/lib.rs", 6, 3)],
            &lcov(LCOV),
        )
        .unwrap();
        assert_eq!(
            (reach.crates["kql"].lines, reach.crates["kql"].reached),
            (6, 3)
        );
        // A file that ran nothing needs no lcov entry; one that ran lines does:
        // its path is spelled differently in the two exports.
        let reach = build_reach(
            &scope(),
            &[file("/w/crates/kql/src/none.rs", 2, 0)],
            &lcov(LCOV),
        )
        .unwrap();
        assert!(
            reach.crates["kql"].files["crates/kql/src/none.rs"]
                .ranges
                .is_empty()
        );
        let mismatch = build_reach(
            &scope(),
            &[file("/w/crates/kql/src/none.rs", 2, 1)],
            &lcov(LCOV),
        );
        assert!(
            mismatch
                .unwrap_err()
                .to_string()
                .contains("the lcov report has no such file")
        );
        let outside = build_reach(&scope(), &[file("/elsewhere/x.rs", 1, 1)], &lcov(LCOV));
        assert!(outside.unwrap_err().to_string().contains("/elsewhere/x.rs"));
    }

    #[test]
    fn a_targets_map_refuses_a_file_outside_every_crate_as_reach_does() {
        let report = lcov("SF:/elsewhere/gen.rs\nDA:1,1\nend_of_record\n");
        let error = target_map(&scope(), "kql", &report).unwrap_err();
        assert!(error.to_string().contains("/elsewhere/gen.rs"), "{error}");
        // The harness's own files are the one exception.
        let report = lcov("SF:/w/crates/opentide-fuzz/src/lib.rs\nDA:1,1\nend_of_record\n");
        assert!(
            target_map(&scope(), "kql", &report)
                .unwrap()
                .files
                .is_empty()
        );
    }

    #[test]
    fn a_reach_that_contradicts_itself_is_refused() {
        let file = |lines, reached, ranges: &str| {
            format!(r#"{{"lines":{lines},"reached":{reached},"ranges":{ranges}}}"#)
        };
        let doc = |krate_lines, krate_reached, f: String| {
            format!(
                r#"{{"version":1,"crates":{{"kql":{{"lines":{krate_lines},"reached":{krate_reached},"files":{{"a.rs":{f}}}}}}}}}"#
            )
        };
        assert!(Reach::parse(&doc(10, 4, file(10, 4, "[[1,2],[4,5]]"))).is_ok());
        let sums = Reach::parse(&doc(10, 5, file(10, 4, "[]"))).unwrap_err();
        assert!(sums.to_string().contains("its files hold 4 / 10"), "{sums}");
        let more = Reach::parse(&doc(10, 11, file(10, 11, "[]"))).unwrap_err();
        assert!(more.to_string().contains("reached 11 of 10"), "{more}");
        for ranges in ["[[4,5],[1,2]]", "[[1,3],[3,4]]", "[[1,2],[3,4]]", "[[5,4]]"] {
            let error = Reach::parse(&doc(10, 4, file(10, 4, ranges))).unwrap_err();
            assert!(
                error.to_string().contains("ranges out of order"),
                "{ranges}: {error}"
            );
        }
    }

    #[test]
    fn a_reach_of_another_version_is_refused() {
        assert!(Reach::parse(r#"{"version":2,"crates":{}}"#).is_err());
        assert!(Reach::parse(r#"{"version":1,"crates":{},"extra":1}"#).is_err());
        assert!(Reach::parse("[]").is_err());
        assert!(Reach::parse(r#"{"version":1,"crates":{}}"#).is_ok());
    }

    // ----- the gate -----

    fn reach(crates: &[(&str, u64, u64)]) -> Reach {
        Reach {
            version: VERSION,
            crates: crates
                .iter()
                .map(|&(name, lines, reached)| {
                    (
                        name.to_owned(),
                        CrateReach {
                            lines,
                            reached,
                            files: BTreeMap::new(),
                        },
                    )
                })
                .collect(),
        }
    }

    fn policy(text: &str) -> FuzzPolicy {
        toml::from_str(text).unwrap()
    }

    fn failure<'a>(report: &'a ReachReport, krate: &str) -> Option<&'a str> {
        report
            .rows
            .iter()
            .find(|row| row.krate == krate)
            .unwrap()
            .failure
            .as_deref()
    }

    #[test]
    fn a_relative_corpus_reaches_the_replay_as_an_absolute_path() {
        // A path relative to the working directory: a folder made there. (Climbing to the root and
        // down would not do on Windows, where the temporary folder may be on another drive.)
        // `tempdir_in` removes it on a failed assertion too.
        let held = tempfile::tempdir_in(std::env::current_dir().unwrap()).unwrap();
        let dir = held.path().to_path_buf();
        let climbing = PathBuf::from(dir.file_name().unwrap());
        assert!(climbing.is_relative());
        let resolved = absolute_corpus(&climbing).unwrap();
        assert!(resolved.is_absolute());
        assert_eq!(resolved, std::fs::canonicalize(&dir).unwrap());
        let args = MeasureArgs {
            out: PathBuf::from("out"),
            corpus: Some(resolved.clone()),
            targets: vec![],
        };
        let envs = replay_envs(&args, Some("kql"));
        assert!(envs.contains(&("OPENTIDE_FUZZ_CORPUS", resolved.display().to_string())));
        assert!(envs.contains(&("OPENTIDE_FUZZ_TARGET", "kql".to_owned())));
        assert!(
            !replay_envs(
                &MeasureArgs {
                    corpus: None,
                    ..args
                },
                None
            )
            .iter()
            .any(|(key, _)| key.starts_with("OPENTIDE_FUZZ_"))
        );
    }

    #[test]
    fn a_target_replays_only_its_own_two_tests() {
        // Exact names: `core` must not take `config_resolve`'s or any other
        // target's tests, and the all-target checks of the binary stay out.
        assert_eq!(
            replay_filter(Some("kql")).as_deref(),
            Some("test(=kql_saved) | test(=kql_random)")
        );
        assert_eq!(
            replay_filter(Some("core")).as_deref(),
            Some("test(=core_saved) | test(=core_random)")
        );
        // Every target: the whole binary, as before.
        assert_eq!(replay_filter(None), None);
    }

    #[test]
    fn the_filter_goes_to_nextest_after_the_binary_and_only_when_given() {
        let whole = replay_args(None);
        assert_eq!(
            whole,
            [
                "nextest",
                "--no-report",
                "--package",
                "opentide-fuzz",
                "--test",
                "replay"
            ]
        );
        let one = replay_args(Some("test(=kql_saved)"));
        assert_eq!(one[..6], whole[..]);
        assert_eq!(one[6..], ["-E", "test(=kql_saved)"]);
    }

    #[test]
    fn a_corpus_that_is_missing_or_a_file_is_refused() {
        let missing = std::env::temp_dir().join("reach-corpus-does-not-exist");
        assert!(absolute_corpus(&missing).is_err());
        let file = std::env::temp_dir().join(format!("reach-corpus-file-{}", std::process::id()));
        std::fs::write(&file, "x").unwrap();
        assert!(absolute_corpus(&file).is_err());
        std::fs::remove_file(&file).unwrap();
    }

    #[test]
    fn a_floor_above_the_reach_fails_and_a_floor_at_it_passes() {
        let policy = policy("ratchet = 2\n[floor]\nkql = 40\n");
        let report = gate_reach(&policy, &reach(&[("kql", 1000, 399)]), None);
        assert!(!report.passed());
        assert!(
            failure(&report, "kql")
                .unwrap()
                .contains("below its floor of 40%")
        );
        let report = gate_reach(&policy, &reach(&[("kql", 1000, 400)]), None);
        assert!(report.passed(), "exactly the floor is a pass");
        assert!(
            report
                .markdown()
                .contains("Every crate meets its floor and the ratchet.")
        );
        assert!(report.markdown().contains("No previous reach.json"));
    }

    #[test]
    fn a_fall_of_three_points_fails_and_one_or_two_points_pass() {
        let policy = policy("ratchet = 2\n");
        let before = reach(&[("kql", 1000, 500)]);
        for (reached, passes) in [
            (480, true),
            (490, true),
            (479, false),
            (470, false),
            (520, true),
        ] {
            let report = gate_reach(&policy, &reach(&[("kql", 1000, reached)]), Some(&before));
            assert_eq!(report.passed(), passes, "{reached} of 1000 after 500");
        }
        let report = gate_reach(&policy, &reach(&[("kql", 1000, 470)]), Some(&before));
        let text = report.markdown();
        assert!(
            failure(&report, "kql")
                .unwrap()
                .contains("fell from 50.00% to 47.00%, more than the ratchet's 2 points"),
            "{text}"
        );
        assert!(text.contains("- `kql`: 50.00% to 47.00%"), "{text}");
    }

    #[test]
    fn the_ratchet_compares_shares_when_the_lines_change() {
        let policy = policy("ratchet = 2\n");
        // 50% of 1000 to 48% of 2000: two points, a pass; 47.9% fails.
        let before = reach(&[("kql", 1000, 500)]);
        assert!(gate_reach(&policy, &reach(&[("kql", 2000, 960)]), Some(&before)).passed());
        assert!(!gate_reach(&policy, &reach(&[("kql", 2000, 958)]), Some(&before)).passed());
    }

    #[test]
    fn a_fall_within_the_ratchet_is_listed_and_a_rise_is_not() {
        let policy = policy("ratchet = 2\n");
        let before = reach(&[("kql", 100, 50), ("core", 100, 10)]);
        let now = reach(&[("kql", 100, 49), ("core", 100, 30)]);
        let report = gate_reach(&policy, &now, Some(&before));
        assert!(report.passed());
        let text = report.markdown();
        assert!(text.contains("Crates that fell"), "{text}");
        assert!(text.contains("- `kql`: 50.00% to 49.00%"), "{text}");
        assert!(!text.contains("- `core`"), "{text}");
        assert!(
            text.contains(
                "| `kql` | 49 / 100 | 49.00% |  | 50.00% | pass, fell within the ratchet |"
            )
        );
    }

    #[test]
    fn a_crate_the_replay_stopped_reaching_fails() {
        let policy = policy("ratchet = 2\n[floor]\ncore = 1\n");
        // `kql` was measured before and is gone; `core` has a floor and nothing measured.
        let before = reach(&[("kql", 100, 50)]);
        let report = gate_reach(&policy, &reach(&[]), Some(&before));
        assert!(!report.passed());
        assert!(
            failure(&report, "kql")
                .unwrap()
                .contains("no longer reaches it")
        );
        assert!(failure(&report, "core").is_some());
        // A crate with lines 0 counts as not measured.
        let report = gate_reach(&policy, &reach(&[("core", 0, 0)]), None);
        assert!(!report.passed());
    }

    #[test]
    fn a_new_crate_and_a_crate_without_a_floor_pass() {
        let report = gate_reach(
            &policy("ratchet = 0\n"),
            &reach(&[("new", 10, 0)]),
            Some(&reach(&[("kql", 10, 5)])),
        );
        // `kql` vanished: the one failure.
        assert_eq!(
            report
                .rows
                .iter()
                .filter(|r| !r.passed())
                .map(|r| r.krate.as_str())
                .collect::<Vec<_>>(),
            vec!["kql"]
        );
        assert!(gate_reach(&policy("ratchet = 0\n"), &reach(&[("new", 10, 0)]), None).passed());
    }

    #[test]
    fn a_ratchet_of_zero_fails_any_fall() {
        let policy = policy("ratchet = 0\n");
        let before = reach(&[("kql", 1000, 500)]);
        assert!(gate_reach(&policy, &reach(&[("kql", 1000, 500)]), Some(&before)).passed());
        assert!(!gate_reach(&policy, &reach(&[("kql", 1000, 499)]), Some(&before)).passed());
    }

    // ----- the gaps -----

    #[test]
    fn gaps_are_the_suites_lines_the_replay_did_not_run() {
        // The replay ran lines 3-4 and 9 of lib.rs, and nothing of b.rs.
        let mut replay = reach(&[("kql", 10, 3)]);
        replay.crates.get_mut("kql").unwrap().files.insert(
            "crates/kql/src/lib.rs".to_owned(),
            FileReach {
                lines: 5,
                reached: 3,
                ranges: vec![[3, 4], [9, 9]],
            },
        );
        let suite = lcov(
            "SF:/w/crates/kql/src/lib.rs\nDA:3,1\nDA:4,1\nDA:5,1\nDA:6,1\nDA:9,1\nDA:10,0\nend_of_record\n\
             SF:/w/crates/kql/src/b.rs\nDA:1,1\nDA:2,1\nDA:3,1\nend_of_record\n\
             SF:/w/crates/kql/src/same.rs\nDA:1,0\nend_of_record\n\
             SF:/w/crates/core/src/c.rs\nDA:1,1\nend_of_record\n\
             SF:/w/crates/kql/tests/t.rs\nDA:1,1\nDA:2,1\nDA:3,1\nDA:4,1\nend_of_record\n\
             SF:/w/crates/kql/src/tests.rs\nDA:1,1\nDA:2,1\nDA:3,1\nDA:4,1\nend_of_record\n\
             SF:/w/crates/opentide-fuzz/src/lib.rs\nDA:1,1\nend_of_record\n",
        );
        let found = gaps(&scope(), &replay, &suite, 20).unwrap();
        assert_eq!(
            found["kql"],
            vec![
                Gap {
                    file: "crates/kql/src/b.rs".into(),
                    gap: 3,
                    suite: 3,
                    replay: 0
                },
                Gap {
                    file: "crates/kql/src/lib.rs".into(),
                    gap: 2,
                    suite: 5,
                    replay: 3
                },
            ],
            "most lines first; test files, the harness and a file the suite never ran are not listed"
        );
        assert_eq!(
            found["core"],
            vec![Gap {
                file: "crates/core/src/c.rs".into(),
                gap: 1,
                suite: 1,
                replay: 0
            }]
        );
        assert_eq!(found.len(), 2);
        let text = gaps_markdown(&found, 20);
        assert!(
            text.contains("### `kql` (5 lines in the files below)"),
            "{text}"
        );
        assert!(
            text.contains("| `crates/kql/src/b.rs` | 3 | 3 | 0 |"),
            "{text}"
        );
        assert!(
            text.find("`kql`").unwrap() < text.find("`core`").unwrap(),
            "{text}"
        );
    }

    #[test]
    fn a_crates_list_is_cut_to_the_top_files_with_ties_by_path() {
        let mut replay = reach(&[("kql", 1, 1)]);
        replay.crates.get_mut("kql").unwrap().files.insert(
            "crates/kql/src/seen.rs".to_owned(),
            FileReach {
                lines: 1,
                reached: 1,
                ranges: vec![[1, 1]],
            },
        );
        let mut text =
            String::from("SF:/w/crates/kql/src/seen.rs\nDA:1,1\nDA:2,1\nend_of_record\n");
        for name in ["d", "a", "c", "b"] {
            text.push_str(&format!(
                "SF:/w/crates/kql/src/{name}.rs\nDA:1,1\nend_of_record\n"
            ));
        }
        let found = gaps(&scope(), &replay, &lcov(&text), 3).unwrap();
        let names: Vec<&str> = found["kql"].iter().map(|g| g.file.as_str()).collect();
        assert_eq!(
            names,
            vec![
                "crates/kql/src/a.rs",
                "crates/kql/src/b.rs",
                "crates/kql/src/c.rs"
            ]
        );
    }

    #[test]
    fn no_gap_is_said_and_files_of_another_checkout_are_refused() {
        let mut replay = reach(&[("kql", 1, 1)]);
        replay.crates.get_mut("kql").unwrap().files.insert(
            "crates/kql/src/lib.rs".to_owned(),
            FileReach {
                lines: 1,
                reached: 1,
                ranges: vec![[1, 1]],
            },
        );
        let found = gaps(
            &scope(),
            &replay,
            &lcov("SF:/w/crates/kql/src/lib.rs\nDA:1,1\nend_of_record\n"),
            20,
        )
        .unwrap();
        assert!(found.is_empty());
        assert!(gaps_markdown(&found, 20).contains("No gap"));
        // Relative paths in the suite's report are read from the root.
        let relative = gaps(
            &scope(),
            &replay,
            &lcov("SF:crates/kql/src/lib.rs\nDA:1,1\nDA:2,1\nend_of_record\n"),
            20,
        )
        .unwrap();
        assert_eq!(relative["kql"][0].gap, 1);
        // Nothing in common: not one checkout.
        let other = gaps(
            &scope(),
            &replay,
            &lcov("SF:/w/crates/kql/src/other.rs\nDA:1,1\nend_of_record\n"),
            20,
        );
        assert!(other.unwrap_err().to_string().contains("one checkout"));
    }
    #[test]
    fn a_file_may_reach_every_one_of_its_lines() {
        let doc = r#"{"version":1,"crates":{"k":{"lines":10,"reached":10,"files":{"src/a.rs":{"lines":10,"reached":10,"ranges":[[1,10]]}}}}}"#;
        assert!(Reach::parse(doc).is_ok());
        let one = doc.replace("[[1,10]]", "[[3,3]]");
        assert!(
            Reach::parse(&one).is_ok(),
            "a range of one line is in order"
        );
    }

    #[test]
    fn a_crate_fell_only_when_its_share_of_reached_lines_is_lower() {
        let row = |now, before| ReachRow {
            krate: "k".to_owned(),
            now,
            before,
            floor: None,
            failure: None,
        };
        assert!(row(Some((100, 49)), Some((100, 50))).fell());
        assert!(
            !row(Some((100, 50)), Some((100, 50))).fell(),
            "equal is not a fall"
        );
        assert!(!row(Some((100, 51)), Some((100, 50))).fell());
        // The share, not the count: 1 of 2 against 49 of 100.
        assert!(!row(Some((2, 1)), Some((100, 49))).fell());
        assert!(
            row(None, Some((100, 50))).fell(),
            "a crate no longer measured fell"
        );
        assert!(
            !row(Some((100, 50)), None).fell(),
            "nothing before to fall from"
        );
        assert!(!row(None, None).fell());
        // A previous run with no lines is no baseline: nothing can fall from it.
        assert!(!row(Some((100, 50)), Some((0, 5))).fell());
        assert!(
            !row(Some((0, 0)), Some((100, 50))).fell(),
            "no lines now: not a fall"
        );
    }
}
