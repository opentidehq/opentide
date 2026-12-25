//! `cargo xtask fuzz-floors`: the fuzz floors only rise (#2891, epic #2759), and so do the
//! coverage floors (#5255).
//!
//! Three tables hold a floor: `xtask/coverage.toml`'s `[fuzz.floor]` (each crate's reach, in
//! percent) and `[floor]` (each crate's line coverage, 100 without an entry), and `xtask/fuzz.toml`'s `floor_inputs` (the inputs a run of a target should run,
//! from its class or its own entry). The PR gate runs this against the base branch's copies and
//! fails when a floor falls, or when one goes without the thing it belongs to going too (a crate's
//! reach floor without the crate, a target's floor without the target) or loosens `[fuzz] ratchet`,
//! the points a crate's reach may fall a night, which is the same as a lower floor. A change that lowers one
//! on purpose carries the label [`LABEL`] and a line with the reason in its body ([`FUZZ`], [`LINES`]).

use anyhow::{Context, Result, bail};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

/// The label of a pull request that lowers a floor on purpose, of either kind: ci.yml runs again
/// for the labels it knows, so a second one would be a change there too.
pub const LABEL: &str = "fuzz-floor-lowered";

/// The start of the line of the body that gives the reason for a lower fuzz floor or a larger
/// ratchet (any case).
pub const FUZZ: &str = "fuzz floor lowered:";

/// The same for a line-coverage floor: code that moved from one crate to another, say.
pub const LINES: &str = "coverage floor lowered:";

/// The fewest characters a reason has, after the prefix.
const MIN_REASON: usize = 10;

/// `xtask/coverage.toml`, as far as the floors.
#[derive(Debug, Default, Deserialize)]
struct CoverageFile {
    /// None in a revision from before the table (#5255).
    floor: Option<BTreeMap<String, u64>>,
    #[serde(default)]
    fuzz: CoverageFuzz,
}

#[derive(Debug, Default, Deserialize)]
struct CoverageFuzz {
    ratchet: Option<u64>,
    #[serde(default)]
    floor: BTreeMap<String, u64>,
}

/// `xtask/fuzz.toml`, as far as the floors.
#[derive(Debug, Default, Deserialize)]
struct FuzzFile {
    #[serde(default)]
    class: BTreeMap<String, ClassEntry>,
    #[serde(default)]
    target: BTreeMap<String, TargetEntry>,
}

#[derive(Debug, Deserialize)]
struct ClassEntry {
    floor_inputs: Option<u64>,
}

#[derive(Debug, Deserialize)]
struct TargetEntry {
    class: String,
    floor_inputs: Option<u64>,
}

/// Every floor of a revision, and what each belongs to.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Floors {
    /// Each crate's line-coverage floor, in percent, where it is not 100; none when the revision
    /// has no such table.
    pub lines: Option<BTreeMap<String, u64>>,
    /// Each crate's reach floor, in percent.
    pub reach: BTreeMap<String, u64>,
    /// The points a crate's reach may fall below the previous night's (`[fuzz] ratchet`).
    pub ratchet: Option<u64>,
    /// Each target's floor in inputs: its own, else its class's.
    pub inputs: BTreeMap<String, u64>,
    /// Every target of `fuzz.toml`, with or without a floor.
    pub targets: BTreeSet<String>,
}

/// The floors in the text of `coverage.toml` and `fuzz.toml` (empty text: no floors).
///
/// # Errors
/// When either text is not the TOML it should be.
pub fn read(coverage: &str, fuzz: &str) -> Result<Floors> {
    let coverage: CoverageFile = toml::from_str(coverage).context("parse xtask/coverage.toml")?;
    let fuzz: FuzzFile = toml::from_str(fuzz).context("parse xtask/fuzz.toml")?;
    let mut floors = Floors {
        lines: coverage.floor,
        reach: coverage.fuzz.floor,
        ratchet: coverage.fuzz.ratchet,
        ..Floors::default()
    };
    for (name, target) in &fuzz.target {
        floors.targets.insert(name.clone());
        let class = fuzz.class.get(&target.class).and_then(|c| c.floor_inputs);
        if let Some(floor) = target.floor_inputs.or(class) {
            floors.inputs.insert(name.clone(), floor);
        }
    }
    Ok(floors)
}

/// One floor a change lowered or dropped.
#[derive(Debug, PartialEq, Eq)]
pub struct Lowered {
    /// What the floor is of: `reach opentide-kql`, `inputs datadog`.
    pub what: String,
    /// The base branch's floor.
    pub base: u64,
    /// The change's, or none when it was removed.
    pub head: Option<u64>,
    /// A tolerance that grew (the `ratchet`): `head` is above `base`, which lowers the gate.
    pub looser: bool,
    /// The start of the line that allows it: [`FUZZ`] or [`LINES`].
    pub prefix: &'static str,
}

impl std::fmt::Display for Lowered {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.head {
            Some(head) if self.looser => {
                write!(out, "{}: {} -> {head} (looser)", self.what, self.base)
            }
            Some(head) => write!(out, "{}: {} -> {head}", self.what, self.base),
            None => write!(out, "{}: {} -> removed", self.what, self.base),
        }
    }
}

/// The floors `head` lowers or removes against `base`.
///
/// A reach floor may go with its crate (`crate_exists` says whether the crate is still in the
/// workspace) and an inputs floor with its target. A floor that is new, or higher, is fine.
pub fn lowered(base: &Floors, head: &Floors, crate_exists: impl Fn(&str) -> bool) -> Vec<Lowered> {
    let mut found = Vec::new();
    for (name, &was) in &base.reach {
        match head.reach.get(name) {
            Some(&now) if now >= was => {}
            None if !crate_exists(name) => {}
            now => found.push(Lowered {
                what: format!("reach {name}"),
                base: was,
                head: now.copied(),
                looser: false,
                prefix: FUZZ,
            }),
        }
    }
    for (name, &was) in &base.inputs {
        match head.inputs.get(name) {
            Some(&now) if now >= was => {}
            None if !head.targets.contains(name) => {}
            now => found.push(Lowered {
                what: format!("inputs {name}"),
                base: was,
                head: now.copied(),
                looser: false,
                prefix: FUZZ,
            }),
        }
    }
    // The ratchet is a tolerance, so a larger one (or none) loosens the reach gate as a lower
    // floor does.
    if let Some(was) = base.ratchet
        && head.ratchet.is_none_or(|now| now > was)
    {
        found.push(Lowered {
            what: "ratchet".into(),
            base: was,
            head: head.ratchet,
            looser: true,
            prefix: FUZZ,
        });
    }
    if let Some(was) = &base.lines {
        // Without an entry a crate is held to 100, a new one too.
        let now = head.lines.clone().unwrap_or_default();
        for (name, &percent) in &now {
            let was = was.get(name).copied().unwrap_or(100);
            if percent < was {
                found.push(Lowered {
                    what: format!("coverage {name}"),
                    base: was,
                    head: Some(percent),
                    looser: false,
                    prefix: LINES,
                });
            }
        }
    }
    found
}

/// The reason a pull request gives for lowering a floor, when it may: it carries [`LABEL`]
/// (`labels` is a JSON list of names) and a line of `body` starts with `prefix` and
/// says why in at least ten characters.
#[must_use]
pub fn waiver(prefix: &str, labels: &str, body: &str) -> Option<String> {
    let names: Vec<String> = serde_json::from_str(labels).unwrap_or_default();
    if !names.iter().any(|name| name == LABEL) {
        return None;
    }
    body.lines().find_map(|line| {
        let line = line.trim();
        let head = line.get(..prefix.len())?;
        let reason = line.get(prefix.len()..)?.trim();
        (head.eq_ignore_ascii_case(prefix) && reason.chars().count() >= MIN_REASON)
            .then(|| reason.to_string())
    })
}

/// `cargo xtask fuzz-floors`'s arguments.
#[derive(Debug, clap::Args)]
pub struct Args {
    /// The base branch's revision to compare with (a commit, `origin/development`)
    #[arg(long)]
    pub base: String,
}

/// The text of `path` at `revision`; empty when the file is not there.
fn at_revision(root: &Path, revision: &str, path: &str) -> Result<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["show", &format!("{revision}:{path}")])
        .output()
        .context("run git show")?;
    if output.status.success() {
        return Ok(String::from_utf8_lossy(&output.stdout).into_owned());
    }
    let reason = String::from_utf8_lossy(&output.stderr);
    if reason.contains("exists on disk, but not in") || reason.contains("does not exist in") {
        return Ok(String::new());
    }
    bail!("git show {revision}:{path}: {}", reason.trim())
}

/// Compares the working tree's floors with `--base`'s: whether they only rose, or the
/// pull request (`FUZZ_FLOOR_LABELS`, `FUZZ_FLOOR_BODY`) says why one fell.
///
/// # Errors
/// When a file cannot be read or parsed, or git cannot run.
pub fn run(args: &Args) -> Result<bool> {
    let labels = std::env::var("FUZZ_FLOOR_LABELS").unwrap_or_default();
    let body = std::env::var("FUZZ_FLOOR_BODY").unwrap_or_default();
    run_in(Path::new("."), &args.base, &labels, &body)
}

/// [`run`] in the repository at `root`, with the pull request's labels and body given.
fn run_in(root: &Path, base: &str, labels: &str, body: &str) -> Result<bool> {
    let read_head =
        |path: &str| std::fs::read_to_string(root.join(path)).with_context(|| path.to_string());
    let base_name = base;
    let base = read(
        &at_revision(root, base_name, "xtask/coverage.toml")?,
        &at_revision(root, base_name, "xtask/fuzz.toml")?,
    )?;
    let head = read(
        &read_head("xtask/coverage.toml")?,
        &read_head("xtask/fuzz.toml")?,
    )?;
    let found = lowered(&base, &head, |name| root.join("crates").join(name).is_dir());
    if found.is_empty() {
        println!("fuzz floors: none lowered or removed against {base_name}");
        return Ok(true);
    }
    for floor in &found {
        println!("fuzz floors: lowered: {floor}");
    }
    let mut passed = true;
    for prefix in [FUZZ, LINES] {
        if !found.iter().any(|floor| floor.prefix == prefix) {
            continue;
        }
        if let Some(reason) = waiver(prefix, labels, body) {
            println!("fuzz floors: allowed by the `{LABEL}` label: {reason}");
        } else {
            passed = false;
            eprintln!(
                "floors only rise: raise what they measure instead, or label the pull request \
                 `{LABEL}` and give the reason in a line of its description that starts with \
                 `{prefix}`"
            );
        }
    }
    Ok(passed)
}

#[cfg(test)]
mod tests {
    use super::*;

    const COVERAGE: &str =
        "[fuzz]\nratchet = 2\n[fuzz.floor]\nopentide-kql = 45\nopentide-gone = 10\n";
    const FUZZ: &str = "[class.deep]\nfloor_inputs = 1000\n[class.fast]\ncores = 1\n\
        [target]\nkql = { class = \"deep\" }\nodd = { class = \"deep\", floor_inputs = 50 }\n\
        free = { class = \"fast\" }\n";

    fn floors(coverage: &str, fuzz: &str) -> Floors {
        read(coverage, fuzz).unwrap_or_default()
    }

    #[test]
    fn a_floor_is_the_targets_own_else_its_classs_and_none_without_either() {
        let got = floors(COVERAGE, FUZZ);
        assert_eq!(got.inputs.get("kql"), Some(&1000));
        assert_eq!(got.inputs.get("odd"), Some(&50));
        assert!(!got.inputs.contains_key("free"));
        assert!(got.targets.contains("free"));
        assert_eq!(got.reach.get("opentide-kql"), Some(&45));
    }

    #[test]
    fn nothing_changed_or_floors_that_rose_pass() {
        let base = floors(COVERAGE, FUZZ);
        assert!(lowered(&base, &floors(COVERAGE, FUZZ), |_| true).is_empty());
        let higher = floors(
            &COVERAGE.replace("= 45", "= 50"),
            &FUZZ.replace("floor_inputs = 1000", "floor_inputs = 2000"),
        );
        assert!(lowered(&base, &higher, |_| true).is_empty());
    }

    #[test]
    fn a_reach_floor_that_fell_or_went_is_named() {
        let base = floors(COVERAGE, FUZZ);
        let fell = floors(&COVERAGE.replace("= 45", "= 44"), FUZZ);
        assert_eq!(
            lowered(&base, &fell, |_| true),
            vec![Lowered {
                what: "reach opentide-kql".into(),
                base: 45,
                head: Some(44),
                looser: false,
                prefix: super::FUZZ,
            }]
        );
        let removed = floors(&COVERAGE.replace("opentide-kql = 45\n", ""), FUZZ);
        let found = lowered(&base, &removed, |_| true);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].to_string(), "reach opentide-kql: 45 -> removed");
    }

    #[test]
    fn a_reach_floor_may_go_with_its_crate() {
        let base = floors(COVERAGE, FUZZ);
        let head = floors(&COVERAGE.replace("opentide-gone = 10\n", ""), FUZZ);
        assert!(lowered(&base, &head, |name| name != "opentide-gone").is_empty());
        assert_eq!(lowered(&base, &head, |_| true).len(), 1);
    }

    #[test]
    fn an_inputs_floor_that_fell_or_lost_its_class_floor_is_named() {
        let base = floors(COVERAGE, FUZZ);
        let fell = floors(
            COVERAGE,
            &FUZZ.replace("floor_inputs = 1000", "floor_inputs = 999"),
        );
        let names: Vec<String> = lowered(&base, &fell, |_| true)
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(names, ["inputs kql: 1000 -> 999"]);
        // `odd` falls back to the class's 999, which is above its own 50: fine, but dropping the
        // class floor and `odd`'s own both is a removal of two floors.
        let none = floors(
            COVERAGE,
            &FUZZ
                .replace("floor_inputs = 1000\n", "")
                .replace(", floor_inputs = 50", ""),
        );
        assert_eq!(lowered(&base, &none, |_| true).len(), 2);
    }

    #[test]
    fn an_inputs_floor_may_go_with_its_target() {
        let base = floors(COVERAGE, FUZZ);
        let head = floors(
            COVERAGE,
            &FUZZ.replace("odd = { class = \"deep\", floor_inputs = 50 }\n", ""),
        );
        assert!(lowered(&base, &head, |_| true).is_empty());
    }

    #[test]
    fn a_floor_that_is_new_is_not_a_change_against_nothing() {
        assert!(lowered(&Floors::default(), &floors(COVERAGE, FUZZ), |_| true).is_empty());
    }

    #[test]
    fn a_larger_ratchet_or_none_is_a_lower_floor_and_a_smaller_one_is_not() {
        let base = floors(COVERAGE, FUZZ);
        let looser = floors(&COVERAGE.replace("ratchet = 2", "ratchet = 20"), FUZZ);
        let names: Vec<String> = lowered(&base, &looser, |_| true)
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(names, ["ratchet: 2 -> 20 (looser)"]);
        let gone = floors(&COVERAGE.replace("ratchet = 2\n", ""), FUZZ);
        assert_eq!(lowered(&base, &gone, |_| true).len(), 1);
        let tighter = floors(&COVERAGE.replace("ratchet = 2", "ratchet = 1"), FUZZ);
        assert!(lowered(&base, &tighter, |_| true).is_empty());
        assert!(lowered(&floors(COVERAGE, FUZZ), &floors(COVERAGE, FUZZ), |_| true).is_empty());
    }

    #[test]
    fn the_label_and_a_reason_in_the_body_waive_and_neither_alone_does() {
        let labels = r#"["bug","fuzz-floor-lowered"]"#;
        let body = "Some text\nFuzz floor lowered: datadog's parser is rewritten, rate halves\n";
        assert_eq!(
            waiver(super::FUZZ, labels, body).as_deref(),
            Some("datadog's parser is rewritten, rate halves")
        );
        assert_eq!(waiver(super::FUZZ, r#"["bug"]"#, body), None, "no label");
        assert_eq!(
            waiver(super::FUZZ, labels, "no reason here"),
            None,
            "no reason"
        );
        assert_eq!(
            waiver(super::FUZZ, labels, "fuzz floor lowered: ok"),
            None,
            "a reason too short"
        );
        assert_eq!(
            waiver(super::FUZZ, labels, "Fuzz floor lowered:   \n"),
            None,
            "an empty reason"
        );
        assert_eq!(
            waiver(super::FUZZ, "not json", body),
            None,
            "labels that do not parse"
        );
    }

    /// A git repository whose one commit holds the given floors; returns it with the commit.
    fn repo_with(coverage: &str, fuzz: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join("xtask")).unwrap();
        std::fs::write(dir.path().join("xtask/coverage.toml"), coverage).unwrap();
        std::fs::write(dir.path().join("xtask/fuzz.toml"), fuzz).unwrap();
        let git = |args: &[&str]| {
            let status = Command::new("git")
                .arg("-C")
                .arg(dir.path())
                .args([
                    "-c",
                    "user.name=t",
                    "-c",
                    "user.email=t@t",
                    "-c",
                    "commit.gpgsign=false",
                ])
                .args(args)
                // A git hook running the tests exports these: they win over `-C`.
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE")
                .output()
                .unwrap();
            assert!(status.status.success(), "git {args:?}");
        };
        git(&["init", "-q"]);
        git(&["add", "."]);
        git(&["commit", "-q", "-m", "base"]);
        dir
    }

    #[test]
    fn a_file_at_a_revision_is_its_text() {
        let repo = repo_with("[fuzz]\nratchet = 2\n", "");
        let got = at_revision(repo.path(), "HEAD", "xtask/coverage.toml").unwrap();
        assert_eq!(got, "[fuzz]\nratchet = 2\n");
    }

    #[test]
    fn a_file_missing_at_a_revision_is_empty_whether_or_not_it_is_on_disk() {
        let repo = repo_with("", "");
        // On disk, not in the revision: "exists on disk, but not in".
        std::fs::write(repo.path().join("new.toml"), "x").unwrap();
        assert_eq!(at_revision(repo.path(), "HEAD", "new.toml").unwrap(), "");
        // Nowhere: "does not exist in".
        assert_eq!(
            at_revision(repo.path(), "HEAD", "nowhere.toml").unwrap(),
            ""
        );
    }

    #[test]
    fn an_unknown_revision_is_an_error_not_an_empty_file() {
        let repo = repo_with("", "");
        let err = at_revision(repo.path(), "no-such-revision", "xtask/fuzz.toml").unwrap_err();
        assert!(err.to_string().contains("no-such-revision"), "{err}");
    }

    #[test]
    fn a_run_passes_when_nothing_fell_and_fails_when_a_floor_did() {
        let repo = repo_with(COVERAGE, FUZZ);
        assert!(run_in(repo.path(), "HEAD", "", "").unwrap());
        std::fs::write(
            repo.path().join("xtask/coverage.toml"),
            COVERAGE.replace("= 45", "= 44"),
        )
        .unwrap();
        assert!(!run_in(repo.path(), "HEAD", "", "").unwrap());
    }

    #[test]
    fn a_run_that_lowered_a_floor_passes_with_the_waiver() {
        let repo = repo_with(COVERAGE, FUZZ);
        std::fs::write(
            repo.path().join("xtask/coverage.toml"),
            COVERAGE.replace("= 45", "= 44"),
        )
        .unwrap();
        let labels = r#"["fuzz-floor-lowered"]"#;
        let body = "Fuzz floor lowered: the target was rewritten";
        assert!(run_in(repo.path(), "HEAD", labels, body).unwrap());
    }

    #[test]
    fn run_reads_the_working_tree_from_the_current_directory() {
        // Tests run in `xtask/`, one level below the repository root `run` expects to be in: the
        // base revision's files are found (git paths are from the root), the working tree's are
        // not, and that is an error, not a verdict.
        let err = run(&Args {
            base: "HEAD".into(),
        })
        .unwrap_err();
        // The io error's kind, not its text: the message is the OS's, in its language.
        assert!(
            err.chain().any(|cause| cause
                .downcast_ref::<std::io::Error>()
                .is_some_and(|io| io.kind() == std::io::ErrorKind::NotFound)),
            "{err:#}"
        );
    }

    #[test]
    fn a_run_without_the_working_trees_files_is_an_error() {
        let repo = repo_with(COVERAGE, FUZZ);
        std::fs::remove_file(repo.path().join("xtask/fuzz.toml")).unwrap();
        assert!(run_in(repo.path(), "HEAD", "", "").is_err());
    }

    #[test]
    fn the_repositorys_own_files_parse_and_hold_the_floors() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let read_file = |name: &str| std::fs::read_to_string(root.join(name)).unwrap_or_default();
        let got = floors(
            &read_file("xtask/coverage.toml"),
            &read_file("xtask/fuzz.toml"),
        );
        assert!(got.reach.len() > 10, "{} reach floors", got.reach.len());
        assert_eq!(
            got.inputs.len(),
            got.targets.len(),
            "every target has a floor"
        );
    }

    #[test]
    fn a_coverage_floor_that_fell_or_is_new_is_named_and_one_that_rose_or_went_is_not() {
        let at = |text: &str| floors(text, "");
        let base = at("[floor]\na = 80\nb = 90\n");
        let named = |text: &str| {
            lowered(&base, &at(text), |_| true)
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
        };
        let none: [&str; 0] = [];
        assert_eq!(named("[floor]\na = 80\nb = 91\n"), none);
        assert_eq!(
            named("[floor]\na = 81\n"),
            none,
            "without an entry it is 100"
        );
        assert_eq!(named(""), none, "every crate is at 100");
        assert_eq!(
            named("[floor]\na = 79\nb = 90\nc = 99\n"),
            ["coverage a: 80 -> 79", "coverage c: 100 -> 99"]
        );
        // The change that brings the table in lowers nothing.
        let before = at("[fuzz]\nratchet = 2\n");
        assert!(
            !lowered(
                &before,
                &at("[fuzz]\nratchet = 2\n[floor]\na = 1\n"),
                |_| true
            )
            .iter()
            .any(|floor| floor.prefix == LINES)
        );
    }

    #[test]
    fn a_run_that_lowered_two_kinds_of_floor_needs_the_reason_of_each() {
        let coverage = format!("[floor]\na = 80\n{COVERAGE}");
        let repo = repo_with(&coverage, FUZZ);
        let write = |text: String| {
            std::fs::write(repo.path().join("xtask/coverage.toml"), text).unwrap();
        };
        let lines = coverage.replace("a = 80", "a = 79");
        write(lines.clone());
        let run = |labels: &str, body: &str| run_in(repo.path(), "HEAD", labels, body).unwrap();
        let fuzz_reason = "Fuzz floor lowered: the target was rewritten";
        let lines_reason = "Coverage floor lowered: its tested half moved to b";
        let label = r#"["fuzz-floor-lowered"]"#;
        assert!(!run(label, fuzz_reason));
        assert!(!run("[]", lines_reason));
        assert!(run(label, lines_reason));
        write(lines.replace("= 45", "= 44"));
        assert!(!run(label, lines_reason));
        assert!(!run(label, fuzz_reason));
        assert!(run(label, &format!("{lines_reason}\n{fuzz_reason}")));
    }
}
