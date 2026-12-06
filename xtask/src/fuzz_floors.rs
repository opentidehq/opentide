//! `cargo xtask fuzz-floors`: the fuzz floors only rise (#2891, epic #2759).
//!
//! Two tables hold a floor: `xtask/coverage.toml`'s `[fuzz.floor]` (each crate's reach, in
//! percent) and `xtask/fuzz.toml`'s `floor_inputs` (the inputs a run of a target should run,
//! from its class or its own entry). The PR gate runs this against the base branch's copies and
//! fails when a floor falls, or when one goes without the thing it belongs to going too (a crate's
//! reach floor without the crate, a target's floor without the target) or loosens `[fuzz] ratchet`,
//! the points a crate's reach may fall a night, which is the same as a lower floor. A change that lowers one
//! on purpose carries the label [`LABEL`] and a line [`REASON_PREFIX`] with the reason in its body.

use anyhow::{Context, Result, bail};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

/// The label of a pull request that lowers a floor on purpose.
pub const LABEL: &str = "fuzz-floor-lowered";

/// The start of the line of the body that gives the reason (any case).
pub const REASON_PREFIX: &str = "fuzz floor lowered:";

/// The fewest characters a reason has, after the prefix.
const MIN_REASON: usize = 10;

/// `xtask/coverage.toml`, as far as the floors.
#[derive(Debug, Default, Deserialize)]
struct CoverageFile {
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
        });
    }
    found
}

/// The reason a pull request gives for lowering a floor, when it may: it carries [`LABEL`]
/// (`labels` is a JSON list of names) and a line of `body` starts with [`REASON_PREFIX`] and
/// says why in at least ten characters.
#[must_use]
pub fn waiver(labels: &str, body: &str) -> Option<String> {
    let names: Vec<String> = serde_json::from_str(labels).unwrap_or_default();
    if !names.iter().any(|name| name == LABEL) {
        return None;
    }
    body.lines().find_map(|line| {
        let line = line.trim();
        let head = line.get(..REASON_PREFIX.len())?;
        let reason = line.get(REASON_PREFIX.len()..)?.trim();
        (head.eq_ignore_ascii_case(REASON_PREFIX) && reason.chars().count() >= MIN_REASON)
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
fn at_revision(revision: &str, path: &str) -> Result<String> {
    let output = Command::new("git")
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
    let read_head = |path: &str| std::fs::read_to_string(path).with_context(|| path.to_string());
    let base = read(
        &at_revision(&args.base, "xtask/coverage.toml")?,
        &at_revision(&args.base, "xtask/fuzz.toml")?,
    )?;
    let head = read(
        &read_head("xtask/coverage.toml")?,
        &read_head("xtask/fuzz.toml")?,
    )?;
    let found = lowered(&base, &head, |name| Path::new("crates").join(name).is_dir());
    if found.is_empty() {
        println!("fuzz floors: none lowered or removed against {}", args.base);
        return Ok(true);
    }
    for floor in &found {
        println!("fuzz floors: lowered: {floor}");
    }
    let labels = std::env::var("FUZZ_FLOOR_LABELS").unwrap_or_default();
    let body = std::env::var("FUZZ_FLOOR_BODY").unwrap_or_default();
    if let Some(reason) = waiver(&labels, &body) {
        println!("fuzz floors: allowed by the `{LABEL}` label: {reason}");
        return Ok(true);
    }
    eprintln!(
        "fuzz floors only rise: raise the reach or the speed instead, or label the pull request \
         `{LABEL}` and give the reason in a line of its description that starts with \
         `Fuzz floor lowered:`"
    );
    Ok(false)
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
                looser: false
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
            waiver(labels, body).as_deref(),
            Some("datadog's parser is rewritten, rate halves")
        );
        assert_eq!(waiver(r#"["bug"]"#, body), None, "no label");
        assert_eq!(waiver(labels, "no reason here"), None, "no reason");
        assert_eq!(
            waiver(labels, "fuzz floor lowered: ok"),
            None,
            "a reason too short"
        );
        assert_eq!(
            waiver(labels, "Fuzz floor lowered:   \n"),
            None,
            "an empty reason"
        );
        assert_eq!(waiver("not json", body), None, "labels that do not parse");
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
}
