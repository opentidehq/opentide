//! `cargo xtask fuzz select`: the targets a pull request's change fuzzes (#2766, #2977).
//!
//! The selection reads the lines a change touches (`--base`/`--head`, or `--paths` for a dry run
//! that reads no repository) and picks the targets whose reach map (`--reach`, the nightly's
//! `fuzz-reach`, #2889) holds one. The crate lists of `xtask/fuzz.toml`, followed through the
//! dependency graph, are the fallback for a file no map is hit by and a target with no map. It prints
//! the selection as JSON and, with `--out`, writes the plan the shards run (the nightly's
//! `shards.json` format) and sets the outputs of the CI job's step.
//!
//! What is selected, in order of rule:
//!
//! * Docs, tests, workflows and anything outside the fuzzed crates: nothing.
//! * The harness (`crates/opentide-fuzz/src`, the engine, `xtask/src/fuzz`, `xtask/fuzz.toml`,
//!   the classify script), `Cargo.lock` and the toolchain: every target, for a short run.
//! * A change in a crate the harness depends on that no target names: every target, short.
//! * A `seeds/<target>` or `regressions/<target>` change: that target.
//! * Otherwise the targets whose maps hold the most changed lines first, then the ones that name a
//!   changed crate, then the ones that reach the most changed lines; ties rotate with the seed;
//!   at most [`MAX_TARGETS`], the rest wait for the nightly and are named in the summary.

use super::reach::{Change, Files, Maps, parse_change, parse_diff, rotation};
use super::workspace;
use anyhow::{Context, Result, bail};
use clap::Args;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

// --- The budget ------------------------------------------------------------------------------

/// Targets a change fuzzes at most, and the runners they spread over: one target a runner, so a
/// targeted run is a build and minutes of fuzzing on each (the build is cached by the crates it
/// instruments, ci.yml's `fuzz-pr`).
pub const MAX_TARGETS: usize = 8;
/// The runners a selection spreads over.
pub const SHARDS: usize = 8;
/// One target's run: cores. At most 8 runners x 2 cores x 2 minutes of fuzzing (three made a
/// shard 10-13 minutes with the build, #2978; the bar is 12 at the 90th percentile).
pub const CORES: u32 = 2;
/// One target's run: minutes.
pub const MINUTES: f64 = 2.0;
const SECONDS: u64 = 120;
/// The harness changed: every target (about 50), 30 seconds each, over the same 8 runners. This
/// tier is not held to the targeted run's time.
pub const FULL_MINUTES: f64 = 0.5;
const FULL_SECONDS: u64 = 30;
/// Minutes a shard's job may take besides its fuzzing: a cold build and the triage. A hang past
/// it is a failure.
const OVERHEAD_MINUTES: u64 = 25;

/// Paths that change what every target runs on. A pattern ending in `/*` is a directory prefix;
/// any other is the path itself.
const HARNESS: &[&str] = &[
    "crates/opentide-fuzz/src/*",
    "crates/opentide-fuzz/Cargo.toml",
    "crates/opentide-fuzz-engine/*",
    "xtask/src/fuzz/*",
    "xtask/fuzz.toml",
    "scripts/ci/pr_fuzz.py",
    "scripts/ci/nightly_fuzz.py",
    "Cargo.lock",
    "Cargo.toml",
    "rust-toolchain.toml",
];

/// Other data the engines compile in: the crate that reads it, for a path under the prefix.
const DATA: &[(&str, &str)] = &[("highlights/", "opentide-highlight")];

/// Files inside a crate that are not part of what it ships: documentation and the crate's own
/// tests, benches and examples.
fn not_shipped(path: &str) -> bool {
    Path::new(path).extension().is_some_and(|e| e == "md")
        || ["/tests/", "/benches/", "/examples/"]
            .iter()
            .any(|part| path.contains(part))
}

/// Crates that hand their input to many engines (analysis), or run many crates' code (the command
/// line, the connectors): a target that names one reaches it, not everything below it, unless the
/// target is `deep` (the command line's own targets).
const DISPATCHERS: &[&str] = &["opentide-analysis", "opentide-cli", "opentide-connectors"];
/// Workspace crates that are never the code under test.
const TOOLING: &[&str] = &[
    "opentide-fuzz",
    "opentide-fuzz-engine",
    "xtask",
    "xtask-verus",
];
/// The folders of a target's saved inputs under `crates/opentide-fuzz`.
const SAVED: &[&str] = &["seeds", "regressions"];

/// The crates that read a data file.
#[derive(Debug, PartialEq, Eq)]
pub enum Readers {
    /// The file is no data this table covers (the crate owning the path is the owner).
    NotData,
    /// A catalog directory no crate is known to read.
    Unknown,
    /// The crates that compile the file in.
    Crates(Vec<&'static str>),
}

/// The crates that read a data file under `data/catalogs/` or `highlights/`.
#[must_use]
pub fn data_readers(path: &str) -> Readers {
    let parts: Vec<&str> = path.split('/').collect();
    if parts.starts_with(&["data", "catalogs"]) {
        // A file straight under `data/catalogs/` has no directory to look up.
        let Some(dir) = parts.get(2).filter(|_| parts.len() > 3) else {
            return Readers::Unknown;
        };
        return match *dir {
            lang if LANGUAGE_CRATES.iter().any(|(name, _)| *name == lang) => {
                let krate = LANGUAGE_CRATES
                    .iter()
                    .find(|(name, _)| *name == lang)
                    .map_or("", |(_, krate)| *krate);
                Readers::Crates(vec![krate, "opentide-highlight"])
            }
            "ecs" => Readers::Crates(vec!["opentide-ecs"]),
            "ocsf" => Readers::Crates(vec!["opentide-ocsf"]),
            "carbon_black" | "graylog" => Readers::Crates(vec!["opentide-lucene"]),
            "bitdefender" => Readers::Crates(vec!["opentide-analysis", "opentide-schema"]),
            "tide" => Readers::Crates(vec![
                "opentide-analysis",
                "opentide-highlight",
                "opentide-schema",
            ]),
            "tz" => Readers::Crates(vec!["opentide-schema"]),
            // Sysdig's field catalogue: the Falco engine's build script reads it with Falco's.
            "sysdig" => Readers::Crates(vec!["opentide-falco"]),
            _ => Readers::Unknown,
        };
    }
    for (prefix, reader) in DATA {
        if path.starts_with(prefix) {
            return Readers::Crates(vec![reader]);
        }
    }
    Readers::NotData
}

/// The crates that read each directory of `data/catalogs/` (through `opentide_dataset::text!` in
/// their `src/` and their build scripts). A language catalog is read by the language's crate (this
/// table) and `opentide-highlight`, whose `function_names` reads every `<lang>/functions.toml`.
/// A directory `data_readers` does not name is read by a crate it does not know: every target runs.
const LANGUAGE_CRATES: &[(&str, &str)] = &[
    ("cql", "opentide-cql"),
    ("datadog", "opentide-datadog"),
    ("eql", "opentide-eql"),
    ("esql", "opentide-esql"),
    ("exabeam", "opentide-exabeam"),
    ("falco", "opentide-falco"),
    ("kql", "opentide-kql"),
    ("s1ql", "opentide-s1ql"),
    ("sigma", "opentide-sigma"),
    ("spl", "opentide-spl"),
    ("yara", "opentide-yara"),
    ("yaral", "opentide-yaral"),
];

// --- Reading the repository ------------------------------------------------------------------

/// One target of `xtask/fuzz.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Target {
    /// The target's name.
    pub name: String,
    /// The crates it names (`None`: it names none, and any fuzzed crate selects it).
    pub crates: Option<Vec<String>>,
    /// It follows every dependency, dispatchers included.
    pub deep: bool,
}

#[derive(Deserialize)]
struct ConfigFile {
    target: BTreeMap<String, TargetEntry>,
}

#[derive(Deserialize)]
struct TargetEntry {
    crates: Option<Vec<String>>,
    #[serde(default)]
    deep: bool,
}

/// Each target of `xtask/fuzz.toml`, by name.
///
/// # Errors
/// When the text is not the config's TOML.
pub fn read_targets(text: &str) -> Result<BTreeMap<String, Target>> {
    let file: ConfigFile = toml::from_str(text).context("parse xtask/fuzz.toml")?;
    Ok(file
        .target
        .into_iter()
        .map(|(name, entry)| {
            let target = Target {
                name: name.clone(),
                crates: entry.crates,
                deep: entry.deep,
            };
            (name, target)
        })
        .collect())
}

/// The workspace: each member's directory (relative to the repository) and its dependencies on
/// other members.
#[derive(Debug, Default)]
pub struct Graph {
    dirs: BTreeMap<String, String>,
    deps: BTreeMap<String, BTreeSet<String>>,
}

impl Graph {
    /// The graph of `cargo metadata --no-deps`: every kind of dependency counts (normal, dev,
    /// build), by path, between members.
    ///
    /// # Errors
    /// When the metadata has no workspace root.
    pub fn from_metadata(metadata: &Value) -> Result<Self> {
        let root = metadata
            .get("workspace_root")
            .and_then(Value::as_str)
            .context("cargo metadata names no workspace_root")?;
        // Windows' cargo metadata spells paths with `\`: the table is in `/`.
        let prefix = format!("{}/", root.replace('\\', "/").trim_end_matches('/'));
        let members: BTreeSet<&str> = metadata
            .get("workspace_members")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .collect();
        let packages: Vec<&Value> = metadata
            .get("packages")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter(|p| {
                p.get("id")
                    .and_then(Value::as_str)
                    .is_some_and(|id| members.contains(id))
            })
            .collect();
        let name_of = |p: &Value| p.get("name").and_then(Value::as_str).map(str::to_string);
        let names: BTreeSet<String> = packages.iter().filter_map(|p| name_of(p)).collect();
        let mut graph = Self::default();
        for package in &packages {
            let Some(name) = name_of(package) else {
                continue;
            };
            let manifest = package
                .get("manifest_path")
                .and_then(Value::as_str)
                .unwrap_or_default()
                .replace('\\', "/");
            let manifest = manifest.as_str();
            let dir = manifest
                .strip_prefix(&prefix)
                .unwrap_or(manifest)
                .rsplit_once('/')
                .map_or("", |(dir, _)| dir);
            graph.dirs.insert(name.clone(), dir.to_string());
            let own = graph.deps.entry(name.clone()).or_default();
            for dep in package
                .get("dependencies")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
            {
                let dep_name = dep.get("name").and_then(Value::as_str).unwrap_or_default();
                if dep.get("path").is_some_and(|p| !p.is_null())
                    && names.contains(dep_name)
                    && dep_name != name
                {
                    own.insert(dep_name.to_string());
                }
            }
        }
        Ok(graph)
    }

    /// The workspace member whose directory holds `path` (the deepest one).
    #[must_use]
    pub fn owning_crate(&self, path: &str) -> Option<&str> {
        self.dirs
            .iter()
            .filter(|(_, dir)| !dir.is_empty() && path.starts_with(&format!("{dir}/")))
            .max_by_key(|(_, dir)| dir.len())
            .map(|(name, _)| name.as_str())
    }

    /// The roots and what they depend on; a dispatcher's dependencies only when asked.
    #[must_use]
    pub fn closure<'a>(
        &self,
        roots: impl IntoIterator<Item = &'a str>,
        follow_dispatchers: bool,
    ) -> BTreeSet<String> {
        let mut seen = BTreeSet::new();
        let mut stack: Vec<String> = roots
            .into_iter()
            .filter(|c| self.deps.contains_key(*c))
            .map(str::to_string)
            .collect();
        while let Some(krate) = stack.pop() {
            if !seen.insert(krate.clone()) {
                continue;
            }
            if DISPATCHERS.contains(&krate.as_str()) && !follow_dispatchers {
                continue;
            }
            stack.extend(self.deps.get(&krate).into_iter().flatten().cloned());
        }
        seen
    }

    /// The workspace crates a target exercises (`None`: it names no crate).
    #[must_use]
    pub fn reach(&self, target: &Target) -> Option<BTreeSet<String>> {
        let crates = target.crates.as_ref()?;
        Some(self.closure(crates.iter().map(String::as_str), target.deep))
    }
}

// --- The selection ---------------------------------------------------------------------------

/// How much a selection runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Mode {
    /// Nothing: the change touches no fuzzed code.
    None,
    /// The targets that reach the change.
    Targets,
    /// Every target, briefly: the harness, or code no target names.
    All,
}

/// What a change fuzzes.
#[derive(Debug, PartialEq, Eq)]
pub struct Selection {
    /// How much runs.
    pub mode: Mode,
    /// Why, one line a path.
    pub reasons: Vec<String>,
    /// The fuzzed crates the change touches.
    pub crates: Vec<String>,
    /// The targets that run, the most reaching first.
    pub targets: Vec<String>,
    /// The targets that reach the change and wait for the nightly.
    pub waiting: Vec<String>,
    /// The changed crates the selected targets reach, comma separated (the summary names them; the
    /// build instruments every crate, so the compiler cache serves it, #2978).
    pub instrument: String,
    /// Per selected target, the changed lines it reaches.
    pub lines: BTreeMap<String, u64>,
    /// Per selected target, the changed lines its reach map touches (none: it has no map, or the
    /// change touches no line the map holds).
    pub map_hits: BTreeMap<String, u64>,
    /// How many targets had a reach map to select from.
    pub maps: usize,
}

impl Selection {
    fn none() -> Self {
        Self {
            mode: Mode::None,
            reasons: Vec::new(),
            crates: Vec::new(),
            targets: Vec::new(),
            waiting: Vec::new(),
            instrument: String::new(),
            lines: BTreeMap::new(),
            map_hits: BTreeMap::new(),
            maps: 0,
        }
    }

    /// Minutes each target runs.
    #[must_use]
    pub fn minutes(&self) -> f64 {
        if self.mode == Mode::All {
            FULL_MINUTES
        } else {
            MINUTES
        }
    }

    /// Whole seconds each target runs.
    fn seconds(&self) -> u64 {
        if self.mode == Mode::All {
            FULL_SECONDS
        } else {
            SECONDS
        }
    }

    fn as_json(&self) -> Value {
        json!({
            "mode": self.mode,
            "reasons": self.reasons,
            "changed_crates": self.crates,
            "targets": self.targets,
            "waiting_for_the_nightly": self.waiting,
            "instrument": self.instrument,
            "lines_reached": self.lines,
            "reach_maps": { "targets": self.maps, "lines_hit": self.map_hits },
            "budget": {
                "cores": CORES,
                "minutes_per_target": self.minutes(),
                "max_targets": MAX_TARGETS,
                "runners": SHARDS,
            },
        })
    }
}

/// The target a `seeds/<target>/...` or `regressions/<target>/...` file belongs to.
#[must_use]
pub fn saved_target(path: &str) -> Option<&str> {
    let parts: Vec<&str> = path.split('/').collect();
    (parts.len() >= 5 && parts[..2] == ["crates", "opentide-fuzz"] && SAVED.contains(&parts[2]))
        .then(|| parts[3])
}

fn is_harness(path: &str) -> bool {
    HARNESS
        .iter()
        .any(|pattern| match pattern.strip_suffix("/*") {
            Some(dir) => path
                .strip_prefix(dir)
                .is_some_and(|rest| rest.starts_with('/')),
            None => path == *pattern,
        })
}

/// The changed lines of each kind, by crate, and the lines each target's map is hit by.
#[derive(Default)]
struct Touched {
    /// Lines in files no map was hit by: every target that reaches the crate counts them.
    open: BTreeMap<String, u64>,
    /// Lines in files a map was hit by: only the targets with no map count them by crate (the
    /// targets with a map are selected by the lines their maps hold).
    mapped: BTreeMap<String, u64>,
    /// Per target with a map, the changed lines it holds.
    hits: BTreeMap<String, u64>,
}

impl Touched {
    /// Every crate a change touches.
    fn crates(&self) -> BTreeSet<&str> {
        self.open
            .keys()
            .chain(self.mapped.keys())
            .map(String::as_str)
            .collect()
    }

    /// The lines of a target's reach that count for it: those no map claimed, and, for a target
    /// with no map, those a map claimed for another target.
    fn counted(&self, has_map: bool, mut keep: impl FnMut(&str) -> bool) -> u64 {
        let open: u64 = self
            .open
            .iter()
            .filter(|(c, _)| keep(c))
            .map(|(_, n)| n)
            .sum();
        if has_map {
            return open;
        }
        open + self
            .mapped
            .iter()
            .filter(|(c, _)| keep(c))
            .map(|(_, n)| n)
            .sum::<u64>()
    }
}

/// The targets the changed lines reach, best first, with the lines each reaches.
///
/// The targets whose maps hold a changed line come first (the most lines first), then the ones
/// that name a changed crate themselves, then the ones that reach the most changed lines, then
/// by `seed`'s rotation (so a low crate's change does not always run the same targets), then by
/// name. `saved` is the lines of each target's own saved inputs.
fn rank<'a>(
    targets: &'a BTreeMap<String, Target>,
    reaches: &BTreeMap<&'a str, Option<BTreeSet<String>>>,
    touched: &Touched,
    saved: BTreeMap<&'a str, u64>,
    maps: &Maps,
    seed: &str,
) -> (Vec<&'a str>, BTreeMap<&'a str, u64>) {
    let mut scored: BTreeMap<&str, u64> = saved;
    let mut direct: BTreeMap<&str, u64> = BTreeMap::new();
    for (name, reach) in reaches {
        let has_map = maps.get(name).is_some();
        let hit = touched.counted(has_map, |c| reach.as_ref().is_none_or(|r| r.contains(c)))
            + touched.hits.get(*name).copied().unwrap_or(0);
        if hit > 0 {
            *scored.entry(name).or_default() += hit;
        }
        let named_here = targets[*name].crates.as_deref().unwrap_or_default();
        direct.insert(
            name,
            touched.counted(has_map, |c| named_here.iter().any(|n| n == c)),
        );
    }
    let mut ordered: Vec<&str> = scored.keys().copied().collect();
    ordered.sort_by_cached_key(|n| {
        (
            std::cmp::Reverse(touched.hits.get(*n).copied().unwrap_or(0)),
            std::cmp::Reverse(direct.get(n).copied().unwrap_or(0)),
            std::cmp::Reverse(scored[n]),
            rotation(seed, n),
            *n,
        )
    });
    (ordered, scored)
}

/// The crates a target with a map reaches: the owners of the files its map holds.
fn map_reach(graph: &Graph, files: &Files) -> BTreeSet<String> {
    files
        .keys()
        .filter_map(|path| graph.owning_crate(path))
        .map(str::to_string)
        .collect()
}

/// The changed lines each target's map holds in this file.
fn map_hits_in(
    change: &Change,
    maps: &Maps,
    targets: &BTreeMap<String, Target>,
) -> BTreeMap<String, u64> {
    maps.targets()
        .filter(|name| targets.contains_key(*name))
        .filter_map(|name| {
            let ranges = maps.get(name)?.get(&change.path)?;
            let hit = change.reached(ranges);
            (hit > 0).then(|| (name.to_string(), hit))
        })
        .collect()
}

/// Where each changed file counts, before targets are chosen.
#[derive(Default)]
struct Sorted<'a> {
    /// The harness or an unknown catalog changed: every target runs.
    everything: bool,
    /// The lines of each target's own saved inputs.
    saved: BTreeMap<&'a str, u64>,
    /// The fuzzed crates the change touches, and what the maps hold of it.
    touched: Touched,
}

/// Sorts each changed file: the harness, a saved input, code under test (counted by crate, and
/// by the maps that hold its lines) or nothing a target runs. Says why, a line for each file.
fn sort_changes<'a>(
    changed: &[Change],
    targets: &'a BTreeMap<String, Target>,
    graph: &Graph,
    maps: &Maps,
    fuzzed: &BTreeSet<String>,
    reasons: &mut Vec<String>,
) -> Sorted<'a> {
    let mut sorted = Sorted::default();
    for change in changed {
        let (path, count) = (&change.path, change.lines);
        if is_harness(path) {
            sorted.everything = true;
            reasons.push(format!("{path}: the harness or the toolchain"));
            continue;
        }
        if let Some(owner) = saved_target(path) {
            if let Some((name, _)) = targets.get_key_value(owner) {
                *sorted.saved.entry(name.as_str()).or_default() += count;
                reasons.push(format!("{path}: a saved input of {owner}"));
            }
            continue;
        }
        if not_shipped(path) {
            continue; // docs, tests, benches, examples
        }
        let owners: Vec<String> = match data_readers(path) {
            Readers::Unknown => {
                sorted.everything = true;
                reasons.push(format!("{path}: a catalog no crate is known to read"));
                continue;
            }
            Readers::Crates(readers) => readers.into_iter().map(str::to_string).collect(),
            Readers::NotData => graph
                .owning_crate(path)
                .map(str::to_string)
                .into_iter()
                .collect(),
        };
        let hits = map_hits_in(change, maps, targets);
        for krate in owners {
            if !fuzzed.contains(&krate) {
                continue; // not code under test
            }
            if hits.is_empty() {
                reasons.push(format!("{path}: {krate}"));
                *sorted.touched.open.entry(krate).or_default() += count;
            } else {
                reasons.push(format!(
                    "{path}: {krate}, in the map of {}",
                    hits.keys().cloned().collect::<Vec<_>>().join(", ")
                ));
                *sorted.touched.mapped.entry(krate).or_default() += count;
            }
        }
        for (target, hit) in hits {
            *sorted.touched.hits.entry(target).or_default() += hit;
        }
    }
    sorted
}

/// What a change fuzzes.
///
/// A target is selected when its reach map (`maps`, the nightly's `reach-by-target/`) holds a
/// changed line. The crate lists of `xtask/fuzz.toml` are the fallback: for a file no map is hit
/// by (a new file, a line nothing reaches, data no map covers) every target that reaches its
/// crate counts it, and a target with no map is always selected that way. A target with a map
/// reaches the crates its map's files belong to, wherever the dispatcher rule would stop.
/// `seed` rotates the order of targets that tie.
#[must_use]
pub fn select(
    changed: &[Change],
    targets: &BTreeMap<String, Target>,
    graph: &Graph,
    maps: &Maps,
    seed: &str,
) -> Selection {
    let reaches: BTreeMap<&str, Option<BTreeSet<String>>> = targets
        .iter()
        .map(|(name, target)| {
            let reach = match maps.get(name) {
                Some(files) => Some(map_reach(graph, files)),
                None => graph.reach(target),
            };
            (name.as_str(), reach)
        })
        .collect();
    let named: BTreeSet<&str> = reaches
        .values()
        .flatten()
        .flatten()
        .map(String::as_str)
        .collect();
    let fuzzed: BTreeSet<String> = graph
        .closure(["opentide-fuzz"], true)
        .into_iter()
        .filter(|c| !TOOLING.contains(&c.as_str()))
        .collect();

    let mut out = Selection::none();
    let Sorted {
        everything,
        saved,
        touched,
    } = sort_changes(changed, targets, graph, maps, &fuzzed, &mut out.reasons);
    out.crates = touched.crates().into_iter().map(str::to_string).collect();
    out.maps = maps.targets().filter(|t| targets.contains_key(*t)).count();
    let unnamed: Vec<&str> = touched
        .crates()
        .into_iter()
        .filter(|c| !named.contains(c))
        .collect();
    if everything || !unnamed.is_empty() {
        out.reasons
            .extend(unnamed.iter().map(|c| format!("{c}: no target names it")));
        out.mode = Mode::All;
        out.targets = targets.keys().cloned().collect();
        return out;
    }

    let (ordered, scored) = rank(targets, &reaches, &touched, saved, maps, seed);
    out.targets = ordered
        .iter()
        .take(MAX_TARGETS)
        .map(ToString::to_string)
        .collect();
    out.waiting = ordered
        .iter()
        .skip(MAX_TARGETS)
        .map(ToString::to_string)
        .collect();
    out.lines = out
        .targets
        .iter()
        .map(|n| (n.clone(), scored[n.as_str()]))
        .collect();
    out.map_hits = out
        .targets
        .iter()
        .filter_map(|n| Some((n.clone(), *touched.hits.get(n)?)))
        .collect();
    if !out.targets.is_empty() {
        out.mode = Mode::Targets;
        let crates = touched.crates();
        let mut instrument: BTreeSet<&str> = BTreeSet::new();
        for name in &out.targets {
            match &reaches[name.as_str()] {
                None => instrument.extend(&crates),
                Some(reach) => instrument.extend(crates.iter().filter(|c| reach.contains(**c))),
            }
        }
        out.instrument = instrument.into_iter().collect::<Vec<_>>().join(",");
    }
    out
}

// --- The plan the shards run -----------------------------------------------------------------

/// One runner's share, in the nightly's shard format (`nightly_fuzz.py shard` reads it).
#[derive(Debug, PartialEq, Serialize)]
pub struct Shard {
    /// The runner's name (`1`..).
    pub name: String,
    /// The targets it fuzzes.
    pub targets: Vec<String>,
    /// Cores for each target.
    pub cores: u32,
    /// Minutes for each target.
    pub minutes: f64,
    /// Always null: a targeted run is never cut short.
    pub plateau_minutes: Option<f64>,
    /// The job's time box, in minutes.
    pub timeout: u64,
    /// The class `nightly_fuzz.py shard` files each target's figures under: it reads the key, and
    /// without it every shard died after its first target (#2978).
    pub class: String,
    /// The class's minutes, in the figures.
    pub class_minutes: f64,
    /// A floor of inputs for a target: none (the nightly's floors are for its own classes).
    pub floors: BTreeMap<String, u64>,
    /// Whether to minimise the corpus after a run: never, a pull request keeps none (`cmin` took
    /// 140-280 s after a short run, #2978).
    pub cmin: bool,
}

/// The nightly's shards: targets dealt over the runners, the most reaching first.
#[must_use]
pub fn shards_for(selection: &Selection) -> Vec<Shard> {
    let count = SHARDS.min(selection.targets.len());
    (0..count)
        .map(|index| {
            let mine: Vec<String> = selection
                .targets
                .iter()
                .skip(index)
                .step_by(count)
                .cloned()
                .collect();
            // The fuzzing, plus a cold build and the triage.
            let timeout = mine.len() as u64 * selection.seconds() / 60 + OVERHEAD_MINUTES;
            Shard {
                name: (index + 1).to_string(),
                targets: mine,
                cores: CORES,
                minutes: selection.minutes(),
                plateau_minutes: None,
                timeout,
                class: "pr".to_string(),
                class_minutes: selection.minutes(),
                floors: BTreeMap::new(),
                cmin: false,
            }
        })
        .collect()
}

/// The step summary: what runs, and what waits.
#[must_use]
pub fn summary(selection: &Selection) -> String {
    if selection.mode == Mode::None {
        return "### PR fuzzing\n\nThe change touches no fuzzed code: nothing to run.\n".into();
    }
    let mode = match selection.mode {
        Mode::All => "all",
        _ => "targets",
    };
    let mut text = format!(
        "### PR fuzzing\n\nMode: **{mode}**: {} target(s), {CORES} cores x {} min each on up to \
         {SHARDS} runners.\n\nChanged crates the targets reach: `{}`; the engine is built with every crate \
         instrumented, as the nightly's is, so the compiler cache serves it.\n\n",
        selection.targets.len(),
        selection.minutes(),
        if selection.instrument.is_empty() {
            "none"
        } else {
            &selection.instrument
        },
    );
    for target in &selection.targets {
        text.push_str(&format!("- `{target}`\n"));
    }
    if !selection.waiting.is_empty() {
        let waiting: Vec<String> = selection.waiting.iter().map(|t| format!("`{t}`")).collect();
        text.push_str(&format!(
            "\nLeft for the nightly (more than {MAX_TARGETS} targets reach the change): {}\n",
            waiting.join(", ")
        ));
    }
    text
}

/// The files of `base...head` with the lines changed, in the base's numbering. When git cannot
/// tell, the answer is `Cargo.lock` alone: every target runs, briefly (fail open).
fn changed_lines(root: &Path, base: &str, head: &str) -> Vec<Change> {
    let output = Command::new("git")
        .args(["diff", "--no-renames", "-U0"])
        .arg(format!("{base}...{head}"))
        .current_dir(root)
        .stderr(Stdio::null())
        .output();
    match output {
        Ok(done) if done.status.success() => parse_diff(&String::from_utf8_lossy(&done.stdout)),
        _ => vec![Change::new("Cargo.lock", 1)],
    }
}

fn cargo_metadata(root: &Path) -> Result<Value> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let output = Command::new(cargo)
        .args(["metadata", "--no-deps", "--format-version", "1", "--locked"])
        .current_dir(root)
        .stderr(Stdio::inherit())
        .output()
        .context("run cargo metadata")?;
    if !output.status.success() {
        bail!("cargo metadata failed ({})", output.status);
    }
    serde_json::from_slice(&output.stdout).context("parse the cargo metadata")
}

// --- The command -----------------------------------------------------------------------------

/// `cargo xtask fuzz select`'s arguments.
#[derive(Debug, Args)]
pub struct SelectArgs {
    /// The revision to diff against: the change is `base...head`
    #[arg(long, default_value = "", required_unless_present = "paths")]
    pub base: String,
    /// The change's tip
    #[arg(long, default_value = "HEAD")]
    pub head: String,
    /// Changed paths (`path` or `path:lines`) in place of a diff
    #[arg(long, num_args = 0..)]
    pub paths: Option<Vec<String>>,
    /// The config (default: `xtask/fuzz.toml`)
    #[arg(long, value_name = "FILE")]
    pub config: Option<PathBuf>,
    /// `cargo metadata --no-deps` JSON (default: run it)
    #[arg(long, value_name = "FILE")]
    pub metadata: Option<PathBuf>,
    /// The nightly's `fuzz-reach` folder (`reach-by-target/<target>.json`): a target is selected
    /// when its map holds a changed line (default: the crate lists of the config alone)
    #[arg(long, value_name = "DIR")]
    pub reach: Option<PathBuf>,
    /// What rotates the order of targets that tie (default: `--head`)
    #[arg(long, value_name = "TEXT")]
    pub seed: Option<String>,
    /// Print the selection, write and set nothing
    #[arg(long)]
    pub dry_run: bool,
    /// Write `shards.json` and `selection.json` here
    #[arg(long, value_name = "DIR")]
    pub out: Option<PathBuf>,
}

/// The step outputs `fuzz-pr` reads: whether anything runs, and the job matrix. No instrument
/// list: the PR tier builds every crate instrumented, so the compiler cache serves it (#2978).
///
/// # Errors
/// When the matrix cannot be serialised.
pub fn outputs(shards: &[Shard]) -> Result<Vec<(&'static str, String)>> {
    let include: Vec<Value> = shards
        .iter()
        .map(|s| json!({ "shard": s.name, "timeout": s.timeout }))
        .collect();
    Ok(vec![
        (
            "any",
            if shards.is_empty() { "false" } else { "true" }.to_string(),
        ),
        (
            "shards",
            serde_json::to_string(&json!({ "include": include }))?,
        ),
    ])
}

/// Runs `fuzz select`: the exit code. The step's outputs and summary go to the files
/// `GITHUB_OUTPUT` and `GITHUB_STEP_SUMMARY` name, when set.
///
/// # Errors
/// When the config, the metadata or the output cannot be read or written.
pub fn run(args: &SelectArgs) -> Result<u8> {
    let github_output = std::env::var_os("GITHUB_OUTPUT");
    let github_summary = std::env::var_os("GITHUB_STEP_SUMMARY");
    run_in(
        args,
        github_output.as_deref().map(Path::new),
        github_summary.as_deref().map(Path::new),
    )
}

/// Runs `fuzz select` with the step's output and summary files given, not read from the
/// environment: a test that runs it inside a CI step (the gate's, a mutants shard's) must not
/// append to that step's files, where a stray line fails the step (#2584).
///
/// # Errors
/// When the config, the metadata or the output cannot be read or written.
pub fn run_in(
    args: &SelectArgs,
    github_output: Option<&Path>,
    github_summary: Option<&Path>,
) -> Result<u8> {
    let root = workspace()?.root;
    let config = args
        .config
        .clone()
        .unwrap_or_else(|| root.join("xtask").join("fuzz.toml"));
    let targets = read_targets(
        &std::fs::read_to_string(&config).with_context(|| format!("read {}", config.display()))?,
    )?;
    let metadata = match &args.metadata {
        Some(path) => serde_json::from_slice(
            &std::fs::read(path).with_context(|| format!("read {}", path.display()))?,
        )
        .with_context(|| format!("parse {}", path.display()))?,
        None => cargo_metadata(&root)?,
    };
    let changed = match &args.paths {
        Some(paths) => paths.iter().map(|p| parse_change(p)).collect(),
        None => changed_lines(&root, &args.base, &args.head),
    };
    let maps = match &args.reach {
        Some(dir) => Maps::read_dir(dir).unwrap_or_else(|error| {
            // Maps that cannot be read select nothing: the crate lists do, as with no maps.
            eprintln!("::warning::the reach maps are unusable, the crate lists select: {error:#}");
            Maps::default()
        }),
        None => Maps::default(),
    };
    let seed = args.seed.as_deref().unwrap_or(&args.head);
    let selection = select(
        &changed,
        &targets,
        &Graph::from_metadata(&metadata)?,
        &maps,
        seed,
    );
    let shards = shards_for(&selection);
    let mut result = selection.as_json();
    result["shards"] = serde_json::to_value(&shards)?;
    println!("{}", serde_json::to_string_pretty(&result)?);
    if args.dry_run {
        return Ok(0);
    }
    if let Some(out) = &args.out {
        std::fs::create_dir_all(out).with_context(|| format!("create {}", out.display()))?;
        std::fs::write(out.join("shards.json"), serde_json::to_string(&shards)?)?;
        std::fs::write(
            out.join("selection.json"),
            serde_json::to_string_pretty(&result)?,
        )?;
    }
    let values = outputs(&shards)?;
    let mut stdout = std::io::stdout();
    write_outputs(github_output, &values, &mut stdout)?;
    summarise(github_summary, &summary(&selection), &mut stdout)?;
    Ok(0)
}

/// Appends `text` to the file at `path`, creating it.
fn append_to(path: &Path, text: &str) -> Result<()> {
    let mut file = std::fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(path)
        .with_context(|| format!("open {}", path.display()))?;
    file.write_all(text.as_bytes())?;
    Ok(())
}

/// The step's outputs as `key=value` lines: appended to the file `GITHUB_OUTPUT` names (`path`),
/// or written to `stdout` outside CI.
fn write_outputs(
    path: Option<&Path>,
    values: &[(&str, String)],
    stdout: &mut impl Write,
) -> Result<()> {
    let mut text = String::new();
    for (key, value) in values {
        text.push_str(&format!("{key}={value}\n"));
    }
    match path {
        Some(path) => append_to(path, &text),
        None => Ok(stdout.write_all(text.as_bytes())?),
    }
}

/// The step summary: written to `stdout`, and appended to the file `GITHUB_STEP_SUMMARY` names
/// (`path`) when set.
fn summarise(path: Option<&Path>, text: &str, stdout: &mut impl Write) -> Result<()> {
    stdout.write_all(text.as_bytes())?;
    if let Some(path) = path {
        append_to(path, text)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::reach::Hunk;
    use super::*;

    /// name -> (directory, dependencies)
    const WORKSPACE: &[(&str, &str, &[&str])] = &[
        ("opentide-core", "crates/opentide-core", &[]),
        ("opentide-parse", "crates/opentide-parse", &[]),
        (
            "opentide-highlight",
            "crates/opentide-highlight",
            &["opentide-core"],
        ),
        (
            "opentide-kql",
            "crates/opentide-kql",
            &["opentide-core", "opentide-parse"],
        ),
        (
            "opentide-spl",
            "crates/opentide-spl",
            &["opentide-core", "opentide-parse"],
        ),
        (
            "opentide-analysis",
            "crates/opentide-analysis",
            &[
                "opentide-core",
                "opentide-kql",
                "opentide-spl",
                "opentide-highlight",
            ],
        ),
        (
            "opentide-cli",
            "crates/opentide-cli",
            &["opentide-analysis"],
        ),
        (
            "opentide-wasm",
            "crates/opentide-wasm",
            &["opentide-analysis"],
        ),
        (
            "opentide-fuzz",
            "crates/opentide-fuzz",
            &[
                "opentide-cli",
                "opentide-analysis",
                "opentide-kql",
                "opentide-spl",
                "opentide-core",
            ],
        ),
        (
            "opentide-fuzz-engine",
            "crates/opentide-fuzz-engine",
            &["opentide-fuzz"],
        ),
        ("xtask", "xtask", &["opentide-fuzz"]),
    ];

    const FUZZ_TOML: &str = r#"
[class.deep]
cores = 4
minutes = 30
[target]
kql = { class = "deep", crates = ["opentide-kql", "opentide-analysis"] }
spl = { class = "deep", crates = ["opentide-spl", "opentide-analysis"] }
core = { class = "deep", crates = ["opentide-core"] }
jsonc = { class = "deep", crates = ["opentide-cli", "opentide-core"] }
cli = { class = "deep", crates = ["opentide-cli"], deep = true }
"#;

    fn id(name: &str) -> String {
        format!("path+file:///repo#{name}@0.1.0")
    }

    fn metadata() -> Value {
        let packages: Vec<Value> = WORKSPACE
            .iter()
            .map(|(name, dir, deps)| {
                json!({
                    "id": id(name),
                    "name": name,
                    "manifest_path": format!("/repo/{dir}/Cargo.toml"),
                    "dependencies": deps
                        .iter()
                        .map(|d| json!({"name": d, "kind": null, "path": format!("/repo/{d}")}))
                        .collect::<Vec<_>>(),
                })
            })
            .collect();
        json!({
            "workspace_root": "/repo",
            "workspace_members": WORKSPACE.iter().map(|(n, ..)| id(n)).collect::<Vec<_>>(),
            "packages": packages,
        })
    }

    fn graph() -> Graph {
        Graph::from_metadata(&metadata()).unwrap()
    }

    #[test]
    fn windows_metadata_with_backslashes_gives_the_same_directories() {
        // `cargo metadata` on Windows: `D:\repo` and `D:\repo\crates\...\Cargo.toml`.
        let mut meta = metadata();
        meta["workspace_root"] = json!("D:\\repo");
        for package in meta["packages"].as_array_mut().unwrap() {
            let dir = package["manifest_path"]
                .as_str()
                .unwrap()
                .strip_prefix("/repo/")
                .unwrap()
                .replace('/', "\\");
            package["manifest_path"] = json!(format!("D:\\repo\\{dir}"));
        }
        let windows = Graph::from_metadata(&meta).unwrap();
        assert_eq!(windows.dirs, graph().dirs);
    }

    fn config() -> BTreeMap<String, Target> {
        read_targets(FUZZ_TOML).unwrap()
    }

    fn plain(
        changed: &[(&str, u64)],
        targets: &BTreeMap<String, Target>,
        graph: &Graph,
    ) -> Selection {
        let changed: Vec<Change> = changed.iter().map(|(p, n)| Change::new(p, *n)).collect();
        select(&changed, targets, graph, &Maps::default(), "")
    }

    fn pick(paths: &[&str]) -> Selection {
        let changed: Vec<Change> = paths.iter().map(|p| parse_change(p)).collect();
        select(&changed, &config(), &graph(), &Maps::default(), "")
    }

    fn strings(items: &[&str]) -> Vec<String> {
        items.iter().map(ToString::to_string).collect()
    }

    // --- What is selected ---

    #[test]
    fn a_changed_crate_selects_the_targets_that_name_it_first() {
        let out = pick(&["crates/opentide-kql/src/schema/new_tree.rs:40"]);
        assert_eq!(out.mode, Mode::Targets);
        assert_eq!(out.crates, strings(&["opentide-kql"]));
        // `kql` names the crate; `cli` reaches it by following everything (`deep`); `core` and
        // `jsonc` do not reach it: `jsonc`'s command line is a dispatcher, not followed.
        assert_eq!(out.targets, strings(&["kql", "cli"]));
        assert_eq!(out.instrument, "opentide-kql");
        assert!(out.waiting.is_empty());
        assert_eq!(
            out.lines,
            BTreeMap::from([("cli".into(), 40), ("kql".into(), 40)])
        );
    }

    #[test]
    fn a_grammar_file_counts_as_the_crate_that_holds_it() {
        let out = pick(&["crates/opentide-kql/kql.ungram:12"]);
        assert_eq!(out.crates, strings(&["opentide-kql"]));
        assert_eq!(out.targets[0], "kql");
        assert_eq!(out.instrument, "opentide-kql");
    }

    #[test]
    fn a_lower_crate_reaches_what_depends_on_it_but_not_below_a_dispatcher() {
        let out = pick(&["crates/opentide-core/src/lib.rs"]);
        assert_eq!(out.targets[0], "core");
        let set: BTreeSet<&str> = out.targets.iter().map(String::as_str).collect();
        assert_eq!(set, BTreeSet::from(["core", "jsonc", "kql", "spl", "cli"]));
        assert_eq!(out.instrument, "opentide-core");
    }

    #[test]
    fn a_dispatcher_change_selects_the_targets_that_name_it() {
        let out = pick(&["crates/opentide-analysis/src/lib.rs"]);
        let set: BTreeSet<&str> = out.targets.iter().map(String::as_str).collect();
        assert_eq!(set, BTreeSet::from(["kql", "spl", "cli"]));
    }

    #[test]
    fn the_most_changed_lines_come_first_and_the_rest_wait_for_the_nightly() {
        let names: Vec<String> = (0..10).map(|i| format!("t{i}")).collect();
        let targets: BTreeMap<String, Target> = names
            .iter()
            .map(|n| {
                let target = Target {
                    name: n.clone(),
                    crates: Some(strings(&["opentide-kql"])),
                    deep: false,
                };
                (n.clone(), target)
            })
            .collect();
        let out = plain(&[("crates/opentide-kql/src/a.rs", 5)], &targets, &graph());
        assert_eq!(out.targets.len(), MAX_TARGETS);
        assert_eq!(out.waiting.len(), names.len() - MAX_TARGETS);
        let mut all: Vec<String> = out.targets.iter().chain(&out.waiting).cloned().collect();
        all.sort();
        assert_eq!(
            all, names,
            "every target that reaches the change is run or waits"
        );
        assert_eq!(out.lines.len(), MAX_TARGETS);
    }

    #[test]
    fn more_lines_reached_beat_the_rotation() {
        // `spl` reaches 50 changed lines, `kql` 3: the seed never moves `kql` first.
        let mut targets = config();
        targets.retain(|n, _| ["kql", "spl"].contains(&n.as_str()));
        let changed = [
            ("crates/opentide-kql/src/a.rs", 3),
            ("crates/opentide-spl/src/a.rs", 50),
        ];
        for seed in ["a", "b", "c", "d", "e"] {
            let out = select(
                &changed
                    .iter()
                    .map(|(p, n)| Change::new(p, *n))
                    .collect::<Vec<_>>(),
                &targets,
                &graph(),
                &Maps::default(),
                seed,
            );
            assert_eq!(out.targets, strings(&["spl", "kql"]), "{seed}");
        }
    }

    #[test]
    fn ties_rotate_with_the_seed_and_hold_for_one_seed() {
        // A change to `opentide-core`: `core` names it, the rest tie on what reaches it.
        let order = |seed: &str| {
            let changed = [Change::new("crates/opentide-core/src/lib.rs", 4)];
            select(&changed, &config(), &graph(), &Maps::default(), seed).targets
        };
        assert_eq!(order("seed-1"), order("seed-1"));
        // `core` and `jsonc` name the crate: they lead, in either order.
        let lead: BTreeSet<String> = order("seed-1")[..2].iter().cloned().collect();
        assert_eq!(
            lead,
            BTreeSet::from(["core".to_string(), "jsonc".to_string()])
        );
        let tail = |seed: &str| order(seed)[2..].to_vec();
        let tails: BTreeSet<Vec<String>> = (0..8).map(|i| tail(&format!("seed-{i}"))).collect();
        assert!(
            tails.len() > 1,
            "the order of ties never changes: {tails:?}"
        );
        // Whatever the order, the same targets run.
        let sorted = |seed: &str| {
            let mut targets = order(seed);
            targets.sort();
            targets
        };
        assert_eq!(sorted("seed-1"), sorted("seed-2"));
    }

    #[test]
    fn a_low_crates_ties_are_not_always_the_same_targets_when_more_than_eight_tie() {
        let names: Vec<String> = (0..12).map(|i| format!("t{i:02}")).collect();
        let targets: BTreeMap<String, Target> = names
            .iter()
            .map(|n| {
                let target = Target {
                    name: n.clone(),
                    crates: Some(strings(&["opentide-kql"])),
                    deep: false,
                };
                (n.clone(), target)
            })
            .collect();
        let chosen: BTreeSet<Vec<String>> = (0..6)
            .map(|i| {
                let changed = [Change::new("crates/opentide-kql/src/a.rs", 5)];
                let seed = format!("head-{i}");
                select(&changed, &targets, &graph(), &Maps::default(), &seed).targets
            })
            .collect();
        assert!(chosen.len() > 1, "{chosen:?}");
    }

    #[test]
    fn lines_changed_in_several_crates_add_up_per_target() {
        let out = pick(&[
            "crates/opentide-kql/src/a.rs:3",
            "crates/opentide-spl/src/a.rs:50",
        ]);
        assert_eq!(out.targets[..2], strings(&["spl", "kql"])[..]);
        assert_eq!(out.lines["kql"], 3);
        assert_eq!(out.lines["spl"], 50);
        // `cli` follows everything: both crates.
        assert_eq!(out.lines["cli"], 53);
        assert_eq!(out.instrument, "opentide-kql,opentide-spl");
    }

    #[test]
    fn targets_that_tie_all_run_when_there_is_room() {
        let out = pick(&["crates/opentide-parse/src/a.rs:4"]);
        let set: BTreeSet<&str> = out.targets.iter().map(String::as_str).collect();
        assert_eq!(set, BTreeSet::from(["kql", "spl", "cli"]));
        assert!(out.waiting.is_empty());
    }

    #[test]
    fn docs_tests_workflows_and_other_languages_select_nothing() {
        let sets: &[&[&str]] = &[
            &["docs/cli/query.md", "README.md", "CHANGELOG.md"],
            &[".github/workflows/ci.yml", ".github/AGENTS.md"],
            &[
                "tests/test_ci/test_pr_fuzz.py",
                "crates/opentide-kql/tests/a.rs",
                "crates/opentide-kql/benches/b.rs",
                "crates/opentide-kql/examples/c.rs",
                "crates/opentide-kql/README.md",
            ],
            &["crates/opentide-wasm/src/lib.rs"], // a crate the harness does not depend on
            &[
                "crates/opentide-fuzz/tests/classes.rs",
                "crates/opentide-fuzz/README.md",
            ],
            &["src/opentide/__init__.py", "scripts/ci/changes.py"],
            &[],
        ];
        for paths in sets {
            let out = pick(paths);
            assert_eq!(out.mode, Mode::None, "{paths:?}");
            assert!(
                out.targets.is_empty() && out.instrument.is_empty(),
                "{paths:?}"
            );
            assert!(shards_for(&out).is_empty());
            assert!(summary(&out).contains("nothing to run"));
        }
    }

    #[test]
    fn the_harness_or_the_toolchain_runs_every_target_briefly() {
        for path in [
            "crates/opentide-fuzz/src/targets/lang.rs",
            "crates/opentide-fuzz/Cargo.toml",
            "crates/opentide-fuzz-engine/src/main.rs",
            "xtask/src/fuzz/mod.rs",
            "xtask/fuzz.toml",
            "scripts/ci/pr_fuzz.py",
            "scripts/ci/nightly_fuzz.py",
            "Cargo.lock",
            "Cargo.toml",
            "rust-toolchain.toml",
        ] {
            let out = pick(&[path, "crates/opentide-kql/src/a.rs"]);
            assert_eq!(out.mode, Mode::All, "{path}");
            assert_eq!(
                out.targets,
                config().keys().cloned().collect::<Vec<_>>(),
                "{path}"
            );
            assert!((out.minutes() - FULL_MINUTES).abs() < f64::EPSILON);
            assert_eq!(out.instrument, "", "every crate is instrumented");
            assert!(
                out.reasons
                    .contains(&format!("{path}: the harness or the toolchain"))
            );
            let shards = shards_for(&out);
            let mut dealt: Vec<&String> = shards.iter().flat_map(|s| &s.targets).collect();
            dealt.sort();
            assert_eq!(dealt, config().keys().collect::<Vec<_>>());
            assert!(
                shards
                    .iter()
                    .all(|s| (s.minutes - FULL_MINUTES).abs() < f64::EPSILON)
            );
        }
    }

    #[test]
    fn a_path_beside_the_harness_is_not_the_harness() {
        // Exact files match exactly, directories by prefix.
        for path in [
            "xtask/fuzz.toml.bak",
            "xtask/src/fuzz.rs",
            "Cargo.toml.orig",
            "docs/Cargo.lock",
        ] {
            assert!(!is_harness(path), "{path}");
        }
        assert!(is_harness("crates/opentide-fuzz-engine/Cargo.toml"));
        assert!(!is_harness("crates/opentide-fuzz-engine"));
        assert!(!is_harness("crates/opentide-fuzz/tests/classes.rs"));
    }

    #[test]
    fn a_crate_no_target_names_runs_every_target_briefly() {
        // `opentide-highlight` is below the dispatcher `analysis`, which no target here follows
        // (without the `deep` command line's target): no target reaches it.
        let mut targets = config();
        targets.remove("cli");
        let out = plain(
            &[("crates/opentide-highlight/src/lib.rs", 1)],
            &targets,
            &graph(),
        );
        assert_eq!(out.mode, Mode::All);
        assert_eq!(out.targets, targets.keys().cloned().collect::<Vec<_>>());
        assert!(
            out.reasons
                .contains(&"opentide-highlight: no target names it".to_string())
        );
        assert_eq!(out.crates, strings(&["opentide-highlight"]));
    }

    #[test]
    fn a_saved_input_selects_its_target_and_known_toml_none() {
        let out = pick(&[
            "crates/opentide-fuzz/seeds/kql/a1",
            "crates/opentide-fuzz/regressions/spl/b2",
        ]);
        assert_eq!(out.mode, Mode::Targets);
        let mut selected = out.targets.clone();
        selected.sort();
        assert_eq!(selected, strings(&["kql", "spl"]));
        assert_eq!(out.instrument, "");
        assert_eq!(pick(&["crates/opentide-fuzz/known.toml"]).mode, Mode::None);
        assert_eq!(
            pick(&["crates/opentide-fuzz/seeds/nope/x"]).mode,
            Mode::None
        );
    }

    #[test]
    fn a_saved_input_path_names_its_target_only_when_deep_enough() {
        assert_eq!(
            saved_target("crates/opentide-fuzz/seeds/kql/a"),
            Some("kql")
        );
        assert_eq!(
            saved_target("crates/opentide-fuzz/regressions/kql/a"),
            Some("kql")
        );
        assert_eq!(saved_target("crates/opentide-fuzz/seeds/kql"), None);
        assert_eq!(saved_target("crates/opentide-fuzz/other/kql/a"), None);
        assert_eq!(saved_target("crates/other/seeds/kql/a"), None);
    }

    #[test]
    fn a_target_with_no_crates_is_selected_by_any_fuzzed_crate() {
        let mut targets = config();
        targets.insert(
            "bare".into(),
            Target {
                name: "bare".into(),
                crates: None,
                deep: false,
            },
        );
        let out = plain(&[("crates/opentide-spl/src/a.rs", 1)], &targets, &graph());
        assert!(out.targets.contains(&"bare".to_string()));
        assert!(
            plain(&[("docs/a.md", 1)], &targets, &graph())
                .targets
                .is_empty()
        );
    }

    // --- Data files ---

    #[test]
    fn a_language_catalog_is_read_by_its_crate_and_highlight() {
        for (lang, krate) in LANGUAGE_CRATES {
            assert_eq!(
                data_readers(&format!("data/catalogs/{lang}/functions.toml")),
                Readers::Crates(vec![krate, "opentide-highlight"]),
                "{lang}"
            );
        }
        assert_eq!(LANGUAGE_CRATES.len(), 12);
    }

    #[test]
    fn the_other_data_is_read_by_the_crates_that_compile_it_in() {
        let cases: &[(&str, &[&str])] = &[
            ("data/catalogs/ecs/fields.json", &["opentide-ecs"]),
            ("data/catalogs/ocsf/catalog.json", &["opentide-ocsf"]),
            ("data/catalogs/carbon_black/x.toml", &["opentide-lucene"]),
            ("data/catalogs/graylog/fields.toml", &["opentide-lucene"]),
            (
                "data/catalogs/bitdefender/x.toml",
                &["opentide-analysis", "opentide-schema"],
            ),
            (
                "data/catalogs/tide/generated/fields.json",
                &["opentide-analysis", "opentide-highlight", "opentide-schema"],
            ),
            ("data/catalogs/tz/x.toml", &["opentide-schema"]),
            ("highlights/spec.toml", &["opentide-highlight"]),
        ];
        for (path, readers) in cases {
            assert_eq!(
                data_readers(path),
                Readers::Crates(readers.to_vec()),
                "{path}"
            );
        }
        assert_eq!(
            data_readers("crates/opentide-kql/src/lib.rs"),
            Readers::NotData
        );
        assert_eq!(data_readers("highlightsx/spec.toml"), Readers::NotData);
    }

    #[test]
    fn a_catalog_no_crate_is_known_to_read_runs_every_target() {
        for path in [
            "data/catalogs/newlang/functions.toml",
            "data/catalogs/stray.json",
        ] {
            assert_eq!(data_readers(path), Readers::Unknown, "{path}");
            let out = pick(&[path]);
            assert_eq!(out.mode, Mode::All, "{path}");
            assert_eq!(out.targets, config().keys().cloned().collect::<Vec<_>>());
            assert!(
                out.reasons
                    .contains(&format!("{path}: a catalog no crate is known to read"))
            );
        }
    }

    #[test]
    fn a_catalog_file_selects_the_crates_that_read_it() {
        // The fixture workspace has the kql crate and highlight: a kql catalog reaches both.
        let out = pick(&["data/catalogs/kql/functions.toml:5"]);
        assert_eq!(out.mode, Mode::Targets);
        assert_eq!(out.targets[0], "kql");
        assert_eq!(out.instrument, "opentide-highlight,opentide-kql");
    }

    // --- The plan ---

    #[test]
    fn the_shards_deal_the_targets_over_at_most_eight_runners() {
        let out = pick(&["crates/opentide-core/src/lib.rs"]);
        let shards = shards_for(&out);
        assert_eq!(shards.len(), out.targets.len().min(SHARDS));
        let mut dealt: Vec<&String> = shards.iter().flat_map(|s| &s.targets).collect();
        dealt.sort();
        let mut expected: Vec<&String> = out.targets.iter().collect();
        expected.sort();
        assert_eq!(dealt, expected);
        for (index, shard) in shards.iter().enumerate() {
            assert_eq!(shard.name, (index + 1).to_string());
            assert_eq!(shard.cores, CORES);
            assert!((shard.minutes - MINUTES).abs() < f64::EPSILON);
            assert_eq!(shard.plateau_minutes, None);
            assert_eq!(shard.timeout, 2 + OVERHEAD_MINUTES);
        }
    }

    #[test]
    fn a_full_run_deals_targets_round_robin_and_sizes_the_timeout() {
        let targets: BTreeMap<String, Target> = (0..19)
            .map(|i| {
                let name = format!("t{i:02}");
                (
                    name.clone(),
                    Target {
                        name,
                        crates: None,
                        deep: false,
                    },
                )
            })
            .collect();
        let out = plain(&[("Cargo.lock", 1)], &targets, &graph());
        let shards = shards_for(&out);
        assert_eq!(shards.len(), SHARDS);
        // Round robin: the first shard has t00, t08, t16; 19 targets over 8 runners.
        assert_eq!(shards[0].targets, strings(&["t00", "t08", "t16"]));
        assert_eq!(shards[3].targets, strings(&["t03", "t11"]));
        // 3 targets x 30 s = 1.5 min, truncated, plus the overhead.
        assert_eq!(shards[0].timeout, 1 + OVERHEAD_MINUTES);
        assert_eq!(shards[3].timeout, 1 + OVERHEAD_MINUTES);
    }

    #[test]
    fn a_targeted_run_is_one_target_a_runner() {
        let out = pick(&["crates/opentide-kql/src/a.rs:3"]);
        let shards = shards_for(&out);
        assert!(shards.iter().all(|s| s.targets.len() == 1));
        assert_eq!(shards.len(), out.targets.len());
    }

    #[test]
    fn the_shard_serialises_in_the_nightlys_format() {
        let out = pick(&["crates/opentide-kql/src/a.rs:3"]);
        let value = serde_json::to_value(&shards_for(&out)[0]).unwrap();
        assert_eq!(
            value,
            json!({"name": "1", "targets": ["kql"], "cores": 2, "minutes": 2.0,
                   "plateau_minutes": null, "timeout": 27, "class": "pr",
                   "class_minutes": 2.0, "floors": {}, "cmin": false})
        );
    }

    #[test]
    fn the_budget_bounds_the_cost() {
        // Targeted: 8 targets x 2 min, one a runner of 2 cores; harness: ~50 x 30 s over the same 8.
        assert_eq!((MAX_TARGETS, SHARDS, CORES), (8, 8, 2));
        assert!((MINUTES - 2.0).abs() < f64::EPSILON);
        const { assert!(MAX_TARGETS <= SHARDS, "one target a runner") };
        assert!((FULL_MINUTES - 0.5).abs() < f64::EPSILON);
        // The whole seconds the timeouts are sized from are those minutes.
        assert!((f64::from(u32::try_from(SECONDS).unwrap()) - MINUTES * 60.0).abs() < f64::EPSILON);
        assert!(
            (f64::from(u32::try_from(FULL_SECONDS).unwrap()) - FULL_MINUTES * 60.0).abs()
                < f64::EPSILON
        );
    }

    #[test]
    fn the_summary_names_what_runs_and_what_waits() {
        let out = Selection {
            mode: Mode::Targets,
            instrument: "opentide-kql".into(),
            targets: strings(&["kql", "cli"]),
            waiting: strings(&["spl"]),
            ..Selection::none()
        };
        assert_eq!(
            summary(&out),
            "### PR fuzzing\n\nMode: **targets**: 2 target(s), 2 cores x 2 min each on up to 8 \
             runners.\n\nChanged crates the targets reach: `opentide-kql`; the engine is built \
             with every crate instrumented, as the nightly's is, so the compiler cache serves \
             it.\n\n- `kql`\n- `cli`\n\n\
             Left for the nightly (more than 8 targets reach the change): `spl`\n"
        );
        let all = Selection {
            mode: Mode::All,
            targets: strings(&["kql"]),
            ..Selection::none()
        };
        let text = summary(&all);
        assert!(
            text.contains("Mode: **all**: 1 target(s), 2 cores x 0.5 min"),
            "{text}"
        );
        assert!(text.contains("Changed crates the targets reach: `none`;"));
        assert!(!text.contains("Left for the nightly"));
    }

    #[test]
    fn the_selection_serialises_what_the_summary_job_reads() {
        let out = pick(&["crates/opentide-kql/src/a.rs:7"]);
        let value = out.as_json();
        assert_eq!(value["mode"], "targets");
        assert_eq!(value["changed_crates"], json!(["opentide-kql"]));
        assert_eq!(value["targets"], json!(["kql", "cli"]));
        assert_eq!(value["waiting_for_the_nightly"], json!([]));
        assert_eq!(value["instrument"], "opentide-kql");
        assert_eq!(value["lines_reached"], json!({"cli": 7, "kql": 7}));
        assert_eq!(
            value["budget"],
            json!({"cores": 2, "minutes_per_target": 2.0, "max_targets": 8, "runners": 8})
        );
        assert_eq!(pick(&["Cargo.lock"]).as_json()["mode"], "all");
        assert_eq!(pick(&["README.md"]).as_json()["mode"], "none");
    }

    // --- Reading the change ---

    #[test]
    fn a_diff_git_cannot_read_runs_every_target() {
        let missing = std::env::temp_dir().join("opentide-no-such-repository");
        assert_eq!(
            changed_lines(&missing, "nope", "nope"),
            vec![Change::new("Cargo.lock", 1)]
        );
    }

    #[test]
    fn a_diff_of_a_real_repository_is_counted() {
        let dir = tempfile::tempdir().unwrap();
        let git = |args: &[&str]| {
            let done = Command::new("git")
                .args(["-c", "user.name=t", "-c", "user.email=t@example.com"])
                .args(args)
                .current_dir(dir.path())
                // A git hook running the tests exports these.
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE")
                .output()
                .unwrap();
            assert!(done.status.success(), "{args:?}: {done:?}");
        };
        git(&["init", "-q", "-b", "main"]);
        std::fs::write(dir.path().join("a.rs"), "one\ntwo\n").unwrap();
        git(&["add", "."]);
        git(&["commit", "-qm", "base"]);
        std::fs::write(dir.path().join("a.rs"), "one\nthree\nfour\n").unwrap();
        git(&["commit", "-qam", "change"]);
        assert_eq!(
            changed_lines(dir.path(), "HEAD~1", "HEAD"),
            vec![Change {
                path: "a.rs".into(),
                lines: 3,
                hunks: vec![Hunk {
                    start: 2,
                    end: 2,
                    weight: 3
                }],
            }]
        );
    }

    // --- The graph ---

    #[test]
    fn the_graph_follows_member_path_dependencies_only() {
        let mut meta = metadata();
        let packages = meta["packages"].as_array_mut().unwrap();
        // A registry dependency, a self dependency and a path dependency outside the workspace.
        let kql = packages
            .iter_mut()
            .find(|p| p["name"] == "opentide-kql")
            .unwrap();
        kql["dependencies"].as_array_mut().unwrap().extend([
            json!({"name": "serde", "kind": null, "path": null}),
            json!({"name": "opentide-kql", "kind": "dev", "path": "/repo/crates/opentide-kql"}),
            json!({"name": "stranger", "kind": null, "path": "/elsewhere"}),
        ]);
        let graph = Graph::from_metadata(&meta).unwrap();
        assert_eq!(
            graph.deps["opentide-kql"],
            BTreeSet::from(["opentide-core".to_string(), "opentide-parse".to_string()])
        );
        assert_eq!(graph.dirs["opentide-kql"], "crates/opentide-kql");
        assert!(Graph::from_metadata(&json!({})).is_err());
    }

    #[test]
    fn a_package_outside_the_workspace_is_left_out() {
        let mut meta = metadata();
        meta["packages"].as_array_mut().unwrap().push(json!({
            "id": id("outsider"), "name": "outsider",
            "manifest_path": "/repo/crates/outsider/Cargo.toml", "dependencies": [],
        }));
        let graph = Graph::from_metadata(&meta).unwrap();
        assert!(!graph.dirs.contains_key("outsider"));
    }

    #[test]
    fn the_deepest_directory_owns_a_path() {
        let mut meta = metadata();
        meta["packages"].as_array_mut().unwrap().push(json!({
            "id": id("inner"), "name": "inner",
            "manifest_path": "/repo/crates/opentide-kql/inner/Cargo.toml", "dependencies": [],
        }));
        meta["workspace_members"]
            .as_array_mut()
            .unwrap()
            .push(json!(id("inner")));
        let graph = Graph::from_metadata(&meta).unwrap();
        assert_eq!(
            graph.owning_crate("crates/opentide-kql/inner/src/a.rs"),
            Some("inner")
        );
        assert_eq!(
            graph.owning_crate("crates/opentide-kql/src/a.rs"),
            Some("opentide-kql")
        );
        assert_eq!(graph.owning_crate("crates/opentide-kqlx/src/a.rs"), None);
        assert_eq!(graph.owning_crate("crates/opentide-kql"), None);
        assert_eq!(graph.owning_crate("docs/a.md"), None);
    }

    #[test]
    fn a_closure_stops_at_a_dispatcher_unless_it_follows() {
        let graph = graph();
        let shallow = graph.closure(["opentide-cli"], false);
        assert_eq!(shallow, BTreeSet::from(["opentide-cli".to_string()]));
        let deep = graph.closure(["opentide-cli"], true);
        assert!(deep.contains("opentide-kql") && deep.contains("opentide-core"));
        let kql = graph.closure(["opentide-kql"], false);
        assert_eq!(
            kql,
            BTreeSet::from(["opentide-kql", "opentide-core", "opentide-parse"].map(String::from))
        );
        // An unknown root is no crate.
        assert!(graph.closure(["nope"], true).is_empty());
    }

    #[test]
    fn a_target_reaches_what_its_crates_reach() {
        let graph = graph();
        let targets = config();
        assert_eq!(
            graph.reach(&targets["core"]),
            Some(BTreeSet::from(["opentide-core".to_string()]))
        );
        let kql = graph.reach(&targets["kql"]).unwrap();
        // `kql` names the dispatcher `analysis`: reached, but not followed.
        assert!(kql.contains("opentide-analysis") && !kql.contains("opentide-highlight"));
        assert!(
            graph
                .reach(&targets["cli"])
                .unwrap()
                .contains("opentide-highlight")
        );
        let bare = Target {
            name: "bare".into(),
            crates: None,
            deep: false,
        };
        assert_eq!(graph.reach(&bare), None);
    }

    #[test]
    fn the_config_reads_each_target_with_its_crates() {
        let targets = config();
        assert_eq!(targets.len(), 5);
        assert_eq!(targets["cli"].crates, Some(strings(&["opentide-cli"])));
        assert!(targets["cli"].deep && !targets["kql"].deep);
        assert!(read_targets("not toml [").is_err());
        assert!(read_targets("[class.deep]\ncores = 1\n").is_err());
        let bare = read_targets("[target]\nx = { class = \"deep\" }\n").unwrap();
        assert_eq!(bare["x"].crates, None);
    }

    // --- The reach maps ---

    fn map(files: &[(&str, &[(u64, u64)])]) -> BTreeMap<String, Vec<(u64, u64)>> {
        files
            .iter()
            .map(|(p, r)| ((*p).to_string(), r.to_vec()))
            .collect()
    }

    /// `kql` and `spl` have maps (each holds its parser and part of `analysis`); `core`, `jsonc`
    /// and `cli` have none.
    fn maps() -> Maps {
        Maps::from_files([
            (
                "kql".to_string(),
                map(&[
                    ("crates/opentide-kql/src/a.rs", &[(10, 20)]),
                    ("crates/opentide-analysis/src/lib.rs", &[(1, 5)]),
                ]),
            ),
            (
                "spl".to_string(),
                map(&[
                    ("crates/opentide-spl/src/a.rs", &[(1, 9)]),
                    ("crates/opentide-analysis/src/lib.rs", &[(6, 9)]),
                ]),
            ),
        ])
    }

    fn with_maps(changed: &[Change]) -> Selection {
        select(changed, &config(), &graph(), &maps(), "seed")
    }

    fn lines(path: &str, start: u64, end: u64) -> Change {
        parse_change(&format!("{path}:{start}-{end}"))
    }

    #[test]
    fn a_target_is_selected_when_its_map_holds_a_changed_line() {
        let out = with_maps(&[lines("crates/opentide-kql/src/a.rs", 12, 14)]);
        assert_eq!(out.mode, Mode::Targets);
        // `kql`'s map holds the lines; `cli` has no map and reaches the crate (`deep`).
        assert_eq!(out.targets, strings(&["kql", "cli"]));
        assert_eq!(out.map_hits, BTreeMap::from([("kql".to_string(), 3)]));
        assert_eq!(out.maps, 2);
        assert!(
            out.reasons.contains(
                &"crates/opentide-kql/src/a.rs: opentide-kql, in the map of kql".to_string()
            ),
            "{:?}",
            out.reasons
        );
        assert_eq!(out.instrument, "opentide-kql");
    }

    #[test]
    fn a_dispatcher_change_selects_the_targets_whose_maps_hold_its_lines() {
        // Without maps `analysis` selects every target that names it: `kql`, `spl` and `cli`.
        // The maps show which of the two parsers' targets reach these lines.
        let kql = with_maps(&[lines("crates/opentide-analysis/src/lib.rs", 2, 3)]);
        assert_eq!(kql.targets, strings(&["kql", "cli"]));
        assert_eq!(kql.map_hits, BTreeMap::from([("kql".to_string(), 2)]));
        let spl = with_maps(&[lines("crates/opentide-analysis/src/lib.rs", 7, 8)]);
        assert_eq!(spl.targets, strings(&["spl", "cli"]));
        assert_eq!(spl.map_hits, BTreeMap::from([("spl".to_string(), 2)]));
        let both = with_maps(&[lines("crates/opentide-analysis/src/lib.rs", 5, 6)]);
        assert_eq!(both.map_hits.len(), 2);
        assert_eq!(both.targets[2], "cli");
    }

    #[test]
    fn the_targets_with_the_most_lines_in_their_maps_come_first() {
        let out = with_maps(&[
            lines("crates/opentide-analysis/src/lib.rs", 5, 6),
            lines("crates/opentide-spl/src/a.rs", 1, 4),
        ]);
        // spl: 2 + 4 lines in its map; kql: 2 (line 5).. hits only the line it holds.
        assert_eq!(out.targets[..2], strings(&["spl", "kql"])[..]);
        assert_eq!(out.map_hits["spl"], 6);
        assert_eq!(out.map_hits["kql"], 2);
    }

    #[test]
    fn a_line_no_map_holds_falls_back_to_the_crates_that_reach_it() {
        // A line in a file the maps hold, past the lines they run: the targets that reach the
        // crate (a map's crates, or the lists) select it, as in the crate lists' selection.
        let out = with_maps(&[lines("crates/opentide-kql/src/a.rs", 50, 51)]);
        assert_eq!(out.targets, strings(&["kql", "cli"]));
        assert!(out.map_hits.is_empty());
        let analysis = with_maps(&[lines("crates/opentide-analysis/src/lib.rs", 30, 31)]);
        let set: BTreeSet<&str> = analysis.targets.iter().map(String::as_str).collect();
        assert_eq!(set, BTreeSet::from(["kql", "spl", "cli"]));
    }

    #[test]
    fn a_new_file_falls_back_to_the_crate_lists() {
        let out = with_maps(&[Change::new("crates/opentide-kql/src/new.rs", 40)]);
        assert_eq!(out.targets, strings(&["kql", "cli"]));
        assert!(out.map_hits.is_empty());
        // A change to a file whose lines are unknown touches every line of a map that holds it.
        let whole = with_maps(&[Change::new("crates/opentide-kql/src/a.rs", 6)]);
        assert_eq!(whole.map_hits, BTreeMap::from([("kql".to_string(), 6)]));
    }

    #[test]
    fn a_target_with_no_map_is_selected_by_its_crate_list_whatever_the_maps_say() {
        // `core` has no map and names the crate: selected, though the maps hold the lines.
        let out = with_maps(&[lines("crates/opentide-core/src/lib.rs", 1, 3)]);
        assert!(
            out.targets.contains(&"core".to_string()),
            "{:?}",
            out.targets
        );
        // `jsonc` names core and reaches nothing below the dispatcher `cli`: it is selected by
        // naming `opentide-core` itself.
        assert!(out.targets.contains(&"jsonc".to_string()));
        assert!(out.map_hits.is_empty());
    }

    #[test]
    fn a_target_with_a_map_reaches_the_crates_its_map_names() {
        // `core` has the map of a target that runs `parse`, which its crate list never names.
        let maps = Maps::from_files([(
            "core".to_string(),
            map(&[("crates/opentide-parse/src/lib.rs", &[(1, 9)])]),
        )]);
        let changed = [Change::new("crates/opentide-parse/src/other.rs", 2)];
        let with = select(&changed, &config(), &graph(), &maps, "s");
        assert!(
            with.targets.contains(&"core".to_string()),
            "{:?}",
            with.targets
        );
        let without = select(&changed, &config(), &graph(), &Maps::default(), "s");
        assert!(!without.targets.contains(&"core".to_string()));
        assert!(with.instrument.contains("opentide-parse"));
    }

    #[test]
    fn a_map_of_a_target_the_config_lacks_is_ignored() {
        let maps = Maps::from_files([(
            "retired".to_string(),
            map(&[("crates/opentide-kql/src/a.rs", &[(1, 99)])]),
        )]);
        let changed = [lines("crates/opentide-kql/src/a.rs", 5, 6)];
        let out = select(&changed, &config(), &graph(), &maps, "s");
        assert!(out.map_hits.is_empty());
        assert_eq!(out.maps, 0);
        assert!(!out.targets.contains(&"retired".to_string()));
    }

    #[test]
    fn a_map_never_narrows_the_harness_or_a_crate_no_target_names() {
        assert_eq!(with_maps(&[Change::new("Cargo.lock", 1)]).mode, Mode::All);
        let mut targets = config();
        targets.remove("cli");
        let changed = [Change::new("crates/opentide-highlight/src/lib.rs", 1)];
        let out = select(&changed, &targets, &graph(), &maps(), "s");
        assert_eq!(out.mode, Mode::All);
    }

    #[test]
    fn the_map_hits_are_in_the_selection_json() {
        let out = with_maps(&[lines("crates/opentide-kql/src/a.rs", 12, 14)]);
        assert_eq!(
            out.as_json()["reach_maps"],
            json!({"targets": 2, "lines_hit": {"kql": 3}})
        );
        assert_eq!(pick(&["README.md"]).as_json()["reach_maps"]["targets"], 0);
    }

    #[test]
    fn a_run_reads_the_maps_of_the_reach_folder() {
        let dir = tempfile::tempdir().unwrap();
        let reach = dir.path().join("fuzz-reach").join("reach-by-target");
        std::fs::create_dir_all(&reach).unwrap();
        std::fs::write(
            reach.join("kql.json"),
            r#"{"version":1,"target":"kql","files":{"crates/opentide-analysis/src/lib.rs":[[1,5]]}}"#,
        )
        .unwrap();
        let out = dir.path().join("plan");
        let mut selecting = args(
            dir.path(),
            &["crates/opentide-analysis/src/lib.rs:2-3"],
            false,
            Some(out.clone()),
        );
        selecting.reach = Some(dir.path().join("fuzz-reach"));
        assert_eq!(run_in(&selecting, None, None).unwrap(), 0);
        let selection: Value =
            serde_json::from_str(&std::fs::read_to_string(out.join("selection.json")).unwrap())
                .unwrap();
        assert_eq!(
            selection["reach_maps"],
            json!({"targets": 1, "lines_hit": {"kql": 2}})
        );
        assert_eq!(selection["targets"][0], "kql");
    }

    #[test]
    fn maps_that_cannot_be_read_leave_the_crate_lists_to_select() {
        let dir = tempfile::tempdir().unwrap();
        let reach = dir.path().join("reach");
        std::fs::create_dir(&reach).unwrap();
        std::fs::write(reach.join("kql.json"), "not json").unwrap();
        let out = dir.path().join("plan");
        let mut selecting = args(
            dir.path(),
            &["crates/opentide-analysis/src/lib.rs:2-3"],
            false,
            Some(out.clone()),
        );
        selecting.reach = Some(reach);
        assert_eq!(run_in(&selecting, None, None).unwrap(), 0);
        let selection: Value =
            serde_json::from_str(&std::fs::read_to_string(out.join("selection.json")).unwrap())
                .unwrap();
        assert_eq!(selection["reach_maps"]["targets"], 0);
        let set: BTreeSet<&str> = selection["targets"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(Value::as_str)
            .collect();
        assert_eq!(set, BTreeSet::from(["kql", "spl", "cli"]));
    }

    #[test]
    fn the_seed_defaults_to_the_head_and_the_flag_overrides_it() {
        // Same change, same head: the same plan; another head can order ties another way.
        let dir = tempfile::tempdir().unwrap();
        let plan = |head: &str, seed: Option<&str>| {
            let out = dir
                .path()
                .join(format!("plan-{head}-{}", seed.unwrap_or("none")));
            let mut selecting = args(
                dir.path(),
                &["crates/opentide-core/src/lib.rs:4"],
                false,
                Some(out.clone()),
            );
            selecting.head = head.to_string();
            selecting.seed = seed.map(ToString::to_string);
            run_in(&selecting, None, None).unwrap();
            std::fs::read_to_string(out.join("shards.json")).unwrap()
        };
        assert_eq!(plan("h1", None), plan("h1", None));
        assert_eq!(plan("h1", Some("fixed")), plan("h2", Some("fixed")));
        let heads: BTreeSet<String> = (0..8).map(|i| plan(&format!("head-{i}"), None)).collect();
        assert!(heads.len() > 1, "the head never rotates the order");
    }

    // --- The real repository ---

    fn real() -> (BTreeMap<String, Target>, Graph) {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let text = std::fs::read_to_string(root.join("xtask/fuzz.toml")).unwrap();
        (
            read_targets(&text).unwrap(),
            Graph::from_metadata(&cargo_metadata(root).unwrap()).unwrap(),
        )
    }

    #[test]
    fn every_fuzzed_target_names_crates_of_the_workspace() {
        let (targets, graph) = real();
        for (name, target) in &targets {
            let crates = target
                .crates
                .as_ref()
                .unwrap_or_else(|| panic!("{name}: no `crates`"));
            assert!(!crates.is_empty(), "{name}");
            for krate in crates {
                assert!(graph.dirs.contains_key(krate), "{name}: {krate}");
            }
        }
    }

    #[test]
    fn every_crate_the_harness_tests_is_named_by_a_target() {
        // Else a change to it runs every target (the fail-open rule): wanted for a new crate, but a
        // crate the harness already reaches should have its targets.
        let (targets, graph) = real();
        let named: BTreeSet<String> = targets
            .values()
            .filter_map(|t| graph.reach(t))
            .flatten()
            .collect();
        let fuzzed: BTreeSet<String> = graph
            .closure(["opentide-fuzz"], true)
            .into_iter()
            .filter(|c| !TOOLING.contains(&c.as_str()))
            .collect();
        // The facade and the cassette recorder are never what a target runs: they are
        // dependencies of the harness's own helpers.
        let unnamed: BTreeSet<&str> = fuzzed.difference(&named).map(String::as_str).collect();
        assert!(
            unnamed.is_subset(&BTreeSet::from(["opentide", "opentide-cassette"])),
            "{unnamed:?}"
        );
    }

    #[test]
    fn every_directory_of_the_real_catalogs_has_its_readers() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        for entry in std::fs::read_dir(root.join("data/catalogs")).unwrap() {
            let entry = entry.unwrap();
            if entry.file_type().unwrap().is_dir() {
                let path = format!("data/catalogs/{}/x", entry.file_name().to_string_lossy());
                assert_ne!(data_readers(&path), Readers::Unknown, "{path}");
            }
        }
    }

    #[test]
    fn the_kql_example_of_the_issue_selects_kql_and_instruments_only_kql() {
        let (targets, graph) = real();
        let out = plain(
            &[("crates/opentide-kql/src/schema/new_tree.rs", 30)],
            &targets,
            &graph,
        );
        assert_eq!(out.mode, Mode::Targets);
        assert!(
            out.targets.contains(&"kql".to_string()),
            "{:?}",
            out.targets
        );
        assert_eq!(out.instrument, "opentide-kql");
        assert!(out.targets.len() <= MAX_TARGETS);
    }

    #[test]
    fn docs_only_on_the_real_config_selects_nothing() {
        let (targets, graph) = real();
        let out = plain(
            &[("docs/cli/query.md", 4), ("CHANGELOG.md", 1)],
            &targets,
            &graph,
        );
        assert_eq!(out.mode, Mode::None);
    }

    #[test]
    fn a_language_catalog_of_the_real_config_selects_its_target_and_instruments_its_crate() {
        let (targets, graph) = real();
        for (lang, _) in LANGUAGE_CRATES {
            let path = format!("data/catalogs/{lang}/functions.toml");
            let out = plain(&[(&path, 5)], &targets, &graph);
            assert_eq!(out.mode, Mode::Targets, "{lang}");
            assert!(
                out.targets.contains(&(*lang).to_string()),
                "{lang}: {:?}",
                out.targets
            );
            let instrument: Vec<&str> = out.instrument.split(',').collect();
            assert!(
                instrument.contains(&format!("opentide-{lang}").as_str()),
                "{lang}"
            );
            assert!(instrument.contains(&"opentide-highlight"), "{lang}");
        }
    }

    // --- The command and its outputs ---

    #[test]
    fn the_outputs_are_whether_anything_runs_and_the_matrix_and_no_instrument_list() {
        let none = outputs(&[]).unwrap();
        assert_eq!(
            none.iter().map(|(k, _)| *k).collect::<Vec<_>>(),
            ["any", "shards"]
        );
        assert_eq!(none[0].1, "false");
        assert_eq!(none[1].1, r#"{"include":[]}"#);
        let some = outputs(&shards_for(&pick(&["crates/opentide-kql/src/a.rs:3"]))).unwrap();
        assert_eq!(some[0].1, "true");
        assert_eq!(
            some[1].1,
            r#"{"include":[{"shard":"1","timeout":27},{"shard":"2","timeout":27}]}"#
        );
    }

    #[test]
    fn the_outputs_go_to_the_file_in_ci_and_to_stdout_outside_it() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("output");
        std::fs::write(&file, "earlier=1\n").unwrap();
        let values = [("any", "true".to_string()), ("instrument", String::new())];
        let mut stdout = Vec::new();
        write_outputs(Some(&file), &values, &mut stdout).unwrap();
        assert_eq!(
            std::fs::read_to_string(&file).unwrap(),
            "earlier=1\nany=true\ninstrument=\n"
        );
        assert!(stdout.is_empty());
        write_outputs(None, &values, &mut stdout).unwrap();
        assert_eq!(
            String::from_utf8(stdout).unwrap(),
            "any=true\ninstrument=\n"
        );
        assert!(
            write_outputs(
                Some(&dir.path().join("no/such/dir/f")),
                &values,
                &mut Vec::new()
            )
            .is_err()
        );
    }

    #[test]
    fn the_summary_goes_to_stdout_and_to_the_summary_file_when_set() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("summary.md");
        let mut stdout = Vec::new();
        summarise(Some(&file), "### a\n", &mut stdout).unwrap();
        summarise(Some(&file), "### b\n", &mut stdout).unwrap();
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "### a\n### b\n");
        assert_eq!(String::from_utf8(stdout).unwrap(), "### a\n### b\n");
        let mut only = Vec::new();
        summarise(None, "### c\n", &mut only).unwrap();
        assert_eq!(only, b"### c\n");
        assert!(
            summarise(
                Some(&dir.path().join("no/such/dir/f")),
                "x",
                &mut Vec::new()
            )
            .is_err()
        );
    }

    fn fixture_files(dir: &Path) -> (PathBuf, PathBuf) {
        let config = dir.join("fuzz.toml");
        std::fs::write(&config, FUZZ_TOML).unwrap();
        let meta = dir.join("meta.json");
        std::fs::write(&meta, metadata().to_string()).unwrap();
        (config, meta)
    }

    fn args(dir: &Path, paths: &[&str], dry_run: bool, out: Option<PathBuf>) -> SelectArgs {
        let (config, meta) = fixture_files(dir);
        SelectArgs {
            base: String::new(),
            head: "HEAD".into(),
            paths: Some(paths.iter().map(ToString::to_string).collect()),
            config: Some(config),
            metadata: Some(meta),
            reach: None,
            seed: None,
            dry_run,
            out,
        }
    }

    #[test]
    fn a_dry_run_writes_nothing_and_exits_zero() {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("plan");
        let selecting = args(
            dir.path(),
            &["crates/opentide-kql/src/a.rs:7"],
            true,
            Some(out.clone()),
        );
        assert_eq!(run_in(&selecting, None, None).unwrap(), 0);
        assert!(!out.exists());
    }

    #[test]
    fn a_run_writes_the_plan_the_shards_read() {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("plan");
        let selecting = args(
            dir.path(),
            &["crates/opentide-kql/src/a.rs:7"],
            false,
            Some(out.clone()),
        );
        assert_eq!(run_in(&selecting, None, None).unwrap(), 0);
        let shards: Value =
            serde_json::from_str(&std::fs::read_to_string(out.join("shards.json")).unwrap())
                .unwrap();
        assert_eq!(shards[0]["targets"], json!(["kql"]));
        assert_eq!(shards[1]["targets"], json!(["cli"]));
        let selection: Value =
            serde_json::from_str(&std::fs::read_to_string(out.join("selection.json")).unwrap())
                .unwrap();
        assert_eq!(selection["mode"], "targets");
        assert_eq!(selection["shards"], shards);
    }

    #[test]
    fn a_run_writes_its_outputs_and_summary_to_the_files_it_is_given() {
        let dir = tempfile::tempdir().unwrap();
        let (output, summary) = (dir.path().join("output"), dir.path().join("summary"));
        std::fs::write(&output, "earlier=1\n").unwrap();
        let selecting = args(dir.path(), &["crates/opentide-kql/src/a.rs:7"], false, None);
        assert_eq!(
            run_in(&selecting, Some(&output), Some(&summary)).unwrap(),
            0
        );
        let written = std::fs::read_to_string(&output).unwrap();
        assert!(written.starts_with("earlier=1\n"), "{written}");
        let lines: Vec<&str> = written.lines().skip(1).collect();
        assert!(!lines.is_empty(), "{written}");
        assert!(
            lines
                .iter()
                .all(|line| line.split_once('=').is_some_and(|(key, _)| !key.is_empty())),
            "every output line is key=value: {written}"
        );
        assert!(!std::fs::read_to_string(&summary).unwrap().is_empty());
    }

    #[test]
    fn a_config_or_metadata_that_cannot_be_read_is_an_error() {
        let dir = tempfile::tempdir().unwrap();
        let mut selecting = args(dir.path(), &["docs/a.md"], true, None);
        selecting.config = Some(dir.path().join("missing.toml"));
        assert!(run_in(&selecting, None, None).is_err());
        let mut selecting = args(dir.path(), &["docs/a.md"], true, None);
        selecting.metadata = Some(dir.path().join("missing.json"));
        assert!(run_in(&selecting, None, None).is_err());
    }

    #[test]
    fn the_command_is_dispatched_by_fuzz_run() {
        let dir = tempfile::tempdir().unwrap();
        let ok = crate::fuzz::Cmd::Select(args(dir.path(), &["docs/a.md"], true, None));
        assert_eq!(super::super::run(&ok).unwrap(), 0);
        let mut bad = args(dir.path(), &["docs/a.md"], true, None);
        bad.config = Some(dir.path().join("missing.toml"));
        assert!(super::super::run(&crate::fuzz::Cmd::Select(bad)).is_err());
    }

    #[test]
    fn saved_inputs_add_their_changed_lines_to_the_target() {
        let out = pick(&[
            "crates/opentide-fuzz/seeds/kql/a:5",
            "crates/opentide-fuzz/seeds/kql/b:6",
        ]);
        assert_eq!(out.lines["kql"], 11);
    }

    #[test]
    fn a_diff_git_refuses_runs_every_target() {
        let dir = tempfile::tempdir().unwrap();
        let init = Command::new("git")
            .args(["init", "-q"])
            .current_dir(dir.path())
            // A git hook running the tests exports these.
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE")
            .status()
            .unwrap();
        assert!(init.success());
        assert_eq!(
            changed_lines(dir.path(), "no-such-rev", "HEAD"),
            vec![Change::new("Cargo.lock", 1)]
        );
    }

    #[test]
    fn a_file_named_like_a_catalog_directory_has_no_directory_to_read() {
        assert_eq!(data_readers("data/catalogs/kql"), Readers::Unknown);
        assert_eq!(data_readers("data/catalogs"), Readers::Unknown);
    }
}
