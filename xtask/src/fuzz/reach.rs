//! What `cargo xtask fuzz select` reads besides the config: the lines a change touches, the
//! nightly's reach maps (`fuzz-reach`'s `reach-by-target/<target>.json`, #2763, #2889) and the
//! rotation that breaks ties (#2975).

use anyhow::{Context, Result, bail};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::Path;

/// A target's reach map: source file → the inclusive line ranges that ran.
pub type Files = BTreeMap<String, Vec<(u64, u64)>>;

/// The format of a map file `Maps` reads (`TargetMap::version` of `xtask/src/coverage/fuzz.rs`).
const MAP_VERSION: u32 = 1;

/// One hunk of a change: the lines it covers in the base's file and how many lines it changes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Hunk {
    /// The first line, in the base's file.
    pub start: u64,
    /// The last line (inclusive), in the base's file.
    pub end: u64,
    /// Lines removed and added: the hunk's weight.
    pub weight: u64,
}

/// A file a change touches.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Change {
    /// The path from the workspace root.
    pub path: String,
    /// Lines changed (at least 1).
    pub lines: u64,
    /// Where, in the base's file; empty when git gave no hunks (a binary file, a mode change) or
    /// the change was given as a count: every line of the file counts as touched.
    pub hunks: Vec<Hunk>,
}

impl Change {
    /// A change of `lines` lines (at least one) at no known place.
    #[must_use]
    pub fn new(path: &str, lines: u64) -> Self {
        Self {
            path: path.to_string(),
            lines: lines.max(1),
            hunks: Vec::new(),
        }
    }

    /// The changed lines that fall on `ranges` (inclusive line ranges a map holds): the weight of
    /// each hunk that meets one, or, with no hunks, all the lines when `ranges` is not empty.
    #[must_use]
    pub fn reached(&self, ranges: &[(u64, u64)]) -> u64 {
        if ranges.is_empty() {
            return 0;
        }
        if self.hunks.is_empty() {
            return self.lines;
        }
        self.hunks
            .iter()
            .filter(|h| ranges.iter().any(|(a, b)| h.start <= *b && *a <= h.end))
            .map(|h| h.weight)
            .sum()
    }
}

/// A change given on the command line: `path`, `path:N` (N lines) or `path:A-B` (lines A to B).
#[must_use]
pub fn parse_change(entry: &str) -> Change {
    if let Some((path, spec)) = entry.rsplit_once(':') {
        let number = |text: &str| {
            (!text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()))
                .then(|| text.parse::<u64>().ok())
                .flatten()
        };
        if let Some(count) = number(spec) {
            return Change::new(path, count);
        }
        if let Some((a, b)) = spec.split_once('-')
            && let (Some(start), Some(end)) = (number(a), number(b))
            && start <= end
        {
            let weight = end - start + 1;
            return Change {
                path: path.to_string(),
                lines: weight,
                hunks: vec![Hunk { start, end, weight }],
            };
        }
    }
    Change::new(entry, 1)
}

/// The files `git diff --no-renames -U0` output changes, with where: a file counts the lines its
/// hunks remove and add (at least one).
#[must_use]
pub fn parse_diff(output: &str) -> Vec<Change> {
    let mut changes: Vec<Change> = Vec::new();
    for line in output.lines() {
        if let Some(rest) = line.strip_prefix("diff --git ") {
            // `a/<path> b/<path>`: the path is the same on both sides without renames.
            let path = rest
                .split_once(" b/")
                .map_or(rest, |(_, path)| path)
                .to_string();
            changes.push(Change {
                path,
                lines: 0,
                hunks: Vec::new(),
            });
        } else if let Some(header) = line.strip_prefix("@@ -")
            && let Some(current) = changes.last_mut()
            && let Some(hunk) = parse_hunk(header)
        {
            current.lines += hunk.weight;
            current.hunks.push(hunk);
        }
    }
    for change in &mut changes {
        change.lines = change.lines.max(1);
    }
    changes
}

/// A hunk header after `@@ -`: `a[,b] +c[,d] @@`.
fn parse_hunk(header: &str) -> Option<Hunk> {
    let (old, rest) = header.split_once(" +")?;
    let (new, _) = rest.split_once(" @@")?;
    let span = |text: &str| -> Option<(u64, u64)> {
        match text.split_once(',') {
            Some((start, count)) => Some((start.parse().ok()?, count.parse().ok()?)),
            None => Some((text.parse().ok()?, 1)),
        }
    };
    let (start, removed) = span(old)?;
    let (_, added) = span(new)?;
    // A pure insertion (`-a,0`) lands after line `a`: it touches that line and the next.
    let (start, end) = if removed == 0 {
        (start.max(1), start + 1)
    } else {
        (start, start + removed - 1)
    };
    Some(Hunk {
        start,
        end,
        weight: (removed + added).max(1),
    })
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MapFile {
    version: u32,
    target: String,
    files: Files,
}

/// The lines each target's saved inputs reach, by target.
#[derive(Debug, Default)]
pub struct Maps(BTreeMap<String, Files>);

impl Maps {
    /// The maps of a `fuzz-reach` folder (`<dir>/reach-by-target/*.json`, or the files straight
    /// in `dir`). A folder that is not there holds none: the crate lists select alone.
    ///
    /// # Errors
    /// When a map cannot be read, is not a map of this format, or names another target than its
    /// file does.
    pub fn read_dir(dir: &Path) -> Result<Self> {
        let nested = dir.join("reach-by-target");
        let folder = if nested.is_dir() { &nested } else { dir };
        let Ok(entries) = std::fs::read_dir(folder) else {
            return Ok(Self::default());
        };
        let mut paths: Vec<_> = entries
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|e| e == "json"))
            .collect();
        paths.sort();
        let mut maps = BTreeMap::new();
        for path in paths {
            let text = std::fs::read_to_string(&path)
                .with_context(|| format!("read {}", path.display()))?;
            let (target, files) =
                parse_map(&text).with_context(|| format!("read the map {}", path.display()))?;
            let stem = path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or_default();
            if stem != target {
                bail!("{}: the map is of target {target}", path.display());
            }
            maps.insert(target, files);
        }
        Ok(Self(maps))
    }

    /// The target's files and the line ranges that ran, when it has a map.
    #[must_use]
    pub fn get(&self, target: &str) -> Option<&Files> {
        self.0.get(target)
    }

    /// The targets that have a map.
    pub fn targets(&self) -> impl Iterator<Item = &str> {
        self.0.keys().map(String::as_str)
    }

    /// How many targets have a map.
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether no target has a map.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Builds the maps from `(target, files)` pairs.
    #[must_use]
    pub fn from_files(maps: impl IntoIterator<Item = (String, Files)>) -> Self {
        Self(maps.into_iter().collect())
    }
}

/// One map file's target and files.
fn parse_map(text: &str) -> Result<(String, Files)> {
    let file: MapFile = serde_json::from_str(text).context("parse the map")?;
    if file.version != MAP_VERSION {
        bail!("the map's version is {}, not {MAP_VERSION}", file.version);
    }
    Ok((file.target, file.files))
}

/// The order ties are broken in: a hash of the seed and the target's name. The same seed (the
/// change's head, in CI) always gives the same order; another change gives another.
#[must_use]
pub fn rotation(seed: &str, target: &str) -> String {
    crate::files::sha256_hex(format!("{seed}\0{target}").as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hunk(start: u64, end: u64, weight: u64) -> Hunk {
        Hunk { start, end, weight }
    }

    #[test]
    fn a_change_with_no_place_reaches_every_line_of_a_file_a_map_holds() {
        let change = Change::new("a.rs", 7);
        assert_eq!(change.reached(&[(1, 2)]), 7);
        assert_eq!(change.reached(&[]), 0);
        assert_eq!(Change::new("a.rs", 0).lines, 1);
    }

    #[test]
    fn a_hunk_counts_when_it_meets_a_range() {
        let change = Change {
            path: "a.rs".into(),
            lines: 9,
            hunks: vec![hunk(10, 12, 4), hunk(40, 40, 5)],
        };
        assert_eq!(change.reached(&[(1, 9)]), 0);
        assert_eq!(change.reached(&[(13, 39)]), 0);
        assert_eq!(change.reached(&[(1, 10)]), 4, "the first line of a hunk");
        assert_eq!(change.reached(&[(12, 20)]), 4, "the last line of a hunk");
        assert_eq!(change.reached(&[(11, 11)]), 4, "inside a hunk");
        assert_eq!(change.reached(&[(40, 40)]), 5);
        assert_eq!(change.reached(&[(1, 10), (40, 41)]), 9, "both hunks");
        assert_eq!(change.reached(&[(41, 50)]), 0);
    }

    #[test]
    fn a_change_is_given_as_a_path_a_count_or_a_range() {
        assert_eq!(parse_change("a/b.rs"), Change::new("a/b.rs", 1));
        assert_eq!(parse_change("a/b.rs:7"), Change::new("a/b.rs", 7));
        assert_eq!(parse_change("a/b.rs:x"), Change::new("a/b.rs:x", 1));
        assert_eq!(parse_change("a/b.rs:"), Change::new("a/b.rs:", 1));
        assert_eq!(parse_change(":3"), Change::new("", 3));
        // `u64::parse` takes a sign; a line count does not.
        assert_eq!(parse_change("a/b.rs:+5"), Change::new("a/b.rs:+5", 1));
        assert_eq!(parse_change("a/b.rs:+5-+7"), Change::new("a/b.rs:+5-+7", 1));
        let range = parse_change("a/b.rs:10-12");
        assert_eq!((range.lines, range.hunks), (3, vec![hunk(10, 12, 3)]));
        // A range that runs backwards, or has no end, is no range.
        assert_eq!(parse_change("a/b.rs:12-10"), Change::new("a/b.rs:12-10", 1));
        assert_eq!(parse_change("a/b.rs:12-"), Change::new("a/b.rs:12-", 1));
        assert_eq!(parse_change("a/b.rs:-3"), Change::new("a/b.rs:-3", 1));
        let one = parse_change("a.rs:5-5");
        assert_eq!((one.lines, one.hunks), (1, vec![hunk(5, 5, 1)]));
    }

    const DIFF: &str = "\
diff --git a/src/a.rs b/src/a.rs
index 1..2 100644
--- a/src/a.rs
+++ b/src/a.rs
@@ -3 +3,2 @@ fn x
-old
+new
+more
@@ -10,2 +11 @@
-a
-b
+c
@@ -20,0 +20,3 @@
+i
+j
+k
diff --git a/logo.png b/logo.png
Binary files a/logo.png and b/logo.png differ
diff --git a/run.sh b/run.sh
old mode 100644
new mode 100755
diff --git a/dir/with space.rs b/dir/with space.rs
--- a/dir/with space.rs
+++ b/dir/with space.rs
@@ -0,0 +1,2 @@
+x
+y
";

    #[test]
    fn a_diff_gives_each_file_its_hunks_in_the_bases_lines() {
        let changes = parse_diff(DIFF);
        assert_eq!(changes.len(), 4);
        assert_eq!(changes[0].path, "src/a.rs");
        assert_eq!(changes[0].lines, 3 + 3 + 3);
        assert_eq!(
            changes[0].hunks,
            vec![hunk(3, 3, 3), hunk(10, 11, 3), hunk(20, 21, 3)]
        );
        // A binary file and a mode change have no hunks and count one line.
        assert_eq!(changes[1], Change::new("logo.png", 1));
        assert_eq!(changes[2], Change::new("run.sh", 1));
        // A new file: an insertion at the top of nothing.
        assert_eq!(changes[3].path, "dir/with space.rs");
        assert_eq!(changes[3].lines, 2);
        assert_eq!(changes[3].hunks, vec![hunk(1, 1, 2)]);
        assert!(parse_diff("").is_empty());
        assert!(
            parse_diff("@@ -1 +1 @@\n").is_empty(),
            "a hunk with no file"
        );
    }

    #[test]
    fn a_hunk_header_is_read_with_or_without_counts() {
        assert_eq!(parse_hunk("5 +5 @@"), Some(hunk(5, 5, 2)));
        assert_eq!(parse_hunk("5,3 +5,0 @@ ctx"), Some(hunk(5, 7, 3)));
        assert_eq!(parse_hunk("5,0 +6,2 @@"), Some(hunk(5, 6, 2)));
        assert_eq!(parse_hunk("0,0 +1,4 @@"), Some(hunk(1, 1, 4)));
        assert_eq!(parse_hunk("x +1 @@"), None);
        assert_eq!(parse_hunk("1 +x @@"), None);
        assert_eq!(parse_hunk("1,y +1 @@"), None);
        assert_eq!(parse_hunk("1"), None);
        assert_eq!(parse_hunk("1 +1"), None);
    }

    fn map_json(target: &str, version: u32) -> String {
        format!(
            r#"{{"version":{version},"target":"{target}","files":{{"crates/a/src/lib.rs":[[3,5],[9,9]]}}}}"#
        )
    }

    #[test]
    fn a_folder_of_maps_is_read_by_target() {
        let dir = tempfile::tempdir().unwrap();
        let nested = dir.path().join("reach-by-target");
        std::fs::create_dir(&nested).unwrap();
        std::fs::write(nested.join("kql.json"), map_json("kql", 1)).unwrap();
        std::fs::write(nested.join("spl.json"), map_json("spl", 1)).unwrap();
        std::fs::write(nested.join("notes.txt"), "not a map").unwrap();
        for root in [dir.path(), nested.as_path()] {
            let maps = Maps::read_dir(root).unwrap();
            assert_eq!(maps.len(), 2);
            assert!(!maps.is_empty());
            assert_eq!(maps.targets().collect::<Vec<_>>(), ["kql", "spl"]);
            assert_eq!(
                maps.get("kql").unwrap()["crates/a/src/lib.rs"],
                [(3, 5), (9, 9)]
            );
            assert!(maps.get("core").is_none());
        }
    }

    #[test]
    fn a_folder_that_is_not_there_holds_no_maps() {
        let dir = tempfile::tempdir().unwrap();
        let maps = Maps::read_dir(&dir.path().join("missing")).unwrap();
        assert!(maps.is_empty());
        assert_eq!(maps.len(), 0);
        assert!(Maps::read_dir(dir.path()).unwrap().is_empty());
    }

    #[test]
    fn a_map_that_is_not_one_is_an_error() {
        for (name, text) in [
            ("kql", map_json("kql", 2)),
            ("kql", map_json("spl", 1)),
            ("kql", "not json".to_string()),
            (
                "kql",
                r#"{"version":1,"target":"kql","files":{},"extra":1}"#.to_string(),
            ),
            (
                "kql",
                r#"{"version":1,"target":"kql","files":{"a.rs":[[5]]}}"#.to_string(),
            ),
        ] {
            let dir = tempfile::tempdir().unwrap();
            std::fs::write(dir.path().join(format!("{name}.json")), &text).unwrap();
            assert!(Maps::read_dir(dir.path()).is_err(), "{text}");
        }
    }

    #[test]
    fn the_rotation_is_stable_for_a_seed_and_differs_between_seeds() {
        assert_eq!(rotation("abc", "kql"), rotation("abc", "kql"));
        assert_ne!(rotation("abc", "kql"), rotation("abd", "kql"));
        assert_ne!(rotation("abc", "kql"), rotation("abc", "spl"));
        assert_eq!(rotation("abc", "kql").len(), 64);
        // The separator keeps ("ab", "c") apart from ("a", "bc").
        assert_ne!(rotation("ab", "c"), rotation("a", "bc"));
    }

    #[test]
    fn maps_can_be_built_from_files() {
        let files = BTreeMap::from([("x.rs".to_string(), vec![(1, 2)])]);
        let maps = Maps::from_files([("kql".to_string(), files.clone())]);
        assert_eq!(maps.get("kql"), Some(&files));
        assert_eq!(maps.len(), 1);
    }
}
