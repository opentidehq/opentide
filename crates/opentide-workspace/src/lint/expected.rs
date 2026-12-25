//! The stem each object file is expected to have, unique within its folder
//! ([`Stems`]): what `filename_mismatch` compares a file's own stem with.
//!
//! A stem a file already has claims itself first; another object that wants it
//! gets `-{uuid[:8]}`, and a counter when that is taken too. So a file's stem
//! depends on the other files of its folder, and a rename may move theirs:
//! [`Stems::rename`] says which.
//!
//! Verus: out of scope (rule 2): a wrong stem is a visible suggestion about a file's name; a rename is
//! held equal to a run from the start by a property test.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use opentide_schema::configuration::lint::FilenameConfig;

use super::stems::{expected_stem, for_kind, is_debug_path, object_stem};

/// How many characters of an object's UUID tell its file from another's that
/// wants the same stem.
const UUID_PREFIX: usize = 8;

/// What a stem claims in its folder: debug or not, and the stem whatever its
/// case.
type Key = (bool, String);

/// What one object file asks of its folder.
#[derive(Debug, Clone)]
pub(super) struct Claim {
    path: PathBuf,
    /// `x.debug.yaml` and `x.yaml` are two names, not a collision.
    debug: bool,
    /// The convention of the file's kind.
    style: String,
    /// The stem the file has.
    current: String,
    /// The stem the object's name gives; `None` without a name.
    wanted: Option<String>,
    /// What tells this object's stem from another's.
    suffix: String,
}

impl Claim {
    /// The claim of the file at `path`, of an object of `kind` with this
    /// `name` and `uuid`.
    pub(super) fn new(
        path: &Path,
        kind: Option<&str>,
        name: Option<&str>,
        uuid: Option<&str>,
        filenames: &FilenameConfig,
    ) -> Self {
        let style = for_kind(filenames, kind).style.clone();
        Self {
            debug: is_debug_path(path),
            current: object_stem(path),
            wanted: name.and_then(|name| expected_stem(name, &style)),
            suffix: uuid.unwrap_or("object").chars().take(UUID_PREFIX).collect(),
            style,
            path: path.to_path_buf(),
        }
    }

    fn key(&self, stem: &str) -> Key {
        (self.debug, stem.to_lowercase())
    }

    /// Whether the file has the name a collision over `held` gives it, with
    /// or without a counter.
    fn is_in_place(&self, held: &str) -> bool {
        self.current
            .strip_prefix(held)
            .is_some_and(|rest| match rest.strip_prefix('-') {
                Some(counter) => !counter.is_empty() && counter.bytes().all(|b| b.is_ascii_digit()),
                None => rest.is_empty(),
            })
    }

    /// The stem of the file, given what the folder's files `taken` before it.
    fn settle(&self, wanted: &str, taken: &HashSet<Key>) -> String {
        if !taken.contains(&self.key(wanted)) {
            return wanted.to_owned();
        }
        let held = format!("{wanted}-{}", self.suffix);
        // A file that already has the name a collision gives it keeps it:
        // `--fix` renamed it there, and the next run must not hand the
        // collision names out again in the order the files now sort in.
        if self.is_in_place(&held) && !taken.contains(&self.key(&self.current)) {
            return self.current.clone();
        }
        let mut candidate = held.clone();
        let mut counter = 1;
        while taken.contains(&self.key(&candidate)) {
            candidate = format!("{held}-{counter}");
            counter += 1;
        }
        candidate
    }
}

/// The claims of one folder's files, and the stem each gets, in the same
/// order.
#[derive(Debug, Clone, Default)]
struct Folder {
    claims: Vec<Claim>,
    expected: Vec<Option<String>>,
}

impl Folder {
    /// Gives each claim its stem: the ones that already have the stem they
    /// want first, then the others in order.
    fn settle(&mut self) {
        let mut taken: HashSet<Key> = HashSet::new();
        self.expected = self
            .claims
            .iter()
            .map(|claim| {
                claim
                    .wanted
                    .as_ref()
                    .filter(|wanted| **wanted == claim.current)
                    .inspect(|stem| {
                        taken.insert(claim.key(stem));
                    })
                    .cloned()
            })
            .collect();
        for (claim, expected) in self.claims.iter().zip(&mut self.expected) {
            if expected.is_none()
                && let Some(wanted) = &claim.wanted
            {
                let stem = claim.settle(wanted, &taken);
                taken.insert(claim.key(&stem));
                *expected = Some(stem);
            }
        }
    }
}

/// The stem each object file of the workspace is expected to have.
#[derive(Debug, Clone, Default)]
pub(super) struct Stems {
    folders: HashMap<PathBuf, Folder>,
    /// Where each file's claim is in its folder's.
    at: HashMap<PathBuf, usize>,
}

impl Stems {
    /// The stems of the files that make `claims`, in the order lint lists
    /// them.
    pub(super) fn new(claims: impl IntoIterator<Item = Claim>) -> Self {
        let mut stems = Self::default();
        for claim in claims {
            let folder = stems
                .folders
                .entry(
                    claim
                        .path
                        .parent()
                        .map(Path::to_path_buf)
                        .unwrap_or_default(),
                )
                .or_default();
            stems.at.insert(claim.path.clone(), folder.claims.len());
            folder.claims.push(claim);
        }
        for folder in stems.folders.values_mut() {
            folder.settle();
        }
        stems
    }

    /// Whether `path` made a claim.
    pub(super) fn holds(&self, path: &Path) -> bool {
        self.at.contains_key(path)
    }

    /// The stem `path` should have: `None` for a file that made no claim or an
    /// object with no name.
    pub(super) fn expected(&self, path: &Path) -> Option<&str> {
        let at = *self.at.get(path)?;
        self.folders
            .get(path.parent()?)?
            .expected
            .get(at)?
            .as_deref()
    }

    /// The object at `path` is called `name` now: gives the files of its
    /// folder their stems again, and returns the ones whose stem is another
    /// than it was. A file that made no claim changes none.
    pub(super) fn rename(&mut self, path: &Path, name: Option<&str>) -> Vec<PathBuf> {
        let claimed = self.at.get(path).copied().zip(path.parent());
        let Some((folder, at)) =
            claimed.and_then(|(at, parent)| Some((self.folders.get_mut(parent)?, at)))
        else {
            return Vec::new();
        };
        let Some(claim) = folder.claims.get_mut(at) else {
            return Vec::new();
        };
        let wanted = name.and_then(|name| expected_stem(name, &claim.style));
        if wanted == claim.wanted {
            return Vec::new();
        }
        claim.wanted = wanted;
        let before = std::mem::take(&mut folder.expected);
        folder.settle();
        folder
            .claims
            .iter()
            .zip(before.iter().zip(&folder.expected))
            .filter(|(_, (before, after))| before != after)
            .map(|(claim, _)| claim.path.clone())
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn claims(files: &[(String, String, String)]) -> Vec<Claim> {
        let filenames = FilenameConfig::default();
        files
            .iter()
            .map(|(folder, file, name)| {
                Claim::new(
                    Path::new(&format!("/ws/{folder}/{file}")),
                    None,
                    Some(name.as_str()).filter(|name| !name.is_empty()),
                    Some("0000aaaa-0000-4000-8000-000000000001"),
                    &filenames,
                )
            })
            .collect()
    }

    fn expected(files: &[(&str, &str)]) -> Vec<Option<String>> {
        let files: Vec<_> = files
            .iter()
            .map(|(file, name)| ("rules".to_owned(), (*file).to_owned(), (*name).to_owned()))
            .collect();
        let stems = Stems::new(claims(&files));
        files
            .iter()
            .map(|(folder, file, _)| {
                stems
                    .expected(Path::new(&format!("/ws/{folder}/{file}")))
                    .map(str::to_owned)
            })
            .collect()
    }

    fn some(stems: &[&str]) -> Vec<Option<String>> {
        stems.iter().map(|stem| Some((*stem).to_owned())).collect()
    }

    /// The file that has the stem keeps it, wherever it sorts; the others are
    /// told apart by their UUID, then by a counter.
    #[test]
    fn a_stem_in_use_claims_itself_first() {
        assert_eq!(
            expected(&[
                ("a.yaml", "Rule"),
                ("b.yaml", "RULE"),
                ("rule.yaml", "rule"),
            ]),
            some(&["rule-0000aaaa", "rule-0000aaaa-1", "rule"]),
        );
    }

    /// A file `--fix` gave a collision's name keeps it, counter included, and
    /// one whose name only starts like it does not.
    #[test]
    fn a_name_a_collision_gave_is_kept() {
        assert_eq!(
            expected(&[
                ("rule-0000aaaa-7.yaml", "rule"),
                ("rule-0000aaaa-x.yaml", "rule"),
                ("rule-0000aaaa.yaml", "rule"),
                ("rule.yaml", "rule"),
            ]),
            some(&[
                "rule-0000aaaa-7",
                "rule-0000aaaa",
                "rule-0000aaaa-1",
                "rule"
            ]),
        );
    }

    /// A debug file and the object it comes from are no collision.
    #[test]
    fn a_debug_file_is_its_own_name() {
        assert_eq!(
            expected(&[("rule.debug.yaml", "rule"), ("rule.yaml", "rule")]),
            some(&["rule", "rule"]),
        );
    }

    #[test]
    fn only_a_file_that_made_a_claim_is_held() {
        let file = |name: &str| ("rules".to_owned(), name.to_owned(), "n".to_owned());
        let stems = Stems::new(claims(&[file("a.yaml")]));
        assert!(stems.holds(Path::new("/ws/rules/a.yaml")));
        assert!(!stems.holds(Path::new("/ws/rules/b.yaml")));
    }

    proptest! {
        /// A rename gives every file the stem a run from the start does, and
        /// names each file whose stem moved and no other.
        #[test]
        fn a_rename_is_a_run_from_the_start(
            files in prop::collection::btree_map(
                ("[rt]", "(a|b|a-0000aaaa|a-0000aaaa-1|b-0000aaaa)(\\.debug)?\\.yaml"),
                "(|a|A|b|a 0000aaaa|c)",
                1..10,
            ),
            at in any::<prop::sample::Index>(),
            name in "(|a|b|a 0000aaaa|c)",
        ) {
            let mut files: Vec<_> = files
                .into_iter()
                .map(|((folder, file), name)| (folder, file, name))
                .collect();
            let path_of = |file: &(String, String, String)| {
                PathBuf::from(format!("/ws/{}/{}", file.0, file.1))
            };
            let mut stems = Stems::new(claims(&files));
            let before = stems.clone();
            let at = at.index(files.len());
            files[at].2.clone_from(&name);
            let moved = stems.rename(
                &path_of(&files[at]),
                Some(name.as_str()).filter(|name| !name.is_empty()),
            );
            let fresh = Stems::new(claims(&files));
            for file in &files {
                let path = path_of(file);
                prop_assert_eq!(stems.expected(&path), fresh.expected(&path));
                prop_assert_eq!(
                    moved.contains(&path),
                    before.expected(&path) != fresh.expected(&path)
                );
            }
        }
    }
}
