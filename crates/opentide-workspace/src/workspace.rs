//! A loaded workspace: its roots, its configuration (resolved once), each
//! object file read and parsed once (in parallel), and the index; and the
//! invalidation the language server and `serve` drive.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use opentide_schema::vocab::Vocabularies;

use rayon::prelude::*;
use vstd::prelude::*;

use crate::config::{self, ConfigError, Configuration};
use crate::diagnostic::Diagnostic;
use crate::discover;
use crate::fs::{self, FileSystem};
use crate::index::{self, FamilyScan, Index};
use crate::load::{self, Parsed};
use crate::root::{self, RootOptions, Roots};
use crate::validate::names::{self, NameGroups};

/// How a workspace is opened.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Options {
    /// Where the workspace is ([`RootOptions`]); its working directory is also
    /// where messages show paths from.
    pub roots: RootOptions,
}

/// Why a workspace could not be opened: its configuration stops every
/// command.
pub type OpenError = ConfigError;

/// What loading did, counted: the instrumentation of issue #816.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Stats {
    /// Object files read.
    pub file_reads: usize,
    /// Object files parsed.
    pub parses: usize,
    /// Configuration resolutions.
    pub config_resolutions: usize,
    /// Configuration files read.
    pub config_files_read: usize,
}

/// What a change did to a path.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChangeKind {
    /// Its content changed.
    Changed,
    /// It was created.
    Created,
    /// It was deleted.
    Deleted,
}

/// A changed path. A rename is the deletion of the old path and the
/// creation of the new one ([`Change::renamed`]). A path may name a folder:
/// everything under it counts as changed.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Change {
    /// The path, absolute or from the working directory.
    pub path: PathBuf,
    /// What happened to it.
    pub kind: ChangeKind,
}

impl Change {
    /// `path`'s content changed.
    pub fn changed(path: impl Into<PathBuf>) -> Self {
        Self {
            path: path.into(),
            kind: ChangeKind::Changed,
        }
    }

    /// `path` was created.
    pub fn created(path: impl Into<PathBuf>) -> Self {
        Self {
            path: path.into(),
            kind: ChangeKind::Created,
        }
    }

    /// `path` was deleted.
    pub fn deleted(path: impl Into<PathBuf>) -> Self {
        Self {
            path: path.into(),
            kind: ChangeKind::Deleted,
        }
    }

    /// `from` was renamed to `to`.
    pub fn renamed(from: impl Into<PathBuf>, to: impl Into<PathBuf>) -> [Self; 2] {
        [Self::deleted(from), Self::created(to)]
    }
}

/// What an invalidation did.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Invalidation {
    /// The workspace was loaded again from scratch: a path outside it (it may
    /// be a file the configuration points at) or one that contains it, as
    /// `serve`'s `invalidate` drops every snapshot for a path that matches
    /// none.
    pub full: bool,
    /// The configuration was resolved again: a path in a configuration
    /// folder changed.
    pub configuration: bool,
    /// The object files read and parsed again.
    pub reparsed: Vec<PathBuf>,
    /// The UUIDs whose object, signal, references or duplicate findings
    /// may have changed, removed ones included: those of the objects in the
    /// files read again, the objects that reference or are referenced by
    /// them, and the signals they own.
    pub affected: BTreeSet<String>,
    /// The files whose cached parse was dropped: read again, new, or gone.
    /// Every one of the other object files is the document it was.
    pub changed: Vec<PathBuf>,
    /// What other objects' checks read of the objects in `changed` is not what
    /// it was: an object's UUID, family or name, a signal, or a UUID another
    /// file now shares. When it is not, an edit changes the findings of
    /// the files in `changed` alone, but for the cross-rule checks
    /// ([`crossed`](Self::crossed)). Also set when a nested file
    /// came, went or changed, or an object file became, stopped being or
    /// retargeted a symbolic link: a host that keys findings by the file a
    /// path resolves to checks every object again.
    pub identity_changed: bool,
    /// The other files whose findings the cross-rule checks may change, for
    /// what they read of the rules of `changed` is not what it was.
    pub crossed: Crossed,
    /// Set when all of [`identity_changed`](Self::identity_changed) is the
    /// name of objects or signals: which other files that reaches.
    pub renamed: Option<Renamed>,
}

/// Which other files the cross-rule checks may have other findings on after an
/// edit ([`Invalidation::crossed`]). A rule's platform block is no other
/// rule's, its query included, but for the name the platform gives the rule
/// and whether it has the block another rule refers to.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum Crossed {
    /// None: the cross-rule checks read what they did.
    #[default]
    Nothing,
    /// These: they had, or have now, a name of an edited rule's.
    Files(Vec<PathBuf>),
    /// Any file.
    Everything,
}

/// What a change of nothing but names does to the other objects' findings
/// ([`Invalidation::renamed`]).
///
/// A check reads another object's name only to word a finding it makes for
/// another reason: the nearest name to a reference that names no object, the
/// name of the signal a binding reuses. So a name another object has never
/// makes or clears a finding, but for the file names lint expects
/// ([`restemmed`](Self::restemmed)) and the names platforms compare across
/// rules ([`Invalidation::crossed`]): a host that keeps findings checks
/// again the files of [`Invalidation::changed`], the ones below, and each
/// file with a finding [`Self::may_word`] is true of.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Renamed {
    /// The files whose expected stem is another than it was
    /// (`filename_mismatch`), the renamed object's own included.
    pub restemmed: Vec<PathBuf>,
}

impl Renamed {
    /// Whether `finding`'s words may hold another object's name: each such
    /// finding is an error.
    #[must_use]
    pub fn may_word(finding: &Diagnostic) -> bool {
        finding.is_error()
    }
}

/// A loaded workspace. A clone shares the parses and the index, and is
/// cheap: a [`crate::session::Session`] hands out one per run.
#[derive(Clone)]
pub struct Workspace {
    fs: Arc<dyn FileSystem>,
    options: Options,
    roots: Roots,
    config: Arc<Configuration>,
    /// The host's reader of the checkout's HEAD date
    /// ([`Workspace::set_read_base`]).
    read_base: Option<crate::validate::ReadBase>,
    parsed: HashMap<PathBuf, Arc<Parsed>>,
    /// Each object file that is a symbolic link, and what it resolves to.
    links: HashMap<PathBuf, PathBuf>,
    /// The object folders as last listed: an edit of a file already listed
    /// lists nothing again.
    scans: Arc<Vec<FamilyScan>>,
    /// What [`Workspace::editor_lint`] keeps between runs.
    pub(crate) lint_records: Arc<crate::lint::RecordCache>,
    index: Arc<Index>,
    /// The vocabularies `validate` checks the objects against, with the
    /// index's object vocabularies ([`Workspace::validate_vocabularies`]).
    validate_vocabularies: Arc<OnceLock<Vocabularies>>,
    /// Whether any UUID is written twice ([`Workspace::has_duplicate_ids`]).
    duplicate_ids: Arc<OnceLock<bool>>,
    /// The rules grouped by the names the cross-rule checks compare
    /// ([`Workspace::name_groups`]).
    name_groups: Arc<OnceLock<NameGroups>>,
    stats: Stats,
}

impl std::fmt::Debug for Workspace {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Workspace")
            .field("roots", &self.roots)
            .field("objects", &self.index.len())
            .field("stats", &self.stats)
            .finish_non_exhaustive()
    }
}

fn scan_all(fs: &dyn FileSystem, config: &Configuration) -> Vec<FamilyScan> {
    config
        .object_folders
        .iter()
        .map(|folder| FamilyScan {
            family: folder.family.clone(),
            folder: folder.path.clone(),
            scan: match &folder.path {
                Some(path) => discover::scan(fs, path),
                None => Err(discover::FolderProblem::Missing),
            },
        })
        .collect()
}

// What a refresh keeps of the cache and reads again (#2630): the listing
// (each file every scan lists, once), the cache rebuilt over it (a file the
// cache holds that no change names keeps its parse, every other listed file
// is read again, a file no longer listed is dropped), and the fresh parses
// taken in. Over the cache's model (`index::parse_of`), a refresh's cache
// agrees with a full load's on every listed file when every parse it keeps
// is what reading its file gives now (the host contract: changes name every
// changed file), so `index::ingest_all` folds both into one index
// (`lemma_refresh_is_full_load`). Trusted: docs/internal/proofs.md.
/// An empty set.
#[verus_verify(external_body)]
#[verus_spec(r => ensures forall|p: PathBuf| !#[trigger] set_has(r, p))]
fn set_new() -> HashSet<PathBuf> {
    HashSet::new()
}

/// `HashSet::insert`: whether `path` was new.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == !set_has(*old(set), path),
        forall|q: PathBuf| #[trigger] set_has(*final(set), q) == (q == path || set_has(*old(set), q)),
)]
fn set_insert(set: &mut HashSet<PathBuf>, path: PathBuf) -> bool {
    set.insert(path)
}

/// `HashSet::contains`.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == set_has(*set, *path))]
fn set_contains(set: &HashSet<PathBuf>, path: &PathBuf) -> bool {
    set.contains(path)
}

/// A copy of `path`.
#[verus_verify(external_body)]
#[expect(
    clippy::ptr_arg,
    reason = "the model is over `PathBuf`, what a scan lists"
)]
#[verus_spec(r => ensures r == *path)]
fn clone_path(path: &PathBuf) -> PathBuf {
    path.clone()
}

/// An empty cache.
#[verus_verify(external_body)]
#[verus_spec(r => ensures forall|p: PathBuf| #[trigger] index::parse_of(r, p) is None)]
fn cache_new(capacity: usize) -> HashMap<PathBuf, Arc<Parsed>> {
    HashMap::with_capacity(capacity)
}

/// `HashMap::remove_entry`: the entry for `path`, taken out.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Some == index::parse_of(*old(cache), *path) is Some,
        r is Some ==> r->Some_0.0 == *path && r->Some_0.1 == index::parse_of(*old(cache), *path)->Some_0,
        forall|q: PathBuf| #[trigger] index::parse_of(*final(cache), q) == if q == *path {
            None
        } else {
            index::parse_of(*old(cache), q)
        },
)]
fn cache_take(
    cache: &mut HashMap<PathBuf, Arc<Parsed>>,
    path: &PathBuf,
) -> Option<(PathBuf, Arc<Parsed>)> {
    cache.remove_entry(path)
}

/// `HashMap::insert`.
#[verus_verify(external_body)]
#[verus_spec(
    ensures
        forall|q: PathBuf| #[trigger] index::parse_of(*final(cache), q) == if q == path {
            Some(parse)
        } else {
            index::parse_of(*old(cache), q)
        },
)]
fn cache_insert(cache: &mut HashMap<PathBuf, Arc<Parsed>>, path: PathBuf, parse: Arc<Parsed>) {
    cache.insert(path, parse);
}

/// The files the scans list, in discovery order, each once: every file of
/// every scan (`covers`), none twice (`once_each`).
#[verus_spec(r => ensures covers(scans@, r@), once_each(r@))]
fn listed(scans: &[FamilyScan]) -> Vec<PathBuf> {
    let mut seen = set_new();
    let mut out: Vec<PathBuf> = Vec::new();
    let mut s: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= scans.len(),
            covers(scans@.take(s as int), out@),
            once_each(out@),
            forall|q: PathBuf| #[trigger] set_has(seen, q) == out@.contains(q),
        decreases scans.len() - s,
    ))]
    while s < scans.len() {
        let files = index::files_of(&scans[s]);
        let mut f: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s < scans.len(),
                f <= files.len(),
                files@ == index::scan_files(scans@[s as int]),
                covers(scans@.take(s as int), out@),
                forall|i: int| 0 <= i < f ==> out@.contains(#[trigger] files@[i]),
                once_each(out@),
                forall|q: PathBuf| #[trigger] set_has(seen, q) == out@.contains(q),
            decreases files.len() - f,
        ))]
        while f < files.len() {
            let path = &files[f];
            proof_decl! { let ghost before = out@; }
            if set_insert(&mut seen, clone_path(path)) {
                out.push(clone_path(path));
                proof! {
                    assert(out@ == before.push(*path));
                    assert(out@[before.len() as int] == *path);
                    assert forall|q: PathBuf| #[trigger] out@.contains(q) == (q == *path
                        || before.contains(q)) by {
                        if before.contains(q) {
                            let k = choose|k: int| 0 <= k < before.len() && before[k] == q;
                            assert(out@[k] == q);
                        }
                        if out@.contains(q) {
                            let k = choose|k: int| 0 <= k < out@.len() && out@[k] == q;
                            if k < before.len() {
                                assert(before[k] == q);
                            }
                        }
                    }
                };
            } else {
                proof! {
                    assert(set_has(seen, *path));
                };
            }
            proof! {
                assert forall|t: int, i: int|
                    0 <= t < scans@.take(s as int).len() && 0 <= i < index::scan_files(
                        scans@.take(s as int)[t],
                    ).len() implies out@.contains(
                    #[trigger] index::scan_files(scans@.take(s as int)[t])[i],
                ) by {
                    let q = index::scan_files(scans@.take(s as int)[t])[i];
                    assert(before.contains(q));
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == q;
                    assert(out@[k] == q);
                }
                assert forall|i: int| 0 <= i < f + 1 implies out@.contains(#[trigger] files@[i]) by {
                    if i < f {
                        assert(before.contains(files@[i]));
                        let k = choose|k: int| 0 <= k < before.len() && before[k] == files@[i];
                        assert(out@[k] == files@[i]);
                    } else {
                        assert(set_has(seen, *path));
                    }
                }
            }
            f += 1;
        }
        proof! {
            assert forall|t: int, i: int|
                0 <= t < scans@.take(s + 1).len() && 0 <= i < index::scan_files(
                    scans@.take(s + 1)[t],
                ).len() implies out@.contains(#[trigger] index::scan_files(scans@.take(s + 1)[t])[i]) by {
                if t < s {
                    assert(scans@.take(s + 1)[t] == scans@.take(s as int)[t]);
                } else {
                    assert(scans@.take(s + 1)[t] == scans@[s as int]);
                }
            }
        }
        s += 1;
    }
    proof! {
        assert(scans@.take(scans.len() as int) =~= scans@);
    }
    out
}

/// The cache of a refresh over `files` (each once), and the files it must
/// read again, in their order: a listed file the old cache holds that no
/// change names keeps its parse; every other listed file is to read; a file
/// no longer listed is dropped (`retain` and the `contains_key` filter it
/// was).
#[expect(clippy::too_many_lines, reason = "the proof is most of the body")]
#[verus_spec(r =>
    requires
        once_each(files@),
    ensures
        forall|j: int| 0 <= j < files.len() ==> #[trigger] index::parse_of(r.0, files@[j]) == if kept(
            old,
            *stale,
            files@[j],
        ) {
            index::parse_of(old, files@[j])
        } else {
            None
        },
        forall|p: PathBuf| !files@.contains(p) ==> #[trigger] index::parse_of(r.0, p) is None,
        forall|j: int| 0 <= j < files.len() ==> (r.1@.contains(#[trigger] files@[j]) == !kept(old, *stale, files@[j])),
        forall|k: int| 0 <= k < r.1.len() ==> files@.contains(#[trigger] r.1@[k]),
        once_each(r.1@),
)]
fn keep_unnamed(
    old: HashMap<PathBuf, Arc<Parsed>>,
    files: &[PathBuf],
    stale: &HashSet<PathBuf>,
) -> (HashMap<PathBuf, Arc<Parsed>>, Vec<PathBuf>) {
    proof_decl! { let ghost start = old; }
    let mut old = old;
    let mut cache = cache_new(files.len());
    let mut missing: Vec<PathBuf> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= files.len(),
            once_each(files@),
            forall|j: int| i <= j < files.len() ==> #[trigger] index::parse_of(old, files@[j]) == index::parse_of(start, files@[j]),
            forall|j: int| 0 <= j < i ==> #[trigger] index::parse_of(cache, files@[j]) == if kept(
                start,
                *stale,
                files@[j],
            ) {
                index::parse_of(start, files@[j])
            } else {
                None
            },
            forall|p: PathBuf| !files@.take(i as int).contains(p) ==> #[trigger] index::parse_of(cache, p) is None,
            forall|j: int| 0 <= j < i ==> (missing@.contains(#[trigger] files@[j]) == !kept(start, *stale, files@[j])),
            forall|k: int| 0 <= k < missing.len() ==> files@.take(i as int).contains(#[trigger] missing@[k]),
            once_each(missing@),
        decreases files.len() - i,
    ))]
    while i < files.len() {
        let path = &files[i];
        proof_decl! { let ghost before = missing@; }
        proof_decl! { let ghost cache_before = cache; }
        let mut keep = false;
        #[expect(clippy::collapsible_if, reason = "Verus reads no `let` chain")]
        if !set_contains(stale, path) {
            if let Some((key, parse)) = cache_take(&mut old, path) {
                cache_insert(&mut cache, key, parse);
                keep = true;
            }
        }
        if !keep {
            missing.push(clone_path(path));
        }
        proof! {
            assert(files@.take(i + 1) =~= files@.take(i as int).push(*path));
            assert(files@[i as int] == *path);
            // Nothing before `i` is `path`: each file once.
            assert forall|j: int| 0 <= j < i implies #[trigger] files@[j] != *path by {}
            assert(!files@.take(i as int).contains(*path)) by {
                if files@.take(i as int).contains(*path) {
                    let k = choose|k: int| 0 <= k < i && files@.take(i as int)[k] == *path;
                    assert(files@[k] == *path);
                }
            }
            assert forall|j: int| 0 <= j < i + 1 implies (missing@.contains(#[trigger] files@[j]) == !kept(
                start,
                *stale,
                files@[j],
            )) by {
                if j < i {
                    if keep {
                        assert(missing@ == before);
                    } else {
                        assert(missing@ == before.push(*path));
                        if before.contains(files@[j]) {
                            let k = choose|k: int| 0 <= k < before.len() && before[k] == files@[j];
                            assert(missing@[k] == files@[j]);
                        }
                        if missing@.contains(files@[j]) {
                            let k = choose|k: int| 0 <= k < missing@.len() && missing@[k] == files@[j];
                            if k < before.len() {
                                assert(before[k] == files@[j]);
                            } else {
                                assert(files@[j] != *path);
                            }
                        }
                    }
                } else {
                    if keep {
                        assert(missing@ == before);
                        assert(!before.contains(*path)) by {
                            if before.contains(*path) {
                                let k = choose|k: int| 0 <= k < before.len() && before[k] == *path;
                                assert(files@.take(i as int).contains(before[k]));
                            }
                        }
                    } else {
                        assert(missing@[before.len() as int] == *path);
                    }
                }
            }
            assert forall|k: int| 0 <= k < missing.len() implies files@.take(i + 1).contains(
                #[trigger] missing@[k],
            ) by {
                if k < before.len() {
                    assert(missing@[k] == before[k]);
                    let q = before[k];
                    assert(files@.take(i as int).contains(q));
                    let m = choose|m: int| 0 <= m < i && files@.take(i as int)[m] == q;
                    assert(files@.take(i + 1)[m] == q);
                } else {
                    assert(files@.take(i + 1)[i as int] == *path);
                }
            }
            if !keep {
                assert forall|a: int, b: int| 0 <= a < b < missing.len() implies #[trigger] missing@[a]
                    != #[trigger] missing@[b] by {
                    if b == before.len() {
                        assert(files@.take(i as int).contains(before[a]));
                    }
                }
            }
            assert forall|p: PathBuf| !files@.take(i + 1).contains(p) implies #[trigger] index::parse_of(
                cache,
                p,
            ) is None by {
                assert(files@.take(i + 1)[i as int] == *path);
                assert(p != *path);
                if files@.take(i as int).contains(p) {
                    let m = choose|m: int| 0 <= m < i && files@.take(i as int)[m] == p;
                    assert(files@.take(i + 1)[m] == p);
                }
            }
            assert forall|j: int| i + 1 <= j < files.len() implies #[trigger] index::parse_of(
                old,
                files@[j],
            ) == index::parse_of(start, files@[j]) by {
                assert(files@[j] != *path);
            }
        }
        i += 1;
    }
    proof! {
        assert(files@.take(files.len() as int) =~= files@);
    }
    (cache, missing)
}

/// The fresh parses taken into the cache: each `(path, parse)` of `fresh`
/// (each path once) bound, every other path as it was.
#[verus_spec(
    requires
        forall|a: int, b: int| 0 <= a < b < fresh.len() ==> #[trigger] fresh@[a].0 != #[trigger] fresh@[b].0,
    ensures
        forall|k: int| 0 <= k < fresh.len() ==> #[trigger] index::parse_of(*final(cache), fresh@[k].0) == Some(fresh@[k].1),
        forall|p: PathBuf| (forall|k: int| 0 <= k < fresh.len() ==> #[trigger] fresh@[k].0 != p) ==> #[trigger] index::parse_of(*final(cache), p) == index::parse_of(*old(cache), p),
)]
fn take_in_fresh(cache: &mut HashMap<PathBuf, Arc<Parsed>>, fresh: Vec<(PathBuf, Arc<Parsed>)>) {
    proof_decl! { let ghost all = fresh@; }
    proof_decl! { let ghost start = *cache; }
    let mut fresh = fresh;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fresh@ == all.take(fresh.len() as int),
            fresh.len() <= all.len(),
            forall|a: int, b: int| 0 <= a < b < all.len() ==> #[trigger] all[a].0 != #[trigger] all[b].0,
            forall|k: int| fresh.len() <= k < all.len() ==> #[trigger] index::parse_of(*cache, all[k].0) == Some(all[k].1),
            forall|p: PathBuf| (forall|k: int| fresh.len() <= k < all.len() ==> #[trigger] all[k].0 != p) ==> #[trigger] index::parse_of(*cache, p) == index::parse_of(start, p),
        decreases fresh.len(),
    ))]
    while !fresh.is_empty() {
        proof_decl! { let ghost n = fresh.len() as int; }
        if let Some((path, parse)) = fresh.pop() {
            proof! {
                assert(all[n - 1] == (path, parse));
            }
            cache_insert(cache, path, parse);
            proof! {
                assert(fresh@ =~= all.take(n - 1));
                assert forall|k: int| n - 1 <= k < all.len() implies #[trigger] index::parse_of(*cache, all[k].0) == Some(all[k].1) by {
                    if k > n - 1 {
                        assert(all[k].0 != all[n - 1].0);
                    }
                }
            };
        }
    }
}

/// Whether the file's bytes could not be read.
fn unread(parsed: &Parsed) -> bool {
    matches!(parsed, Parsed::Failed(failure) if failure.kind == load::FailureKind::Unreadable)
}

/// Reads and parses `paths` in parallel, each exactly once.
fn read_and_parse(fs: &dyn FileSystem, paths: &[PathBuf]) -> Vec<(PathBuf, Arc<Parsed>)> {
    paths
        .par_iter()
        .map(|path| {
            // A listed file that is not there was removed since; a link to
            // nothing says it is one.
            let parsed = match fs.read_if_present(path) {
                Ok(Some(bytes)) => load::parse(&bytes),
                Ok(None) => load::unreadable(&std::io::ErrorKind::NotFound.into()),
                Err(error) => load::unreadable(&error),
            };
            (path.clone(), Arc::new(parsed))
        })
        .collect()
}

// Which cached files a change names (#2630). A path is its components
// (`components_of`, abstract: `Path::components`), and a path is at or under
// another when the other's components start its own (`Path::starts_with`).
// The predicates `stale` and `stale_under` test each cached file with are
// proved; the sets they gather (`named`) are proved equal, the fast path
// included, given that no cached file is under another (`no_nesting`: the
// listing holds files only, `discover`). Trusted: docs/internal/proofs.md.
/// `Path::starts_with`, as `under`.
#[verus_verify(external_body)]
#[expect(
    clippy::ptr_arg,
    reason = "the model is over `PathBuf`, what the cache keys"
)]
#[verus_spec(r => ensures r == under(*path, *base))]
fn starts_with(path: &PathBuf, base: &PathBuf) -> bool {
    path.starts_with(base)
}

/// Whether `path` is under one of `paths`.
#[verus_spec(r => ensures r == under_any(*path, paths@))]
fn is_under_any(path: &PathBuf, paths: &[&PathBuf]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= paths.len(),
            forall|j: int| 0 <= j < i ==> !under(*path, *#[trigger] paths@[j]),
        decreases paths.len() - i,
    ))]
    while i < paths.len() {
        if starts_with(path, paths[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the cached file `cached`, a symbolic link to `target` when it is
/// one, is named by `paths`: `stale_under`'s test of each cached file, each
/// path asked of the file, then of its target.
#[expect(clippy::collapsible_if, reason = "Verus reads no `if let` chain")]
#[verus_spec(r =>
    ensures
        r == named_by(
            *cached,
            match target {
                Some(t) => Some(*t),
                None => None,
            },
            paths@,
        ),
)]
fn is_named_by(cached: &PathBuf, target: Option<&PathBuf>, paths: &[&PathBuf]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= paths.len(),
            forall|j: int|
                0 <= j < i ==> !under(*cached, *#[trigger] paths@[j]) && (target is None || !under(
                    *target->Some_0,
                    *paths@[j],
                )),
        decreases paths.len() - i,
    ))]
    while i < paths.len() {
        if starts_with(cached, paths[i]) {
            return true;
        }
        if let Some(target) = target {
            if starts_with(target, paths[i]) {
                return true;
            }
        }
        i += 1;
    }
    false
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// A set of paths (`HashSet<PathBuf>`) holds `path`.
pub uninterp spec fn set_has(set: HashSet<PathBuf>, path: PathBuf) -> bool;

/// What reading `path` gives now: the parse a full load takes in.
pub uninterp spec fn read_now(path: PathBuf) -> Arc<Parsed>;

/// Every file of `scans` is in `files`.
pub open spec fn covers(scans: Seq<FamilyScan>, files: Seq<PathBuf>) -> bool {
    forall|s: int, i: int|
        0 <= s < scans.len() && 0 <= i < index::scan_files(scans[s]).len() ==> files.contains(
            #[trigger] index::scan_files(scans[s])[i],
        )
}

/// No file is in `files` twice.
pub open spec fn once_each(files: Seq<PathBuf>) -> bool {
    forall|a: int, b: int| 0 <= a < b < files.len() ==> #[trigger] files[a] != #[trigger] files[b]
}

/// A refresh keeps `path`'s cached parse: the cache holds it and no change
/// names it.
pub open spec fn kept(
    old: HashMap<PathBuf, Arc<Parsed>>,
    stale: HashSet<PathBuf>,
    path: PathBuf,
) -> bool {
    index::parse_of(old, path) is Some && !set_has(stale, path)
}

/// A refresh's cache agrees with a full load's on every listed file, so
/// `index::ingest_all` folds both into the same index (the discovery order
/// is the same). A refresh lists `files` (`listed`: `covers`, `once_each`),
/// keeps the unnamed cached parses of `old` in `cache` and lists the rest in
/// `missing` (`keep_unnamed`'s contract), reads `missing` (`fresh`: what
/// reading each gives now, `read_and_parse`) and takes it in
/// (`take_in_fresh`'s contract). A full load is the same from an empty
/// cache: every listed file read now. The one hypothesis beyond the
/// kernels' contracts is the host's: every parse a refresh keeps is what
/// reading its file gives now (a change names every file whose content
/// changed).
pub proof fn lemma_refresh_is_full_load(
    scans: Seq<FamilyScan>,
    files: Seq<PathBuf>,
    old: HashMap<PathBuf, Arc<Parsed>>,
    stale: HashSet<PathBuf>,
    cache: HashMap<PathBuf, Arc<Parsed>>,
    missing: Seq<PathBuf>,
    fresh: Seq<(PathBuf, Arc<Parsed>)>,
    refreshed: HashMap<PathBuf, Arc<Parsed>>,
    full: HashMap<PathBuf, Arc<Parsed>>,
)
    requires
        covers(scans, files),
        // `keep_unnamed`.
        forall|j: int|
            0 <= j < files.len() ==> #[trigger] index::parse_of(cache, files[j]) == if kept(
                old,
                stale,
                files[j],
            ) {
                index::parse_of(old, files[j])
            } else {
                None
            },
        forall|j: int|
            0 <= j < files.len() ==> (missing.contains(#[trigger] files[j]) == !kept(
                old,
                stale,
                files[j],
            )),
        // `read_and_parse`.
        fresh.len() == missing.len(),
        forall|k: int|
            0 <= k < fresh.len() ==> #[trigger] fresh[k] == (missing[k], read_now(missing[k])),
        // `take_in_fresh`.
        forall|k: int|
            0 <= k < fresh.len() ==> #[trigger] index::parse_of(refreshed, fresh[k].0) == Some(
                fresh[k].1,
            ),
        forall|p: PathBuf|
            (forall|k: int| 0 <= k < fresh.len() ==> #[trigger] fresh[k].0 != p)
                ==> #[trigger] index::parse_of(refreshed, p) == index::parse_of(cache, p),
        // A full load: every listed file read now.
        forall|j: int|
            0 <= j < files.len() ==> #[trigger] index::parse_of(full, files[j]) == Some(
                read_now(files[j]),
            ),
        // The host contract.
        forall|j: int|
            0 <= j < files.len() && kept(old, stale, #[trigger] files[j]) ==> index::parse_of(
                old,
                files[j],
            ) == Some(read_now(files[j])),
    ensures
        forall|j: int|
            0 <= j < files.len() ==> #[trigger] index::parse_of(refreshed, files[j])
                == index::parse_of(full, files[j]),
        index::discovery_order(scans, refreshed) == index::discovery_order(scans, full),
{
    assert forall|j: int| 0 <= j < files.len() implies #[trigger] index::parse_of(
        refreshed,
        files[j],
    ) == index::parse_of(full, files[j]) by {
        let f = files[j];
        if kept(old, stale, f) {
            assert(!missing.contains(f));
            assert forall|k: int| 0 <= k < fresh.len() implies #[trigger] fresh[k].0 != f by {
                assert(fresh[k].0 == missing[k]);
            }
            assert(index::parse_of(refreshed, f) == index::parse_of(cache, f));
        } else {
            assert(missing.contains(f));
            let k = choose|k: int| 0 <= k < missing.len() && missing[k] == f;
            assert(fresh[k] == (missing[k], read_now(missing[k])));
            assert(index::parse_of(refreshed, fresh[k].0) == Some(fresh[k].1));
        }
    }
    assert forall|s: int, i: int|
        0 <= s < scans.len() && 0 <= i < index::scan_files(scans[s]).len() implies index::parse_of(
        refreshed,
        #[trigger] index::scan_files(scans[s])[i],
    ) == index::parse_of(full, index::scan_files(scans[s])[i]) by {
        let q = index::scan_files(scans[s])[i];
        assert(files.contains(q));
        let j = choose|j: int| 0 <= j < files.len() && files[j] == q;
        assert(index::parse_of(refreshed, files[j]) == index::parse_of(full, files[j]));
    }
    index::lemma_discovery_order_agrees(scans, refreshed, full);
}

/// A path's components, `Path::components`.
pub uninterp spec fn components_of(path: PathBuf) -> Seq<Seq<u8>>;

/// `path` is `base` or under it: `base`'s components start `path`'s
/// (`Path::starts_with`).
pub open spec fn under(path: PathBuf, base: PathBuf) -> bool {
    components_of(base).is_prefix_of(components_of(path))
}

/// `path` is under one of `paths`.
pub open spec fn under_any(path: PathBuf, paths: Seq<&PathBuf>) -> bool {
    exists|i: int| 0 <= i < paths.len() && under(path, *#[trigger] paths[i])
}

/// The cached file `cached` (a symbolic link to `target`, when it is one) is
/// named by `paths`: it, or what it points at, is at or under one of them.
pub open spec fn named_by(cached: PathBuf, target: Option<PathBuf>, paths: Seq<&PathBuf>) -> bool {
    under_any(cached, paths) || (target is Some && under_any(target->Some_0, paths))
}

// ---- The sets: the cached files a change names. ----
/// The cached files `forms` name: each at or under a form, and each symbolic
/// link whose target is (`links` maps a link to its target).
pub open spec fn named(
    cached: Set<PathBuf>,
    links: Map<PathBuf, PathBuf>,
    forms: Set<PathBuf>,
) -> Set<PathBuf> {
    cached.filter(
        |c: PathBuf|
            exists|f: PathBuf|
                #![trigger forms.contains(f)]
                forms.contains(f) && (under(c, f) || (links.contains_key(c) && under(links[c], f))),
    )
}

/// What `stale` gathers: the forms the cache holds and the cached links to
/// a path under one of them; then, for the other forms, every cached file
/// `stale_under` finds.
pub open spec fn gathered(
    cached: Set<PathBuf>,
    links: Map<PathBuf, PathBuf>,
    forms: Set<PathBuf>,
) -> Set<PathBuf> {
    let held = forms.intersect(cached);
    let other = forms.difference(cached);
    held.union(
        cached.filter(
            |l: PathBuf|
                links.contains_key(l) && exists|f: PathBuf|
                    #![trigger held.contains(f)]
                    held.contains(f) && under(links[l], f),
        ),
    ).union(named(cached, links, other))
}

/// No cached file is under another: the listing holds files only, and
/// nothing is under a file but itself.
pub open spec fn no_nesting(cached: Set<PathBuf>) -> bool {
    forall|a: PathBuf, b: PathBuf|
        #![trigger cached.contains(a), cached.contains(b)]
        cached.contains(a) && cached.contains(b) && under(a, b) ==> a == b
}

/// `stale`'s fast path is exact: a form the cache holds names itself and
/// the links to a path under it, and no other cached file, so what `stale`
/// gathers is every cached file the forms name.
pub proof fn lemma_gathered_is_named(
    cached: Set<PathBuf>,
    links: Map<PathBuf, PathBuf>,
    forms: Set<PathBuf>,
)
    requires
        no_nesting(cached),
    ensures
        gathered(cached, links, forms) == named(cached, links, forms),
{
    let held = forms.intersect(cached);
    let other = forms.difference(cached);
    assert forall|c: PathBuf| #[trigger]
        gathered(cached, links, forms).contains(c) == named(cached, links, forms).contains(c) by {
        if held.contains(c) {
            // A form is at itself.
            assert(components_of(c).is_prefix_of(components_of(c)));
            assert(under(c, c));
            assert(forms.contains(c));
        }
        if named(cached, links, forms).contains(c) {
            let f = choose|f: PathBuf|
                #![trigger forms.contains(f)]
                forms.contains(f) && (under(c, f) || (links.contains_key(c) && under(links[c], f)));
            if cached.contains(f) {
                assert(held.contains(f));
                if under(c, f) {
                    assert(c == f);
                }
            } else {
                assert(other.contains(f));
            }
        }
    }
    assert(gathered(cached, links, forms) =~= named(cached, links, forms));
}

} // verus!

impl Workspace {
    /// Opens the workspace `options` place, reading through `fs`.
    ///
    /// # Errors
    ///
    /// The configuration does not resolve ([`ConfigError`]).
    ///
    /// While a host keeps workspaces warm ([`crate::session::activate`],
    /// `opentide serve`), a workspace on the disk comes from the session,
    /// brought up to date.
    pub fn open(fs: Arc<dyn FileSystem>, options: Options) -> Result<Self, OpenError> {
        if let Some(opened) = crate::session::open_global(&fs, &options) {
            return opened;
        }
        Self::open_observed(fs, options, |_, _| {})
    }

    /// Opens the workspace without a session; `resolved` sees the
    /// configuration once it resolves, before any object file is read.
    pub(crate) fn open_observed(
        fs: Arc<dyn FileSystem>,
        options: Options,
        resolved: impl FnOnce(&dyn FileSystem, &Configuration),
    ) -> Result<Self, OpenError> {
        let roots = root::resolve(fs.as_ref(), &options.roots);
        let config = config::load(fs.as_ref(), &roots)?;
        resolved(fs.as_ref(), &config);
        let mut workspace = Self {
            read_base: None,
            stats: Stats {
                config_resolutions: 1,
                config_files_read: config.files_read,
                ..Stats::default()
            },
            fs,
            options,
            roots,
            config: Arc::new(config),
            parsed: HashMap::new(),
            links: HashMap::new(),
            scans: Arc::new(Vec::new()),
            lint_records: Arc::default(),
            index: Arc::new(Index::default()),
            validate_vocabularies: Arc::default(),
            duplicate_ids: Arc::default(),
            name_groups: Arc::default(),
        };
        workspace.refresh(&HashSet::new());
        Ok(workspace)
    }

    /// Opens the workspace this process is in, on disk ([`crate::OsFs`]):
    /// `repo` is the `--repo` flag.
    ///
    /// # Errors
    ///
    /// The working directory cannot be read, or the configuration does not
    /// resolve.
    pub fn open_os(
        repo: Option<PathBuf>,
    ) -> Result<Self, Box<dyn std::error::Error + Send + Sync>> {
        let roots = RootOptions::from_env(repo)?;
        Ok(Self::open(Arc::new(crate::fs::OsFs), Options { roots })?)
    }

    /// Lists the object folders, parses what the cache does not hold (and
    /// what `stale` names), drops what is no longer listed, and assembles the
    /// index.
    fn refresh(&mut self, stale: &HashSet<PathBuf>) -> Vec<PathBuf> {
        self.scans = Arc::new(scan_all(self.fs.as_ref(), &self.config));
        self.lint_records.forget_listing();
        let scans = Arc::clone(&self.scans);
        // The listing, the cache kept over it and the files to read again,
        // and the fresh parses taken in: each a proved kernel, and together a
        // full load's cache on every listed file (`lemma_refresh_is_full_load`).
        let files = listed(&scans);
        // A file that could not be read is read again: what stopped it (a
        // link's missing target) may be a path no change names.
        let mut stale = stale.clone();
        stale.extend(
            self.parsed
                .iter()
                .filter(|(_, parsed)| unread(parsed))
                .map(|(path, _)| path.clone()),
        );
        let (cache, missing) = keep_unnamed(std::mem::take(&mut self.parsed), &files, &stale);
        self.parsed = cache;
        let fresh = read_and_parse(self.fs.as_ref(), &missing);
        self.stats.file_reads += fresh.len();
        self.stats.parses += fresh.len();
        take_in_fresh(&mut self.parsed, fresh);
        self.links = scans
            .iter()
            .filter_map(|scan| scan.scan.as_ref().ok())
            .flat_map(|scan| scan.links.iter())
            .map(|link| (link.clone(), self.fs.resolve(link)))
            .collect();
        self.assemble_index();
        missing
    }

    /// Assembles the index from the last listing and the parses.
    fn assemble_index(&mut self) {
        // Messages show paths from the working directory, both resolved, as
        // `shown_path` compares them (links, `\\?\` on Windows, `/private`).
        let display_base = self.fs.resolve(&self.options.roots.cwd);
        self.index = Arc::new(index::assemble(
            &self.config.families,
            &self.scans,
            &self.parsed,
            &display_base,
        ));
    }

    /// Reads again the files `stale` names, on an edit of their content
    /// alone: the listing is the last one, and `parsed` holds each file it
    /// lists and nothing else (each refresh reads every listed file it does
    /// not hold, a file it cannot read included), so nothing else is read or
    /// dropped. Listing and hashing every file again made a third of an
    /// edit's cost at 5,000 objects (#2122).
    ///
    /// When each file stays the object it was ([`Index::replacements`]) and
    /// nothing else holds the index, the new documents are put in place in
    /// it, and the invalidation is returned: assembling the index again from
    /// every parse, and dropping the old one, made most of what remained of
    /// an edit's bookkeeping (#2122). Otherwise the new parses are in the
    /// cache, the index is still the one before the edit, and the files read
    /// are returned for the caller to assemble it again.
    fn reread_in_place(&mut self, stale: &HashSet<PathBuf>) -> Result<Invalidation, Vec<PathBuf>> {
        let paths: Vec<PathBuf> = stale
            .iter()
            .filter(|path| self.parsed.contains_key(*path))
            .cloned()
            .collect();
        let fresh = read_and_parse(self.fs.as_ref(), &paths);
        self.stats.file_reads += fresh.len();
        self.stats.parses += fresh.len();
        let replacements = fresh
            .iter()
            .map(|(path, after)| {
                let before = self.parsed.get(path)?;
                Some((path.as_path(), before.as_ref(), after.as_ref()))
            })
            .collect::<Option<Vec<_>>>()
            .and_then(|edits| self.index.replacements(&edits));
        let Some(replacements) = replacements.filter(|_| Arc::get_mut(&mut self.index).is_some())
        else {
            self.parsed.extend(fresh);
            return Err(paths);
        };
        // The objects of these files are the ones the replacements name: each
        // file is the object it was, so no object is looked for by its path
        // (every object's path compared with the files read made a third of
        // an edit's bookkeeping left at 5,000 objects, #2122).
        let named: Vec<(String, String)> = replacements
            .iter()
            .map(|replacement| {
                let (family, uuid) = replacement.object();
                (family.to_owned(), uuid.to_owned())
            })
            .collect();
        let edited = Edited::Named {
            paths: stale,
            objects: &named,
        };
        // What the other objects' checks read of these files, before.
        let identity = identity_facts(&self.index, &edited);
        // An edit that keeps an object's identity can still change the UUID
        // `id_rows` lists: a file with a top-level `uuid` is the object that
        // names, and its `metadata.uuid` is the row.
        let uuid_rows_changed = fresh.iter().any(|(path, after)| {
            self.parsed
                .get(path)
                .map(|before| crate::validate::metadata_uuid_text(before))
                != Some(crate::validate::metadata_uuid_text(after))
        });
        if uuid_rows_changed {
            self.duplicate_ids = Arc::default();
            // The suffix of a stem that collides is the `metadata.uuid`'s.
            self.lint_records.forget_stems();
        }
        let replaced = Arc::get_mut(&mut self.index)
            .map(|index| index.replace(replacements))
            .unwrap_or_default();
        self.parsed.extend(fresh);
        // Each file is the object it was, in an index with no UUID used
        // twice: what `needs_every_check` asks is false.
        let identity_after = identity_facts(&self.index, &edited);
        let identity_changed = identity != identity_after;
        let renamed = if identity_changed && differ_in_names_alone(&identity, &identity_after) {
            self.rename(&named, stale)
        } else {
            None
        };
        if identity_changed && renamed.is_none() {
            self.lint_records.forget_stems();
            self.validate_vocabularies = Arc::default();
            self.duplicate_ids = Arc::default();
        }
        // The objects and signals are the ones before, and so are the
        // references but for the ones the replaced documents wrote.
        let mut affected = affected(&self.index, &self.index, &edited);
        for reference in replaced {
            // The object a reference names in any case is the one affected.
            affected.extend(self.index.canonical(&reference.target).map(str::to_owned));
            affected.insert(reference.target);
        }
        let mut changed = paths;
        changed.sort();
        Ok(Invalidation {
            full: false,
            configuration: false,
            reparsed: changed.clone(),
            affected,
            changed,
            identity_changed,
            // The caller compares what the cross-rule checks read.
            crossed: Crossed::Nothing,
            renamed,
        })
    }

    /// The objects `named` (family and UUID) have other names and are
    /// otherwise the objects they were: puts the names in what the workspace
    /// keeps of every object, in place of making it again from each of them.
    /// `None`, with nothing left to trust in it, when it cannot: another file
    /// has a UUID of one of `files`, theirs (each is told of the other by
    /// name), one of `files` is displaced by another (it is no object, and
    /// `named` does not say its name changed), a clone shares what is kept, or
    /// no run made it yet.
    fn rename(&mut self, named: &[(String, String)], files: &HashSet<PathBuf>) -> Option<Renamed> {
        if Arc::get_mut(&mut self.lint_records).is_none()
            || self.has_duplicate_ids() && crate::validate::share_an_id(&self.index, files)
            || self
                .index
                .duplicates
                .iter()
                .any(|displaced| files.contains(&displaced.path))
        {
            return None;
        }
        let mut renamed = Renamed::default();
        for (family, uuid) in named {
            let object = self.index.get(family, uuid)?;
            let name = object.root().and_then(|root| root.get("name"));
            renamed
                .restemmed
                .extend(self.restemmed(&object.path, name)?);
            Arc::get_mut(&mut self.validate_vocabularies)?
                .get_mut()?
                .rename(family, uuid, crate::validate::objects::object_name(object));
        }
        renamed.restemmed.sort();
        renamed.restemmed.dedup();
        Some(renamed)
    }

    /// The options it was opened with.
    pub fn options(&self) -> &Options {
        &self.options
    }

    /// The working directory the workspace was opened from.
    pub fn cwd(&self) -> &Path {
        &self.options.roots.cwd
    }

    /// Where the repository root and the detection workspace are.
    pub fn roots(&self) -> &Roots {
        &self.roots
    }

    /// The host's reader of the merge base with the default branch, for a
    /// caller that gives `validate` no
    /// [`CompileCheck`](crate::validate::CompileCheck) (the language server):
    /// an exclusion's longest lifetime is then judged as on the command line.
    pub fn set_read_base(&mut self, read: Option<crate::validate::ReadBase>) {
        self.read_base = read;
    }

    /// What one run judges an exclusion's lifetime against, read by `given`,
    /// else by the host's reader ([`set_read_base`](Self::set_read_base)).
    pub(crate) fn lifetime_base(
        &self,
        given: Option<crate::validate::ReadBase>,
    ) -> crate::validate::lifetime::Base {
        crate::validate::lifetime::Base::new(given.or(self.read_base), self.root())
    }

    /// The workspace's folder.
    pub fn root(&self) -> &Path {
        &self.roots.workspace
    }

    /// The configuration, resolved once and shared.
    pub fn configuration(&self) -> &Arc<Configuration> {
        &self.config
    }

    /// Whether the configuration files, read now, merge to another
    /// configuration than the one this workspace holds (or no longer merge).
    /// Reads the configuration folders only: an
    /// [`invalidate`](Self::invalidate) of them lists and indexes every
    /// object again (#2458), which a host that cannot be told what changed
    /// asks this before it names them. The trees are compared, not their
    /// JSON: a JSON object has no key order, but `[metaschemas]`' order is
    /// the order of the families.
    #[must_use]
    pub fn configuration_changed(&self) -> bool {
        !config::resolve_only(self.fs.as_ref(), &self.roots).is_ok_and(|now| {
            let then = &self.config.resolved;
            now.tree == then.tree && now.sysdig_rule_sources == then.sysdig_rule_sources
        })
    }

    /// Drops the index and the parsed files, and with them each node tree the
    /// caller does not hold, for a run that reads no more of them
    /// ([`Workspace::validate_releasing`]).
    pub(crate) fn release_documents(&mut self) {
        self.parsed = HashMap::new();
        self.index = Arc::new(Index::default());
        // What was worked out from the index goes with it: a later read
        // works it out again from the (empty) index, never from the objects
        // released.
        self.validate_vocabularies = Arc::default();
        self.duplicate_ids = Arc::default();
        self.name_groups = Arc::default();
        self.lint_records = Arc::default();
    }

    /// The objects loaded from the object folders, and the files that did
    /// not load.
    pub fn index(&self) -> &Arc<Index> {
        &self.index
    }

    /// The bundled vocabularies and the vocabulary of each family's objects,
    /// as `validate` checks objects against them: made on the first run that
    /// asks, and kept until an invalidation changes an object's UUID, family
    /// or name (`identity_changed`), the configuration, or the whole
    /// workspace. A keystroke's run made them again from every object, a
    /// sixth of its time at 5,000 objects (#2122).
    pub(crate) fn validate_vocabularies(&self) -> Vocabularies {
        self.validate_vocabularies
            .get_or_init(|| {
                crate::validate::objects::with_object_vocabularies(
                    &self.index,
                    Vocabularies::bundled(),
                )
            })
            .clone()
    }

    /// The workspace's rules grouped by the Graylog titles, Exabeam names and
    /// Google SecOps rule names the cross-rule checks compare: made on the
    /// first run that checks a rule, and kept until an invalidation changes
    /// what [`names::facts`] reads of a file, which files are objects or
    /// sources (`identity_changed`), the configuration, or the whole
    /// workspace. A keystroke's run made them again from every rule, about a
    /// third of its time at 5,000 rules (#2122).
    pub(crate) fn name_groups(&self) -> &NameGroups {
        self.name_groups
            .get_or_init(|| NameGroups::new(&self.index))
    }

    /// Whether any UUID is written twice, in a file of an object or in an
    /// objective's signals: what `duplicate_id` reports. Made on the first
    /// run that asks, and kept until an invalidation changes an object's
    /// UUID, family or name (`identity_changed`), the configuration, or the
    /// whole workspace: a keystroke's run listed every file's UUID again to
    /// find none twice, a fifth of its time at 5,000 objects (#2122).
    pub(crate) fn has_duplicate_ids(&self) -> bool {
        *self
            .duplicate_ids
            .get_or_init(|| crate::validate::has_duplicate_ids(&self.index))
    }

    /// Which other rules read something of the files `edited` that is not what
    /// it was, `before` being [`name_facts`] of them then.
    fn crossed(
        &self,
        before: &BTreeMap<PathBuf, Option<names::Facts>>,
        edited: &HashSet<PathBuf>,
    ) -> Crossed {
        let after = name_facts(&self.parsed, edited);
        if *before == after {
            return Crossed::Nothing;
        }
        let mut changed: Vec<&names::Facts> = Vec::new();
        for (path, now) in &after {
            match (before.get(path).and_then(Option::as_ref), now) {
                (Some(then), Some(now)) if then == now => {}
                (Some(then), Some(now)) if then.refer_alike(now) => changed.extend([then, now]),
                // A file that came or went as a rule, or that others refer to.
                _ => return Crossed::Everything,
            }
        }
        if before.len() != after.len() {
            return Crossed::Everything;
        }
        let edited = Reread::of(edited);
        let shares = |source: &&index::Source| {
            source.family == "rule"
                && !edited.contains(&source.path)
                && names::document_facts(&source.document)
                    .is_some_and(|facts| changed.iter().any(|name| name.share_a_name(&facts)))
        };
        let sources = self.index.sources.iter().filter(shares);
        Crossed::Files(sources.map(|source| source.path.clone()).collect())
    }

    /// Drops [`Self::name_groups`] unless `kept`.
    fn keep_name_groups(&mut self, kept: bool) {
        if !kept {
            self.name_groups = Arc::default();
        }
    }

    /// What loading has done so far.
    pub fn stats(&self) -> Stats {
        self.stats
    }

    /// Those of `files` the workspace holds, as it names them: the ones that
    /// loaded and the ones that did not.
    pub fn held(&self, files: &HashSet<PathBuf>) -> Vec<PathBuf> {
        let named = files.iter().filter_map(|file| {
            let (name, _) = self.parsed.get_key_value(file)?;
            Some(name.clone())
        });
        let mut held: Vec<PathBuf> = named.collect();
        held.sort();
        held
    }

    /// `file` as the index names it, and its document. `None` for a file the
    /// workspace does not hold, or that did not load.
    pub(crate) fn parse_of(
        &self,
        file: &Path,
    ) -> Option<(&PathBuf, &Arc<opentide_schema::node::Document>)> {
        let (name, parsed) = self.parsed.get_key_value(file)?;
        match parsed.as_ref() {
            Parsed::Document(document) => Some((name, document)),
            Parsed::Failed(_) => None,
        }
    }

    /// The document of `file` ([`Self::parse_of`]).
    pub(crate) fn document(&self, file: &Path) -> Option<&Arc<opentide_schema::node::Document>> {
        self.parse_of(file).map(|(_, document)| document)
    }

    /// Each object file that is a symbolic link, and what it resolves to.
    pub fn links(&self) -> &HashMap<PathBuf, PathBuf> {
        &self.links
    }

    /// The filesystem.
    pub fn fs(&self) -> &Arc<dyn FileSystem> {
        &self.fs
    }

    /// Takes `changes` into account. A path inside the workspace re-reads and
    /// re-parses only the files it names (or holds, for a folder); a path in
    /// a configuration folder resolves the configuration again; any other
    /// path, or one that contains the workspace, loads everything again, as
    /// `serve`'s `invalidate` drops every snapshot for a path that matches
    /// none (vscode-extension `docs/CONTRACTS.md`). A change that moves the
    /// workspace (a root marker created or deleted) also loads everything
    /// again. An object file that is a symbolic link is read again when
    /// the link or what it points at changes. The index is assembled again
    /// from the parses either way, and equals a full load's.
    ///
    /// # Errors
    ///
    /// The configuration no longer resolves; the workspace is then unchanged.
    pub fn invalidate(&mut self, changes: &[Change]) -> Result<Invalidation, OpenError> {
        if changes.is_empty() {
            return Ok(Invalidation::default());
        }
        let root = self.roots.workspace.clone();
        let forms = self.forms(changes);
        let configuration = self.touches_configuration(&forms);
        let outside = self.outside_configuration(&forms, &root);
        // A root marker (`.opentide/`, `objects/`) created or deleted moves the
        // workspace: everything is loaded again from the new one.
        let full = outside || root::resolve(self.fs.as_ref(), &self.options.roots) != self.roots;
        if full {
            return self.invalidate_full();
        }
        if configuration {
            let config = config::load(self.fs.as_ref(), &self.roots)?;
            self.stats.config_resolutions += 1;
            self.stats.config_files_read += config.files_read;
            self.config = Arc::new(config);
        }
        let stale = self.stale(&forms);
        // What the cross-rule checks' tables read of these files, before.
        let names = name_facts(&self.parsed, &stale);
        // The UUIDs `id_rows` lists for them: an edit that keeps an object's
        // identity (a top-level `uuid` names it) can still change these.
        let uuid_rows = uuid_row_facts(&self.parsed, &stale);
        // An edit of a file already listed lists nothing new: the folders are
        // not read again. Anything else (a folder, a file the listing does not
        // hold, one that is gone, a configuration change that may move the
        // folders) lists them again.
        let content_only = self.is_content_only(changes, &forms, configuration);
        let mut links_changed = false;
        let (before, mut reparsed) = if content_only {
            match self.reread_in_place(&stale) {
                Ok(mut invalidation) => {
                    let names_changed = names != name_facts(&self.parsed, &stale);
                    // Names alone leave which files are rules, and under which
                    // UUIDs, as they were.
                    let same_rules =
                        !invalidation.identity_changed || invalidation.renamed.is_some();
                    self.keep_name_groups(same_rules && !names_changed);
                    invalidation.crossed = self.crossed(&names, &stale);
                    return Ok(invalidation);
                }
                Err(reread) => {
                    let before = Arc::clone(&self.index);
                    self.assemble_index();
                    (before, reread)
                }
            }
        } else {
            let before = Arc::clone(&self.index);
            let links = self.links.clone();
            let reparsed = self.refresh(&stale);
            links_changed = links != self.links;
            (before, reparsed)
        };
        reparsed.sort();
        // A file read for the first time, or one whose facts changed, may
        // change the tables.
        let names_changed = names != name_facts(&self.parsed, &stale);
        let names_kept = !names_changed && reparsed.iter().all(|path| stale.contains(path));
        let before_paths = stale.clone();
        let paths: HashSet<PathBuf> = stale.into_iter().chain(reparsed.iter().cloned()).collect();
        let mut reread: Vec<PathBuf> = paths.iter().cloned().collect();
        // A file below a family's folder that came, went, or was reported
        // changed (it may be a link that points elsewhere now): none of its
        // parse was kept, but `validate`'s `nested_object_file` is on it
        // (#1777).
        let nested = nested_changed(&before, &self.index, &forms);
        reread.extend(nested.iter().cloned());
        reread.sort();
        reread.dedup();
        let edited = Edited::Files(&paths);
        let identity = identity_facts(&before, &edited);
        let identity_after = identity_facts(&self.index, &edited);
        // What the facts above cannot say, taken as a change of identity: the
        // checks of the other objects are made again, and the expected file
        // names forgotten. So is a nested file that came, went or changed, and
        // a file a link names differently now (#1777): the file the editor
        // keys its findings by may be another.
        // A file that claims another `metadata.uuid` than it did may come to
        // share it, or stop: a finding on another file.
        let unsaid = links_changed
            || !nested.is_empty()
            || uuid_rows != uuid_row_facts(&self.parsed, &paths)
            || needs_every_check(&before, &self.index, &paths);
        let identity_changed = unsaid || identity != identity_after;
        // The edit of an objective is one of these: its index is assembled
        // again whatever it changed.
        let renamed = if identity_changed
            && content_only
            && !unsaid
            && differ_in_names_alone(&identity, &identity_after)
        {
            let objects: Vec<(String, String)> = edited
                .objects(&self.index)
                .into_iter()
                .map(|object| (object.family.clone(), object.uuid.clone()))
                .collect();
            self.rename(&objects, &paths)
        } else {
            None
        };
        let identity_lost = identity_changed && renamed.is_none();
        let crossed = if configuration {
            Crossed::Everything
        } else {
            self.crossed(&names, &before_paths)
        };
        self.forget_derived(identity_lost, configuration, &uuid_rows, &paths);
        self.keep_name_groups(names_kept && !identity_lost && !configuration);
        Ok(Invalidation {
            full: false,
            configuration,
            reparsed,
            affected: affected(&before, &self.index, &edited),
            changed: reread,
            identity_changed: identity_changed || configuration,
            crossed,
            renamed,
        })
    }
}

/// The `metadata.uuid` text `id_rows` lists for each of these files that is
/// parsed.
fn uuid_row_facts(
    parsed: &HashMap<PathBuf, Arc<Parsed>>,
    paths: &HashSet<PathBuf>,
) -> HashMap<PathBuf, Option<String>> {
    paths
        .iter()
        .filter_map(|path| {
            let parsed = parsed.get(path)?;
            Some((path.clone(), crate::validate::metadata_uuid_text(parsed)))
        })
        .collect()
}

/// The nested files ([`Index::nested`]) one index lists and the other does
/// not, and those a change names (`forms`, each change's paths).
fn nested_changed(before: &Index, after: &Index, forms: &[Vec<PathBuf>]) -> Vec<PathBuf> {
    let paths = |index: &Index| -> BTreeSet<PathBuf> {
        index
            .nested
            .iter()
            .map(|nested| nested.path.clone())
            .collect()
    };
    let (before, after) = (paths(before), paths(after));
    let named = after
        .iter()
        .filter(|nested| forms.iter().flatten().any(|path| nested.starts_with(path)));
    before
        .symmetric_difference(&after)
        .chain(named)
        .cloned()
        .collect()
}

impl Workspace {
    /// Whether a change is in, or contains, a folder the configuration reads:
    /// its own, and the Sysdig tenants' snapshots, whose rules' sources it holds.
    fn touches_configuration(&self, forms: &[Vec<PathBuf>]) -> bool {
        let touches =
            |folder: &Path, path: &Path| path.starts_with(folder) || folder.starts_with(path);
        let snapshots = crate::catalogs::sysdig::folder(self.root(), "");
        // A change is compared by where its links lead.
        let linked = self.fs.resolve(&snapshots);
        forms.iter().flatten().any(|path| {
            (self.config.folders.iter())
                .chain([&snapshots, &linked])
                .any(|folder| touches(folder, path))
        })
    }

    /// Whether a change is outside the workspace, or contains its root, and
    /// is not in a configuration folder.
    fn outside_configuration(&self, forms: &[Vec<PathBuf>], root: &Path) -> bool {
        forms.iter().any(|forms| {
            let configuration_only = forms.iter().any(|path| {
                self.config
                    .folders
                    .iter()
                    .any(|folder| path.starts_with(folder))
            });
            let contains_root = forms.iter().any(|path| root.starts_with(path));
            let inside = forms.iter().any(|path| path.starts_with(root));
            !configuration_only && (contains_root || !inside)
        })
    }

    /// Loads everything again, from the workspace as it is now.
    fn invalidate_full(&mut self) -> Result<Invalidation, OpenError> {
        let before = Arc::clone(&self.index);
        // Never through a session: this is how a kept one is refreshed.
        let fresh = Self::open_observed(Arc::clone(&self.fs), self.options.clone(), |_, _| {})?;
        let stats = Stats {
            file_reads: self.stats.file_reads + fresh.stats.file_reads,
            parses: self.stats.parses + fresh.stats.parses,
            config_resolutions: self.stats.config_resolutions + 1,
            config_files_read: self.stats.config_files_read + fresh.stats.config_files_read,
        };
        let reparsed = {
            let mut files: Vec<PathBuf> = fresh.parsed.keys().cloned().collect();
            files.sort();
            files
        };
        *self = fresh;
        self.stats = stats;
        let reread = reparsed.clone();
        Ok(Invalidation {
            full: true,
            configuration: true,
            reparsed,
            affected: affected(
                &before,
                &self.index,
                &Edited::Files(&reread.iter().cloned().collect::<HashSet<PathBuf>>()),
            ),
            changed: reread,
            identity_changed: true,
            crossed: Crossed::Everything,
            renamed: None,
        })
    }

    /// Whether every change is an edit of a file already listed, so that the
    /// folders are not listed again.
    fn is_content_only(
        &self,
        changes: &[Change],
        forms: &[Vec<PathBuf>],
        configuration: bool,
    ) -> bool {
        !configuration
            && changes
                .iter()
                .all(|change| change.kind == ChangeKind::Changed)
            && forms.iter().all(|forms| {
                forms
                    .iter()
                    .any(|path| self.parsed.contains_key(path) && self.fs.is_file(path))
            })
            // Each file is the link it was, to the file it was, or no link
            // as it was (#1777): one that became or stopped being a link, or
            // points elsewhere, is listed again, which records its link.
            && forms.iter().all(|forms| match forms.as_slice() {
                [resolved, entry] => self.links.get(entry) == Some(resolved),
                [resolved] => !self.links.contains_key(resolved),
                _ => false,
            })
    }

    /// Forgets what an edit that changed an identity, the configuration or a
    /// `metadata.uuid` makes stale: the expected file names, the vocabularies
    /// and the duplicate UUIDs.
    fn forget_derived(
        &mut self,
        identity_changed: bool,
        configuration: bool,
        uuid_rows: &HashMap<PathBuf, Option<String>>,
        paths: &HashSet<PathBuf>,
    ) {
        if identity_changed {
            self.lint_records.forget_stems();
        }
        if identity_changed || configuration {
            self.validate_vocabularies = Arc::default();
        }
        // The files an edit of an objective, or one made while the index is
        // held, reads again keep their identity with another `metadata.uuid`
        // under a top-level `uuid`: compared, not reset on every edit.
        if *uuid_rows != uuid_row_facts(&self.parsed, paths) {
            self.lint_records.forget_stems();
            self.duplicate_ids = Arc::default();
        }
        if identity_changed || configuration {
            self.duplicate_ids = Arc::default();
        }
    }

    /// Each change in the two forms a cache key can take: resolved, and with
    /// only its folder resolved, as discovery names an object file that is a
    /// symbolic link.
    fn forms(&self, changes: &[Change]) -> Vec<Vec<PathBuf>> {
        changes
            .iter()
            .map(|change| {
                let absolute = self.options.roots.absolute(&change.path);
                let resolved = self.fs.resolve(&absolute);
                let lexical = fs::normalise(&absolute);
                let entry = match (lexical.parent(), lexical.file_name()) {
                    (Some(parent), Some(name)) => self.fs.resolve(parent).join(name),
                    _ => resolved.clone(),
                };
                if entry == resolved {
                    vec![resolved]
                } else {
                    vec![resolved, entry]
                }
            })
            .collect()
    }

    /// The cached files the changes' `forms` name: each cached file at or
    /// under one of them, and each one that is a symbolic link to such a
    /// path.
    ///
    /// A form the cache holds is a file of the last listing, which lists
    /// files only (`discover`), so no other cached file is under it: it names
    /// itself and the links to it, and only the other forms are compared with
    /// every cached file (`lemma_gathered_is_named`: what this gathers is
    /// every cached file the forms name, given that no cached file is under
    /// another; each file's test is `is_named_by`, proved). An edit names the file it edits, and comparing it
    /// with each of 5,000 cached paths was a tenth of what was left of a
    /// keystroke's bookkeeping (#2122).
    fn stale(&self, forms: &[Vec<PathBuf>]) -> HashSet<PathBuf> {
        let (cached, other): (Vec<&PathBuf>, Vec<&PathBuf>) = forms
            .iter()
            .flatten()
            .partition(|path| self.parsed.contains_key(*path));
        let mut stale: HashSet<PathBuf> = cached.iter().map(|path| (*path).clone()).collect();
        stale.extend(
            self.links
                .iter()
                .filter(|(link, target)| {
                    is_under_any(target, &cached) && self.parsed.contains_key(*link)
                })
                .map(|(link, _)| link.clone()),
        );
        if !other.is_empty() {
            stale.extend(self.stale_under(&other));
        }
        stale
    }

    /// Each cached file at or under one of `paths`, or a symbolic link to
    /// such a path: every cached file is compared with each of them.
    fn stale_under(&self, paths: &[&PathBuf]) -> Vec<PathBuf> {
        stale_scan_steps(self.parsed.len());
        self.parsed
            .keys()
            .filter(|cached| is_named_by(cached, self.links.get(*cached), paths))
            .cloned()
            .collect()
    }
}

thread_local! {
    /// [`stale_scan_steps`].
    static STALE_SCAN_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

thread_local! {
    /// [`object_scan_steps`].
    static OBJECT_SCAN_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts the objects an invalidation compared, by path, with the files it
/// read again on this thread: for the test that holds an edit of a file that
/// stays the object it was to none (a work count).
fn object_scan_steps(n: usize) {
    OBJECT_SCAN_STEPS.set(OBJECT_SCAN_STEPS.get() + n);
}

/// Counts the cached files an invalidation compared with the changed paths
/// on this thread: for the test that holds an edit of a cached file to none
/// (a work count).
fn stale_scan_steps(n: usize) {
    STALE_SCAN_STEPS.set(STALE_SCAN_STEPS.get() + n);
}

/// Whether an edit of the files in `paths` is anything but an ordinary edit
/// inside files that are, before and after it, objects the index holds or
/// files whose UUID a later file has too. A file the index holds as a source
/// but as neither (no UUID, a UUID that is not text, a root that is not a
/// mapping) or that failed to load, one that is in one index and not the
/// other (an added, deleted or renamed file), and an objective that shares
/// its UUID (the signals of both files are looked up by it) make findings and
/// expected file names of other files depend on it in ways the facts of
/// [`identity_facts`] do not say: the whole workspace is checked again.
fn needs_every_check(before: &Index, after: &Index, paths: &HashSet<PathBuf>) -> bool {
    let holds_source = |index: &Index, path: &Path| {
        index.sources.iter().any(|source| source.path == path)
            || index.load_errors.iter().any(|error| error.path == path)
    };
    let holds_object = |index: &Index, path: &Path| {
        index
            .objects
            .values()
            .any(|objects| objects.values().any(|object| object.path == path))
            || index
                .duplicates
                .iter()
                .any(|displaced| displaced.path == path)
    };
    let shares_an_objective = |index: &Index, path: &Path| {
        index
            .duplicates
            .iter()
            .filter(|displaced| displaced.family == "objective")
            .any(|displaced| {
                displaced.path == path
                    || index
                        .get(&displaced.family, &displaced.uuid)
                        .is_some_and(|object| object.path == path)
            })
    };
    paths.iter().any(|path| {
        holds_source(before, path) != holds_source(after, path)
            || [before, after].iter().any(|index| {
                holds_source(index, path) && !holds_object(index, path)
                    || shares_an_objective(index, path)
            })
    })
}

/// The files an invalidation read again, asked about once for each object of
/// the index. An edit reads one file again: comparing it with each object's
/// path is cheaper than hashing that path, every component of it, which made
/// these walks a third of an edit's bookkeeping at 5,000 objects (#2122). A
/// set of many files is hashed as before; the answer is the set's either way.
struct Reread<'a> {
    files: &'a HashSet<PathBuf>,
    /// The files, when they are few enough to compare one by one.
    few: Vec<crate::paths::Needle<'a>>,
}

impl<'a> Reread<'a> {
    /// How many files are compared one by one before the set is hashed.
    const COMPARED: usize = 16;

    fn of(files: &'a HashSet<PathBuf>) -> Self {
        Self {
            files,
            few: crate::paths::needles(files.iter().take(Self::COMPARED)),
        }
    }

    fn contains(&self, path: &Path) -> bool {
        if self.files.len() <= Self::COMPARED {
            crate::paths::any_is(&self.few, path)
        } else {
            self.files.contains(path)
        }
    }
}

/// What [`names::facts`] reads of each of `paths`, by path; a file the
/// cache does not hold is left out.
fn name_facts(
    parsed: &HashMap<PathBuf, Arc<Parsed>>,
    paths: &HashSet<PathBuf>,
) -> BTreeMap<PathBuf, Option<names::Facts>> {
    paths
        .iter()
        .filter_map(|path| Some((path.clone(), names::facts(parsed.get(path)?))))
        .collect()
}

/// One thing the checks of other objects read of an object
/// ([`identity_facts`]).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Fact {
    Object {
        family: String,
        uuid: String,
        name: Named,
    },
    /// The TLP an objective's signals are shared under.
    ObjectiveTlp { uuid: String, tlp: String },
    /// A file another one displaced: it has the same UUID, and the finding
    /// on the other names it.
    Duplicate {
        path: PathBuf,
        family: String,
        uuid: String,
        name: Named,
    },
    Signal {
        owner: String,
        uuid: String,
        name: String,
    },
}

/// An object's name as the checks read it. `7` and `"7"` are one name in a
/// finding's words, and lint makes a file name of the text alone.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Named {
    /// As findings write it.
    shown: String,
    /// The text the file's expected name is made of.
    filed: Option<String>,
}

impl Named {
    /// The name in `root`, shown as `unnamed` when there is none.
    fn of(root: Option<opentide_schema::tree::Node<'_>>, unnamed: &str) -> Self {
        let name = root.and_then(|root| root.get("name"));
        Self {
            shown: name.map_or_else(|| unnamed.to_owned(), |name| name.to_string()),
            filed: crate::lint::filed_name(name),
        }
    }
}

impl Fact {
    /// The fact with no name in it.
    fn unnamed(&self) -> Self {
        let mut fact = self.clone();
        match &mut fact {
            Self::Object { name, .. } | Self::Duplicate { name, .. } => *name = Named::default(),
            Self::Signal { name, .. } => name.clear(),
            Self::ObjectiveTlp { .. } => {}
        }
        fact
    }
}

type Facts = BTreeSet<Fact>;

/// Whether the same objects and signals are in both, whatever their names.
fn differ_in_names_alone(before: &Facts, after: &Facts) -> bool {
    let unnamed = |facts: &Facts| facts.iter().map(Fact::unnamed).collect::<Facts>();
    unnamed(before) == unnamed(after)
}

/// The files an invalidation read again, and the objects in them when the
/// caller knows which they are.
#[derive(Clone, Copy)]
enum Edited<'a> {
    /// Files read again: their objects are the ones whose path is one of
    /// them, found by comparing every object's path with them.
    Files(&'a HashSet<PathBuf>),
    /// Files read again, each the object it was: the objects are looked up by
    /// `(family, uuid)`, and no object's path is compared with a file's.
    Named {
        paths: &'a HashSet<PathBuf>,
        objects: &'a [(String, String)],
    },
}

impl<'a> Edited<'a> {
    /// The files read again.
    fn paths(&self) -> &'a HashSet<PathBuf> {
        match self {
            Self::Files(paths) | Self::Named { paths, .. } => paths,
        }
    }

    /// The objects of `index` in them.
    fn objects<'i>(&self, index: &'i Index) -> Vec<&'i index::Object> {
        match self {
            Self::Files(paths) => {
                let paths = Reread::of(paths);
                let mut found = Vec::new();
                for objects in index.objects.values() {
                    object_scan_steps(objects.len());
                    found.extend(
                        objects
                            .values()
                            .filter(|object| paths.contains(&object.path)),
                    );
                }
                found
            }
            Self::Named { objects, .. } => objects
                .iter()
                .filter_map(|(family, uuid)| index.get(family, uuid))
                .collect(),
        }
    }
}

/// What the other objects' checks read of the objects in the files `edited`.
fn identity_facts(index: &Index, edited: &Edited<'_>) -> Facts {
    let paths = Reread::of(edited.paths());
    let mut facts = Facts::new();
    let mut owners: HashSet<String> = HashSet::new();
    for object in edited.objects(index) {
        // The UUID its signals name it by, which is not the one it is indexed
        // under when it has two.
        owners.extend(object.root().and_then(index::owner_uuid));
        facts.insert(Fact::Object {
            family: object.family.clone(),
            uuid: object.uuid.clone(),
            name: Named::of(object.root(), &object.uuid),
        });
        // A binding's `signal_tlp` reads its owner's `metadata.tlp`: the findings of the
        // objectives that bind one of its signals change with it.
        if object.family == "objective"
            && let Some((tlp, _)) = object.root().and_then(crate::signals::tlp_of)
        {
            facts.insert(Fact::ObjectiveTlp {
                uuid: object.uuid.clone(),
                tlp: tlp.to_owned(),
            });
        }
    }
    for duplicate in index.duplicates.iter().filter(|d| paths.contains(&d.path)) {
        facts.insert(Fact::Duplicate {
            path: duplicate.path.clone(),
            family: duplicate.family.clone(),
            uuid: duplicate.uuid.clone(),
            name: Named::of(duplicate.document.root_node(), ""),
        });
    }
    for signal in index.signals.values() {
        if owners.contains(signal.owner.as_str()) {
            let name = signal
                .node
                .node()
                .get("name")
                .map_or_else(|| signal.uuid.clone(), |name| name.to_string());
            facts.insert(Fact::Signal {
                owner: signal.owner.clone(),
                uuid: signal.uuid.clone(),
                name,
            });
        }
    }
    facts
}

/// The UUIDs whose object, signal, references or duplicate findings may differ
/// between `before` and `after`, given that the files in `paths` are the ones
/// that were read again: the objects in them (in either index), the objects
/// that reference or are referenced by those, and the signals they own.
fn affected(before: &Index, after: &Index, edited: &Edited<'_>) -> BTreeSet<String> {
    let paths = Reread::of(edited.paths());
    // Each reference of an index is read: an edit made in place has one index.
    let both = [before, after];
    let indexes = if std::ptr::eq(before, after) {
        &both[..1]
    } else {
        &both[..]
    };
    let mut out: BTreeSet<String> = BTreeSet::new();
    for index in indexes {
        out.extend(edited.objects(index).into_iter().flat_map(|object| {
            // An objective's signals name it by the UUID it claims.
            let owner = (object.family == "objective")
                .then(|| object.root().and_then(index::owner_uuid))
                .flatten();
            [Some(object.uuid.clone()), owner].into_iter().flatten()
        }));
        out.extend(
            index
                .duplicates
                .iter()
                .filter(|duplicate| paths.contains(&duplicate.path))
                .map(|duplicate| duplicate.uuid.clone()),
        );
    }
    // A reference names its object in any case (RFC 0011): `out` is compared folded, and what a
    // reference adds is the object's own UUID (the reference's text too, as written).
    let folded: HashSet<String> = out
        .iter()
        .map(|uuid| index::fold_uuid(uuid).into_owned())
        .collect();
    let named = |uuid: &str| folded.contains(index::fold_uuid(uuid).as_ref());
    let mut more: Vec<String> = Vec::new();
    for index in indexes {
        more.extend(
            index
                .signals
                .values()
                .filter(|signal| out.contains(&signal.owner))
                .map(|signal| signal.uuid.clone()),
        );
        for reference in &index.references {
            if out.contains(&reference.from) {
                more.push(reference.target.clone());
                more.extend(index.canonical(&reference.target).map(str::to_owned));
            }
            if named(&reference.target) {
                more.push(reference.from.clone());
            } else if reference.kind == index::ReferenceKind::Binding
                && index
                    .signal(&reference.target)
                    .is_some_and(|signal| out.contains(&signal.owner))
            {
                // A binding names its signal in any case, and its findings are on the objective
                // that binds: the owner's TLP or definition is what they read.
                more.push(reference.from.clone());
            }
        }
    }
    out.extend(more);
    out
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::path::PathBuf;
    use std::sync::Arc;

    use super::{
        Change, Crossed, Edited, OBJECT_SCAN_STEPS, Options, STALE_SCAN_STEPS, Workspace, affected,
        identity_facts,
    };
    use crate::fs::{FileSystem, MemoryFs};
    use crate::root::RootOptions;

    /// An edit that changes nothing but a name says so, with the files whose
    /// expected file name moves, and leaves what the workspace keeps of every
    /// object as a fresh one makes it; an edit that changes more does not.
    #[test]
    fn a_change_of_name_alone_names_the_files_it_reaches() {
        let object = |n: usize, name: &str| {
            format!("name: {name}\nmetadata:\n  uuid: 00000000-0000-4000-8003-{n:012}\n")
        };
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        let path = |n: usize| PathBuf::from(format!("/ws/objects/rules/{n}.yaml"));
        for (n, name) in [(1, "One"), (2, "Two"), (3, "Three")] {
            fs.write(path(n), object(n, name));
        }
        let objective = |name: &str, signal: &str| {
            format!(
                "name: {name}\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000009\n\
                 objective:\n  signals:\n    - name: {signal}\n      \
                 uuid: 00000000-0000-4000-8004-000000000009\n"
            )
        };
        let library = "/ws/objects/objectives/nine.yaml";
        fs.write(library, objective("Nine", "Signal"));
        let open = || {
            Workspace::open(
                Arc::clone(&fs) as Arc<dyn FileSystem>,
                Options {
                    roots: RootOptions {
                        repo: Some(PathBuf::from("/ws")),
                        cwd: PathBuf::from("/ws"),
                        ..RootOptions::default()
                    },
                },
            )
            .unwrap()
        };
        let mut ws = open();
        // Before any run there is nothing kept to rename in.
        fs.write(path(1), object(1, "Uno"));
        let done = ws.invalidate(&[Change::changed(path(1))]).unwrap();
        assert!(done.identity_changed && done.renamed.is_none(), "{done:?}");

        let run = |ws: &Workspace| {
            let _ = ws.editor_lint(None, None);
            let _ = ws.has_duplicate_ids();
            format!("{:?}", ws.validate_vocabularies())
        };
        run(&ws);
        for (file, text, reached) in [
            // The first file takes the stem the second wants too, then both
            // it and the third want one, then the third leaves it.
            (path(1), object(1, "Two"), vec![path(1), path(2)]),
            (path(1), object(1, "Three"), vec![path(1), path(2), path(3)]),
            (path(3), object(3, "Four"), vec![path(3)]),
            (
                library.into(),
                objective("Ninth", "Signal"),
                vec![library.into()],
            ),
            (library.into(), objective("Ninth", "Another"), vec![]),
            (path(2), object(2, "\"\""), vec![path(2)]),
        ] {
            fs.write(&file, text.clone());
            let done = ws.invalidate(&[Change::changed(&file)]).unwrap();
            assert!(
                done.identity_changed && done.crossed == Crossed::Nothing,
                "{text}"
            );
            assert_eq!(done.renamed.map(|to| to.restemmed), Some(reached), "{text}");
            assert_eq!(run(&ws), run(&open()), "{text}");
        }
        // A UUID with the name is another object.
        fs.write(path(3), object(4, "Five"));
        let done = ws.invalidate(&[Change::changed(path(3))]).unwrap();
        assert!(done.identity_changed && done.renamed.is_none(), "{done:?}");
        run(&ws);
        // A UUID two files have is worded with the names of both.
        fs.write(path(3), object(1, "Five"));
        ws.invalidate(&[Change::changed(path(3))]).unwrap();
        run(&ws);
        fs.write(path(3), object(1, "Six"));
        let done = ws.invalidate(&[Change::changed(path(3))]).unwrap();
        assert!(done.identity_changed && done.renamed.is_none(), "{done:?}");
    }

    /// #1595: releasing the documents drops what was worked out from the
    /// index with it, so a later read works it out again from the empty
    /// index, never from the objects released.
    #[test]
    fn releasing_the_documents_forgets_what_the_index_gave() {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        let uuid = "00000000-0000-4000-8003-000000000001";
        for name in ["a", "b"] {
            fs.write(
                format!("/ws/objects/rules/{name}.yaml"),
                format!("name: {name}\nmetadata:\n  uuid: {uuid}\n"),
            );
        }
        let mut ws = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        assert!(ws.has_duplicate_ids());
        let _ = ws.validate_vocabularies();
        let _ = ws.name_groups();
        ws.release_documents();
        assert!(ws.duplicate_ids.get().is_none());
        assert!(ws.validate_vocabularies.get().is_none());
        assert!(ws.name_groups.get().is_none());
        assert!(!ws.has_duplicate_ids());
    }

    /// #2122: an edit of a file the workspace holds compares no cached path
    /// with it, and every change names the files comparing each cached path
    /// with every form of it names: a file by its path, by `..` and `//`, and
    /// from the working directory, a folder, the root, a file the cache does
    /// not hold, a nested one, several at once.
    #[test]
    fn an_edit_of_a_cached_file_compares_no_cached_path_and_names_what_the_scan_names() {
        const RULES: usize = 30;
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        for i in 0..RULES {
            fs.write(
                format!("/ws/objects/rules/r{i}.yaml"),
                format!("name: r{i}\nmetadata:\n  uuid: 00000000-0000-4000-8003-{i:012}\n"),
            );
        }
        fs.write("/ws/objects/rules/deeper/n.yaml", "name: n\n");
        let mut ws = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        for paths in [
            &["/ws/objects/rules/r0.yaml"][..],
            &["/ws/objects/rules/../rules/r1.yaml"],
            &["/ws/objects/rules//r2.yaml"],
            &["objects/rules/r3.yaml"],
            &["/ws/objects/rules/r4.yaml", "/ws/objects/rules/r5.yaml"],
            &["/ws/objects/rules/r6.yaml", "/ws/objects/rules/new.yaml"],
            &["/ws/objects/rules/new.yaml"],
            &["/ws/objects/rules/deeper/n.yaml"],
            &["/ws/objects/rules/deeper"],
            &["/ws/objects/rules"],
            &["/ws/objects/rules/r7.yaml", "/ws/objects"],
            &["/ws"],
        ] {
            let changes: Vec<Change> = paths.iter().map(Change::changed).collect();
            let forms = ws.forms(&changes);
            let every: Vec<&PathBuf> = forms.iter().flatten().collect();
            let scanned: HashSet<PathBuf> = ws.stale_under(&every).into_iter().collect();
            assert_eq!(ws.stale(&forms), scanned, "{paths:?}");
        }
        // A keystroke in a cached file.
        let r0 = "/ws/objects/rules/r0.yaml";
        fs.write(
            r0,
            "name: r0\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000000\n# typed\n",
        );
        let before = STALE_SCAN_STEPS.get();
        let done = ws.invalidate(&[Change::changed(r0)]).unwrap();
        assert_eq!(
            STALE_SCAN_STEPS.get() - before,
            0,
            "a keystroke compares no cached path"
        );
        assert_eq!(done.changed, [PathBuf::from(r0)]);
    }

    /// What an edit affects of the bindings: the objective that binds a signal of the edited
    /// objective, not one that binds another's.
    #[test]
    fn an_edit_affects_the_objectives_that_bind_its_signals_and_no_other_binding() {
        const SIGNAL: &str = "00000000-0000-4000-8004-00000000000a";
        let uuid = |i: usize| format!("00000000-0000-4000-8002-{i:012}");
        let objective = |i: usize, signals: &str| {
            format!(
                "name: o{i}\nmetadata:\n  uuid: {}\n  schema: objective::1.1\n\
                 objective:\n  signals: {signals}\n",
                uuid(i)
            )
        };
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        for (i, signals) in [
            (1, format!("[{{name: s, uuid: {SIGNAL}}}]")),
            (2, format!("[{{reuse: {SIGNAL}}}]")),
            (3, "[]".to_owned()),
        ] {
            fs.write(
                format!("/ws/objects/objectives/o{i}.yaml"),
                objective(i, &signals),
            );
        }
        let ws = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        let of = |i: usize| {
            let paths: HashSet<PathBuf> =
                [PathBuf::from(format!("/ws/objects/objectives/o{i}.yaml"))].into();
            affected(ws.index(), ws.index(), &Edited::Files(&paths))
                .into_iter()
                .collect::<Vec<_>>()
        };
        assert_eq!(of(1), [uuid(1), uuid(2), SIGNAL.to_owned()]);
        assert_eq!(of(2), [uuid(2), SIGNAL.to_owned()]);
        assert_eq!(of(3), [uuid(3)]);
    }

    /// A cached link is stale when the form names its target, and a link the cache does not
    /// hold is not, whatever it points at; a cached link to another file is left alone.
    #[test]
    fn a_cached_link_is_stale_only_when_it_points_at_a_named_file() {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        for name in ["a", "b", "c", "d"] {
            fs.write(
                format!("/ws/objects/rules/{name}.yaml"),
                format!("name: {name}\n"),
            );
        }
        let mut ws = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        let file = |name: &str| PathBuf::from(format!("/ws/objects/rules/{name}.yaml"));
        ws.links = [
            // Cached, pointing at the named file: stale.
            (file("d"), file("a")),
            // Cached, pointing elsewhere: not stale.
            (file("c"), file("b")),
            // Pointing at the named file, but not cached: not stale.
            (file("ghost"), file("a")),
        ]
        .into_iter()
        .collect();
        let forms = ws.forms(&[Change::changed(file("a"))]);
        let expected: HashSet<PathBuf> = [file("a"), file("d")].into_iter().collect();
        assert_eq!(ws.stale(&forms), expected);
    }

    /// What a run narrowed to one file reports of it, and the editor's lint of
    /// it: by code, file and message.
    fn narrowed(ws: &Workspace, path: &str) -> (Vec<String>, Vec<String>) {
        let found = ws.validate(&crate::validate::Options {
            selection: Some(&crate::validate::Selection {
                files: vec![path.to_owned()],
                ..crate::validate::Selection::default()
            }),
            ..crate::validate::Options::default()
        });
        let issues = found
            .report
            .issues
            .iter()
            .map(|issue| format!("{} {:?} {}", issue.code, issue.file_path, issue.message))
            .collect();
        let linted = ws
            .editor_lint(Some(&[PathBuf::from(path)]), None)
            .iter()
            .map(|finding| {
                format!(
                    "{:?} {}",
                    finding.diagnostic.code, finding.diagnostic.message
                )
            })
            .collect();
        (issues, linted)
    }

    /// #2458: a rule with a top-level `uuid` is the object that names, and
    /// Exabeam's name table keys it by its `metadata.uuid`. An edit that
    /// changes only the top-level `uuid` (so a duplicate ends) leaves the
    /// findings of a run narrowed to the file as a freshly opened workspace's:
    /// the finding is filed on the file the rule is, not on another that has
    /// the UUID the object had.
    #[test]
    fn exabeam_names_follow_a_top_level_uuid_edit_of_a_displaced_duplicate() {
        let uuid = |i: usize| format!("00000000-0000-4000-8003-{i:012}");
        let rule = |name: &str, top: Option<usize>, metadata: usize| {
            let top = top
                .map(|n| format!("uuid: {}\n", uuid(n)))
                .unwrap_or_default();
            format!(
                "name: {name}\n{top}metadata:\n  uuid: {}\n  schema: rule::1.1\nconfigurations:\n  exabeam:\n    enabled: true\n",
                uuid(metadata)
            )
        };
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        let (a, b, c) = (
            "/ws/objects/rules/a.yaml",
            "/ws/objects/rules/b.yaml",
            "/ws/objects/rules/c.yaml",
        );
        // a and b are one object (3); b writes another metadata.uuid, c shares it.
        fs.write(a, rule("Rule", None, 3));
        fs.write(b, rule("Rule", Some(3), 0));
        fs.write(c, rule("Rule", None, 0));
        let open = || {
            Workspace::open(
                Arc::clone(&fs) as Arc<dyn FileSystem>,
                Options {
                    roots: RootOptions {
                        repo: Some(PathBuf::from("/ws")),
                        cwd: PathBuf::from("/ws"),
                        ..RootOptions::default()
                    },
                },
            )
            .unwrap()
        };
        let mut ws = open();
        let _ = narrowed(&ws, a);
        fs.write(a, rule("Rule", Some(2), 3));
        ws.invalidate(&[Change::changed(a)]).unwrap();
        // (c shares b's `metadata.uuid`: the finding for either is filed on b.)
        for ws in [&ws, &open()] {
            for path in [a, b] {
                let found = ws.validate(&crate::validate::Options {
                    selection: Some(&crate::validate::Selection {
                        files: vec![path.to_owned()],
                        ..crate::validate::Selection::default()
                    }),
                    ..crate::validate::Options::default()
                });
                for issue in &found.report.issues {
                    if issue.code == "exabeam_name_duplicate" {
                        assert_eq!(
                            issue.file_path.as_deref(),
                            Some(std::path::Path::new(path)),
                            "a run for {path} files its finding there"
                        );
                    }
                }
            }
        }
        for path in [a, b, c] {
            assert_eq!(narrowed(&ws, path), narrowed(&open(), path), "{path}");
        }
    }

    /// #2458: an edit that removes a `metadata.uuid` under a top-level `uuid`
    /// keeps the object, and changes the suffix a colliding file name gets
    /// (`-{uuid[:8]}`, `-object` without one): the expected names a narrowed
    /// run kept are made again.
    #[test]
    fn expected_file_names_follow_an_edit_of_metadata_uuid_under_a_top_level_uuid() {
        let rule = |metadata: Option<usize>| {
            let metadata = metadata
                .map(|n| format!("  uuid: 00000000-0000-4000-8003-{n:012}\n"))
                .unwrap_or_default();
            format!(
                "name: Same\nuuid: 00000000-0000-4000-8003-000000000002\nmetadata:\n{metadata}  schema: rule::1.1\n"
            )
        };
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        let (a, b) = ("/ws/objects/rules/a.yaml", "/ws/objects/rules/b.yaml");
        fs.write(
            a,
            "name: Same\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.1\n",
        );
        fs.write(b, rule(Some(2)));
        let open = || {
            Workspace::open(
                Arc::clone(&fs) as Arc<dyn FileSystem>,
                Options {
                    roots: RootOptions {
                        repo: Some(PathBuf::from("/ws")),
                        cwd: PathBuf::from("/ws"),
                        ..RootOptions::default()
                    },
                },
            )
            .unwrap()
        };
        let names = |ws: &Workspace| -> Vec<String> {
            ws.editor_lint(Some(&[PathBuf::from(b)]), None)
                .iter()
                .map(|finding| {
                    format!(
                        "{:?} {}",
                        finding.diagnostic.code, finding.diagnostic.message
                    )
                })
                .collect()
        };
        let mut ws = open();
        let _ = names(&ws);
        for (what, metadata) in [
            ("metadata.uuid removed", None),
            ("metadata.uuid back, another", Some(3)),
        ] {
            fs.write(b, rule(metadata));
            let done = ws.invalidate(&[Change::changed(b)]).unwrap();
            assert!(!done.full, "{what}");
            assert_eq!(names(&ws), names(&open()), "{what}");
        }
    }

    /// #2122: whether a UUID is written twice is kept between runs, and every
    /// invalidation that makes or ends a duplicate (a rule's UUID written
    /// again in another file, in an objective's signals, then given back)
    /// is seen by the next run: it answers as a workspace opened afresh does,
    /// and a keystroke lists no file's UUID again.
    #[test]
    fn whether_a_uuid_is_written_twice_is_kept_and_follows_every_invalidation() {
        const RULES: usize = 12;
        let uuid = |i: usize| format!("00000000-0000-4000-8003-{i:012}");
        let rule = |i: usize, uuid_of: usize, tail: &str| {
            format!(
                "name: r{i}\nmetadata:\n  uuid: {}\n  schema: rule::1.1\n{tail}",
                uuid(uuid_of)
            )
        };
        let objective = |signal: usize| {
            format!(
                "name: o\nmetadata:\n  uuid: 00000000-0000-4000-8004-000000000001\n  schema: objective::1.0\nobjective:\n  signals:\n    - uuid: {}\n      name: s\n",
                uuid(signal)
            )
        };
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        for i in 0..RULES {
            fs.write(format!("/ws/objects/rules/r{i}.yaml"), rule(i, i, ""));
        }
        let open = || {
            Workspace::open(
                Arc::clone(&fs) as Arc<dyn FileSystem>,
                Options {
                    roots: RootOptions {
                        repo: Some(PathBuf::from("/ws")),
                        cwd: PathBuf::from("/ws"),
                        ..RootOptions::default()
                    },
                },
            )
            .unwrap()
        };
        let mut ws = open();
        assert!(!ws.has_duplicate_ids());
        let mut step = |what: &str, path: &str, text: String, expected: bool| {
            fs.write(path, text);
            ws.invalidate(&[Change::changed(path)]).unwrap();
            let fresh = open();
            assert_eq!(fresh.has_duplicate_ids(), expected, "{what}: afresh");
            assert_eq!(ws.has_duplicate_ids(), expected, "{what}: kept");
        };
        step(
            "a keystroke",
            "/ws/objects/rules/r0.yaml",
            rule(0, 0, "# typed\n"),
            false,
        );
        step(
            "r1 takes r2's UUID",
            "/ws/objects/rules/r1.yaml",
            rule(1, 2, ""),
            true,
        );
        step(
            "a keystroke in a duplicate",
            "/ws/objects/rules/r1.yaml",
            rule(1, 2, "# typed\n"),
            true,
        );
        step(
            "r1 gives it back",
            "/ws/objects/rules/r1.yaml",
            rule(1, 1, ""),
            false,
        );
        step(
            "an objective's signal uses r3's UUID",
            "/ws/objects/objectives/o.yaml",
            objective(3),
            true,
        );
        step(
            "the signal gets its own",
            "/ws/objects/objectives/o.yaml",
            objective(99),
            false,
        );
        step(
            "a new file with r4's UUID",
            "/ws/objects/rules/new.yaml",
            rule(20, 4, ""),
            true,
        );
        // The run is the narrowed one an editor makes: the finding is there.
        let found = ws.validate(&crate::validate::Options {
            selection: Some(&crate::validate::Selection {
                files: vec!["/ws/objects/rules/new.yaml".to_owned()],
                ..crate::validate::Selection::default()
            }),
            ..crate::validate::Options::default()
        });
        assert!(
            found
                .report
                .issues
                .iter()
                .any(|issue| issue.code == "duplicate_id"),
            "{:?}",
            found.report.issues
        );
    }

    /// #2122: a file with a top-level `uuid` is the object that `uuid` names,
    /// and the check lists its `metadata.uuid`: an edit of the latter keeps
    /// the object (so it is made in place) and changes the rows, which the
    /// kept answer follows, in both directions.
    #[test]
    fn an_edit_of_metadata_uuid_under_a_top_level_uuid_is_followed_too() {
        let uuid = |i: usize| format!("00000000-0000-4000-8003-{i:012}");
        let rule = |i: usize, metadata: usize| {
            format!(
                "name: r{i}\nuuid: {}\nmetadata:\n  uuid: {}\n  schema: rule::1.1\n",
                uuid(i),
                uuid(metadata)
            )
        };
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        let (r0, r2) = ("/ws/objects/rules/r0.yaml", "/ws/objects/rules/r2.yaml");
        fs.write(r0, rule(0, 1));
        fs.write(
            r2,
            format!(
                "name: r2\nmetadata:\n  uuid: {}\n  schema: rule::1.1\n",
                uuid(2)
            ),
        );
        let open = || {
            Workspace::open(
                Arc::clone(&fs) as Arc<dyn FileSystem>,
                Options {
                    roots: RootOptions {
                        repo: Some(PathBuf::from("/ws")),
                        cwd: PathBuf::from("/ws"),
                        ..RootOptions::default()
                    },
                },
            )
            .unwrap()
        };
        let mut ws = open();
        assert!(!ws.has_duplicate_ids());
        for (what, metadata, expected) in [
            ("metadata.uuid takes r2's", 2, true),
            ("a keystroke's worth of the same", 2, true),
            ("metadata.uuid gets its own again", 1, false),
        ] {
            fs.write(r0, rule(0, metadata));
            let done = ws.invalidate(&[Change::changed(r0)]).unwrap();
            assert!(!done.full, "{what}: in place");
            assert_eq!(open().has_duplicate_ids(), expected, "{what}: afresh");
            assert_eq!(ws.has_duplicate_ids(), expected, "{what}: kept");
        }
    }

    /// The kept answer follows an edit of `metadata.uuid` under a top-level
    /// `uuid` that is not made in place: one of an objective (never in place),
    /// and one made while something holds the index.
    #[test]
    fn an_edit_not_made_in_place_is_followed_too() {
        let uuid = |i: usize| format!("00000000-0000-4000-8003-{i:012}");
        let rule = |i: usize, metadata: usize| {
            format!(
                "name: r{i}\nmetadata:\n  uuid: {}\n  schema: rule::1.1\n",
                uuid(metadata)
            )
        };
        let objective = |metadata: usize| {
            format!(
                "name: o\nuuid: 00000000-0000-4000-8004-000000000001\nmetadata:\n  uuid: {}\n  schema: objective::1.0\n",
                uuid(metadata)
            )
        };
        let top_rule = |metadata: usize| {
            format!(
                "name: t\nuuid: {}\nmetadata:\n  uuid: {}\n  schema: rule::1.1\n",
                uuid(7),
                uuid(metadata)
            )
        };
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        let (o, t) = ("/ws/objects/objectives/o.yaml", "/ws/objects/rules/t.yaml");
        fs.write("/ws/objects/rules/r1.yaml", rule(1, 1));
        fs.write(o, objective(5));
        fs.write(t, top_rule(6));
        let open = || {
            Workspace::open(
                Arc::clone(&fs) as Arc<dyn FileSystem>,
                Options {
                    roots: RootOptions {
                        repo: Some(PathBuf::from("/ws")),
                        cwd: PathBuf::from("/ws"),
                        ..RootOptions::default()
                    },
                },
            )
            .unwrap()
        };
        let mut ws = open();
        assert!(!ws.has_duplicate_ids());
        let step = |ws: &mut Workspace, what: &str, path: &str, text: String, expected: bool| {
            fs.write(path, text);
            ws.invalidate(&[Change::changed(path)]).unwrap();
            assert_eq!(open().has_duplicate_ids(), expected, "{what}: afresh");
            assert_eq!(ws.has_duplicate_ids(), expected, "{what}: kept");
        };
        step(
            &mut ws,
            "the objective's metadata.uuid takes r1's",
            o,
            objective(1),
            true,
        );
        step(
            &mut ws,
            "the objective's gets its own again",
            o,
            objective(5),
            false,
        );
        // Something holds the index, so the edit cannot be made in place.
        let held = Arc::clone(ws.index());
        step(
            &mut ws,
            "held: metadata.uuid takes r1's",
            t,
            top_rule(1),
            true,
        );
        step(&mut ws, "held: gets its own again", t, top_rule(6), false);
        drop(held);
    }

    /// Seeded sequences of edits to rules and objectives, with a top-level
    /// `uuid` on some, UUIDs taken from each other, and the index held now and
    /// then: after each, the kept answer and the `duplicate_id` findings of a
    /// full run are a freshly opened workspace's.
    #[test]
    fn the_kept_duplicate_answer_matches_a_fresh_workspace_over_random_edits() {
        const FILES: [&str; 6] = [
            "/ws/objects/rules/r0.yaml",
            "/ws/objects/rules/r1.yaml",
            "/ws/objects/rules/r2.yaml",
            "/ws/objects/rules/r3.yaml",
            "/ws/objects/objectives/o0.yaml",
            "/ws/objects/objectives/o1.yaml",
        ];
        let uuid = |i: usize| format!("00000000-0000-4000-8003-{i:012}");
        let text = |file: usize, top: Option<usize>, metadata: usize, typed: usize| {
            let schema = if file < 4 {
                "rule::1.1"
            } else {
                "objective::1.0"
            };
            let top = top
                .map(|n| format!("uuid: {}\n", uuid(n)))
                .unwrap_or_default();
            format!(
                "name: f{file}\n{top}metadata:\n  uuid: {}\n  schema: {schema}\n# {typed}\n",
                uuid(metadata)
            )
        };
        let findings = |ws: &Workspace| {
            ws.validate(&crate::validate::Options::default())
                .report
                .issues
                .iter()
                .filter(|issue| issue.code == "duplicate_id")
                .count()
        };
        for seed in 1..=120_u64 {
            let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
            let mut below = |n: usize| {
                state ^= state >> 12;
                state ^= state << 25;
                state ^= state >> 27;
                usize::try_from(state.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33).unwrap() % n
            };
            let fs = Arc::new(MemoryFs::new());
            fs.create_dir("/ws/.opentide/configurations");
            for (file, path) in FILES.iter().enumerate() {
                let top = (file % 2 == 0).then_some(10 + file);
                fs.write(path, text(file, top, file, 0));
            }
            let open = || {
                Workspace::open(
                    Arc::clone(&fs) as Arc<dyn FileSystem>,
                    Options {
                        roots: RootOptions {
                            repo: Some(PathBuf::from("/ws")),
                            cwd: PathBuf::from("/ws"),
                            ..RootOptions::default()
                        },
                    },
                )
                .unwrap()
            };
            let mut ws = open();
            let mut held = None;
            for step in 0..20 {
                let file = below(FILES.len());
                let top = [None, Some(10 + file), Some(below(6))][below(3)];
                let metadata = if below(3) == 0 { file } else { below(6) };
                fs.write(FILES[file], text(file, top, metadata, step));
                held = (below(4) == 0).then(|| Arc::clone(ws.index()));
                ws.invalidate(&[Change::changed(FILES[file])]).unwrap();
                let fresh = open();
                let what = format!("seed {seed} step {step} (held {})", held.is_some());
                assert_eq!(ws.has_duplicate_ids(), fresh.has_duplicate_ids(), "{what}");
                assert_eq!(findings(&ws), findings(&fresh), "{what}");
            }
            drop(held);
        }
    }

    /// #2122: a run for one file of a workspace, and the lint of it, put the
    /// file's path to each object's path by how the paths end, and compare
    /// in full only the paths that end alike; the findings are what they
    /// were.
    #[test]
    fn a_run_for_one_file_compares_few_paths_in_full_and_reports_what_it_reported() {
        use crate::paths::counts::{CALLS, IN_FULL};
        use crate::validate::{Options as ValidateOptions, Selection};
        const RULES: usize = 40;
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        for i in 0..RULES {
            fs.write(
                format!("/ws/objects/rules/rule-{i:04}.yaml"),
                format!("name: r{i}\nmetadata:\n  uuid: 00000000-0000-4000-8003-{i:012}\n"),
            );
        }
        let ws = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        // In the middle: a walk from either end goes over half the files.
        const EDITED: usize = RULES / 2;
        let file = PathBuf::from(format!("/ws/objects/rules/rule-{EDITED:04}.yaml"));
        let selection = Selection {
            files: vec![file.to_string_lossy().into_owned()],
            ..Selection::default()
        };
        let (calls, in_full) = (CALLS.get(), IN_FULL.get());
        let validation = ws.validate(&ValidateOptions {
            selection: Some(&selection),
            ..ValidateOptions::default()
        });
        let findings = ws.editor_lint(Some(std::slice::from_ref(&file)), None);
        assert!(!findings.is_empty(), "no finding to place");
        // Each key after the first: lint goes over the files up to the edited
        // one (is it one of them), then over all (which are reported on). Any
        // other file is looked up, not looked for among them all, which was
        // 1 ms of a key at 5,000 objects (#5197).
        let first = CALLS.get();
        let again = ws.editor_lint(Some(std::slice::from_ref(&file)), None);
        assert_eq!(again.len(), findings.len());
        let linted = CALLS.get() - first;
        let walks = EDITED + 1 + RULES;
        // The edited file's own are a handful, whatever the number of rules.
        assert!(linted <= walks + 5, "{linted} comparisons by lint");
        let first = CALLS.get();
        let held = ws.held(&HashSet::from([file.clone()]));
        assert_eq!(held, std::slice::from_ref(&file));
        assert_eq!(CALLS.get(), first, "`held` looks its files up");
        assert_eq!(validation.report.stats.objects_checked, 1);
        assert!(
            findings.iter().all(|finding| finding
                .diagnostic
                .file_path
                .as_deref()
                .is_some_and(|path| path == file)),
            "{findings:?}"
        );
        // Every object's path was put to the file's, and the one that is
        // the file, and the ones the text of a path cannot tell apart, were
        // compared in full.
        let (calls, in_full) = (CALLS.get() - calls, IN_FULL.get() - in_full);
        assert!(calls >= RULES, "{calls} comparisons");
        assert!(in_full <= 8, "{in_full} compared in full of {calls}");
    }

    /// #2122: an edit that leaves each file the object it was looks the
    /// objects up by `(family, uuid)` and compares no object's path with a file
    /// read again, and what it reads of them is what the comparison by path
    /// reads.
    #[test]
    fn a_keystroke_looks_its_objects_up_and_reads_what_the_scan_reads() {
        const RULES: usize = 30;
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        let rule = |i: usize, title: &str| {
            format!(
                "name: r{i}\nmetadata:\n  uuid: 00000000-0000-4000-8003-{i:012}\n\
                 configurations:\n  graylog:\n    enabled: true\n    name: {title}\n"
            )
        };
        for i in 0..RULES {
            fs.write(format!("/ws/objects/rules/r{i}.yaml"), rule(i, "same"));
        }
        let mut ws = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        // What the two ways of finding the objects of two files read of them.
        let paths: HashSet<PathBuf> = ["/ws/objects/rules/r3.yaml", "/ws/objects/rules/r4.yaml"]
            .into_iter()
            .map(PathBuf::from)
            .collect();
        let named: Vec<(String, String)> = [3, 4]
            .into_iter()
            .map(|i| {
                (
                    "rule".to_owned(),
                    format!("00000000-0000-4000-8003-{i:012}"),
                )
            })
            .collect();
        let (files, looked_up) = (
            Edited::Files(&paths),
            Edited::Named {
                paths: &paths,
                objects: &named,
            },
        );
        let index = ws.index();
        assert!(!identity_facts(index, &files).is_empty());
        assert_eq!(
            identity_facts(index, &files),
            identity_facts(index, &looked_up)
        );
        assert_eq!(
            affected(index, index, &files),
            affected(index, index, &looked_up)
        );
        // A keystroke, then a change of the graylog title: the same answers, and
        // no object's path compared with the file read again.
        let r3 = "/ws/objects/rules/r3.yaml";
        let before = OBJECT_SCAN_STEPS.get();
        fs.write(r3, format!("{}# typed\n", rule(3, "same")));
        let done = ws.invalidate(&[Change::changed(r3)]).unwrap();
        assert_eq!(
            OBJECT_SCAN_STEPS.get() - before,
            0,
            "a keystroke compares no object's path"
        );
        assert!(
            !done.identity_changed && done.crossed == Crossed::Nothing,
            "{done:?}"
        );
        assert!(
            done.affected
                .contains("00000000-0000-4000-8003-000000000003")
        );
        fs.write(r3, rule(3, "other"));
        let done = ws.invalidate(&[Change::changed(r3)]).unwrap();
        assert_eq!(OBJECT_SCAN_STEPS.get() - before, 0);
        assert!(
            !done.identity_changed && done.crossed != Crossed::Nothing,
            "{done:?}"
        );
        // What no other rule reads of the block is no other rule's.
        fs.write(r3, format!("{}    query: x\n", rule(3, "other")));
        let done = ws.invalidate(&[Change::changed(r3)]).unwrap();
        assert!(
            !done.identity_changed && done.crossed == Crossed::Nothing,
            "{done:?}"
        );
    }

    /// Without a lint run no file name was judged: a change of name reaches no
    /// file where `lint.toml` turns the file names off, and cannot be told where
    /// it does not.
    #[test]
    fn a_change_of_name_reaches_no_file_name_that_is_not_checked() {
        for (lint_toml, reached) in [
            ("[filenames]\nenabled = false\n", Some(vec![])),
            ("[filenames]\nenabled = true\n", None),
        ] {
            let object = |name: &str| {
                format!("name: {name}\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n")
            };
            let fs = Arc::new(MemoryFs::new());
            fs.write("/ws/.opentide/configurations/lint.toml", lint_toml);
            let path = PathBuf::from("/ws/objects/rules/1.yaml");
            fs.write(&path, object("One"));
            let mut ws = Workspace::open(
                Arc::clone(&fs) as Arc<dyn FileSystem>,
                Options {
                    roots: RootOptions {
                        repo: Some(PathBuf::from("/ws")),
                        cwd: PathBuf::from("/ws"),
                        ..RootOptions::default()
                    },
                },
            )
            .unwrap();
            let _ = ws.has_duplicate_ids();
            let _ = ws.validate_vocabularies();
            fs.write(&path, object("Uno"));
            let done = ws.invalidate(&[Change::changed(&path)]).unwrap();
            assert_eq!(done.renamed.map(|to| to.restemmed), reached, "{lint_toml}");
        }
    }
}
