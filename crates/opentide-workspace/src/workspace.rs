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
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag for each thing an invalidation can change"
)]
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
    /// ([`cross_changed`](Self::cross_changed)). Also set when a nested file
    /// came, went or changed, or an object file became, stopped being or
    /// retargeted a symbolic link: a host that keys findings by the file a
    /// path resolves to checks every object again.
    pub identity_changed: bool,
    /// The platform blocks the cross-rule checks compare (Graylog titles,
    /// Exabeam and Google SecOps names), or the names they resolve to, are
    /// not what they were in a rule of `changed`: the findings of other
    /// rules may change too.
    pub cross_changed: bool,
}

/// A loaded workspace. A clone shares the parses and the index, and is
/// cheap: a [`crate::session::Session`] hands out one per run.
#[derive(Clone)]
pub struct Workspace {
    fs: Arc<dyn FileSystem>,
    options: Options,
    roots: Roots,
    config: Arc<Configuration>,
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

fn listed(scans: &[FamilyScan]) -> Vec<PathBuf> {
    let mut seen = HashSet::new();
    scans
        .iter()
        .filter_map(|scan| scan.scan.as_ref().ok())
        .flat_map(|scan| scan.files.iter())
        .filter(|path| seen.insert((*path).clone()))
        .cloned()
        .collect()
}

verus! {

/// A refresh keeps the parse of a file the cache holds that no change names,
/// and reads every other listed file again (#2630).
pub open spec fn must_read(cached: bool, stale: bool) -> bool {
    !(cached && !stale)
}

/// The positions of the listed files a refresh reads again, in listing
/// order: `cached[i]` is whether the cache holds file `i`, `stale[i]` whether
/// a change names it.
pub open spec fn reads(cached: Seq<bool>, stale: Seq<bool>) -> Seq<int>
    decreases cached.len(),
{
    if cached.len() == 0 {
        Seq::empty()
    } else {
        reads(cached.drop_last(), stale.drop_last()) + if must_read(
            cached.last(),
            stale.last(),
        ) {
            seq![cached.len() - 1]
        } else {
            Seq::empty()
        }
    }
}

/// The listed files a refresh reads again: exactly those it cannot keep, once
/// each, in listing order.
pub(crate) fn files_to_read(cached: &[bool], stale: &[bool]) -> (r: Vec<usize>)
    requires
        cached.len() == stale.len(),
    ensures
        r.len() == reads(cached@, stale@).len(),
        forall|k: int| 0 <= k < r.len() ==> #[trigger] r@[k] as int == reads(cached@, stale@)[k],
{
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < cached.len()
        invariant
            i <= cached.len(),
            cached.len() == stale.len(),
            out.len() == reads(cached@.take(i as int), stale@.take(i as int)).len(),
            forall|k: int|
                0 <= k < out.len() ==> #[trigger] out@[k] as int == reads(
                    cached@.take(i as int),
                    stale@.take(i as int),
                )[k],
        decreases cached.len() - i,
    {
        proof {
            assert(cached@.take(i as int + 1).drop_last() =~= cached@.take(i as int));
            assert(stale@.take(i as int + 1).drop_last() =~= stale@.take(i as int));
            assert(cached@.take(i as int + 1).last() == cached@[i as int]);
            assert(stale@.take(i as int + 1).last() == stale@[i as int]);
            assert(cached@.take(i as int + 1).len() == i + 1);
        }
        let ghost before = reads(cached@.take(i as int), stale@.take(i as int));
        if !cached[i] || stale[i] {
            out.push(i);
        }
        proof {
            let now = reads(cached@.take(i as int + 1), stale@.take(i as int + 1));
            let tail: Seq<int> = if must_read(cached@[i as int], stale@[i as int]) {
                seq![i as int]
            } else {
                Seq::empty()
            };
            assert(now == before + tail);
        }
        i += 1;
    }
    proof {
        assert(cached@.take(cached.len() as int) =~= cached@);
        assert(stale@.take(stale.len() as int) =~= stale@);
    }
    out
}

/// A file is read again exactly when the refresh cannot keep its parse (the
/// parses after it are `refreshed`, `index::lemma_invalidate_is_full_load`):
/// every position `reads` lists is a file it cannot keep, and every such file
/// is listed.
pub proof fn lemma_reads_are_the_unkept(cached: Seq<bool>, stale: Seq<bool>)
    requires
        cached.len() == stale.len(),
    ensures
        forall|k: int|
            0 <= k < reads(cached, stale).len() ==> 0 <= (#[trigger] reads(cached, stale)[k])
                < cached.len() && must_read(
                cached[reads(cached, stale)[k]],
                stale[reads(cached, stale)[k]],
            ),
        forall|i: int|
            0 <= i < cached.len() && must_read(#[trigger] cached[i], stale[i]) ==> exists|k: int|
                0 <= k < reads(cached, stale).len() && (#[trigger] reads(cached, stale)[k]) == i,
    decreases cached.len(),
{
    if cached.len() > 0 {
        let init_c = cached.drop_last();
        let init_s = stale.drop_last();
        lemma_reads_are_the_unkept(init_c, init_s);
        let before = reads(init_c, init_s);
        let tail: Seq<int> = if must_read(cached.last(), stale.last()) {
            seq![cached.len() - 1]
        } else {
            Seq::empty()
        };
        assert(reads(cached, stale) == before + tail);
        assert forall|k: int|
            0 <= k < reads(cached, stale).len() implies 0 <= (#[trigger] reads(cached, stale)[k])
            < cached.len() && must_read(
            cached[reads(cached, stale)[k]],
            stale[reads(cached, stale)[k]],
        ) by {
            if k < before.len() {
                assert((before + tail)[k] == before[k]);
                let x = before[k];
                assert(0 <= x < init_c.len());
                assert(init_c[x] == cached[x]);
                assert(init_s[x] == stale[x]);
            } else {
                assert(tail.len() > 0);
                assert(must_read(cached.last(), stale.last()));
                assert((before + tail)[k] == tail[k - before.len()]);
                assert(k == before.len());
                assert(tail[0] == cached.len() - 1);
            }
        }
        assert forall|i: int|
            0 <= i < cached.len() && must_read(#[trigger] cached[i], stale[i]) implies exists|k: int|
            0 <= k < reads(cached, stale).len() && (#[trigger] reads(cached, stale)[k]) == i by {
            if i < cached.len() - 1 {
                assert(init_c[i] == cached[i] && init_s[i] == stale[i]);
                assert(must_read(init_c[i], init_s[i]));
                let k = choose|k: int| 0 <= k < before.len() && before[k] == i;
                assert((before + tail)[k] == before[k]);
                assert(0 <= k < reads(cached, stale).len());
                assert(reads(cached, stale)[k] == i);
            } else {
                assert(cached.last() == cached[i] && stale.last() == stale[i]);
                assert(must_read(cached.last(), stale.last()));
                assert(tail.len() == 1);
                let k = before.len() as int;
                assert((before + tail)[k] == tail[0]);
                assert(tail[0] == cached.len() - 1);
                assert(0 <= k < reads(cached, stale).len());
                assert(reads(cached, stale)[k] == i);
            }
        }
    }
}

} // verus!

/// Reads and parses `paths` in parallel, each exactly once.
fn read_and_parse(fs: &dyn FileSystem, paths: &[PathBuf]) -> Vec<(PathBuf, Arc<Parsed>)> {
    paths
        .par_iter()
        .map(|path| {
            let parsed = match fs.read(path) {
                Ok(bytes) => load::parse(&bytes),
                Err(error) => load::unreadable(&error),
            };
            (path.clone(), Arc::new(parsed))
        })
        .collect()
}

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
        let missing: Vec<PathBuf> = {
            let files = listed(&scans);
            // What the cache holds of each listed file, and what the changes
            // name, before anything is dropped: the files to read again are
            // those a refresh cannot keep (`files_to_read`, proved).
            let cached: Vec<bool> = files
                .iter()
                .map(|path| self.parsed.contains_key(path))
                .collect();
            let named: Vec<bool> = files.iter().map(|path| stale.contains(path)).collect();
            let keep: HashSet<&PathBuf> = files.iter().collect();
            self.parsed
                .retain(|path, _| keep.contains(path) && !stale.contains(path));
            files_to_read(&cached, &named)
                .into_iter()
                .filter_map(|at| files.get(at).cloned())
                .collect()
        };
        let fresh = read_and_parse(self.fs.as_ref(), &missing);
        self.stats.file_reads += fresh.len();
        self.stats.parses += fresh.len();
        self.parsed.extend(fresh);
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
        let blocks = block_facts(&self.index, &edited);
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
        let identity_changed = identity != identity_facts(&self.index, &edited);
        if identity_changed {
            self.lint_records.forget_stems();
            self.validate_vocabularies = Arc::default();
            self.duplicate_ids = Arc::default();
        }
        // The objects and signals are the ones before, and so are the
        // references but for the ones the replaced documents wrote.
        let mut affected = affected(&self.index, &self.index, &edited);
        affected.extend(replaced.into_iter().map(|reference| reference.target));
        let mut changed = paths;
        changed.sort();
        Ok(Invalidation {
            full: false,
            configuration: false,
            reparsed: changed.clone(),
            affected,
            changed,
            identity_changed,
            cross_changed: blocks != block_facts(&self.index, &edited),
        })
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
        !config::resolve_only(self.fs.as_ref(), &self.roots)
            .is_ok_and(|now| now.tree == self.config.resolved.tree)
    }

    /// Drops the index and the parsed files, and the node trees with them,
    /// for a run that reads no more of them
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
                    self.keep_name_groups(!invalidation.identity_changed && !names_changed);
                    invalidation.cross_changed |= names_changed;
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
        let (identity_changed, cross_changed) = what_others_read(&before, &self.index, &paths);
        // What the facts above cannot say, taken as a change of identity: the
        // checks of the other objects are made again, and the expected file
        // names forgotten. So is a nested file that came, went or changed, and
        // a file a link names differently now (#1777): the file the editor
        // keys its findings by may be another.
        let identity_changed = identity_changed
            || links_changed
            || !nested.is_empty()
            || needs_every_check(&before, &self.index, &paths);
        self.forget_derived(identity_changed, configuration, &uuid_rows, &paths);
        self.keep_name_groups(names_kept && !identity_changed && !configuration);
        Ok(Invalidation {
            full: false,
            configuration,
            reparsed,
            affected: affected(&before, &self.index, &Edited::Files(&paths)),
            changed: reread,
            identity_changed: identity_changed || configuration,
            cross_changed: cross_changed || names_changed || configuration,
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
    /// Whether a change is in, or contains, a folder the configuration reads.
    fn touches_configuration(&self, forms: &[Vec<PathBuf>]) -> bool {
        let touches =
            |folder: &Path, path: &Path| path.starts_with(folder) || folder.starts_with(path);
        forms.iter().flatten().any(|path| {
            self.config
                .folders
                .iter()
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
            cross_changed: true,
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
    /// every cached file. An edit names the file it edits, and comparing it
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
                    cached.iter().any(|path| target.starts_with(path))
                        && self.parsed.contains_key(*link)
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
            .filter(|cached| {
                let target = self.links.get(*cached);
                paths.iter().any(|path| {
                    cached.starts_with(path)
                        || target.is_some_and(|target| target.starts_with(path))
                })
            })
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

/// `node` as text, where it is written ignored: scalars as they are, a
/// collection with its contents, so two nodes that say the same dump the same.
fn dump(node: opentide_schema::tree::Node<'_>, out: &mut String) {
    use opentide_schema::tree::Value;
    match node.value() {
        Value::Seq(items) => {
            out.push('[');
            for item in items {
                dump(item, out);
                out.push(',');
            }
            out.push(']');
        }
        Value::Map(entries) => {
            out.push('{');
            for entry in entries {
                dump(entry.key, out);
                out.push(':');
                dump(entry.value, out);
                out.push(',');
            }
            out.push('}');
        }
        // A string is quoted: `1` and `"1"` are not one value.
        Value::Str(text) | Value::Datetime(text) => {
            out.push_str(&format!("{text:?}"));
        }
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) => {
            out.push_str(&node.to_string());
        }
    }
}

/// Whether an edit of the files in `paths` is anything but an ordinary edit
/// inside files that are, before and after it, objects the index holds, in a
/// workspace with no UUID used twice. A file the index holds as a source but
/// not as an object (no UUID, a UUID that is not text, a root that is not a
/// mapping, a duplicate's displaced file) or that failed to load, one that is
/// in one index and not the other (an added, deleted or renamed file), and
/// any duplicate UUID make findings and expected file names of other files
/// depend on it in ways the facts of [`what_others_read`] do not say: the
/// whole workspace is checked again.
fn needs_every_check(before: &Index, after: &Index, paths: &HashSet<PathBuf>) -> bool {
    if !before.duplicates.is_empty() || !after.duplicates.is_empty() {
        return true;
    }
    let holds_source = |index: &Index, path: &Path| {
        index.sources.iter().any(|source| source.path == path)
            || index.load_errors.iter().any(|error| error.path == path)
    };
    let holds_object = |index: &Index, path: &Path| {
        index
            .objects
            .values()
            .any(|objects| objects.values().any(|object| object.path == path))
    };
    paths.iter().any(|path| {
        holds_source(before, path) != holds_source(after, path)
            || [before, after]
                .iter()
                .any(|index| holds_source(index, path) && !holds_object(index, path))
    })
}

/// The files an invalidation read again, asked about once for each object of
/// the index. An edit reads one file again: comparing it with each object's
/// path is cheaper than hashing that path, every component of it, which made
/// these walks a third of an edit's bookkeeping at 5,000 objects (#2122). A
/// set of many files is hashed as before; the answer is the set's either way.
struct Reread<'a>(&'a HashSet<PathBuf>);

impl Reread<'_> {
    /// How many files are compared one by one before the set is hashed.
    const COMPARED: usize = 16;

    fn contains(&self, path: &Path) -> bool {
        if self.0.len() <= Self::COMPARED {
            self.0.iter().any(|reread| reread == path)
        } else {
            self.0.contains(path)
        }
    }
}

/// What the other objects' checks read of the objects in `paths`, in each
/// index: whether it is the same before and after, then what the cross-rule
/// checks read of their platform blocks.
fn what_others_read(before: &Index, after: &Index, paths: &HashSet<PathBuf>) -> (bool, bool) {
    (
        identity_facts(before, &Edited::Files(paths))
            != identity_facts(after, &Edited::Files(paths)),
        block_facts(before, &Edited::Files(paths)) != block_facts(after, &Edited::Files(paths)),
    )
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

/// What [`what_others_read`] compares: `(kind, family, uuid, name)`, an
/// object, a file's displaced duplicate, a signal of such an object, or a
/// platform block a cross-rule check compares.
type Facts = BTreeSet<(u8, String, String, String)>;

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
                let paths = Reread(paths);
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
    let paths = Reread(edited.paths());
    let mut facts = Facts::new();
    let mut owners: HashSet<&str> = HashSet::new();
    for object in edited.objects(index) {
        let name = object
            .root()
            .and_then(|root| root.get("name"))
            .map_or_else(|| object.uuid.clone(), |name| name.to_string());
        owners.insert(object.uuid.as_str());
        facts.insert((0, object.family.clone(), object.uuid.clone(), name));
    }
    for duplicate in index.duplicates.iter().filter(|d| paths.contains(&d.path)) {
        facts.insert((
            1,
            duplicate.family.clone(),
            duplicate.uuid.clone(),
            String::new(),
        ));
    }
    for signal in index.signals.values() {
        if owners.contains(signal.owner.as_str()) {
            let name = signal
                .node
                .node()
                .get("name")
                .map_or_else(|| signal.uuid.clone(), |name| name.to_string());
            facts.insert((2, signal.owner.clone(), signal.uuid.clone(), name));
        }
    }
    facts
}

/// The platform blocks the cross-rule checks compare, of the rules in the
/// files `edited`.
fn block_facts(index: &Index, edited: &Edited<'_>) -> Facts {
    let mut facts = Facts::new();
    for rule in edited
        .objects(index)
        .into_iter()
        .filter(|object| object.family == "rule")
    {
        let Some(configurations) = rule.root().and_then(|root| root.get("configurations")) else {
            continue;
        };
        for platform in ["graylog", "exabeam", "google_secops"] {
            if let Some(block) = configurations.get(platform) {
                let mut text = String::new();
                dump(block, &mut text);
                facts.insert((3, platform.to_owned(), rule.uuid.clone(), text));
            }
        }
    }
    facts
}

/// The UUIDs whose object, signal, references or duplicate findings may differ
/// between `before` and `after`, given that the files in `paths` are the ones
/// that were read again: the objects in them (in either index), the objects
/// that reference or are referenced by those, and the signals they own.
fn affected(before: &Index, after: &Index, edited: &Edited<'_>) -> BTreeSet<String> {
    let paths = Reread(edited.paths());
    let mut out: BTreeSet<String> = BTreeSet::new();
    for index in [before, after] {
        out.extend(
            edited
                .objects(index)
                .into_iter()
                .map(|object| object.uuid.clone()),
        );
        out.extend(
            index
                .duplicates
                .iter()
                .filter(|duplicate| paths.contains(&duplicate.path))
                .map(|duplicate| duplicate.uuid.clone()),
        );
    }
    let mut more: Vec<String> = Vec::new();
    for index in [before, after] {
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
            }
            if out.contains(&reference.target) {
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
        Change, Edited, OBJECT_SCAN_STEPS, Options, STALE_SCAN_STEPS, Workspace, affected,
        block_facts, identity_facts,
    };
    use crate::fs::{FileSystem, MemoryFs};
    use crate::root::RootOptions;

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
            .editor_lint(Some(&[PathBuf::from(path)]))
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
            ws.editor_lint(Some(&[PathBuf::from(b)]))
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
        let file = PathBuf::from("/ws/objects/rules/rule-0007.yaml");
        let selection = Selection {
            files: vec![file.to_string_lossy().into_owned()],
            ..Selection::default()
        };
        let (calls, in_full) = (CALLS.get(), IN_FULL.get());
        let validation = ws.validate(&ValidateOptions {
            selection: Some(&selection),
            ..ValidateOptions::default()
        });
        let findings = ws.editor_lint(Some(std::slice::from_ref(&file)));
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
                 configurations:\n  graylog:\n    title: {title}\n"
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
        assert!(!block_facts(index, &files).is_empty());
        assert_eq!(
            identity_facts(index, &files),
            identity_facts(index, &looked_up)
        );
        assert_eq!(block_facts(index, &files), block_facts(index, &looked_up));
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
        assert!(!done.identity_changed && !done.cross_changed, "{done:?}");
        assert!(
            done.affected
                .contains("00000000-0000-4000-8003-000000000003")
        );
        fs.write(r3, rule(3, "other"));
        let done = ws.invalidate(&[Change::changed(r3)]).unwrap();
        assert_eq!(OBJECT_SCAN_STEPS.get() - before, 0);
        assert!(!done.identity_changed && done.cross_changed, "{done:?}");
    }
}
