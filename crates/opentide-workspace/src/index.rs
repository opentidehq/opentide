//! The index: every object by family and UUID, with what the registry
//! could not load ([`Index`]): the signals objectives define, indexed on
//! their own ([`Signal`]), the threats' chaining links
//! ([`Index::chaining`]), and the references between objects that
//! `validate` follows ([`Reference`]).
//!
//! Assembly is a pure function of the files' parses, taken in discovery
//! order, so a full load and an incremental one build the same index from the
//! same parses ([`crate::Workspace::invalidate`]).

use std::collections::{HashMap, HashSet};
use std::path::{Component, Path, PathBuf, Prefix, PrefixComponent};
use std::sync::Arc;

use indexmap::IndexMap;
use opentide_schema::node::Document;
use opentide_schema::tree::{Items, Node, NodeRef, Value};
use vstd::prelude::*;

use crate::discover::{FolderProblem, Scan};
use crate::load::{Failure, Parsed};

/// The code of a file that did not load.
pub const YAML_PARSE: &str = "yaml_parse";
/// The code of an object without a UUID.
pub const MISSING_UUID: &str = "missing_uuid";
/// The code of a UUID two files of one family use.
pub const DUPLICATE_ID: &str = "duplicate_id";
/// The family the registry files signals under.
pub const SIGNAL_FAMILY: &str = "signal";
/// The field naming the objective a signal is defined in, beside the
/// signal's own fields where the index is written out (MCP's resources).
pub const SIGNAL_OWNER_FIELD: &str = "owner";

/// One indexed object.
#[derive(Debug, Clone)]
pub struct Object {
    /// Its UUID, as the index keys it (`uuid`, else `metadata.uuid`).
    pub uuid: String,
    /// Its family (`rule`).
    pub family: String,
    /// The file it was read from.
    pub path: PathBuf,
    /// Its parsed content, with the positions findings point at.
    pub document: Arc<Document>,
}

impl Object {
    /// The document's root mapping.
    pub fn root(&self) -> Option<Node<'_>> {
        self.document.root_node()
    }

    /// The file's name (the value [`Index::files`] maps its UUID to).
    pub fn file_name(&self) -> String {
        file_name(&self.path)
    }
}

fn file_name(path: &Path) -> String {
    path.file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default()
}

/// A file the index holds no object for (`parse_errors`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoadError {
    /// The file.
    pub path: PathBuf,
    /// Its family.
    pub family: String,
    /// `yaml_parse` or `missing_uuid`.
    pub code: &'static str,
    /// The problem, in words.
    pub error: String,
    /// The finding's message, where the registry writes one
    /// (`missing_uuid`); otherwise `validate` writes
    /// `Could not parse object YAML: <error>`.
    pub message: Option<String>,
    /// How the file failed; `None` for `missing_uuid`.
    pub failure: Option<crate::load::FailureKind>,
}

impl LoadError {
    /// The finding's message.
    pub fn message(&self) -> String {
        self.message
            .clone()
            .unwrap_or_else(|| format!("Could not parse object YAML: {}", self.error))
    }
}

/// A file whose object a later file with the same UUID in the same family
/// replaced (`duplicate_files`): kept, with its document, for the finding.
#[derive(Debug, Clone)]
pub struct Duplicate {
    /// The file replaced.
    pub path: PathBuf,
    /// Its family.
    pub family: String,
    /// The UUID both use.
    pub uuid: String,
    /// `UUID <uuid> is also used by <the later file>`.
    pub message: String,
    /// The replaced document.
    pub document: Arc<Document>,
}

/// An object file that parsed, with its family.
#[derive(Debug, Clone)]
pub struct Source {
    /// The file.
    pub path: PathBuf,
    /// The family of the folder it is in.
    pub family: String,
    /// Its parsed content, with the positions findings point at.
    pub document: Arc<Document>,
}

/// A YAML file in a subfolder of an object folder (`nested_object_files`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Nested {
    /// The file.
    pub path: PathBuf,
    /// The object folder it is under.
    pub folder: PathBuf,
    /// The folder's family.
    pub family: String,
}

/// An object folder the registry did not scan.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkippedFolder {
    /// The family whose folder it is (`rule`).
    pub family: String,
    /// The folder, when `paths.toml` names one.
    pub path: Option<PathBuf>,
    /// Why.
    pub problem: FolderProblem,
}

/// A signal of an objective, indexed on its own.
#[derive(Debug, Clone)]
pub struct Signal {
    /// Its UUID.
    pub uuid: String,
    /// The objective it is defined in.
    pub owner: String,
    /// The signal's mapping as written.
    pub node: NodeRef,
}

/// What a reference names.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ReferenceKind {
    /// A rule's `detection_model`: an objective or a signal.
    DetectionModel,
    /// An entry of an objective's `objective.threats`.
    Threat,
    /// A signal an objective defines (`objective.signals[].uuid`).
    Signal,
    /// A threat's `threat.chaining[].vector`, with its relation.
    Chaining {
        /// The link's `relation`, when it has one.
        relation: Option<String>,
    },
}

impl ReferenceKind {
    /// The kind's name in the JSON export.
    pub fn name(&self) -> &'static str {
        match self {
            Self::DetectionModel => "detection_model",
            Self::Threat => "threat",
            Self::Signal => "signal",
            Self::Chaining { .. } => "chaining",
        }
    }
}

/// A reference from one object to another UUID.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Reference {
    /// The object it is written in.
    pub from: String,
    /// What it names.
    pub kind: ReferenceKind,
    /// The UUID it names, as text.
    pub target: String,
    /// Where it is written (`["objective", "threats", "0"]`).
    pub field_path: Vec<String>,
}

/// The index of a workspace.
#[derive(Debug, Clone, Default)]
pub struct Index {
    /// Every object file that parsed, in discovery order, displaced
    /// duplicates included: what the UUID scan of `validate` reads.
    pub sources: Vec<Source>,
    /// The families of `[metaschemas]`, in order.
    pub families: Vec<String>,
    /// Objects by family, then by UUID, in the order the registry met them.
    pub objects: IndexMap<String, IndexMap<String, Object>>,
    /// The file each UUID was last read from, across families
    /// (`file_paths`).
    pub file_paths: IndexMap<String, PathBuf>,
    /// Signals by UUID.
    pub signals: IndexMap<String, Signal>,
    /// Files that did not load, or loaded without a UUID.
    pub load_errors: Vec<LoadError>,
    /// Objects a later file with the same UUID replaced.
    pub duplicates: Vec<Duplicate>,
    /// YAML files in subfolders.
    pub nested: Vec<Nested>,
    /// Object folders not scanned.
    pub skipped_folders: Vec<SkippedFolder>,
    /// References, object by object in index order.
    pub references: Vec<Reference>,
    /// `{threat: {relation: [vector, ...]}}`.
    pub chaining: IndexMap<String, IndexMap<String, Vec<String>>>,
}

/// Whether `node` holds a name: a UUID, a reference, a relation. A
/// non-empty string or a number does; null, a boolean, an empty string, a
/// sequence and a mapping name nothing.
pub fn holds_name(node: Node<'_>) -> bool {
    match node.value() {
        Value::Str(text) | Value::Datetime(text) => !text.is_empty(),
        Value::Int(_) | Value::Float(_) => true,
        Value::Null | Value::Bool(_) | Value::Seq(_) | Value::Map(_) => false,
    }
}

/// A value as a key or reference: a string as itself, another scalar as
/// YAML writes it, a sequence or mapping bracketed (`[...]`, `{...}`).
fn text(node: Node<'_>) -> String {
    node.to_string()
}

/// The mapping under `key`, or `None` when it is not one.
fn block<'n>(node: Node<'n>, key: &str) -> Option<Node<'n>> {
    node.get(key)
        .filter(|child| matches!(child.value(), Value::Map(_)))
}

fn items(node: Option<Node<'_>>) -> Items<'_> {
    node.and_then(Node::items).unwrap_or_default()
}

/// The identifier of an object body: `uuid` when it is written, else
/// `metadata.uuid`. A value left blank (null, `false`, an empty string,
/// sequence or mapping) is not written; any other value is, for [`ingest`]
/// to refuse when it is not a name.
fn identifier(root: Node<'_>) -> Option<Node<'_>> {
    let written = |node: &Node<'_>| match node.value() {
        Value::Null | Value::Bool(false) => false,
        Value::Str(text) => !text.is_empty(),
        Value::Seq(items) => !items.is_empty(),
        Value::Map(entries) => !entries.is_empty(),
        _ => true,
    };
    let top = root.get("uuid").filter(written);
    top.or_else(|| block(root, "metadata").and_then(|metadata| metadata.get("uuid")))
        .filter(written)
}

/// Where the registry's messages show a path: relative to `base` when inside
/// it, else as it is.
pub fn shown_path(path: &Path, base: &Path) -> String {
    path.strip_prefix(base)
        .map_or_else(|_| path.to_string_lossy().into_owned(), posix)
}

/// A path with `/` between its parts: `a/b` for a relative path, `/ws/a`
/// for an absolute one (`C:/ws/a` on Windows, `//server/share/ws` on a
/// network share).
pub fn posix(path: &Path) -> String {
    let mut out = String::new();
    // Whether a part was written that the next one is joined to: the root
    // (`/`) and a drive prefix (`C:`) take no `/` after them.
    let mut joined = false;
    for component in path.components() {
        match component {
            Component::Prefix(prefix) => out.push_str(&prefix_text(prefix)),
            Component::RootDir => out.push('/'),
            part => {
                if joined {
                    out.push('/');
                }
                out.push_str(&part.as_os_str().to_string_lossy());
                joined = true;
            }
        }
    }
    out
}

/// A Windows path prefix with `/` for its separators: `C:` for a drive,
/// `//server/share` for a network share, verbatim (`\\?\`) or not.
fn prefix_text(prefix: PrefixComponent<'_>) -> String {
    match prefix.kind() {
        // A drive keeps the letter as written (std reads it in upper case).
        Prefix::Disk(_) => prefix.as_os_str().to_string_lossy().into_owned(),
        Prefix::VerbatimDisk(letter) => format!("{}:", char::from(letter)),
        Prefix::UNC(server, share) | Prefix::VerbatimUNC(server, share) => {
            format!("//{}/{}", server.to_string_lossy(), share.to_string_lossy())
        }
        Prefix::Verbatim(_) | Prefix::DeviceNS(_) => {
            prefix.as_os_str().to_string_lossy().replace('\\', "/")
        }
    }
}

/// One family's scan, or why it was not scanned.
#[derive(Debug, Clone)]
pub struct FamilyScan {
    /// The family scanned (`rule`).
    pub family: String,
    /// Its object folder, resolved; `None` when `paths.toml` names none.
    pub folder: Option<PathBuf>,
    /// The files found in the folder, or why it could not be scanned.
    pub scan: Result<Scan, FolderProblem>,
}

// Assembly as a fold (#2630): the loop of `assemble` is proved to take in
// each listed file that has a parse once, in discovery order. What one step
// does to the index (`step`), what a scan lists (`scan_files`) and what the
// cache holds (`parse_of`) are uninterpreted: the adapters below are each
// one call, and the proof needs only that each is a function of its inputs.
// Trusted: docs/internal/proofs.md.
verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
/// `Index`, opaque to the proofs.
pub struct ExIndex(Index);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
/// `FamilyScan`, opaque to the proofs.
pub struct ExFamilyScan(FamilyScan);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
/// `Parsed`, opaque to the proofs.
pub struct ExParsed(Parsed);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
/// `PathBuf`, opaque to the proofs.
pub struct ExPathBuf(PathBuf);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
/// `Path`, opaque to the proofs.
pub struct ExPath(Path);

/// The files a family's scan lists, in its order; none for a folder that
/// was not scanned.
pub uninterp spec fn scan_files(scan: FamilyScan) -> Seq<PathBuf>;

/// The parse the cache holds for `path`.
pub uninterp spec fn parse_of<S>(parsed: HashMap<PathBuf, Arc<Parsed>, S>, path: PathBuf) -> Option<
    Arc<Parsed>,
>;

/// The index after taking in one listed file's parse.
pub uninterp spec fn step(
    index: Index,
    scan: FamilyScan,
    path: PathBuf,
    parse: Arc<Parsed>,
    base: &Path,
) -> Index;

/// One listed file with a parse: its scan, its path and its parse.
pub type Slot = (FamilyScan, PathBuf, Arc<Parsed>);

/// The files of `files` (of `scan`) with a parse, in their order.
pub open spec fn scan_slots<S>(
    scan: FamilyScan,
    files: Seq<PathBuf>,
    parsed: HashMap<PathBuf, Arc<Parsed>, S>,
) -> Seq<Slot>
    decreases files.len(),
{
    if files.len() == 0 {
        Seq::empty()
    } else {
        let before = scan_slots(scan, files.drop_last(), parsed);
        match parse_of(parsed, files.last()) {
            Some(parse) => before.push((scan, files.last(), parse)),
            None => before,
        }
    }
}

/// Discovery order: the files of each scan in turn, each scan's in its
/// order, the ones with a parse.
pub open spec fn discovery_order<S>(
    scans: Seq<FamilyScan>,
    parsed: HashMap<PathBuf, Arc<Parsed>, S>,
) -> Seq<Slot>
    decreases scans.len(),
{
    if scans.len() == 0 {
        Seq::empty()
    } else {
        discovery_order(scans.drop_last(), parsed) + scan_slots(
            scans.last(),
            scan_files(scans.last()),
            parsed,
        )
    }
}

/// The index `index` with each of `slots` taken in, in order: a left fold.
pub open spec fn assembled(index: Index, slots: Seq<Slot>, base: &Path) -> Index
    decreases slots.len(),
{
    if slots.len() == 0 {
        index
    } else {
        let last = slots.last();
        step(assembled(index, slots.drop_last(), base), last.0, last.1, last.2, base)
    }
}

/// `scan_files`, as the scan holds them.
#[verifier::external_body]
fn files_of(family_scan: &FamilyScan) -> (r: &[PathBuf])
    ensures
        r@ == scan_files(*family_scan),
{
    match &family_scan.scan {
        Ok(scan) => &scan.files,
        Err(_) => &[],
    }
}

/// `parse_of`: one look-up in the cache.
#[verifier::external_body]
fn lookup<'p, S: std::hash::BuildHasher>(
    parsed: &'p HashMap<PathBuf, Arc<Parsed>, S>,
    path: &PathBuf,
) -> (r: Option<&'p Arc<Parsed>>)
    ensures
        r is Some == parse_of(*parsed, *path) is Some,
        r is Some ==> *r->Some_0 == parse_of(*parsed, *path)->Some_0,
{
    parsed.get(path)
}

/// `step`: `take_in`.
#[verifier::external_body]
#[expect(clippy::ptr_arg, reason = "the model is over `PathBuf`, what a scan lists")]
fn take_step(
    index: &mut Index,
    family_scan: &FamilyScan,
    path: &PathBuf,
    result: &Arc<Parsed>,
    display_base: &Path,
)
    ensures
        *final(index) == step(*old(index), *family_scan, *path, *result, display_base),
{
    take_in(index, family_scan, path, result, display_base);
}

/// Takes in every listed file's parse, in discovery order, each once: the
/// index after it is `assembled` over `discovery_order`.
fn ingest_all<S: std::hash::BuildHasher>(
    index: &mut Index,
    scans: &[FamilyScan],
    parsed: &HashMap<PathBuf, Arc<Parsed>, S>,
    display_base: &Path,
)
    ensures
        *final(index) == assembled(*old(index), discovery_order(scans@, *parsed), display_base),
{
    let ghost start = *index;
    let mut s: usize = 0;
    proof {
        assert(scans@.take(0) =~= Seq::<FamilyScan>::empty());
    }
    while s < scans.len()
        invariant
            s <= scans.len(),
            *index == assembled(
                start,
                discovery_order(scans@.take(s as int), *parsed),
                display_base,
            ),
        decreases scans.len() - s,
    {
        let family_scan = &scans[s];
        let files = files_of(family_scan);
        let ghost done = discovery_order(scans@.take(s as int), *parsed);
        let mut f: usize = 0;
        proof {
            assert(files@.take(0) =~= Seq::<PathBuf>::empty());
            assert(done + scan_slots(*family_scan, files@.take(0), *parsed) =~= done);
        }
        while f < files.len()
            invariant
                s < scans.len(),
                family_scan == scans@[s as int],
                f <= files.len(),
                files@ == scan_files(*family_scan),
                done == discovery_order(scans@.take(s as int), *parsed),
                *index == assembled(
                    start,
                    done + scan_slots(*family_scan, files@.take(f as int), *parsed),
                    display_base,
                ),
            decreases files.len() - f,
        {
            let path = &files[f];
            let ghost before = done + scan_slots(*family_scan, files@.take(f as int), *parsed);
            proof {
                assert(files@.take(f + 1).drop_last() =~= files@.take(f as int));
                assert(files@.take(f + 1).last() == files@[f as int]);
            }
            if let Some(result) = lookup(parsed, path) {
                take_step(index, family_scan, path, result, display_base);
                proof {
                    let slot = (*family_scan, *path, *result);
                    assert(done + scan_slots(*family_scan, files@.take(f + 1), *parsed)
                        =~= before.push(slot));
                    assert(before.push(slot).drop_last() =~= before);
                };
            } else {
                proof {
                    assert(done + scan_slots(*family_scan, files@.take(f + 1), *parsed)
                        =~= before);
                };
            }
            f += 1;
        }
        proof {
            assert(files@.take(files.len() as int) =~= files@);
            assert(scans@.take(s + 1).drop_last() =~= scans@.take(s as int));
            assert(scans@.take(s + 1).last() == scans@[s as int]);
        }
        s += 1;
    }
    proof {
        assert(scans@.take(scans.len() as int) =~= scans@);
    };
}

} // verus!

// The index of a family as entries per file slot (#2630), and what putting a
// document in place does to it. The hypothesis, a spec, not a fact about
// the code: one family's objects are the fold of keyed inserts over its
// parses in discovery order (`folded`, what `ingest`'s `IndexMap::insert`
// does: a key already there keeps its place and takes the new entry, a new
// key goes last), each parse with its identity (`key`, the UUID) and entry
// (`entry`, the object). Under it, replacing one parse by one of the same
// identity is updating its slot in place, which is what `Index::replace`
// does: in place equals folding again. Nothing in the code is trusted for
// this: `an_index_edited_in_place_equals_one_assembled_again` (tests/index.rs)
// cross-checks the hypothesis against the index itself.
verus! {

/// The position of the first entry keyed `k`.
pub open spec fn position_of<K, E>(m: Seq<(K, E)>, k: K) -> Option<int>
    decreases m.len(),
{
    if m.len() == 0 {
        None
    } else if m[0].0 == k {
        Some(0)
    } else {
        match position_of(m.skip(1), k) {
            Some(i) => Some(i + 1),
            None => None,
        }
    }
}

/// `m` with `e` inserted under `k`: in place when `k` is there, else last
/// (`IndexMap::insert`).
pub open spec fn insert_entry<K, E>(m: Seq<(K, E)>, k: K, e: E) -> Seq<(K, E)> {
    match position_of(m, k) {
        Some(i) => m.update(i, (k, e)),
        None => m.push((k, e)),
    }
}

/// The entries of a family's parses, inserted one by one in order.
pub open spec fn folded<P, K, E>(key: spec_fn(P) -> K, entry: spec_fn(P) -> E, parses: Seq<P>) -> Seq<
    (K, E),
>
    decreases parses.len(),
{
    if parses.len() == 0 {
        Seq::empty()
    } else {
        insert_entry(folded(key, entry, parses.drop_last()), key(parses.last()), entry(parses.last()))
    }
}

/// No two parses have the same identity (`Index::duplicates` is empty).
pub open spec fn distinct_keys<P, K>(key: spec_fn(P) -> K, parses: Seq<P>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < parses.len() ==> key(#[trigger] parses[i]) != key(#[trigger] parses[j])
}

/// One entry per parse, in order.
pub open spec fn slots<P, K, E>(key: spec_fn(P) -> K, entry: spec_fn(P) -> E, parses: Seq<P>) -> Seq<
    (K, E),
> {
    parses.map_values(|p: P| (key(p), entry(p)))
}

/// A key no entry has is not found; one that is, is found at an entry with
/// that key, before which none has it.
proof fn lemma_position_of<K, E>(m: Seq<(K, E)>, k: K)
    ensures
        position_of(m, k) is None <==> forall|i: int| 0 <= i < m.len() ==> (#[trigger] m[i]).0 != k,
        position_of(m, k) is Some ==> {
            let i = position_of(m, k)->Some_0;
            &&& 0 <= i < m.len()
            &&& m[i].0 == k
            &&& forall|j: int| 0 <= j < i ==> (#[trigger] m[j]).0 != k
        },
    decreases m.len(),
{
    if m.len() > 0 {
        let rest = m.skip(1);
        lemma_position_of(rest, k);
        assert forall|i: int| 0 < i < m.len() implies m[i] == rest[i - 1] by {}
        if m[0].0 != k {
            if position_of(rest, k) is None {
                assert forall|i: int| 0 <= i < m.len() implies (#[trigger] m[i]).0 != k by {
                    if i > 0 {
                        assert(m[i] == rest[i - 1]);
                    }
                }
            } else {
                let i = position_of(rest, k)->Some_0;
                assert(m[i + 1] == rest[i]);
                assert forall|j: int| 0 <= j < i + 1 implies (#[trigger] m[j]).0 != k by {
                    if j > 0 {
                        assert(m[j] == rest[j - 1]);
                    }
                }
            }
        }
    }
}

/// With distinct identities, the fold is one entry per parse, in order.
pub proof fn lemma_folded_is_slots<P, K, E>(
    key: spec_fn(P) -> K,
    entry: spec_fn(P) -> E,
    parses: Seq<P>,
)
    requires
        distinct_keys(key, parses),
    ensures
        folded(key, entry, parses) == slots(key, entry, parses),
    decreases parses.len(),
{
    if parses.len() > 0 {
        let init = parses.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < init.len() implies key(#[trigger] init[i]) != key(
            #[trigger] init[j],
        ) by {
            assert(init[i] == parses[i] && init[j] == parses[j]);
        }
        lemma_folded_is_slots(key, entry, init);
        let m = slots(key, entry, init);
        let k = key(parses.last());
        lemma_position_of(m, k);
        assert forall|i: int| 0 <= i < m.len() implies (#[trigger] m[i]).0 != k by {
            assert(init[i] == parses[i]);
            assert(parses.last() == parses[parses.len() - 1]);
        }
        assert(m.push((k, entry(parses.last()))) =~= slots(key, entry, parses));
    }
}

/// The parse at slot `j` replaced by `p` of the same identity: the fold of
/// the new parses is the old fold with slot `j` updated in place, the key
/// is found at slot `j` (`IndexMap::get_full_mut`'s position), and the
/// identities stay distinct.
pub proof fn lemma_replace_is_refold<P, K, E>(
    key: spec_fn(P) -> K,
    entry: spec_fn(P) -> E,
    parses: Seq<P>,
    j: int,
    p: P,
)
    requires
        distinct_keys(key, parses),
        0 <= j < parses.len(),
        key(p) == key(parses[j]),
    ensures
        distinct_keys(key, parses.update(j, p)),
        position_of(folded(key, entry, parses), key(p)) == Some(j),
        folded(key, entry, parses.update(j, p)) == folded(key, entry, parses).update(
            j,
            (key(p), entry(p)),
        ),
{
    let new = parses.update(j, p);
    assert forall|a: int, b: int| 0 <= a < b < new.len() implies key(#[trigger] new[a]) != key(
        #[trigger] new[b],
    ) by {
        assert(key(new[a]) == key(parses[a]));
        assert(key(new[b]) == key(parses[b]));
    }
    lemma_folded_is_slots(key, entry, parses);
    lemma_folded_is_slots(key, entry, new);
    let m = slots(key, entry, parses);
    lemma_position_of(m, key(p));
    assert(m[j].0 == key(p));
    if position_of(m, key(p)) != Some(j) {
        let i = position_of(m, key(p))->Some_0;
        assert(m[i].0 == key(parses[i]));
        if i < j {
            assert(key(parses[i]) != key(parses[j]));
        }
    }
    assert(slots(key, entry, new) =~= m.update(j, (key(p), entry(p))));
}

/// Replacements made one after another, each `(slot, parse)`.
pub open spec fn replaced<P>(parses: Seq<P>, edits: Seq<(int, P)>) -> Seq<P>
    decreases edits.len(),
{
    if edits.len() == 0 {
        parses
    } else {
        let last = edits.last();
        replaced(parses, edits.drop_last()).update(last.0, last.1)
    }
}

/// Entries updated one after another, each `(slot, entry)` of an edit.
pub open spec fn updated<P, K, E>(
    key: spec_fn(P) -> K,
    entry: spec_fn(P) -> E,
    m: Seq<(K, E)>,
    edits: Seq<(int, P)>,
) -> Seq<(K, E)>
    decreases edits.len(),
{
    if edits.len() == 0 {
        m
    } else {
        let last = edits.last();
        updated(key, entry, m, edits.drop_last()).update(last.0, (key(last.1), entry(last.1)))
    }
}

/// Every edit replaces a parse by one of the same identity, at a slot of
/// the parses.
pub open spec fn keeps_identities<P, K>(key: spec_fn(P) -> K, parses: Seq<P>, edits: Seq<(int, P)>) -> bool {
    forall|e: int|
        0 <= e < edits.len() ==> 0 <= (#[trigger] edits[e]).0 < parses.len() && key(edits[e].1)
            == key(parses[edits[e].0])
}

/// A batch of edits that each keep their parse's identity, put in place one
/// after another, is the fold of the parses they leave: in place equals
/// folding again (`Index::replace` over `Index::replacements`).
pub proof fn lemma_replace_all_is_refold<P, K, E>(
    key: spec_fn(P) -> K,
    entry: spec_fn(P) -> E,
    parses: Seq<P>,
    edits: Seq<(int, P)>,
)
    requires
        distinct_keys(key, parses),
        keeps_identities(key, parses, edits),
    ensures
        replaced(parses, edits).len() == parses.len(),
        distinct_keys(key, replaced(parses, edits)),
        forall|i: int| 0 <= i < parses.len() ==> key(#[trigger] replaced(parses, edits)[i]) == key(parses[i]),
        folded(key, entry, replaced(parses, edits)) == updated(
            key,
            entry,
            folded(key, entry, parses),
            edits,
        ),
    decreases edits.len(),
{
    if edits.len() > 0 {
        let init = edits.drop_last();
        assert forall|e: int| 0 <= e < init.len() implies 0 <= (#[trigger] init[e]).0 < parses.len()
            && key(init[e].1) == key(parses[init[e].0]) by {
            assert(init[e] == edits[e]);
        }
        lemma_replace_all_is_refold(key, entry, parses, init);
        let before = replaced(parses, init);
        let last = edits.last();
        assert(last == edits[edits.len() - 1]);
        lemma_replace_is_refold(key, entry, before, last.0, last.1);
        assert forall|i: int| 0 <= i < parses.len() implies key(
            #[trigger] replaced(parses, edits)[i],
        ) == key(parses[i]) by {
            assert(replaced(parses, edits) == before.update(last.0, last.1));
        }
    }
}

} // verus!

// The slot bookkeeping of `Index::replacements` (#2630): which source each
// edit's document is the parse of, and that no two edits target one slot.
// Whether a source holds a document (`shares`, `Arc::ptr_eq`) is opaque.
verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
/// `Source`, opaque to the proofs.
pub struct ExSource(Source);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
/// `Document`, opaque to the proofs.
pub struct ExDocument(Document);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
/// `Replacement`, opaque to the proofs.
pub struct ExReplacement(Replacement);

/// The source holds `document` itself: the same allocation.
pub uninterp spec fn shares(source: Source, document: Arc<Document>) -> bool;

/// The slot an edit puts its document in.
pub(crate) uninterp spec fn slot_of(replacement: Replacement) -> usize;

/// `shares`: `Arc::ptr_eq`.
#[verifier::external_body]
fn holds_document(source: &Source, document: &Arc<Document>) -> (r: bool)
    ensures
        r == shares(*source, *document),
{
    Arc::ptr_eq(&source.document, document)
}

/// `slot_of`: the replacement's source.
#[verifier::external_body]
fn slot(replacement: &Replacement) -> (r: usize)
    ensures
        r == slot_of(*replacement),
{
    replacement.source
}

/// The one source that holds `document`: `None` when none does or several
/// do. It stops at the second.
fn sole_source(sources: &[Source], document: &Arc<Document>) -> (r: Option<usize>)
    ensures
        r is Some ==> {
            let i = r->Some_0 as int;
            &&& 0 <= i < sources.len()
            &&& shares(sources@[i], *document)
            &&& forall|j: int|
                0 <= j < sources.len() && j != i ==> !shares(#[trigger] sources@[j], *document)
        },
        r is None ==> (forall|j: int| 0 <= j < sources.len() ==> !shares(#[trigger] sources@[j], *document))
            || exists|i: int, j: int|
            0 <= i < j < sources.len() && shares(#[trigger] sources@[i], *document) && shares(
                #[trigger] sources@[j],
                *document,
            ),
{
    let mut found: Option<usize> = None;
    let mut i: usize = 0;
    while i < sources.len()
        invariant
            i <= sources.len(),
            found is None ==> forall|j: int| 0 <= j < i ==> !shares(#[trigger] sources@[j], *document),
            found is Some ==> {
                let f = found->Some_0 as int;
                &&& 0 <= f < i
                &&& shares(sources@[f], *document)
                &&& forall|j: int| 0 <= j < i && j != f ==> !shares(#[trigger] sources@[j], *document)
            },
        decreases sources.len() - i,
    {
        if holds_document(&sources[i], document) {
            if found.is_some() {
                proof {
                    assert(shares(sources@[found->Some_0 as int], *document));
                    assert(shares(sources@[i as int], *document));
                }
                return None;
            }
            found = Some(i);
        }
        i += 1;
    }
    found
}

/// No two of `edits` put their document in one slot.
fn distinct_slots(edits: &[Replacement]) -> (r: bool)
    ensures
        r == forall|a: int, b: int|
            0 <= a < b < edits.len() ==> slot_of(#[trigger] edits@[a]) != slot_of(#[trigger] edits@[b]),
{
    let mut b: usize = 0;
    while b < edits.len()
        invariant
            b <= edits.len(),
            forall|x: int, y: int|
                0 <= x < y < b ==> slot_of(#[trigger] edits@[x]) != slot_of(#[trigger] edits@[y]),
        decreases edits.len() - b,
    {
        let here = slot(&edits[b]);
        let mut a: usize = 0;
        while a < b
            invariant
                a <= b < edits.len(),
                here == slot_of(edits@[b as int]),
                forall|x: int| 0 <= x < a ==> slot_of(#[trigger] edits@[x]) != here,
                forall|x: int, y: int|
                    0 <= x < y < b ==> slot_of(#[trigger] edits@[x]) != slot_of(#[trigger] edits@[y]),
            decreases b - a,
        {
            if slot(&edits[a]) == here {
                return false;
            }
            a += 1;
        }
        b += 1;
    }
    true
}

} // verus!

/// Builds the index from the families' scans and each file's parse.
///
/// `parsed` must hold every file of every scan; `display_base` is the
/// directory the duplicate messages show paths from (the working directory).
pub fn assemble<S: std::hash::BuildHasher>(
    families: &[String],
    scans: &[FamilyScan],
    parsed: &HashMap<PathBuf, Arc<Parsed>, S>,
    display_base: &Path,
) -> Index {
    let mut index = Index {
        families: families.to_vec(),
        ..Index::default()
    };
    for family in families {
        index.objects.insert(family.clone(), IndexMap::new());
    }
    for family_scan in scans {
        match &family_scan.scan {
            Ok(scan) => index.nested.extend(scan.nested.iter().map(|path| Nested {
                path: path.clone(),
                folder: family_scan.folder.clone().unwrap_or_default(),
                family: family_scan.family.clone(),
            })),
            Err(problem) => index.skipped_folders.push(SkippedFolder {
                family: family_scan.family.clone(),
                path: family_scan.folder.clone(),
                problem: problem.clone(),
            }),
        }
    }
    // The parses, in discovery order (`ingest_all`, proved).
    ingest_all(&mut index, scans, parsed, display_base);
    references(&mut index);
    index
}

/// Takes in one listed file's parse: a load error for a file that did not
/// load, else its document ([`ingest`]).
fn take_in(
    index: &mut Index,
    family_scan: &FamilyScan,
    path: &Path,
    result: &Arc<Parsed>,
    display_base: &Path,
) {
    match result.as_ref() {
        Parsed::Failed(Failure { kind, error }) => index.load_errors.push(LoadError {
            path: path.to_path_buf(),
            family: family_scan.family.clone(),
            code: YAML_PARSE,
            error: error.clone(),
            message: None,
            failure: Some(*kind),
        }),
        Parsed::Document(document) => {
            ingest(index, &family_scan.family, path, document, display_base);
        }
    }
}

fn ingest(
    index: &mut Index,
    family: &str,
    path: &Path,
    document: &Arc<Document>,
    display_base: &Path,
) {
    let Some(root) = document.root_node() else {
        return;
    };
    index.sources.push(Source {
        path: path.to_path_buf(),
        family: family.to_owned(),
        document: Arc::clone(document),
    });
    let Some(id) = identifier(root) else {
        index.load_errors.push(LoadError {
            path: path.to_path_buf(),
            family: family.to_owned(),
            code: MISSING_UUID,
            error: "object YAML has no uuid".to_owned(),
            message: Some(format!("Object YAML has no uuid: {}", file_name(path))),
            failure: None,
        });
        return;
    };
    if !holds_name(id) {
        // A boolean, a sequence or a mapping names no object.
        index.load_errors.push(LoadError {
            path: path.to_path_buf(),
            family: family.to_owned(),
            code: MISSING_UUID,
            error: format!("object YAML uuid is a {}, not text", id.type_name()),
            message: Some(format!("Object YAML has no uuid: {}", file_name(path))),
            failure: None,
        });
        return;
    }
    let uuid = text(id);
    let bucket = index.objects.entry(family.to_owned()).or_default();
    // `assemble` ingests one family at a time and a scan lists a path once,
    // so the displaced file is never `path` itself.
    if let Some(previous) = bucket.get(&uuid)
        && let Some(displaced) = index.file_paths.get(&uuid)
    {
        let message = format!(
            "UUID {uuid} is also used by {}",
            shown_path(path, display_base)
        );
        index.duplicates.push(Duplicate {
            path: displaced.clone(),
            family: family.to_owned(),
            uuid: uuid.clone(),
            message,
            document: Arc::clone(&previous.document),
        });
    }
    bucket.insert(
        uuid.clone(),
        Object {
            uuid: uuid.clone(),
            family: family.to_owned(),
            path: path.to_path_buf(),
            document: Arc::clone(document),
        },
    );
    index.file_paths.insert(uuid.clone(), path.to_path_buf());
    if family == "objective" {
        index_signals(index, &uuid, root);
    }
}

/// The signal mappings an objective body authors.
fn objective_signals(root: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    let signals = block(root, "objective").and_then(|objective| objective.get("signals"));
    items(signals)
        .iter()
        .filter(|signal| matches!(signal.value(), Value::Map(_)))
}

/// `index_objective_signals`: a UUID already indexed under another objective,
/// or repeated in this one, keeps its first definition; a re-ingest of the
/// same objective replaces its own.
fn index_signals(index: &mut Index, objective: &str, root: Node<'_>) {
    let mut here: HashSet<String> = HashSet::new();
    for signal in objective_signals(root) {
        let Some(id) = signal.get("uuid").filter(|id| holds_name(*id)) else {
            continue;
        };
        let key = text(id);
        let elsewhere = index
            .signals
            .get(&key)
            .is_some_and(|existing| existing.owner != objective);
        if here.contains(&key) || elsewhere {
            continue;
        }
        index.signals.insert(
            key.clone(),
            Signal {
                uuid: key.clone(),
                owner: objective.to_owned(),
                node: signal.to_ref(),
            },
        );
        here.insert(key);
    }
}

/// The threats' chaining links: `{threat: {relation: [vector, ...]}}`.
type Chaining = IndexMap<String, IndexMap<String, Vec<String>>>;

fn references(index: &mut Index) {
    let mut found = Vec::new();
    let mut chaining = Chaining::new();
    for (family, objects) in &index.objects {
        for object in objects.values() {
            object_references(family, object, &mut found, &mut chaining);
        }
    }
    index.references = found;
    index.chaining = chaining;
}

/// Where the object that wrote `reference` is in index order: its family's
/// place, then its own in the family. The family is the one whose objects
/// write that kind of reference ([`object_references`]).
fn reference_position(
    objects: &IndexMap<String, IndexMap<String, Object>>,
    reference: &Reference,
) -> Option<(usize, usize)> {
    let family = match reference.kind {
        ReferenceKind::DetectionModel => "rule",
        ReferenceKind::Threat | ReferenceKind::Signal => "objective",
        ReferenceKind::Chaining { .. } => "threat",
    };
    let (family_at, _, members) = objects.get_full(family)?;
    Some((family_at, members.get_index_of(&reference.from)?))
}

/// A document read again that [`Index::replace`] puts in place of the one
/// indexed ([`Index::replacements`]).
#[derive(Debug)]
pub(crate) struct Replacement {
    /// Its file's place in [`Index::sources`].
    source: usize,
    /// The object's family.
    family: String,
    /// The object's UUID, the same before and after.
    uuid: String,
    /// The new document.
    document: Arc<Document>,
}

impl Replacement {
    /// The object it replaces the document of: its family and UUID.
    pub(crate) fn object(&self) -> (&str, &str) {
        (&self.family, &self.uuid)
    }
}

/// The references `object`, of `family`, writes, pushed to `found`, and its
/// chaining links, added to `chaining`.
fn object_references(
    family: &str,
    object: &Object,
    found: &mut Vec<Reference>,
    chaining: &mut Chaining,
) {
    let Some(root) = object.root() else {
        return;
    };
    let from = || object.uuid.clone();
    match family {
        "rule" => {
            if let Some(parent) = root.get("detection_model")
                && holds_name(parent)
            {
                found.push(Reference {
                    from: from(),
                    kind: ReferenceKind::DetectionModel,
                    target: text(parent),
                    field_path: vec!["detection_model".to_owned()],
                });
            }
        }
        "objective" => {
            let objective = block(root, "objective");
            for (position, threat) in items(objective.and_then(|o| o.get("threats")))
                .iter()
                .enumerate()
            {
                found.push(Reference {
                    from: from(),
                    kind: ReferenceKind::Threat,
                    target: text(threat),
                    field_path: vec![
                        "objective".to_owned(),
                        "threats".to_owned(),
                        position.to_string(),
                    ],
                });
            }
            let signals = objective.and_then(|o| o.get("signals"));
            for (position, signal) in items(signals).iter().enumerate() {
                if let Some(id) = signal.get("uuid").filter(|id| holds_name(*id)) {
                    found.push(Reference {
                        from: from(),
                        kind: ReferenceKind::Signal,
                        target: text(id),
                        field_path: vec![
                            "objective".to_owned(),
                            "signals".to_owned(),
                            position.to_string(),
                            "uuid".to_owned(),
                        ],
                    });
                }
            }
        }
        "threat" => {
            let links = items(block(root, "threat").and_then(|t| t.get("chaining")));
            if !links.is_empty() {
                chaining.entry(object.uuid.clone()).or_default();
            }
            for (position, link) in links.iter().enumerate() {
                if !matches!(link.value(), Value::Map(_)) {
                    continue;
                }
                let relation = link
                    .get("relation")
                    .filter(|r| holds_name(*r))
                    .map(|r| text(r));
                let Some(vector) = link.get("vector").filter(|v| holds_name(*v)) else {
                    continue;
                };
                let vector = text(vector);
                found.push(Reference {
                    from: from(),
                    kind: ReferenceKind::Chaining {
                        relation: relation.clone(),
                    },
                    target: vector.clone(),
                    field_path: vec![
                        "threat".to_owned(),
                        "chaining".to_owned(),
                        position.to_string(),
                        "vector".to_owned(),
                    ],
                });
                if let Some(relation) = relation {
                    let targets = chaining
                        .entry(object.uuid.clone())
                        .or_default()
                        .entry(relation)
                        .or_default();
                    if !targets.contains(&vector) {
                        targets.push(vector);
                    }
                }
            }
        }
        _ => {}
    }
}

impl Index {
    /// The signal `uuid` names: an exact key first, else the one whose key
    /// matches ignoring case (UUIDs compare case-insensitively, RFC 9562).
    /// Its `owner` is the objective that defines it.
    pub fn signal(&self, uuid: &str) -> Option<&Signal> {
        let needle = uuid.trim();
        self.signals.get(needle).or_else(|| {
            let folded = needle.to_lowercase();
            self.signals
                .iter()
                .find(|(key, _)| key.to_lowercase() == folded)
                .map(|(_, signal)| signal)
        })
    }

    /// Puts `document`, read from `path`, in `family` as the object `uuid`,
    /// replacing the one indexed there (the inflight preview's overlay,
    /// `apply_inflight_overlay`). `false`, changing nothing, when the index
    /// has no such family. An objective's signals are re-indexed with
    /// [`Self::reindex_signals`] once every object is in place, and the
    /// references and chains with [`Self::refresh_references`].
    pub fn overlay(
        &mut self,
        family: &str,
        uuid: &str,
        path: PathBuf,
        document: Arc<Document>,
    ) -> bool {
        let Some(bucket) = self.objects.get_mut(family) else {
            return false;
        };
        bucket.insert(
            uuid.to_owned(),
            Object {
                uuid: uuid.to_owned(),
                family: family.to_owned(),
                path: path.clone(),
                document,
            },
        );
        self.file_paths.insert(uuid.to_owned(), path);
        true
    }

    /// Indexes the signals of `objectives` again from their documents, after
    /// their documents were replaced (each objective's signals dropped, then
    /// indexed again, in order): a signal one of them
    /// no longer defines leaves the index, and one moved between two of them
    /// lands on the objective that defines it now, whichever was replaced
    /// first.
    pub fn reindex_signals(&mut self, objectives: &[String]) {
        self.signals
            .retain(|_, signal| !objectives.contains(&signal.owner));
        for uuid in objectives {
            let Some(document) = self
                .objects
                .get("objective")
                .and_then(|bucket| bucket.get(uuid))
                .map(|object| Arc::clone(&object.document))
            else {
                continue;
            };
            if let Some(root) = document.root_node() {
                index_signals(self, uuid, root);
            }
        }
    }

    /// Reads the references and the threats' chains again, after
    /// [`Self::overlay`].
    pub fn refresh_references(&mut self) {
        references(self);
    }

    /// How to put in place the documents of files read again, each
    /// `(path, before, after)`: `before` the parse the index was assembled
    /// from, `after` the new one. `Some` only when [`Self::replace`] then
    /// leaves the index [`assemble`] makes from the new parses: no UUID is
    /// used twice in a family, and each file is, before and after, a document
    /// whose UUID names the same object, indexed from that file alone, of a
    /// family other than the objectives (whose signals depend on each other's).
    pub(crate) fn replacements(
        &self,
        edits: &[(&Path, &Parsed, &Parsed)],
    ) -> Option<Vec<Replacement>> {
        if !self.duplicates.is_empty() {
            return None;
        }
        let found: Vec<Replacement> = edits
            .iter()
            .map(|&(path, before, after)| {
                let (Parsed::Document(before), Parsed::Document(after)) = (before, after) else {
                    return None;
                };
                let id = identifier(after.root_node()?).filter(|id| holds_name(*id))?;
                let uuid = text(id);
                // The index's sources share the parse's document: the one
                // source of this file is the one that holds it (`sole_source`,
                // proved), its slot.
                let position = sole_source(&self.sources, before)?;
                let source = self.sources.get(position)?;
                if source.path != path || source.family == "objective" {
                    return None;
                }
                let object = self.get(&source.family, &uuid)?;
                (object.path == path && Arc::ptr_eq(&object.document, before)).then(|| {
                    Replacement {
                        source: position,
                        family: source.family.clone(),
                        uuid,
                        document: Arc::clone(after),
                    }
                })
            })
            .collect::<Option<_>>()?;
        // Each edit has a slot of its own (`distinct_slots`, proved): the
        // edits' files are distinct, so this never refuses, but the batch is
        // put in place one slot at a time only when it is so.
        distinct_slots(&found).then_some(found)
    }

    /// Puts each of `replacements` in place: its document in its source and
    /// its object, its references and chaining links in place of the ones
    /// the document it replaces wrote, where they are in index order. The
    /// references the replaced documents wrote are returned.
    pub(crate) fn replace(&mut self, replacements: Vec<Replacement>) -> Vec<Reference> {
        let mut replaced = Vec::new();
        for replacement in replacements {
            let Replacement {
                source,
                family,
                uuid,
                document,
            } = replacement;
            if let Some(source) = self.sources.get_mut(source) {
                source.document = Arc::clone(&document);
            }
            let Some((family_at, _, objects)) = self.objects.get_full_mut(&family) else {
                continue;
            };
            let Some((object_at, _, object)) = objects.get_full_mut(&uuid) else {
                continue;
            };
            object.document = document;
            let mut found = Vec::new();
            let mut links = Chaining::new();
            object_references(&family, object, &mut found, &mut links);
            // References are in index order: by family, then by object.
            let here = Some((family_at, object_at));
            let objects = &self.objects;
            let start = self
                .references
                .partition_point(|reference| reference_position(objects, reference) < here);
            let end = self
                .references
                .partition_point(|reference| reference_position(objects, reference) <= here);
            replaced.extend(self.references.splice(start..end, found));
            if family == "threat" {
                self.chaining.shift_remove(&uuid);
                if let Some((threat, relations)) = links.pop() {
                    let threats = objects.get("threat");
                    let at = self.chaining.partition_point(|key, _| {
                        threats.and_then(|threats| threats.get_index_of(key)) < Some(object_at)
                    });
                    self.chaining.shift_insert(at, threat, relations);
                }
            }
        }
        replaced
    }

    /// The objects of `family`.
    pub fn family(&self, family: &str) -> impl Iterator<Item = &Object> {
        self.objects
            .get(family)
            .into_iter()
            .flat_map(IndexMap::values)
    }

    /// The rule objects, in the index's order.
    pub fn rules(&self) -> impl Iterator<Item = &Object> {
        self.family("rule")
    }

    /// The threat vectors.
    pub fn threats(&self) -> impl Iterator<Item = &Object> {
        self.family("threat")
    }

    /// The detection objectives.
    pub fn objectives(&self) -> impl Iterator<Item = &Object> {
        self.family("objective")
    }

    /// The object `uuid` of `family`.
    pub fn get(&self, family: &str, uuid: &str) -> Option<&Object> {
        self.objects.get(family)?.get(uuid)
    }

    /// The object `uuid`, looked up across the rules, threats and objectives
    /// in that order.
    pub fn lookup(&self, uuid: &str) -> Option<&Object> {
        ["rule", "threat", "objective"]
            .iter()
            .find_map(|family| self.get(family, uuid))
    }

    /// The file name of each UUID (`files`).
    pub fn files(&self) -> IndexMap<String, String> {
        self.objects
            .values()
            .flat_map(IndexMap::values)
            .map(|object| (object.uuid.clone(), object.file_name()))
            .collect()
    }

    /// How many objects the index holds.
    pub fn len(&self) -> usize {
        self.objects.values().map(IndexMap::len).sum()
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The references that name `uuid`.
    pub fn referrers<'a>(&'a self, uuid: &'a str) -> impl Iterator<Item = &'a Reference> + 'a {
        self.references
            .iter()
            .filter(move |reference| reference.target == uuid)
    }
}

#[cfg(test)]
mod posix_tests {
    use std::path::Path;

    use super::posix;

    #[test]
    fn a_path_has_one_slash_between_its_parts() {
        // #1614: the root is `/` itself, not a part joined with `/` (which
        // wrote `//ws` for an absolute path).
        for (path, shown) in [
            ("/ws", "/ws"),
            ("/ws/objects/rules", "/ws/objects/rules"),
            ("/", "/"),
            ("objects/rules/a.yaml", "objects/rules/a.yaml"),
            ("./objects", "./objects"),
            ("a", "a"),
            ("", ""),
        ] {
            assert_eq!(posix(Path::new(path)), shown, "{path}");
        }
    }

    #[cfg(windows)]
    #[test]
    fn a_windows_path_has_one_slash_between_its_parts() {
        // The root is `\` here: a drive or a share takes one `/` after it,
        // and a share's own `\` are written as `/` too.
        for (path, shown) in [
            (r"C:\ws\a", "C:/ws/a"),
            (r"C:\", "C:/"),
            (r"c:\ws", "c:/ws"),
            (r"C:foo", "C:foo"),
            (r"\ws\a", "/ws/a"),
            (r"\\server\share\ws\a", "//server/share/ws/a"),
            (r"\\?\C:\ws\a", "C:/ws/a"),
            (r"\\?\UNC\server\share\ws", "//server/share/ws"),
            (r"objects\rules", "objects/rules"),
        ] {
            assert_eq!(posix(Path::new(path)), shown, "{path}");
        }
    }
}
