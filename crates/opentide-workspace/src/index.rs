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

/// A signal definition of the workspace's signal library, indexed on its own: the first occurrence,
/// in index order, of its UUID (RFC 0011). [`Index::signals`] holds these and no other.
#[derive(Debug, Clone)]
pub struct Signal {
    /// Its UUID.
    pub uuid: String,
    /// The objective it is defined in.
    pub owner: String,
    /// The signal's mapping as written.
    pub node: NodeRef,
    /// The root of the document the definition is in: the owner's own, which is not the one
    /// [`Index::get`] gives when two files share the owner's UUID (`duplicate_id`).
    pub owner_node: NodeRef,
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
    /// A signal an objective binds (`objective.signals[].reuse`, `objective::1.1`).
    Binding,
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
            Self::Binding => "binding",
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
    /// Objects by family, then by UUID, in the order the registry met them. Put an object in
    /// place with [`Index::overlay`]: of an edit of this map, [`Index::object`] sees that a
    /// family's count or its last object changed, so an object that replaces another in the
    /// middle is found by its UUID as written only, not in another case.
    pub objects: IndexMap<String, IndexMap<String, Object>>,
    /// The file each UUID was last read from, across families
    /// (`file_paths`).
    pub file_paths: IndexMap<String, PathBuf>,
    /// The signal library by UUID as written: each definition that is the first occurrence of its
    /// UUID (compared without regard to case) in index order, which is the families in order, an
    /// object's own UUID before the definitions of its `signals`. A definition whose UUID an
    /// earlier object or definition already uses is not here ([`Index::signal`]).
    pub signals: IndexMap<String, Signal>,
    /// [`Self::signals`]' keys in lower case, each with its place there: [`Index::signal`]'s
    /// answer for a UUID written in another case, in one lookup. (An ordered map, so two
    /// indexes built from the same files print alike.)
    folded_signals: IndexMap<String, usize>,
    /// Each family's UUIDs in lower case, each with its place in [`Self::objects`]'s map of that
    /// family: [`Index::object`]'s answer for a UUID written in another case than the object's,
    /// in one lookup. Two objects of a family whose UUIDs fold together are in index order, and
    /// the first one keeps the key. Kept by [`Index::overlay`] and the load as they file an object.
    folded_objects: IndexMap<String, IndexMap<String, usize>>,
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
pub(crate) fn identifier(root: Node<'_>) -> Option<Node<'_>> {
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
/// `scan_files`, as the scan holds them.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == scan_files(*family_scan))]
pub(crate) fn files_of(family_scan: &FamilyScan) -> &[PathBuf] {
    match &family_scan.scan {
        Ok(scan) => &scan.files,
        Err(_) => &[],
    }
}

/// `parse_of`: one look-up in the cache.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Some == parse_of(*parsed, *path) is Some,
        r is Some ==> *r->Some_0 == parse_of(*parsed, *path)->Some_0,
)]
fn lookup<'p, S: std::hash::BuildHasher>(
    parsed: &'p HashMap<PathBuf, Arc<Parsed>, S>,
    path: &PathBuf,
) -> Option<&'p Arc<Parsed>> {
    parsed.get(path)
}

/// `step`: `take_in`.
#[verus_verify(external_body)]
#[expect(
    clippy::ptr_arg,
    reason = "the model is over `PathBuf`, what a scan lists"
)]
#[verus_spec(
    ensures
        *final(index) == step(*old(index), *family_scan, *path, *result, display_base),
)]
fn take_step(
    index: &mut Index,
    family_scan: &FamilyScan,
    path: &PathBuf,
    result: &Arc<Parsed>,
    display_base: &Path,
) {
    take_in(index, family_scan, path, result, display_base);
}

/// Takes in every listed file's parse, in discovery order, each once: the
/// index after it is `assembled` over `discovery_order`.
#[verus_spec(
    ensures
        *final(index) == assembled(*old(index), discovery_order(scans@, *parsed), display_base),
)]
fn ingest_all<S: std::hash::BuildHasher>(
    index: &mut Index,
    scans: &[FamilyScan],
    parsed: &HashMap<PathBuf, Arc<Parsed>, S>,
    display_base: &Path,
) {
    proof_decl! { let ghost start = *index; }
    let mut s: usize = 0;
    proof! {
        assert(scans@.take(0) =~= Seq::<FamilyScan>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= scans.len(),
            *index == assembled(
                start,
                discovery_order(scans@.take(s as int), *parsed),
                display_base,
            ),
        decreases scans.len() - s,
    ))]
    while s < scans.len() {
        let family_scan = &scans[s];
        let files = files_of(family_scan);
        proof_decl! { let ghost done = discovery_order(scans@.take(s as int), *parsed); }
        let mut f: usize = 0;
        proof! {
            assert(files@.take(0) =~= Seq::<PathBuf>::empty());
            assert(done + scan_slots(*family_scan, files@.take(0), *parsed) =~= done);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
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
        ))]
        while f < files.len() {
            let path = &files[f];
            proof_decl! { let ghost before = done + scan_slots(*family_scan, files@.take(f as int), *parsed); }
            proof! {
                assert(files@.take(f + 1).drop_last() =~= files@.take(f as int));
                assert(files@.take(f + 1).last() == files@[f as int]);
            }
            if let Some(result) = lookup(parsed, path) {
                take_step(index, family_scan, path, result, display_base);
                proof! {
                    let slot = (*family_scan, *path, *result);
                    assert(done + scan_slots(*family_scan, files@.take(f + 1), *parsed)
                        =~= before.push(slot));
                    assert(before.push(slot).drop_last() =~= before);
                };
            } else {
                proof! {
                    assert(done + scan_slots(*family_scan, files@.take(f + 1), *parsed)
                        =~= before);
                };
            }
            f += 1;
        }
        proof! {
            assert(files@.take(files.len() as int) =~= files@);
            assert(scans@.take(s + 1).drop_last() =~= scans@.take(s as int));
            assert(scans@.take(s + 1).last() == scans@[s as int]);
        }
        s += 1;
    }
    proof! {
        assert(scans@.take(scans.len() as int) =~= scans@);
    };
}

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
pub open spec fn folded<P, K, E>(
    key: spec_fn(P) -> K,
    entry: spec_fn(P) -> E,
    parses: Seq<P>,
) -> Seq<(K, E)>
    decreases parses.len(),
{
    if parses.len() == 0 {
        Seq::empty()
    } else {
        insert_entry(
            folded(key, entry, parses.drop_last()),
            key(parses.last()),
            entry(parses.last()),
        )
    }
}

/// No two parses have the same identity (`Index::duplicates` is empty).
pub open spec fn distinct_keys<P, K>(key: spec_fn(P) -> K, parses: Seq<P>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < parses.len() ==> key(#[trigger] parses[i]) != key(#[trigger] parses[j])
}

/// One entry per parse, in order.
pub open spec fn slots<P, K, E>(
    key: spec_fn(P) -> K,
    entry: spec_fn(P) -> E,
    parses: Seq<P>,
) -> Seq<(K, E)> {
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
        assert forall|i: int, j: int| 0 <= i < j < init.len() implies key(#[trigger] init[i])
            != key(#[trigger] init[j]) by {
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
pub open spec fn keeps_identities<P, K>(
    key: spec_fn(P) -> K,
    parses: Seq<P>,
    edits: Seq<(int, P)>,
) -> bool {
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
        forall|i: int|
            0 <= i < parses.len() ==> key(#[trigger] replaced(parses, edits)[i]) == key(parses[i]),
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
/// `shares`: `Arc::ptr_eq`.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == shares(*source, *document))]
fn holds_document(source: &Source, document: &Arc<Document>) -> bool {
    Arc::ptr_eq(&source.document, document)
}

/// `slot_of`: the replacement's source.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == slot_of(*replacement))]
fn slot(replacement: &Replacement) -> usize {
    replacement.source
}

/// The one source that holds `document`: `None` when none does or several
/// do. It stops at the second.
#[verus_spec(r =>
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
)]
fn sole_source(sources: &[Source], document: &Arc<Document>) -> Option<usize> {
    let mut found: Option<usize> = None;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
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
    ))]
    while i < sources.len() {
        if holds_document(&sources[i], document) {
            if found.is_some() {
                proof! {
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
#[verus_spec(r =>
    ensures
        r == forall|a: int, b: int|
            0 <= a < b < edits.len() ==> slot_of(#[trigger] edits@[a]) != slot_of(#[trigger] edits@[b]),
)]
fn distinct_slots(edits: &[Replacement]) -> bool {
    let mut b: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b <= edits.len(),
            forall|x: int, y: int|
                0 <= x < y < b ==> slot_of(#[trigger] edits@[x]) != slot_of(#[trigger] edits@[y]),
        decreases edits.len() - b,
    ))]
    while b < edits.len() {
        let here = slot(&edits[b]);
        let mut a: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                a <= b < edits.len(),
                here == slot_of(edits@[b as int]),
                forall|x: int| 0 <= x < a ==> slot_of(#[trigger] edits@[x]) != here,
                forall|x: int, y: int|
                    0 <= x < y < b ==> slot_of(#[trigger] edits@[x]) != slot_of(#[trigger] edits@[y]),
            decreases b - a,
        ))]
        while a < b {
            if slot(&edits[a]) == here {
                return false;
            }
            a += 1;
        }
        b += 1;
    }
    true
}

// Where `Index::replace` splices an object's references (#2630): the two
// bounds of the run of references its object wrote, by a proved binary
// search, and, over the model of the references as the refold writes them
// (each object's block in index order, `flat`), that the bounds are its block
// and the splice is the refold with that block replaced. Where a reference's
// object is (`reference_position`, two `IndexMap` look-ups) is opaque.
/// `place_of`: `reference_position`.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == place_of(*objects, *reference))]
fn place(objects: &Objects, reference: &Reference) -> Place {
    reference_position(objects, reference)
}

/// `left_of`, computed.
#[verus_spec(r => ensures r == left_of(place, here, or_equal))]
fn is_left_of(place: Place, here: Place, or_equal: bool) -> bool {
    match (place, here) {
        (None, None) => or_equal,
        (None, Some(_)) => true,
        (Some(_), None) => false,
        (Some(x), Some(y)) => x.0 < y.0 || (x.0 == y.0 && (x.1 < y.1 || (or_equal && x.1 == y.1))),
    }
}

/// The first position from `from` at which a reference is no longer left of
/// `here` (`partition_point` of `left_of`), by binary search: every
/// reference before it, from `from`, is left of it, the one at it is not.
/// For references in index order that is the only such position
/// (`lemma_bounds_are_the_block`).
#[verus_spec(r =>
    requires
        from <= references.len(),
    ensures
        from <= r <= references.len(),
        r == from || left_of(place_of(*objects, references@[r - 1]), here, or_equal),
        r == references.len() || !left_of(place_of(*objects, references@[r as int]), here, or_equal),
)]
fn bound(
    objects: &Objects,
    references: &[Reference],
    from: usize,
    here: Place,
    or_equal: bool,
) -> usize {
    let mut lo = from;
    let mut hi = references.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= lo <= hi <= references.len(),
            lo == from || left_of(place_of(*objects, references@[lo - 1]), here, or_equal),
            hi == references.len() || !left_of(place_of(*objects, references@[hi as int]), here, or_equal),
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if is_left_of(place(objects, &references[mid]), here, or_equal) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// `Vec::splice`: `start..end` of `references` replaced by `found`, the
/// references it held returned.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        start <= end <= old(references).len(),
    ensures
        final(references)@ == old(references)@.take(start as int) + found@ + old(references)@.skip(end as int),
        r@ == old(references)@.subrange(start as int, end as int),
)]
fn splice_references(
    references: &mut Vec<Reference>,
    start: usize,
    end: usize,
    found: Vec<Reference>,
) -> Vec<Reference> {
    references.splice(start..end, found).collect()
}

/// Where `here`'s references are in `references`, `found` spliced in their
/// place: the references they replace are returned. The bounds are those of
/// `bound`; for references in index order, `lemma_bounds_are_the_block`.
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<(int, int)>
    ensures
        ({
            let (start, end) = r_ghost@;
            &&& 0 <= start <= end <= old(references).len()
            &&& start == 0 || left_of(place_of(*objects, old(references)@[start - 1]), here, false)
            &&& start == old(references).len() || !left_of(place_of(*objects, old(references)@[start]), here, false)
            &&& end == start || left_of(place_of(*objects, old(references)@[end - 1]), here, true)
            &&& end == old(references).len() || !left_of(place_of(*objects, old(references)@[end]), here, true)
            &&& final(references)@ == old(references)@.take(start) + found@ + old(references)@.skip(end)
            &&& r@ == old(references)@.subrange(start, end)
        }),
)]
fn splice_run(
    objects: &Objects,
    references: &mut Vec<Reference>,
    here: Place,
    found: Vec<Reference>,
) -> Vec<Reference> {
    let start = bound(objects, references.as_slice(), 0, here, false);
    let end = bound(objects, references.as_slice(), start, here, true);
    let removed = splice_references(references, start, end, found);
    proof_decl! { let ghost ghost_out = (start as int, end as int); }
    proof_with! { |= Ghost(ghost_out) }
    removed
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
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

/// A scan's slots read only the parses of its files: two caches that agree
/// on them give the same slots.
proof fn lemma_scan_slots_agree<S>(
    scan: FamilyScan,
    files: Seq<PathBuf>,
    a: HashMap<PathBuf, Arc<Parsed>, S>,
    b: HashMap<PathBuf, Arc<Parsed>, S>,
)
    requires
        forall|i: int|
            0 <= i < files.len() ==> parse_of(a, #[trigger] files[i]) == parse_of(b, files[i]),
    ensures
        scan_slots(scan, files, a) == scan_slots(scan, files, b),
    decreases files.len(),
{
    if files.len() > 0 {
        let init = files.drop_last();
        assert forall|i: int| 0 <= i < init.len() implies parse_of(a, #[trigger] init[i])
            == parse_of(b, init[i]) by {
            assert(init[i] == files[i]);
        }
        lemma_scan_slots_agree(scan, init, a, b);
        assert(parse_of(a, files.last()) == parse_of(b, files[files.len() - 1]));
    }
}

/// Discovery order reads only the parses of the listed files: two caches
/// that agree on every file every scan lists give the same slots, so
/// `ingest_all` folds them into the same index.
pub proof fn lemma_discovery_order_agrees<S>(
    scans: Seq<FamilyScan>,
    a: HashMap<PathBuf, Arc<Parsed>, S>,
    b: HashMap<PathBuf, Arc<Parsed>, S>,
)
    requires
        forall|s: int, i: int|
            0 <= s < scans.len() && 0 <= i < scan_files(scans[s]).len() ==> parse_of(
                a,
                #[trigger] scan_files(scans[s])[i],
            ) == parse_of(b, scan_files(scans[s])[i]),
    ensures
        discovery_order(scans, a) == discovery_order(scans, b),
    decreases scans.len(),
{
    if scans.len() > 0 {
        let init = scans.drop_last();
        assert forall|s: int, i: int|
            0 <= s < init.len() && 0 <= i < scan_files(init[s]).len() implies parse_of(
            a,
            #[trigger] scan_files(init[s])[i],
        ) == parse_of(b, scan_files(init[s])[i]) by {
            assert(init[s] == scans[s]);
        }
        lemma_discovery_order_agrees(init, a, b);
        let last = scans.last();
        let n = scans.len() - 1;
        assert(last == scans[n]);
        assert forall|i: int| 0 <= i < scan_files(last).len() implies parse_of(
            a,
            #[trigger] scan_files(last)[i],
        ) == parse_of(b, scan_files(last)[i]) by {
            assert(parse_of(a, scan_files(scans[n])[i]) == parse_of(b, scan_files(scans[n])[i]));
        }
        lemma_scan_slots_agree(last, scan_files(last), a, b);
    }
}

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

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
/// `Reference`, opaque to the proofs.
pub struct ExReference(Reference);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
/// `Object`, opaque to the proofs.
pub struct ExObject(Object);

/// The index's objects: by family, then by UUID.
pub type Objects = IndexMap<String, IndexMap<String, Object>>;

/// A place in index order: a family's, then an object's in it; `None`
/// before every other.
pub type Place = Option<(usize, usize)>;

/// Where the object that wrote `reference` is in index order
/// (`reference_position`).
pub uninterp spec fn place_of(objects: Objects, reference: Reference) -> Place;

/// `a` comes before `b` in index order (`Option`'s and the tuple's `<`).
pub open spec fn place_lt(a: Place, b: Place) -> bool {
    match (a, b) {
        (None, None) => false,
        (None, Some(_)) => true,
        (Some(_), None) => false,
        (Some(x), Some(y)) => x.0 < y.0 || (x.0 == y.0 && x.1 < y.1),
    }
}

/// Whether a reference at `place` is left of the run of `here`'s
/// references (`<`), or of its end (`<=`, with `or_equal`).
pub open spec fn left_of(place: Place, here: Place, or_equal: bool) -> bool {
    place_lt(place, here) || (or_equal && place == here)
}

// ---- The model: the references as the refold writes them. ----
/// Each object's references in turn, in index order: what `references`
/// builds from every object.
pub open spec fn flat<R>(blocks: Seq<Seq<R>>) -> Seq<R>
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        Seq::empty()
    } else {
        flat(blocks.drop_last()) + blocks.last()
    }
}

/// Where object `b`'s block starts in `flat(blocks)`.
pub open spec fn block_start<R>(blocks: Seq<Seq<R>>, b: int) -> int {
    flat(blocks.take(b)).len() as int
}

/// The references are each object's block in index order: every reference
/// of block `b` is at `places[b]`, and the places rise strictly.
pub open spec fn in_index_order(places: Seq<Place>, blocks: Seq<Seq<Place>>) -> bool {
    &&& places.len() == blocks.len()
    &&& forall|a: int, b: int|
        0 <= a < b < places.len() ==> place_lt(#[trigger] places[a], #[trigger] places[b])
    &&& forall|b: int, j: int|
        0 <= b < blocks.len() && 0 <= j < blocks[b].len() ==> #[trigger] blocks[b][j] == places[b]
}

/// `flat` of a concatenation.
proof fn lemma_flat_concat<R>(a: Seq<Seq<R>>, b: Seq<Seq<R>>)
    ensures
        flat(a + b) == flat(a) + flat(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(flat(a) + flat(b) =~= flat(a));
    } else {
        lemma_flat_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(flat(a) + flat(b) =~= flat(a) + flat(b.drop_last()) + b.last());
    }
}

/// `flat` around block `t`: the blocks before it, it, the blocks after it.
proof fn lemma_flat_split<R>(blocks: Seq<Seq<R>>, t: int)
    requires
        0 <= t < blocks.len(),
    ensures
        flat(blocks) == flat(blocks.take(t)) + blocks[t] + flat(blocks.skip(t + 1)),
        flat(blocks.take(t + 1)) == flat(blocks.take(t)) + blocks[t],
{
    assert(blocks =~= blocks.take(t + 1) + blocks.skip(t + 1));
    lemma_flat_concat(blocks.take(t + 1), blocks.skip(t + 1));
    assert(blocks.take(t + 1).drop_last() =~= blocks.take(t));
    assert(blocks.take(t + 1).last() == blocks[t]);
}

/// Block starts rise with the block: a block ends where the next starts.
proof fn lemma_starts_rise<R>(blocks: Seq<Seq<R>>, a: int, b: int)
    requires
        0 <= a <= b <= blocks.len(),
    ensures
        block_start(blocks, a) <= block_start(blocks, b),
        a < b ==> block_start(blocks, a) + blocks[a].len() <= block_start(blocks, b),
    decreases b - a,
{
    if a < b {
        lemma_flat_split(blocks, a);
        lemma_starts_rise(blocks, a + 1, b);
    }
}

/// Every element of `flat(blocks)` is in one block: element `i` is block
/// `b`'s element `i - block_start(b)`.
proof fn lemma_in_a_block<R>(blocks: Seq<Seq<R>>, i: int) -> (b: int)
    requires
        0 <= i < flat(blocks).len(),
    ensures
        0 <= b < blocks.len(),
        block_start(blocks, b) <= i < block_start(blocks, b) + blocks[b].len(),
        flat(blocks)[i] == blocks[b][i - block_start(blocks, b)],
    decreases blocks.len(),
{
    let init = blocks.drop_last();
    let n = blocks.len() - 1;
    assert(blocks.take(n) =~= init);
    if i < flat(init).len() {
        let b = lemma_in_a_block(init, i);
        assert(init.take(b) =~= blocks.take(b));
        assert(init[b] == blocks[b]);
        b
    } else {
        n
    }
}

/// For references in index order, a position from which every reference
/// before is left of the run of block `t`'s place and the one at it is not
/// is block `t`'s start; with `or_equal`, its end.
pub proof fn lemma_bounds_are_the_block(
    places: Seq<Place>,
    blocks: Seq<Seq<Place>>,
    t: int,
    r: int,
    or_equal: bool,
)
    requires
        in_index_order(places, blocks),
        0 <= t < blocks.len(),
        0 <= r <= flat(blocks).len(),
        r == 0 || left_of(flat(blocks)[r - 1], places[t], or_equal),
        r == flat(blocks).len() || !left_of(flat(blocks)[r], places[t], or_equal),
    ensures
        r == block_start(blocks, t) + if or_equal {
            blocks[t].len() as int
        } else {
            0int
        },
{
    let goal = block_start(blocks, t) + if or_equal {
        blocks[t].len() as int
    } else {
        0int
    };
    lemma_starts_rise(blocks, t, blocks.len() as int);
    assert(blocks.take(blocks.len() as int) =~= blocks);
    lemma_flat_split(blocks, t);
    if r < goal {
        // The reference at `r` is in block `t` (with `or_equal`) or before
        // it: left of the run's place, or the place itself.
        let b = lemma_in_a_block(blocks, r);
        if b > t {
            lemma_starts_rise(blocks, t, b);
        }
        assert(b <= t);
        if b < t {
            assert(place_lt(places[b], places[t]));
        }
    } else if r > goal {
        // The reference at `r - 1` is in block `t` (without `or_equal`) or
        // after it: not left of it.
        let b = lemma_in_a_block(blocks, r - 1);
        if b < t {
            lemma_starts_rise(blocks, b, t);
        }
        assert(b >= t);
        if b > t {
            assert(place_lt(places[t], places[b]));
            assert(!place_lt(places[b], places[t]));
        }
    }
}

/// The places of `flat(blocks)` are `flat` of each block's places.
proof fn lemma_flat_places(objects: Objects, blocks: Seq<Seq<Reference>>)
    ensures
        flat(blocks).map_values(|x: Reference| place_of(objects, x)) == flat(
            places_of(objects, blocks),
        ),
        forall|b: int|
            0 <= b <= blocks.len() ==> #[trigger] block_start(blocks, b) == block_start(
                places_of(objects, blocks),
                b,
            ),
    decreases blocks.len(),
{
    let ps = places_of(objects, blocks);
    if blocks.len() > 0 {
        let init = blocks.drop_last();
        lemma_flat_places(objects, init);
        assert(ps.drop_last() =~= places_of(objects, init));
        assert(flat(blocks).map_values(|x: Reference| place_of(objects, x)) =~= flat(
            init,
        ).map_values(|x: Reference| place_of(objects, x)) + blocks.last().map_values(
            |x: Reference| place_of(objects, x),
        ));
        assert forall|b: int| 0 <= b <= blocks.len() implies #[trigger] block_start(blocks, b)
            == block_start(ps, b) by {
            if b < blocks.len() {
                assert(blocks.take(b) =~= init.take(b));
                assert(ps.take(b) =~= places_of(objects, init).take(b));
                assert(block_start(init, b) == block_start(places_of(objects, init), b));
            } else {
                assert(blocks.take(b) =~= blocks);
                assert(ps.take(b) =~= ps);
                assert(flat(blocks).map_values(|x: Reference| place_of(objects, x)).len() == flat(
                    blocks,
                ).len());
            }
        }
    } else {
        assert(flat(blocks).map_values(|x: Reference| place_of(objects, x)) =~= Seq::<
            Place,
        >::empty());
        assert forall|b: int| 0 <= b <= blocks.len() implies #[trigger] block_start(blocks, b)
            == block_start(ps, b) by {
            assert(blocks.take(b) =~= blocks);
            assert(ps.take(b) =~= ps);
        }
    }
}

/// Each block's references as their places.
pub open spec fn places_of(objects: Objects, blocks: Seq<Seq<Reference>>) -> Seq<Seq<Place>> {
    blocks.map_values(|block: Seq<Reference>| block.map_values(|x: Reference| place_of(objects, x)))
}

/// What `splice_run` does to references in index order (each object's
/// block, the blocks' places rising): it replaces exactly object `t`'s block
/// by `found`, so the references are the refold's with that block replaced,
/// and it returns that block.
pub proof fn lemma_splice_run_is_refold(
    objects: Objects,
    blocks: Seq<Seq<Reference>>,
    places: Seq<Place>,
    t: int,
    start: int,
    end: int,
    found: Seq<Reference>,
)
    requires
        in_index_order(places, places_of(objects, blocks)),
        0 <= t < blocks.len(),
        0 <= start <= end <= flat(blocks).len(),
        start == 0 || left_of(place_of(objects, flat(blocks)[start - 1]), places[t], false),
        start == flat(blocks).len() || !left_of(
            place_of(objects, flat(blocks)[start]),
            places[t],
            false,
        ),
        end == start || left_of(place_of(objects, flat(blocks)[end - 1]), places[t], true),
        end == flat(blocks).len() || !left_of(
            place_of(objects, flat(blocks)[end]),
            places[t],
            true,
        ),
    ensures
        start == block_start(blocks, t),
        end == block_start(blocks, t) + blocks[t].len(),
        flat(blocks).subrange(start, end) == blocks[t],
        flat(blocks).take(start) + found + flat(blocks).skip(end) == flat(blocks.update(t, found)),
{
    let ps = places_of(objects, blocks);
    let refs = flat(blocks);
    lemma_flat_places(objects, blocks);
    let pl = flat(ps);
    assert(pl.len() == refs.len());
    assert forall|i: int| 0 <= i < refs.len() implies #[trigger] pl[i] == place_of(
        objects,
        refs[i],
    ) by {
        assert(refs.map_values(|x: Reference| place_of(objects, x))[i] == place_of(
            objects,
            refs[i],
        ));
    }
    assert(ps[t].len() == blocks[t].len());
    lemma_bounds_are_the_block(places, ps, t, start, false);
    // `end` is a bound from `start`: before `start` every place is left of
    // the run (so also of its end), which `lemma_bounds_are_the_block` needs
    // only at `end - 1`.
    if end == start && start > 0 {
        assert(left_of(pl[start - 1], places[t], true));
    }
    lemma_bounds_are_the_block(places, ps, t, end, true);
    lemma_flat_split(blocks, t);
    assert(block_start(blocks, t) == block_start(ps, t));
    assert(start == flat(blocks.take(t)).len());
    assert(end == start + blocks[t].len());
    assert(refs.subrange(start, end) =~= blocks[t]);
    lemma_splice_is_refold(blocks, t, found);
}

/// The splice of block `t`'s run by `found` is the refold with block `t`
/// replaced: the references stay in index order when `found` is the
/// object's own (at its place).
pub proof fn lemma_splice_is_refold<R>(blocks: Seq<Seq<R>>, t: int, found: Seq<R>)
    requires
        0 <= t < blocks.len(),
    ensures
        flat(blocks).take(block_start(blocks, t)) + found + flat(blocks).skip(
            block_start(blocks, t) + blocks[t].len(),
        ) == flat(blocks.update(t, found)),
{
    let u = blocks.update(t, found);
    lemma_flat_split(blocks, t);
    lemma_flat_split(u, t);
    assert(u.take(t) =~= blocks.take(t));
    assert(u.skip(t + 1) =~= blocks.skip(t + 1));
    let f = flat(blocks);
    let s = block_start(blocks, t);
    assert(f.take(s) =~= flat(blocks.take(t)));
    assert(f.skip(s + blocks[t].len()) =~= flat(blocks.skip(t + 1)));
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
            Ok(scan) => {
                index.nested.extend(scan.nested.iter().map(|path| Nested {
                    path: path.clone(),
                    folder: family_scan.folder.clone().unwrap_or_default(),
                    family: family_scan.family.clone(),
                }));
                for (path, cause) in &scan.unreadable {
                    index
                        .load_errors
                        .push(unread_folder(family_scan, path, cause, display_base));
                }
            }
            Err(problem) => {
                let cause = match problem {
                    FolderProblem::Missing => None,
                    FolderProblem::NotADirectory => Some("it is not a folder"),
                    FolderProblem::Unreadable(cause) => Some(cause.as_str()),
                };
                if let (Some(path), Some(cause)) = (&family_scan.folder, cause) {
                    index
                        .load_errors
                        .push(unread_folder(family_scan, path, cause, display_base));
                }
                index.skipped_folders.push(SkippedFolder {
                    family: family_scan.family.clone(),
                    path: family_scan.folder.clone(),
                    problem: problem.clone(),
                });
            }
        }
    }
    // The parses, in discovery order (`ingest_all`, proved).
    ingest_all(&mut index, scans, parsed, display_base);
    index.rebuild_signals();
    references(&mut index);
    index
}

/// The load error of a folder whose objects could not be listed: what is in
/// it is unknown, not absent.
fn unread_folder(
    family_scan: &FamilyScan,
    path: &Path,
    cause: &str,
    display_base: &Path,
) -> LoadError {
    LoadError {
        path: path.to_path_buf(),
        family: family_scan.family.clone(),
        code: YAML_PARSE,
        error: cause.to_owned(),
        message: Some(format!(
            "Could not read object folder {}: {cause}",
            shown_path(path, display_base)
        )),
        failure: Some(crate::load::FailureKind::Unreadable),
    }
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
    file_folded(&mut index.folded_objects, &index.objects, family, &uuid);
}

/// A UUID as objects and signals are compared: its ASCII letters in lower case, every other
/// character as written (RFC 0011: every UUID comparison ignores case). It is
/// [`opentide_core::ids::fold_case`], the one fold `validate` and the editor share. Borrowed
/// when it is lower case already, which a lookup of a canonical UUID always is.
pub use opentide_core::ids::fold_case as fold_uuid;

thread_local! {
    /// How many families [`Index::object`] scanned object by object on this thread: the test that
    /// holds a UUID no object has to none reads it (a work count, not a wall clock).
    static FAMILY_SCANS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Whether every object of `bucket`, a family's, is filed in `filed` under a folded UUID of its
/// own: then a folded UUID `filed` lacks names none of them. Asked at every miss, so of the count
/// and the last object alone, one of which an object removed or added changes
/// ([`Index::objects`] says what stays unseen).
fn all_filed(bucket: &IndexMap<String, Object>, filed: Option<&IndexMap<String, usize>>) -> bool {
    bucket.last().is_none_or(|(last, _)| {
        filed.is_some_and(|filed| {
            filed.len() == bucket.len() && filed.contains_key(fold_uuid(last).as_ref())
        })
    })
}

/// Files the object `uuid` of `family` under its folded UUID in `folded`, unless an earlier
/// object of the family already is (the first of two that fold together keeps the key).
fn file_folded(
    folded: &mut IndexMap<String, IndexMap<String, usize>>,
    objects: &IndexMap<String, IndexMap<String, Object>>,
    family: &str,
    uuid: &str,
) {
    let Some(at) = objects
        .get(family)
        .and_then(|bucket| bucket.get_index_of(uuid))
    else {
        return;
    };
    let key = fold_uuid(uuid).into_owned();
    folded
        .entry(family.to_owned())
        .or_default()
        .entry(key)
        .or_insert(at);
}

/// The `uuid` of a signal definition: an entry of `objective.signals` that is a mapping with a
/// `uuid` that holds a name and no `reuse` (a binding, or an entry mixing the two, defines
/// nothing).
pub(crate) fn definition_uuid(entry: Node<'_>) -> Option<Node<'_>> {
    if !matches!(entry.value(), Value::Map(_)) || entry.get("reuse").is_some() {
        return None;
    }
    entry.get("uuid").filter(|id| holds_name(*id))
}

/// A scalar as its text, borrowed where it is a string: what `node.to_string()` makes.
pub(crate) fn scalar_text(node: Node<'_>) -> std::borrow::Cow<'_, str> {
    match node.value() {
        Value::Str(text) | Value::Datetime(text) => std::borrow::Cow::Borrowed(text),
        _ => std::borrow::Cow::Owned(node.to_string()),
    }
}

/// The node `validate`'s UUID scan lists for an object file: its `metadata.uuid`, when that holds
/// a name. (The object's identity is [`identifier`], which prefers a top-level `uuid`; the two
/// differ in a file that has both. An object claims its `metadata.uuid`, RFC 0011.)
pub(crate) fn metadata_uuid_node(root: Node<'_>) -> Option<Node<'_>> {
    root.get("metadata")
        .filter(|m| matches!(m.value(), Value::Map(_)))
        .and_then(|m| m.get("uuid"))
        .filter(|uuid| holds_name(*uuid))
}

/// An identifier an object file uses, in index order.
pub(crate) struct Claim<'a> {
    /// The file it is in.
    pub source: &'a Source,
    /// The root of the file's document.
    pub root: Node<'a>,
    /// The node that holds the UUID.
    pub uuid: Node<'a>,
    /// What the UUID names: the object (the root), or the signal's mapping.
    pub holder: Node<'a>,
    /// For a signal, its place in the objective's `signals`; `None` for the object's own.
    pub signal: Option<usize>,
}

/// Every identifier the object files use, in index order: the sources in order (the families in
/// order, inside one the files as discovered), and in a file its `metadata.uuid`, then each
/// definition of an objective's `signals` in list order. This one walk is what `duplicate_id`
/// reports and what the signal library is the first of ([`Index::rebuild_signals`]), so the two
/// cannot disagree about which use of a UUID is the first.
pub(crate) fn claims(sources: &[Source]) -> impl Iterator<Item = Claim<'_>> {
    sources.iter().flat_map(|source| {
        let root = source.document.root_node();
        let own = root.and_then(|root| {
            metadata_uuid_node(root).map(|uuid| Claim {
                source,
                root,
                uuid,
                holder: root,
                signal: None,
            })
        });
        let definitions = root
            .filter(|_| source.family == "objective")
            .and_then(|root| {
                let signals = root
                    .get("objective")
                    .filter(|o| matches!(o.value(), Value::Map(_)))?
                    .get("signals")?;
                let Value::Seq(signals) = signals.value() else {
                    return None;
                };
                Some((root, signals))
            })
            .into_iter()
            .flat_map(move |(root, signals)| {
                signals
                    .iter()
                    .enumerate()
                    .filter_map(move |(position, entry)| {
                        definition_uuid(entry).map(|uuid| Claim {
                            source,
                            root,
                            uuid,
                            holder: entry,
                            signal: Some(position),
                        })
                    })
            });
        own.into_iter().chain(definitions)
    })
}

/// The UUID an objective's signals belong to: its `metadata.uuid`, which is what the object
/// claims, else the identifier it is indexed under.
pub(crate) fn owner_uuid(root: Node<'_>) -> Option<String> {
    metadata_uuid_node(root)
        .map(|uuid| scalar_text(uuid).into_owned())
        .or_else(|| identifier(root).filter(|id| holds_name(*id)).map(text))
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
        ReferenceKind::Threat | ReferenceKind::Signal | ReferenceKind::Binding => "objective",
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
                for (key, kind) in [
                    ("uuid", ReferenceKind::Signal),
                    ("reuse", ReferenceKind::Binding),
                ] {
                    if let Some(id) = signal.get(key).filter(|id| holds_name(*id)) {
                        found.push(Reference {
                            from: from(),
                            kind,
                            target: text(id),
                            field_path: vec![
                                "objective".to_owned(),
                                "signals".to_owned(),
                                position.to_string(),
                                key.to_owned(),
                            ],
                        });
                    }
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
    /// The library signal `uuid` names, whatever the case it is written in (UUIDs compare
    /// without regard to case, RFC 9562): the definition that is the first occurrence of the
    /// UUID in index order. `None` for a UUID no definition has, and for one an object or an
    /// earlier definition uses first. Its `owner` is the objective that defines it. One lookup,
    /// or two for a UUID written in another case than the library's.
    pub fn signal(&self, uuid: &str) -> Option<&Signal> {
        self.signals.get(uuid).or_else(|| {
            self.folded_signals
                .get(fold_uuid(uuid).as_ref())
                .and_then(|at| self.signals.get_index(*at))
                .map(|(_, signal)| signal)
        })
    }

    /// Computes [`Self::signals`] again from [`Self::sources`]: a pure function of what the index
    /// holds, so a full load, an incremental one and an overlay agree. It is the first
    /// occurrence, in the walk `duplicate_id` reports from (`claims`), of each UUID, compared
    /// without regard to case, when that occurrence is a definition under an objective's
    /// `signals`. An object's own `metadata.uuid`, or an earlier definition, keeps a later
    /// definition out (it is `duplicate_id`), and the library never keeps the last of two files
    /// that share an objective's UUID.
    pub fn rebuild_signals(&mut self) {
        let mut claimed: HashSet<std::borrow::Cow<'_, str>> = HashSet::new();
        let mut library: IndexMap<String, Signal> = IndexMap::new();
        for claim in claims(&self.sources) {
            let uuid = scalar_text(claim.uuid);
            let folded = match fold_uuid(&uuid) {
                std::borrow::Cow::Owned(folded) => std::borrow::Cow::Owned(folded),
                std::borrow::Cow::Borrowed(_) => uuid.clone(),
            };
            if !claimed.insert(folded) || claim.signal.is_none() {
                continue;
            }
            // An objective that names no UUID is no object of the index: its definitions claim
            // their UUIDs, and nothing resolves to them.
            let Some(owner) = owner_uuid(claim.root) else {
                continue;
            };
            library.insert(
                uuid.clone().into_owned(),
                Signal {
                    uuid: uuid.into_owned(),
                    owner,
                    node: claim.holder.to_ref(),
                    owner_node: claim.root.to_ref(),
                },
            );
        }
        let folded = library
            .keys()
            .enumerate()
            .map(|(at, key)| (fold_uuid(key).into_owned(), at))
            .collect();
        self.signals = library;
        self.folded_signals = folded;
    }

    /// Puts `document`, read from `path`, in `family` as the object `uuid`,
    /// replacing the one indexed there (the inflight preview's overlay,
    /// `apply_inflight_overlay`). `false`, changing nothing, when the index
    /// has no such family. The file the object was read from gives its place in
    /// [`Self::sources`] to the document, and an object that was not there is
    /// last among its family's (RFC 0011: a shard that adds an object comes after the committed
    /// ones). The signal library is computed again with [`Self::rebuild_signals`] once every
    /// object is in place, and the references and chains with
    /// [`Self::refresh_references`].
    pub fn overlay(
        &mut self,
        family: &str,
        uuid: &str,
        path: PathBuf,
        document: Arc<Document>,
    ) -> bool {
        // An object is the one its UUID names in any case: the shard of `abc` replaces the
        // object written `ABC`, which keeps its key (and its place in index order).
        let uuid = self
            .object(family, uuid)
            .map_or_else(|| uuid.to_owned(), |object| object.uuid.clone());
        let uuid = uuid.as_str();
        let Some(bucket) = self.objects.get_mut(family) else {
            return false;
        };
        let replaced = bucket.get(uuid).map(|object| Arc::clone(&object.document));
        bucket.insert(
            uuid.to_owned(),
            Object {
                uuid: uuid.to_owned(),
                family: family.to_owned(),
                path: path.clone(),
                document: Arc::clone(&document),
            },
        );
        self.file_paths.insert(uuid.to_owned(), path.clone());
        file_folded(&mut self.folded_objects, &self.objects, family, uuid);
        let source = Source {
            path,
            family: family.to_owned(),
            document,
        };
        let held = replaced.and_then(|replaced| {
            self.sources
                .iter()
                .position(|held| held.family == family && Arc::ptr_eq(&held.document, &replaced))
        });
        match held {
            Some(at) => {
                if let Some(slot) = self.sources.get_mut(at) {
                    *slot = source;
                }
            }
            None => {
                // After the last file of the family, or of an earlier one.
                let rank = |name: &str| self.families.iter().position(|f| f == name);
                let at = self
                    .sources
                    .iter()
                    .rposition(|held| rank(&held.family) <= rank(family))
                    .map_or(0, |last| last + 1);
                self.sources.insert(at, source);
            }
        }
        true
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
    /// whose UUID names the same object and claims the same `metadata.uuid`, indexed from
    /// that file alone, of a family other than the objectives (whose signals depend on each
    /// other's).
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
                // The signal library is the first of the UUIDs the files claim: an edit that
                // changes the one a file claims is a full load's.
                let claim = |document: &Arc<Document>| {
                    document
                        .root_node()
                        .and_then(metadata_uuid_node)
                        .map(|uuid| scalar_text(uuid).into_owned())
                };
                if claim(before) != claim(after) {
                    return None;
                }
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
            // References are in index order: by family, then by object. The
            // run of this object's is found by a proved binary search, and
            // the splice is the refold with its block replaced
            // (`lemma_bounds_are_the_block`, `lemma_splice_is_refold`).
            let here = Some((family_at, object_at));
            let objects = &self.objects;
            let removed = splice_run(objects, &mut self.references, here, found);
            replaced.extend(removed);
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

    /// The object `uuid` of `family`, by the UUID as the index keys it. A reference written in
    /// another case is [`Index::object`]'s.
    pub fn get(&self, family: &str, uuid: &str) -> Option<&Object> {
        self.objects.get(family)?.get(uuid)
    }

    /// The object of `family` a reference to `uuid` names, whatever the case it is written in
    /// (UUIDs compare without regard to case, RFC 0011): the object keyed exactly `uuid`, else
    /// the first object of the family, in index order, whose UUID folds to the same text. One
    /// lookup, or two for a UUID written in another case than the object's. This is what a
    /// `detection_model`, an `objective.threats` entry and a `threat.chaining[].vector` resolve
    /// by; the object's own UUID, as written, is its `uuid`.
    pub fn object(&self, family: &str, uuid: &str) -> Option<&Object> {
        let bucket = self.objects.get(family)?;
        if let Some(object) = bucket.get(uuid) {
            return Some(object);
        }
        let folded = fold_uuid(uuid);
        let filed = self.folded_objects.get(family);
        let at = filed.and_then(|filed| filed.get(folded.as_ref()));
        // A UUID no object of the family has is the common answer (`find` asks family after
        // family): it costs lookups, never the scan below.
        if at.is_none() && all_filed(bucket, filed) {
            return None;
        }
        let hit = at
            .and_then(|at| bucket.get_index(*at))
            .filter(|(key, _)| fold_uuid(key) == folded);
        match hit {
            Some((_, object)) => Some(object),
            // `objects` is public, and an edit of it that left `folded_objects` behind (an
            // object removed, one inserted before another) must not answer with another
            // object: the first object in index order that folds to the key, by a scan.
            None => {
                FAMILY_SCANS.set(FAMILY_SCANS.get() + 1);
                bucket
                    .iter()
                    .find(|(key, _)| fold_uuid(key) == folded)
                    .map(|(_, object)| object)
            }
        }
    }

    /// The object `uuid` names in the first family, in index order, that has one
    /// ([`Index::object`]).
    pub fn find(&self, uuid: &str) -> Option<&Object> {
        self.objects
            .keys()
            .find_map(|family| self.object(family, uuid))
    }

    /// The UUID, as written, of the object or library signal a reference to `uuid` names in any
    /// case: what links and listings use, so that a reference to an object and the object itself
    /// are one node. `None` when neither exists.
    pub fn canonical(&self, uuid: &str) -> Option<&str> {
        self.find(uuid)
            .map(|object| object.uuid.as_str())
            .or_else(|| self.signal(uuid).map(|signal| signal.uuid.as_str()))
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
        let folded = fold_uuid(uuid);
        self.references
            .iter()
            .filter(move |reference| fold_uuid(&reference.target) == folded)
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

#[cfg(test)]
mod definition_tests {
    use opentide_schema::node;

    use super::definition_uuid;

    /// The `uuid` of an entry of `objective.signals`, as text, when it is a definition.
    fn defined(entry: &str) -> Option<String> {
        let document = node::load(entry).expect("the test's YAML");
        definition_uuid(document.root_node().expect("a root")).map(|uuid| uuid.to_string())
    }

    /// A mapping with a `uuid` that holds a name defines it; a `reuse` makes the entry a binding,
    /// whatever else it carries, and an entry that is no mapping defines nothing.
    #[test]
    fn a_definition_is_a_mapping_with_a_uuid_and_no_reuse() {
        assert_eq!(defined("{uuid: s-1}").as_deref(), Some("s-1"));
        assert_eq!(defined("{uuid: s-1, reuse: s-2}"), None);
        assert_eq!(defined("{reuse: s-2}"), None);
        assert_eq!(defined("{uuid: ''}"), None);
        assert_eq!(defined("[s-1]"), None);
        assert_eq!(defined("s-1"), None);
    }
}

#[cfg(test)]
mod lookup_tests {
    use std::path::PathBuf;
    use std::sync::Arc;

    use super::{FAMILY_SCANS, Index};
    use crate::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

    /// The index of threats `AAA`, `bbb` and `CCC`, and of a rule `RRR`.
    fn index() -> Index {
        let fs = Arc::new(MemoryFs::new());
        for (path, uuid) in [
            ("threats/a", "AAA"),
            ("threats/b", "bbb"),
            ("threats/c", "CCC"),
            ("rules/r", "RRR"),
        ] {
            fs.write(
                format!("/ws/objects/{path}.yaml"),
                format!("metadata:\n  uuid: {uuid}\n"),
            );
        }
        let options = Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        };
        let workspace = Workspace::open(fs as Arc<dyn FileSystem>, options).expect("opens");
        (**workspace.index()).clone()
    }

    /// How many families `lookup` scans.
    fn scans(lookup: impl FnOnce()) -> usize {
        FAMILY_SCANS.set(0);
        lookup();
        FAMILY_SCANS.get()
    }

    /// A UUID no object of a family has is the common answer: `find` asks family after family,
    /// and `generate docs` and the ATT&CK resolver look up every object's links. It scanned the
    /// family each time: `generate docs` took 2 s for 500 rules and 126 s for 5,000.
    #[test]
    fn a_uuid_no_object_has_is_answered_without_a_scan() {
        let index = index();
        let scanned = scans(|| {
            assert_eq!(index.find("rrr").expect("the rule").uuid, "RRR");
            assert!(index.find("no-object").is_none());
            assert!(index.object("objective", "aaa").is_none());
        });
        assert_eq!(scanned, 0);
    }

    /// An edit of the public `objects` leaves the folded UUIDs behind: a scan answers.
    #[test]
    fn an_edit_of_the_objects_is_answered_by_a_scan() {
        let found = |index: &Index, uuid: &str| {
            let mut found = None;
            let scanned = scans(|| {
                found = index
                    .object("threat", uuid)
                    .map(|object| object.uuid.clone());
            });
            (found, scanned)
        };
        let named = |uuid: &str| Some(uuid.to_owned());
        let mut removed = index();
        let threats = removed.objects.get_mut("threat").expect("the threats");
        let mut new = threats.shift_remove("AAA").expect("the object");
        assert_eq!(found(&removed, "aaa"), (None, 1));
        assert_eq!(found(&removed, "ddd"), (None, 1));
        // As many objects as before, the last a new one.
        "DDD".clone_into(&mut new.uuid);
        let mut replaced = removed.clone();
        let threats = replaced.objects.get_mut("threat").expect("the threats");
        threats.insert("DDD".to_owned(), new.clone());
        assert_eq!(found(&replaced, "ddd"), (named("DDD"), 1));
        // The last object as before, one more in front.
        let mut added = index();
        let threats = added.objects.get_mut("threat").expect("the threats");
        threats.shift_insert(0, "DDD".to_owned(), new);
        assert_eq!(found(&added, "ddd"), (named("DDD"), 1));
        // An index made of its public fields alone has no folded UUID.
        let made = Index {
            objects: index().objects,
            ..Index::default()
        };
        assert_eq!(found(&made, "aaa"), (named("AAA"), 1));
    }
}
