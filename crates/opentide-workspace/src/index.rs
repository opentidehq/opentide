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

verus! {

/// The index, specified as a fold: `init` with each parse `ingest`ed in
/// order, `ingest` and the parses abstract (#2630).
pub open spec fn assembled<I, P>(init: I, ingest: spec_fn(I, P) -> I, parses: Seq<P>) -> I
    decreases parses.len(),
{
    if parses.len() == 0 {
        init
    } else {
        ingest(assembled(init, ingest, parses.drop_last()), parses.last())
    }
}

/// The parses of the listed files after a refresh: a file the cache holds
/// and the change does not name keeps its parse, every other is read again
/// (`fresh[i]` is what reading file `i` gives now).
pub open spec fn refreshed<P>(cached: Seq<Option<P>>, stale: Seq<bool>, fresh: Seq<P>) -> Seq<P> {
    Seq::new(
        fresh.len(),
        |i: int|
            if cached[i] is Some && !stale[i] {
                cached[i]->Some_0
            } else {
                fresh[i]
            },
    )
}

/// An invalidation builds the index of a full load: when every cached parse
/// that no change named is still what reading its file gives, the parses
/// after the refresh are those of a full load, so assembling them again
/// builds its index.
pub proof fn lemma_invalidate_is_full_load<I, P>(
    init: I,
    ingest: spec_fn(I, P) -> I,
    cached: Seq<Option<P>>,
    stale: Seq<bool>,
    fresh: Seq<P>,
)
    requires
        cached.len() == fresh.len(),
        stale.len() == fresh.len(),
        forall|i: int|
            0 <= i < fresh.len() && cached[i] is Some && !#[trigger] stale[i] ==> cached[i]->Some_0 == fresh[i],
    ensures
        refreshed(cached, stale, fresh) == fresh,
        assembled(init, ingest, refreshed(cached, stale, fresh)) == assembled(init, ingest, fresh),
{
    assert(refreshed(cached, stale, fresh) =~= fresh);
}

/// The positions `(scan, file)` of the files with a parse in one scan's
/// `flags`, in the scan's order.
pub open spec fn positions(scan: usize, flags: Seq<bool>) -> Seq<(usize, usize)>
    decreases flags.len(),
{
    if flags.len() == 0 {
        Seq::empty()
    } else {
        positions(scan, flags.drop_last()) + if flags.last() {
            seq![(scan, (flags.len() - 1) as usize)]
        } else {
            Seq::empty()
        }
    }
}

/// The files `assemble` ingests, as `(scan, file)` positions: the files of
/// each scan in turn, in each scan's order, the ones with a parse. Discovery
/// order.
pub open spec fn discovery_order(present: Seq<Seq<bool>>) -> Seq<(usize, usize)>
    decreases present.len(),
{
    if present.len() == 0 {
        Seq::empty()
    } else {
        discovery_order(present.drop_last()) + positions(
            (present.len() - 1) as usize,
            present.last(),
        )
    }
}

/// The files `assemble` ingests, in discovery order (`present[s][f]`: file
/// `f` of scan `s` has a parse): the index is a fold over the parses in
/// this order.
pub fn ingestion_order(present: &[Vec<bool>]) -> (r: Vec<(usize, usize)>)
    ensures
        r@ == discovery_order(present@.map_values(|v: Vec<bool>| v@)),
{
    let ghost all = present@.map_values(|v: Vec<bool>| v@);
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut s: usize = 0;
    while s < present.len()
        invariant
            s <= present.len(),
            all == present@.map_values(|v: Vec<bool>| v@),
            out@ == discovery_order(all.take(s as int)),
        decreases present.len() - s,
    {
        let files = &present[s];
        let mut f: usize = 0;
        while f < files.len()
            invariant
                s < present.len(),
                files@ == all[s as int],
                f <= files.len(),
                all == present@.map_values(|v: Vec<bool>| v@),
                out@ == discovery_order(all.take(s as int)) + positions(s, files@.take(f as int)),
            decreases files.len() - f,
        {
            proof {
                assert(files@.take(f as int + 1).drop_last() =~= files@.take(f as int));
                assert(files@.take(f as int + 1).last() == files@[f as int]);
            }
            if files[f] {
                out.push((s, f));
            }
            f += 1;
        }
        proof {
            assert(files@.take(files.len() as int) =~= files@);
            assert(all.take(s as int + 1).drop_last() =~= all.take(s as int));
            assert(all.take(s as int + 1).last() == all[s as int]);
        }
        s += 1;
    }
    proof {
        assert(all.take(present.len() as int) =~= all);
    }
    out
}

} // verus!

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
    // The parses in discovery order: the files of each scan in turn, the ones
    // with a parse (`ingestion_order`, proved).
    let present: Vec<Vec<bool>> = scans
        .iter()
        .map(|family_scan| match &family_scan.scan {
            Ok(scan) => scan
                .files
                .iter()
                .map(|path| parsed.contains_key(path))
                .collect(),
            Err(_) => Vec::new(),
        })
        .collect();
    for (at, file) in ingestion_order(&present) {
        let Some(family_scan) = scans.get(at) else {
            continue;
        };
        let Ok(scan) = &family_scan.scan else {
            continue;
        };
        let Some((path, result)) = scan
            .files
            .get(file)
            .and_then(|path| Some((path, parsed.get(path)?)))
        else {
            continue;
        };
        match result.as_ref() {
            Parsed::Failed(Failure { kind, error }) => index.load_errors.push(LoadError {
                path: path.clone(),
                family: family_scan.family.clone(),
                code: YAML_PARSE,
                error: error.clone(),
                message: None,
                failure: Some(*kind),
            }),
            Parsed::Document(document) => {
                ingest(
                    &mut index,
                    &family_scan.family,
                    path,
                    document,
                    display_base,
                );
            }
        }
    }
    references(&mut index);
    index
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
        edits
            .iter()
            .map(|&(path, before, after)| {
                let (Parsed::Document(before), Parsed::Document(after)) = (before, after) else {
                    return None;
                };
                let id = identifier(after.root_node()?).filter(|id| holds_name(*id))?;
                let uuid = text(id);
                // The index's sources share the parse's document: the one
                // source of this file is the one that holds it.
                let mut sources = self
                    .sources
                    .iter()
                    .enumerate()
                    .filter(|(_, source)| Arc::ptr_eq(&source.document, before));
                let (position, source) = sources.next()?;
                if sources.next().is_some() || source.path != path || source.family == "objective" {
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
            .collect()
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
