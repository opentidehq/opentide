//! The signal library the editor reads (RFC 0011, "Language server").
//!
//! A signal is not an object of its own: an objective defines it in
//! `objective.signals[i]`, and other objectives bind it with `reuse`, a rule
//! names it in `detection_model`, a definition names it in `parent`. The
//! library is derived from the objectives of the index, never kept beside it:
//! the first definition of a UUID in index order owns it (objectives by
//! workspace path in byte order, then list order), and a UUID matches
//! whatever its case.

use crate::tide::IndexedObject;
use crate::tide::refs::ObjectRef;
use crate::tide::yaml_path::YamlCursor;
use opentide_core::tree::Node;
use opentide_core::tree::Value;
use opentide_core::{CompletionItem, Range};
use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

/// A signal definition of the library.
#[derive(Debug, Clone)]
pub struct SignalDef<'a> {
    /// The UUID as the owner's file writes it: a string as itself, a number
    /// as `validate` prints it (`uuid: 5` is `5`, `scalar_text`).
    pub uuid: Cow<'a, str>,
    pub name: &'a str,
    pub description: &'a str,
    pub severity: &'a str,
    /// The owning objective.
    pub owner: &'a IndexedObject,
    /// The definition's position in the owner's `objective.signals`.
    pub position: usize,
}

impl SignalDef<'_> {
    /// The owner's `metadata.tlp`, or an empty string.
    #[must_use]
    pub fn tlp(&self) -> &str {
        self.owner
            .body
            .node()
            .get("metadata")
            .and_then(|metadata| metadata.get("tlp"))
            .and_then(Node::as_str)
            .unwrap_or("")
    }

    /// Where the definition's `uuid` is written in the owner's file, when the
    /// index could place it.
    #[must_use]
    pub fn uuid_range(&self) -> Option<Range> {
        let path = format!("objective.signals.{}.uuid", self.position);
        self.owner
            .refs
            .iter()
            .find(|found| found.field_path == path)
            .map(|found| found.range)
            // A reference the text could not place (an object whose text is
            // not at hand, a padded value) is a point at the start of the
            // file: no place, rather than line 0.
            .filter(|range| range.start != range.end)
    }
}

/// How a reference names a signal.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignalRefKind {
    /// `objective.signals[i].uuid`: a definition.
    Definition,
    /// `objective.signals[i].reuse`: a binding.
    Binding,
    /// `objective.signals[i].parent`.
    Parent,
    /// A rule's `detection_model`.
    DetectionModel,
}

impl SignalRefKind {
    /// The index of the `objective.signals` entry a field path is in.
    fn position(field_path: &str) -> Option<usize> {
        field_path
            .strip_prefix("objective.signals.")?
            .split_once('.')?
            .0
            .parse()
            .ok()
    }

    fn of(field_path: &str) -> Option<Self> {
        if field_path == "detection_model" {
            return Some(Self::DetectionModel);
        }
        let rest = field_path.strip_prefix("objective.signals.")?;
        let (index, field) = rest.split_once('.')?;
        if index.is_empty() || !index.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        match field {
            "uuid" => Some(Self::Definition),
            "reuse" => Some(Self::Binding),
            "parent" => Some(Self::Parent),
            _ => None,
        }
    }
}

/// Whether a node holds a name, as `validate` reads an identifier
/// (`opentide_workspace::index::holds_name`): a string that is not empty, or a
/// number. Whitespace is part of the name (a padded UUID is a name), and `null`,
/// a boolean, a sequence and a mapping are none. The parity test
/// (`tests/signal_library_parity.rs`) holds the two to each other.
pub(crate) fn holds_name(node: Node<'_>) -> bool {
    match node.value() {
        Value::Str(text) | Value::Datetime(text) => !text.is_empty(),
        Value::Int(_) | Value::Float(_) => true,
        Value::Null | Value::Bool(_) | Value::Seq(_) | Value::Map(_) => false,
    }
}

/// A scalar as its text, borrowed where it is a string: what `validate`
/// compares and prints (`opentide_workspace::index::scalar_text`), the node's
/// `Display`, so `uuid: 5` is `5` and `uuid: 0x1F` is `31`.
pub(crate) fn scalar_text(node: Node<'_>) -> Cow<'_, str> {
    match node.value() {
        Value::Str(text) | Value::Datetime(text) => Cow::Borrowed(text),
        _ => Cow::Owned(node.to_string()),
    }
}

/// The UUID `root` claims: its `metadata.uuid`, when that holds a name
/// (`opentide_workspace::index::metadata_uuid_node`).
pub(crate) fn metadata_uuid(root: Node<'_>) -> Option<Cow<'_, str>> {
    root.get("metadata")
        .filter(|metadata| metadata.entries().is_some())
        .and_then(|metadata| metadata.get("uuid"))
        .filter(|uuid| holds_name(*uuid))
        .map(scalar_text)
}

/// The UUID an objective's signals belong to, and whether the object claims
/// it: its `metadata.uuid` (which the object claims), else a top-level `uuid`
/// that holds a name (the identifier `validate` indexes the object under,
/// which claims nothing), else none (`opentide_workspace::index::owner_uuid`).
pub(crate) fn owner_uuid(root: Node<'_>) -> Option<(Cow<'_, str>, bool)> {
    metadata_uuid(root).map(|uuid| (uuid, true)).or_else(|| {
        root.get("uuid")
            .filter(|uuid| holds_name(*uuid))
            .map(|uuid| (scalar_text(uuid), false))
    })
}

/// The identifier `validate` indexes an object under, and a reference resolves it by
/// (`opentide_workspace::index::identifier`, for an object it accepts): a top-level `uuid` when
/// one is written, else `metadata.uuid`, as long as it holds a name. A value that is written
/// but names nothing (a boolean `true`, a non-empty sequence) makes `validate` refuse the file,
/// so the object has no identifier. It differs from the UUID the object claims
/// ([`metadata_uuid`]) in a file that writes both.
pub(crate) fn identifier_of(root: Node<'_>) -> Option<Cow<'_, str>> {
    let written = |node: &Node<'_>| match node.value() {
        Value::Null | Value::Bool(false) => false,
        Value::Str(text) => !text.is_empty(),
        Value::Seq(items) => !items.is_empty(),
        Value::Map(entries) => !entries.is_empty(),
        _ => true,
    };
    let top = root.get("uuid").filter(written);
    top.or_else(|| {
        root.get("metadata")
            .filter(|metadata| metadata.entries().is_some())
            .and_then(|metadata| metadata.get("uuid"))
    })
    .filter(written)
    .filter(|id| holds_name(*id))
    .map(scalar_text)
}

/// A signal definition entry: a mapping with a `uuid` that holds a name (a
/// string that is not empty, as `validate` reads it: a padded one is a name,
/// and a number is one) and no binding. An entry that holds a `reuse` is a
/// binding, whatever else it carries.
fn definition_uuid(item: Node<'_>) -> Option<Cow<'_, str>> {
    if item.entries().is_none() || item.get("reuse").is_some() {
        return None;
    }
    item.get("uuid")
        .filter(|uuid| holds_name(*uuid))
        .map(scalar_text)
}

fn definitions_of(object: &IndexedObject) -> Vec<SignalDef<'_>> {
    let Some(items) = object
        .body
        .node()
        .get("objective")
        .and_then(|objective| objective.get("signals"))
        .and_then(Node::items)
    else {
        return Vec::new();
    };
    items
        .iter()
        .enumerate()
        .filter_map(|(position, item)| {
            let uuid = definition_uuid(item)?;
            let text = |key: &str| item.get(key).and_then(Node::as_str).unwrap_or("");
            Some(SignalDef {
                uuid,
                name: text("name"),
                description: text("description"),
                severity: text("severity"),
                owner: object,
                position,
            })
        })
        .collect()
}

/// What a UUID of the library names: the first claim in index order.
#[derive(Debug, Clone)]
pub enum Claim<'a> {
    /// An object (a threat, an objective, a rule...) has the UUID.
    Object(&'a IndexedObject),
    /// A signal definition has it, and no object comes first.
    Signal(SignalDef<'a>),
}

/// The object files `validate` indexes, as the host knows them: each object
/// folder of the workspace with its family. `validate` reads the YAML files
/// directly in those folders and no others (a file in a subfolder is
/// `nested`, never an object), and files an object under the family of its
/// folder, whatever its schema says. A library built with a scope claims
/// only for those files, so the editor names the owner `validate` names.
#[derive(Debug, Clone, Default)]
pub struct SignalScope {
    folders: Vec<(String, PathBuf)>,
}

impl SignalScope {
    /// The scope of the object folders `(family, folder)`, each as the host
    /// spells the paths of its objects.
    pub fn new(folders: impl IntoIterator<Item = (String, PathBuf)>) -> Self {
        Self {
            folders: folders.into_iter().collect(),
        }
    }

    /// Whether the scope names no folder, and so tells nothing.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.folders.is_empty()
    }

    /// The family `validate` files `object` under: set when its file is an
    /// object file (`*.yaml` or `*.yml`, but not `*.debug.yaml` or
    /// `*.debug.yml`) directly in an object folder, else none.
    #[must_use]
    pub fn family_of(&self, object: &IndexedObject) -> Option<&str> {
        let path = Path::new(&object.path);
        let name = path.file_name()?.to_str()?;
        // `opentide_workspace::discover::is_object_file_name`.
        let suffixed = [".yaml", ".yml"]
            .iter()
            .any(|suffix| name.ends_with(suffix));
        let debug = [".debug.yaml", ".debug.yml"]
            .iter()
            .any(|suffix| name.ends_with(suffix));
        if !suffixed || debug {
            return None;
        }
        let parent = path.parent()?;
        self.folders
            .iter()
            .find(|(_, folder)| folder.as_path() == parent)
            .map(|(family, _)| family.as_str())
    }
}

/// The objects of one family by the identifier `validate` indexes them under, as `Index::object`
/// finds them.
#[derive(Debug, Default)]
struct FamilyObjects<'a> {
    /// By identifier as written; of two objects that write one, the later in index order, as
    /// `validate`'s index keeps the last file's object under a key.
    exact: HashMap<String, &'a IndexedObject>,
    /// An identifier as [`fold`]ed, to the first identifier in index order that folds to it.
    folded: HashMap<String, String>,
}

impl<'a> FamilyObjects<'a> {
    fn insert(&mut self, identifier: &str, object: &'a IndexedObject) {
        self.exact.insert(identifier.to_owned(), object);
        self.folded
            .entry(fold(identifier).into_owned())
            .or_insert_with(|| identifier.to_owned());
    }

    /// The object `uuid` names: the one whose identifier is exactly it, else the first, in
    /// index order, whose identifier folds to the same text.
    fn get(&self, uuid: &str) -> Option<&'a IndexedObject> {
        self.exact.get(uuid).copied().or_else(|| {
            let key = self.folded.get(fold(uuid).as_ref())?;
            self.exact.get(key).copied()
        })
    }
}

/// The library of the index: every UUID goes to its first claim, objects and
/// signal definitions together, in index order. The families come threat,
/// objective, rule (then any other), each by path in byte order; an
/// objective's own UUID comes before its definitions. A UUID matches
/// whatever the case of its ASCII letters. Build it once for a request and ask it as often as
/// needed.
#[derive(Debug)]
pub struct SignalLibrary<'a> {
    workspace: &'a [IndexedObject],
    /// The first object to claim each UUID, by [`fold`].
    object_claims: HashMap<String, &'a IndexedObject>,
    /// The objects by family and identifier, as `validate`'s `Index::object` finds them.
    families: HashMap<String, FamilyObjects<'a>>,
    /// The families in index order.
    family_order: Vec<String>,
    signals: Vec<SignalDef<'a>>,
    /// The library's signals by the UUID as written.
    exact: HashMap<String, usize>,
    /// The same by [`fold`]ed UUID; the last of two that fold together.
    folded: HashMap<String, usize>,
}

/// The key a UUID is compared by: its ASCII letters in lower case, no trimming (a padded UUID
/// is not the UUID). The one fold of `validate` and the editor
/// ([`opentide_core::ids::fold_case`]).
fn fold(uuid: &str) -> Cow<'_, str> {
    opentide_core::ids::fold_case(uuid)
}

fn family_rank(family: &str) -> u8 {
    match family {
        "threat" => 0,
        "objective" => 1,
        "rule" => 2,
        _ => 3,
    }
}

impl<'a> SignalLibrary<'a> {
    /// The library of `workspace`, every object filed under its schema's
    /// family. A host that knows which files `validate` indexes uses
    /// [`Self::scoped`].
    #[must_use]
    pub fn new(workspace: &'a [IndexedObject]) -> Self {
        Self::scoped(workspace, None)
    }

    /// The library of the objects of `workspace` that `scope` says `validate`
    /// indexes, each under its folder's family: an object elsewhere (an open
    /// buffer in a subfolder, an object a host supplied by its metadata)
    /// claims nothing. Without a scope, every object counts. The places that
    /// name a signal ([`Self::refs`]) are still the whole workspace's.
    #[must_use]
    pub fn scoped(workspace: &'a [IndexedObject], scope: Option<&SignalScope>) -> Self {
        let mut members: Vec<(&'a IndexedObject, &str)> = workspace
            .iter()
            .filter_map(|object| {
                let family = match scope {
                    Some(scope) => scope.family_of(object)?,
                    None => object.object_type.as_str(),
                };
                Some((object, family))
            })
            .collect();
        members.sort_by(|(a, a_family), (b, b_family)| {
            family_rank(a_family)
                .cmp(&family_rank(b_family))
                .then_with(|| a.path.as_bytes().cmp(b.path.as_bytes()))
        });
        let mut claimed: HashSet<String> = HashSet::new();
        let mut object_claims = HashMap::new();
        let mut families: HashMap<String, FamilyObjects<'a>> = HashMap::new();
        let mut family_order: Vec<String> = Vec::new();
        let mut signals = Vec::new();
        for &(object, family) in &members {
            // An object is indexed under its identifier, whether or not it claims it: the
            // reference `validate` resolves finds it by that (`SignalLibrary::object`).
            if !family_order.iter().any(|known| known == family) {
                family_order.push(family.to_owned());
            }
            if let Some(identifier) = &object.identifier {
                families
                    .entry(family.to_owned())
                    .or_default()
                    .insert(identifier, object);
            }
            // An object claims its `metadata.uuid`, never a top-level `uuid`
            // (`IndexedObject::uuid_claimed`): an objective with only the
            // latter is indexed, and owns its definitions, but its own UUID
            // is no claim.
            if object.uuid_claimed
                && !object.uuid.is_empty()
                && claimed.insert(fold(&object.uuid).into_owned())
            {
                object_claims.insert(fold(&object.uuid).into_owned(), object);
            }
            if family != "objective" {
                continue;
            }
            for def in definitions_of(object) {
                if claimed.insert(fold(&def.uuid).into_owned()) {
                    signals.push(def);
                }
            }
        }
        let exact = signals
            .iter()
            .enumerate()
            .map(|(at, def)| (def.uuid.to_string(), at))
            .collect();
        let folded = signals
            .iter()
            .enumerate()
            .map(|(at, def)| (fold(&def.uuid).into_owned(), at))
            .collect();
        Self {
            workspace,
            object_claims,
            families,
            family_order,
            signals,
            exact,
            folded,
        }
    }

    /// What `uuid` names first, whatever its case: the claim that decides
    /// whether a definition is in the library. A reference to an object is
    /// [`Self::object`]'s.
    #[must_use]
    pub fn resolve(&self, uuid: &str) -> Option<Claim<'a>> {
        if let Some(def) = self.signal(uuid) {
            return Some(Claim::Signal(def.clone()));
        }
        self.object_claims
            .get(fold(uuid).as_ref())
            .map(|object| Claim::Object(object))
    }

    /// The object a reference to `uuid` names, in any family (`validate`'s `Index::find`):
    /// none when a library signal is what the UUID names (a reference resolves to a signal
    /// first), else the first family in index order that has an object ([`Self::object_in`]).
    /// An object is found by its identifier, the UUID `validate` indexes it under: its
    /// top-level `uuid` when it writes one, else its `metadata.uuid`
    /// ([`IndexEntry::identifier`](crate::tide::IndexEntry::identifier)). That is not always the
    /// UUID the object claims.
    #[must_use]
    pub fn object(&self, uuid: &str) -> Option<&'a IndexedObject> {
        if self.signal(uuid).is_some() {
            return None;
        }
        self.family_order
            .iter()
            .find_map(|family| self.families.get(family)?.get(uuid))
    }

    /// The object of `family` whose identifier is exactly `uuid`, else the first in index order
    /// whose identifier is `uuid` in another case (`validate`'s `Index::object`), as a rule's
    /// `detection_model` (an objective) and an objective's `threats` (threats) name them. A
    /// reference that may name a signal asks [`Self::signal`] first, as [`Self::object`] does.
    #[must_use]
    pub fn object_in(&self, family: &str, uuid: &str) -> Option<&'a IndexedObject> {
        self.families.get(family)?.get(uuid)
    }

    /// The library definition of `uuid`, as `validate`'s `Index::signal`
    /// finds it: the UUID as written first, else with its ASCII letters
    /// folded, never trimmed (a value with blanks around it names nothing,
    /// RFC 0011). None when an object has the UUID first, or nothing does.
    #[must_use]
    pub fn signal(&self, uuid: &str) -> Option<&SignalDef<'a>> {
        let at = self
            .exact
            .get(uuid)
            .or_else(|| self.folded.get(fold(uuid).as_ref()))?;
        self.signals.get(*at)
    }

    /// The signals of the library, in index order.
    #[must_use]
    pub fn signals(&self) -> &[SignalDef<'a>] {
        &self.signals
    }

    /// Every place the workspace names the signal `uuid`: its bindings,
    /// `parent`s and rules' `detection_model`s, and the `uuid` of each
    /// definition entry, each with the entry that holds it. Only the
    /// library's own definition is the declaration, left out unless
    /// `with_declaration`; a twin definition is a reference. Empty when no
    /// definition of the library has the UUID.
    #[must_use]
    pub fn refs(
        &self,
        uuid: &str,
        with_declaration: bool,
    ) -> Vec<(&'a IndexedObject, &'a ObjectRef)> {
        let Some(def) = self.signal(uuid) else {
            return Vec::new();
        };
        let uuid = fold(uuid);
        self.workspace
            .iter()
            .flat_map(|object| object.refs.iter().map(move |found| (object, found)))
            .filter(|(_, found)| fold(&found.uuid) == uuid)
            .filter(|(object, found)| {
                let Some(kind) = SignalRefKind::of(&found.field_path) else {
                    return false;
                };
                let declaration = kind == SignalRefKind::Definition
                    && std::ptr::eq(*object, def.owner)
                    && SignalRefKind::position(&found.field_path) == Some(def.position);
                with_declaration || !declaration
            })
            .collect()
    }
}

/// `text` as Markdown that shows it as written: a name with `*`, `_` or a
/// backtick in it is not emphasis or code, and a line break is a space.
fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\\' | '`' | '*' | '_' | '[' | ']' | '<' | '>' | '#' | '|' | '~' | '&' | '!' => {
                out.push('\\');
                out.push(c);
            }
            '\n' | '\r' => out.push(' '),
            _ => out.push(c),
        }
    }
    out
}

/// `text` as an inline code span: fenced by one backtick more than its
/// longest run, and padded when it starts or ends with one.
fn code(text: &str) -> String {
    let text = text.replace(['\n', '\r'], " ");
    let mut longest = 0;
    let mut run = 0;
    for c in text.chars() {
        run = if c == '`' { run + 1 } else { 0 };
        longest = longest.max(run);
    }
    let fence = "`".repeat(longest + 1);
    let pad = if text.starts_with('`') || text.ends_with('`') {
        " "
    } else {
        ""
    };
    format!("{fence}{pad}{text}{pad}{fence}")
}

/// The Markdown a hover on a signal UUID shows.
#[must_use]
pub fn signal_markdown(def: &SignalDef<'_>) -> String {
    let mut md = format!(
        "**{}** (signal)\n\n{}\n\nOwner: **{}**",
        escape(def.name),
        code(&def.uuid),
        escape(&def.owner.name)
    );
    if !def.severity.is_empty() {
        md.push_str(&format!(" · severity {}", code(def.severity)));
    }
    let tlp = def.tlp();
    if !tlp.is_empty() {
        md.push_str(&format!(" · TLP {}", code(tlp)));
    }
    if !def.description.trim().is_empty() {
        md.push_str("\n\n");
        md.push_str(def.description.trim());
    }
    md
}

/// Whether the cursor sits on a field that names a signal by its UUID.
#[must_use]
pub fn on_signal_field(cursor: &YamlCursor) -> bool {
    matches!(
        cursor.field_path().as_str(),
        "detection_model"
            | "objective.signals.uuid"
            | "objective.signals.reuse"
            | "objective.signals.parent"
    )
}

/// The hover of a signal UUID at the cursor: only on the fields that name
/// one, and only for a UUID whose first claim is a signal of the library.
/// `source` is the buffer, `at` the cursor's byte offset: a value the cursor
/// path does not place (a flow mapping, `- {reuse: ...}`) is found by the
/// buffer's references.
#[must_use]
pub fn signal_hover(
    cursor: &YamlCursor,
    uuid: &str,
    library: &SignalLibrary<'_>,
    buffer: (&str, usize),
) -> Option<String> {
    let def = library.signal(uuid)?;
    // A reference the buffer parses to under the cursor must be the UUID and no more: a value
    // with blanks around it names nothing (RFC 0011), as in `validate`. A value the cursor
    // path places but the buffer does not (it does not parse) is the cursor's.
    let named = match crate::tide::refs::reference_at(buffer.0, buffer.1) {
        Some((field_path, text)) => {
            (SignalRefKind::of(&field_path).is_some() || on_signal_field(cursor))
                && fold(&text) == fold(uuid)
        }
        None => on_signal_field(cursor),
    };
    named.then(|| signal_markdown(def))
}

/// The value typed in a flow mapping entry `- {…, reuse: <value>` that ends at
/// `offset` on its line (a line-based cursor does not place one): the text of
/// the value, without the quote it opens with, when the caret is in a
/// `signals` entry's flow mapping.
fn flow_reuse_typed(source: &str, offset: usize, cursor: &YamlCursor) -> Option<String> {
    if !(cursor.in_list
        && cursor
            .path
            .iter()
            .map(String::as_str)
            .eq(["objective", "signals"]))
    {
        return None;
    }
    let before = source.get(..offset)?;
    let line = before.rsplit('\n').next()?;
    let entry = line
        .trim_start()
        .strip_prefix('-')?
        .trim_start()
        .strip_prefix('{')?;
    // The entry the caret is in is the last one before it.
    let value = entry
        .rsplit(',')
        .next()?
        .trim_start()
        .strip_prefix("reuse")?
        .trim_start()
        .strip_prefix(':')?
        .trim_start()
        .trim_start_matches(['"', '\'']);
    Some(value)
        .filter(|typed| !typed.contains(['"', '\'', '}', '{', '[', ']']))
        .map(str::to_owned)
}

/// The completions of an `objective::1.1` `signals[i].reuse` value: the
/// library's signals, labelled `{owner}::{signal}`, inserting the UUID, except
/// the definitions of the objective being edited and the UUIDs it binds
/// already. `offset` is the caret's byte offset in `source`.
#[must_use]
pub fn reuse_completions(
    source: &str,
    offset: usize,
    schema: &str,
    cursor: &YamlCursor,
    workspace: &[IndexedObject],
    scope: Option<&SignalScope>,
) -> Option<Vec<CompletionItem>> {
    if schema != "objective::1.1" {
        return None;
    }
    let block = !cursor.on_key
        && cursor
            .path
            .iter()
            .map(String::as_str)
            .eq(["objective", "signals", "reuse"]);
    let typed = if block {
        cursor
            .value
            .as_deref()
            .map(|value| value.trim().trim_matches(['"', '\'']).trim().to_owned())
            .unwrap_or_default()
    } else {
        flow_reuse_typed(source, offset, cursor)?
    };
    let typed = typed.as_str();
    let lowered = fold(typed).into_owned();
    // The text matched in a signal's label is searched in any case; a UUID by its fold.
    let label_query = typed.to_lowercase();
    let buffer = Buffer::parse(source);
    let mut bound = buffer.bound;
    bound.remove(&lowered);
    let library = SignalLibrary::scoped(workspace, scope);
    Some(
        library
            .signals()
            .iter()
            .filter(|def| !buffer.defined.contains(fold(&def.uuid).as_ref()))
            .filter(|def| {
                buffer
                    .own
                    .as_ref()
                    .is_none_or(|own| fold(&def.owner.uuid) != fold(own))
            })
            .filter(|def| !bound.contains(fold(&def.uuid).as_ref()))
            .filter(|def| {
                let label = format!("{}::{}", def.owner.name, def.name).to_lowercase();
                lowered.is_empty()
                    || fold(&def.uuid).starts_with(&lowered)
                    || label.contains(&label_query)
            })
            .map(|def| {
                let label = format!("{}::{}", def.owner.name, def.name);
                let mut detail = def.owner.name.clone();
                if !def.severity.is_empty() {
                    detail.push_str(&format!(" · {}", def.severity));
                }
                CompletionItem::new(label.clone(), "reference")
                    .with_detail(detail)
                    .with_docs(signal_markdown(def))
                    .with_filter_text(format!("{} {label}", def.uuid))
                    .with_insert_text(def.uuid.to_string())
            })
            .collect(),
    )
}

/// What the buffer being edited says of signals, parsed, not scanned.
#[derive(Default)]
struct Buffer {
    /// The lower-cased `reuse` values.
    bound: BTreeSet<String>,
    /// The lower-cased UUIDs of the definition entries.
    defined: BTreeSet<String>,
    /// The buffer's own UUID, the owner of its definitions: its `metadata.uuid`
    /// (what the object claims), else a top-level `uuid`.
    own: Option<String>,
}

impl Buffer {
    fn parse(source: &str) -> Self {
        let Some(body) = crate::tide::yaml::parse(source) else {
            return Self::default();
        };
        let root = body.node();
        // The owner of its definitions, as `validate` names it.
        let own = owner_uuid(root).map(|(uuid, _)| uuid.into_owned());
        let mut buffer = Self {
            own,
            ..Self::default()
        };
        let items = root
            .get("objective")
            .and_then(|objective| objective.get("signals"))
            .and_then(Node::items)
            .unwrap_or_default();
        for item in items {
            if let Some(uuid) = item.get("reuse").filter(|uuid| holds_name(*uuid)) {
                buffer.bound.insert(fold(&scalar_text(uuid)).into_owned());
            } else if let Some(uuid) = definition_uuid(item) {
                buffer.defined.insert(fold(&uuid).into_owned());
            }
        }
        buffer
    }
}

#[cfg(test)]
mod tests;
