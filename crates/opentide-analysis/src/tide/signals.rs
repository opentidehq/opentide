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
use opentide_core::{CompletionItem, Range};
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::collections::hash_map::Entry;

/// A signal definition of the library.
#[derive(Debug, Clone)]
pub struct SignalDef<'a> {
    /// The UUID as the owner's file writes it.
    pub uuid: &'a str,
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

    /// Where the definition's `uuid` is written in the owner's file.
    #[must_use]
    pub fn uuid_range(&self) -> Option<Range> {
        let path = format!("objective.signals.{}.uuid", self.position);
        self.owner
            .refs
            .iter()
            .find(|found| found.field_path == path)
            .map(|found| found.range)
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

/// A signal definition entry: it has a `uuid` that holds a name (a string that
/// is not empty, as `validate` reads it: a padded one is a name) and is no
/// binding. An entry that holds a `reuse` is a binding, whatever else it
/// carries.
fn definition_uuid(item: Node<'_>) -> Option<&str> {
    if item.get("reuse").is_some() {
        return None;
    }
    item.get("uuid")?.as_str().filter(|u| !u.is_empty())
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

/// The library of the index: every UUID goes to its first claim, objects and
/// signal definitions together, in index order. The families come threat,
/// objective, rule (then any other), each by path in byte order; an
/// objective's own UUID comes before its definitions. A UUID matches whatever
/// its case. Build it once for a request and ask it as often as needed.
#[derive(Debug)]
pub struct SignalLibrary<'a> {
    workspace: &'a [IndexedObject],
    /// The objects in index order.
    objects: Vec<&'a IndexedObject>,
    claims: HashMap<String, Claim<'a>>,
    signals: Vec<SignalDef<'a>>,
}

/// The key a UUID is compared by: `validate`'s `to_lowercase`, with no
/// trimming (a padded UUID is not the UUID).
fn fold(uuid: &str) -> String {
    uuid.to_lowercase()
}

fn family_rank(object: &IndexedObject) -> u8 {
    match object.object_type.as_str() {
        "threat" => 0,
        "objective" => 1,
        "rule" => 2,
        _ => 3,
    }
}

impl<'a> SignalLibrary<'a> {
    /// The library of `workspace`.
    #[must_use]
    pub fn new(workspace: &'a [IndexedObject]) -> Self {
        let mut objects: Vec<&IndexedObject> = workspace.iter().collect();
        objects.sort_by(|a, b| {
            family_rank(a)
                .cmp(&family_rank(b))
                .then_with(|| a.path.as_bytes().cmp(b.path.as_bytes()))
        });
        let mut claims = HashMap::new();
        let mut signals = Vec::new();
        for &object in &objects {
            // An object claims its `metadata.uuid` (`IndexedObject::uuid`),
            // never a top-level `uuid`.
            if !object.uuid.is_empty() {
                claims
                    .entry(fold(&object.uuid))
                    .or_insert(Claim::Object(object));
            }
            if object.object_type != "objective" {
                continue;
            }
            for def in definitions_of(object) {
                if let Entry::Vacant(slot) = claims.entry(fold(def.uuid)) {
                    slot.insert(Claim::Signal(def.clone()));
                    signals.push(def);
                }
            }
        }
        Self {
            workspace,
            objects,
            claims,
            signals,
        }
    }

    /// What `uuid` names first, whatever its case: the claim that decides
    /// whether a definition is in the library. An object's own case is
    /// [`Self::object`]'s.
    #[must_use]
    pub fn resolve(&self, uuid: &str) -> Option<&Claim<'a>> {
        self.claims.get(&fold(uuid))
    }

    /// The object `uuid` names, for a reference to an object (an objective's
    /// `threats`, a rule's `detection_model`): the first object in index order
    /// with exactly this UUID, as `validate` compares them (a signal's UUID
    /// is found in any case, an object's is not), and none when a signal
    /// definition has the UUID first.
    #[must_use]
    pub fn object(&self, uuid: &str) -> Option<&'a IndexedObject> {
        match self.resolve(uuid)? {
            Claim::Object(_) => self.objects.iter().copied().find(|o| o.uuid == uuid),
            Claim::Signal(_) => None,
        }
    }

    /// The library definition of `uuid`: none when an object has the UUID
    /// first, or nothing does.
    #[must_use]
    pub fn signal(&self, uuid: &str) -> Option<&SignalDef<'a>> {
        match self.resolve(uuid)? {
            Claim::Signal(def) => Some(def),
            Claim::Object(_) => None,
        }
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

/// The Markdown a hover on a signal UUID shows.
#[must_use]
pub fn signal_markdown(def: &SignalDef<'_>) -> String {
    let mut md = format!(
        "**{}** (signal)\n\n`{}`\n\nOwner: **{}**",
        def.name, def.uuid, def.owner.name
    );
    if !def.severity.is_empty() {
        md.push_str(&format!(" · severity `{}`", def.severity));
    }
    let tlp = def.tlp();
    if !tlp.is_empty() {
        md.push_str(&format!(" · TLP `{tlp}`"));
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
    (on_signal_field(cursor) || names_signal_at(buffer.0, buffer.1)).then(|| signal_markdown(def))
}

/// Whether a reference field the buffer parses to, that names a signal,
/// covers the byte offset `at`.
fn names_signal_at(source: &str, at: usize) -> bool {
    let Some(body) = crate::tide::yaml::parse(source) else {
        return false;
    };
    let position = opentide_core::offset_to_position(source, at);
    crate::tide::refs::object_refs(source, body.node(), "")
        .iter()
        .any(|found| {
            SignalRefKind::of(&found.field_path).is_some()
                && (found.range.start.line, found.range.start.character)
                    <= (position.line, position.character)
                && (position.line, position.character)
                    <= (found.range.end.line, found.range.end.character)
        })
}

/// The completions of an `objective::1.1` `signals[i].reuse` value: the
/// library's signals, labelled `{owner}::{signal}`, inserting the UUID, except
/// the definitions of the objective being edited and the UUIDs it binds
/// already.
#[must_use]
pub fn reuse_completions(
    source: &str,
    schema: &str,
    cursor: &YamlCursor,
    workspace: &[IndexedObject],
) -> Option<Vec<CompletionItem>> {
    if schema != "objective::1.1"
        || cursor.on_key
        || cursor
            .path
            .iter()
            .map(String::as_str)
            .ne(["objective", "signals", "reuse"])
    {
        return None;
    }
    let typed = cursor
        .value
        .as_deref()
        .map(|value| value.trim().trim_matches(['"', '\'']).trim())
        .unwrap_or("");
    let lowered = fold(typed);
    let buffer = Buffer::parse(source);
    let mut bound = buffer.bound;
    bound.remove(&lowered);
    let library = SignalLibrary::new(workspace);
    Some(
        library
            .signals()
            .iter()
            .filter(|def| !buffer.defined.contains(&fold(def.uuid)))
            .filter(|def| {
                buffer
                    .own
                    .as_ref()
                    .is_none_or(|own| fold(&def.owner.uuid) != fold(own))
            })
            .filter(|def| !bound.contains(&fold(def.uuid)))
            .filter(|def| {
                let label = format!("{}::{}", def.owner.name, def.name).to_lowercase();
                lowered.is_empty()
                    || fold(def.uuid).starts_with(&lowered)
                    || label.contains(&lowered)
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
                    .with_insert_text(def.uuid)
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
        let own = root
            .get("metadata")
            .and_then(|m| m.get("uuid"))
            .and_then(Node::as_str)
            .filter(|uuid| !uuid.is_empty())
            .or_else(|| root.get("uuid").and_then(Node::as_str))
            .filter(|uuid| !uuid.is_empty())
            .map(str::to_owned);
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
            if let Some(uuid) = item.get("reuse").and_then(Node::as_str) {
                buffer.bound.insert(fold(uuid));
            } else if let Some(uuid) = definition_uuid(item) {
                buffer.defined.insert(fold(uuid));
            }
        }
        buffer
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tide::index_object;
    use crate::tide::yaml_path::yaml_cursor;

    fn signal_library(workspace: &[IndexedObject]) -> Vec<SignalDef<'_>> {
        SignalLibrary::new(workspace).signals().to_vec()
    }

    fn find_signal<'a>(workspace: &'a [IndexedObject], uuid: &str) -> Option<SignalDef<'a>> {
        SignalLibrary::new(workspace).signal(uuid).cloned()
    }

    fn signal_refs<'a>(
        workspace: &'a [IndexedObject],
        uuid: &str,
        with_declaration: bool,
    ) -> Vec<(&'a IndexedObject, &'a ObjectRef)> {
        SignalLibrary::new(workspace).refs(uuid, with_declaration)
    }

    fn signal_hover(
        cursor: &YamlCursor,
        uuid: &str,
        workspace: &[IndexedObject],
        buffer: (&str, usize),
    ) -> Option<String> {
        super::signal_hover(cursor, uuid, &SignalLibrary::new(workspace), buffer)
    }

    const A: &str = "00000000-0000-4000-8004-00000000000a";
    const B: &str = "00000000-0000-4000-8004-00000000000b";

    fn objective(path: &str, uuid: u32, schema: &str, tlp: &str, signals: &str) -> IndexedObject {
        let tlp = if tlp.is_empty() {
            String::new()
        } else {
            format!("  tlp: {tlp}\n")
        };
        let source = format!(
            "name: O{uuid}\nmetadata:\n  uuid: 00000000-0000-4000-8002-{uuid:012}\n  schema: {schema}\n{tlp}objective:\n  signals:\n{signals}"
        );
        index_object(path, &source).unwrap()
    }

    fn def(name: &str, uuid: &str) -> String {
        format!("    - name: {name}\n      uuid: {uuid}\n")
    }

    #[test]
    fn the_library_is_the_first_definition_per_uuid_in_path_order() {
        // Given out of order: `a` owns A though `b` comes first in the slice.
        let b = objective(
            "/w/b.yaml",
            2,
            "objective::1.1",
            "",
            &(def("twin", &A.to_uppercase()) + &def("bee", B)),
        );
        let a = objective("/w/a.yaml", 1, "objective::1.0", "red", &def("alpha", A));
        let rule = index_object(
            "/w/0.yaml",
            "name: r\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\n",
        )
        .unwrap();
        let workspace = [b, rule, a];
        let library = signal_library(&workspace);
        let seen: Vec<(&str, &str, &str)> = library
            .iter()
            .map(|d| (d.name, d.uuid, d.owner.path.as_str()))
            .collect();
        assert_eq!(seen, [("alpha", A, "/w/a.yaml"), ("bee", B, "/w/b.yaml")]);
        assert_eq!(library[1].position, 1);
        assert_eq!(library[0].tlp(), "red");
        assert_eq!(library[1].tlp(), "");
        // Whatever the case; unknown or empty names nothing.
        let found = find_signal(&workspace, &A.to_uppercase()).unwrap();
        assert_eq!(
            (found.name, found.owner.path.as_str()),
            ("alpha", "/w/a.yaml")
        );
        assert!(find_signal(&workspace, "00000000-0000-4000-8004-0000000000ff").is_none());
        assert!(find_signal(&workspace, "").is_none());
        assert!(signal_library(&[]).is_empty());
    }

    #[test]
    fn bindings_empty_and_non_text_uuids_are_not_definitions() {
        let signals = format!(
            "    - reuse: {A}\n    - name: blank\n      uuid: ''\n    - name: number\n      uuid: 5\n{}",
            def("real", B)
        );
        let o = objective("/w/o.yaml", 3, "objective::1.1", "", &signals);
        let workspace = [o];
        let library = signal_library(&workspace);
        assert_eq!(library.len(), 1);
        // The position counts every entry of the list.
        assert_eq!((library[0].name, library[0].position), ("real", 3));
        assert_eq!(
            library[0].uuid_range().unwrap().start,
            opentide_core::Position::new(12, 12)
        );
    }

    #[test]
    fn a_reference_is_classified_by_its_field_path() {
        use SignalRefKind::{Binding, Definition, DetectionModel, Parent};
        for (path, kind) in [
            ("detection_model", Some(DetectionModel)),
            ("objective.signals.0.uuid", Some(Definition)),
            ("objective.signals.12.reuse", Some(Binding)),
            ("objective.signals.3.parent", Some(Parent)),
            ("objective.signals.x.reuse", None),
            ("objective.signals..reuse", None),
            ("objective.signals.0.name", None),
            ("objective.signals.0", None),
            ("objective.threats.0", None),
            ("threat.chaining.0.vector", None),
            ("signals.0.reuse", None),
        ] {
            assert_eq!(SignalRefKind::of(path), kind, "{path}");
        }
    }

    #[test]
    fn refs_leave_out_definitions_on_request_and_other_uuids() {
        let owner = objective("/w/a.yaml", 1, "objective::1.0", "", &def("alpha", A));
        let consumer = objective(
            "/w/c.yaml",
            2,
            "objective::1.1",
            "",
            &format!("    - reuse: {}\n    - reuse: {B}\n", A.to_uppercase()),
        );
        let workspace = [owner, consumer];
        let paths = |with| {
            signal_refs(&workspace, A, with)
                .into_iter()
                .map(|(o, r)| (o.path.as_str(), r.field_path.as_str()))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            paths(true),
            [
                ("/w/a.yaml", "objective.signals.0.uuid"),
                ("/w/c.yaml", "objective.signals.0.reuse")
            ]
        );
        assert_eq!(paths(false), [("/w/c.yaml", "objective.signals.0.reuse")]);
        // B is bound but defined nowhere: not a signal of the library.
        assert!(signal_refs(&workspace, B, true).is_empty());
    }

    #[test]
    fn markdown_shows_what_the_definition_has() {
        let full = objective(
            "/w/a.yaml",
            1,
            "objective::1.0",
            "amber",
            &format!(
                "    - name: alpha\n      uuid: {A}\n      severity: High\n      description: '  why  '\n"
            ),
        );
        let bare = objective("/w/b.yaml", 2, "objective::1.0", "", &def("beta", B));
        let workspace = [full, bare];
        let md = |uuid| signal_markdown(&find_signal(&workspace, uuid).unwrap());
        assert_eq!(
            md(A),
            format!(
                "**alpha** (signal)\n\n`{A}`\n\nOwner: **O1** · severity `High` · TLP `amber`\n\nwhy"
            )
        );
        assert_eq!(
            md(B),
            format!("**beta** (signal)\n\n`{B}`\n\nOwner: **O2**")
        );
    }

    #[test]
    fn the_hover_is_for_signal_fields_only() {
        let owner = objective("/w/a.yaml", 1, "objective::1.0", "", &def("alpha", A));
        let workspace = [owner];
        let hover = |source: &str| {
            let at = source.find(A).unwrap() + 3;
            let cursor = yaml_cursor(source, at);
            signal_hover(&cursor, A, &workspace, (source, at))
        };
        for field in [
            format!("name: n\nobjective:\n  signals:\n    - reuse: {A}\n"),
            format!("name: n\nobjective:\n  signals:\n    - parent: {A}\n"),
            format!("name: n\nobjective:\n  signals:\n    - uuid: {A}\n"),
            format!("name: n\ndetection_model: {A}\n"),
        ] {
            assert!(hover(&field).is_some(), "{field}");
        }
        for other in [
            format!("name: n\ndescription: {A}\n"),
            format!("name: n\nobjective:\n  signals:\n    - description: {A}\n"),
            format!("name: n\nobjective:\n  threats:\n    - {A}\n"),
        ] {
            assert!(hover(&other).is_none(), "{other}");
        }
    }

    fn complete(source: &str, schema: &str, workspace: &[IndexedObject]) -> Option<Vec<String>> {
        let cursor = yaml_cursor(source, source.len() - usize::from(source.ends_with('\n')));
        reuse_completions(source, schema, &cursor, workspace)
            .map(|items| items.into_iter().map(|i| i.label).collect())
    }

    #[test]
    fn completion_filters_by_schema_field_own_bound_and_typed_text() {
        let owner = objective(
            "/w/a.yaml",
            1,
            "objective::1.0",
            "",
            &(def("alpha", A) + &def("bee", B)),
        );
        let own_uuid = 2;
        let workspace = [owner];
        let head = format!(
            "name: c\nmetadata:\n  uuid: 00000000-0000-4000-8002-{own_uuid:012}\n  schema: objective::1.1\nobjective:\n  signals:\n"
        );
        let all = || Some(vec!["O1::alpha".to_owned(), "O1::bee".to_owned()]);
        assert_eq!(
            complete(
                &format!("{head}    - reuse: \n"),
                "objective::1.1",
                &workspace
            ),
            all()
        );
        // Only on the 1.1 schema, the `reuse` value of a signal.
        assert_eq!(
            complete(
                &format!("{head}    - reuse: \n"),
                "objective::1.0",
                &workspace
            ),
            None
        );
        assert_eq!(
            complete(&format!("{head}    - reuse: \n"), "", &workspace),
            None
        );
        assert_eq!(
            complete(
                &format!("{head}    - uuid: \n"),
                "objective::1.1",
                &workspace
            ),
            None
        );
        assert_eq!(
            complete(&format!("{head}    - reu"), "objective::1.1", &workspace),
            None
        );
        // A UUID bound already is left out, in any case; the typed one is not.
        assert_eq!(
            complete(
                &format!("{head}    - reuse: {}\n    - reuse: \n", A.to_uppercase()),
                "objective::1.1",
                &workspace
            ),
            Some(vec!["O1::bee".to_owned()])
        );
        assert_eq!(
            complete(
                &format!("{head}    - reuse: {A}\n"),
                "objective::1.1",
                &workspace
            ),
            Some(vec!["O1::alpha".to_owned()])
        );
        // The typed text filters by the UUID's start or the label, any case.
        assert_eq!(
            complete(
                &format!("{head}    - reuse: 00000000-0000-4000-8004-00000000000b"),
                "objective::1.1",
                &workspace
            ),
            Some(vec!["O1::bee".to_owned()])
        );
        assert_eq!(
            complete(
                &format!("{head}    - reuse: BEE"),
                "objective::1.1",
                &workspace
            ),
            Some(vec!["O1::bee".to_owned()])
        );
        assert_eq!(
            complete(
                &format!("{head}    - reuse: nope"),
                "objective::1.1",
                &workspace
            ),
            Some(Vec::new())
        );
        // The objective's own definitions are left out.
        let own = objective(
            "/w/c.yaml",
            own_uuid,
            "objective::1.1",
            "",
            &def("mine", "00000000-0000-4000-8004-0000000000c1"),
        );
        let both = [workspace[0].clone(), own];
        assert_eq!(
            complete(&format!("{head}    - reuse: \n"), "objective::1.1", &both),
            all()
        );
    }

    #[test]
    fn a_completion_item_inserts_the_uuid_and_documents_the_signal() {
        let owner = objective(
            "/w/a.yaml",
            1,
            "objective::1.0",
            "green",
            &format!("    - name: alpha\n      uuid: {A}\n      severity: Low\n"),
        );
        let workspace = [owner];
        let source =
            "name: c\nmetadata:\n  schema: objective::1.1\nobjective:\n  signals:\n    - reuse: ";
        let cursor = yaml_cursor(source, source.len());
        let items = reuse_completions(source, "objective::1.1", &cursor, &workspace).unwrap();
        assert_eq!(items.len(), 1);
        let item = &items[0];
        assert_eq!(item.label, "O1::alpha");
        assert_eq!(item.kind, "reference");
        assert_eq!(item.detail.as_deref(), Some("O1 · Low"));
        assert_eq!(item.insert_text.as_deref(), Some(A));
        assert_eq!(
            item.filter_text.as_deref(),
            Some(format!("{A} O1::alpha").as_str())
        );
        assert!(
            item.documentation
                .as_deref()
                .unwrap()
                .contains("TLP `green`")
        );
    }

    fn plain(path: &str, kind: &str, uuid: &str) -> IndexedObject {
        index_object(
            path,
            &format!("name: {kind}\nmetadata:\n  uuid: {uuid}\n  schema: {kind}::1.0\n"),
        )
        .unwrap()
    }

    #[test]
    fn an_object_with_the_uuid_first_takes_it_from_a_definition() {
        let owner = objective("/w/a.yaml", 1, "objective::1.0", "", &def("alpha", A));
        // A threat comes before every objective, whatever the path.
        let threat = plain("/w/z.yaml", "threat", &A.to_uppercase());
        // A rule comes after: its UUID is the signal's.
        let rule = plain("/w/0.yaml", "rule", B);
        let late = objective("/w/b.yaml", 2, "objective::1.0", "", &def("bee", B));
        let workspace = [owner, threat, rule, late];
        let library = SignalLibrary::new(&workspace);
        assert!(matches!(library.resolve(A), Some(Claim::Object(o)) if o.object_type == "threat"));
        assert!(library.signal(A).is_none());
        assert!(library.refs(A, true).is_empty());
        assert!(matches!(library.resolve(B), Some(Claim::Signal(d)) if d.name == "bee"));
        let names: Vec<&str> = library.signals().iter().map(|d| d.name).collect();
        assert_eq!(names, ["bee"]);
    }

    #[test]
    fn an_objectives_own_uuid_comes_before_its_definitions() {
        let own = "00000000-0000-4000-8002-000000000001";
        let o = objective("/w/a.yaml", 1, "objective::1.0", "", &def("self", own));
        let workspace = [o];
        let library = SignalLibrary::new(&workspace);
        assert!(library.signal(&own.to_uppercase()).is_none());
        assert!(matches!(library.resolve(own), Some(Claim::Object(_))));
        assert!(library.signals().is_empty());
    }

    #[test]
    fn a_mixed_entry_is_no_definition_and_a_twin_is_a_reference() {
        let mixed = objective(
            "/w/a.yaml",
            1,
            "objective::1.1",
            "",
            &format!("    - name: both\n      uuid: {A}\n      reuse: {B}\n"),
        );
        let owner = objective(
            "/w/b.yaml",
            2,
            "objective::1.0",
            "",
            &(def("alpha", A) + &def("bee", B)),
        );
        let twin = objective("/w/c.yaml", 3, "objective::1.0", "", &def("twin", A));
        let workspace = [mixed, owner, twin];
        let library = SignalLibrary::new(&workspace);
        let owners = |uuid, with| {
            library
                .refs(uuid, with)
                .into_iter()
                .map(|(o, r)| (o.path.as_str(), r.field_path.as_str()))
                .collect::<Vec<_>>()
        };
        assert_eq!(library.signal(A).unwrap().owner.path, "/w/b.yaml");
        // The declaration is `b`'s alone: the mixed entry and the twin stay.
        assert_eq!(
            owners(A, false),
            [
                ("/w/a.yaml", "objective.signals.0.uuid"),
                ("/w/c.yaml", "objective.signals.0.uuid")
            ]
        );
        assert_eq!(owners(A, true).len(), 3);
        // The mixed entry binds B.
        assert!(owners(B, false).contains(&("/w/a.yaml", "objective.signals.0.reuse")));
    }

    #[test]
    fn the_definition_has_its_range_and_a_blank_description_adds_nothing() {
        let o = objective(
            "/w/a.yaml",
            1,
            "objective::1.0",
            "",
            &format!("    - name: alpha\n      uuid: {A}\n      description: '   '\n"),
        );
        let workspace = [o];
        let found = find_signal(&workspace, A).unwrap();
        assert_eq!(
            found.uuid_range().unwrap(),
            opentide_core::Range::new(
                opentide_core::Position::new(7, 12),
                opentide_core::Position::new(7, 48)
            )
        );
        assert_eq!(
            signal_markdown(&found),
            format!("**alpha** (signal)\n\n`{A}`\n\nOwner: **O1**")
        );
    }

    #[test]
    fn completion_reads_the_buffer_not_its_text() {
        let owner = objective(
            "/w/a.yaml",
            1,
            "objective::1.0",
            "",
            &(def("alpha", A)
                + &def("bee", B)
                + &def("cee", "00000000-0000-4000-8004-00000000000c")),
        );
        let workspace = [owner];
        let head = "name: c\nmetadata:\n  schema: objective::1.1\nobjective:\n  signals:\n";
        // A definition of the buffer, anywhere in it, is left out, not
        // only a `uuid:` the buffer's top has; text that mentions a UUID
        // does not count.
        let source = format!(
            "{head}    - name: mine\n      uuid: {}\n      description: see {B}\n    - reuse: ",
            A.to_uppercase()
        );
        assert_eq!(
            complete(&source, "objective::1.1", &workspace),
            Some(vec!["O1::bee".to_owned(), "O1::cee".to_owned()])
        );
        // The typed text may be quoted; a bare quote filters nothing.
        let quoted = |typed: &str| {
            complete(
                &format!("{head}    - reuse: {typed}"),
                "objective::1.1",
                &workspace,
            )
        };
        let all = Some(vec![
            "O1::alpha".to_owned(),
            "O1::bee".to_owned(),
            "O1::cee".to_owned(),
        ]);
        assert_eq!(quoted("\""), all);
        assert_eq!(
            quoted("'00000000-0000-4000-8004-00000000000b"),
            Some(vec!["O1::bee".to_owned()])
        );
        // A shared strict prefix keeps every UUID it starts, a substring in
        // the middle of a UUID none, and the label matches in the middle.
        assert_eq!(quoted("00000000-0000-4000-8004-"), all);
        assert_eq!(quoted("4000-8004-00000000000b"), Some(Vec::new()));
        assert_eq!(
            quoted("ee"),
            Some(vec!["O1::bee".to_owned(), "O1::cee".to_owned()])
        );
        assert_eq!(quoted("O1::ALPHA"), Some(vec!["O1::alpha".to_owned()]));
        // The objective's own definitions, by its own uuid, are left out
        // (a top-level `uuid` first, else `metadata.uuid`).
        let own = objective(
            "/w/c.yaml",
            9,
            "objective::1.1",
            "",
            &def("mine", "00000000-0000-4000-8004-0000000000c1"),
        );
        let both = [workspace[0].clone(), own];
        let source = "name: c\nuuid: 00000000-0000-4000-8002-000000000009\nmetadata:\n  schema: objective::1.1\nobjective:\n  signals:\n    - reuse: ";
        assert_eq!(complete(source, "objective::1.1", &both).unwrap().len(), 3);
    }

    #[test]
    fn hover_works_in_a_flow_mapping_on_a_quoted_value_and_not_on_the_key() {
        let owner = objective("/w/a.yaml", 1, "objective::1.0", "", &def("alpha", A));
        let consumer = objective("/w/c.yaml", 2, "objective::1.1", "", "");
        let workspace = [owner, consumer];
        let hover = |source: &str, at: usize| crate::tide::hover_tide(source, at, &workspace);
        let head = "name: n\nobjective:\n  signals:\n";
        for line in [
            format!("    - {{reuse: {A}}}\n"),
            format!("    - reuse: \"{A}\"\n"),
            format!("    - reuse: '{A}'\n"),
        ] {
            let source = format!("{head}{line}");
            let at = source.find(A).unwrap() + 4;
            let md = hover(&source, at).unwrap_or_default();
            assert!(md.starts_with("**alpha** (signal)"), "{line}: {md}");
        }
        // On the `reuse` key: the field's hover, not a signal's.
        let source = format!("{head}    - reuse: {A}\n");
        let at = source.find("reuse").unwrap() + 2;
        assert!(!hover(&source, at).unwrap_or_default().contains("(signal)"));
    }

    // The rules below are `opentide-workspace`'s (`Index::claims`,
    // `rebuild_signals`): the editor and `validate` must name the same owner.

    #[test]
    fn an_object_is_found_by_its_exact_uuid_and_a_signal_in_any_case() {
        let threat = plain("/w/t.yaml", "threat", A);
        let owner = objective("/w/a.yaml", 1, "objective::1.0", "", &def("alpha", B));
        let workspace = [threat, owner];
        let library = SignalLibrary::new(&workspace);
        // Claimed in any case, so a signal cannot take it...
        assert!(matches!(
            library.resolve(&A.to_uppercase()),
            Some(Claim::Object(_))
        ));
        assert!(library.signal(&A.to_uppercase()).is_none());
        // ...but an object reference names it only as the object writes it.
        assert_eq!(library.object(A).unwrap().path, "/w/t.yaml");
        assert!(library.object(&A.to_uppercase()).is_none());
        // A signal is found in any case, and is no object.
        assert_eq!(library.signal(&B.to_uppercase()).unwrap().name, "alpha");
        assert!(library.object(B).is_none());
        assert!(library.object("nothing").is_none());
    }

    #[test]
    fn two_objects_in_two_cases_each_keep_their_own_exact_uuid() {
        let upper = plain("/w/a.yaml", "rule", &A.to_uppercase());
        let lower = plain("/w/b.yaml", "rule", A);
        let workspace = [lower, upper];
        let library = SignalLibrary::new(&workspace);
        assert_eq!(library.object(A).unwrap().path, "/w/b.yaml");
        assert_eq!(library.object(&A.to_uppercase()).unwrap().path, "/w/a.yaml");
    }

    #[test]
    fn a_padded_uuid_is_not_trimmed_and_a_blank_one_is_a_name() {
        let signals = format!(
            "    - name: blank\n      uuid: '  '\n    - name: padded\n      uuid: ' {A} '\n"
        );
        let o = objective("/w/o.yaml", 1, "objective::1.1", "", &signals);
        let workspace = [o];
        let library = SignalLibrary::new(&workspace);
        // `holds_name`: any non-empty string is a UUID, and none is trimmed.
        assert_eq!(library.signals().len(), 2);
        assert!(library.signal("  ").is_some());
        assert_eq!(library.signal(&format!(" {A} ")).unwrap().name, "padded");
        assert!(library.signal(A).is_none());
    }

    #[test]
    fn the_case_fold_is_validates_to_lowercase() {
        let o = objective(
            "/w/o.yaml",
            1,
            "objective::1.0",
            "",
            &def("accent", "\u{c9}CLAIR"),
        );
        let workspace = [o];
        let library = SignalLibrary::new(&workspace);
        assert!(library.signal("\u{e9}clair").is_some());
    }

    #[test]
    fn a_family_after_the_rules_claims_last_and_paths_sort_by_bytes() {
        let other = plain("/w/0.yaml", "visibility", A);
        let rule = plain("/w/z.yaml", "rule", A);
        let upper = plain("/w/B.yaml", "threat", B);
        let lower = plain("/w/a.yaml", "threat", &B.to_uppercase());
        let workspace = [other, rule, lower, upper];
        let library = SignalLibrary::new(&workspace);
        assert!(matches!(library.resolve(A), Some(Claim::Object(o)) if o.object_type == "rule"));
        // `B` sorts before `a` in byte order.
        assert!(matches!(library.resolve(B), Some(Claim::Object(o)) if o.path == "/w/B.yaml"));
    }

    #[test]
    fn completion_leaves_out_the_buffers_own_definitions_by_its_metadata_uuid() {
        // A top-level `uuid` and a `metadata.uuid` that differ: the object
        // claims its `metadata.uuid`, and the signals belong to it.
        let owner = objective(
            "/w/a.yaml",
            1,
            "objective::1.1",
            "",
            &(def("alpha", A) + &def("bee", B)),
        );
        let other = objective(
            "/w/b.yaml",
            2,
            "objective::1.1",
            "",
            &def("gamma", "00000000-0000-4000-8004-0000000000c1"),
        );
        let workspace = [owner, other];
        let source = "name: c\nuuid: 00000000-0000-4000-8002-000000000002\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  schema: objective::1.1\nobjective:\n  signals:\n    - reuse: ";
        let cursor = yaml_cursor(source, source.len());
        let labels: Vec<String> = reuse_completions(source, "objective::1.1", &cursor, &workspace)
            .unwrap()
            .into_iter()
            .map(|i| i.label)
            .collect();
        // Owned by O1 (its `metadata.uuid`): left out; O2's stays.
        assert_eq!(labels, ["O2::gamma"]);
    }
}
