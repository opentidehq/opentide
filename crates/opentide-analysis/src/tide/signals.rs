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
            let uuid = item
                .get("uuid")?
                .as_str()
                .filter(|u| !u.trim().is_empty())?;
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

/// The library: each UUID's first definition in index order, in that order.
#[must_use]
pub fn signal_library(workspace: &[IndexedObject]) -> Vec<SignalDef<'_>> {
    let mut objectives: Vec<&IndexedObject> = workspace
        .iter()
        .filter(|object| object.object_type == "objective")
        .collect();
    objectives.sort_by(|a, b| a.path.as_bytes().cmp(b.path.as_bytes()));
    let mut seen = BTreeSet::new();
    objectives
        .into_iter()
        .flat_map(definitions_of)
        .filter(|def| seen.insert(def.uuid.to_ascii_lowercase()))
        .collect()
}

/// The library definition of `uuid`, whatever its case.
#[must_use]
pub fn find_signal<'a>(workspace: &'a [IndexedObject], uuid: &str) -> Option<SignalDef<'a>> {
    signal_library(workspace)
        .into_iter()
        .find(|def| def.uuid.eq_ignore_ascii_case(uuid))
}

/// Every place the workspace names the signal `uuid`: its definition,
/// bindings, `parent`s and rules' `detection_model`s, each with the entry that
/// holds it. The definitions are left out unless `with_definition`. Empty
/// when no definition in the library has the UUID.
#[must_use]
pub fn signal_refs<'a>(
    workspace: &'a [IndexedObject],
    uuid: &str,
    with_definition: bool,
) -> Vec<(&'a IndexedObject, &'a ObjectRef)> {
    if find_signal(workspace, uuid).is_none() {
        return Vec::new();
    }
    workspace
        .iter()
        .flat_map(|object| object.refs.iter().map(move |found| (object, found)))
        .filter(|(_, found)| found.uuid.eq_ignore_ascii_case(uuid))
        .filter(|(_, found)| {
            SignalRefKind::of(&found.field_path)
                .is_some_and(|kind| with_definition || kind != SignalRefKind::Definition)
        })
        .collect()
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
/// one, and only for a UUID the library defines.
#[must_use]
pub fn signal_hover(
    cursor: &YamlCursor,
    value: &str,
    workspace: &[IndexedObject],
) -> Option<String> {
    if !on_signal_field(cursor) {
        return None;
    }
    find_signal(workspace, value.trim()).map(|def| signal_markdown(&def))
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
    let typed = cursor.value.as_deref().map(str::trim).unwrap_or("");
    let own = crate::tide::intel::document_uuid(source).unwrap_or_default();
    let mut bound: BTreeSet<String> = bound_in(source);
    bound.remove(&typed.to_ascii_lowercase());
    let lowered = typed.to_ascii_lowercase();
    Some(
        signal_library(workspace)
            .into_iter()
            .filter(|def| !def.owner.uuid.eq_ignore_ascii_case(&own))
            .filter(|def| !bound.contains(&def.uuid.to_ascii_lowercase()))
            .filter(|def| {
                let label = format!("{}::{}", def.owner.name, def.name).to_ascii_lowercase();
                lowered.is_empty()
                    || def.uuid.to_ascii_lowercase().starts_with(&lowered)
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
                    .with_docs(signal_markdown(&def))
                    .with_filter_text(format!("{} {label}", def.uuid))
                    .with_insert_text(def.uuid)
            })
            .collect(),
    )
}

/// The lower-cased `reuse` values the document binds.
fn bound_in(source: &str) -> BTreeSet<String> {
    let Some(body) = crate::tide::yaml::parse(source) else {
        return BTreeSet::new();
    };
    body.node()
        .get("objective")
        .and_then(|objective| objective.get("signals"))
        .and_then(Node::items)
        .map(|items| {
            items
                .iter()
                .filter_map(|item| item.get("reuse")?.as_str())
                .map(|uuid| uuid.trim().to_ascii_lowercase())
                .collect()
        })
        .unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tide::index_object;
    use crate::tide::yaml_path::yaml_cursor;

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
    fn bindings_blank_and_non_text_uuids_are_not_definitions() {
        let signals = format!(
            "    - reuse: {A}\n    - name: blank\n      uuid: '  '\n    - name: number\n      uuid: 5\n{}",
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
            signal_hover(&cursor, A, &workspace)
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
}
