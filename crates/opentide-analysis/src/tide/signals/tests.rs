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
const C: &str = "00000000-0000-4000-8004-00000000000c";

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

/// An empty mapping written as the top-level `uuid` names nothing, as an
/// empty string does: the object is indexed under its `metadata.uuid`.
#[test]
fn an_empty_top_level_uuid_falls_back_to_the_metadata_uuid() {
    let identifier = |top: &str| {
        let source =
            format!("name: O\nuuid: {top}\nmetadata:\n  uuid: {A}\n  schema: objective::1.1\n");
        index_object("/w/o.yaml", &source).and_then(|object| object.identifier.clone())
    };
    assert_eq!(identifier("{}").as_deref(), Some(A));
    assert_eq!(identifier("''").as_deref(), Some(A));
    assert_eq!(identifier("[]").as_deref(), Some(A));
    assert_eq!(identifier("~").as_deref(), Some(A));
    assert_eq!(identifier("false").as_deref(), Some(A));
    // Written but naming nothing: no identifier at all.
    assert_eq!(identifier("{a: 1}"), None);
    assert_eq!(identifier(B).as_deref(), Some(B));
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
        .map(|d| (d.name, &*d.uuid, d.owner.path.as_str()))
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
fn bindings_empty_and_non_name_uuids_are_not_definitions() {
    // A number is a name (`validate` reads `uuid: 5` as a definition);
    // an empty string, a boolean, `null` and a collection are not.
    let signals = format!(
        "    - reuse: {A}\n    - name: blank\n      uuid: ''\n    - name: flag\n      uuid: true\n    - name: nothing\n      uuid:\n    - name: list\n      uuid: [1]\n    - name: number\n      uuid: 5\n{}",
        def("real", B)
    );
    let o = objective("/w/o.yaml", 3, "objective::1.1", "", &signals);
    let workspace = [o];
    let library = signal_library(&workspace);
    // The position counts every entry of the list.
    let seen: Vec<(&str, &str, usize)> = library
        .iter()
        .map(|d| (d.name, &*d.uuid, d.position))
        .collect();
    assert_eq!(seen, [("number", "5", 5), ("real", B, 6)]);
    assert_eq!(
        library[1].uuid_range().unwrap().start,
        opentide_core::Position::new(18, 12)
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
    reuse_completions(source, source.len(), schema, &cursor, workspace, None)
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
    let items = reuse_completions(
        source,
        source.len(),
        "objective::1.1",
        &cursor,
        &workspace,
        None,
    )
    .unwrap();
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
        &(def("alpha", A) + &def("bee", B) + &def("cee", "00000000-0000-4000-8004-00000000000c")),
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

#[test]
fn a_value_with_blanks_around_it_is_no_signal_in_the_hover() {
    // RFC 0011: a reference is never trimmed, so `validate` finds no signal in a padded
    // value and the hover shows none (the unpadded one does, in any case).
    let owner = objective("/w/a.yaml", 1, "objective::1.0", "", &def("alpha", A));
    let consumer = objective("/w/c.yaml", 2, "objective::1.1", "", "");
    let workspace = [owner, consumer];
    let hover = |source: &str| {
        let at = source.to_ascii_lowercase().find(A).unwrap() + 4;
        crate::tide::hover_tide(source, at, &workspace).unwrap_or_default()
    };
    let head = "name: n\nobjective:\n  signals:\n";
    for line in [
        format!("    - reuse: {A}\n"),
        format!("    - reuse: '{}'\n", A.to_uppercase()),
        format!("    - {{reuse: \"{A}\"}}\n"),
    ] {
        let md = hover(&format!("{head}{line}"));
        assert!(md.starts_with("**alpha** (signal)"), "{line}: {md}");
    }
    for line in [
        format!("    - reuse: ' {A} '\n"),
        format!("    - reuse: \"{A} \"\n"),
        format!("    - {{reuse: ' {A}'}}\n"),
    ] {
        let md = hover(&format!("{head}{line}"));
        assert!(!md.contains("(signal)"), "{line}: {md}");
    }
    let rule = format!("name: r\ndetection_model: ' {A} '\n");
    assert!(!hover(&rule).contains("(signal)"));
}

/// A hover the buffer's references place (a flow mapping) compares byte
/// offsets: it scans no text from its start (the fuzz targets' linear
/// work budget), and covers the value from its first byte to its end.
#[test]
fn a_flow_mapping_hover_scans_no_text_from_its_start() {
    let owner = objective("/w/a.yaml", 1, "objective::1.0", "", &def("alpha", A));
    let workspace = [owner];
    let source = format!("name: n\nobjective:\n  signals:\n    - {{reuse: {A}}}\n");
    let start = source.find(A).unwrap();
    for at in [start, start + A.len()] {
        let before = opentide_core::scans_from_the_start();
        let md = crate::tide::hover_tide(&source, at, &workspace).unwrap_or_default();
        assert_eq!(opentide_core::scans_from_the_start(), before, "at {at}");
        assert!(md.starts_with("**alpha** (signal)"), "at {at}: {md}");
    }
    let past = crate::tide::hover_tide(&source, start + A.len() + 1, &workspace);
    assert!(!past.unwrap_or_default().contains("(signal)"));
}

// The rules below are `opentide-workspace`'s (`Index::claims`,
// `rebuild_signals`): the editor and `validate` must name the same owner.

#[test]
fn an_object_and_a_signal_are_each_found_in_any_case() {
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
    // ...and an object reference names it in any case too (RFC 0011).
    assert_eq!(library.object(A).unwrap().path, "/w/t.yaml");
    assert_eq!(library.object(&A.to_uppercase()).unwrap().path, "/w/t.yaml");
    // A signal is found in any case, and is no object.
    assert_eq!(library.signal(&B.to_uppercase()).unwrap().name, "alpha");
    assert!(library.object(B).is_none());
    assert!(library.object("nothing").is_none());
}

#[test]
fn two_objects_in_two_cases_are_one_claim_and_a_reference_finds_the_exact_one_first() {
    let upper = plain("/w/a.yaml", "rule", &A.to_uppercase());
    let lower = plain("/w/b.yaml", "rule", A);
    let workspace = [lower, upper];
    let library = SignalLibrary::new(&workspace);
    // The two are one claim, the first in index order...
    assert!(matches!(library.resolve(A), Some(Claim::Object(o)) if o.path == "/w/a.yaml"));
    // ...and a reference finds the object written exactly as it is, as `Index::object` does,
    // else the first in index order.
    assert_eq!(library.object(A).unwrap().path, "/w/b.yaml");
    assert_eq!(library.object(&A.to_uppercase()).unwrap().path, "/w/a.yaml");
    let mixed = A.replacen('a', "A", 1);
    assert_eq!(library.object(&mixed).unwrap().path, "/w/a.yaml");
    assert_eq!(library.object_in("rule", A).unwrap().path, "/w/b.yaml");
    assert!(library.object_in("threat", A).is_none());
}

#[test]
fn a_padded_uuid_is_a_name_and_no_needle_is_trimmed() {
    let signals = format!(
        "    - name: blank\n      uuid: '  '\n    - name: padded\n      uuid: ' {A} '\n    - name: plain\n      uuid: {B}\n"
    );
    let o = objective("/w/o.yaml", 1, "objective::1.1", "", &signals);
    let workspace = [o];
    let library = SignalLibrary::new(&workspace);
    // `holds_name`: any non-empty string is a UUID, and none is trimmed.
    assert_eq!(library.signals().len(), 3);
    // RFC 0011, as `Index::signal`: neither a key nor a needle is trimmed. A padded
    // definition is found by its exact text (in any ASCII case) and by no other, and a
    // plain one by itself, never by a needle with blanks around it.
    assert_eq!(library.signal(&format!(" {A} ")).unwrap().name, "padded");
    assert_eq!(
        library
            .signal(&format!(" {} ", A.to_uppercase()))
            .unwrap()
            .name,
        "padded"
    );
    assert!(library.signal(A).is_none());
    assert!(library.signal(&format!("{A} ")).is_none());
    assert_eq!(library.signal(B).unwrap().name, "plain");
    assert!(library.signal(&format!(" {B}\t")).is_none());
    assert!(library.signal(&format!(" {B} ")).is_none());
    assert!(library.signal(&format!(" {} ", B.to_uppercase())).is_none());
    // A blank is a name of its own, found by itself and by no other blank.
    assert_eq!(library.signal("  ").unwrap().name, "blank");
    assert!(library.signal(" ").is_none());
    assert!(library.signal("").is_none());
    // A blank `uuid` is no reference: it has no place of its own.
    assert!(library.signals()[0].uuid_range().is_none());
}

#[test]
fn only_ascii_letters_are_folded_to_claim() {
    // One fold, with `validate`: ASCII letters only, whatever else the UUID holds. `\u{c9}`
    // and `\u{e9}` are two letters, with or without an ASCII capital beside them.
    let signals = format!(
        "{}{}",
        def("upper", "\u{c9}CLAIR"),
        def("accent", "\u{c9}\u{e9}")
    );
    let o = objective("/w/o.yaml", 1, "objective::1.0", "", &signals);
    let twin = objective(
        "/w/p.yaml",
        2,
        "objective::1.0",
        "",
        &format!(
            "{}{}{}",
            def("lower", "\u{e9}clair"),
            def("other", "\u{e9}\u{e9}"),
            def("ascii", "\u{c9}clair")
        ),
    );
    let workspace = [o, twin];
    let library = SignalLibrary::new(&workspace);
    let names: Vec<&str> = library.signals().iter().map(|d| d.name).collect();
    // `\u{c9}CLAIR` and `\u{c9}clair` fold to one claim; no accent folds to another.
    assert_eq!(names, ["upper", "accent", "lower", "other"]);
}

#[test]
fn the_case_fold_is_the_ascii_fold() {
    let o = objective(
        "/w/o.yaml",
        1,
        "objective::1.0",
        "",
        &format!("{}{}", def("accent", "x-\u{c9}"), def("capital", "ABC")),
    );
    let workspace = [o];
    let library = SignalLibrary::new(&workspace);
    assert_eq!(library.signal("X-\u{c9}").unwrap().name, "accent");
    assert!(library.signal("x-\u{e9}").is_none());
    assert!(library.signal("X-\u{e9}").is_none());
    assert_eq!(library.signal("abc").unwrap().name, "capital");
    assert_eq!(fold("X-\u{c9}"), "x-\u{c9}");
    assert_ne!(fold("x-\u{c9}"), fold("x-\u{e9}"));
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
    let labels: Vec<String> = reuse_completions(
        source,
        source.len(),
        "objective::1.1",
        &cursor,
        &workspace,
        None,
    )
    .unwrap()
    .into_iter()
    .map(|i| i.label)
    .collect();
    // Owned by O1 (its `metadata.uuid`): left out; O2's stays.
    assert_eq!(labels, ["O2::gamma"]);
}

#[test]
fn markdown_shows_names_as_written() {
    let o = index_object(
        "/w/o.yaml",
        &format!(
            "name: my_owner*\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  schema: objective::1.1\nobjective:\n  signals:\n    - name: a_b *c* `d` [e]\n      uuid: {A}\n      severity: 'lo`w'\n"
        ),
    )
    .unwrap();
    let workspace = [o];
    let library = SignalLibrary::new(&workspace);
    let md = signal_markdown(&library.signals()[0]);
    assert!(
        md.starts_with("**a\\_b \\*c\\* \\`d\\` \\[e\\]** (signal)\n\n"),
        "{md}"
    );
    assert!(md.contains("Owner: **my\\_owner\\***"), "{md}");
    // A code span is fenced by more backticks than it holds.
    assert!(md.contains("severity ``lo`w``"), "{md}");
}

#[test]
fn a_definition_the_text_could_not_place_has_no_range() {
    let source = format!(
        "name: O\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  schema: objective::1.1\nobjective:\n  signals:\n    - name: n\n      uuid: {A}\n"
    );
    let placed = index_object("/w/o.yaml", &source).unwrap();
    let body = crate::tide::yaml::parse(&source).unwrap();
    // An object whose text is not at hand: every reference is a point at
    // the start of the file.
    let unplaced = IndexedObject::from_body(
        "/w/p.yaml",
        "objective",
        "00000000-0000-4000-8002-000000000002",
        "P",
        body,
    );
    let workspace = [placed, unplaced];
    let library = SignalLibrary::new(&workspace);
    assert_eq!(library.signals().len(), 1);
    assert!(library.signals()[0].uuid_range().is_some());
    let alone = [workspace[1].clone()];
    let library = SignalLibrary::new(&alone);
    assert_eq!(library.signals().len(), 1);
    assert!(library.signals()[0].uuid_range().is_none());
}

/// An objective that writes its UUID at the top level only (#4072):
/// `validate` indexes it under that identifier, and its definitions are
/// the library's, owned by it, claimed in the file's place in index order.
fn top_level_only(path: &str, uuid: &str, signals: &str) -> IndexedObject {
    index_object(
        path,
        &format!(
            "name: Top\nuuid: {uuid}\nmetadata:\n  schema: objective::1.1\nobjective:\n  signals:\n{signals}"
        ),
    )
    .expect("an objective with a top-level uuid is indexed")
}

#[test]
fn an_objective_with_only_a_top_level_uuid_owns_its_definitions() {
    let top_uuid = "00000000-0000-4000-8002-0000000000a1";
    let top = top_level_only("/w/a.yaml", top_uuid, &(def("alpha", A) + &def("bee", B)));
    assert_eq!(top.uuid, top_uuid);
    assert!(!top.uuid_claimed, "a top-level uuid is no claim");
    // A twin of A in a later file does not take it, and the library
    // names the top-level objective: the owner `validate` names.
    let twin = objective("/w/b.yaml", 2, "objective::1.1", "", &def("twin", A));
    let workspace = [twin, top];
    let library = SignalLibrary::new(&workspace);
    let owners: Vec<(&str, &str)> = library
        .signals()
        .iter()
        .map(|d| (&*d.uuid, d.owner.uuid.as_str()))
        .collect();
    assert_eq!(owners, [(A, top_uuid), (B, top_uuid)]);
    // A reference to it (a `detection_model`) finds it in any case, as
    // `validate`'s index does, though its UUID is no claim.
    let found = library.object(&top_uuid.to_uppercase()).unwrap();
    assert_eq!(found.path, "/w/a.yaml");
    assert!(library.resolve(top_uuid).is_none());
    // Its hover, definition and references work as for any owner.
    let def_a = library.signal(A).unwrap();
    assert_eq!(def_a.owner.path, "/w/a.yaml");
    assert!(def_a.uuid_range().is_some());
    let refs = library.refs(A, true);
    assert!(
        refs.iter()
            .any(|(o, r)| o.path == "/w/a.yaml" && r.field_path == "objective.signals.0.uuid")
    );
    assert!(refs.iter().any(|(o, _)| o.path == "/w/b.yaml"));
    let source = "name: c\nobjective:\n  signals:\n    - reuse: ";
    let cursor = yaml_cursor(source, source.len());
    assert!(signal_hover(&cursor, A, &workspace, (source, source.len())).is_some());
    // Completion offers its signals, labelled with its name.
    let labels = complete(
        "name: c\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000009\n  schema: objective::1.1\nobjective:\n  signals:\n    - reuse: ",
        "objective::1.1",
        &workspace,
    )
    .unwrap();
    assert_eq!(labels, ["Top::alpha", "Top::bee"]);
}

#[test]
fn a_top_level_uuid_claims_nothing_and_a_metadata_uuid_wins_over_it() {
    let top_uuid = "00000000-0000-4000-8002-0000000000a1";
    // The objective's own top-level UUID is no claim: a definition (its
    // own, here) and a threat may have it, and a signal is found.
    let top = top_level_only("/w/a.yaml", top_uuid, &def("self", top_uuid));
    let library_of = |workspace: &[IndexedObject]| {
        let library = SignalLibrary::new(workspace);
        (
            library.signal(top_uuid).map(|d| d.name.to_owned()),
            matches!(library.resolve(top_uuid), Some(Claim::Object(_))),
        )
    };
    assert_eq!(
        library_of(std::slice::from_ref(&top)),
        (Some("self".to_owned()), false)
    );
    let threat = plain("/w/t.yaml", "threat", top_uuid);
    assert_eq!(library_of(&[top, threat]), (None, true));
    // With both written, the objective is `metadata.uuid`'s, which it
    // claims, and owns its signals under.
    let both = index_object(
        "/w/b.yaml",
        &format!(
            "name: Both\nuuid: {top_uuid}\nmetadata:\n  uuid: {B}\n  schema: objective::1.1\nobjective:\n  signals:\n{}",
            def("bee", C)
        ),
    )
    .unwrap();
    assert_eq!((both.uuid.as_str(), both.uuid_claimed), (B, true));
    // Its identifier is the top-level `uuid`, which a reference finds it by (`validate`
    // indexes it under that, and `metadata.uuid` is no key).
    assert_eq!(both.identifier.as_deref(), Some(top_uuid));
    let workspace = [both];
    let library = SignalLibrary::new(&workspace);
    assert_eq!(library.signal(C).unwrap().owner.uuid, B);
    assert!(matches!(library.resolve(B), Some(Claim::Object(_))));
    assert_eq!(
        library.object(&top_uuid.to_uppercase()).unwrap().path,
        "/w/b.yaml"
    );
    assert!(
        library.object(B).is_none(),
        "`metadata.uuid` is claimed, not a key"
    );
    assert!(library.object_in("objective", B).is_none());
    assert!(crate::tide::definition(&workspace, top_uuid).is_some());
    assert!(crate::tide::definition(&workspace, B).is_none());
}

#[test]
fn a_signal_is_resolved_before_an_object_and_an_unnamed_identifier_is_no_key() {
    // A signal and an object (by a top-level `uuid`, which claims nothing) with one UUID: the
    // library's signal is what a reference names.
    let top = top_level_only("/w/a.yaml", A, &def("alpha", A));
    assert!(library_object_is_none(&top, A));
    // A top-level `uuid` that is written but names nothing (`true`) makes `validate` refuse
    // the file: no identifier, whatever `metadata.uuid` says.
    let refused = index_object(
        "/w/r.yaml",
        &format!("name: R\nuuid: true\nmetadata:\n  uuid: {B}\n  schema: threat::1.0\n"),
    )
    .unwrap();
    assert_eq!(refused.identifier, None);
    let workspace = [refused];
    let library = SignalLibrary::new(&workspace);
    assert!(library.object(B).is_none());
    assert!(matches!(library.resolve(B), Some(Claim::Object(_))));
}

fn library_object_is_none(top: &IndexedObject, uuid: &str) -> bool {
    let workspace = [top.clone()];
    let library = SignalLibrary::new(&workspace);
    library.signal(uuid).is_some() && library.object(uuid).is_none()
}

#[test]
fn a_number_is_a_definition_and_a_claim_as_validate_prints_it() {
    let numbers = "    - name: five\n      uuid: 5\n    - name: half\n      uuid: 1.5\n    - name: hex\n      uuid: 0x1F\n";
    let first = objective("/w/a.yaml", 1, "objective::1.1", "", numbers);
    // A later string `5` and a binding of the number.
    let later = objective(
        "/w/b.yaml",
        2,
        "objective::1.1",
        "",
        &format!("{}    - reuse: 5\n", def("again", "5")),
    );
    let workspace = [later, first];
    let library = SignalLibrary::new(&workspace);
    let seen: Vec<(&str, &str, &str)> = library
        .signals()
        .iter()
        .map(|d| (d.name, &*d.uuid, d.owner.path.as_str()))
        .collect();
    // The scalar's `Display`, which `validate` compares and prints.
    assert_eq!(
        seen,
        [
            ("five", "5", "/w/a.yaml"),
            ("half", "1.5", "/w/a.yaml"),
            ("hex", "31", "/w/a.yaml")
        ]
    );
    assert!(matches!(library.resolve("5"), Some(Claim::Signal(d)) if d.name == "five"));
    // The range of the number is placed where it is written.
    assert_eq!(
        library.signal("5").unwrap().uuid_range().unwrap().start,
        opentide_core::Position::new(7, 12)
    );
    // Its binding is a reference to it, and the twin, the declaration's.
    let places: Vec<(&str, &str)> = library
        .refs("5", false)
        .into_iter()
        .map(|(o, r)| (o.path.as_str(), r.field_path.as_str()))
        .collect();
    assert_eq!(
        places,
        [
            ("/w/b.yaml", "objective.signals.0.uuid"),
            ("/w/b.yaml", "objective.signals.1.reuse"),
        ]
    );
    // An object whose `metadata.uuid` is a number is indexed and claims it.
    let numbered = index_object(
        "/w/n.yaml",
        "name: n\nmetadata:\n  uuid: 7\n  schema: threat::1.0\n",
    )
    .unwrap();
    assert_eq!((numbered.uuid.as_str(), numbered.uuid_claimed), ("7", true));
}

#[test]
fn completion_leaves_out_a_bound_or_defined_number_and_the_owners_top_level_uuid() {
    let numbers = "    - name: five\n      uuid: 5\n    - name: six\n      uuid: 6\n";
    let owner = objective("/w/a.yaml", 1, "objective::1.1", "", numbers);
    let workspace = [owner];
    let head = "name: c\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000009\n  schema: objective::1.1\nobjective:\n  signals:\n";
    assert_eq!(
        complete(
            &format!("{head}    - reuse: "),
            "objective::1.1",
            &workspace
        )
        .unwrap(),
        ["O1::five", "O1::six"]
    );
    // Bound already, as a number.
    assert_eq!(
        complete(
            &format!("{head}    - reuse: 5\n    - reuse: "),
            "objective::1.1",
            &workspace
        )
        .unwrap(),
        ["O1::six"]
    );
    // The buffer's own definition of 6, and its owner's top-level uuid.
    assert_eq!(
        complete(
            &format!("{head}    - uuid: 6\n    - reuse: "),
            "objective::1.1",
            &workspace
        )
        .unwrap(),
        ["O1::five"]
    );
    let own = "name: c\nuuid: 00000000-0000-4000-8002-000000000001\nmetadata:\n  schema: objective::1.1\nobjective:\n  signals:\n    - reuse: ";
    assert!(
        complete(own, "objective::1.1", &workspace)
            .unwrap()
            .is_empty()
    );
}

#[test]
fn a_scope_keeps_the_files_validate_indexes_and_files_them_by_folder() {
    let nested = objective(
        "/w/objectives/archive/a.yaml",
        1,
        "objective::1.1",
        "",
        &def("old", A),
    );
    let top = objective(
        "/w/objectives/z.yaml",
        2,
        "objective::1.1",
        "",
        &def("new", A),
    );
    let debug = objective(
        "/w/objectives/b.debug.yaml",
        3,
        "objective::1.1",
        "",
        &def("scratch", B),
    );
    let supplied = objective(
        "opentide-object:x",
        4,
        "objective::1.1",
        "",
        &def("by_uuid", B),
    );
    // A threat in the objectives folder is an objective there.
    let misfiled = index_object(
        "/w/objectives/m.yaml",
        &format!(
            "name: M\nmetadata:\n  uuid: 00000000-0000-4000-8001-000000000009\n  schema: threat::1.0\nobjective:\n  signals:\n{}",
            def("misfiled", C)
        ),
    )
    .unwrap();
    let workspace = [nested, top, debug, supplied, misfiled];
    let scope = SignalScope::new([
        ("objective".to_owned(), PathBuf::from("/w/objectives")),
        ("rule".to_owned(), PathBuf::from("/w/rules")),
    ]);
    let library = SignalLibrary::scoped(&workspace, Some(&scope));
    let found: Vec<(&str, &str)> = library
        .signals()
        .iter()
        .map(|d| (d.name, d.owner.path.as_str()))
        .collect();
    assert_eq!(
        found,
        [
            ("misfiled", "/w/objectives/m.yaml"),
            ("new", "/w/objectives/z.yaml")
        ]
    );
    // The unscoped library takes the nested file, which sorts first.
    let all = SignalLibrary::new(&workspace);
    assert_eq!(all.signal(A).unwrap().name, "old");
    // Completion offers the scoped library's signals.
    let source = "name: T\nmetadata:\n  uuid: 00000000-0000-4000-8002-0000000000ff\n  schema: objective::1.1\nobjective:\n  signals:\n    - reuse: ";
    let cursor = yaml_cursor(source, source.len());
    let items = reuse_completions(
        source,
        source.len(),
        "objective::1.1",
        &cursor,
        &workspace,
        Some(&scope),
    )
    .unwrap();
    let labels: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
    assert_eq!(labels, ["M::misfiled", "O2::new"]);
}

#[test]
fn an_empty_string_or_sequence_at_the_top_is_not_written_so_metadata_uuid_is_the_identifier() {
    for empty in ["''", "\"\"", "[]"] {
        let object = index_object(
            "/w/o.yaml",
            &format!(
                "name: O\nuuid: {empty}\nmetadata:\n  uuid: {B}\n  schema: objective::1.1\nobjective:\n  signals:\n{}",
                def("bee", C)
            ),
        )
        .unwrap();
        assert_eq!(object.identifier.as_deref(), Some(B), "uuid: {empty}");
    }
    // A non-empty sequence is written but names nothing: no identifier.
    let object = index_object(
        "/w/o.yaml",
        &format!(
            "name: O\nuuid: [x]\nmetadata:\n  uuid: {B}\n  schema: objective::1.1\nobjective:\n  signals:\n{}",
            def("bee", C)
        ),
    )
    .unwrap();
    assert_eq!(object.identifier, None);
}

#[test]
fn a_line_break_in_a_name_is_a_space_in_the_markdown() {
    assert_eq!(escape("a\nb\r\nc"), "a b  c");
    assert_eq!(escape("x_y"), "x\\_y");
}

/// The declaration left out is the library's own entry, at its index: a
/// definition later in the list than the first is still the declaration.
#[test]
fn the_declaration_left_out_is_the_entry_at_the_definitions_index() {
    let owner = objective(
        "/w/a.yaml",
        1,
        "objective::1.1",
        "",
        &(def("bee", B) + &def("alpha", A)),
    );
    let workspace = [owner];
    let library = SignalLibrary::new(&workspace);
    assert_eq!(library.signal(A).map(|d| d.position), Some(1));
    assert!(library.refs(A, false).is_empty());
    let paths: Vec<&str> = library
        .refs(A, true)
        .into_iter()
        .map(|(_, r)| r.field_path.as_str())
        .collect();
    assert_eq!(paths, ["objective.signals.1.uuid"]);
    assert_eq!(
        SignalRefKind::position("objective.signals.12.uuid"),
        Some(12)
    );
    assert_eq!(SignalRefKind::position("objective.signals.x.uuid"), None);
}

/// A string's text is borrowed from the tree, as the doc says; a number is
/// its `Display`.
#[test]
fn a_strings_scalar_text_is_borrowed_and_a_numbers_is_written() {
    let document = opentide_core::node::load("a: text\nb: 0x1F\nc: 2026-01-02\n").unwrap();
    let root = document.root_node();
    let text = |key: &str| root.and_then(|r| r.get(key)).map(scalar_text);
    assert!(
        matches!(text("a"), Some(Cow::Borrowed("text"))),
        "{:?}",
        text("a")
    );
    assert!(
        matches!(text("b"), Some(Cow::Owned(ref n)) if n == "31"),
        "{:?}",
        text("b")
    );
    assert!(
        matches!(text("c"), Some(Cow::Borrowed("2026-01-02"))),
        "{:?}",
        text("c")
    );
}

/// A line-based cursor at `path`, on no key.
fn cursor_at(path: &[&str], in_list: bool) -> YamlCursor {
    YamlCursor {
        path: path.iter().map(|part| (*part).to_owned()).collect(),
        parent: String::new(),
        parent_path: String::new(),
        current_key: None,
        on_key: false,
        value: None,
        siblings: Vec::new(),
        in_list,
        item_scope: 0,
    }
}

/// The value of `- {reuse: ...` is read while it is typed: not one its
/// quote or the mapping's brace has closed.
#[test]
fn the_flow_reuse_value_is_the_one_being_typed() {
    let typed = |entry: &str| {
        let source = format!("name: O\nobjective:\n  signals:\n    - {entry}");
        let cursor = cursor_at(&["objective", "signals"], true);
        flow_reuse_typed(&source, source.len(), &cursor)
    };
    assert_eq!(typed("{reuse: bee").as_deref(), Some("bee"));
    assert_eq!(typed("{reuse: \"bee").as_deref(), Some("bee"));
    assert_eq!(typed("{name: x, reuse: ").as_deref(), Some(""));
    for closed in [
        "{reuse: \"bee\"",
        "{reuse: 'bee'",
        "{reuse: bee}",
        "{reuse: [bee",
    ] {
        assert_eq!(typed(closed), None, "{closed}");
    }
}

/// The value is a signal entry's: the cursor is in a list, and the list is
/// `objective.signals`.
#[test]
fn a_flow_reuse_value_is_in_the_signals_list() {
    let source = "    - {reuse: bee";
    let typed = |path: &[&str], in_list: bool| {
        flow_reuse_typed(source, source.len(), &cursor_at(path, in_list))
    };
    assert_eq!(
        typed(&["objective", "signals"], true).as_deref(),
        Some("bee")
    );
    assert_eq!(typed(&["objective", "signals"], false), None);
    assert_eq!(typed(&["objective", "threats"], true), None);
    assert_eq!(typed(&["objective"], false), None);
}
