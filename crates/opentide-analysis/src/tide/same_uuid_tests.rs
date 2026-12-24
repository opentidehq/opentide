use super::{definition, find_refs, index_object};
use opentide_core::ids::same_case as same_uuid;

const A: &str = "0000abcd-0000-4000-8001-00000000000a";

/// An objective that lists the threat `threats` names and a rule that names `model`, each
/// reference as written, and the threat itself.
fn workspace(threats: &str, model: &str) -> Vec<super::IndexedObject> {
    [
        (
            "/w/t.yaml",
            format!("name: T\nmetadata:\n  uuid: {A}\n  schema: threat::1.0\n"),
        ),
        (
            "/w/o.yaml",
            format!(
                "name: O\nmetadata:\n  uuid: 0000abcd-0000-4000-8002-00000000000b\n  schema: objective::1.0\nobjective:\n  threats: [{threats}]\n"
            ),
        ),
        (
            "/w/r.yaml",
            format!(
                "name: R\nmetadata:\n  uuid: 0000abcd-0000-4000-8003-00000000000c\n  schema: rule::1.0\ndetection_model: {model}\n"
            ),
        ),
    ]
    .iter()
    .map(|(path, text)| index_object(path, text).unwrap())
    .collect()
}

/// RFC 0011: every UUID comparison ignores case, so the editor's definition, references and
/// the object that names it agree with `validate` (#4071).
#[test]
fn a_reference_in_another_case_is_found_by_definition_and_references() {
    assert!(same_uuid(A, &A.to_uppercase()));
    assert!(!same_uuid(A, "0000abce-0000-4000-8001-00000000000a"));
    let workspace = workspace(&A.to_uppercase(), "0000ABCD-0000-4000-8002-00000000000B");
    // The upper-case reference finds its object, and the threat is named by the objective.
    assert_eq!(
        definition(&workspace, &A.to_uppercase()).unwrap().path,
        "/w/t.yaml"
    );
    let named: Vec<&str> = find_refs(&workspace, A)
        .iter()
        .map(|o| o.path.as_str())
        .collect();
    assert_eq!(named, ["/w/o.yaml"]);
    // And a lower-case lookup of the objective finds the rule that names it in capitals.
    let named: Vec<&str> = find_refs(&workspace, "0000abcd-0000-4000-8002-00000000000b")
        .iter()
        .map(|o| o.path.as_str())
        .collect();
    assert_eq!(named, ["/w/r.yaml"]);
}

/// RFC 0011: a reference is never trimmed, so a quoted value with blanks around a UUID names
/// nothing: not for the definition, not for the references of the object, not for the hover.
#[test]
fn a_padded_reference_names_nothing() {
    let padded = format!("' {A} '");
    let workspace = workspace(&padded, "' 0000abcd-0000-4000-8002-00000000000b '");
    assert!(definition(&workspace, &format!(" {A} ")).is_none());
    assert!(definition(&workspace, &format!("{A}\t")).is_none());
    assert!(definition(&workspace, A).is_some());
    // The objective that lists ` A ` does not name the threat `A`, and the rule does not name
    // its objective.
    assert!(find_refs(&workspace, A).is_empty());
    assert!(find_refs(&workspace, "0000abcd-0000-4000-8002-00000000000b").is_empty());
    // The hover on the UUID inside the padded value shows no object, and the same value
    // without its blanks does.
    let hover = |model: &str| {
        let source = format!("name: R\ndetection_model: {model}\n");
        let at = source
            .to_ascii_lowercase()
            .find("0000abcd-0000-4000-8002")
            .unwrap()
            + 4;
        crate::tide::hover_tide(&source, at, &workspace).unwrap_or_default()
    };
    assert!(hover("0000abcd-0000-4000-8002-00000000000b").starts_with("**O**"));
    assert!(hover("0000ABCD-0000-4000-8002-00000000000B").starts_with("**O**"));
    let md = hover("' 0000abcd-0000-4000-8002-00000000000b '");
    assert!(md.starts_with("**Detection Model**"), "{md}");
    assert!(hover("\"0000abcd-0000-4000-8002-00000000000b \"").starts_with("**Detection Model**"));
    // A double-quoted value spells its blanks with escapes: the source holds no blank, the
    // value parsed does, and the hover goes by the value.
    for model in [
        "\"\\t0000abcd-0000-4000-8002-00000000000b\"",
        "\"0000abcd-0000-4000-8002-00000000000b\\n\"",
        "\"\\x200000abcd-0000-4000-8002-00000000000b\"",
        "\"0000abcd-0000-4000-8002-00000000000b\\u0020\"",
    ] {
        let md = hover(model);
        assert!(md.starts_with("**Detection Model**"), "{model}: {md}");
    }
    // An escape that spells a letter of the UUID leaves it whole.
    let md = hover("\"\\x30000abcd-0000-4000-8002-00000000000b\"");
    assert!(md.starts_with("**O**"), "{md}");
}

/// A UUID inside a reference is whole or not by what the reference parses to: an escaped
/// blank is a blank, another spelling of the same text in the file is not the reference,
/// and a byte-order mark or a wide character before the value moves no offset.
#[test]
fn an_escaped_or_repeated_reference_is_judged_by_its_own_value() {
    let uuid = "0000abcd-0000-4000-8002-00000000000b";
    let at_last = |source: &str| source.rfind(uuid).unwrap() + 4;
    for model in [
        format!("\"\\t{uuid}\""),
        format!("\"{uuid}\\n\""),
        format!("\"\\x20{uuid}\""),
        format!("\"{uuid}\\u0020\""),
        format!("'\u{a0}{uuid}'"),
        format!("\" {uuid}\""),
    ] {
        for head in ["", "\u{feff}", "\u{feff}# \u{1f600} \u{e9}\n"] {
            let source = format!("{head}name: R\ndetection_model: {model}\n");
            let whole = crate::tide::is_whole_reference(&source, at_last(&source), uuid);
            // A no-break space is no blank to the loader: the value is a name of its own.
            assert!(!whole, "{head:?} {model}");
        }
    }
    // The value is the UUID though the text spells it with an escape.
    let spelled = format!(
        "name: R\ndetection_model: \"{}\"\n",
        uuid.replacen('0', "\\x30", 1)
    );
    let at = spelled.find("000abcd").unwrap() + 3;
    assert!(crate::tide::is_whole_reference(&spelled, at, uuid));
    // The same text in a description is not the reference's: the description's UUID is
    // nobody's, and the reference's own is padded.
    let source = format!("name: R\ndescription: |\n  \t{uuid}\ndetection_model: \"\\t{uuid}\"\n");
    let described = source.find(uuid).unwrap() + 4;
    assert!(crate::tide::is_whole_reference(&source, described, uuid));
    assert!(!crate::tide::is_whole_reference(
        &source,
        at_last(&source),
        uuid
    ));
    // Whole ones stay whole behind the same prefixes.
    for model in [uuid.to_owned(), format!("\"{uuid}\""), format!("'{uuid}'")] {
        for head in ["", "\u{feff}", "\u{feff}# \u{1f600} \u{e9}\n"] {
            let source = format!("{head}name: R\ndetection_model: {model}\n");
            assert!(
                crate::tide::is_whole_reference(&source, at_last(&source), uuid),
                "{head:?} {model}"
            );
        }
    }
}

/// Document links and inlay hints follow the same rule: a UUID inside a reference that is
/// more than the UUID links to nothing and shows no hint, however the blanks are written;
/// the same UUID in a description does, and so does the reference without its blanks.
#[test]
fn links_and_hints_skip_a_padded_reference() {
    let uuid = "0000abcd-0000-4000-8002-00000000000b";
    let workspace = workspace(A, uuid);
    let rule = |model: &str| {
        format!(
            "name: R\nmetadata:\n  uuid: 0000abcd-0000-4000-8003-00000000000c\n  schema: rule::1.0\ndescription: see {uuid}\ndetection_model: {model}\n"
        )
    };
    let held = |model: &str| {
        let source = rule(model);
        let named = |at: usize| (at, at + uuid.len());
        let links = super::document_links(&source, &workspace);
        let hints = super::inlay_hints(&source, &workspace);
        let described = source.find(uuid).unwrap();
        // The description's UUID names the objective in both, whatever the field holds.
        assert!(
            links
                .iter()
                .any(|l| (l.span.start, l.span.end) == named(described))
        );
        assert!(hints.iter().any(|h| h.path == "/w/o.yaml"));
        let field = source.rfind(uuid).unwrap();
        let linked = links
            .iter()
            .any(|l| (l.span.start, l.span.end) == named(field));
        let end = opentide_core::offset_to_position(&source, field + uuid.len());
        let hinted = hints.iter().any(|h| h.position == end);
        assert_eq!(linked, hinted, "{model}");
        linked
    };
    assert!(held(uuid));
    assert!(held(&uuid.to_uppercase()));
    assert!(held(&format!("'{uuid}'")));
    for model in [
        format!("' {uuid}'"),
        format!("\"{uuid} \""),
        format!("\"\\t{uuid}\""),
        format!("\"{uuid}\\n\""),
        format!("\"\\x20{uuid}\""),
    ] {
        assert!(!held(&model), "{model}");
    }
}

#[test]
fn a_uuid_is_a_whole_reference_or_no_reference_at_all() {
    let uuid = "0000abcd-0000-4000-8002-00000000000b";
    let whole = |model: &str| {
        let source = format!("name: R\ndetection_model: {model}\n");
        let at = source.to_ascii_lowercase().find(uuid).unwrap() + 4;
        crate::tide::is_whole_reference(&source, at, uuid)
    };
    assert!(whole(uuid));
    assert!(whole(&uuid.to_uppercase()));
    assert!(whole(&format!("'{uuid}'")));
    assert!(!whole(&format!("' {uuid} '")));
    assert!(!whole(&format!("\"{uuid} \"")));
    // A UUID in a field that is no reference is nobody's: it is not refused.
    let source = format!("name: R\ndescription: see {uuid}\n");
    assert!(crate::tide::is_whole_reference(
        &source,
        source.find(uuid).unwrap() + 4,
        uuid
    ));
    // Nor is one in a buffer that does not parse.
    let broken = format!("name: [\ndetection_model: ' {uuid} '\n");
    assert!(crate::tide::is_whole_reference(
        &broken,
        broken.find(uuid).unwrap() + 4,
        uuid
    ));
}

/// One ASCII fold, with `validate`: `x-\u{c9}` and `x-\u{e9}` are two UUIDs, and a capital
/// ASCII letter is the small one.
#[test]
fn only_ascii_letters_compare_without_regard_to_case() {
    assert!(same_uuid("ABC", "abc"));
    assert!(same_uuid("x-\u{c9}", "X-\u{c9}"));
    assert!(!same_uuid("x-\u{c9}", "x-\u{e9}"));
    let one = index_object(
        "/w/a.yaml",
        "name: A\nmetadata:\n  uuid: x-\u{c9}\n  schema: threat::1.0\n",
    )
    .unwrap();
    let workspace = [one];
    assert!(definition(&workspace, "X-\u{c9}").is_some());
    assert!(definition(&workspace, "x-\u{e9}").is_none());
    assert!(crate::tide::uuid_span("uuid: x-\u{c9}", "X-\u{c9}").is_some());
    assert!(crate::tide::uuid_span("uuid: x-\u{c9}", "x-\u{e9}").is_none());
}

/// A file that writes a top-level `uuid` and a `metadata.uuid` is the object of the top-level
/// one to a reference (`validate` indexes it under that): the editor's definition, links and
/// inlay hints agree, and `metadata.uuid` names no object.
#[test]
fn a_reference_finds_the_identifier_not_the_metadata_uuid() {
    const TOP: &str = "0000abcd-0000-4000-8001-0000000000a1";
    let both = index_object(
        "/w/t.yaml",
        &format!("name: T\nuuid: {TOP}\nmetadata:\n  uuid: {A}\n  schema: threat::1.0\n"),
    )
    .unwrap();
    let rule = |model: &str| {
        format!(
            "name: R\nmetadata:\n  uuid: 0000abcd-0000-4000-8003-00000000000c\n  schema: rule::1.0\ndetection_model: {model}\n"
        )
    };
    let workspace = [both];
    assert_eq!(workspace[0].uuid, A);
    assert_eq!(workspace[0].identifier.as_deref(), Some(TOP));
    assert_eq!(
        definition(&workspace, &TOP.to_uppercase()).unwrap().path,
        "/w/t.yaml"
    );
    assert!(definition(&workspace, A).is_none());
    let links = |model: &str| super::document_links(&rule(model), &workspace);
    assert_eq!(links(&TOP.to_uppercase()).len(), 1);
    assert!(links(A).is_empty());
    let hints = |model: &str| super::inlay_hints(&rule(model), &workspace);
    assert_eq!(hints(TOP)[0].uuid, TOP);
    assert!(hints(A).is_empty());
    // Whoever names the identifier uses the object; the claimed UUID is named by none.
    assert!(find_refs(&workspace, TOP).is_empty());
}
