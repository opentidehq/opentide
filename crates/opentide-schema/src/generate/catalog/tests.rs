use serde_json::json;

use super::*;

#[test]
fn a_field_without_a_title_is_titled_from_its_name() {
    assert_eq!(default_title("mitre_attack"), "Mitre Attack");
    assert_eq!(default_title("tlp"), "Tlp");
    assert_eq!(default_title("detection_model"), "Detection Model");
    assert_eq!(default_title("cve"), "Cve");
}

#[test]
fn an_enum_doc_is_the_text_after_its_last_rule_on_one_line_and_capped() {
    assert_eq!(
        short_doc("\n### A\n\n---\n\nfirst  line\nsecond\n"),
        "first line second"
    );
    assert_eq!(short_doc("plain"), "plain");
    let long = "word ".repeat(40);
    let capped = cap_doc(long.trim());
    assert_eq!(capped.chars().count(), DOC_CAP);
    assert!(
        capped.ends_with("word…") || capped.ends_with('…'),
        "{capped}"
    );
    assert!(!capped.contains(" …"), "{capped}");
    assert_eq!(cap_doc("short"), "short");
}

#[test]
fn an_enum_doc_joins_only_the_words_the_cap_keeps_and_says_the_same() {
    let whole = |markdown: &str| {
        let text = markdown.trim();
        let text = text.rsplit("---").next().unwrap_or(text).trim();
        cap_doc(&text.split_whitespace().collect::<Vec<_>>().join(" "))
    };
    let mut cases: Vec<String> = vec![
        String::new(),
        "x".repeat(DOC_CAP),
        "x".repeat(DOC_CAP + 1),
        format!("{} y", "x".repeat(DOC_CAP - 2)),
        format!("{} y", "x".repeat(DOC_CAP - 1)),
        format!("{} yy", "x".repeat(DOC_CAP - 2)),
        format!("{}\n\n  tail", "é ".repeat(DOC_CAP)),
        format!("### A\n---\n{}", "word\t ".repeat(100)),
    ];
    for width in 1..12 {
        cases.push(format!("{} ", "w".repeat(width)).repeat(2 * DOC_CAP / width));
    }
    for case in &cases {
        assert_eq!(short_doc(case), whole(case), "{case:?}");
    }
}

#[test]
fn enum_values_are_written_as_yaml_and_empty_ones_dropped() {
    let (values, docs) = clean_enum(
        &[json!(true), json!(null), json!(""), json!(3), json!("x")],
        &[
            json!("a"),
            json!("b"),
            json!("c"),
            json!("d"),
            json!("--- e"),
        ],
    );
    assert_eq!(values, ["true", "3", "x"]);
    assert_eq!(docs, ["a", "d", "e"]);
}

#[test]
fn a_reference_field_offers_no_snapshot_of_uuids() {
    let root = json!({"properties": {}});
    let spec = json!({"type": "array", "items": {"type": "string", "enum": ["a", "b"]}});
    let row = field_row(
        &root,
        "objective::1.0",
        "objective.threats",
        "threats",
        &spec,
        false,
        &Facts::default(),
    );
    assert_eq!(row.node["ref"], Json::from("threat"));
    assert_eq!(row.node["enum"], Json::Array(Vec::new()));
    assert_eq!(row.node["array"], Json::Bool(true));
}

#[test]
fn the_documents_are_written_with_two_spaces_and_utf8() {
    let document = deprecations_catalog("1.2.3");
    assert_eq!(
        dump(&document),
        "{\n  \"opentide\": \"1.2.3\",\n  \"generator\": \"opentide.generation.lsp_catalog\",\n  \"fields\": []\n}\n"
    );
    let text = dump(&Json::from("é…"));
    assert_eq!(text, "\"é…\"\n");
}

#[test]
fn a_nullable_enum_pairs_its_docs_with_the_other_values() {
    let (values, docs) = clean_enum(
        &[json!("a"), json!("b"), json!(null)],
        &[json!("x"), json!("y")],
    );
    assert_eq!(values, ["a", "b"]);
    assert_eq!(docs, ["x", "y"]);
    let (_, docs) = clean_enum(&[json!("a"), json!("b")], &[json!("x")]);
    assert_eq!(docs, ["", ""]);
}

#[test]
fn a_union_of_unions_is_flattened() {
    let root = json!({"$defs": {
        "Choice": {"anyOf": [{"type": "integer"}, {"$ref": "#/$defs/Risk"}]},
        "Risk": {"type": "object", "properties": {"score": {"type": "integer"}}, "additionalProperties": false},
    }});
    let spec = json!({"anyOf": [{"$ref": "#/$defs/Choice"}, {"type": "null"}]});
    let view = Spec::of(&root, &spec);
    let found = alternatives(&root, &view);
    assert_eq!(found.len(), 2);
    assert_eq!(type_name(&root, &view, false), "object");
    let target = object_of(&root, &spec).unwrap();
    assert!(closed(target));
}

/// `deprecations.json`: one `rule` row per platform property extra whose
/// `tide.meta.deprecation` is a message (a non-empty string), at
/// `configurations.{platform}.{name}`, with that message, sorted by path; an
/// empty message, a value that is not a string (`false`, `0`, `2`, `[]`)
/// and platforms without property extras give none.
#[test]
fn deprecations_are_the_platform_extras_with_a_message_sorted_by_path() {
    let rows = deprecation_rows([
        (
            "sentinel",
            json!({"property_extras": {
                "zeta": {"tide.meta.deprecation": "Use `query` instead."},
                "alpha": {"tide.meta.deprecation": ""},
                "beta": {"tide.meta.deprecation": false},
                "delta": {"tide.meta.deprecation": null},
                "eta": {"tide.meta.deprecation": 0},
                "iota": {"tide.meta.deprecation": []},
                "kappa": {"tide.template.hide": true},
                "gamma": {"tide.meta.deprecation": 2},
            }}),
        ),
        ("splunk", json!({"other": {}})),
        (
            "elastic",
            json!({"property_extras": {"query": {"tide.meta.deprecation": "Gone in 2.0"}}}),
        ),
    ]);
    assert_eq!(
        Json::Array(rows),
        Json::Array(
            [
                ("configurations.elastic.query", "Gone in 2.0"),
                ("configurations.sentinel.zeta", "Use `query` instead."),
            ]
            .into_iter()
            .map(|(path, message)| Json::Object(Object::from([
                ("schema".to_owned(), Json::from("rule")),
                ("path".to_owned(), Json::from(path)),
                ("message".to_owned(), Json::from(message)),
            ])))
            .collect()
        )
    );
}

fn row_of(root: &Value, path: &str, spec: &Value, facts: &Facts) -> Row {
    let name = path.rsplit('.').next().unwrap();
    field_row(root, "rule::1.0", path, name, spec, false, facts)
}

/// A model default outside the field's enum is not offered; one inside it
/// is, and so is any default of a field without an enum.
#[test]
fn a_default_outside_the_enum_is_dropped() {
    let root = json!({});
    let spec = json!({"type": "string", "enum": ["red", "green"]});
    let facts = |default: &str| Facts {
        defaults: [("meta.tlp".to_owned(), default.to_owned())].into(),
        ..Facts::default()
    };
    let outside = row_of(&root, "meta.tlp", &spec, &facts("amber"));
    assert!(!outside.node.contains_key("default"), "{:?}", outside.node);
    let inside = row_of(&root, "meta.tlp", &spec, &facts("green"));
    assert_eq!(inside.node["default"], Json::from("green"));
    let free = row_of(
        &root,
        "meta.tlp",
        &json!({"type": "string"}),
        &facts("amber"),
    );
    assert_eq!(free.node["default"], Json::from("amber"));
}

/// `minItems` is read from the field, else from the first alternative that
/// has one; none is written when neither has it.
#[test]
fn min_items_falls_back_to_an_alternative() {
    let root = json!({});
    let facts = Facts::default();
    let direct = json!({"type": "array", "minItems": 2, "items": {"type": "string"}});
    assert_eq!(
        row_of(&root, "a.b", &direct, &facts).node["min_items"],
        Json::Int(2)
    );
    let nullable = json!({"anyOf": [
        {"type": "null"},
        {"type": "array", "minItems": 1, "items": {"type": "string"}},
    ]});
    assert_eq!(
        row_of(&root, "a.b", &nullable, &facts).node["min_items"],
        Json::Int(1)
    );
    let none = json!({"anyOf": [{"type": "array", "items": {"type": "string"}}, {"type": "null"}]});
    assert!(
        !row_of(&root, "a.b", &none, &facts)
            .node
            .contains_key("min_items")
    );
}

/// An enum of the empty string alone offers no value, and neither does an
/// empty constant; a non-empty constant is the one value.
#[test]
fn an_empty_enum_or_constant_offers_no_value() {
    let root = json!({});
    let facts = Facts::default();
    let empty = row_of(
        &root,
        "a.b",
        &json!({"type": "string", "enum": [""]}),
        &facts,
    );
    assert_eq!(empty.node["enum"], Json::Array(Vec::new()));
    assert_eq!(empty.node["enum_docs"], Json::Array(Vec::new()));
    let blank = row_of(
        &root,
        "a.b",
        &json!({"type": "string", "const": ""}),
        &facts,
    );
    assert_eq!(blank.node["enum"], Json::Array(Vec::new()));
    let constant = row_of(
        &root,
        "a.b",
        &json!({"type": "string", "const": "x"}),
        &facts,
    );
    assert_eq!(constant.node["enum"], Json::Array(vec![Json::from("x")]));
    assert_eq!(constant.node["const"], Json::from("x"));
}

/// An `enum` beside other types applies only where the value can be one of
/// those strings: never to an integer, number, boolean or object field, nor
/// to a union with an array of objects.
#[test]
fn a_scalar_enum_applies_only_to_strings() {
    let root = json!({});
    let values = |spec: Value| enum_of(&root, &Spec::of(&root, &spec)).0;
    assert_eq!(
        values(json!({"type": "string", "enum": ["a", "b"]})),
        ["a", "b"]
    );
    assert_eq!(values(json!({"enum": ["a"]})), ["a"]);
    for kind in ["integer", "number", "boolean", "object"] {
        assert!(
            values(json!({"type": [kind, "null"], "enum": ["1", "2"]})).is_empty(),
            "{kind}"
        );
        assert!(!scalar_enum_applies(
            &root,
            &Spec::of(&root, &json!({"type": kind, "enum": ["1"]}))
        ));
    }
    // A union of a string and an array of strings: the enum applies.
    let strings = json!({"enum": ["a"], "anyOf": [
        {"type": "string"}, {"type": "array", "items": {"type": "string"}},
    ]});
    assert!(scalar_enum_applies(&root, &Spec::of(&root, &strings)));
    // A union with an array of objects: it does not, whatever else it holds.
    for items in [
        json!({"type": "object"}),
        json!({"properties": {"x": {}}}),
        json!({"additionalProperties": true}),
    ] {
        let objects = json!({"enum": ["a"], "anyOf": [
            {"type": "string"}, {"type": "array", "items": items},
        ]});
        assert!(
            !scalar_enum_applies(&root, &Spec::of(&root, &objects)),
            "{objects}"
        );
        assert!(values(objects).is_empty());
    }
    // A union with no string in it: it does not.
    let numbers = json!({"enum": ["a"], "anyOf": [{"type": "integer"}, {"type": "null"}]});
    assert!(!scalar_enum_applies(&root, &Spec::of(&root, &numbers)));
}

/// `recommended_fields` names the fields the bundled catalog marks
/// `recommended`, schema by schema: what the engine reported as
/// `recommended_field_missing`, and what `opentide lint` reports now.
#[test]
fn recommended_fields_are_the_catalogs() {
    let text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../data/catalogs/tide/generated/fields.json"
    ));
    let catalog: Value = serde_json::from_str(text).unwrap();
    let schemas = catalog["schemas"].as_object().unwrap();
    assert!(!schemas.is_empty());
    for identifier in schemas.keys() {
        let mut expected: Vec<String> = catalog["fields"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|row| row["schema"] == identifier.as_str() && row["recommended"] == true)
            .map(|row| row["path"].as_str().unwrap().to_owned())
            .collect();
        expected.sort();
        assert_eq!(recommended_fields(identifier), expected, "{identifier}");
    }
    assert_eq!(
        recommended_fields("rule::1.1"),
        ["configurations", "response"]
    );
    assert!(recommended_fields("threat::1.0").is_empty());
    assert!(recommended_fields("nope::1.0").is_empty());
}

/// A field's keywords are its own, then its definition's, never the `$ref`
/// itself: what merging the two into one map gave.
#[test]
fn a_field_reads_its_own_keywords_then_its_definitions() {
    let root = json!({"$defs": {
        "Status": {"type": "string", "description": "the definition's", "enum": ["a", "b"]},
        "Alias": {"$ref": "#/$defs/Status", "title": "alias"},
    }});
    let own = json!({"$ref": "#/$defs/Status", "description": "the field's"});
    let view = Spec::of(&root, &own);
    assert_eq!(view.get("description"), Some(&json!("the field's")));
    assert_eq!(view.get("type"), Some(&json!("string")));
    assert_eq!(view.get("enum"), Some(&json!(["a", "b"])));
    assert_eq!(view.get("$ref"), None);
    assert!(!view.contains_key("$ref"));
    // A chain of definitions is followed to its end, as `deref` does; the
    // links' own keywords are not read.
    let chained = json!({"$ref": "#/$defs/Alias"});
    let view = Spec::of(&root, &chained);
    assert_eq!(view.get("type"), Some(&json!("string")));
    assert_eq!(view.get("title"), None);
    // A definition that is not there leaves the field's own keywords.
    let missing = json!({"$ref": "#/$defs/Nothing", "type": "integer"});
    let view = Spec::of(&root, &missing);
    assert_eq!(view.get("type"), Some(&json!("integer")));
    assert_eq!(view.get("$ref"), None);
    // A field with no `$ref` is read as it is, and a node that is not an
    // object has no keywords.
    let plain = json!({"type": "boolean"});
    assert_eq!(Spec::of(&root, &plain).get("type"), Some(&json!("boolean")));
    assert_eq!(Spec::of(&root, &json!(true)).get("type"), None);
}

/// An enum of more values than [`ENUM_DOC_MAX`] keeps every value and none of
/// their docs (a row writes none for it); one of that many keeps both.
#[test]
fn a_long_enum_keeps_its_values_and_no_docs() {
    let enum_of_size = |size: usize| -> (Vec<Value>, Vec<Value>) {
        (
            (0..size).map(|i| json!(format!("v{i}"))).collect(),
            (0..size).map(|i| json!(format!("doc --- {i}"))).collect(),
        )
    };
    let (values, docs) = enum_of_size(ENUM_DOC_MAX);
    let (cleaned, short) = clean_enum(&values, &docs);
    assert_eq!(cleaned.len(), ENUM_DOC_MAX);
    assert_eq!(short.len(), ENUM_DOC_MAX);
    assert_eq!(short[3], "3");
    let (values, docs) = enum_of_size(ENUM_DOC_MAX + 1);
    let (cleaned, short) = clean_enum(&values, &docs);
    assert_eq!(cleaned.len(), ENUM_DOC_MAX + 1);
    assert!(short.is_empty());
    // A null value does not count: the cut is on the values a row offers.
    let (mut values, docs) = enum_of_size(ENUM_DOC_MAX);
    values.push(Value::Null);
    let (cleaned, short) = clean_enum(&values, &docs);
    assert_eq!((cleaned.len(), short.len()), (ENUM_DOC_MAX, ENUM_DOC_MAX));
}

/// A field that names a vocabulary records it, and offers each value once:
/// the search hints a model vocabulary adds to the schema's `enum` for
/// editors that know only the schema (`T1 #Name`) are not values.
#[test]
fn a_vocabulary_field_names_its_vocabulary_and_offers_no_search_hint() {
    let root = json!({});
    let facts = Facts::default();
    let spec = json!({
        "type": "array",
        "tide.vocab": "att&ck::1.2",
        "items": {
            "enum": ["T1", "T1.001", "T1 #One", "T1.001 #One: Sub", "C# #Not a hint"],
            "markdownEnumDescriptions": ["**1**", "**1.1**", "**1**", "**1.1**", "**C**"],
        },
    });
    let row = row_of(&root, "threat.mitre_attack", &spec, &facts);
    assert_eq!(
        row.node["enum"],
        Json::Array(
            ["T1", "T1.001", "C# #Not a hint"]
                .into_iter()
                .map(Json::from)
                .collect()
        )
    );
    assert_eq!(
        row.node["enum_docs"],
        Json::Array(vec![
            Json::from("**1**"),
            Json::from("**1.1**"),
            Json::from("**C**")
        ])
    );
    assert_eq!(
        row.node["vocab"],
        Json::Array(vec![Json::from("att&ck::1.2")])
    );
    assert_eq!(row.node["vocab_scoped"], Json::Bool(false));
    // `true` names the vocabulary after the field.
    let named =
        json!({"type": "string", "tide.vocab": true, "tide.vocab.scoped": true, "enum": ["a"]});
    let row = row_of(&root, "threat.surface", &named, &facts);
    assert_eq!(row.node["vocab"], Json::Array(vec![Json::from("surface")]));
    assert_eq!(row.node["vocab_scoped"], Json::Bool(true));
    // A field that names none keeps its values, hints or not, and says nothing.
    let plain = json!({"type": "string", "enum": ["T1", "T1 #One"]});
    let row = row_of(&root, "a.b", &plain, &facts);
    assert_eq!(
        row.node["enum"],
        Json::Array(vec![Json::from("T1"), Json::from("T1 #One")])
    );
    assert!(!row.node.contains_key("vocab"));
}

#[test]
fn closed_and_flags_read_only_their_own_true() {
    // #1614: `additionalProperties: false` closes an object, and a template
    // flag is set only by `true`.
    assert!(closed(&json!({"additionalProperties": false})));
    for open in [
        json!({}),
        json!({"additionalProperties": true}),
        json!({"additionalProperties": {"type": "string"}}),
    ] {
        assert!(!closed(&open), "{open}");
    }
    assert!(flag(&json!(true)));
    for unset in [json!(false), json!("true"), json!(1), Value::Null] {
        assert!(!flag(&unset), "{unset}");
    }
    let model = json!({"properties": {
        "shown": {"type": "string", "tide.template.hide": false, "tide.template.multiline": false},
        "hidden": {"type": "string", "tide.template.hide": true, "tide.template.multiline": true},
    }});
    let facts = Facts::of(&model);
    assert_eq!(
        facts.hidden,
        std::collections::HashSet::from(["hidden".to_owned()])
    );
    assert_eq!(
        facts.multiline,
        std::collections::HashSet::from(["hidden".to_owned()])
    );
}

#[test]
fn an_open_nested_object_is_not_marked_closed() {
    // #1614: only a nested object that forbids other keys is `closed`.
    let root = json!({"properties": {
        "open": {"type": "object", "properties": {"a": {"type": "string"}}},
        "shut": {
            "type": "object",
            "properties": {"b": {"type": "string"}},
            "additionalProperties": false,
        },
    }});
    let rows = flatten(&root, "rule::1.0", &Facts::default());
    let closed_of = |path: &str| {
        let row = rows.iter().find(|row| row.path == path).unwrap();
        row.node.get("closed").cloned()
    };
    assert_eq!(closed_of("open"), None);
    assert_eq!(closed_of("shut"), Some(Json::Bool(true)));
}

#[test]
fn a_single_model_is_one_reference_beside_null() {
    // #1614: two models, or an inline object, are no single model.
    let root = json!({"$defs": {
        "A": {"properties": {"a": {"type": "string"}}},
        "B": {"properties": {"b": {"type": "string"}}},
    }});
    let a = &root["$defs"]["A"];
    for (node, model) in [
        (json!({"$ref": "#/$defs/A"}), Some(a)),
        (
            json!({"anyOf": [{"$ref": "#/$defs/A"}, {"type": "null"}]}),
            Some(a),
        ),
        (
            json!({"anyOf": [{"$ref": "#/$defs/A"}, {"$ref": "#/$defs/B"}]}),
            None,
        ),
        (
            json!({"anyOf": [{"properties": {"c": {}}}, {"type": "null"}]}),
            None,
        ),
        (json!({"anyOf": [{"type": "null"}]}), None),
    ] {
        assert_eq!(single_model(&root, &node), model, "{node}");
    }
}

#[test]
fn a_recursive_model_is_walked_once_along_a_path() {
    // #1614: the definition a field names stops the walk the second time.
    let root = json!({
        "properties": {"child": {"$ref": "#/$defs/Node"}},
        "$defs": {"Node": {"properties": {
            "child": {"$ref": "#/$defs/Node", "tide.template.hide": true},
            "name": {"type": "string"},
        }}},
    });
    assert_eq!(
        definition_name(&root, &json!({"$ref": "#/$defs/Node"})).as_deref(),
        Some("Node")
    );
    assert_eq!(
        definition_name(
            &root,
            &json!({"anyOf": [{"type": "null"}, {"$ref": "#/$defs/Node"}]})
        )
        .as_deref(),
        Some("Node")
    );
    assert_eq!(definition_name(&root, &json!({"type": "string"})), None);
    let rows = flatten(&root, "rule::1.0", &Facts::default());
    let paths: Vec<&str> = rows.iter().map(|row| row.path.as_str()).collect();
    assert_eq!(paths, ["child", "child.child", "child.name"]);
    let facts = Facts::of(&root);
    assert_eq!(
        facts.hidden,
        std::collections::HashSet::from(["child.child".to_owned()])
    );
}

/// `levels` unions, one inside the other, around an object with properties.
fn object_under(levels: usize) -> Value {
    let mut node = json!({"properties": {"a": {"type": "string"}}});
    for _ in 0..levels {
        node = json!({"anyOf": [node]});
    }
    node
}

#[test]
fn an_object_is_found_through_eight_levels_of_unions_and_no_more() {
    // #1614: the search stops below depth 8. The field is at depth 0, so
    // the object under 8 unions is at depth 8.
    let root = json!({});
    assert!(object_of(&root, &object_under(8)).is_some());
    assert!(object_of(&root, &object_under(9)).is_none());
    assert!(object_of(&root, &json!(true)).is_none());
}

/// `levels` unions, one inside the other, around a string.
fn string_under(levels: usize) -> Value {
    let mut node = json!({"type": "string"});
    for _ in 0..levels {
        node = json!({"anyOf": [node]});
    }
    node
}

#[test]
fn unions_are_flattened_eight_levels_deep_and_no_more() {
    // #1614: a union nested deeper than that is kept as one alternative.
    // The field's own branches are at depth 0, so under 9 unions the string
    // is reached at depth 8, and under 10 the union there is kept.
    let root = json!({});
    for (levels, flattened) in [(9, true), (10, false)] {
        let node = string_under(levels);
        let found = alternatives(&root, &Spec::of(&root, &node));
        assert_eq!(found.len(), 1, "{levels}");
        assert_eq!(found[0].contains_key("anyOf"), !flattened, "{levels}");
        assert_eq!(types(&found[0]) == ["string"], flattened, "{levels}");
    }
}

#[test]
fn only_a_bare_union_is_flattened() {
    // #1614: a branch with a type, or without `anyOf`, is an alternative of
    // its own.
    let root = json!({});
    for branch in [
        json!({"const": "x"}),
        json!({"type": "string"}),
        json!({"type": "object", "anyOf": [{"type": "null"}]}),
        json!({"properties": {"a": {}}, "anyOf": [{"type": "null"}]}),
    ] {
        let node = json!({"anyOf": [branch.clone(), {"type": "null"}]});
        let found = alternatives(&root, &Spec::of(&root, &node));
        assert_eq!(found.len(), 1, "{branch}");
        assert_eq!(found[0].own, branch.as_object(), "{branch}");
        assert!(!is_union(&Spec::of(&root, &branch)), "{branch}");
    }
    assert!(is_union(&Spec::of(&root, &json!({"anyOf": []}))));
}

#[test]
fn an_enum_of_the_doc_limit_keeps_its_docs() {
    // #1614: forty values keep their docs in the row; more keep none.
    for (size, documented) in [(ENUM_DOC_MAX, true), (ENUM_DOC_MAX + 1, false)] {
        let spec = json!({
            "type": "string",
            "enum": (0..size).map(|i| format!("v{i}")).collect::<Vec<_>>(),
            "markdownEnumDescriptions":
                (0..size).map(|i| format!("doc {i}")).collect::<Vec<_>>(),
        });
        let row = row_of(&json!({}), "field", &spec, &Facts::default());
        let Some(Json::Array(docs)) = row.node.get("enum_docs") else {
            panic!("no docs");
        };
        assert_eq!(docs.len(), if documented { size } else { 0 }, "{size}");
        if documented {
            assert_eq!(docs[7], Json::from("doc 7"));
        }
    }
}

#[test]
fn an_alternative_holds_a_string_or_a_list_of_strings() {
    // #1614: a list of untyped or string items holds strings; a list of
    // objects, or another scalar, does not.
    let root = json!({});
    for (alt, holds) in [
        (json!({"type": "string"}), true),
        (json!({"type": ["string", "null"]}), true),
        (json!({"type": "integer"}), false),
        (json!({}), false),
        (json!({"type": "array"}), true),
        (json!({"type": "array", "items": {}}), true),
        (json!({"type": "array", "items": {"type": "string"}}), true),
        (
            json!({"type": "array", "items": {"type": "integer"}}),
            false,
        ),
        (
            json!({"type": "array", "items": {"properties": {"a": {}}}}),
            false,
        ),
        (
            json!({"type": "array", "items": {"type": "string", "properties": {"a": {}}}}),
            false,
        ),
    ] {
        assert_eq!(holds_string(&root, &Spec::of(&root, &alt)), holds, "{alt}");
    }
}

#[test]
fn a_field_is_an_array_or_an_object_when_an_alternative_is() {
    // #1614: an enum that applies to a string beside a list of strings
    // names an array; a branch with properties an object.
    let root = json!({});
    for (spec, kind) in [
        (
            json!({
                "enum": ["a", "b"],
                "anyOf": [{"type": "string"}, {"type": "array", "items": {"type": "string"}}],
            }),
            "array",
        ),
        (
            json!({"anyOf": [{"properties": {"a": {"type": "string"}}}, {"type": "null"}]}),
            "object",
        ),
        // A branch that declares its properties, none of them, names no
        // object to walk into, and is an object all the same.
        (
            json!({"anyOf": [{"properties": {}}, {"type": "null"}]}),
            "object",
        ),
        (
            json!({"anyOf": [{"type": "integer"}, {"type": "null"}]}),
            "integer",
        ),
        (json!({"format": "date"}), "string"),
        (json!({}), "any"),
    ] {
        let row = row_of(&root, "field", &spec, &Facts::default());
        assert_eq!(row.node.get("type"), Some(&Json::from(kind)), "{spec}");
    }
}
