use serde_json::json;

use super::*;

fn path(parts: &[&str]) -> FieldPath {
    parts.iter().map(|part| (*part).to_owned()).collect()
}

#[test]
fn a_scalar_is_plain_where_yaml_reads_it_back() {
    let text = |value: &str| scalar_text(&Scalar::Text(value.to_owned()));
    assert_eq!(text("Credential Dumping"), "Credential Dumping");
    assert_eq!(text("T1548"), "T1548");
    assert_eq!(text("yes"), "\"yes\"");
    assert_eq!(text("true"), "\"true\"");
    assert_eq!(text("12"), "\"12\"");
    assert_eq!(text("-x"), "\"-x\"");
    assert_eq!(text("a: b"), "\"a: b\"");
    assert_eq!(text("it's"), "\"it's\"");
    assert_eq!(text("trailing "), "\"trailing \"");
    assert_eq!(text("Baseline - Negligible"), "Baseline - Negligible");
    assert_eq!(scalar_text(&Scalar::Bool(false)), "false");
    assert_eq!(scalar_text(&Scalar::Int(1)), "1");
    assert_eq!(
        scalar_text(&Scalar::Date("2026-01-01".into())),
        "2026-01-01"
    );
}

#[test]
fn the_schema_id_is_the_templates() {
    assert_eq!(
        template_schema_id("name: \nmetadata:\n  schema: rule::1.1\n").as_deref(),
        Some("rule::1.1")
    );
    assert_eq!(template_schema_id("schema: x\n"), None);
}

#[test]
fn choices_follow_references_unions_and_items() {
    let schema = json!({
        "properties": {
            "metadata": {"$ref": "#/$defs/Meta"},
            "tags": {"anyOf": [{"type": "array", "items": {"enum": ["a", "b"]}}, {"type": "null"}]},
        },
        "$defs": {"Meta": {"properties": {"tlp": {"enum": ["clear", "amber", null]}}}},
    });
    assert_eq!(
        schema_choices(&schema, &path(&["metadata", "tlp"])),
        [json!("clear"), json!("amber"), json!(null)]
    );
    assert_eq!(
        schema_choices(&schema, &path(&["tags"])),
        [json!("a"), json!("b")]
    );
    assert!(schema_choices(&schema, &path(&["nothing"])).is_empty());
}

const TEMPLATE: &str = "name: \nlevel: \n\nmetadata:\n  uuid: \n  tlp: \n  #author: \n  organisation:\n    uuid: \n    name: \nbody:\n  description: |\n    ...\n  tags:\n    - \n  #extra: \n#block:\n  #first: \n  #second: \n";

fn model() -> Value {
    json!({
        "required": ["name", "level", "metadata", "body", "block"],
        "properties": {
            "name": {"type": "string"},
            "level": {"type": "string", "enum": ["low", "high"]},
            "metadata": {"$ref": "#/$defs/Meta"},
            "body": {"$ref": "#/$defs/Body"},
            "block": {"$ref": "#/$defs/Block"},
        },
        "$defs": {
            "Meta": {"required": ["uuid", "tlp"], "properties": {
                "uuid": {"type": "string"}, "tlp": {"type": "string"},
                "author": {"type": ["string", "null"]},
                "organisation": {"anyOf": [{"$ref": "#/$defs/Org"}, {"type": "null"}]},
            }},
            "Org": {"required": ["uuid", "name"], "properties": {"uuid": {"type": "string"}, "name": {"type": "string"}}},
            "Body": {"required": ["description", "tags"], "properties": {
                "description": {"type": "string"},
                "tags": {"type": "array", "items": {"type": "string"}},
                "extra": {"type": ["boolean", "null"]},
            }},
            "Block": {"properties": {"first": {"type": ["integer", "null"]}, "second": {"type": ["string", "null"]}}},
        },
    })
}

#[test]
fn required_keys_are_filled_and_stand_ins_marked() {
    let root = model();
    let model = Model::new(&root);
    let fields = collect_fields(&model, &root, &[], &[]);
    let values = HashMap::from([
        (path(&["name"]), Scalar::Text("A Name".into())),
        (path(&["metadata", "uuid"]), Scalar::Text("u-1".into())),
    ]);
    let schema = json!({"properties": {"body": {"properties": {"tags": {"items": {"enum": ["t1", "t2"]}}}}}});
    let filled = fill_template(
        TEMPLATE,
        &Fill {
            fields: &fields,
            values: &values,
            schema: &schema,
            model: &model,
            marked: &HashSet::new(),
            make_uuid: &|| "fresh".to_owned(),
        },
    );
    assert_eq!(
        filled.text,
        "name: A Name\nlevel: low  # opentide:placeholder\n\nmetadata:\n  uuid: u-1\n  tlp: amber\n  #author: \n  #organisation:\n    #uuid: \n    #name: \nbody:\n  description: |  # opentide:placeholder\n    ...\n  tags:\n    - t1  # opentide:placeholder\n  #extra: \nblock:\n  first: 1  # opentide:placeholder\n  #second: \n"
    );
    assert_eq!(
        filled.placeholders,
        ["level", "body.description", "body.tags", "block.first"]
    );
}

#[test]
fn multi_byte_text_in_the_template_and_the_answers_is_kept() {
    // #1946: lines are cut at the columns of their ASCII indent, `#` and
    // `- `, whatever text follows.
    let root = model();
    let model = Model::new(&root);
    let fields = collect_fields(&model, &root, &[], &[]);
    let values = HashMap::from([
        (path(&["name"]), Scalar::Text("Nom é😀".into())),
        (path(&["metadata", "uuid"]), Scalar::Text("u-1".into())),
        (
            path(&["body", "description"]),
            Scalar::Text("é😀 un\n😀 deux".into()),
        ),
    ]);
    let template = format!(
        "# é😀\n{}",
        TEMPLATE
            .replace("    ...\n", "    é😀…\n")
            .replace("  #author: \n", "  #author: é😀\n")
    );
    let filled = fill_template(
        &template,
        &Fill {
            fields: &fields,
            values: &values,
            schema: &json!({}),
            model: &model,
            marked: &HashSet::new(),
            make_uuid: &|| "fresh".to_owned(),
        },
    );
    assert_eq!(
        filled.text,
        "# é😀\nname: \"Nom é😀\"\nlevel: low  # opentide:placeholder\n\nmetadata:\n  uuid: u-1\n  tlp: amber\n  #author: é😀\n  #organisation:\n    #uuid: \n    #name: \nbody:\n  description: |\n    é😀 un\n    😀 deux\n  tags:\n    - ...  # opentide:placeholder\n  #extra: \nblock:\n  first: 1  # opentide:placeholder\n  #second: \n"
    );
}

#[test]
fn a_wanted_block_is_answered_and_a_list_answer_replaces_the_items() {
    let root = model();
    let model = Model::new(&root);
    let wanted = vec![
        path(&["metadata", "organisation"]),
        path(&["body", "extra"]),
    ];
    let fields = collect_fields(&model, &root, &wanted, &[]);
    let values = HashMap::from([
        (path(&["name"]), Scalar::Text("yes".into())),
        (
            path(&["metadata", "organisation", "uuid"]),
            Scalar::Text("o".into()),
        ),
        (
            path(&["metadata", "organisation", "name"]),
            Scalar::Text("Org".into()),
        ),
        (
            path(&["body", "tags"]),
            Scalar::List(vec![
                Scalar::Text("x".into()),
                Scalar::Text("y".into()),
                Scalar::Text("z".into()),
            ]),
        ),
    ]);
    let marked = HashSet::from([path(&["metadata", "organisation", "name"])]);
    let filled = fill_template(
        TEMPLATE,
        &Fill {
            fields: &fields,
            values: &values,
            schema: &json!({}),
            model: &model,
            marked: &marked,
            make_uuid: &|| "fresh".to_owned(),
        },
    );
    let text = &filled.text;
    assert!(text.starts_with("name: \"yes\"\n"), "{text}");
    assert!(text.contains("\n  uuid: fresh\n"), "{text}");
    assert!(
        text.contains("\n  organisation:\n    uuid: o\n    name: Org  # opentide:placeholder\n"),
        "{text}"
    );
    assert!(
        text.contains(
            "\n  tags:\n    - x\n    - \"y\"\n    - z\n  extra: false  # opentide:placeholder\n"
        ),
        "{text}"
    );
    assert_eq!(
        filled.placeholders,
        [
            "level",
            "metadata.organisation.name",
            "body.description",
            "body.extra",
            "block.first"
        ]
    );
}

#[test]
fn only_the_chosen_platform_blocks_are_kept() {
    let text = "name: x\nconfigurations:\n  #sentinel:\n    #query: \n\n  splunk:\n    query: q\n\n  #elastic:\n    #a: \n";
    let kept = keep_platform_blocks(
        text,
        &["splunk".to_owned()],
        ".opentide/templates/rule.1.1.template.yaml",
    );
    assert_eq!(
        kept,
        "name: x\nconfigurations:\n  # Other platforms: copy a block from .opentide/templates/rule.1.1.template.yaml\n\n  splunk:\n    query: q\n"
    );
    assert_eq!(keep_platform_blocks("name: x\n", &[], "t"), "name: x\n");
}

#[test]
fn a_union_field_is_a_plain_value_and_an_enum_reference_offers_no_choices() {
    let root = json!({"$defs": {"E": {"enum": ["a"]}, "U": {"anyOf": [{"type": "string"}, {"type": "array"}]}}});
    let model = Model::new(&root);
    let union =
        model.shape(&json!({"anyOf": [{"type": "string"}, {"type": "integer"}, {"type": "null"}]}));
    assert!(union.is_scalar() && !union.is_int);
    let referred = model.shape(&json!({"$ref": "#/$defs/E"}));
    assert!(referred.choices.is_empty());
    let inline = model.shape(&json!({"enum": ["a", "b"]}));
    assert_eq!(inline.choices, [json!("a"), json!("b")]);
    assert!(model.shape(&json!({"$ref": "#/$defs/U"})).is_scalar());
    assert!(
        model
            .shape(&json!({"type": ["array", "null"], "items": {}}))
            .list
    );
}

#[test]
fn a_list_of_a_union_of_models_is_a_list_of_its_first_model() {
    // `objective::1.1`'s `signals`: a definition or a binding. The template writes the definition.
    let root = json!({"$defs": {
        "Definition": {"properties": {"name": {"type": "string"}}, "required": ["name"]},
        "Binding": {"properties": {"reuse": {"type": "string"}}, "required": ["reuse"]},
        "Entry": {"anyOf": [{"$ref": "#/$defs/Definition"}, {"$ref": "#/$defs/Binding"}]},
        "Mixed": {"anyOf": [{"$ref": "#/$defs/Definition"}, {"type": "string"}]},
    }});
    let model = Model::new(&root);
    let entries = model.shape(&json!({"type": "array", "items": {"$ref": "#/$defs/Entry"}}));
    assert!(entries.list);
    let item = entries.item_model.expect("the definition");
    assert!(item["properties"].get("name").is_some(), "{item}");
    // A union with a plain member stays a list of plain values.
    let mixed = model.shape(&json!({"type": "array", "items": {"$ref": "#/$defs/Mixed"}}));
    assert!(mixed.list && mixed.item_model.is_none());
}

/// `tlp` starts at `amber` and `version` at 1 where the schema allows them;
/// where its enum leaves them out, the first value it allows is written as a
/// placeholder, never the default the schema refuses.
#[test]
fn a_default_the_schema_refuses_is_its_first_choice_marked() {
    let root = json!({
        "required": ["tlp", "version"],
        "properties": {"tlp": {"type": "string"}, "version": {"type": "integer"}},
    });
    let model = Model::new(&root);
    let fields = collect_fields(&model, &root, &[], &[]);
    let fill = |schema: &Value| {
        fill_template(
            "tlp: \nversion: \n",
            &Fill {
                fields: &fields,
                values: &HashMap::new(),
                schema,
                model: &model,
                marked: &HashSet::new(),
                make_uuid: &|| "fresh".to_owned(),
            },
        )
    };
    let allowed = fill(&json!({"properties": {
        "tlp": {"enum": ["clear", "amber"]}, "version": {"enum": [1, 2]},
    }}));
    assert_eq!(allowed.text, "tlp: amber\nversion: 1\n");
    assert!(allowed.placeholders.is_empty());
    let free = fill(&json!({"properties": {}}));
    assert_eq!(free.text, "tlp: amber\nversion: 1\n");
    let refused = fill(&json!({"properties": {
        "tlp": {"enum": ["red", "green"]}, "version": {"enum": [2, 3]},
    }}));
    assert_eq!(
        refused.text,
        "tlp: red  # opentide:placeholder\nversion: 2  # opentide:placeholder\n"
    );
    assert_eq!(refused.placeholders, ["tlp", "version"]);
}

/// Dropping two adjacent platform blocks leaves one blank line between
/// what stays, never two in a row.
#[test]
fn dropping_adjacent_blocks_leaves_one_blank_line() {
    let text = "name: x\nconfigurations:\n  splunk:\n    query: q\n\n  #sentinel:\n    #query: \n\n  #elastic:\n    #a: \n\n  #crowdstrike:\n    #b: \n\nmeta: 1\n";
    let kept = keep_platform_blocks(text, &["splunk".to_owned()], "t.yaml");
    assert_eq!(
        kept,
        "name: x\nconfigurations:\n  # Other platforms: copy a block from t.yaml\n  splunk:\n    query: q\n\nmeta: 1\n"
    );
    assert!(!kept.contains("\n\n\n"), "{kept}");
}

/// `fill_template` over `template` with `value` given for `body.description`
/// (a block scalar in the template) and marked.
fn with_description(template: &str, value: Scalar) -> String {
    let root = model();
    let model = Model::new(&root);
    let fields = collect_fields(&model, &root, &[], &[]);
    let values = HashMap::from([(path(&["body", "description"]), value)]);
    let marked = HashSet::from([path(&["body", "description"])]);
    fill_template(
        template,
        &Fill {
            fields: &fields,
            values: &values,
            schema: &json!({}),
            model: &model,
            marked: &marked,
            make_uuid: &|| "fresh".to_owned(),
        },
    )
    .text
}

/// A value for a key the template writes as a block scalar is the block's
/// text, one block line per line: `new rule
/// --platform google_secops` wrote `outcome: "$risk_score = 40"` over the
/// template's `...` line, which no YAML reader accepts. The key and its text
/// are commented in the template, as a platform block's are.
#[test]
fn a_block_scalar_key_keeps_its_block_and_takes_the_value_as_its_text() {
    let template = TEMPLATE.replace(
        "  description: |\n    ...\n",
        "  #description: |\n    #...\n",
    );
    let one = with_description(&template, Scalar::Text("$risk_score = 40".into()));
    assert!(
        one.contains("\n  description: |  # opentide:placeholder\n    $risk_score = 40\n  tags:"),
        "{one}"
    );
    assert!(opentide_schema::node::load(&one).is_ok(), "{one}");
    let two = with_description(&template, Scalar::Text("first\nsecond".into()));
    assert!(
        two.contains("\n  description: |  # opentide:placeholder\n    first\n    second\n  tags:"),
        "{two}"
    );
    assert!(opentide_schema::node::load(&two).is_ok(), "{two}");
}

/// A block key the template shows without text gets its text two columns
/// in, after the key's line (and its marker); a value that is not text
/// replaces the block, and its text lines go.
#[test]
fn a_block_key_without_text_gets_its_text_and_a_scalar_replaces_the_block() {
    let bare = TEMPLATE.replace("  description: |\n    ...\n", "  description: |\n");
    let text = with_description(&bare, Scalar::Text("$x".into()));
    assert!(
        text.contains("\n  description: |  # opentide:placeholder\n    $x\n  tags:"),
        "{text}"
    );
    assert!(opentide_schema::node::load(&text).is_ok(), "{text}");
    let flag = with_description(TEMPLATE, Scalar::Bool(false));
    assert!(
        flag.contains("\n  description: false  # opentide:placeholder\n  tags:"),
        "{flag}"
    );
    assert!(opentide_schema::node::load(&flag).is_ok(), "{flag}");
}

#[test]
fn a_schema_value_of_any_kind_is_a_value_to_write() {
    for (value, scalar) in [
        (json!(true), Scalar::Bool(true)),
        (json!(7), Scalar::Int(7)),
        (json!(1.5), Scalar::Text("1.5".to_owned())),
        (json!("x"), Scalar::Text("x".to_owned())),
        (json!(null), Scalar::Text("null".to_owned())),
        (json!([1, 2]), Scalar::Text("[1,2]".to_owned())),
    ] {
        assert_eq!(Scalar::from_json(&value), scalar, "{value}");
    }
    // On one line, a list is its first value.
    let list = |values: &[&str]| {
        Scalar::List(
            values
                .iter()
                .map(|value| Scalar::Text((*value).to_owned()))
                .collect(),
        )
    };
    assert_eq!(scalar_text(&list(&["a", "b"])), "a");
    assert_eq!(scalar_text(&list(&[])), "");
}

#[test]
fn a_model_with_no_properties_or_no_definition_has_no_fields() {
    let root = json!({"$defs": {"A": {"type": "string"}}});
    let model = Model::new(&root);
    for node in [
        json!({"$ref": "#/$defs/A"}),
        json!({"$ref": "#/$defs/Gone"}),
        json!({"type": "object", "required": ["a"]}),
    ] {
        assert!(model.fields(&node).is_empty(), "{node}");
    }
}

#[test]
fn choices_are_read_past_a_reference_to_itself_and_a_branch_that_is_no_object() {
    let schema = json!({
        "properties": {
            "loop": {"$ref": "#/$defs/Loop"},
            "either": {"anyOf": [true, {"enum": ["a"]}]},
        },
        "$defs": {"Loop": {"$ref": "#/$defs/Loop"}},
    });
    assert!(schema_choices(&schema, &path(&["loop"])).is_empty());
    assert_eq!(schema_choices(&schema, &path(&["either"])), [json!("a")]);
}

/// `template` filled for [`model`] with these answers and schema.
fn filled(template: &str, values: &[(&[&str], Scalar)], schema: &Value) -> Scaffold {
    let root = model();
    let model = Model::new(&root);
    let fields = collect_fields(&model, &root, &[], &[]);
    let values = values
        .iter()
        .map(|(at, value)| (path(at), value.clone()))
        .collect();
    fill_template(
        template,
        &Fill {
            fields: &fields,
            values: &values,
            schema,
            model: &model,
            marked: &HashSet::new(),
            make_uuid: &|| "fresh".to_owned(),
        },
    )
}

/// The lines of the `body` block of a filled template.
fn body(tags: &str, values: &[(&[&str], Scalar)]) -> String {
    let template = format!("body:\n  description: |\n    ...\n{tags}");
    let text = filled(&template, values, &json!({})).text;
    text.split_once("    ...\n").unwrap().1.to_owned()
}

#[test]
fn a_list_is_the_answers_else_the_templates_items_else_one_chosen() {
    let tags: &[&str] = &["body", "tags"];
    let one = [(tags, Scalar::Text("one".into()))];
    assert_eq!(body("  tags:\n    - \n", &one), "  tags:\n    - one\n");
    // Each item the template shows goes.
    assert_eq!(
        body("  tags:\n    - a\n    - b\n", &one),
        "  tags:\n    - one\n"
    );
    assert_eq!(
        body("  tags:\n    - a\n    - b\n", &[]),
        "  tags:\n    - a\n    - b\n"
    );
    assert_eq!(
        body("  tags:\n", &[]),
        "  tags:\n    - ...  # opentide:placeholder\n"
    );
}

#[test]
fn a_block_scalar_answer_replaces_every_line_of_the_templates() {
    let text = filled(
        "body:\n  description: |\n    one\n    two\n  #extra: \n",
        &[(&["body", "description"], Scalar::Text("new".into()))],
        &json!({}),
    )
    .text;
    assert_eq!(text, "body:\n  description: |\n    new\n  #extra: \n");
}

/// The comment after a block is not the block's text.
#[test]
fn a_comment_after_a_block_of_stand_in_text_leaves_it_marked() {
    let scaffold = filled(
        "body:\n  description: |\n    ...\n  # A note.\n  #extra: \n",
        &[],
        &json!({}),
    );
    assert_eq!(scaffold.placeholders, ["body.description"]);
}

#[test]
fn a_default_that_the_schema_does_not_offer_is_its_first_choice() {
    let schema = json!({"properties": {"metadata": {"properties": {"tlp": {"enum": [3, 4]}}}}});
    let scaffold = filled("metadata:\n  tlp: \n", &[], &schema);
    assert_eq!(
        scaffold.text,
        "metadata:\n  tlp: 3  # opentide:placeholder\n"
    );
}

/// A block the template shows with a value of its own is left as it is written.
#[test]
fn an_optional_block_with_a_value_keeps_its_empty_keys() {
    let template = "kept:\n  a: v\n  b: \n";
    assert_eq!(filled(template, &[], &json!({})).text, template);
}

#[test]
fn a_required_block_with_no_key_to_fill_is_written_empty() {
    let template = "block:\n  #unknown: \n  #second: |\n    #...\n";
    let scaffold = filled(template, &[], &json!({}));
    assert_eq!(
        scaffold.text,
        "block: {}  # delete {} before uncommenting a key\n  #unknown: \n  #second: |\n    #...\n"
    );
    assert!(scaffold.placeholders.is_empty());
}
