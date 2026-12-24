//! The table answers as the JSON it was made of: [`read_as_json`], which looks
//! every keyword up in the schema for each object, walks as the check did before
//! the table (#4806). How one node's keywords are read is the same code for
//! both, and has tests of its own here and in `objects.rs`. Both are asked about every field of every bundled revision, and
//! about random schemas and objects.

use std::collections::BTreeSet;

use opentide_schema::node;
use opentide_schema::objects::fields::OBJECT_REVISIONS;
use serde_json::json;

use super::*;
use crate::validate::objects::revision_schema;

/// Each check a walk ran: its value's path, what the field asks, the value.
type Seen = Vec<(Vec<String>, String, String)>;

#[derive(Default)]
struct Recorder(Seen);

impl Checks for Recorder {
    fn vocab(&mut self, value: Node<'_>, field: &VocabField, path: &[String]) {
        self.0
            .push((path.to_vec(), format!("{field:?}"), format!("{value:?}")));
    }

    fn config(&mut self, value: Node<'_>, field: &ConfigField, path: &[String]) {
        self.0
            .push((path.to_vec(), format!("{field:?}"), format!("{value:?}")));
    }
}

/// The checks of `object`, found by reading `schema`, a node of `root`, as
/// JSON.
fn read_as_json(
    object: Node<'_>,
    schema: &Json,
    root: &Json,
    path: &mut Vec<String>,
    out: &mut Recorder,
) {
    let properties = schema.get("properties").unwrap_or(schema);
    let Some(properties) = properties.as_object() else {
        return;
    };
    let vocab = |node: &Json, name: &str| {
        let named = if node.get("tide.vocab").is_some() {
            node
        } else {
            deref(node, root)
        };
        VocabField::of(named, name)
    };
    for (name, field) in properties.iter().filter(|(_, field)| field.is_object()) {
        let Some(value) = object.get(name) else {
            continue;
        };
        path.push(name.clone());
        if let Some(found) = vocab(field, name) {
            out.vocab(value, &found, path);
        }
        let config = if Setting::of(field).is_some() {
            field
        } else {
            deref(field, root)
        };
        if let Some(found) = ConfigField::of(config) {
            out.config(value, &found, path);
        }
        for branch in branches(field, root) {
            if branch.get("properties").is_some() && matches!(value.value(), Value::Map(_)) {
                read_as_json(value, branch, root, path, out);
            }
            let Some(items) = branch.get("items").filter(|items| items.is_object()) else {
                continue;
            };
            let Value::Seq(list) = value.value() else {
                continue;
            };
            for model in branches(items, root) {
                if !model.get("properties").is_some_and(Json::is_object) {
                    continue;
                }
                for (index, item) in list.iter().enumerate() {
                    if matches!(item.value(), Value::Map(_)) {
                        path.push(index.to_string());
                        read_as_json(item, model, root, path, out);
                        path.pop();
                    }
                }
            }
            if let Some(found) = vocab(items, name) {
                for (index, item) in list.iter().enumerate() {
                    path.push(index.to_string());
                    out.vocab(item, &found, path);
                    path.pop();
                }
            }
        }
        path.pop();
    }
}

/// Holds `table` to `schema` on `object`; the checks both ran.
fn agree(table: &Table, schema: &Json, object: &Json) -> Seen {
    let document = node::load(&object.to_string()).unwrap();
    let root = document.root_node().unwrap();
    let (mut walked, mut read) = (Recorder::default(), Recorder::default());
    table.walk(root, &mut walked);
    read_as_json(root, schema, schema, &mut Vec::new(), &mut read);
    assert_eq!(walked.0, read.0, "{object} under {schema}");
    walked.0
}

/// Every way to reach a field of the model `schema`: the objects that write
/// `leaf` at one field and nothing else, a model on the way (`inside`) entered
/// once.
fn objects_writing(
    schema: &Json,
    root: &Json,
    leaf: &Json,
    inside: &mut Vec<*const Json>,
    out: &mut Vec<Json>,
) {
    let Some(properties) = schema.get("properties").and_then(Json::as_object) else {
        return;
    };
    if inside.contains(&std::ptr::from_ref(schema)) {
        return;
    }
    inside.push(std::ptr::from_ref(schema));
    for (name, field) in properties {
        out.push(json!({ name: leaf }));
        out.push(json!({ name: [leaf, leaf] }));
        for branch in branches(field, root) {
            let mut below = Vec::new();
            objects_writing(branch, root, leaf, inside, &mut below);
            out.extend(below.drain(..).map(|value| json!({ name: value })));
            for model in branch
                .get("items")
                .into_iter()
                .flat_map(|items| branches(items, root))
            {
                objects_writing(model, root, leaf, inside, &mut below);
                out.extend(below.drain(..).map(|value| json!({ name: [leaf, value] })));
            }
        }
    }
    inside.pop();
}

/// Every field of every revision, written as a text, a number, nothing, a
/// mapping and a list of them: the table checks what the schema says, there
/// and nowhere else.
#[test]
fn every_field_of_every_revision_is_checked_as_its_schema_says() {
    for revision in OBJECT_REVISIONS {
        let schema = revision_schema(revision).unwrap();
        let table = Table::of(schema);
        let mut objects = Vec::new();
        for leaf in [json!("x"), json!(1), json!(null), json!({ "x": "y" })] {
            objects_writing(schema, schema, &leaf, &mut Vec::new(), &mut objects);
        }
        let checked: BTreeSet<Vec<String>> = objects
            .iter()
            .flat_map(|object| agree(&table, schema, object))
            .map(|(path, _, _)| path)
            .collect();
        assert!(!checked.is_empty(), "{revision}");
        // Every field the table keeps is one some object reached.
        let kept: BTreeSet<&str> = table
            .models
            .iter()
            .flatten()
            .filter(|field| field.vocab.is_some() || field.config.is_some())
            .map(|field| field.name.as_str())
            .collect();
        for name in kept {
            assert!(
                checked.iter().any(|path| path.iter().any(|p| p == name)),
                "{revision}: {name}"
            );
        }
    }
}

/// A field that leads to no check is not in the table, which is what makes
/// the walk short.
#[test]
fn a_field_that_leads_to_no_check_is_left_out() {
    let schema = json!({
        "properties": {
            "name": { "type": "string" },
            "tlp": { "tide.vocab": true },
            "plain": { "$ref": "#/$defs/Plain" },
            "loop": { "$ref": "#/$defs/Loop" },
            "deep": { "items": { "$ref": "#/$defs/Deep" } },
        },
        "$defs": {
            "Plain": { "properties": { "a": { "type": "string" } } },
            "Loop": { "properties": { "next": { "$ref": "#/$defs/Loop" } } },
            "Deep": { "properties": {
                "next": { "$ref": "#/$defs/Deep" },
                "status": { "tide.config.statuses": true },
                "b": { "type": "string" },
            } },
        },
    });
    let table = Table::of(&schema);
    let names: Vec<Vec<&str>> = table
        .models
        .iter()
        .map(|fields| fields.iter().map(|field| field.name.as_str()).collect())
        .collect();
    assert!(names.contains(&vec!["deep", "tlp"]), "{names:?}");
    assert!(names.contains(&vec!["next", "status"]), "{names:?}");
    assert_eq!(names.iter().filter(|n| !n.is_empty()).count(), 2);
    let object = json!({
        "deep": [{ "next": { "next": { "status": "S" } } }],
        "loop": { "next": {} },
        "tlp": "red",
    });
    let paths: Vec<String> = agree(&table, &schema, &object)
        .into_iter()
        .map(|(path, _, _)| path.join("."))
        .collect();
    assert_eq!(paths, ["deep.0.next.next.status", "tlp"]);
}

/// A repeatable source of choices (an LCG): no two runs differ.
struct Choices(u64);

impl Choices {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % n
    }

    fn of<T: Clone>(&mut self, items: &[T]) -> T {
        let index = usize::try_from(self.below(items.len() as u64)).unwrap();
        items[index].clone()
    }

    fn name(&mut self) -> &'static str {
        self.of(&["tlp", "surface", "status", "a"])
    }

    /// A schema node, with keywords as they should be and as they should not.
    fn schema(&mut self, depth: u32) -> Json {
        let mut node = serde_json::Map::new();
        let mut put = |key: &str, value: Json| node.insert(key.to_owned(), value);
        for _ in 0..=self.below(2) {
            match self.below(if depth == 0 { 5 } else { 9 }) {
                0 => put(
                    "tide.vocab",
                    self.of(&[
                        json!(true),
                        json!("tlp"),
                        json!(["surface"]),
                        json!([1]),
                        json!(false),
                    ]),
                ),
                1 => put(
                    "tide.config.statuses",
                    self.of(&[json!(true), json!(false)]),
                ),
                2 => put(
                    "tide.config.responders",
                    self.of(&[json!("x"), json!(null)]),
                ),
                3 | 4 => {
                    let reference = self.of(&["#/$defs/A", "#/$defs/B", "#/$defs/Gone"]);
                    put("$ref", json!(reference))
                }
                5 | 6 => put("properties", self.properties(depth - 1)),
                7 => put("items", self.schema(depth - 1)),
                _ => {
                    let members = json!([self.schema(depth - 1), true, self.schema(depth - 1)]);
                    put(self.of(&["anyOf", "oneOf"]), members)
                }
            };
        }
        Json::Object(node)
    }

    fn properties(&mut self, depth: u32) -> Json {
        if self.below(12) == 0 {
            return self.of(&[json!([]), json!("x"), json!({ "a": 1 })]);
        }
        (0..=self.below(3))
            .map(|_| (self.name().to_owned(), self.schema(depth)))
            .collect::<serde_json::Map<_, _>>()
            .into()
    }

    fn value(&mut self, depth: u32) -> Json {
        match self.below(if depth == 0 { 3 } else { 8 }) {
            0 => json!("red"),
            1 => json!(1),
            2 => json!(null),
            3 | 4 => (0..self.below(3)).map(|_| self.value(depth - 1)).collect(),
            _ => self.object(depth - 1),
        }
    }

    fn object(&mut self, depth: u32) -> Json {
        (0..=self.below(3))
            .map(|_| (self.name().to_owned(), self.value(depth)))
            .collect::<serde_json::Map<_, _>>()
            .into()
    }
}

/// Schemas no model has: definitions that name each other or themselves, a
/// `$ref` to nothing, alternatives inside alternatives, keywords of the wrong
/// type, an object schema with no `properties`.
#[test]
fn a_table_reads_any_schema_as_its_json_reads() {
    let mut choices = Choices(4806);
    let (mut checks, mut deepest) = (0, 0);
    for _ in 0..3_000 {
        let mut schema = if choices.below(8) == 0 {
            choices.properties(3)
        } else {
            json!({ "properties": choices.properties(3) })
        };
        let definitions = json!({ "A": choices.schema(2), "B": choices.schema(2) });
        if let Some(schema) = schema.as_object_mut() {
            schema.insert("$defs".to_owned(), definitions);
        }
        let table = Table::of(&schema);
        for _ in 0..8 {
            let seen = agree(&table, &schema, &choices.object(5));
            checks += seen.len();
            deepest = seen.iter().map(|s| s.0.len()).fold(deepest, usize::max);
        }
    }
    assert!(
        checks > 5_000 && deepest > 4,
        "{checks} checks, {deepest} deep"
    );
}

/// #1614: a node's branches are its `anyOf` (or `oneOf`) objects, each
/// with its `$ref` followed, or the node itself when it has none.
#[test]
fn a_node_s_branches_are_its_alternatives_or_itself() {
    let root = serde_json::json!({
        "$defs": { "Name": { "type": "string" } },
    });
    let union = serde_json::json!({
        "anyOf": [{ "$ref": "#/$defs/Name" }, { "type": "null" }],
    });
    assert_eq!(
        branches(&union, &root),
        [&root["$defs"]["Name"], &union["anyOf"][1]]
    );
    let one_of = serde_json::json!({ "oneOf": [{ "type": "integer" }] });
    assert_eq!(branches(&one_of, &root), [&one_of["oneOf"][0]]);
    // Alternatives that are not objects leave the node itself.
    let loose = serde_json::json!({ "anyOf": [true, 1] });
    assert_eq!(branches(&loose, &root), [&loose]);
    let plain = serde_json::json!({ "$ref": "#/$defs/Name" });
    assert_eq!(branches(&plain, &root), [&root["$defs"]["Name"]]);
}

/// #1614: a field takes configured values when its keyword is set to
/// anything but `false` or `null`.
#[test]
fn a_configured_value_keyword_is_one_set_to_neither_false_nor_null() {
    for (schema, expected) in [
        (
            serde_json::json!({ "tide.config.responders": true }),
            Some(Setting::Responders),
        ),
        (
            serde_json::json!({ "tide.config.statuses": "deployment" }),
            Some(Setting::Statuses),
        ),
        (serde_json::json!({ "tide.config.statuses": false }), None),
        (serde_json::json!({ "tide.config.statuses": null }), None),
        (
            serde_json::json!({
                "tide.config.responders": false,
                "tide.config.statuses": true,
            }),
            Some(Setting::Statuses),
        ),
        (serde_json::json!({ "type": "string" }), None),
    ] {
        assert_eq!(Setting::of(&schema), expected, "{schema}");
    }
}
