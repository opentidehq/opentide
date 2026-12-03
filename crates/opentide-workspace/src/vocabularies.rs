//! The vocabularies a workspace's own objects make, for the editor schemas
//! (`build_object_vocabularies`; UC-1.8b, #900): one per family, keyed by
//! UUID, each entry with the object's name, TLP, level and description, and
//! an objective's signals after it (`<objective>::<signal>`), so a rule's
//! `detection_model` offers both.

use opentide_core::json::{Json, Object};
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::{OBJECT_TYPES, Vocabulary};

use crate::index::Index;

fn scalar(node: Node<'_>) -> Option<Json> {
    Some(match node.value() {
        Value::Null => return None,
        Value::Bool(flag) => Json::Bool(flag),
        Value::Int(number) => Json::Int(number),
        Value::Float(number) => Json::Float(number),
        Value::Str(text) | Value::Datetime(text) => Json::Str(text.replace("\n ", " ")),
        Value::Seq(items) => Json::Array(items.iter().filter_map(scalar).collect()),
        Value::Map(_) => Json::Str(node.to_string()),
    })
}

fn put(entry: &mut Object, key: &str, node: Option<Node<'_>>) {
    if let Some(value) = node.and_then(scalar) {
        entry.insert(key.to_owned(), value);
    }
}

fn text(node: Option<Node<'_>>) -> Option<String> {
    node.filter(|node| node.value() != Value::Null)
        .map(|node| node.to_string())
}
/// The vocabulary of each family's objects in `index`, in [`OBJECT_TYPES`]'
/// order, named as the resolved configuration's `[documentation.object_names]`
/// names the family (`config`); a family with no objects has an empty one. An
/// object whose `name` is missing, null, empty or `false` (as written or as
/// text), or whose `metadata` is not a mapping, is left out.
pub fn object_vocabularies(index: &Index, config: Node<'_>) -> Vec<Vocabulary> {
    let mut out = Vec::new();
    for family in OBJECT_TYPES {
        let mut keys = Vec::new();
        for object in index
            .objects
            .get(family)
            .into_iter()
            .flat_map(|objects| objects.values())
        {
            push_object_entries(family, object, &mut keys);
        }
        let mut table = Object::new();
        let display = config
            .get("documentation")
            .and_then(|documentation| documentation.get("object_names"))
            .and_then(|names| names.get(family))
            .and_then(Node::as_str)
            .unwrap_or(family);
        table.insert("name".to_owned(), Json::str(display));
        table.insert("field".to_owned(), Json::str(family));
        table.insert("key".to_owned(), Json::str("id"));
        table.insert("keys".to_owned(), Json::Array(keys));
        if let Ok(vocabulary) = Vocabulary::from_object(table, family) {
            out.push(vocabulary);
        }
    }
    out
}

/// One object's entry in its family's vocabulary, and an objective's signals
/// after it; nothing for an object without a usable name or metadata.
fn push_object_entries(family: &str, object: &crate::index::Object, keys: &mut Vec<Json>) {
    let Some(root) = object.root() else {
        return;
    };
    let Some(name) = text(root.get("name")).filter(|name| !name.is_empty() && name != "false")
    else {
        return;
    };
    let Some(metadata) = root
        .get("metadata")
        .filter(|metadata| matches!(metadata.value(), Value::Map(_)))
    else {
        return;
    };
    let mut entry = Object::new();
    entry.insert("id".to_owned(), Json::Str(object.uuid.clone()));
    entry.insert("name".to_owned(), Json::Str(name.replace("\n ", " ")));
    put(&mut entry, "tlp", metadata.get("tlp"));
    put(&mut entry, "criticality", root.get("criticality"));
    if let Some(actor) = root.get("actor") {
        put(&mut entry, "aliases", actor.get("aliases"));
    }
    let body = match family {
        "threat" => root.get("threat"),
        "objective" => root.get("objective"),
        _ => None,
    };
    let description = match family {
        "rule" => root.get("description"),
        _ => body.and_then(|body| body.get("description")),
    };
    if family == "objective" {
        put(&mut entry, "priority", body.and_then(|b| b.get("priority")));
    }
    put(&mut entry, "description", description);
    keys.push(Json::Object(entry));
    if family != "objective" {
        return;
    }
    let signals = match body.and_then(|body| body.get("signals")).map(Node::value) {
        Some(Value::Seq(signals)) => signals.iter().collect(),
        _ => Vec::new(),
    };
    for signal in signals {
        push_signal_entry(&object.uuid, &name, metadata, signal, keys);
    }
}

/// An objective's signal as an entry named `<objective>::<signal>`, under the
/// objective `parent`; nothing for a signal without a UUID or a name.
fn push_signal_entry(
    parent: &str,
    name: &str,
    metadata: Node<'_>,
    signal: Node<'_>,
    keys: &mut Vec<Json>,
) {
    let uuid = text(signal.get("uuid")).filter(|u| !u.is_empty());
    let signal_name = text(signal.get("name")).filter(|n| !n.is_empty());
    let (Some(uuid), Some(signal_name)) = (uuid, signal_name) else {
        return;
    };
    let mut entry = Object::new();
    entry.insert("id".to_owned(), Json::Str(uuid));
    entry.insert(
        "name".to_owned(),
        Json::Str(format!("{name}::{signal_name}").replace("\n ", " ")),
    );
    entry.insert(
        opentide_schema::keys::OBJECT_PARENT.to_owned(),
        Json::Str(parent.to_owned()),
    );
    put(&mut entry, "tlp", metadata.get("tlp"));
    put(&mut entry, "severity", signal.get("severity"));
    put(&mut entry, "description", signal.get("description"));
    keys.push(Json::Object(entry));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::Object;
    use indexmap::IndexMap;
    use std::path::PathBuf;
    use std::sync::Arc;

    fn object(family: &str, uuid: &str, text: &str) -> Object {
        Object {
            uuid: uuid.to_owned(),
            family: family.to_owned(),
            path: PathBuf::from(format!("{uuid}.yaml")),
            document: Arc::new(opentide_schema::node::load(text).unwrap()),
        }
    }

    #[test]
    fn objects_and_signals_become_entries_by_uuid() {
        let mut index = Index::default();
        let mut objectives = IndexMap::new();
        objectives.insert(
            "o1".to_owned(),
            object(
                "objective",
                "o1",
                "name: Credential access\nmetadata:\n  tlp: amber\nobjective:\n  description: Finds it.\n  priority: High\n  signals:\n    - uuid: s1\n      name: Logon\n      severity: Low\n    - name: no uuid\n",
            ),
        );
        objectives.insert(
            "o2".to_owned(),
            object("objective", "o2", "name: No metadata\n"),
        );
        index.objects.insert("objective".to_owned(), objectives);
        let config = opentide_schema::configuration::toml::parse(
            "[documentation.object_names]\nobjective = \"Detection Objectives\"\n",
        )
        .unwrap();
        let vocabularies = object_vocabularies(&index, config.node());
        let fields: Vec<&str> = vocabularies.iter().map(Vocabulary::field).collect();
        assert_eq!(fields, ["threat", "objective", "rule"]);
        let objective = &vocabularies[1];
        assert_eq!(objective.metadata.name, "Detection Objectives");
        assert_eq!(vocabularies[0].metadata.name, "threat");
        let keys: Vec<&String> = objective.entries.keys().collect();
        assert_eq!(keys, ["o1", "s1"]);
        assert_eq!(objective.entries["o1"].name, "Credential access");
        assert_eq!(objective.entries["o1"].description, "Finds it.");
        assert_eq!(
            objective.entries["o1"]
                .extra
                .get("priority")
                .and_then(Json::as_str),
            Some("High")
        );
        let signal = &objective.entries["s1"];
        assert_eq!(signal.name, "Credential access::Logon");
        assert_eq!(
            signal
                .extra
                .get(opentide_schema::keys::OBJECT_PARENT)
                .and_then(Json::as_str),
            Some("o1")
        );
        assert!(vocabularies[2].entries.is_empty());
    }

    #[test]
    fn each_family_reads_its_description_and_needs_a_name() {
        let mut index = Index::default();
        let family = |family: &str, objects: &[(&str, &str)]| {
            objects
                .iter()
                .map(|(uuid, text)| ((*uuid).to_owned(), object(family, uuid, text)))
                .collect::<IndexMap<_, _>>()
        };
        index.objects.insert(
            "threat".to_owned(),
            family(
                "threat",
                &[
                    (
                        "t1",
                        "name: T\nmetadata: {}\nthreat:\n  description: Threat text.\n",
                    ),
                    // #1614: `false` as text, or empty, is no name.
                    ("t2", "name: 'false'\nmetadata: {}\n"),
                    ("t3", "name: ''\nmetadata: {}\n"),
                ],
            ),
        );
        index.objects.insert(
            "rule".to_owned(),
            family(
                "rule",
                &[(
                    "r1",
                    "name: R\nmetadata: {}\ndescription: Rule text.\nthreat: {description: not this}\n",
                )],
            ),
        );
        let config = opentide_schema::configuration::toml::parse("").unwrap();
        let vocabularies = object_vocabularies(&index, config.node());
        // #1614: a threat's description is under `threat`, a rule's at the root.
        let threats = &vocabularies[0];
        assert_eq!(threats.entries.keys().collect::<Vec<_>>(), ["t1"]);
        assert_eq!(threats.entries["t1"].description, "Threat text.");
        assert_eq!(vocabularies[2].entries["r1"].description, "Rule text.");
    }
}
