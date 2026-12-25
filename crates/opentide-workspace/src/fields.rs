//! Reading an object's fields by the role its model gives them: ATT&CK
//! techniques, threat actors and platform blocks live at different places in
//! each family, and the places come from the models
//! (`opentide_schema::objects::fields::role_paths`), never from a key list.

use std::collections::BTreeSet;

use opentide_core::json::Json;
use opentide_schema::objects::FieldRole;
use opentide_schema::objects::fields::role_paths;
use opentide_schema::tree::{Node, Value};

/// `_text`: `None` for a missing, `null` or empty value, else its text.
pub fn text(node: Option<Node<'_>>) -> Option<String> {
    let node = node?;
    match node.value() {
        Value::Null | Value::Str("") => None,
        _ => Some(node.to_string()),
    }
}

/// A rule's platform `status` value as every reader takes it (deploy, dry
/// run, compiles, listings, the catalogue): its text when filled. A boolean
/// is none (`status: true` names no status a writer means; the routing
/// reports the status missing), and so are `null`, an empty string and an
/// empty list (#3149).
pub fn status_text(status: &Json) -> Option<String> {
    (status.is_filled() && !matches!(status, Json::Bool(_))).then(|| status.to_text())
}

/// [`status_text`] of a `status` read from a YAML tree.
pub fn status(status: Option<Node<'_>>) -> Option<String> {
    status_text(&Json::from_node(status?))
}

/// `_string`: the value when it is a string that is not blank.
pub fn string(node: Option<Node<'_>>) -> Option<String> {
    match node.map(Node::value) {
        Some(Value::Str(text)) if !text.trim().is_empty() => Some(text.to_string()),
        _ => None,
    }
}

/// The value of `key` when `node` is a mapping.
pub fn get<'n>(node: Node<'n>, key: &str) -> Option<Node<'n>> {
    node.get(key)
}

/// The mapping under `key`, when it is one.
pub fn mapping<'n>(node: Node<'n>, key: &str) -> Option<Node<'n>> {
    get(node, key).filter(|child| matches!(child.value(), Value::Map(_)))
}

/// The string under `key`, when it is one.
pub fn str_at<'n>(node: Node<'n>, key: &str) -> Option<&'n str> {
    get(node, key).and_then(Node::as_str)
}

/// `as_list`: a field that holds a list, read as one; a lone string that is
/// not blank is a list of itself.
pub fn as_list(node: Option<Node<'_>>) -> Vec<Node<'_>> {
    match node.map(|node| (node, node.value())) {
        Some((node, Value::Str(text))) if !text.trim().is_empty() => vec![node],
        Some((_, Value::Seq(items))) => items.iter().collect(),
        _ => Vec::new(),
    }
}

/// `metadata.schema`, trimmed, when it is a string that is not blank.
pub fn schema_id(root: Node<'_>) -> Option<String> {
    mapping(root, "metadata")
        .and_then(|metadata| str_at(metadata, "schema"))
        .map(str::trim)
        .filter(|id| !id.is_empty())
        .map(str::to_owned)
}

fn names(node: Node<'_>, out: &mut Vec<String>) {
    match node.value() {
        Value::Str(text) => {
            let text = text.trim();
            if !text.is_empty() {
                out.push(text.to_owned());
            }
        }
        Value::Map(_) => {
            for key in ["name", "id", "value"] {
                if let Some(Value::Str(candidate)) = get(node, key).map(Node::value)
                    && !candidate.trim().is_empty()
                {
                    out.push(candidate.trim().to_owned());
                    break;
                }
            }
        }
        Value::Seq(items) => {
            for item in items {
                names(item, out);
            }
        }
        _ => {}
    }
}

/// The value of each field the object's model tags with `role`, with where it
/// is: keys and list indexes, as a finding's `field_path` has them.
// unproved(pending #5382)
pub fn role_nodes(root: Node<'_>, role: FieldRole) -> Vec<(Vec<String>, Node<'_>)> {
    let mut found = Vec::new();
    for path in role_paths(schema_id(root).as_deref(), role) {
        let mut at = Vec::new();
        place(root, path, &mut at, &mut found);
    }
    found
}

/// Follows `path` from `node`, which is at `at`, through mappings and each
/// mapping of a list.
// unproved(pending #5382)
fn place<'n>(
    node: Node<'n>,
    path: &[String],
    at: &mut Vec<String>,
    out: &mut Vec<(Vec<String>, Node<'n>)>,
) {
    let Some((head, rest)) = path.split_first() else {
        out.push((at.clone(), node));
        return;
    };
    match node.value() {
        Value::Map(_) => {
            if let Some(value) = node.get(head) {
                at.push(head.clone());
                place(value, rest, at, out);
                at.pop();
            }
        }
        Value::Seq(items) => {
            for (index, item) in items.iter().enumerate() {
                if matches!(item.value(), Value::Map(_)) {
                    at.push(index.to_string());
                    place(item, path, at, out);
                    at.pop();
                }
            }
        }
        _ => {}
    }
}

/// `object_role_values`: `(dotted field path, value)` for each value the
/// object's model tags with `role`, in authored order, each once.
// unproved(pending #5382)
pub fn role_values(root: Node<'_>, role: FieldRole) -> Vec<(String, String)> {
    let mut found = Vec::new();
    let mut seen = BTreeSet::new();
    for path in role_paths(schema_id(root).as_deref(), role) {
        let mut values = Vec::new();
        place(root, path, &mut Vec::new(), &mut values);
        for (_, value) in values {
            let mut out = Vec::new();
            names(value, &mut out);
            for name in out {
                if seen.insert(name.clone()) {
                    found.push((path.join("."), name));
                }
            }
        }
    }
    found
}

/// `object_platforms`: the lowercased keys of the object's platform blocks.
// unproved(pending #5382)
pub fn platforms(root: Node<'_>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for (_, value) in role_nodes(root, FieldRole::Configurations) {
        if let Value::Map(entries) = value.value() {
            out.extend(
                entries
                    .iter()
                    .map(|entry| entry.key.to_string().to_lowercase()),
            );
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_schema::node;

    fn root(text: &str) -> node::Document {
        node::load(text).unwrap()
    }

    #[test]
    fn values_come_from_the_models_fields() {
        let threat = root(
            "metadata: {schema: threat::1.0}\nthreat:\n  mitre_attack: [T1059, ' T1003 ', T1059]\n  actors:\n    - {name: APT1}\n    - {id: G0006}\n    - {}\n",
        );
        assert_eq!(
            role_values(threat.root_node().unwrap(), FieldRole::Techniques),
            [
                ("threat.mitre_attack".to_owned(), "T1059".to_owned()),
                ("threat.mitre_attack".to_owned(), "T1003".to_owned()),
            ]
        );
        assert_eq!(
            role_values(threat.root_node().unwrap(), FieldRole::Actors)
                .into_iter()
                .map(|(_, value)| value)
                .collect::<Vec<_>>(),
            ["APT1", "G0006"]
        );
        // Without a schema, every model's paths apply.
        let rule = root("techniques: T1059\nconfigurations: {Sentinel: {}, splunk: 1}\n");
        let rule = rule.root_node().unwrap();
        assert_eq!(role_values(rule, FieldRole::Techniques)[0].1, "T1059");
        assert_eq!(
            platforms(rule).into_iter().collect::<Vec<_>>(),
            ["sentinel", "splunk"]
        );
    }

    #[test]
    fn a_role_node_comes_with_where_it_is() {
        let threat = root(
            "metadata: {schema: threat::1.0}\nthreat:\n  mitre_attack: [T1059]\n  actors: [{name: APT1}]\n",
        );
        let found = role_nodes(threat.root_node().unwrap(), FieldRole::Techniques);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].0, ["threat", "mitre_attack"]);
        assert!(matches!(found[0].1.value(), Value::Seq(_)));
        // Through a list, and past what is no mapping.
        let document = root("a:\n  - {b: 1}\n  - 2\n  - {c: 4}\n  - {b: 5}\nd: 1\n");
        let node = document.root_node().unwrap();
        let mut found = Vec::new();
        for path in [["a", "b"], ["d", "b"], ["e", "b"]] {
            let path = path.map(str::to_owned);
            place(node, &path, &mut Vec::new(), &mut found);
        }
        let shown: Vec<(String, String)> = found
            .iter()
            .map(|(at, node)| (at.join("."), node.to_string()))
            .collect();
        assert_eq!(
            shown,
            [
                ("a.0.b".to_owned(), "1".to_owned()),
                ("a.3.b".to_owned(), "5".to_owned())
            ]
        );
    }

    #[test]
    fn scalars_print_as_yaml_writes_them() {
        let document = root("a: true\nb: ~\nc: 1.5\nd: ''\ne: x\n");
        let node = document.root_node().unwrap();
        assert_eq!(text(get(node, "a")).as_deref(), Some("true"));
        assert_eq!(text(get(node, "b")), None);
        assert_eq!(text(get(node, "c")).as_deref(), Some("1.5"));
        assert_eq!(text(get(node, "d")), None);
        assert_eq!(string(get(node, "e")).as_deref(), Some("x"));
        assert_eq!(string(get(node, "a")), None);
        assert_eq!(as_list(get(node, "e")).len(), 1);
        assert!(as_list(get(node, "d")).is_empty());
        // #1614: a blank string is no string.
        let blank = root("f: '  '\n");
        assert_eq!(string(get(blank.root_node().unwrap(), "f")), None);
    }

    #[test]
    fn the_schema_id_is_metadata_schema_trimmed() {
        // #1614: each shape of `metadata.schema`.
        for (text, expected) in [
            ("metadata: {schema: ' threat::1.0 '}\n", Some("threat::1.0")),
            ("metadata: {schema: rule::1.1}\n", Some("rule::1.1")),
            ("metadata: {schema: '  '}\n", None),
            ("metadata: {schema: ''}\n", None),
            ("metadata: {schema: 1}\n", None),
            ("metadata: {}\n", None),
            ("metadata: threat::1.0\n", None),
            ("schema: threat::1.0\n", None),
        ] {
            let document = root(text);
            assert_eq!(
                schema_id(document.root_node().unwrap()).as_deref(),
                expected,
                "{text}"
            );
        }
    }
}
