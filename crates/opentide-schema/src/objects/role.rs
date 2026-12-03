//! Field roles: the role a field plays for
//! cross-object field extraction, declared under `tide.field.role` in the
//! field's schema, so extraction derives from the model, not a key list.

use std::fmt;
use std::str::FromStr;

use serde_json::Value;

use crate::keys;

/// The catalogue role a model field plays.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FieldRole {
    /// ATT&CK technique ids (`techniques`, `mitre_attack`).
    Techniques,
    /// Threat actors (`threat.actors`).
    Actors,
    /// Platform configuration blocks (`configurations`, `platforms`).
    Configurations,
}

impl FieldRole {
    /// Every role, in `FieldRole`'s order.
    pub const ALL: [Self; 3] = [Self::Techniques, Self::Actors, Self::Configurations];

    /// The value under `tide.field.role`.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Techniques => "techniques",
            Self::Actors => "actors",
            Self::Configurations => "configurations",
        }
    }
}

impl fmt::Display for FieldRole {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A `tide.field.role` value no role has ([`field_role`] returns `None` for
/// it).
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("no field role `{0}`")]
pub struct UnknownRole(pub String);

impl FromStr for FieldRole {
    type Err = UnknownRole;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::ALL
            .into_iter()
            .find(|role| role.as_str() == text)
            .ok_or_else(|| UnknownRole(text.to_owned()))
    }
}

/// The role a field's schema declares (`field_role`), if any.
pub fn field_role(field_schema: &Value) -> Option<FieldRole> {
    field_schema.get(keys::FIELD_ROLE)?.as_str()?.parse().ok()
}

/// Every field of a model's schema (`schemars::schema_for!(T)`) that
/// declares a role, with its path of property names from the root, in the
/// schema's order. Sub-models are followed through `$ref`, arrays through
/// `items` and optional fields through `anyOf`.
pub fn fields_with_roles(schema: &Value) -> Vec<(Vec<String>, FieldRole)> {
    let mut found = Vec::new();
    walk(schema, schema, &mut Vec::new(), &mut found, 0);
    found
}

fn walk(
    root: &Value,
    schema: &Value,
    path: &mut Vec<String>,
    found: &mut Vec<(Vec<String>, FieldRole)>,
    depth: usize,
) {
    // The object models nest a few levels; the bound guards a recursive model.
    if depth > 32 {
        return;
    }
    if let Some(target) = schema.get("$ref").and_then(Value::as_str) {
        if let Some(name) = target.strip_prefix("#/$defs/")
            && let Some(definition) = root.get("$defs").and_then(|defs| defs.get(name))
        {
            walk(root, definition, path, found, depth + 1);
        }
        return;
    }
    for branch in ["anyOf", "oneOf"] {
        if let Some(options) = schema.get(branch).and_then(Value::as_array) {
            for option in options {
                walk(root, option, path, found, depth + 1);
            }
        }
    }
    if let Some(items) = schema.get("items") {
        walk(root, items, path, found, depth + 1);
    }
    if let Some(properties) = schema.get("properties").and_then(Value::as_object) {
        for (name, property) in properties {
            path.push(name.clone());
            if let Some(role) = field_role(property) {
                found.push((path.clone(), role));
            }
            walk(root, property, path, found, depth + 1);
            path.pop();
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    #[test]
    fn roles_read_and_print_as_their_names() {
        for role in FieldRole::ALL {
            assert_eq!(role.as_str().parse::<FieldRole>(), Ok(role));
        }
        assert_eq!(
            "actor".parse::<FieldRole>(),
            Err(UnknownRole("actor".into()))
        );
        assert_eq!(
            field_role(&serde_json::json!({"tide.field.role": "unknown"})),
            None
        );
    }

    /// A schema whose `leaf` sits `wraps` levels down, each level a `kind`:
    /// a `$ref` to a definition, an `anyOf` or `oneOf` option, `items`, or a
    /// property `p`.
    pub(crate) fn nested(kind: &str, wraps: usize, leaf: Value) -> Value {
        let mut defs = serde_json::Map::new();
        let mut schema = leaf;
        for level in (0..wraps).rev() {
            schema = match kind {
                "$ref" => {
                    defs.insert(format!("d{level}"), schema);
                    serde_json::json!({"$ref": format!("#/$defs/d{level}")})
                }
                "anyOf" | "oneOf" => serde_json::json!({ kind: [{"type": "null"}, schema] }),
                "items" => serde_json::json!({"items": schema}),
                _ => serde_json::json!({"properties": {"p": schema}}),
            };
        }
        if let Value::Object(map) = &mut schema {
            map.insert("$defs".to_owned(), Value::Object(defs));
        }
        schema
    }

    #[test]
    fn a_role_prints_as_its_name() {
        // #1614
        assert_eq!(FieldRole::Techniques.to_string(), "techniques");
        assert_eq!(format!("[{}]", FieldRole::Actors), "[actors]");
    }

    #[test]
    fn fields_with_roles_follows_32_levels_down_each_way() {
        // #1614: each way down is one level, and the 32nd is the last read.
        let leaf = || serde_json::json!({"properties": {"x": {"tide.field.role": "actors"}}});
        for kind in ["$ref", "anyOf", "oneOf", "items", "properties"] {
            let path: Vec<String> = if kind == "properties" {
                std::iter::repeat_n("p".to_owned(), 32)
                    .chain(["x".to_owned()])
                    .collect()
            } else {
                vec!["x".to_owned()]
            };
            assert_eq!(
                fields_with_roles(&nested(kind, 32, leaf())),
                [(path, FieldRole::Actors)],
                "{kind}"
            );
            assert_eq!(fields_with_roles(&nested(kind, 33, leaf())), [], "{kind}");
        }
        let cycle = serde_json::json!({"$ref": "#/$defs/d", "$defs": {"d": {"$ref": "#/$defs/d"}}});
        assert_eq!(fields_with_roles(&cycle), []);
    }
}
