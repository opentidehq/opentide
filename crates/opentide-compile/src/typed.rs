//! A platform block read by the model `opentide validate` checks it with
//! (#1951): the typed `*Config` of `opentide-schema`, through the same
//! conversion (`FromNode`), so a refusal reads as `validate`'s `schema`
//! finding does.

use std::borrow::Cow;

use opentide_schema::from_node::Context;
use opentide_schema::tree::{BuildError, Builder, Node, NodeRef, Scalar};
use opentide_schema::{ErrorKind, FromNode, SchemaError};
use serde::de::DeserializeOwned;

use crate::json::Json;
use crate::rule::CompileError;

/// What to do about a block the model refuses.
pub(crate) const REFUSED_HINT: &str =
    "run `opentide validate` and fix what its schema check reports on this block";

/// A string the block sets, not empty: a missing key and `""` are none.
pub(crate) fn set(value: Option<&String>) -> Option<&str> {
    value.map(String::as_str).filter(|text| !text.is_empty())
}

/// `block`, the rule's `configurations.<platform>`, read by the model `T`.
///
/// A refusal names the field path the rule wrote and the model's reason
/// (`configurations.sentinel.alert: missing required field`) for every fault of the
/// block's shape, at the first one's field, as `compile_failed` for
/// `display`.
///
/// Only the block's shape is refused (a missing field, an unknown key, a
/// wrong type, a value outside a closed set). A block whose only faults are
/// values a field's or the block's own check refuses ([`is_field_check`]: a
/// duration, an ATT&CK id, a named check's constraint) is read with serde,
/// which runs no check, and the compile deals with those values as it always
/// has; `validate` reports them. Serde reads the block's text, not
/// `serde_json::Value`, so an `IndexMap` keeps its keys' order. When serde
/// cannot read it either, the block is refused with the model's findings.
///
/// A named check that refuses the block stops the model's conversion of its
/// fields, so a fault of their shape would hide behind the check's finding.
/// The fields are converted again without the model's checks
/// ([`Context::without_model_checks`]), and the refusal names every shape
/// fault that conversion finds, not the check's.
///
/// The block is the one the deploy sends (`modifiers::rule_for_tenant` may
/// have changed it), so it is read from the rule's JSON, not its node.
///
/// Its `status` is read first as the routing and the change lists read it
/// ([`with_status_text`]): a number is its text in every model's `status`,
/// and so in every platform's (#3149).
pub(crate) fn read_block<T>(block: &Json, platform: &str, display: &str) -> Result<T, CompileError>
where
    T: FromNode + DeserializeOwned,
{
    let block = &*with_status_text(block);
    // A JSON value always makes a tree (its keys are strings); were it not
    // to, the compile fails with the builder's reason, never a panic.
    let node =
        json_node(block).map_err(|error| CompileError::failed(display, &error.to_string()))?;
    let (config, errors) = convert::<T>(node.node(), platform, Context::new());
    if let (Some(config), true) = (config, errors.is_empty()) {
        return Ok(config);
    }
    let (_, unchecked) = convert::<T>(node.node(), platform, Context::without_model_checks());
    let mut shape: Vec<&SchemaError> = unchecked
        .iter()
        .filter(|error| !is_field_check(error))
        .collect();
    for error in errors.iter().filter(|error| !is_field_check(error)) {
        if !shape
            .iter()
            .any(|known| known.to_string() == error.to_string())
        {
            shape.push(error);
        }
    }
    if shape.is_empty()
        && let Ok(config) = serde_json::from_str(&block.to_compact())
    {
        return Ok(config);
    }
    // The model's findings name the fields, as `validate` does: the shape
    // faults, or, when serde cannot read a block that has none, every one.
    let errors: Vec<&SchemaError> = if shape.is_empty() {
        errors.iter().collect()
    } else {
        shape
    };
    let field = errors
        .first()
        .map(|error| error.field_path())
        .unwrap_or_default();
    let field: Vec<&str> = field.iter().map(String::as_str).collect();
    let reasons: Vec<String> = errors.iter().map(ToString::to_string).collect();
    let mut error = CompileError::failed(display, &reasons.join("; "));
    error.hint = Some(REFUSED_HINT.to_owned());
    Err(error.at(&field))
}

/// `block` with its `status` as [`crate::deploy::status`] reads it, the one
/// status reading of the routing, the change lists and the compiles (#3149):
/// a number (`status: 1`) is its text (`"1"`), as a status `deployment.toml`
/// names `"1"` is written in YAML. The models'
/// `status` is a string, as the schema says; this is the one place a
/// compile's model is handed the status the plan read, so no platform reads
/// it on its own. Anything else is as written: a string; a boolean, a list
/// or a mapping, and an empty or missing status, which the model refuses at
/// the field as `validate` does (a boolean is no status name a YAML writer
/// means: `status: true` is refused, and `deploy::status` reads it as none).
/// Also the status `preview::config_dump` hands the model.
pub(crate) fn with_status_text(block: &Json) -> Cow<'_, Json> {
    let Json::Object(members) = block else {
        return Cow::Borrowed(block);
    };
    match (members.get("status"), crate::deploy::status(block)) {
        (Some(Json::Int(_) | Json::UInt(_) | Json::Float(_)), Some(text)) => {
            let mut members = members.clone();
            members.insert("status".into(), Json::Str(text));
            Cow::Owned(Json::Object(members))
        }
        _ => Cow::Borrowed(block),
    }
}

/// `node`, the block at `configurations.<platform>`, converted by the model
/// `T` in `cx`, with the errors the conversion found.
fn convert<T: FromNode>(
    node: Node<'_>,
    platform: &str,
    mut cx: Context,
) -> (Option<T>, Vec<SchemaError>) {
    let config = cx.at_key("configurations", |cx| {
        cx.at_key(platform, |cx| T::from_node(node, cx))
    });
    (config, cx.into_errors())
}

/// Whether the model refused a value a field's or the block's own check
/// reads (a duration, an ATT&CK id, a named check's constraint), not the
/// block's shape: a missing or unknown key, a type, a value outside a closed
/// set.
pub(crate) fn is_field_check(error: &SchemaError) -> bool {
    match error.kind {
        ErrorKind::InvalidValue(_) => !error.kind.refuses_a_closed_set(),
        ErrorKind::Constraint(_) => true,
        _ => false,
    }
}

/// A JSON value as a node without positions, for the model's conversion. A
/// rule's JSON comes from its YAML, whose loader refuses an integer past
/// `i64`, so a `UInt` does not occur; it would read as a float.
///
/// # Errors
///
/// None in practice: a JSON value's keys are strings, so the builder always
/// makes a tree.
pub(crate) fn json_node(value: &Json) -> Result<NodeRef, BuildError> {
    let mut builder = Builder::new();
    write_json(&mut builder, value);
    builder.finish()
}

/// Writes `value` into `builder` as the next node, without positions.
pub(crate) fn write_json(builder: &mut Builder, value: &Json) {
    match value {
        Json::Null => {
            builder.scalar(Scalar::Null);
        }
        Json::Bool(flag) => {
            builder.scalar(Scalar::Bool(*flag));
        }
        Json::Int(integer) => {
            builder.scalar(Scalar::Int(*integer));
        }
        #[expect(
            clippy::cast_precision_loss,
            reason = "a rule read from YAML holds no integer past i64; a node has no wider integer"
        )]
        Json::UInt(integer) => {
            builder.scalar(Scalar::Float(*integer as f64));
        }
        Json::Float(float) => {
            builder.scalar(Scalar::Float(*float));
        }
        Json::Str(text) => {
            builder.scalar(Scalar::Str(text));
        }
        Json::Array(items) => {
            builder.seq();
            for item in items {
                write_json(builder, item);
            }
            builder.end();
        }
        Json::Object(members) => {
            builder.map();
            for (key, item) in members {
                builder.scalar(Scalar::Str(key));
                write_json(builder, item);
            }
            builder.end();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::set;

    /// A text the block sets is one that is there and not empty.
    #[test]
    fn a_missing_and_an_empty_text_are_not_set() {
        assert_eq!(set(None), None);
        assert_eq!(set(Some(&String::new())), None);
        assert_eq!(set(Some(&"é".to_owned())), Some("é"));
        assert_eq!(set(Some(&" ".to_owned())), Some(" "));
    }
}
