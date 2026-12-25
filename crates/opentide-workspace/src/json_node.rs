//! An ordered JSON value ([`Json`]) as the node tree the models read: what a
//! block's exclusions, or a whole block, are converted through.
//!
//! Verus: out of scope (rule 3): one builder call for each kind of value

use opentide_core::json::Json;
use opentide_schema::tree::{BuildError, Builder, NodeRef, Scalar};

/// A JSON value as a node without positions, for the model's conversion. A
/// rule's JSON comes from its YAML, whose loader refuses an integer past
/// `i64`, so a `UInt` does not occur; it would read as a float.
///
/// # Errors
///
/// None in practice: a JSON value's keys are strings, so the builder always
/// makes a tree.
pub fn json_node(value: &Json) -> Result<NodeRef, BuildError> {
    let mut builder = Builder::new();
    write_json(&mut builder, value);
    builder.finish()
}

/// Writes `value` into `builder` as the next node, without positions.
pub fn write_json(builder: &mut Builder, value: &Json) {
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
