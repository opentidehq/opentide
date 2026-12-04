//! Dispatch: `metadata.schema` selects the revision, then that revision's
//! conversion and checks run (ADR 0009).
//!
//! | `metadata.schema` | Result |
//! | --- | --- |
//! | absent, `null` or an empty string, or `metadata` absent or `null` | [`Rejection::SchemaMissing`] |
//! | a registered revision of the expected family | [`Selection::Registered`]: that revision's model |
//! | another family's registered object revision | [`Rejection::OtherFamily`] |
//! | an unregistered revision of the expected family (`rule::7.0`, `Rule::1.1`) | [`Selection::Unknown`]: the family's newest model without the unknown-key check, and an error at `metadata.schema` |
//! | anything else | [`Rejection::Unknown`] |
//!
//! An unknown revision of the expected family is still checked against the
//! family's newest model, so its other findings show, and keeps its error at
//! `metadata.schema`, so the object still fails
//! (`tests/oracle/objects_cases.toml`, `unknown-revision`).

#![cfg_attr(
    verus_keep_ghost,
    expect(
        missing_docs,
        reason = "Verus adds an undocumented accessor for each enum variant's field"
    )
)]

use serde::Serialize;
use vstd::prelude::*;

use super::{Kind, Revision, SchemaId, lookup, newest};
use crate::error::{ErrorKind, ExpectedType, ValueRule, codes};
use crate::from_node::{self, messages};
use crate::node::Document;
use crate::objects::{ObjectiveV1_0, RuleV1_0, RuleV1_1, ThreatVectorV1_0};
use crate::tree::{Node, Value};
use crate::{PathSegment, SchemaError};

verus! {

// The models are plain data to the proofs: what a step does to a revision
// (`crate::migration`) never looks inside one.
/// `RuleV1_0`, opaque to the proofs.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRuleV1_0(RuleV1_0);

/// `RuleV1_1`, opaque to the proofs.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRuleV1_1(RuleV1_1);

/// `ThreatVectorV1_0`, opaque to the proofs.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExThreatVectorV1_0(ThreatVectorV1_0);

/// `ObjectiveV1_0`, opaque to the proofs.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExObjectiveV1_0(ObjectiveV1_0);

/// One Tide object, as the revision its `metadata.schema` names.
#[derive(Debug, Clone, PartialEq)]
pub enum TideObject {
    /// `rule::1.0`.
    RuleV1_0(Box<RuleV1_0>),
    /// `rule::1.1`.
    RuleV1_1(Box<RuleV1_1>),
    /// `threat::1.0`.
    ThreatV1_0(Box<ThreatVectorV1_0>),
    /// `objective::1.0`.
    ObjectiveV1_0(Box<ObjectiveV1_0>),
}

} // verus!

/// The model alone, as `#[serde(untagged)]` writes a newtype variant.
impl Serialize for TideObject {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::RuleV1_0(rule) => rule.serialize(serializer),
            Self::RuleV1_1(rule) => rule.serialize(serializer),
            Self::ThreatV1_0(threat) => threat.serialize(serializer),
            Self::ObjectiveV1_0(objective) => objective.serialize(serializer),
        }
    }
}

impl TideObject {
    /// The revision's identifier.
    pub fn schema_identifier(&self) -> &'static str {
        match self {
            Self::RuleV1_0(_) => RuleV1_0::SCHEMA_IDENTIFIER,
            Self::RuleV1_1(_) => RuleV1_1::SCHEMA_IDENTIFIER,
            Self::ThreatV1_0(_) => ThreatVectorV1_0::SCHEMA_IDENTIFIER,
            Self::ObjectiveV1_0(_) => ObjectiveV1_0::SCHEMA_IDENTIFIER,
        }
    }

    /// The revision, from the registry.
    #[expect(
        clippy::expect_used,
        reason = "every variant's identifier is registered: revisions::tests::every_object_revision_has_a_struct_and_every_struct_a_revision"
    )]
    pub fn revision(&self) -> &'static Revision {
        lookup(self.schema_identifier()).expect("a registered revision")
    }
}

/// Which revision checks a document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Selection {
    /// `metadata.schema` names this registered revision.
    Registered(&'static Revision),
    /// `metadata.schema` names a revision of the expected family that the
    /// registry does not hold: the family's newest revision checks it, without
    /// the unknown-key check.
    Unknown {
        /// The identifier as written.
        written: String,
        /// The family's newest revision.
        newest: &'static Revision,
    },
}

impl Selection {
    /// The revision whose model runs.
    pub fn revision(&self) -> &'static Revision {
        match self {
            Self::Registered(revision)
            | Self::Unknown {
                newest: revision, ..
            } => revision,
        }
    }
}

/// Why no model ran: the loader's verdict, before any conversion.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum Rejection {
    /// No `metadata.schema` (`SchemaMissingError`, `schema_missing`).
    #[error("missing metadata.schema on object")]
    SchemaMissing,
    /// `metadata` is not a mapping: an `expected_mapping` error at `metadata`, with
    /// its span.
    #[error("{}", .0.message)]
    MetadataNotAMapping(Box<SchemaError>),
    /// A registered object revision of another family.
    #[error("{identifier:?} is not a {family} schema identifier")]
    OtherFamily {
        /// The identifier as written.
        identifier: String,
        /// The family expected.
        family: String,
    },
    /// An identifier that is neither registered nor a revision of the expected
    /// family. The message quotes it in double quotes whatever it holds: a
    /// string as written, a boolean or number as YAML 1.2 reads it, a list as
    /// `[...]` and a mapping as `{...}` (`identifier-quoting` in
    /// `tests/oracle/objects_cases.toml`).
    #[error("unknown schema identifier: {identifier:?}")]
    Unknown {
        /// The identifier as written.
        identifier: String,
    },
    /// The expected family has no object model.
    #[error("no registered schema for family {family:?}")]
    NoModel {
        /// The family asked for.
        family: String,
    },
}

impl Rejection {
    /// The CLI's diagnostic code.
    pub fn code(&self) -> &'static str {
        match self {
            Self::SchemaMissing => codes::SCHEMA_MISSING,
            _ => codes::SCHEMA_VALIDATION,
        }
    }
}

/// A document read through the registry: the revision that checked it, and
/// the object or every error.
#[derive(Debug, Clone, PartialEq)]
pub struct Read {
    /// The revision that checked it.
    pub selection: Selection,
    /// The object, or every error, placed.
    pub result: Result<TideObject, Vec<SchemaError>>,
}

/// The revision `metadata.schema` selects for an object of `family`
/// (`rule`, `threat`, `objective`).
pub fn select(document: &Document, family: &str) -> Result<Selection, Rejection> {
    let family = family.trim().to_lowercase();
    let Some(newest) = newest(&family).filter(|revision| revision.kind == Kind::Object) else {
        return Err(Rejection::NoModel { family });
    };
    let metadata = document
        .root_node()
        .and_then(|root| root.get("metadata"))
        .filter(|metadata| !matches!(metadata.value(), Value::Null));
    let Some(metadata) = metadata else {
        return Err(Rejection::SchemaMissing);
    };
    if !matches!(metadata.value(), Value::Map(_)) {
        return Err(Rejection::MetadataNotAMapping(Box::new(metadata_type(
            document, metadata,
        ))));
    }
    let Some(schema) = metadata
        .get("schema")
        .filter(|schema| !matches!(schema.value(), Value::Null) && schema.as_str() != Some(""))
    else {
        return Err(Rejection::SchemaMissing);
    };
    let written = match schema.value() {
        Value::Str(text) => text.to_owned(),
        _ => schema.to_string(),
    };
    if let Some(revision) = lookup(&written).filter(|revision| revision.in_object_registry()) {
        return if revision.id().family() == family {
            Ok(Selection::Registered(revision))
        } else {
            Err(Rejection::OtherFamily {
                identifier: written,
                family,
            })
        };
    }
    match SchemaId::parse(&written) {
        Ok(id) if id.family() == family => Ok(Selection::Unknown { written, newest }),
        _ => Err(Rejection::Unknown {
            identifier: written,
        }),
    }
}

/// The `expected_mapping` error at `metadata`, placed as the conversion places one.
fn metadata_type(document: &Document, metadata: Node<'_>) -> SchemaError {
    let mut error = SchemaError::new(
        ErrorKind::InvalidType(ExpectedType::Mapping),
        vec![PathSegment::Key("metadata".to_owned())],
        messages::DICT_TYPE,
    );
    error.input = metadata.as_str().map(str::to_owned);
    let locator = document.locator();
    let path = error.field_path();
    error.span = locator.span(&path, false);
    error.yaml_line = locator.yaml_line(&path);
    error
}

/// Reads `document` as an object of `family`: [`select`], then the selected
/// revision's conversion. For [`Selection::Unknown`], the newest revision's
/// conversion runs, its unknown-key errors are dropped, and the error at
/// `metadata.schema` says which revision checked the object.
pub fn read(document: &Document, family: &str) -> Result<Read, Rejection> {
    let selection = select(document, family)?;
    let mut result = convert(selection.revision(), document)?;
    if let Selection::Unknown { written, newest } = &selection
        && let Err(errors) = &mut result
    {
        errors.retain(|error| error.kind != ErrorKind::UnknownKey);
        for error in errors.iter_mut() {
            if error.kind == ErrorKind::InvalidValue(ValueRule::Invalid)
                && error.field_path() == ["metadata", "schema"]
            {
                let text = format!(
                    "unknown schema identifier: {written:?}; checked against {}, the newest {} \
                     revision, without the unknown-key check",
                    newest.identifier,
                    newest.id().family()
                );
                error.message.clone_from(&text);
                error.context.insert("error".to_owned(), text);
            }
        }
    }
    Ok(Read { selection, result })
}

/// The conversion of one registered object revision.
fn convert(
    revision: &'static Revision,
    document: &Document,
) -> Result<Result<TideObject, Vec<SchemaError>>, Rejection> {
    fn boxed<T>(
        result: Result<T, Vec<SchemaError>>,
        wrap: fn(Box<T>) -> TideObject,
    ) -> Result<TideObject, Vec<SchemaError>> {
        result.map(|value| wrap(Box::new(value)))
    }
    Ok(match revision.identifier {
        ThreatVectorV1_0::SCHEMA_IDENTIFIER => boxed(
            from_node::from_document::<ThreatVectorV1_0>(document),
            TideObject::ThreatV1_0,
        ),
        ObjectiveV1_0::SCHEMA_IDENTIFIER => boxed(
            from_node::from_document::<ObjectiveV1_0>(document),
            TideObject::ObjectiveV1_0,
        ),
        RuleV1_0::SCHEMA_IDENTIFIER => boxed(
            from_node::from_document::<RuleV1_0>(document),
            TideObject::RuleV1_0,
        ),
        RuleV1_1::SCHEMA_IDENTIFIER => boxed(
            from_node::from_document::<RuleV1_1>(document),
            TideObject::RuleV1_1,
        ),
        _ => {
            return Err(Rejection::NoModel {
                family: revision.id().family().to_owned(),
            });
        }
    })
}
