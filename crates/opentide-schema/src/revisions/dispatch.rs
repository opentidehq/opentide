//! Dispatch: `metadata.schema` selects the revision, then that revision's
//! conversion and checks run (ADR 0009).
//!
//! The rows are tried in order; the first that holds is the result.
//!
//! | The document | Result |
//! | --- | --- |
//! | the expected family has no object model | [`Rejection::NoModel`] |
//! | `metadata` absent or `null` | [`Rejection::SchemaMissing`] |
//! | `metadata` there and not a mapping | [`Rejection::MetadataNotAMapping`]: an `expected_mapping` error at `metadata` |
//! | `metadata.schema` absent, `null` or an empty string | [`Rejection::SchemaMissing`] |
//! | `metadata.schema` a registered revision of the expected family | [`Selection::Registered`]: that revision's model |
//! | `metadata.schema` another family's registered object revision | [`Rejection::OtherFamily`] |
//! | `metadata.schema` an unregistered revision of the expected family (`rule::7.0`, `Rule::1.1`) | [`Selection::Unknown`]: the family's newest model without the unknown-key check, and an error at `metadata.schema` |
//! | anything else | [`Rejection::Unknown`] |
//!
//! An unknown revision of the expected family is still checked against the
//! family's newest model, so its other findings show, and keeps its error at
//! `metadata.schema`, so the object still fails
//! (`tests/oracle/objects_cases.toml`, `unknown-revision`).

use serde::Serialize;
use vstd::prelude::*;

use super::{Kind, Revision, SchemaId, lookup, newest};
use crate::error::{ErrorKind, ExpectedType, ValueRule, codes};
use crate::from_node::{self, messages};
use crate::node::Document;
use crate::objects::{
    ObjectiveV1_0, ObjectiveV1_1, RuleV1_0, RuleV1_1, ThreatVectorV1_0, ThreatVectorV1_1,
};
use crate::tree::{Node, Value};
use crate::{PathSegment, SchemaError};

/// One Tide object, as the revision its `metadata.schema` names.
#[verus_verify]
#[derive(Debug, Clone, PartialEq)]
pub enum TideObject {
    /// `rule::1.0`.
    RuleV1_0(Box<RuleV1_0>),
    /// `rule::1.1`.
    RuleV1_1(Box<RuleV1_1>),
    /// `threat::1.0`.
    ThreatV1_0(Box<ThreatVectorV1_0>),
    /// `threat::1.1`.
    ThreatV1_1(Box<ThreatVectorV1_1>),
    /// `objective::1.0`.
    ObjectiveV1_0(Box<ObjectiveV1_0>),
    /// `objective::1.1`.
    ObjectiveV1_1(Box<ObjectiveV1_1>),
}

/// What `metadata` is, as far as dispatch asks.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum MetadataShape {
    /// Absent, or `null`.
    Absent,
    /// There, and not a mapping.
    NotAMapping,
    /// A mapping.
    Mapping,
}

/// Everything dispatch reads of a document, as the table of this module's
/// doc asks it: the facts, not the document.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each flag is one column of the table above, which the proof reads as such"
)]
pub(crate) struct Probe {
    /// The family has an object model: its newest revision is an object's.
    pub has_model: bool,
    /// What `metadata` is.
    pub metadata: MetadataShape,
    /// `metadata.schema` is absent, `null` or an empty string.
    pub schema_missing: bool,
    /// The identifier written is in the object registry.
    pub registered: bool,
    /// The identifier is of the expected family: a registered revision's
    /// family, or, for one not registered, the family it parses to (`false`
    /// when it does not parse).
    pub in_family: bool,
}

/// Where dispatch sends a document: the rows of this module's table.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Route {
    /// [`Rejection::NoModel`]: the family has no object model.
    NoModel,
    /// [`Rejection::SchemaMissing`].
    SchemaMissing,
    /// [`Rejection::MetadataNotAMapping`].
    MetadataNotAMapping,
    /// [`Selection::Registered`].
    Registered,
    /// [`Rejection::OtherFamily`].
    OtherFamily,
    /// [`Selection::Unknown`].
    UnknownRevision,
    /// [`Rejection::Unknown`].
    UnknownIdentifier,
}

/// Where `p` goes. Proved: total, and the table's rows, each as its own
/// implication: every row is reached by exactly its facts.
#[verus_spec(r =>
    ensures
        r == table(p),
        !p.has_model ==> r is NoModel,
        p.has_model && p.metadata is Absent ==> r is SchemaMissing,
        p.has_model && p.metadata is NotAMapping ==> r is MetadataNotAMapping,
        p.has_model && p.metadata is Mapping && p.schema_missing ==> r is SchemaMissing,
        p.has_model && p.metadata is Mapping && !p.schema_missing && p.registered && p.in_family
            ==> r is Registered,
        p.has_model && p.metadata is Mapping && !p.schema_missing && p.registered && !p.in_family
            ==> r is OtherFamily,
        p.has_model && p.metadata is Mapping && !p.schema_missing && !p.registered && p.in_family
            ==> r is UnknownRevision,
        p.has_model && p.metadata is Mapping && !p.schema_missing && !p.registered
            && !p.in_family ==> r is UnknownIdentifier,
)]
pub(crate) fn route(p: Probe) -> Route {
    if p.has_model {
        match p.metadata {
            MetadataShape::Absent => Route::SchemaMissing,
            MetadataShape::NotAMapping => Route::MetadataNotAMapping,
            MetadataShape::Mapping => {
                if p.schema_missing {
                    Route::SchemaMissing
                } else if p.registered {
                    if p.in_family {
                        Route::Registered
                    } else {
                        Route::OtherFamily
                    }
                } else if p.in_family {
                    Route::UnknownRevision
                } else {
                    Route::UnknownIdentifier
                }
            }
        }
    } else {
        Route::NoModel
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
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

/// `ThreatVectorV1_1`, opaque to the proofs.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExThreatVectorV1_1(ThreatVectorV1_1);

/// `ObjectiveV1_0`, opaque to the proofs.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExObjectiveV1_0(ObjectiveV1_0);

/// `ObjectiveV1_1`, opaque to the proofs.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExObjectiveV1_1(ObjectiveV1_1);

/// The table of this module's doc, row for row, in the order the rows are
/// tried.
pub(crate) open spec fn table(p: Probe) -> Route {
    if !p.has_model {
        Route::NoModel
    } else if p.metadata is Absent {
        Route::SchemaMissing
    } else if p.metadata is NotAMapping {
        Route::MetadataNotAMapping
    } else if p.schema_missing {
        Route::SchemaMissing
    } else if p.registered {
        if p.in_family {
            Route::Registered
        } else {
            Route::OtherFamily
        }
    } else if p.in_family {
        Route::UnknownRevision
    } else {
        Route::UnknownIdentifier
    }
}

} // verus!

/// The model alone, as `#[serde(untagged)]` writes a newtype variant.
impl Serialize for TideObject {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::RuleV1_0(rule) => rule.serialize(serializer),
            Self::RuleV1_1(rule) => rule.serialize(serializer),
            Self::ThreatV1_0(threat) => threat.serialize(serializer),
            Self::ThreatV1_1(threat) => threat.serialize(serializer),
            Self::ObjectiveV1_0(objective) => objective.serialize(serializer),
            Self::ObjectiveV1_1(objective) => objective.serialize(serializer),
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
            Self::ThreatV1_1(_) => ThreatVectorV1_1::SCHEMA_IDENTIFIER,
            Self::ObjectiveV1_0(_) => ObjectiveV1_0::SCHEMA_IDENTIFIER,
            Self::ObjectiveV1_1(_) => ObjectiveV1_1::SCHEMA_IDENTIFIER,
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
///
/// The document is read into a `Probe`, `route` (proved against the
/// table above) says which row applies, and each row builds its answer.
pub fn select(document: &Document, family: &str) -> Result<Selection, Rejection> {
    let family = family.trim().to_lowercase();
    let newest = newest(&family).filter(|revision| revision.kind == Kind::Object);
    let metadata = document
        .root_node()
        .and_then(|root| root.get("metadata"))
        .filter(|metadata| !matches!(metadata.value(), Value::Null));
    let is_mapping = metadata.is_some_and(|metadata| matches!(metadata.value(), Value::Map(_)));
    let schema = metadata.filter(|_| is_mapping).and_then(|metadata| {
        metadata
            .get("schema")
            .filter(|schema| !matches!(schema.value(), Value::Null) && schema.as_str() != Some(""))
    });
    let written = schema.map(|schema| match schema.value() {
        Value::Str(text) => text.to_owned(),
        _ => schema.to_string(),
    });
    let registered = written
        .as_deref()
        .and_then(lookup)
        .filter(|revision| revision.in_object_registry());
    let in_family = match (&registered, &written) {
        (Some(revision), _) => revision.id().family() == family,
        (None, Some(written)) => SchemaId::parse(written).is_ok_and(|id| id.family() == family),
        (None, None) => false,
    };
    let route = route(Probe {
        has_model: newest.is_some(),
        metadata: match metadata {
            None => MetadataShape::Absent,
            Some(_) if is_mapping => MetadataShape::Mapping,
            Some(_) => MetadataShape::NotAMapping,
        },
        schema_missing: schema.is_none(),
        registered: registered.is_some(),
        in_family,
    });
    match (route, newest, metadata, written, registered) {
        (Route::NoModel, ..) => Err(Rejection::NoModel { family }),
        (Route::MetadataNotAMapping, _, Some(metadata), ..) => Err(Rejection::MetadataNotAMapping(
            Box::new(metadata_type(document, metadata)),
        )),
        (Route::Registered, _, _, _, Some(revision)) => Ok(Selection::Registered(revision)),
        (Route::OtherFamily, _, _, Some(identifier), _) => {
            Err(Rejection::OtherFamily { identifier, family })
        }
        (Route::UnknownRevision, Some(newest), _, Some(written), _) => {
            Ok(Selection::Unknown { written, newest })
        }
        (Route::UnknownIdentifier, _, _, Some(identifier), _) => {
            Err(Rejection::Unknown { identifier })
        }
        (Route::SchemaMissing, ..) => Err(Rejection::SchemaMissing),
        // A route with a value its row needs missing: the probe was built
        // from these same values, so none is (`route_is_the_documented_table`
        // and the unit tests hold the construction; it is not proved).
        _ => {
            debug_assert!(false, "probe/route mismatch");
            Err(Rejection::SchemaMissing)
        }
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
    if let Selection::Unknown { written, newest } = &selection {
        let text = format!(
            "unknown schema identifier: {written:?}; checked against {}, the newest {} \
             revision, without the unknown-key check",
            newest.identifier,
            newest.id().family()
        );
        // The conversion's findings, without the unknown-key check.
        let mut errors = match result {
            Err(errors) => errors,
            Ok(_) => Vec::new(),
        };
        errors.retain(|error| error.kind != ErrorKind::UnknownKey);
        let mut has_schema_error = false;
        for error in &mut errors {
            if error.kind == ErrorKind::InvalidValue(ValueRule::Invalid)
                && error.field_path() == ["metadata", "schema"]
            {
                error.message.clone_from(&text);
                error.context.insert("error".to_owned(), text.clone());
                has_schema_error = true;
            }
        }
        // An unknown revision always fails, by construction: the newest
        // model reports it, and if it did not, this does
        // (`an_unknown_revision_is_checked_against_the_newest_…`).
        if !has_schema_error {
            errors.push(unknown_revision_error(document, &text));
        }
        result = Err(errors);
    }
    Ok(Read { selection, result })
}

/// The error at `metadata.schema` an unknown revision ends with, placed as
/// the conversion places its own.
fn unknown_revision_error(document: &Document, text: &str) -> SchemaError {
    let mut error = SchemaError::new(
        ErrorKind::InvalidValue(ValueRule::Invalid),
        vec![
            PathSegment::Key("metadata".to_owned()),
            PathSegment::Key("schema".to_owned()),
        ],
        text,
    );
    error.context.insert("error".to_owned(), text.to_owned());
    let locator = document.locator();
    let path = error.field_path();
    error.span = locator.span(&path, false);
    error.yaml_line = locator.yaml_line(&path);
    error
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
        ThreatVectorV1_1::SCHEMA_IDENTIFIER => boxed(
            from_node::from_document::<ThreatVectorV1_1>(document),
            TideObject::ThreatV1_1,
        ),
        ObjectiveV1_0::SCHEMA_IDENTIFIER => boxed(
            from_node::from_document::<ObjectiveV1_0>(document),
            TideObject::ObjectiveV1_0,
        ),
        ObjectiveV1_1::SCHEMA_IDENTIFIER => boxed(
            from_node::from_document::<ObjectiveV1_1>(document),
            TideObject::ObjectiveV1_1,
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::node;

    /// The error an unknown revision ends with is placed at
    /// `metadata.schema`: its span is the identifier as written.
    #[test]
    fn the_unknown_revision_error_is_at_metadata_schema() {
        let text = "name: n\nmetadata:\n  uuid: u\n  schema: rule::7.0\n";
        let document = node::load(text).unwrap_or_else(|error| panic!("{error:?}"));
        let error = unknown_revision_error(&document, "checked");
        assert_eq!(error.field_path(), ["metadata", "schema"]);
        assert_eq!(error.kind, ErrorKind::InvalidValue(ValueRule::Invalid));
        assert_eq!(error.message, "checked");
        assert_eq!(error.context["error"], "checked");
        let span = error.span.unwrap_or_else(|| panic!("no span"));
        assert_eq!((span.line, span.column), (4, 11));
        assert_eq!(span.text, "rule::7.0");
        assert!(span.found);
        // 0-based, as the conversion writes it.
        assert_eq!(error.yaml_line, Some(3));
    }
}
