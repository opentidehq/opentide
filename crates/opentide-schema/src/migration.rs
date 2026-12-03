//! Forward migrations between revisions (UC-1.7, #813; ADR 0009).
//!
//! Each family's revisions form a chain, oldest to newest
//! ([`crate::revisions::revisions_of`]). Each edge is a one-step `From` impl
//! (`From<RuleV1_0> for RuleV1_1`), and [`TideObject::step`] takes the one
//! edge out of a revision. [`TideObject::migrate_to`] walks the chain to a
//! target revision, and [`path`] lists the revisions it passes. Migration is
//! in memory.
//!
//! A migrated object carries its new revision's identifier in
//! `metadata.schema`; [`stamp_schema_identifier`] sets it on an untyped
//! document.
//!
//! No command runs these steps yet: nothing outside this module calls
//! [`TideObject::migrate_to`] or [`TideObject::into_newest`]. `opentide
//! migrate` changes files with span-based text edits of its own
//! ([`vocab_scope`], UC-3.5).

use crate::node::Mark;
use crate::objects::{ObjectMetadata, RuleMetadata, RuleV1_0, RuleV1_1};
use crate::revisions::{Revision, SchemaId, TideObject, lookup, revisions_of};
use crate::tree::{Builder, Node, NodeRef, Scalar, Value};

/// Why a migration cannot run.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum MigrationError {
    /// The identifier names no registered revision.
    #[error("unknown schema identifier: {0:?}")]
    Unregistered(String),
    /// Source and target are of different families.
    #[error("cannot migrate across families: {source_id:?} -> {target:?}")]
    CrossFamily {
        /// The source revision.
        source_id: String,
        /// The target revision.
        target: String,
    },
    /// The target is older than the source.
    #[error("cannot migrate backwards: {source_id:?} -> {target:?}")]
    Backwards {
        /// The source revision.
        source_id: String,
        /// The target revision.
        target: String,
    },
    /// No step leaves a revision older than the target.
    #[error("no migration registered from {0}")]
    NoStep(String),
}

impl From<RuleV1_0> for RuleV1_1 {
    /// `rule::1.0` to `rule::1.1`: the metadata gains the optional
    /// `reviewed`, left unset; every other field is the same.
    fn from(rule: RuleV1_0) -> Self {
        // Every field by name, with no `..`: a field added to either revision
        // fails to compile here until this step says what it becomes.
        let RuleV1_0 {
            name,
            metadata,
            description,
            status,
            severity,
            techniques,
            platforms,
            references,
            detection_model,
            response,
            configurations,
            file,
        } = rule;
        let ObjectMetadata {
            uuid,
            schema_id: _,
            version,
            created,
            modified,
            tlp,
            author,
            contributors,
            organisation,
        } = metadata;
        Self {
            name,
            metadata: RuleMetadata {
                uuid,
                schema_id: Self::SCHEMA_IDENTIFIER.to_owned(),
                version,
                created,
                modified,
                tlp,
                author,
                contributors,
                organisation,
                reviewed: None,
            },
            description,
            status,
            severity,
            techniques,
            platforms,
            references,
            detection_model,
            response,
            configurations,
            file,
        }
    }
}

impl TideObject {
    /// One step forward along the family's chain: `Ok` with the next
    /// revision, or `Err` with the object unchanged when its revision is the
    /// family's newest.
    pub fn step(self) -> Result<Self, Self> {
        match self {
            Self::RuleV1_0(rule) => Ok(Self::RuleV1_1(Box::new(RuleV1_1::from(*rule)))),
            newest @ (Self::RuleV1_1(_) | Self::ThreatV1_0(_) | Self::ObjectiveV1_0(_)) => {
                Err(newest)
            }
        }
    }

    /// The object as the revision `target` names, one step at a time. The
    /// target must be registered, of the same family and not older; its own
    /// revision returns the object as it is.
    pub fn migrate_to(self, target: &str) -> Result<Self, MigrationError> {
        let source = self.revision();
        let target = registered(target)?;
        check_direction(source, target)?;
        let goal = target.id();
        let mut current = self;
        while current.revision().id() < goal {
            let from = current.schema_identifier();
            current = current
                .step()
                .map_err(|_| MigrationError::NoStep(from.to_owned()))?;
        }
        if current.revision().id() == goal {
            Ok(current)
        } else {
            Err(MigrationError::NoStep(source.identifier.to_owned()))
        }
    }

    /// The object as its family's newest revision: every step, in memory.
    pub fn into_newest(self) -> Self {
        let mut current = self;
        loop {
            match current.step() {
                Ok(next) => current = next,
                Err(newest) => return newest,
            }
        }
    }
}

/// The revisions a migration from `source` to `target` passes through, both
/// included.
pub fn path(source: &str, target: &str) -> Result<Vec<&'static Revision>, MigrationError> {
    let source = registered(source)?;
    let target = registered(target)?;
    check_direction(source, target)?;
    let (from, to) = (source.id(), target.id());
    Ok(revisions_of(from.family())
        .into_iter()
        .filter(|revision| {
            let id = revision.id();
            from <= id && id <= to
        })
        .collect())
}

fn registered(identifier: &str) -> Result<&'static Revision, MigrationError> {
    lookup(identifier).ok_or_else(|| MigrationError::Unregistered(identifier.to_owned()))
}

fn check_direction(source: &Revision, target: &Revision) -> Result<(), MigrationError> {
    let (from, to): (SchemaId, SchemaId) = (source.id(), target.id());
    if from.family() != to.family() {
        return Err(MigrationError::CrossFamily {
            source_id: source.identifier.to_owned(),
            target: target.identifier.to_owned(),
        });
    }
    if from > to {
        return Err(MigrationError::Backwards {
            source_id: source.identifier.to_owned(),
            target: target.identifier.to_owned(),
        });
    }
    Ok(())
}

/// `root` with `metadata.schema` set to `schema_id`: an empty identifier
/// changes nothing; a `metadata` mapping keeps its other keys and their
/// order, `schema` staying where it was or coming last; any other
/// `metadata` becomes `{schema: <id>}` in its place, and a missing one is
/// added last. A root that is not a mapping is returned as it is: it has no
/// `metadata` to set.
pub fn stamp_schema_identifier(root: Node<'_>, schema_id: &str) -> NodeRef {
    let Value::Map(entries) = root.value() else {
        return root.to_ref();
    };
    if schema_id.is_empty() {
        return root.to_ref();
    }
    let mut builder = Builder::new();
    builder.at(root.start()).map();
    let mut has_metadata = false;
    for entry in entries {
        builder.graft(entry.key);
        if has_metadata || entry.key.as_str() != Some("metadata") {
            builder.graft(entry.value);
            continue;
        }
        has_metadata = true;
        let metadata = entry.value;
        builder.at(metadata.start()).map();
        let mut has_schema = false;
        for field in metadata.entries().unwrap_or_default() {
            builder.graft(field.key);
            if !has_schema && field.key.as_str() == Some("schema") {
                has_schema = true;
                builder.at(Mark::default()).scalar(Scalar::Str(schema_id));
            } else {
                builder.graft(field.value);
            }
        }
        if !has_schema {
            schema_entry(&mut builder, schema_id);
        }
        builder.at(metadata.end()).end();
    }
    if !has_metadata {
        builder
            .at(Mark::default())
            .scalar(Scalar::Str("metadata"))
            .map();
        schema_entry(&mut builder, schema_id);
        builder.at(Mark::default()).end();
    }
    builder.at(root.end()).end();
    // Keys and values alternate in each mapping, so the builder makes a tree.
    builder.finish().unwrap_or_else(|_| root.to_ref())
}

/// `schema: <schema_id>`, at no position.
fn schema_entry(builder: &mut Builder, schema_id: &str) {
    builder
        .at(Mark::default())
        .scalar(Scalar::Str("schema"))
        .scalar(Scalar::Str(schema_id));
}

pub mod vocab_scope;

#[cfg(test)]
mod tests;
