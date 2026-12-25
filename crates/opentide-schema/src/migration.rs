//! Forward migrations between revisions (UC-1.7, #813; ADR 0009).
//!
//! Each family's revisions form a chain, oldest to newest
//! ([`crate::revisions::revisions_of`]). Each edge is a one-step `From` impl
//! (`From<RuleV1_0> for RuleV1_1`), and [`TideObject::step`] takes the one
//! edge out of a revision. [`TideObject::migrate_to`] walks the chain to a
//! target revision, and [`path`] lists the revisions it passes. Migration is
//! in memory.
//!
//! Proved with Verus (#2650, `.agents/skills/verus/SKILL.md`): a step moves
//! forward (the same family, a later version, one step nearer the newest);
//! [`TideObject::walk_to`] and [`TideObject::into_newest`] end, and `Ok(o)`
//! is of the object's family at the target's version; [`chain`], the order
//! of [`path`], is every version of the family within the range, once each,
//! ascending.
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
use crate::objects::{
    ObjectMetadata, ObjectiveBody, ObjectiveBodyV1_1, ObjectiveV1_0, ObjectiveV1_1, RuleMetadata,
    RuleV1_0, RuleV1_1, SignalEntry, ThreatVectorV1_0, ThreatVectorV1_1,
};
use crate::revisions::{REVISIONS, Revision, SchemaId, TideObject, lookup};
use crate::tree::{Builder, Node, NodeRef, Scalar, Value};
use crate::vocab::Version;
use vstd::prelude::*;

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

impl From<ObjectiveV1_0> for ObjectiveV1_1 {
    /// `objective::1.0` to `objective::1.1`: every signal becomes a definition entry; the
    /// metadata is the same but for `schema`, which names the new revision. `metadata.version`
    /// is the instance's content version and stays.
    ///
    /// Nothing else is rewritten, so a definition whose `uuid` is not a UUIDv4, which
    /// `objective::1.0` never checked, moves over as it was and `objective::1.1` reports it as
    /// `invalid_uuid` at `objective.signals[i].uuid`. The migrated object is valid only when
    /// every definition's `uuid` is a UUIDv4.
    fn from(objective: ObjectiveV1_0) -> Self {
        // Every field by name, with no `..`: a field added to either revision
        // fails to compile here until this step says what it becomes.
        let ObjectiveV1_0 {
            name,
            metadata,
            objective,
            references,
        } = objective;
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
        let ObjectiveBody {
            priority,
            r#type,
            description,
            signals,
            composition,
            investment,
            threats,
            mitre_attack,
        } = objective;
        Self {
            name,
            metadata: ObjectMetadata {
                uuid,
                schema_id: Self::SCHEMA_IDENTIFIER.to_owned(),
                version,
                created,
                modified,
                tlp,
                author,
                contributors,
                organisation,
            },
            objective: ObjectiveBodyV1_1 {
                priority,
                r#type,
                description,
                signals: signals.into_iter().map(SignalEntry::Definition).collect(),
                composition,
                investment,
                threats,
                mitre_attack,
            },
            references,
        }
    }
}

/// `rule::1.0` to `rule::1.1`, by its `From` step. Its contract is its
/// type's: a `rule::1.0` model in, a `rule::1.1` model out, which is what
/// [`TideObject::step`]'s contract reads.
#[verus_verify(external_body)]
fn rule_v1_1(rule: Box<RuleV1_0>) -> Box<RuleV1_1> {
    Box::new(RuleV1_1::from(*rule))
}

/// `objective::1.0` to `objective::1.1`, by its `From` step: as [`rule_v1_1`].
#[verus_verify(external_body)]
fn objective_v1_1(objective: Box<ObjectiveV1_0>) -> Box<ObjectiveV1_1> {
    Box::new(ObjectiveV1_1::from(*objective))
}

/// `threat::1.0` to `threat::1.1`, by its `From` step: as [`rule_v1_1`].
#[verus_verify(external_body)]
fn threat_v1_1(threat: Box<ThreatVectorV1_0>) -> Box<ThreatVectorV1_1> {
    Box::new(ThreatVectorV1_1::from(*threat))
}

#[verus_verify]
impl TideObject {
    /// The version of the object's revision, as its identifier writes it
    /// (`rule::1.1` is 1.1).
    #[verus_spec(r => ensures r == self.version_of())]
    pub fn version(&self) -> Version {
        match self {
            Self::RuleV1_0(_) => Version::new(1, 0),
            Self::RuleV1_1(_) | Self::ThreatV1_1(_) | Self::ObjectiveV1_1(_) => Version::new(1, 1),
            Self::ThreatV1_0(_) | Self::ObjectiveV1_0(_) => Version::new(1, 0),
        }
    }

    /// One step forward along the family's chain: `Ok` with the next
    /// revision, or `Err` with the object unchanged when its revision is the
    /// family's newest.
    ///
    /// Proved: a step moves forward. The next revision is of the same
    /// family, at a later version, one step nearer the newest.
    #[verus_spec(r =>
        ensures
            match r {
                Ok(next) => {
                    &&& next.family_of() == self.family_of()
                    &&& self.version_of().key() < next.version_of().key()
                    &&& next.steps_left() < self.steps_left()
                },
                Err(same) => same == self && self.steps_left() == 0,
            },
    )]
    pub fn step(self) -> Result<Self, Self> {
        match self {
            Self::RuleV1_0(rule) => Ok(Self::RuleV1_1(rule_v1_1(rule))),
            Self::ThreatV1_0(threat) => Ok(Self::ThreatV1_1(threat_v1_1(threat))),
            Self::ObjectiveV1_0(objective) => Ok(Self::ObjectiveV1_1(objective_v1_1(objective))),
            newest @ (Self::RuleV1_1(_) | Self::ThreatV1_1(_) | Self::ObjectiveV1_1(_)) => {
                Err(newest)
            }
        }
    }

    /// The object, stepped forward until its revision is at `goal`: `Ok`
    /// there, or `Err` with the object where it stopped, short of `goal`
    /// with no step left, or past it.
    ///
    /// Proved: it ends (each step is one nearer the newest), and `Ok(o)`
    /// is of the object's family at `goal`.
    #[verus_spec(r =>
        ensures
            r matches Ok(o) ==> o.family_of() == self.family_of() && o.version_of() == goal,
            r matches Err(o) ==> o.family_of() == self.family_of() && o.version_of() != goal,
    )]
    pub fn walk_to(self, goal: Version) -> Result<Self, Self> {
        proof_decl! { let ghost family = self.family_of(); }
        let mut current = self;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                family == self.family_of(),
                current.family_of() == family,
            decreases current.steps_left(),
        ))]
        while current.version() < goal {
            proof_decl! { let ghost before = current; }
            current = match current.step() {
                Ok(next) => next,
                Err(stopped) => {
                    proof! { assert(stopped == before); }
                    return Err(stopped);
                }
            };
        }
        if goal < current.version() {
            Err(current)
        } else {
            proof! {
                crate::vocab::lemma_key_identifies(current.version_of(), goal);
            }
            Ok(current)
        }
    }

    /// The object as its family's newest revision: every step, in memory.
    ///
    /// Proved: it ends, at a revision with no step left.
    #[verus_spec(r => ensures r.family_of() == self.family_of(), r.steps_left() == 0)]
    pub fn into_newest(self) -> Self {
        proof_decl! { let ghost family = self.family_of(); }
        let mut current = self;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                family == self.family_of(),
                current.family_of() == family,
            decreases current.steps_left(),
        ))]
        loop {
            proof_decl! { let ghost before = current; }
            match current.step() {
                Ok(next) => current = next,
                Err(newest) => {
                    proof! { assert(newest == before); }
                    return newest;
                }
            }
        }
    }
}

impl TideObject {
    /// The object as the revision `target` names, one step at a time. The
    /// target must be registered, of the same family and not older; its own
    /// revision returns the object as it is.
    ///
    /// The steps are [`TideObject::walk_to`]'s, which is proved to end, and
    /// to give an object of this family at the target's version.
    pub fn migrate_to(self, target: &str) -> Result<Self, MigrationError> {
        let source = registered(self.schema_identifier())?;
        let target = registered(target)?;
        let (_, goal) = check_direction(source, target)?;
        let goal = Version::new(goal.major(), goal.minor());
        // `walk_to` stops short of the goal only where no step leaves (past it, the goal would
        // not be on the family's chain, which a registered target in the family always is): the
        // revision it stopped at is the one with no step. That the branch for the goal being
        // past is unreachable rests on `every_revision_but_the_newest_has_one_step_to_the_next`.
        self.walk_to(goal)
            .map_err(|stopped| MigrationError::NoStep(stopped.schema_identifier().to_owned()))
    }
}

/// The revisions a migration from `source` to `target` passes through, both
/// included, oldest first.
///
/// The order and the range are [`chain`]'s, which is proved: every revision
/// of the family from the source's version to the target's, each once by
/// version, in ascending order.
pub fn path(source: &str, target: &str) -> Result<Vec<&'static Revision>, MigrationError> {
    let source = registered(source)?;
    let target = registered(target)?;
    let (from, to) = check_direction(source, target)?;
    // The family's revisions, with their versions, in the table's order.
    let family: Vec<(Version, &'static Revision)> = REVISIONS
        .iter()
        .filter_map(|revision| {
            let id = SchemaId::parse(revision.identifier).ok()?;
            (id.family() == from.family()).then(|| (Version::new(id.major(), id.minor()), revision))
        })
        .collect();
    let versions: Vec<Version> = family.iter().map(|(version, _)| *version).collect();
    let order = chain(
        &versions,
        Version::new(from.major(), from.minor()),
        Version::new(to.major(), to.minor()),
    );
    Ok(order
        .into_iter()
        .filter_map(|at| family.get(at).map(|(_, revision)| *revision))
        .collect())
}

/// Where in `versions` the oldest version within `from..=to` and above the
/// floor is, if any.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> {
            &&& n < versions@.len()
            &&& within(versions@[n as int], from, to)
            &&& versions@[n as int].key() > floor(last, from)
            &&& forall|j: int|
                0 <= j < versions@.len() && within(#[trigger] versions@[j], from, to)
                    && versions@[j].key() > floor(last, from) ==> versions@[n as int].key()
                    <= versions@[j].key()
        },
        r is None ==> forall|j: int|
            0 <= j < versions@.len() && within(#[trigger] versions@[j], from, to) ==> versions@[j].key()
                <= floor(last, from),
)]
fn oldest_above(
    versions: &[Version],
    from: Version,
    to: Version,
    last: Option<Version>,
) -> Option<usize> {
    let mut next: Option<usize> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= versions@.len(),
            next matches Some(n) ==> n < i && within(versions@[n as int], from, to)
                && versions@[n as int].key() > floor(last, from),
            forall|j: int|
                0 <= j < i && within(#[trigger] versions@[j], from, to) && versions@[j].key()
                    > floor(last, from) ==> (next matches Some(n) && versions@[n as int].key()
                    <= versions@[j].key()),
        decreases versions.len() - i,
    ))]
    while i < versions.len() {
        let version = versions[i];
        let candidate = from <= version
            && version <= to
            && match last {
                Some(last) => version > last,
                None => true,
            };
        if candidate {
            next = match next {
                Some(n) if versions[n] <= version => Some(n),
                _ => Some(i),
            };
        }
        i += 1;
    }
    next
}

/// Where the versions of a family from `from` to `to` are in `versions`,
/// oldest first: the chain a migration walks.
///
/// Proved: every index is one of `versions`; each version is within
/// `from..=to`; the versions ascend strictly; and every version of
/// `versions` within `from..=to` is on the chain (none is skipped).
#[verus_spec(r =>
    ensures
        forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] < versions@.len(),
        forall|k: int|
            0 <= k < r@.len() ==> within(#[trigger] versions@[r@[k] as int], from, to),
        forall|k: int|
            0 <= k < r@.len() - 1 ==> #[trigger] versions@[r@[k] as int].key()
                < versions@[r@[k + 1] as int].key(),
        forall|i: int|
            0 <= i < versions@.len() && within(#[trigger] versions@[i], from, to) ==> exists|k: int|
                0 <= k < r@.len() && #[trigger] versions@[r@[k] as int] == versions@[i],
)]
pub fn chain(versions: &[Version], from: Version, to: Version) -> Vec<usize> {
    let mut order: Vec<usize> = Vec::new();
    // The newest version on the chain so far.
    let mut last: Option<Version> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            forall|k: int| 0 <= k < order@.len() ==> #[trigger] order@[k] < versions@.len(),
            forall|k: int|
                0 <= k < order@.len() ==> within(#[trigger] versions@[order@[k] as int], from, to),
            forall|k: int|
                0 <= k < order@.len() - 1 ==> #[trigger] versions@[order@[k] as int].key()
                    < versions@[order@[k + 1] as int].key(),
            last is None <==> order@.len() == 0,
            last matches Some(v) ==> v == versions@[order@.last() as int],
            forall|i: int|
                0 <= i < versions@.len() && within(#[trigger] versions@[i], from, to)
                    && versions@[i].key() <= floor(last, from) ==> listed(
                    versions@,
                    order@,
                    versions@[i],
                ),
        decreases above(versions@, floor(last, from)),
    ))]
    loop {
        let Some(n) = oldest_above(versions, from, to, last) else {
            proof! {
                assert forall|i: int|
                    0 <= i < versions@.len() && within(#[trigger] versions@[i], from, to) implies exists|k: int|
                    0 <= k < order@.len() && #[trigger] versions@[order@[k] as int] == versions@[i] by {
                    assert(listed(versions@, order@, versions@[i]));
                }
            }
            return order;
        };
        proof_decl! { let ghost before = order@; }
        proof_decl! { let ghost old_floor = floor(last, from); }
        proof! {
            lemma_above(versions@, old_floor, versions@[n as int].key(), n as int);
        }
        order.push(n);
        proof! {
            assert(order@ == before.push(n));
            assert forall|i: int|
                0 <= i < versions@.len() && within(#[trigger] versions@[i], from, to)
                    && versions@[i].key() <= versions@[n as int].key() implies listed(
                versions@,
                order@,
                versions@[i],
            ) by {
                lemma_listed(versions@, before, n, versions@[i]);
                if versions@[i].key() > old_floor {
                    crate::vocab::lemma_key_identifies(versions@[i], versions@[n as int]);
                }
            }
        }
        last = Some(versions[n]);
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

impl TideObject {
    /// The object's family: `rule`, `threat`, `objective`, one number each.
    pub open spec fn family_of(&self) -> int {
        match self {
            Self::RuleV1_0(_) | Self::RuleV1_1(_) => 0,
            Self::ThreatV1_0(_) | Self::ThreatV1_1(_) => 1,
            Self::ObjectiveV1_0(_) | Self::ObjectiveV1_1(_) => 2,
        }
    }

    /// The version of the object's revision.
    pub open spec fn version_of(&self) -> Version {
        match self {
            Self::RuleV1_0(_) => Version { major: 1, minor: 0 },
            Self::RuleV1_1(_) | Self::ThreatV1_1(_) | Self::ObjectiveV1_1(_) => {
                Version { major: 1, minor: 1 }
            },
            Self::ThreatV1_0(_) | Self::ObjectiveV1_0(_) => Version { major: 1, minor: 0 },
        }
    }

    /// How many steps the object's revision is from its family's newest.
    pub open spec fn steps_left(&self) -> nat {
        match self {
            Self::RuleV1_0(_) | Self::ThreatV1_0(_) | Self::ObjectiveV1_0(_) => 1,
            _ => 0,
        }
    }
}

/// How many of `versions` have a key above `floor`.
spec fn above(versions: Seq<Version>, floor: int) -> nat
    decreases versions.len(),
{
    if versions.len() == 0 {
        0
    } else {
        above(versions.drop_last(), floor) + if versions.last().key() > floor {
            1nat
        } else {
            0nat
        }
    }
}

/// A higher floor leaves fewer versions above it, and strictly fewer when
/// one of them is between the two floors.
proof fn lemma_above(versions: Seq<Version>, low: int, high: int, between: int)
    requires
        low <= high,
    ensures
        above(versions, high) <= above(versions, low),
        0 <= between < versions.len() && low < versions[between].key() <= high ==> above(
            versions,
            high,
        ) < above(versions, low),
    decreases versions.len(),
{
    if versions.len() > 0 {
        let rest = versions.drop_last();
        if 0 <= between < versions.len() - 1 {
            assert(rest[between] == versions[between]);
        }
        lemma_above(rest, low, high, between);
    }
}

/// Whether `version` is from `from` to `to`, both included.
pub open spec fn within(version: Version, from: Version, to: Version) -> bool {
    from.key() <= version.key() <= to.key()
}

/// The key every version still to come on a chain is above: the newest one
/// on it so far, or just below `from`.
spec fn floor(last: Option<Version>, from: Version) -> int {
    match last {
        Some(v) => v.key(),
        None => from.key() - 1,
    }
}

/// Whether `version` is at one of `order`'s indices in `versions`.
spec fn listed(versions: Seq<Version>, order: Seq<usize>, version: Version) -> bool {
    exists|k: int| 0 <= k < order.len() && #[trigger] versions[order[k] as int] == version
}

/// Pushing an index keeps every version listed and lists its own.
proof fn lemma_listed(versions: Seq<Version>, order: Seq<usize>, n: usize, version: Version)
    requires
        0 <= n < versions.len(),
    ensures
        listed(versions, order, version) ==> listed(versions, order.push(n), version),
        listed(versions, order.push(n), versions[n as int]),
{
    let pushed = order.push(n);
    assert(pushed[order.len() as int] == n);
    if listed(versions, order, version) {
        let k = choose|k: int|
            0 <= k < order.len() && #[trigger] versions[order[k] as int] == version;
        assert(pushed[k] == order[k]);
    }
}

} // verus!

fn registered(identifier: &str) -> Result<&'static Revision, MigrationError> {
    lookup(identifier).ok_or_else(|| MigrationError::Unregistered(identifier.to_owned()))
}

/// The source's and the target's identifiers, when the target is of the
/// source's family and not older.
fn check_direction(
    source: &Revision,
    target: &Revision,
) -> Result<(SchemaId, SchemaId), MigrationError> {
    let id = |revision: &Revision| {
        SchemaId::parse(revision.identifier)
            .map_err(|_| MigrationError::Unregistered(revision.identifier.to_owned()))
    };
    let (from, to) = (id(source)?, id(target)?);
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
    Ok((from, to))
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

pub mod exclusions;
pub mod expired;
pub mod shared;
pub mod vocab_scope;

#[cfg(test)]
mod tests;
