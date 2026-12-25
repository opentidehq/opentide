//! The revision registry (UC-1.7, #813; ADR 0009): every schema revision
//! opentide reads, which struct reads it, what happens with a revision the
//! registry does not hold, and the newest revision of each family.
//!
//! - [`SchemaId`]: `family::major.minor`, normalised and ordered
//!   by family, then major, then minor.
//! - [`REVISIONS`]: the Tide objects (`rule::1.0`, `rule::1.1`,
//!   `objective::1.0`, `objective::1.1`, `threat::1.0`, `threat::1.1`), the visibility file
//!   (`visibility::1.0`), one block per platform (`platform::<id>::1.0`) and
//!   the MISP sharing block (`sharing::misp::1.0`); [`lookup`] and [`newest`]
//!   answer from it, the newest being what `new` and the templates write.
//! - [`dispatch`]: `metadata.schema` first, then that revision's conversion
//!   and checks. A revision of the expected family that the registry does not
//!   hold is checked against the family's newest revision without the
//!   unknown-key check, and keeps its finding at `metadata.schema`.
//!
//! The forward migrations between revisions are [`crate::migration`]'s.

pub mod dispatch;
mod id;

#[cfg(test)]
mod tests;

use vstd::prelude::*;

use crate::vocab::Version;

pub use dispatch::{Read, Rejection, Selection, TideObject, read, select};
pub use id::{SchemaId, SchemaIdError};

/// What a revision describes, and so where its identifier is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Kind {
    /// A Tide object file (`objects/**/*.yaml`), selected by its
    /// `metadata.schema`.
    Object,
    /// A configuration file registered beside the objects
    /// (`visibility.toml`, `visibility::1.0`); its model is
    /// [`crate::configuration`]'s.
    Configuration,
    /// A rule's platform block (`configurations.<platform>`), selected by the
    /// block's key; its models are UC-1.4's (#810).
    Platform,
    /// A sharing connector block (`[[misp]]` in `sharing.toml`); its model is
    /// [`crate::configuration::models::MispIntegration`].
    Sharing,
}

/// One registered revision.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Revision {
    /// The identifier, as files write it: `rule::1.1`.
    pub identifier: &'static str,
    /// What it describes.
    pub kind: Kind,
    /// The model's class name (`DetectionRule_v1_1`): the JSON Schema's
    /// title, and the Python class the SDK exposes.
    pub model: &'static str,
}

impl Revision {
    /// The identifier, parsed.
    #[expect(
        clippy::expect_used,
        reason = "every identifier of REVISIONS parses: revisions::tests::every_registered_identifier_parses_and_prints_back"
    )]
    pub fn id(&self) -> SchemaId {
        SchemaId::parse(self.identifier).expect("a registered identifier parses")
    }

    /// Whether the object registry holds it: the identifiers
    /// `metadata.schema` accepts, [`crate::objects::checks::REGISTERED`].
    pub fn in_object_registry(&self) -> bool {
        matches!(self.kind, Kind::Object | Kind::Configuration)
    }
}

const fn revision(identifier: &'static str, kind: Kind, model: &'static str) -> Revision {
    Revision {
        identifier,
        kind,
        model,
    }
}

/// Every revision, by family and then by version: the one table the
/// registry, the dispatch and the migration chain read.
pub const REVISIONS: &[Revision] = &[
    revision("objective::1.0", Kind::Object, "DetectionObjective"),
    revision("objective::1.1", Kind::Object, "DetectionObjective_v1_1"),
    revision(
        "platform::bitdefender::1.0",
        Kind::Platform,
        "BitdefenderConfig",
    ),
    revision(
        "platform::carbon_black_cloud::1.0",
        Kind::Platform,
        "CarbonBlackConfig",
    ),
    revision(
        "platform::crowdstrike::1.0",
        Kind::Platform,
        "CrowdstrikeConfig",
    ),
    revision("platform::datadog::1.0", Kind::Platform, "DatadogConfig"),
    revision("platform::elastic::1.0", Kind::Platform, "ElasticConfig"),
    revision("platform::exabeam::1.0", Kind::Platform, "ExabeamConfig"),
    revision(
        "platform::google_secops::1.0",
        Kind::Platform,
        "GoogleSecopsConfig",
    ),
    revision("platform::graylog::1.0", Kind::Platform, "GraylogConfig"),
    revision(
        "platform::harfanglab::1.0",
        Kind::Platform,
        "HarfangLabConfig",
    ),
    revision(
        "platform::microsoft_defender::1.0",
        Kind::Platform,
        "MicrosoftDefenderConfig",
    ),
    revision("platform::rapid7::1.0", Kind::Platform, "Rapid7Config"),
    revision("platform::sentinel::1.0", Kind::Platform, "SentinelConfig"),
    revision(
        "platform::sentinel_one::1.0",
        Kind::Platform,
        "SentinelOneConfig",
    ),
    revision("platform::splunk::1.0", Kind::Platform, "SplunkConfig"),
    revision("platform::sysdig::1.0", Kind::Platform, "SysdigConfig"),
    revision("platform::sysdig::1.1", Kind::Platform, "SysdigConfig"),
    revision("rule::1.0", Kind::Object, "DetectionRule"),
    revision("rule::1.1", Kind::Object, "DetectionRule_v1_1"),
    revision("sharing::misp::1.0", Kind::Sharing, "MispIntegration"),
    revision("threat::1.0", Kind::Object, "ThreatVector"),
    revision("threat::1.1", Kind::Object, "ThreatVector_v1_1"),
    revision("visibility::1.0", Kind::Configuration, "VisibilityConfig"),
];

/// The revision an identifier names, written exactly as registered
/// (`schema_registry.resolve_model`: `Rule::1.0` and `rule::1` are not
/// registered identifiers).
pub fn lookup(identifier: &str) -> Option<&'static Revision> {
    REVISIONS
        .iter()
        .find(|revision| revision.identifier == identifier)
}

/// A family's revisions, oldest first. The family is normalised as
/// [`SchemaId`] normalises it.
pub fn revisions_of(family: &str) -> Vec<&'static Revision> {
    let family = family.trim().to_lowercase();
    let mut revisions: Vec<&'static Revision> = REVISIONS
        .iter()
        .filter(|revision| revision.id().family() == family)
        .collect();
    revisions.sort_by_key(|revision| revision.id());
    revisions
}

/// The index of the greatest of `versions`, the last one if several are
/// equal (as a stable sort and a `pop` choose), `None` for none.
///
/// Proved: it is in range, nothing is greater, and nothing after it is equal.
#[verus_spec(r =>
    ensures
        (versions@.len() == 0) == (r is None),
        r matches Some(i) ==> {
            &&& i < versions@.len()
            &&& forall|j: int| 0 <= j < versions@.len() ==> #[trigger] versions@[j].key()
                <= versions@[i as int].key()
            &&& forall|j: int| i < j < versions@.len() ==> #[trigger] versions@[j].key()
                < versions@[i as int].key()
        },
)]
pub(crate) fn newest_index(versions: &[Version]) -> Option<usize> {
    if versions.is_empty() {
        return None;
    }
    let mut best = 0;
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < versions@.len(),
            1 <= i <= versions@.len(),
            best < i,
            forall|j: int| 0 <= j < i ==> #[trigger] versions@[j].key() <= versions@[best as int].key(),
            forall|j: int| best < j < i ==> #[trigger] versions@[j].key() < versions@[best as int].key(),
        decreases versions.len() - i,
    ))]
    while i < versions.len() {
        if versions[best] <= versions[i] {
            best = i;
        }
        i += 1;
    }
    Some(best)
}

/// A family's newest revision (`schema_registry.latest_identifier`): what
/// `new` and the templates write, and what an unknown revision of the family
/// is checked against: the one of the greatest version, `newest_index`
/// (proved).
pub fn newest(family: &str) -> Option<&'static Revision> {
    let family = family.trim().to_lowercase();
    let mut of_family: Vec<&'static Revision> = Vec::new();
    let mut versions: Vec<Version> = Vec::new();
    for revision in REVISIONS {
        let id = revision.id();
        if id.family() == family {
            of_family.push(revision);
            versions.push(Version::new(id.major(), id.minor()));
        }
    }
    newest_index(&versions).and_then(|index| of_family.get(index).copied())
}

/// The families, each once, sorted.
pub fn families() -> Vec<String> {
    let mut families: Vec<String> = REVISIONS
        .iter()
        .map(|revision| revision.id().family().to_owned())
        .collect();
    families.sort();
    families.dedup();
    families
}
