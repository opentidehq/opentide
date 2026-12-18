//! Threat vector (TVM) models, schemas `threat::1.0` and `threat::1.1`.
//!
//! `threat::1.1` is `threat::1.0` with one pin moved: `threat.chaining` is
//! `chaining_relations::2.0`, which renames the misspelled relation `preceeds` to `precedes`.

use garde::Validate;
use indexmap::IndexMap;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

use crate::FromNode;
use crate::objects::checks;
use crate::objects::metadata::{ObjectMetadata, ObjectReferences};
use crate::pins::Pins;
use crate::revision::revisions;

/// One attributed actor on a threat vector (the ``actors`` vocabulary).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "ThreatActor")]
#[from_node(model = "ThreatActor")]
pub struct ThreatActor {
    /// Scoped `actors::1.0` value: `att&ck::<id>` or `misp::<id>`.
    #[schemars(extend("tide.vocab" = "actors", "tide.vocab.scoped" = true))]
    #[garde(skip)]
    pub name: String,
    /// Optional sighting note or date.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("tide.template.multiline" = true))]
    #[garde(skip)]
    pub sighting: Option<String>,
    /// Optional actor reference URLs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub references: Option<Vec<String>>,
}

/// `killchain: str | list[str]`: one kill chain stage or several.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, FromNode)]
#[serde(untagged)]
#[from_node(union)]
pub enum Killchain {
    /// One stage.
    #[schemars(description = "")]
    One(String),
    /// Several stages.
    #[schemars(description = "")]
    Many(Vec<String>),
}

/// The threat assessment body (`ThreatBody`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "ThreatBody", description = "")]
#[from_node(model = "ThreatBody")]
pub struct ThreatBody {
    /// Narrative description.
    #[schemars(extend("tide.template.multiline" = true))]
    #[garde(skip)]
    pub description: String,
    /// Threat severity vocabulary (`severity::1.0`).
    #[schemars(extend("tide.vocab" = true))]
    #[garde(skip)]
    pub severity: String,
    /// Impact vocabulary names (`impact::1.0`); non-empty.
    #[schemars(extend("tide.vocab" = true))]
    #[from_node(
        before = "crate::from_node::require_vocab_list",
        with = "checks::vocab_names"
    )]
    #[garde(length(min = 1), inner(custom(checks::garde_single_vocab_name)))]
    pub impact: Vec<String>,
    /// Leverage vocabulary names (`leverage::1.0`); non-empty.
    #[schemars(extend("tide.vocab" = true))]
    #[from_node(
        before = "crate::from_node::require_vocab_list",
        with = "checks::vocab_names"
    )]
    #[garde(length(min = 1), inner(custom(checks::garde_single_vocab_name)))]
    pub leverage: Vec<String>,
    /// Viability vocabulary (`viability::1.0`).
    #[schemars(extend("tide.vocab" = true))]
    #[garde(skip)]
    pub viability: String,
    /// Explanatory narrative about where/how the threat operates.
    #[garde(skip)]
    pub terrain: String,
    // `surface` keys are grouped by stage and the same key name appears under
    // two stages (VPN, Wireless and Industrial are each both Infrastructure
    // and Protocol): scoped, so every value is reachable.
    /// Threat surface vocabulary values (`surface::1.0`).
    #[schemars(extend("tide.vocab" = true, "tide.vocab.scoped" = true))]
    #[garde(skip)]
    pub surface: Vec<String>,
    /// MITRE ATT&CK technique ids (`att&ck::1.2`).
    #[schemars(extend("tide.vocab" = true, "tide.field.role" = "techniques"))]
    #[garde(skip)]
    pub mitre_attack: Vec<String>,
    /// Threat actors attributed to this vector.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("tide.field.role" = "actors"))]
    #[garde(dive)]
    pub actors: Option<Vec<ThreatActor>>,
    /// Kill chain stage(s).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("tide.vocab" = true))]
    #[garde(skip)]
    pub killchain: Option<Killchain>,
    /// Vector chaining relationships.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub chaining: Option<Vec<IndexMap<String, String>>>,
    /// CVE identifiers the threat exploits (`CVE-2024-3400`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(title = "CVE")]
    #[garde(skip)]
    pub cve: Option<Vec<String>>,
}

revisions! {
    shared [
        {
            /// Threat vector display name.
            #[garde(skip)]
            pub name: String,
            /// Criticality vocabulary value.
            #[schemars(extend("tide.vocab" = true))]
            #[garde(skip)]
            pub criticality: String,
            /// Object metadata: identifier, schema, version, dates and TLP.
            #[schemars(extend("tide.template.spacer" = true))]
            #[garde(dive)]
            pub metadata: ObjectMetadata,
            /// Threat assessment body.
            #[garde(dive)]
            pub threat: ThreatBody,
            /// External and internal references.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[garde(dive)]
            pub references: Option<ObjectReferences>,
        }
    ]

    /// Code-first threat vector model (replaces raw TVM dict entries).
    #[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[schemars(rename = "ThreatVector")]
    #[from_node(model = "ThreatVector")]
    pub struct ThreatVectorV1_0 {
        @0,
    }

    /// Threat vector schema `threat::1.1`: the same object as `threat::1.0`, whose
    /// `threat.chaining` relations are `chaining_relations::2.0` (`sequence::precedes`; the
    /// misspelling `preceeds` is removed).
    #[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[schemars(rename = "ThreatVector_v1_1")]
    #[from_node(model = "ThreatVector_v1_1")]
    pub struct ThreatVectorV1_1 {
        @0,
    }
}

/// The newest threat vector revision.
pub type ThreatVector = ThreatVectorV1_1;

impl ThreatVectorV1_0 {
    /// The revision's schema identifier.
    pub const SCHEMA_IDENTIFIER: &'static str = "threat::1.0";
}

impl ThreatVectorV1_1 {
    /// The revision's schema identifier.
    pub const SCHEMA_IDENTIFIER: &'static str = "threat::1.1";
}

/// Chaining relations `chaining_relations::1.0` has and `chaining_relations::2.0` removes, each with
/// its replacement: `preceeds` was a misspelling of `precedes`. Valid on `threat::1.0`, deprecated
/// there, and unknown on `threat::1.1`.
pub const DEPRECATED_CHAINING_RELATIONS: [(&str, &str); 1] = [("preceeds", "precedes")];

/// The replacement of a deprecated chaining relation, written bare or with its stage
/// (`preceeds`, `sequence::preceeds`), keeping the stage as written: `precedes`,
/// `sequence::precedes`. `None` for any other value, and for a relation that is not deprecated.
///
/// The name is compared ignoring ASCII case, as the Chains view reads a relation; the
/// replacement is the vocabulary's spelling.
#[must_use]
pub fn replacement_chaining_relation(relation: &str) -> Option<String> {
    let (stage, name) = match relation.rsplit_once("::") {
        Some((stage, name)) => (Some(stage), name),
        None => (None, relation),
    };
    let (_, replacement) = DEPRECATED_CHAINING_RELATIONS
        .iter()
        .find(|(old, _)| old.eq_ignore_ascii_case(name.trim()))?;
    Some(match stage {
        Some(stage) => format!("{stage}::{replacement}"),
        None => (*replacement).to_owned(),
    })
}

impl From<ThreatVectorV1_0> for ThreatVectorV1_1 {
    /// `threat::1.0` to `threat::1.1`: `metadata.schema` names the new revision and every
    /// chaining relation `chaining_relations::2.0` renames is rewritten (`preceeds` to
    /// `precedes`, `sequence::preceeds` to `sequence::precedes`: the stage stays as written).
    /// Nothing else changes; `metadata.version` is the instance's content version and stays.
    fn from(threat: ThreatVectorV1_0) -> Self {
        // Every field by name, with no `..`: a field added to either revision
        // fails to compile here until this step says what it becomes.
        let ThreatVectorV1_0 {
            name,
            criticality,
            metadata,
            threat,
            references,
        } = threat;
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
        let ThreatBody {
            description,
            severity,
            impact,
            leverage,
            viability,
            terrain,
            surface,
            mitre_attack,
            actors,
            killchain,
            chaining,
            cve,
        } = threat;
        let chaining = chaining.map(|entries| {
            entries
                .into_iter()
                .map(|mut entry| {
                    if let Some(relation) = entry.get_mut("relation")
                        && let Some(replacement) = replacement_chaining_relation(relation)
                    {
                        *relation = replacement;
                    }
                    entry
                })
                .collect()
        });
        Self {
            name,
            criticality,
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
            threat: ThreatBody {
                description,
                severity,
                impact,
                leverage,
                viability,
                terrain,
                surface,
                mitre_attack,
                actors,
                killchain,
                chaining,
                cve,
            },
            references,
        }
    }
}
