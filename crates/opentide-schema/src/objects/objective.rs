//! Detection objective (DOM) models, schemas `objective::1.0` and
//! `objective::1.1`.
//!
//! `objective::1.1` is `objective::1.0` plus one signal shape: an entry of
//! `objective.signals` is either a definition ([`DetectionSignal`], unchanged)
//! or a binding ([`SignalBinding`], `reuse` naming a signal another objective
//! defines). [`SignalEntry`] is the union.

use garde::Validate;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

use crate::FromNode;
use crate::error::{ErrorKind, PathSegment};
use crate::from_node::Context;
use crate::objects::metadata::{ObjectMetadata, ObjectReferences};
use crate::pins::Pins;
use crate::revision::revisions;
use crate::tree::{Node, Value};

/// A signal's data availability and requirements (`SignalData`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "SignalData", description = "")]
#[from_node(model = "SignalData")]
pub struct SignalData {
    /// Data availability level.
    #[garde(skip)]
    pub availability: String,
    /// Data source requirements.
    #[garde(skip)]
    pub requirements: String,
    /// Log source names from the workspace `visibility.toml`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("tide.config.visibility.logsource-names" = true))]
    #[garde(skip)]
    pub logsources: Option<Vec<String>>,
}

/// An external detector reference (`ExternalDetector`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "ExternalDetector", description = "")]
#[from_node(model = "ExternalDetector")]
pub struct ExternalDetector {
    /// Detector name.
    #[garde(skip)]
    pub name: String,
    /// Technology identifier.
    #[garde(skip)]
    pub technology: String,
    /// Detector description.
    #[schemars(extend("tide.template.multiline" = true))]
    #[garde(skip)]
    pub description: String,
    /// Reference URL.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("format" = "uri"))]
    #[garde(skip)]
    pub link: Option<String>,
}

/// An example query (`DetectionExample`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "DetectionExample", description = "")]
#[from_node(model = "DetectionExample")]
pub struct DetectionExample {
    /// Example description.
    #[schemars(extend("tide.template.multiline" = true))]
    #[garde(skip)]
    pub description: String,
    /// Example URL.
    #[schemars(extend("format" = "uri"))]
    #[garde(skip)]
    pub link: String,
    /// Query language.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub language: Option<String>,
    /// Example query text.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("tide.template.multiline" = true))]
    #[garde(skip)]
    pub query: Option<String>,
}

/// Nested detection signal within a detection objective.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "DetectionSignal")]
#[from_node(model = "DetectionSignal")]
pub struct DetectionSignal {
    /// Signal name.
    #[garde(skip)]
    pub name: String,
    /// Signal UUID.
    #[garde(skip)]
    pub uuid: String,
    /// Signal description.
    #[schemars(extend("tide.template.multiline" = true))]
    #[garde(skip)]
    pub description: String,
    /// Alert severity vocabulary (`alert_severity::1.0`).
    #[schemars(extend("tide.vocab" = "alert_severity"))]
    #[garde(skip)]
    pub severity: String,
    /// Data availability and requirements.
    #[garde(dive)]
    pub data: SignalData,
    /// Detection methodology vocabulary.
    #[schemars(extend("tide.vocab" = true))]
    #[garde(skip)]
    pub methodology: String,
    // Scoped: the same entity name appears under two stages (Account, User,
    // Email, Token, Authentication, Permissions and API Call), so a host
    // account and a cloud account stay apart.
    /// Signal entity vocabulary values, stage-scoped (`signal.entities::1.0`; e.g. `Host::Process`,
    /// `Cloud::Account`).
    #[schemars(extend("tide.vocab" = true, "tide.vocab.scoped" = true))]
    #[garde(skip)]
    pub entities: Vec<String>,
    // Strict (`StrictInt`), so validation and the editor schema (`type:
    // integer`) refuse the same values: no quoted numbers or booleans.
    /// Implementation effort of the signal, a score from `1` (lowest) to `10` (highest). Values
    /// SHOULD be within that range. Not a vocabulary term.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub effort: Option<i64>,
    /// External detector references.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub detectors: Option<Vec<ExternalDetector>>,
    /// Example queries.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub examples: Option<Vec<DetectionExample>>,
    /// Parent signal UUID.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub parent: Option<String>,
}

/// How an objective's signals compose (`ObjectiveComposition`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "ObjectiveComposition", description = "")]
#[from_node(model = "ObjectiveComposition")]
pub struct ObjectiveComposition {
    /// Detection composition strategy vocabulary.
    #[garde(skip)]
    pub strategy: String,
    /// How signals compose.
    #[schemars(extend("tide.template.multiline" = true))]
    #[garde(skip)]
    pub description: String,
}

/// A binding: a signal entry that reuses a signal another objective defines
/// (`SignalBinding`, `objective::1.1`).
///
/// It has no name, description, severity or data of its own: those are the
/// definition's. The value is any string here; the model's checks hold it to a
/// UUIDv4.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "SignalBinding")]
#[from_node(model = "SignalBinding")]
pub struct SignalBinding {
    /// Signal UUID of a definition in the workspace library
    #[garde(skip)]
    pub reuse: String,
}

/// An entry of `objective.signals` on `objective::1.1`: a definition or a
/// binding, never both.
///
/// Read by key: a mapping with a `reuse` key is a binding, a mapping with any
/// definition field is a definition, and a mapping with neither (`{}`) or with
/// both is `signal_entry_mixed`. A value that is not a mapping is read as a
/// definition, which it fails to be.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate)]
#[serde(untagged)]
#[garde(context(Pins))]
#[schemars(rename = "SignalEntry")]
#[cfg_attr(
    target_pointer_width = "64",
    expect(
        clippy::large_enum_variant,
        reason = "on 64-bit targets (wasm32's pointers halve the gap, so the lint is quiet there): the variants are the public shape (`SignalEntry::Definition(DetectionSignal)`) the workspace's other crates read; an objective holds a few entries, so the size gap costs nothing"
    )
)]
pub enum SignalEntry {
    /// A signal this objective defines (and owns).
    Definition(#[garde(dive)] DetectionSignal),
    /// A signal another objective defines, named by its UUID.
    Binding(#[garde(dive)] SignalBinding),
}

/// The keys a binding must not carry beside `reuse`: a definition's.
pub const DEFINITION_KEYS: &[&str] = &[
    "name",
    "uuid",
    "description",
    "severity",
    "methodology",
    "entities",
    "data",
    "effort",
    "detectors",
    "examples",
    "parent",
];

/// The error code of a binding that also carries definition fields.
pub const SIGNAL_ENTRY_MIXED: &str = "signal_entry_mixed";

/// The codes an objective reports as its own, which fail `validate`'s `schema` check
/// ([`super::platform::constraint_codes`]). `invalid_uuid` is the `uuid-format` check's.
pub const CONSTRAINT_CODES: [&str; 1] = [SIGNAL_ENTRY_MIXED];

impl SignalEntry {
    /// The definition, when the entry is one.
    #[must_use]
    pub fn definition(&self) -> Option<&DetectionSignal> {
        match self {
            Self::Definition(signal) => Some(signal),
            Self::Binding(_) => None,
        }
    }

    /// The binding, when the entry is one.
    #[must_use]
    pub fn binding(&self) -> Option<&SignalBinding> {
        match self {
            Self::Definition(_) => None,
            Self::Binding(binding) => Some(binding),
        }
    }

    /// The signal UUID as written: a definition's `uuid`, a binding's
    /// `reuse`.
    #[must_use]
    pub fn signal_uuid(&self) -> &str {
        match self {
            Self::Definition(signal) => &signal.uuid,
            Self::Binding(binding) => &binding.reuse,
        }
    }
}

impl From<DetectionSignal> for SignalEntry {
    fn from(signal: DetectionSignal) -> Self {
        Self::Definition(signal)
    }
}

impl From<SignalBinding> for SignalEntry {
    fn from(binding: SignalBinding) -> Self {
        Self::Binding(binding)
    }
}

impl FromNode for SignalEntry {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        if !matches!(node.value(), Value::Map(_)) {
            return DetectionSignal::from_node(node, cx).map(Self::Definition);
        }
        let carried: Vec<&str> = node
            .entries()
            .into_iter()
            .flatten()
            .filter_map(|entry| entry.key.as_str())
            .filter(|key| DEFINITION_KEYS.contains(key))
            .collect();
        if node.get("reuse").is_none() {
            if carried.is_empty() {
                // Neither a binding nor a definition: no key says which it is.
                cx.error(
                    ErrorKind::Constraint(SIGNAL_ENTRY_MIXED),
                    "a signal entry is a definition or a binding: it has neither `reuse` nor a \
                     definition field",
                    node,
                );
                return None;
            }
            return Self::definition_from(node, cx);
        }
        if !carried.is_empty() {
            cx.error_with(
                ErrorKind::Constraint(SIGNAL_ENTRY_MIXED),
                format!(
                    "a signal entry is a definition or a binding, not both: `reuse` cannot be \
                     combined with {}",
                    carried
                        .iter()
                        .map(|key| format!("`{key}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                node,
                &[("fields", carried.join(", "))],
            );
            return None;
        }
        // An unknown key on the entry is the model's error, and no later code is reported for it.
        let before = cx.error_count();
        let binding = SignalBinding::from_node(node, cx)?;
        if cx.error_count() != before {
            return None;
        }
        if !opentide_core::ids::is_v4(&binding.reuse) {
            let reuse = node.get("reuse")?;
            report_invalid_uuid(cx, "reuse", reuse, &binding.reuse);
            return None;
        }
        Some(Self::Binding(binding))
    }
}

impl SignalEntry {
    /// A definition, whose `uuid` must be a UUIDv4 on `objective::1.1`. The uuid finding and the
    /// definition's own are independent: both are reported.
    fn definition_from(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let mut ok = true;
        if let Some(uuid) = node.get("uuid")
            && let Some(text) = uuid.as_str()
            && !opentide_core::ids::is_v4(text)
        {
            report_invalid_uuid(cx, "uuid", uuid, text);
            ok = false;
        }
        let definition = DetectionSignal::from_node(node, cx)?;
        ok.then_some(Self::Definition(definition))
    }
}

/// `invalid_uuid` at `key` of the entry being read.
fn report_invalid_uuid(cx: &mut Context, key: &str, node: Node<'_>, value: &str) {
    cx.at(PathSegment::Key(key.to_owned()), |cx| {
        cx.error_with(
            ErrorKind::Constraint(opentide_core::codes::INVALID_UUID),
            format!("UUID {} is not a valid UUIDv4", crate::vocab::quote(value)),
            node,
            &[("value", value.to_owned())],
        );
    });
}

revisions! {
    shared [
        {
            /// Priority level.
            #[garde(skip)]
            pub priority: String,
            /// Detection type vocabulary.
            #[garde(skip)]
            pub r#type: String,
            /// Objective narrative.
            #[schemars(extend("tide.template.multiline" = true))]
            #[garde(skip)]
            pub description: String,
        }
        {
            /// Composition strategy and description.
            #[garde(dive)]
            pub composition: ObjectiveComposition,
            /// Investment level.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[garde(skip)]
            pub investment: Option<String>,
            /// Threat vector UUIDs.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[garde(skip)]
            pub threats: Option<Vec<String>>,
            /// ATT&CK technique ids (`att&ck::1.2`).
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[schemars(extend("tide.vocab" = true, "tide.field.role" = "techniques"))]
            #[garde(skip)]
            pub mitre_attack: Option<Vec<String>>,
        }
    ]

    /// The detection objective body (`ObjectiveBody`).
    #[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[schemars(rename = "ObjectiveBody", description = "")]
    #[from_node(model = "ObjectiveBody")]
    pub struct ObjectiveBody {
        @0,
        /// Detection signals. At least one.
        #[garde(dive)]
        pub signals: Vec<DetectionSignal>,
        @1,
    }

    /// The detection objective body of `objective::1.1` (`ObjectiveBody_v1_1`): `signals` entries
    /// are definitions or bindings.
    #[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[schemars(rename = "ObjectiveBody_v1_1", description = "")]
    #[from_node(model = "ObjectiveBody_v1_1")]
    pub struct ObjectiveBodyV1_1 {
        @0,
        /// Detection signals: definitions and bindings (`reuse`), in composition order. At least
        /// one.
        #[garde(dive)]
        pub signals: Vec<SignalEntry>,
        @1,
    }
}

revisions! {
    shared [
        {
            /// Objective display name.
            #[garde(skip)]
            pub name: String,
            /// Object metadata: identifier, schema, version, dates and TLP.
            #[schemars(extend("tide.template.spacer" = true))]
            #[garde(dive)]
            pub metadata: ObjectMetadata,
        }
        {
            /// External and internal references.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[garde(dive)]
            pub references: Option<ObjectReferences>,
        }
    ]

    /// Code-first detection objective model.
    #[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[schemars(rename = "DetectionObjective")]
    #[from_node(model = "DetectionObjective")]
    pub struct ObjectiveV1_0 {
        @0,
        /// Detection objective body.
        #[garde(dive)]
        pub objective: ObjectiveBody,
        @1,
    }

    /// Detection objective schema `objective::1.1`: `objective.signals` entries are definitions
    /// or bindings.
    #[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[schemars(rename = "DetectionObjective_v1_1")]
    #[from_node(model = "DetectionObjective_v1_1")]
    pub struct ObjectiveV1_1 {
        @0,
        /// Detection objective body.
        #[garde(dive)]
        pub objective: ObjectiveBodyV1_1,
        @1,
    }
}

/// The newest objective revision.
pub type Objective = ObjectiveV1_1;

impl ObjectiveV1_0 {
    /// The revision's schema identifier.
    pub const SCHEMA_IDENTIFIER: &'static str = "objective::1.0";
}

impl ObjectiveV1_1 {
    /// The revision's schema identifier.
    pub const SCHEMA_IDENTIFIER: &'static str = "objective::1.1";

    /// The signals this objective defines (and owns), in order.
    pub fn definitions(&self) -> impl Iterator<Item = &DetectionSignal> {
        self.objective.definitions()
    }

    /// The bindings this objective holds, in order.
    pub fn bindings(&self) -> impl Iterator<Item = &SignalBinding> {
        self.objective.bindings()
    }

    /// The entries' UUIDs as written, in composition order: a definition's `uuid`, a binding's
    /// `reuse`. Nothing is resolved and a repeated UUID is kept: the workspace's effective signals
    /// (resolved and de-duplicated) are the index's.
    pub fn signal_uuids(&self) -> Vec<&str> {
        self.objective.signal_uuids()
    }
}

impl ObjectiveBodyV1_1 {
    /// The signals this body defines, in order.
    pub fn definitions(&self) -> impl Iterator<Item = &DetectionSignal> {
        self.signals.iter().filter_map(SignalEntry::definition)
    }

    /// The bindings this body holds, in order.
    pub fn bindings(&self) -> impl Iterator<Item = &SignalBinding> {
        self.signals.iter().filter_map(SignalEntry::binding)
    }

    /// The UUID of each entry as written, in order.
    pub fn signal_uuids(&self) -> Vec<&str> {
        self.signals.iter().map(SignalEntry::signal_uuid).collect()
    }
}

impl ObjectiveV1_0 {
    /// The signals this objective defines, in order.
    pub fn definitions(&self) -> impl Iterator<Item = &DetectionSignal> {
        self.objective.signals.iter()
    }

    /// The UUID of each signal, in order: `objective::1.0` has no bindings.
    pub fn signal_uuids(&self) -> Vec<&str> {
        self.objective
            .signals
            .iter()
            .map(|signal| signal.uuid.as_str())
            .collect()
    }
}
