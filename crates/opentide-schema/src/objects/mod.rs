//! The Tide object models (UC-1.3, #809): metadata, references, the rule's
//! response, the threat vector (`threat::1.0`), the detection objective
//! (`objective::1.0`), the detection rule (`rule::1.0`, `rule::1.1`) and an
//! organisation's Falco macro or list (`falco::1.0`, draft), with their
//! validators.
//!
//! Each model follows ADR 0001: its field names, serialised names, order,
//! optional and defaulted fields, closure and `tide.*` keys are the
//! revision's contract, which only a new revision changes, and each doc
//! comment is the field's description in the JSON Schema it derives. The
//! structural conversion ([`crate::from_node`]) reads a file
//! with every error placed; garde ([`garde::Validate`]) checks a value built
//! in memory. The validators both run are in [`checks`].
//!
//! The rule's platform blocks (UC-1.4) are [`platform`]'s.

pub mod any;
pub mod checks;
pub mod falco;
pub mod fields;
pub mod metadata;
pub mod objective;
pub mod platform;
pub mod response;
pub mod role;
pub mod rule;
pub mod threat;

pub use any::Any;
pub use falco::{FalcoDefinition, FalcoDefinitionV1_0};
pub use metadata::{ObjectMetadata, ObjectReferences, Organisation, RuleMetadata, Version};
pub use objective::{
    DetectionExample, DetectionSignal, ExternalDetector, Objective, ObjectiveBody,
    ObjectiveComposition, ObjectiveV1_0, SignalData,
};
pub use response::{ResponseProcedure, ResponseSearch, RuleResponse};
pub use role::FieldRole;
pub use rule::{Rule, RuleConfigurations, RuleV1_0, RuleV1_1};
pub use threat::{Killchain, ThreatActor, ThreatBody, ThreatVector, ThreatVectorV1_0};

#[cfg(test)]
mod table;
#[cfg(test)]
mod tests;
