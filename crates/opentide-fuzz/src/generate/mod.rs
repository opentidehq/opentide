//! Generators for Tide objects and configuration trees (#2774).
//!
//! The targets of the Tide area draw their input from here, and so do the
//! lint, fixes and index targets of #2775: each generator reads its choices
//! from an [`arbitrary::Unstructured`] through [`Draw`], builds a value as an
//! [`opentide_core::json::Json`] tree, and renders it as the text a user
//! writes (YAML for objects, TOML for configuration).
//!
//! - [`objects`]: a rule (both revisions, with a block for any of the 14
//!   platforms), a threat vector or a detection objective. Roughly 80% are
//!   valid (they read, with no finding, through the models); the rest have
//!   one field wrong ([`fault`]).
//! - [`config`]: a configuration folder (`deployment.toml`, `sharing.toml`,
//!   `visibility.toml`, `paths.toml`, `lint.toml`, a file for each
//!   platform): tenants, modifiers, deploy strategies, environment
//!   references and Elastic stacks, with the same one-field-wrong rate.
//! - [`exclusions`]: the entries of a rule's blocks and of `exclusions.toml`, with the same
//!   one-thing-wrong rate (#5470).
//! - [`vocab`]: a vocabulary document and the versions its keys name.
//! - [`query`]: queries of KQL and SPL, drawn from the engines' catalogs (#2769).
//! - [`workspace`]: a Tide workspace in memory: objects with the references
//!   between them drawn over the whole set, a configuration folder, a
//!   `lint.toml`, and files that are not objects (#2775).
//! - [`inflight`]: the inflight id records of pull-request staging, and the
//!   states, facts and writes that act on them (#4502).
//! - [`alias`]: a chain of anchored lists that repeat one another through aliases, the
//!   document a loader has to hold to a budget (#1927).
//! - [`render`]: JSON tree to YAML (every scalar style) and to TOML.
//!
//! Every generator is a pure function of its bytes. Running out of bytes is
//! not an error: the choices that are left take their first option, so a
//! short input is a small, plain object.

pub mod alias;
pub mod choose;
pub mod config;
pub mod draw;
pub mod exclusions;
pub mod fault;
pub mod inflight;
pub mod objects;
pub mod pools;
pub mod query;
pub mod render;
pub mod splunk_macros;
pub mod sysdig;
pub mod sysdig_falco;
pub mod vocab;
pub mod workspace;

pub use draw::Draw;
