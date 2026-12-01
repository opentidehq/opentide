//! What `opentide share` knows of a Tide object and of MISP's Event, apart from
//! the command line (UC-4.4b, #834, #1954): the object as sharing reads it
//! ([`document`]), the MISP Event built from it and the galaxy cluster tags it
//! carries ([`event`]), the current-state ledger
//! `.opentide/states/sharing.jsonl` ([`ledger`]), a destination's block
//! ([`config`]) and the engine that pushes, previews, reports and retracts
//! ([`engine`]). The calls to MISP are [`crate::misp`]'s; the command line
//! checks the options, loads `sharing.toml` and prints the result.

pub mod config;
pub mod document;
pub mod engine;
pub mod event;
pub mod ledger;

/// The object families sharing knows (`OBJECT_FAMILIES`).
pub const OBJECT_FAMILIES: [&str; 3] = ["threat", "objective", "rule"];
/// The TLP ceiling's order (`TLP_ORDER`).
pub const TLP_ORDER: [&str; 5] = ["clear", "green", "amber", "amber+strict", "red"];

/// The share subcommand a run is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// `share push` (and `share`).
    Push,
    /// `share preview`.
    Preview,
    /// `share status`.
    Status,
    /// `share retract`.
    Retract,
    /// `share targets`.
    Targets,
}
