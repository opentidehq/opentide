//! What `opentide share` knows of a Tide object and of MISP's Event, apart from
//! the command line (UC-4.4b, #834, #1954): the object as sharing reads it
//! ([`document`]), the MISP Event built from it and the galaxy cluster tags it
//! carries ([`event`]), and the current-state ledger
//! `.opentide/states/sharing.jsonl` ([`ledger`]). The calls to MISP are
//! [`crate::misp`]'s.

pub mod document;
pub mod event;
pub mod ledger;

/// The object families sharing knows (`OBJECT_FAMILIES`).
pub const OBJECT_FAMILIES: [&str; 3] = ["threat", "objective", "rule"];
