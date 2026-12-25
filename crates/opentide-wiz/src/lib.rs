//! Verus: out of scope (rule 4): the module list; each module says its own.
//!
//! Wiz Defend (`platform::wiz::1.0`): the decisions of deploy and validation, I/O-free and
//! proved with Verus, as the spec's Verification section asks.
//!
//! - [`filter`]: the typed check of `filters` against the catalogue (V4);
//! - [`origin`] and [`never`], walked by [`scope`]: the warnings of a path whose source
//!   the filter does not name (V9) and of a filter that never matches (V10);
//! - [`marker`]: the staging marker, the description's last line (V1);
//! - [`staging`]: create, adopt or refuse, from one full listing (V2);
//! - [`exclusion`]: exclusions compiled into the rule's own filters (V3);
//! - [`path`]: the class and tokens of a raw record path (V7);
//! - [`regex`]: the class and tokens of a regular expression (V8).
//!
//! [`check_filters`] and [`exclusion_json`] read and write [`Json`]; they hold no decision.
// Verus refuses a loop's `verus_spec` on the stable build without it, so only a Verus run
// turns the feature on (verus skill, "Exec code in `verus_spec` style").
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

pub mod catalog;
mod catalog_model;
pub mod cidr;
pub mod exclusion;
pub mod filter;
pub mod marker;
mod names;
pub mod never;
pub mod origin;
pub mod path;
pub mod regex;
pub mod scope;
pub mod staging;
pub mod time;
pub mod token;
mod transport;

pub use transport::{Problem, check_filters, exclusion_json};

#[doc(no_inline)]
pub use opentide_core::json::Json;
