//! The detection MIR: the one language every detection query lowers to
//! (opentidehq/specifications, `specs/mir.md`; RFC 0045, #4515).
//!
//! The crate is proved in full. Every function is checked by Verus against
//! `opentide-semantics`, the formal definition; nothing here is assumed or
//! left out; and what a proof must take as given of the standard library is
//! in `opentide-spec` and `opentide-real`.
//!
//! So far it reads JSON: [`read_text`] gives the value a text writes, as RFC
//! 8259 and the specification say, or the place where it is wrong.
//!
//! Verus: out of scope (rule 1): the list of the modules; every function is in them, and proved
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![expect(
    clippy::collapsible_if,
    clippy::collapsible_match,
    reason = "Verus reads no `let` in a condition of several"
)]
#![expect(
    clippy::large_enum_variant,
    reason = "a module has few parts, and a box would be one more thing to prove through"
)]

mod address;
mod alert;
mod check;
mod constant;
mod form;
mod free;
mod gather;
mod gathered;
mod heights;
mod json;
mod module;
mod moment;
mod names;
mod open;
mod opened;
mod order;
mod part;
mod read;
mod rules;
mod shape;
mod tall;
mod value;
mod view;
mod walk;
mod well;
mod whole;
mod words;

pub use address::{Network, network};
pub use check::{Fault, Where, check};
pub use json::{Json, Kind};
pub use module::*;
pub use moment::{duration, time};
pub use part::{Own, Part, parts, parts_of_alert};
pub use read::{DEEPEST, read_text};
pub use shape::Problem;
pub use value::Value;
pub use walk::{Found, all_parts};
pub use whole::read_form;
pub use words::Worded;
