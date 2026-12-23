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

mod address;
mod constant;
mod json;
mod module;
mod moment;
mod read;
mod shape;
mod value;
mod view;
mod words;

pub use address::{Network, network};
pub use json::{Json, Kind};
pub use module::*;
pub use moment::{duration, time};
pub use read::{DEEPEST, read_text};
pub use shape::Problem;
pub use value::Value;
pub use words::Worded;
