//! Lowering: a detection query as a module of the detection MIR.
//!
//! Every language's lowering is made of the same five parts: the builders of
//! [`form`], the vendor's meaning as data in a [`profile`], the state of a
//! [`session`], the option [`words`], and [`seal`], the proved step that gives a
//! module out only if it keeps its query. `AGENTS.md` says how to write one.
//!
//! Verus: out of scope (rule 1): the list of the modules
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

// Verus reads its specification of `f64::to_bits`; a normal build, nothing.
use opentide_spec as _;

/// Tells a proof the letters of some string literals.
// It stands before the modules, since a macro is seen only after it. Verus compiles the crate a
// second time with the proofs erased, and nothing uses it there.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros, reason = "the erased proofs are its only users")]
macro_rules! letters {
    ($($name:literal)*) => {
        verus_proof_expr! {{ $( reveal_strlit($name); )* }}
    };
}

pub mod alert;
pub mod called;
pub mod cast;
#[cfg(verus_keep_ghost)]
pub mod clock;
pub mod cql;
pub mod datadog;
pub mod eql;
pub mod esql;
pub mod exabeam;
pub mod exclusions;
pub mod explain;
pub mod falco;
pub mod fill;
pub mod form;
pub mod glob;
mod index;
#[cfg(verus_keep_ghost)]
pub mod indexed;
pub mod kql;
pub mod kuery;
pub mod language;
pub mod lookup;
pub mod lucene;
pub mod made;
mod mend;
pub mod pattern;
pub mod placed;
pub mod profile;
pub mod s1ql;
pub mod seal;
pub mod session;
pub mod sigma;
pub mod spl;
pub mod tested;
pub mod texts;
pub mod told;
mod unread;
pub mod words;
pub mod worked;
pub mod yaral;
mod zone;
