//! What a detection query means: the formal definition of the detection MIR
//! (opentidehq/specifications, `specs/mir.md`, "Verification"; RFC 0045,
//! section 9).
//!
//! Specifications and lemmas only. A normal build erases them, and nothing
//! here runs. The crate `opentide-mir` is proved against these definitions, and they
//! are a crate of their own so that no change to that code can also change
//! what is proved about it.
//!
//! Each definition quotes the sentences of `specs/mir.md` it writes down.
//! Where the two differ, the specification wins and the definition has a bug.
//!
//! Verus: out of scope (rule 1): the list of the modules, each of them specifications
// A normal build erases the functions, and with them the use of what they name.
#![cfg_attr(
    not(verus_keep_ghost),
    allow(unused_imports, reason = "only the erased functions use them")
)]
// The definitions read best with the words of the others at hand.
#![allow(clippy::wildcard_imports)]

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

pub mod address;
pub mod aggregate;
pub mod alert;
pub mod alerts_alike;
pub mod alerts_near;
pub mod algebra;
pub mod alike;
pub mod anchors;
pub mod apart;
pub mod backed;
pub mod breaks;
pub mod brought;
pub mod canonical;
pub mod coded;
pub mod dated;
pub mod defaults;
pub mod demand;
pub mod depends;
pub mod digest;
pub mod each;
pub mod env;
pub mod equation;
pub mod exact;
pub mod explained;
pub mod filled;
pub mod followed;
pub mod form;
pub mod formed;
pub mod function;
pub mod given;
pub mod grammar;
pub mod groups_near;
pub mod heeds;
pub mod joins_near;
pub mod json;
pub mod kept;
pub mod kept_columns;
pub mod keys;
pub mod lazy;
pub mod lineage;
pub mod lucene;
pub mod meaning;
pub mod merged_near;
pub mod missing;
pub mod module;
pub mod near;
pub mod nodes;
pub mod nodes_near;
pub mod number;
pub mod one_double;
pub mod ordered;
pub mod owned;
pub mod part;
pub mod pattern;
pub mod perl;
// It holds proofs only.
#[cfg(verus_keep_ghost)]
pub mod perl_alike;
pub mod powers;
pub mod provenance;
pub mod quiet;
pub mod reading;
pub mod records;
#[cfg(verus_keep_ghost)]
pub mod regular;
pub mod same;
pub mod same_case;
#[cfg(verus_keep_ghost)]
pub mod same_function;
#[cfg(verus_keep_ghost)]
pub mod same_module;
#[cfg(verus_keep_ghost)]
pub mod same_part;
#[cfg(verus_keep_ghost)]
pub mod same_plan;
#[cfg(verus_keep_ghost)]
pub mod same_term;
pub mod sequence;
pub mod shifted;
pub mod smaller;
pub mod sources;
pub mod spelled;
pub mod spent;
pub mod still;
pub mod stood;
pub mod strict;
pub mod test;
pub mod text;
pub mod traced;
pub mod truth;
pub mod turns;
pub mod unfilled;
pub mod unicode;
pub mod value;
pub mod windows_near;
pub mod words;
pub mod written;
pub mod zone;
