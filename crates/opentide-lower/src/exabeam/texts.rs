//! A field beside one value of a query, or several that are asked for alike.
//!
//! What is proved: each test is true of a row exactly when `meaning` says that the
//! field has the value.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::column::Column;
use super::glyphs::Scalar;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, Named};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::place::value_given;
use crate::datadog::number::Num;
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::told::{there, true_when};
use crate::words::As;
#[cfg(verus_keep_ghost)]
use crate::words::Case;

/// What a field may be asked for with one test. Several that are alike are one test
/// with as many values.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub enum Sought {
    /// Its words, in any order.
    Words(String),
    /// The whole text.
    Text(String),
    /// The text somewhere in it.
    Part(String),
    /// A number.
    Number(Num),
    /// A boolean.
    Bool(bool),
    /// An address.
    Address(String),
}

verus! {

/// Whether a field has it.
pub open spec fn found(q: Asked, of: Named, what: Sought) -> bool {
    match what {
        Sought::Words(s) => meaning::is_word_match(q, of, s@),
        Sought::Text(s) => meaning::is_text(q, of, s@),
        Sought::Part(s) => meaning::has_text(q, of, s@),
        Sought::Number(n) => meaning::is_value(q, of, As::Number, n.means()),
        Sought::Bool(b) => meaning::is_value(q, of, As::Bool, Value::Bool(b)),
        Sought::Address(s) => meaning::is_value(q, of, As::Ip, Value::Str(s@)),
    }
}

/// Whether two are asked for with one test: words also fold alike.
pub open spec fn alike(a: Sought, b: Sought) -> bool {
    match (a, b) {
        (Sought::Words(a), Sought::Words(b)) => is_foreign(a@) == is_foreign(b@),
        (Sought::Text(_), Sought::Text(_)) => true,
        (Sought::Part(_), Sought::Part(_)) => true,
        (Sought::Number(_), Sought::Number(_)) => true,
        (Sought::Bool(_), Sought::Bool(_)) => true,
        (Sought::Address(_), Sought::Address(_)) => true,
        _ => false,
    }
}

/// Whether a text has a character outside ASCII.
pub open spec fn is_foreign(of: Seq<char>) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) as u32 > 127
}

} // verus!

#[verus_verify]
impl Lower<'_, '_> {
    /// Whether a field has one of some values that are asked for alike.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            all@.len() > 0,
            forall|i: int| 0 <= i < all@.len() ==> alike(all@[0], #[trigger] all@[i]),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, exists|i: int| 0 <= i < all@.len() && found(q, of.means(), #[trigger] all@[i])),
    )]
    pub fn has_one(&self, of: &Column, all: &[Sought], at: ByteSpan) -> Predicate {
        unimplemented!()
    }

    /// The same of one value.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, found(q, of.means(), what)),
    )]
    pub fn has(&self, of: &Column, what: Sought, at: ByteSpan) -> Predicate {
        unimplemented!()
    }

    /// Whether it has the value of the `FOREACH`: its whole text, or its words.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && q.each is Some ==> true_when(w, r, s,
                as_text(value_given(q)) matches Some(text) && if whole { meaning::is_text(q, of.means(), text) } else { meaning::is_word_match_of(q, of.means(), Case::Simple, text) }),
    )]
    pub fn has_given(&self, of: &Column, whole: bool, at: ByteSpan) -> Predicate {
        unimplemented!()
    }

    /// A value with `*` or `?`.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            value.reads(),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_wildcard_match(q, of.means(), value.token@)),
    )]
    pub fn wildcard(&self, of: &Column, value: &Scalar, at: ByteSpan) -> Predicate {
        unimplemented!()
    }

    /// `null`.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, !there(meaning::value_of(q, of.means()))),
    )]
    pub fn null(&self, of: &Column, at: ByteSpan) -> Predicate {
        unimplemented!()
    }

    /// A value that stands alone.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::free(q, value@, at)),
    )]
    pub fn free(&self, value: &str, at: ByteSpan) -> Predicate {
        unimplemented!()
    }
}
