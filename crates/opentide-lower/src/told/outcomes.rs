//! What a term of a module comes to, where one value is too little to say: a box
//! of which nothing is known may answer otherwise at another place, drop its row
//! or stop the run. It is `exact`'s way of saying it, for terms.
//!
//! `Comes` is the set of the outcomes that a term may have. `just` is the one of a
//! term without a box; `of_each` is what a function makes of its arguments'.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::alike;
#[cfg(verus_keep_ghost)]
use super::exact::May;
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;

verus! {

/// The outcomes that a term may have.
pub type Comes = spec_fn(Fate<Value>) -> bool;

/// This value alone.
pub open spec fn just(v: Value) -> Comes {
    |f: Fate<Value>| f == Ok::<Value, Stop>(v)
}

/// Whether what a term gives is one of these outcomes, wherever in the module it
/// stands.
#[verifier::opaque]
pub open spec fn comes(w: World, x: means::Term, at: Scope, may: Comes) -> bool {
    forall|here: Scope| #[trigger] alike(here, at) ==> may(term(w, x, here))
}

/// The same of a draft's term, if the definition reads it at all.
pub open spec fn worth_any(w: World, of: Term, at: Scope, may: Comes) -> bool {
    forall|x: means::Term| #[trigger] says_term(of.formal(), x) ==> comes(w, x, at, may)
}

/// Some outcomes, each one that its part may have.
pub open spec fn drawn(may: Seq<Comes>, fates: Seq<Fate<Value>>) -> bool {
    fates.len() == may.len() && forall|i: int| 0 <= i < may.len() ==> may[i](#[trigger] fates[i])
}

/// The values of some parts, or the first stop among them.
pub open spec fn in_order(fates: Seq<Fate<Value>>) -> Fate<Seq<Value>> {
    each(fates.len(), |i: int| fates[i])
}

/// What something makes of the values of its parts, which stops where the first
/// of them does.
pub open spec fn of_each(may: Seq<Comes>, make: spec_fn(Seq<Value>) -> Fate<Value>) -> Comes {
    |f: Fate<Value>|
        exists|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && f == match in_order(fates) {
                Ok(values) => make(values),
                Err(stop) => Err(stop),
            }
}

/// A truth value as a value: unknown is none.
pub open spec fn as_value(f: Fate<Truth>) -> Fate<Value> {
    match f {
        Ok(Truth::True) => Ok(Value::Bool(true)),
        Ok(Truth::False) => Ok(Value::Bool(false)),
        Ok(Truth::Unknown) => Ok(Value::Missing),
        Err(stop) => Err(stop),
    }
}

/// A value as a truth value: what is no boolean is unknown.
pub open spec fn as_truth(f: Fate<Value>) -> Fate<Truth> {
    match f {
        Ok(v) => Ok(
            match one(v) {
                Value::Bool(true) => Truth::True,
                Value::Bool(false) => Truth::False,
                _ => Truth::Unknown,
            },
        ),
        Err(stop) => Err(stop),
    }
}

/// What a test comes to, as a value.
pub open spec fn told_value(may: May) -> Comes {
    |f: Fate<Value>| exists|t: Fate<Truth>| #[trigger] may(t) && f == as_value(t)
}

/// What a value comes to, as a test.
pub open spec fn told_truth(may: Comes) -> May {
    |t: Fate<Truth>| exists|f: Fate<Value>| #[trigger] may(f) && t == as_truth(f)
}

} // verus!
