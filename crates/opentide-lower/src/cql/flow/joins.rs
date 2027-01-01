//! Words that the proofs of `join()` share: the key of a row and what its term says, the
//! places below a number that are taken, and the text of a key of one string.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, field};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::stages;
#[cfg(verus_keep_ghost)]
use super::{Shape, asked, sound};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{plans::Ground, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, key, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};
use vstd::prelude::*;

verus! {

/// The key of a row by a field: its text.
pub open spec fn key_of(g: Ground, s: Shape, by: Text, row: Record) -> Value {
    cast(field(asked(g, s.query, s.cols, row), by), Kind::Str, None, Fraction::Cut)
}

/// What the key's term says of a row: its field, as a text.
pub open spec fn key_says(by: Text) -> spec_fn(Asked) -> Value {
    |q: Asked| cast(field(q, by), Kind::Str, None, Fraction::Cut)
}

/// What a term that is worth something at every row of a flow is worth at one.
pub(in crate::cql) proof fn lemma_there(
    w: World,
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    by: Text,
    here: Scope,
)
    requires
        super::worth_there(names, query, cols, term, key_says(by)),
        has_plans(w, names),
        sound(ground(w), query, cols, here.row),
    ensures
        worth(
            w,
            term,
            here,
            cast(
                field(asked(ground(w), query, cols, here.row), by),
                Kind::Str,
                None,
                Fraction::Cut,
            ),
        ),
{
    let q = asked(ground(w), query, cols, here.row);
    assert(worth(w, term, here, (key_says(by))(q)));
}

/// The places below a number that are taken, in their order.
pub open spec fn places(n: nat, taken: spec_fn(int) -> bool) -> Seq<int>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else if taken(n - 1) {
        places((n - 1) as nat, taken).push(n - 1)
    } else {
        places((n - 1) as nat, taken)
    }
}

/// Two values that are one string each have one key exactly when they are one value, and
/// the text of one is nothing exactly where it is.
pub(in crate::cql) proof fn lemma_keys_of_texts(a: Value, b: Value)
    requires
        one_string(a),
        one_string(b),
    ensures
        (key(cast(a, Kind::Str, None, Fraction::Cut)) == key(
            cast(b, Kind::Str, None, Fraction::Cut),
        )) == stages::same(a, b),
        (cast(a, Kind::Str, None, Fraction::Cut) is Missing) == (a is Missing),
{
    assert(one(a) == a && one(b) == b);
}

} // verus!
