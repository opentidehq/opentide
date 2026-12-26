//! A JSON value as it was read: what it is, and where it stands.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fits};

/// A JSON value, and where its text starts.
///
/// One that is read nests at most [`DEEPEST`](crate::DEEPEST) levels, and
/// [`Checked::of`](crate::Checked::of) refuses a deeper one made in Rust without
/// going further down. Dropping it goes all the way, and can use up the stack.
#[verus_verify]
#[derive(Debug)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub struct Json {
    /// The number of its first character in the text it was read from.
    pub at: usize,
    /// What it is.
    pub kind: Kind,
}

/// What a JSON value is.
#[verus_verify]
#[derive(Debug)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub enum Kind {
    /// `null`.
    Null,
    /// `true` or `false`.
    Bool(bool),
    /// A number written without a fraction or an exponent.
    Int(i64),
    /// One that 64 bits do not hold: whether it is below 0, and its digits.
    Huge(bool, String),
    /// Any other number, as the bits of the nearest double.
    Real(u64),
    /// A string.
    Str(String),
    /// An array.
    List(Vec<Json>),
    /// An object, its members as they stand.
    Object(Vec<(String, Json)>),
}

verus! {

/// The JSON value of the formal definition.
pub open spec fn json(j: Json) -> formal::Json
    decreases j,
{
    match j.kind {
        Kind::Null => formal::Json::Null,
        Kind::Bool(b) => formal::Json::Bool(b),
        Kind::Int(n) => formal::Json::Int(n as int),
        Kind::Huge(minus, digits) => formal::Json::Int(signed(minus, digits_value(digits@))),
        Kind::Real(bits) => formal::Json::Real(bits),
        Kind::Str(s) => formal::Json::Str(s@),
        Kind::List(of) => formal::Json::List(
            Seq::new(
                of@.len(),
                |i: int|
                    if 0 <= i < of@.len() {
                        json(of@[i])
                    } else {
                        formal::Json::Null
                    },
            ),
        ),
        Kind::Object(of) => formal::Json::Object(
            Seq::new(
                of@.len(),
                |i: int|
                    if 0 <= i < of@.len() {
                        (of@[i].0@, json(of@[i].1))
                    } else {
                        (Seq::empty(), formal::Json::Null)
                    },
            ),
        ),
    }
}

/// A number with its sign.
pub open spec fn signed(minus: bool, n: nat) -> int {
    if minus {
        -(n as int)
    } else {
        n as int
    }
}

/// Some values, each as the definition has it.
pub open spec fn jsons(of: Seq<Json>) -> Seq<formal::Json> {
    of.map_values(|j: Json| json(j))
}

/// Some members, in the same way.
pub open spec fn members(of: Seq<(String, Json)>) -> Seq<(Seq<char>, formal::Json)> {
    of.map_values(|m: (String, Json)| (m.0@, json(m.1)))
}

/// Whether every number that fits 64 bits is held in them.
pub open spec fn sized(j: Json) -> bool
    decreases j,
{
    match j.kind {
        Kind::Huge(minus, digits) => !fits(signed(minus, digits_value(digits@))) && forall|k: int|
            0 <= k < digits@.len() ==> '0' <= #[trigger] digits@[k] <= '9',
        Kind::List(of) => forall|i: int| 0 <= i < of@.len() ==> sized(#[trigger] of@[i]),
        Kind::Object(of) => forall|i: int| 0 <= i < of@.len() ==> sized((#[trigger] of@[i]).1),
        _ => true,
    }
}

/// Lists and objects are those of their values and members.
pub proof fn lemma_json(j: Json)
    ensures
        j.kind matches Kind::List(of) ==> json(j) == formal::Json::List(jsons(of@)),
        j.kind matches Kind::Object(of) ==> json(j) == formal::Json::Object(members(of@)),
{
    match j.kind {
        Kind::List(of) => {
            assert(json(j)->List_0 =~= jsons(of@));
        },
        Kind::Object(of) => {
            assert(json(j)->Object_0 =~= members(of@));
        },
        _ => {},
    }
}

} // verus!
