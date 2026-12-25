//! Verus: proved in #5277
//!
//! What a member of a vendor's JSON answer says, for the deploy of every
//! connector: a member by its key, an id as text.
//!
//! Proved with Verus: each function answers exactly what the `spec fn` of its
//! name reads in the JSON, and tells an id that is not there from one that
//! cannot be read: a rule whose id cannot be read could be the one looked for.
//! A normal build erases the specs and proofs.

use opentide_core::duration::decimal_of;
#[cfg(verus_keep_ghost)]
use opentide_core::duration::decimal_text;
use opentide_core::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_core::json::{index_of, lemma_index_of};
use vstd::prelude::*;

/// The member *key* of *json*, when it is an object that has it.
#[verus_spec(r =>
    ensures
        r matches Some(value) ==> member(*json, key@) == Some(*value),
        r is None ==> member(*json, key@) is None,
)]
pub(crate) fn get<'j>(json: &'j Json, key: &str) -> Option<&'j Json> {
    proof! {
        if let Json::Object(members) = json {
            lemma_index_of(members@, key@);
        }
    }
    json.get(key)
}

/// An id as text: a string, or a whole number, never through `f64`.
#[verus_spec(r =>
    ensures
        r is Some <==> json_id(*value) is Some,
        r matches Some(id) ==> json_id(*value) == Some(id@),
)]
pub(crate) fn id_text(value: &Json) -> Option<String> {
    if let Json::Str(text) = value {
        return Some(text.as_str().to_owned());
    }
    if let Some(number) = value.as_u64() {
        return Some(decimal_of(number));
    }
    let number = value.as_i64()?;
    #[expect(
        clippy::cast_sign_loss,
        reason = "`number` is negative, so -(number + 1) is not"
    )]
    let size = (-(number + 1)) as u64 + 1;
    let mut text = String::new();
    text.push('-');
    text.push_str(decimal_of(size).as_str());
    proof! { assert(text@ =~= seq!['-'] + decimal_text((-number) as nat)); }
    Some(text)
}

/// The id under *key* of a listed rule: `Ok(None)` when it has none.
///
/// # Errors
///
/// It is there and cannot be read.
#[verus_spec(r =>
    ensures
        r is Err <==> id_at(*item, key@) is None,
        r matches Ok(Some(id)) ==> id_at(*item, key@) == Some(Some(id@)),
        r matches Ok(None) ==> id_at(*item, key@) == Some(None::<Seq<char>>),
)]
pub(crate) fn held_id(item: &Json, key: &str) -> Result<Option<String>, ()> {
    match get(item, key) {
        None | Some(Json::Null) => Ok(None),
        Some(value) => match id_text(value) {
            Some(id) => Ok(Some(id)),
            None => Err(()),
        },
    }
}

// The contract: how a member reads. Ghost only, erased from a normal build.
verus! {

/// The member `key` of `json`.
pub(crate) open(crate) spec fn member(json: Json, key: Seq<char>) -> Option<Json> {
    match json {
        Json::Object(members) => match index_of(members@, key) {
            Some(i) => Some(members@[i].1),
            None => None,
        },
        _ => None,
    }
}

/// The member `key` is missing, or `null`.
pub(crate) open(crate) spec fn unset(json: Json, key: Seq<char>) -> bool {
    member(json, key) matches Some(value) ==> value is Null
}

/// An id a value writes: text, or a whole number.
pub(crate) open(crate) spec fn json_id(value: Json) -> Option<Seq<char>> {
    match value {
        Json::Str(text) => Some(text@),
        Json::UInt(n) => Some(decimal_text(n as nat)),
        Json::Int(n) => Some(
            if n >= 0 {
                decimal_text(n as nat)
            } else {
                seq!['-'] + decimal_text((-n) as nat)
            },
        ),
        _ => None,
    }
}

/// The id of a listed rule.
pub(crate) open(crate) spec fn item_id(item: Json) -> Option<Seq<char>> {
    match member(item, "id"@) {
        Some(id) => json_id(id),
        None => None,
    }
}

/// The id under `key`: `None` when it cannot be read, `Some(None)` when there
/// is none.
pub(crate) open(crate) spec fn id_at(item: Json, key: Seq<char>) -> Option<Option<Seq<char>>> {
    if unset(item, key) {
        Some(None)
    } else {
        match json_id(member(item, key)->Some_0) {
            Some(id) => Some(Some(id)),
            None => None,
        }
    }
}

} // verus!
