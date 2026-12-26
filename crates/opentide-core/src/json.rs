//! A JSON value whose objects keep their keys in insertion order.
//!
//! What opentide writes (envelopes, request bodies, generated schemas) is built
//! key by key, and the order is part of what a reader sees. `serde_json::Value`
//! sorts its keys unless serde_json's `preserve_order` feature is on, and that
//! feature is unified across a build: it would change the map of every crate,
//! the snapshot tests included. So the workspace keeps it off
//! and builds ordered documents with this [`Json`], whose objects are
//! [`IndexMap`]s. It is read and written with serde, so serde_json's parser and
//! formatters do the text.
//!
//! An object holds a key once: a key inserted again keeps its first position
//! and takes the new value, which is also what parsing a document with a
//! repeated key gives.
//!
//! A number keeps its class, proved with Verus (#2624, `docs/internal/proofs.md`):
//! every constructor from a Rust integer or a parsed number holds a whole
//! number in its narrowest variant (`Json::UInt` only above `i64::MAX`);
//! [`Json::as_i64`] and [`Json::as_u64`] are `Some` exactly when the value is a
//! whole number that fits; and a typed read visits a whole number from 0 as
//! `u64`, a negative one as `i64`, any other number as `f64`, and NaN and the
//! infinities as `null`. The key rule is proved too, over `IndexMap`'s
//! documented `insert` (a trusted adapter): every object built here holds each
//! key once, in the order it was first inserted, with the value given last.

use std::fmt;
use std::ops::{Deref, DerefMut};

use indexmap::IndexMap;
use serde::de::{Deserialize, Deserializer, Error as _, MapAccess, SeqAccess, Unexpected, Visitor};
use serde::ser::{Serialize, SerializeMap, SerializeSeq, Serializer};
use serde_json::ser::PrettyFormatter;

#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::lex;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

use crate::tree::{Node, Value as NodeValue};

mod de;

impl Object {
    /// The members as the map that holds them.
    pub fn into_map(self) -> IndexMap<String, Json> {
        *self.0
    }
}

#[verus_verify]
impl Deref for Object {
    type Target = IndexMap<String, Json>;

    #[verus_verify(external_body)]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[verus_verify]
impl DerefMut for Object {
    #[verus_verify(external_body)]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl fmt::Debug for Object {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl From<IndexMap<String, Json>> for Object {
    fn from(map: IndexMap<String, Json>) -> Object {
        Object(Box::new(map))
    }
}

impl<const N: usize> From<[(String, Json); N]> for Object {
    fn from(members: [(String, Json); N]) -> Object {
        members.into_iter().collect()
    }
}

impl FromIterator<(String, Json)> for Object {
    /// The members inserted in order (`Members`), as `IndexMap`'s own
    /// `FromIterator` does: room for the iterator's lower bound, then each.
    fn from_iter<I: IntoIterator<Item = (String, Json)>>(members: I) -> Object {
        let members = members.into_iter();
        let mut object = Members::with_capacity(members.size_hint().0);
        for (key, value) in members {
            object.push(key, value);
        }
        object.finish()
    }
}

impl Extend<(String, Json)> for Object {
    fn extend<I: IntoIterator<Item = (String, Json)>>(&mut self, members: I) {
        self.0.extend(members);
    }
}

impl IntoIterator for Object {
    type Item = (String, Json);
    type IntoIter = indexmap::map::IntoIter<String, Json>;

    fn into_iter(self) -> Self::IntoIter {
        self.into_map().into_iter()
    }
}

impl<'a> IntoIterator for &'a Object {
    type Item = (&'a String, &'a Json);
    type IntoIter = indexmap::map::Iter<'a, String, Json>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<'a> IntoIterator for &'a mut Object {
    type Item = (&'a String, &'a mut Json);
    type IntoIter = indexmap::map::IterMut<'a, String, Json>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter_mut()
    }
}

/// A JSON value.
#[verus_verify(external_derive)]
#[derive(Debug, Clone, PartialEq, Default)]
pub enum Json {
    /// `null`.
    #[default]
    Null,
    /// `true` or `false`.
    Bool(bool),
    /// A whole number that fits `i64`.
    Int(i64),
    /// A whole number above `i64::MAX`.
    UInt(u64),
    /// Any other number. NaN and the infinities, which JSON has no number
    /// for, are written `null`, as serde_json writes them.
    Float(f64),
    /// A string.
    Str(String),
    /// An array, its elements in order.
    Array(Vec<Json>),
    /// An object, its members in insertion order.
    Object(Object),
}

/// How a number is read ([`de`]'s `deserialize_any`): the `visit_*` serde_json's
/// parser calls for the number its text writes.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Number {
    /// A whole number from 0: `visit_u64`.
    Unsigned(u64),
    /// A negative whole number: `visit_i64`.
    Signed(i64),
    /// Any other number: `visit_f64`.
    Float(f64),
    /// NaN, an infinity, or not a number: written `null`, read `visit_unit`.
    Null,
}

#[verus_verify]
impl Json {
    /// A whole number that fits `i64`, whichever variant holds it.
    ///
    /// Proved: `Some` exactly when the value is a whole number that fits, and
    /// then that number.
    #[verus_spec(r =>
        ensures
            r is Some == (whole(*self) matches Some(n) && i64::MIN <= n <= i64::MAX),
            r matches Some(value) ==> whole(*self) == Some(value as int),
    )]
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Json::Int(value) => Some(*value),
            Json::UInt(value) => i64::try_from(*value).ok(),
            _ => None,
        }
    }

    /// A whole number that is not negative.
    ///
    /// Proved: `Some` exactly when the value is a whole number that fits `u64`,
    /// and then that number.
    #[verus_spec(r =>
        ensures
            r is Some == (whole(*self) matches Some(n) && 0 <= n <= u64::MAX),
            r matches Some(value) ==> whole(*self) == Some(value as int),
    )]
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Json::Int(value) => u64::try_from(*value).ok(),
            Json::UInt(value) => Some(*value),
            _ => None,
        }
    }

    /// `value`, in its narrowest variant ([`From<u64>`]).
    #[verus_spec(r => ensures whole(r) == Some(value as int), narrowest(r))]
    pub(crate) fn from_u64(value: u64) -> Json {
        match i64::try_from(value) {
            Ok(value) => Json::Int(value),
            Err(_) => Json::UInt(value),
        }
    }

    /// `value`, a `usize` (at most 64 bits on every target Rust supports), in
    /// its narrowest variant ([`From<usize>`]).
    #[verus_spec(r => ensures whole(r) == Some(value as int), narrowest(r))]
    pub(crate) fn from_usize(value: usize) -> Json {
        match u64::try_from(value) {
            Ok(value) => Json::from_u64(value),
            // Unreachable: a `usize` fits a `u64` on every target.
            Err(_) => Json::from_u64(u64::MAX),
        }
    }

    /// A parsed whole number as serde_json's [`serde_json::Number`] answers for
    /// it: its `i64`, else its `u64`; `None` for a number that is neither (an
    /// `f64`).
    #[verus_spec(r =>
        ensures
            r is Some == (signed is Some || unsigned is Some),
            r matches Some(json) ==> narrowest(json),
            signed matches Some(value) ==> r == Some(Json::Int(value)),
            signed is None ==> (unsigned matches Some(value) ==> whole(r->Some_0) == Some(
                value as int,
            )),
    )]
    pub(crate) fn from_whole(signed: Option<i64>, unsigned: Option<u64>) -> Option<Json> {
        match (signed, unsigned) {
            (Some(value), _) => Some(Json::Int(value)),
            (None, Some(value)) => Some(Json::from_u64(value)),
            (None, None) => None,
        }
    }

    /// How the value is read when it is a number ([`Number`]); [`Number::Null`]
    /// for any other value.
    ///
    /// Proved: a whole number from 0 is `Unsigned`, a negative one `Signed`,
    /// whichever variant holds it; a finite float is `Float`; NaN and the
    /// infinities are `Null`.
    #[verus_spec(r =>
        ensures
            whole(*self) matches Some(n) ==> r == (if n >= 0 {
                Number::Unsigned(n as u64)
            } else {
                Number::Signed(n as i64)
            }),
            *self matches Json::Float(value) ==> r == (if value.is_finite_spec() {
                Number::Float(value)
            } else {
                Number::Null
            }),
            whole(*self) is None && !(*self is Float) ==> r == Number::Null,
    )]
    pub(crate) fn number(&self) -> Number {
        match self {
            Json::Int(value) => match u64::try_from(*value) {
                Ok(value) => Number::Unsigned(value),
                Err(_) => Number::Signed(*value),
            },
            Json::UInt(value) => Number::Unsigned(*value),
            Json::Float(value) => {
                if value.is_finite() {
                    Number::Float(*value)
                } else {
                    Number::Null
                }
            }
            _ => Number::Null,
        }
    }
}

#[verus_verify]
impl Object {
    /// An empty object. Trusted adapter: `IndexMap::new` holds nothing.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == Seq::<(String, Json)>::empty())]
    pub fn new() -> Object {
        Object::default()
    }

    /// An empty object with room for `capacity` members. Trusted adapter:
    /// `IndexMap::with_capacity` holds nothing.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == Seq::<(String, Json)>::empty())]
    pub fn with_capacity(capacity: usize) -> Object {
        Object(Box::new(IndexMap::with_capacity(capacity)))
    }

    /// How many members. Trusted adapter: `IndexMap::len`.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == self@.len())]
    pub fn count(&self) -> usize {
        self.0.len()
    }

    /// `value` under `key`. Trusted adapter: `IndexMap::insert` (indexmap 2.14,
    /// "If an equivalent key already exists in the map: the key remains and
    /// retains in its place in the order, its corresponding value is updated
    /// [...]. If no equivalent key existed in the map: the new key-value pair
    /// is inserted, last in order"), and the keys of an `IndexMap` are unique.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self)@ == insert_member(old(self)@, key, value),
            r == match index_of(old(self)@, key@) {
                Some(i) => Some(old(self)@[i].1),
                None => None,
            },
            unique_keys(final(self)@),
    )]
    pub fn put(&mut self, key: String, value: Json) -> Option<Json> {
        self.0.insert(key, value)
    }

    /// The value of `key`. Trusted adapter: `IndexMap::get`.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r matches Some(value) ==> index_of(self@, key@) matches Some(i) && *value == self@[i].1,
            r is None ==> index_of(self@, key@) is None,
    )]
    pub fn member(&self, key: &str) -> Option<&Json> {
        self.0.get(key)
    }

    /// The value of `key`, taken out; the other members keep their order.
    /// Trusted adapter: `IndexMap::shift_remove` (indexmap 2.14, "Remove the
    /// key-value pair equivalent to `key` and return its value. Like
    /// `Vec::remove`, the pair is removed by shifting all of the elements that
    /// follow it, preserving their relative order"), and the keys of an
    /// `IndexMap` are unique.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            unique_keys(old(self)@),
            unique_keys(final(self)@),
            match index_of(old(self)@, key@) {
                Some(i) => final(self)@ == old(self)@.remove(i) && r == Some(old(self)@[i].1),
                None => final(self)@ == old(self)@ && r is None,
            },
    )]
    pub fn take(&mut self, key: &str) -> Option<Json> {
        self.0.shift_remove(key)
    }

    /// Member `index`, in order. Trusted adapter: `IndexMap::get_index`, whose
    /// order is the iteration order.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r matches Some(member) ==> index < self@.len() && *member.0 == self@[index as int].0
                && *member.1 == self@[index as int].1,
            r is None ==> index >= self@.len(),
    )]
    pub fn member_at(&self, index: usize) -> Option<(&String, &Json)> {
        self.0.get_index(index)
    }

    /// The members sorted by key. Trusted adapter: `IndexMap::sort_unstable_keys`
    /// (indexmap 2.14, "Sort the map's key-value pairs by the default ordering
    /// of the keys") reorders the members, no key before a lesser one by
    /// `String`'s `Ord`, which is `str`'s (`lex`).
    #[verus_verify(external_body)]
    #[verus_spec(
        ensures
            reorders(old(self)@, final(self)@),
            forall|i: int, j: int|
                0 <= i < j < final(self)@.len() ==> !(lex(
                    (#[trigger] final(self)@[i]).0@,
                    (#[trigger] final(self)@[j]).0@,
                ) is Greater),
    )]
    fn sort_by_key(&mut self) {
        self.0.sort_unstable_keys();
    }

    /// The members sorted by key, when they are not: a TOML table's order.
    ///
    /// Proved: the same members, reordered (`reorders`), their keys strictly
    /// ascending (`sorted_keys`), so still unique.
    #[verus_spec(
        requires
            unique_keys(old(self)@),
        ensures
            unique_keys(final(self)@),
            sorted_keys(final(self)@),
            reorders(old(self)@, final(self)@),
    )]
    pub(crate) fn sort_keys(&mut self) {
        proof_decl! { let ghost before = self@; }
        self.sort_by_key();
        proof! {
            let p = choose|p: Seq<int>|
                permutes(p, before.len() as int) && self@ == Seq::new(
                    before.len(),
                    |i: int| before[p[i]],
                );
            lemma_permuted_unique(before, p);
            assert forall|i: int, j: int| 0 <= i < j < self@.len() implies lex(
                (#[trigger] self@[i]).0@,
                (#[trigger] self@[j]).0@,
            ) is Less by {
                lemma_lex_equal(self@[i].0@, self@[j].0@);
            }
        };
    }
}

/// An object built member by member: every object [`Json`] builds (the
/// parsers' visitors, `FromIterator`, and the constructors that collect)
/// goes through it.
///
/// Proved: the object it gives holds each key once, in the order it was first
/// inserted, with the value it was given last (`lemma_inserted`).
#[verus_verify]
pub(crate) struct Members {
    object: Object,
    #[cfg(verus_keep_ghost_body)]
    entries: Ghost<Seq<(String, Json)>>,
}

#[verus_verify]
impl Members {
    /// No member yet.
    #[verus_spec(r => ensures r.wf(), r.entries() == Seq::<(String, Json)>::empty())]
    pub(crate) fn new() -> Members {
        proof_with! { entries: Ghost(Seq::empty()) }
        Members {
            object: Object::new(),
        }
    }

    /// No member yet, with room for `capacity`.
    #[verus_spec(r => ensures r.wf(), r.entries() == Seq::<(String, Json)>::empty())]
    pub(crate) fn with_capacity(capacity: usize) -> Members {
        proof_with! { entries: Ghost(Seq::empty()) }
        Members {
            object: Object::with_capacity(capacity),
        }
    }

    /// Whether no member was pushed.
    #[verus_spec(r => requires self.wf(), ensures r == (self.entries().len() == 0))]
    pub(crate) fn is_empty(&self) -> bool {
        proof! {
            if self.entries@.len() > 0 {
                lemma_inserted(self.entries@.drop_last());
                lemma_insert(
                    inserted(self.entries@.drop_last()),
                    self.entries@.last().0,
                    self.entries@.last().1,
                );
                lemma_index_of(
                    insert_member(
                        inserted(self.entries@.drop_last()),
                        self.entries@.last().0,
                        self.entries@.last().1,
                    ),
                    self.entries@.last().0@,
                );
            }
        }
        self.object.count() == 0
    }

    /// `value` under `key`: a key already pushed keeps its place and takes the
    /// value.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).entries() == old(self).entries().push((key, value)),
    )]
    pub(crate) fn push(&mut self, key: String, value: Json) {
        proof_decl! { let ghost entry = (key, value); }
        self.object.put(key, value);
        proof! { self.entries = Ghost(self.entries@.push(entry)); }
        proof! {
            assert(self.entries@.drop_last() =~= old(self).entries@);
        };
    }

    /// The object: each key once, in the order first pushed, with its last value.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r@ == inserted(self.entries()),
            unique_keys(r@),
            keys_of(r@) == first_keys(self.entries()),
    )]
    pub(crate) fn finish(self) -> Object {
        proof! {
            lemma_inserted(self.entries@);
        }
        self.object
    }
}

#[verus_verify]
impl Json {
    /// A copy of the value. Trusted adapter (docs/internal/proofs.md): the
    /// derived `Clone`, which copies every member of every object and element
    /// of every array.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == *self)]
    pub fn copied(&self) -> Json {
        self.clone()
    }
}

#[verus_verify]
impl Json {
    /// The value of `key`, if this is an object that has it.
    ///
    /// Proved: the value of the member with that key, and `None` only when
    /// this is no object or the object has no such key (`has_key`). It is what
    /// [`at`] says is under the key.
    #[verus_spec(r =>
        ensures
            r is Some <==> has_key(*self, key@),
            r is Some <==> at(*self, key@) is Some,
            r matches Some(value) ==> at(*self, key@) == Some(*value),
            r matches Some(value) ==> self matches Json::Object(members) && index_of(
                members@,
                key@,
            ) matches Some(i) && *value == members@[i].1,
    )]
    pub fn get(&self, key: &str) -> Option<&Json> {
        proof! {
            if let Json::Object(members) = self {
                lemma_index_of(members@, key@);
            }
        }
        match self {
            Json::Object(members) => members.member(key),
            _ => None,
        }
    }
}

#[verus_verify]
impl Json {
    /// Whether the value is `null`.
    #[verus_spec(r => ensures r == (*self is Null))]
    pub fn is_null(&self) -> bool {
        matches!(self, Json::Null)
    }

    /// Whether the value is `true`.
    #[verus_spec(r => ensures r == (*self == Json::Bool(true)))]
    pub fn is_true(&self) -> bool {
        matches!(self, Json::Bool(true))
    }

    /// The value of a boolean.
    ///
    /// Proved: `Some` exactly for a boolean, and then it.
    #[verus_spec(r =>
        ensures
            r is Some == (*self is Bool),
            r matches Some(value) ==> *self == Json::Bool(value),
    )]
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(value) => Some(*value),
            _ => None,
        }
    }

    /// The text of a string value.
    ///
    /// Proved: `Some` exactly for a string, and then its characters.
    #[verus_spec(r =>
        ensures
            r is Some == (*self is Str),
            r matches Some(value) ==> (self matches Json::Str(text) && value@ == text@),
    )]
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(text) => Some(text),
            _ => None,
        }
    }

    /// The items of an array.
    ///
    /// Proved: `Some` exactly for an array, and then its items.
    #[verus_spec(r =>
        ensures
            r is Some == (*self is Array),
            r matches Some(value) ==> *self == Json::Array(*value),
    )]
    pub fn as_array(&self) -> Option<&Vec<Json>> {
        match self {
            Json::Array(items) => Some(items),
            _ => None,
        }
    }

    /// The members of an object.
    ///
    /// Proved: `Some` exactly for an object, and then its members.
    #[verus_spec(r =>
        ensures
            r is Some == (*self is Object),
            r matches Some(value) ==> *self == Json::Object(*value),
    )]
    pub fn as_object(&self) -> Option<&Object> {
        match self {
            Json::Object(members) => Some(members),
            _ => None,
        }
    }
}

/// An object: its members in insertion order.
///
/// An [`IndexMap`] behind a pointer. A [`Json`] is as large as its largest
/// variant, and an `IndexMap` held inline is 72 bytes: every number, string and
/// `null` of a document would take that, 2.5 times the 32 bytes the other
/// variants need (`info catalog`'s peak memory grew by 10 MiB with it). The map's
/// own methods are the object's, through `Deref`.
///
/// To the proofs its view is its members in order; the few `IndexMap`
/// operations the proofs read are trusted adapters below that state
/// `IndexMap`'s documented behaviour over that view (docs/internal/proofs.md).
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Default, PartialEq)]
pub struct Object(Box<IndexMap<String, Json>>);

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The map an object holds, which Verus reads as opaque.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(S)]
pub struct ExIndexMap<K, V, S>(IndexMap<K, V, S>);

/// The whole number a value holds: an [`Json::Int`]'s or a [`Json::UInt`]'s.
pub open spec fn whole(json: Json) -> Option<int> {
    match json {
        Json::Int(value) => Some(value as int),
        Json::UInt(value) => Some(value as int),
        _ => None,
    }
}

/// A whole number in its narrowest variant: [`Json::UInt`] only above
/// `i64::MAX`. Every constructor of a number from a Rust integer or a parsed
/// number gives this form, so one number is one value.
pub open spec fn narrowest(json: Json) -> bool {
    json matches Json::UInt(value) ==> value > i64::MAX
}

/// Each key at most once.
pub open spec fn unique_keys(members: Seq<(String, Json)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < members.len() ==> #[trigger] members[i].0@ != #[trigger] members[j].0@
}

/// The keys of `members`, in order.
pub open spec fn keys_of(members: Seq<(String, Json)>) -> Seq<Seq<char>> {
    Seq::new(members.len(), |i: int| members[i].0@)
}

/// `json` is an object, and `key` is one of its keys.
pub open spec fn has_key(json: Json, key: Seq<char>) -> bool {
    json matches Json::Object(members) && keys_of(members@).contains(key)
}

/// What is under `key` of `json`: the value of the member with that key, and
/// `None` when `json` is no object or has none. [`Json::get`] gives it.
pub open spec fn at(json: Json, key: Seq<char>) -> Option<Json> {
    match json {
        Json::Object(members) => match index_of(members@, key) {
            Some(i) => Some(members@[i].1),
            None => None,
        },
        _ => None,
    }
}

/// What is under `key` of what may be there: [`at`] of a path's next step.
pub open spec fn under(value: Option<Json>, key: Seq<char>) -> Option<Json> {
    match value {
        Some(json) => at(json, key),
        None => None,
    }
}

/// The characters of a string that is there.
pub open spec fn text_of(value: Option<Json>) -> Option<Seq<char>> {
    match value {
        Some(Json::Str(text)) => Some(text@),
        _ => None,
    }
}

/// The whole number that is there ([`whole`]).
pub open spec fn whole_of(value: Option<Json>) -> Option<int> {
    match value {
        Some(json) => whole(json),
        None => None,
    }
}

/// Where `key` is in `members`: the last member with that key (the only one
/// when the keys are [`unique_keys`]).
pub open spec fn index_of(members: Seq<(String, Json)>, key: Seq<char>) -> Option<int>
    decreases members.len(),
{
    if members.len() == 0 {
        None
    } else if members.last().0@ == key {
        Some(members.len() - 1)
    } else {
        index_of(members.drop_last(), key)
    }
}

/// `IndexMap::insert`: a key already there takes the new value in its place,
/// keeping its first position; a new key is appended.
pub open spec fn insert_member(members: Seq<(String, Json)>, key: String, value: Json) -> Seq<
    (String, Json),
> {
    match index_of(members, key@) {
        Some(i) => members.update(i, (members[i].0, value)),
        None => members.push((key, value)),
    }
}

/// The members of an object built by inserting `entries` in order, from empty.
pub open spec fn inserted(entries: Seq<(String, Json)>) -> Seq<(String, Json)>
    decreases entries.len(),
{
    if entries.len() == 0 {
        Seq::empty()
    } else {
        insert_member(inserted(entries.drop_last()), entries.last().0, entries.last().1)
    }
}

/// The keys of `entries` in the order each first appears.
pub open spec fn first_keys(entries: Seq<(String, Json)>) -> Seq<Seq<char>>
    decreases entries.len(),
{
    if entries.len() == 0 {
        Seq::empty()
    } else {
        let keys = first_keys(entries.drop_last());
        if keys.contains(entries.last().0@) {
            keys
        } else {
            keys.push(entries.last().0@)
        }
    }
}

/// The value `entries` gives `key` last.
pub open spec fn last_value(entries: Seq<(String, Json)>, key: Seq<char>) -> Option<Json>
    decreases entries.len(),
{
    if entries.len() == 0 {
        None
    } else if entries.last().0@ == key {
        Some(entries.last().1)
    } else {
        last_value(entries.drop_last(), key)
    }
}

/// [`index_of`] is the member with that key, and `None` when no member has it.
pub proof fn lemma_index_of(members: Seq<(String, Json)>, key: Seq<char>)
    ensures
        index_of(members, key) matches Some(i) ==> 0 <= i < members.len() && members[i].0@ == key,
        index_of(members, key) is None <==> !keys_of(members).contains(key),
        unique_keys(members) ==> (index_of(members, key) matches Some(i) ==> forall|j: int|
            0 <= j < members.len() && #[trigger] members[j].0@ == key ==> j == i),
    decreases members.len(),
{
    if members.len() > 0 {
        let rest = members.drop_last();
        lemma_index_of(rest, key);
        assert(keys_of(members) =~= keys_of(rest).push(members.last().0@));
        if members.last().0@ != key {
            if keys_of(members).contains(key) {
                let k = choose|k: int|
                    0 <= k < keys_of(members).len() && keys_of(members)[k] == key;
                assert(k < rest.len());
                assert(keys_of(rest)[k] == key);
            }
            if let Some(i) = index_of(rest, key) {
                assert(keys_of(members)[i] == key);
            }
        } else {
            assert(keys_of(members)[members.len() - 1] == key);
        }
        if unique_keys(members) {
            assert(unique_keys(rest));
        }
    } else {
        assert(keys_of(members) =~= Seq::<Seq<char>>::empty());
    }
}

/// An insert keeps the keys unique, keeps every key's position, and appends a
/// new key last; every other key keeps its value.
pub proof fn lemma_insert(members: Seq<(String, Json)>, key: String, value: Json)
    requires
        unique_keys(members),
    ensures
        unique_keys(insert_member(members, key, value)),
        keys_of(insert_member(members, key, value)) == if keys_of(members).contains(key@) {
            keys_of(members)
        } else {
            keys_of(members).push(key@)
        },
        index_of(insert_member(members, key, value), key@) matches Some(i) && insert_member(
            members,
            key,
            value,
        )[i].1 == value,
        forall|other: Seq<char>|
            other != key@ ==> #[trigger] index_of(insert_member(members, key, value), other)
                == index_of(members, other),
{
    let after = insert_member(members, key, value);
    lemma_index_of(members, key@);
    lemma_index_of(after, key@);
    match index_of(members, key@) {
        Some(i) => {
            assert(keys_of(after) =~= keys_of(members));
            assert forall|other: Seq<char>| other != key@ implies #[trigger] index_of(after, other)
                == index_of(members, other) by {
                lemma_index_of_update(members, i, value, other);
            }
            lemma_index_of(after, key@);
        },
        None => {
            assert(keys_of(after) =~= keys_of(members).push(key@));
            assert(after.drop_last() =~= members);
            assert forall|other: Seq<char>| other != key@ implies #[trigger] index_of(after, other)
                == index_of(members, other) by {
                assert(after.drop_last() =~= members);
            }
            assert forall|a: int, b: int| 0 <= a < b < after.len() implies #[trigger] after[a].0@
                != #[trigger] after[b].0@ by {
                if b == members.len() {
                    assert(keys_of(members)[a] == members[a].0@);
                }
            }
        },
    }
}

/// A value replaced in place leaves every key where it was.
proof fn lemma_index_of_update(members: Seq<(String, Json)>, i: int, value: Json, key: Seq<char>)
    requires
        0 <= i < members.len(),
    ensures
        index_of(members.update(i, (members[i].0, value)), key) == index_of(members, key),
    decreases members.len(),
{
    let after = members.update(i, (members[i].0, value));
    if i < members.len() - 1 {
        assert(after.drop_last() =~= members.drop_last().update(i, (members[i].0, value)));
        lemma_index_of_update(members.drop_last(), i, value, key);
    } else {
        assert(after.drop_last() =~= members.drop_last());
    }
}

/// What inserting `entries` in order builds: each key once, in the order it
/// was first inserted, with the value it was given last.
pub proof fn lemma_inserted(entries: Seq<(String, Json)>)
    ensures
        unique_keys(inserted(entries)),
        keys_of(inserted(entries)) == first_keys(entries),
        forall|key: Seq<char>| #[trigger]
            last_value(entries, key) == match index_of(inserted(entries), key) {
                Some(i) => Some(inserted(entries)[i].1),
                None => None,
            },
    decreases entries.len(),
{
    if entries.len() == 0 {
        assert(keys_of(Seq::<(String, Json)>::empty()) =~= Seq::<Seq<char>>::empty());
    } else {
        let rest = entries.drop_last();
        let (key, value) = entries.last();
        lemma_inserted(rest);
        lemma_insert(inserted(rest), key, value);
        let after = inserted(entries);
        lemma_index_of(after, key@);
        assert forall|other: Seq<char>| #[trigger]
            last_value(entries, other) == match index_of(after, other) {
                Some(i) => Some(after[i].1),
                None => None,
            } by {
            if other != key@ {
                assert(last_value(entries, other) == last_value(rest, other));
                lemma_value_kept(inserted(rest), key, value, other);
            }
        }
    }
}

/// An insert of one key leaves every other key's value as it was.
pub proof fn lemma_value_kept(
    members: Seq<(String, Json)>,
    key: String,
    value: Json,
    other: Seq<char>,
)
    requires
        unique_keys(members),
        other != key@,
    ensures
        match index_of(insert_member(members, key, value), other) {
            Some(i) => Some(insert_member(members, key, value)[i].1),
            None => None,
        } == match index_of(members, other) {
            Some(i) => Some(members[i].1),
            None => None,
        },
{
    lemma_insert(members, key, value);
    lemma_index_of(members, other);
    lemma_index_of(members, key@);
    if let Some(i) = index_of(members, other) {
        if let Some(k) = index_of(members, key@) {
            assert(k != i);
        }
    }
}

/// `exists` moved out of a trigger: whether `p` reorders `n` members.
pub open spec fn permutes(p: Seq<int>, n: int) -> bool {
    &&& p.len() == n
    &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] p[i] < n
    &&& forall|i: int, j: int| 0 <= i < j < n ==> #[trigger] p[i] != #[trigger] p[j]
}

/// `after` holds the members of `before`, each once, in some order.
pub open spec fn reorders(before: Seq<(String, Json)>, after: Seq<(String, Json)>) -> bool {
    exists|p: Seq<int>| #[trigger]
        permutes(p, before.len() as int) && after == Seq::new(before.len(), |i: int| before[p[i]])
}

/// The keys ascend strictly, in `str`'s order.
pub open spec fn sorted_keys(members: Seq<(String, Json)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < members.len() ==> lex(
            (#[trigger] members[i]).0@,
            (#[trigger] members[j]).0@,
        ) is Less
}

/// Two texts that compare equal are the same text.
proof fn lemma_lex_equal(a: Seq<char>, b: Seq<char>)
    ensures
        lex(a, b) is Equal ==> a == b,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_lex_equal(a.drop_first(), b.drop_first());
        if lex(a, b) is Equal {
            assert(a =~= seq![a[0]] + a.drop_first());
            assert(b =~= seq![b[0]] + b.drop_first());
        }
    } else if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    }
}

/// Reordered members keep their keys unique.
pub proof fn lemma_permuted_unique(members: Seq<(String, Json)>, p: Seq<int>)
    requires
        unique_keys(members),
        permutes(p, members.len() as int),
    ensures
        unique_keys(Seq::new(members.len(), |i: int| members[p[i]])),
{
    let after = Seq::new(members.len(), |i: int| members[p[i]]);
    assert forall|i: int, j: int| 0 <= i < j < after.len() implies #[trigger] after[i].0@
        != #[trigger] after[j].0@ by {
        let (a, b) = (p[i], p[j]);
        if a < b {
            assert(members[a].0@ != members[b].0@);
        } else {
            assert(members[b].0@ != members[a].0@);
        }
    }
}

impl Object {
    /// The members, in order. Trusted: what the `IndexMap` holds.
    pub uninterp spec fn view(&self) -> Seq<(String, Json)>;

    /// Two objects with the same members are the same object. Trusted
    /// (docs/internal/proofs.md): to every proof an object is its members, the
    /// view above, which is all its `PartialEq` compares; the map's hasher and
    /// capacity are nothing a proof or a caller reads.
    #[verifier::external_body]
    pub proof fn axiom_members(a: Object, b: Object)
        requires
            a@ == b@,
        ensures
            a == b,
    {
    }
}

impl Members {
    /// The members pushed so far, in order.
    pub(crate) closed spec fn entries(&self) -> Seq<(String, Json)> {
        self.entries@
    }

    /// The object is the members pushed, inserted in order.
    pub(crate) closed spec fn wf(&self) -> bool {
        self.object@ == inserted(self.entries@)
    }
}

} // verus!

impl Json {
    /// An object from `(key, value)` members, in their order.
    pub fn object<K: Into<String>>(members: impl IntoIterator<Item = (K, Json)>) -> Json {
        Json::Object(members.into_iter().map(|(k, v)| (k.into(), v)).collect())
    }

    /// A string value.
    pub fn str(text: impl Into<String>) -> Json {
        Json::Str(text.into())
    }

    /// `text` as a string value, or `null`.
    pub fn opt_str(text: Option<impl Into<String>>) -> Json {
        text.map_or(Json::Null, |text| Json::Str(text.into()))
    }

    /// The members of an object, mutably.
    pub fn as_object_mut(&mut self) -> Option<&mut Object> {
        match self {
            Json::Object(members) => Some(members),
            _ => None,
        }
    }

    /// The value of `key`, mutably, if this is an object that has it.
    pub fn get_mut(&mut self, key: &str) -> Option<&mut Json> {
        self.as_object_mut()?.get_mut(key)
    }

    /// Parses JSON text, keeping key order.
    ///
    /// # Errors
    ///
    /// serde_json's error when `text` is not one JSON document.
    pub fn parse(text: &str) -> Result<Json, serde_json::Error> {
        serde_json::from_str(text)
    }

    /// `value` serialised with serde: a struct's fields in declaration order.
    ///
    /// # Errors
    ///
    /// serde_json's error when `value` cannot be written as JSON (a map with
    /// keys that are not strings, or a failing `Serialize`).
    pub fn from_serialize<T: Serialize + ?Sized>(value: &T) -> Result<Json, serde_json::Error> {
        serde_json::from_str(&serde_json::to_string(value)?)
    }

    /// The value of a YAML node, keys in the document's order. A key that is
    /// not a string is written as JSON writes a dict key of that type.
    pub fn from_node(node: Node<'_>) -> Json {
        match node.value() {
            NodeValue::Null => Json::Null,
            NodeValue::Bool(flag) => Json::Bool(flag),
            NodeValue::Int(integer) => Json::Int(integer),
            NodeValue::Float(float) => Json::Float(float),
            NodeValue::Str(text) | NodeValue::Datetime(text) => Json::Str(text.to_owned()),
            NodeValue::Seq(items) => Json::Array(items.iter().map(Json::from_node).collect()),
            NodeValue::Map(entries) => Json::Object(
                entries
                    .iter()
                    .map(|entry| (key_text(entry.key), Json::from_node(entry.value)))
                    .collect(),
            ),
        }
    }

    /// Whether the value holds something: it is not `null` and not an empty
    /// string, array or object. A boolean or a number is a value, `false`
    /// and `0` included.
    pub fn is_filled(&self) -> bool {
        match self {
            Json::Null => false,
            Json::Str(text) => !text.is_empty(),
            Json::Array(items) => !items.is_empty(),
            Json::Object(object) => !object.is_empty(),
            Json::Bool(_) | Json::Int(_) | Json::UInt(_) | Json::Float(_) => true,
        }
    }

    /// Whether the value names something (a UUID, a reference, a
    /// relation): a non-empty string or a number. `null`, a boolean, an
    /// array and an object name nothing.
    pub fn is_name(&self) -> bool {
        match self {
            Json::Str(text) => !text.is_empty(),
            Json::Int(_) | Json::UInt(_) | Json::Float(_) => true,
            Json::Null | Json::Bool(_) | Json::Array(_) | Json::Object(_) => false,
        }
    }

    /// The value as text, where a value goes into a message or a field that
    /// holds text: a string as it is, anything else as its compact JSON
    /// (`null`, `true`, `42`, `1.5`, `["a",1]`). The one copy (#1957).
    pub fn to_text(&self) -> String {
        match self {
            Json::Str(text) => text.clone(),
            other => other.to_compact(),
        }
    }

    /// The value as serde_json writes it on one line, UTF-8 as is.
    pub fn to_compact(&self) -> String {
        // Writing into memory cannot fail: every key is a string, and a float
        // JSON cannot carry is written `null`.
        serde_json::to_string(self).unwrap_or_default()
    }

    /// The value as serde_json's pretty printer writes it, each level
    /// indented by `indent` spaces, UTF-8 as is, without a final newline.
    pub fn to_pretty(&self, indent: usize) -> String {
        let indent = " ".repeat(indent);
        let mut bytes = Vec::new();
        let formatter = PrettyFormatter::with_indent(indent.as_bytes());
        let mut serializer = serde_json::Serializer::with_formatter(&mut bytes, formatter);
        // As in `to_compact`, writing into memory cannot fail.
        if self.serialize(&mut serializer).is_err() {
            return String::new();
        }
        // serde_json writes UTF-8.
        String::from_utf8(bytes).unwrap_or_default()
    }
}

/// A mapping key as JSON writes a dict key: a string as is, a number or a
/// boolean as its text.
fn key_text(node: Node<'_>) -> String {
    match node.value() {
        NodeValue::Str(text) | NodeValue::Datetime(text) => text.to_owned(),
        NodeValue::Int(integer) => integer.to_string(),
        NodeValue::Float(float) => float_key(float),
        NodeValue::Bool(flag) => if flag { "true" } else { "false" }.to_owned(),
        NodeValue::Null => "null".to_owned(),
        // No JSON key is a collection: its compact JSON text stands in.
        NodeValue::Seq(_) | NodeValue::Map(_) => Json::from_node(node).to_compact(),
    }
}

/// A float key as JSON writes the number (`1.0`, `1e+16`), and NaN and the
/// infinities, which JSON has no number for, as Rust prints them.
fn float_key(value: f64) -> String {
    serde_json::Number::from_f64(value)
        .map_or_else(|| value.to_string(), |number| number.to_string())
}

impl From<bool> for Json {
    fn from(value: bool) -> Json {
        Json::Bool(value)
    }
}

impl From<i64> for Json {
    fn from(value: i64) -> Json {
        Json::Int(value)
    }
}

impl From<u64> for Json {
    fn from(value: u64) -> Json {
        Json::from_u64(value)
    }
}

impl From<usize> for Json {
    fn from(value: usize) -> Json {
        Json::from_usize(value)
    }
}

impl From<f64> for Json {
    fn from(value: f64) -> Json {
        Json::Float(value)
    }
}

impl From<&str> for Json {
    fn from(text: &str) -> Json {
        Json::Str(text.to_owned())
    }
}

impl From<String> for Json {
    fn from(text: String) -> Json {
        Json::Str(text)
    }
}

impl From<Vec<Json>> for Json {
    fn from(items: Vec<Json>) -> Json {
        Json::Array(items)
    }
}

impl From<Vec<String>> for Json {
    fn from(items: Vec<String>) -> Json {
        Json::Array(items.into_iter().map(Json::Str).collect())
    }
}

impl From<Object> for Json {
    fn from(members: Object) -> Json {
        Json::Object(members)
    }
}

impl From<&serde_json::Value> for Json {
    /// A `serde_json` value, its object keys in the order it holds them
    /// (sorted, since the workspace keeps `preserve_order` off).
    fn from(value: &serde_json::Value) -> Json {
        match value {
            serde_json::Value::Null => Json::Null,
            serde_json::Value::Bool(flag) => Json::Bool(*flag),
            serde_json::Value::Number(number) => Json::from(number),
            serde_json::Value::String(text) => Json::Str(text.clone()),
            serde_json::Value::Array(items) => Json::Array(items.iter().map(Json::from).collect()),
            serde_json::Value::Object(map) => Json::Object(
                map.iter()
                    .map(|(key, value)| (key.clone(), Json::from(value)))
                    .collect(),
            ),
        }
    }
}

/// The key under which TOML's deserializer hands a date or time, as a
/// one-member table whose value is the date's text (`toml_datetime`'s private
/// field name; a test reads a date through [`TomlValue`] to hold it).
pub const TOML_DATETIME_KEY: &str = "$__toml_private_datetime";

/// A value read from TOML text, straight into [`Json`] with no `toml::Value`
/// between: keys in the order a `toml::Table` holds them (sorted), a date or
/// time, which JSON has no value for, as its text. TOML has no `null`, and no
/// integer past `i64`, so neither arrives.
///
/// A vocabulary's other keys are read this way (#1967): `toml::from_str` and
/// the catalog readers take it as their `T`.
#[derive(Debug, Clone, PartialEq)]
pub struct TomlValue(pub Json);

/// A TOML table read as an [`Object`], as [`TomlValue`] reads a value.
#[derive(Debug, Clone, PartialEq)]
pub struct TomlTable(pub Object);

impl<'de> Deserialize<'de> for TomlValue {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<TomlValue, D::Error> {
        deserializer.deserialize_any(TomlVisitor)
    }
}

impl<'de> Deserialize<'de> for TomlTable {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<TomlTable, D::Error> {
        struct TableVisitor;

        impl<'de> Visitor<'de> for TableVisitor {
            type Value = TomlTable;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("a TOML table")
            }

            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<TomlTable, A::Error> {
                match read_table(map)? {
                    Table::Members(members) => Ok(TomlTable(members)),
                    Table::Date(text) => Err(A::Error::invalid_type(Unexpected::Str(&text), &self)),
                }
            }
        }

        deserializer.deserialize_any(TableVisitor)
    }
}

/// What TOML's deserializer hands as a map: a table, or a date's text.
enum Table {
    Members(Object),
    Date(String),
}

/// A table as TOML's deserializer gives it, in document order: its members,
/// sorted by key as a `toml::Table` holds them, or the text of a date.
fn read_table<'de, A: MapAccess<'de>>(mut map: A) -> Result<Table, A::Error> {
    let mut members = Members::new();
    while let Some(key) = map.next_key::<String>()? {
        if members.is_empty() && key == TOML_DATETIME_KEY {
            return Ok(Table::Date(map.next_value()?));
        }
        let TomlValue(value) = map.next_value()?;
        members.push(key, value);
    }
    let mut members = members.finish();
    if !members.keys().is_sorted() {
        members.sort_keys();
    }
    Ok(Table::Members(members))
}

struct TomlVisitor;

impl<'de> Visitor<'de> for TomlVisitor {
    type Value = TomlValue;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a TOML value")
    }

    fn visit_bool<E>(self, value: bool) -> Result<TomlValue, E> {
        Ok(TomlValue(Json::Bool(value)))
    }

    fn visit_i64<E>(self, value: i64) -> Result<TomlValue, E> {
        Ok(TomlValue(Json::Int(value)))
    }

    fn visit_u64<E>(self, value: u64) -> Result<TomlValue, E> {
        Ok(TomlValue(Json::from(value)))
    }

    fn visit_f64<E>(self, value: f64) -> Result<TomlValue, E> {
        Ok(TomlValue(Json::Float(value)))
    }

    fn visit_str<E>(self, value: &str) -> Result<TomlValue, E> {
        Ok(TomlValue(Json::Str(value.to_owned())))
    }

    fn visit_string<E>(self, value: String) -> Result<TomlValue, E> {
        Ok(TomlValue(Json::Str(value)))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<TomlValue, A::Error> {
        let mut items = Vec::with_capacity(seq.size_hint().unwrap_or(0));
        while let Some(TomlValue(item)) = seq.next_element()? {
            items.push(item);
        }
        Ok(TomlValue(Json::Array(items)))
    }

    fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<TomlValue, A::Error> {
        Ok(TomlValue(match read_table(map)? {
            Table::Members(members) => Json::Object(members),
            Table::Date(text) => Json::Str(text),
        }))
    }
}

impl From<&serde_json::Number> for Json {
    fn from(number: &serde_json::Number) -> Json {
        Json::from_whole(number.as_i64(), number.as_u64()).unwrap_or_else(|| {
            // A number that is neither i64 nor u64 is an f64 in serde_json.
            Json::Float(number.as_f64().unwrap_or(f64::NAN))
        })
    }
}

impl Serialize for Object {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        // In the members' order: `member_at` is the proofs' view of it.
        let mut map = serializer.serialize_map(Some(self.count()))?;
        let mut index = 0;
        while let Some((key, value)) = self.member_at(index) {
            map.serialize_entry(key, value)?;
            index += 1;
        }
        map.end()
    }
}

impl<'de> Deserialize<'de> for Object {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Object, D::Error> {
        struct ObjectVisitor;

        impl<'de> Visitor<'de> for ObjectVisitor {
            type Value = Object;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("a JSON object")
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Object, A::Error> {
                let mut members = Members::with_capacity(map.size_hint().unwrap_or(0));
                while let Some((key, value)) = map.next_entry::<String, Json>()? {
                    members.push(key, value);
                }
                Ok(members.finish())
            }
        }

        deserializer.deserialize_map(ObjectVisitor)
    }
}

impl Serialize for Json {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Json::Null => serializer.serialize_unit(),
            Json::Bool(value) => serializer.serialize_bool(*value),
            Json::Int(value) => serializer.serialize_i64(*value),
            Json::UInt(value) => serializer.serialize_u64(*value),
            Json::Float(value) => serializer.serialize_f64(*value),
            Json::Str(text) => serializer.serialize_str(text),
            Json::Array(items) => {
                let mut seq = serializer.serialize_seq(Some(items.len()))?;
                for item in items {
                    seq.serialize_element(item)?;
                }
                seq.end()
            }
            Json::Object(members) => {
                let mut map = serializer.serialize_map(Some(members.len()))?;
                for (key, value) in members {
                    map.serialize_entry(key, value)?;
                }
                map.end()
            }
        }
    }
}

/// Reads any serde value, keys in the order they come.
impl<'de> Deserialize<'de> for Json {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Json, D::Error> {
        deserializer.deserialize_any(JsonVisitor)
    }
}

struct JsonVisitor;

impl<'de> Visitor<'de> for JsonVisitor {
    type Value = Json;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a JSON value")
    }

    fn visit_unit<E>(self) -> Result<Json, E> {
        Ok(Json::Null)
    }

    fn visit_none<E>(self) -> Result<Json, E> {
        Ok(Json::Null)
    }

    fn visit_some<D: Deserializer<'de>>(self, deserializer: D) -> Result<Json, D::Error> {
        Json::deserialize(deserializer)
    }

    fn visit_bool<E>(self, value: bool) -> Result<Json, E> {
        Ok(Json::Bool(value))
    }

    fn visit_i64<E>(self, value: i64) -> Result<Json, E> {
        Ok(Json::Int(value))
    }

    fn visit_u64<E>(self, value: u64) -> Result<Json, E> {
        Ok(Json::from(value))
    }

    fn visit_f64<E>(self, value: f64) -> Result<Json, E> {
        Ok(Json::Float(value))
    }

    fn visit_str<E>(self, value: &str) -> Result<Json, E> {
        Ok(Json::Str(value.to_owned()))
    }

    fn visit_string<E>(self, value: String) -> Result<Json, E> {
        Ok(Json::Str(value))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Json, A::Error> {
        let mut items = Vec::with_capacity(seq.size_hint().unwrap_or(0));
        while let Some(item) = seq.next_element()? {
            items.push(item);
        }
        Ok(Json::Array(items))
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Json, A::Error> {
        let mut members = Members::with_capacity(map.size_hint().unwrap_or(0));
        while let Some((key, value)) = map.next_entry::<String, Json>()? {
            members.push(key, value);
        }
        Ok(Json::Object(members.finish()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `with_capacity` makes the room it is asked for, and holds nothing.
    #[test]
    fn an_object_with_capacity_is_empty_with_room() {
        let object = Object::with_capacity(16);
        assert_eq!(object.count(), 0);
        assert!(object.0.capacity() >= 16, "{}", object.0.capacity());
    }

    /// `take` gives the member's value and leaves the others in order; a key not
    /// there gives nothing.
    #[test]
    fn take_gives_the_member_s_value_or_nothing() {
        let mut object = Object::new();
        object.put("a".to_owned(), Json::Int(1));
        object.put("b".to_owned(), Json::Bool(true));
        object.put("c".to_owned(), Json::Int(3));
        assert_eq!(object.take("z"), None);
        assert_eq!(object.take("b"), Some(Json::Bool(true)));
        assert_eq!(object.take("b"), None);
        let keys: Vec<&str> = object.0.keys().map(String::as_str).collect();
        assert_eq!(keys, ["a", "c"]);
    }

    /// `member_at` gives the members in order, by name and value, and nothing past
    /// the last.
    #[test]
    fn member_at_gives_the_member_at_a_place() {
        let mut object = Object::new();
        object.put("b".to_owned(), Json::Int(2));
        object.put("a".to_owned(), Json::Int(1));
        let at = |i| {
            object
                .member_at(i)
                .map(|(name, one)| (name.as_str(), one.clone()))
        };
        assert_eq!(at(0), Some(("b", Json::Int(2))));
        assert_eq!(at(1), Some(("a", Json::Int(1))));
        assert_eq!(at(2), None);
        assert_eq!(object.count(), 2);
    }

    /// A typed read of the value is the typed read of its text.
    #[test]
    fn a_value_is_read_as_its_text_is() {
        #[derive(Debug, PartialEq, serde::Deserialize)]
        struct Row {
            id: u32,
            name: String,
            #[serde(default)]
            tags: Vec<String>,
            ratio: Option<f64>,
        }
        let text = r#"{"id":7,"name":"é\n","tags":["a","b"],"ratio":1.50,"extra":{"k":[1]}}"#;
        let json = Json::parse(text).unwrap();
        let read: Row = json.deserialize_as().unwrap();
        assert_eq!(read, serde_json::from_str::<Row>(text).unwrap());
        assert_eq!(read.ratio, Some(1.5));
        // A whole number above `u64::MAX` is a float, as the parser gives it.
        let big = Json::parse("[340282366920938463463374607431768211455]").unwrap();
        assert!(big.deserialize_as::<Vec<u128>>().is_err());
        assert_eq!(big.deserialize_as::<Vec<f64>>().unwrap().len(), 1);
        assert!(json.deserialize_as::<Vec<u32>>().is_err());
    }

    /// A string is its own text, unquoted and unescaped; anything else is
    /// its compact JSON, UTF-8 as is (#1957).
    #[test]
    fn a_string_is_its_own_text_and_anything_else_its_json() {
        assert_eq!(Json::Str("é \"😀\"\n".into()).to_text(), "é \"😀\"\n");
        assert_eq!(Json::Str(String::new()).to_text(), "");
        assert_eq!(Json::Null.to_text(), "null");
        assert_eq!(Json::Bool(true).to_text(), "true");
        assert_eq!(Json::Int(-42).to_text(), "-42");
        assert_eq!(Json::Float(1.5).to_text(), "1.5");
        let value =
            Json::parse(r#"{"é": ["😀", 1, null, true, 1.5], "a": {}}"#).unwrap_or(Json::Null);
        assert_eq!(value.to_text(), r#"{"é":["😀",1,null,true,1.5],"a":{}}"#);
    }

    /// A float written and read back is the same float, bit for bit, as a
    /// `Deployer`'s body is (written with `to_compact`, read with
    /// `serde_json` into `Json`): 17 significant digits and exponents far
    /// from zero included. serde_json's default parser is not exact for
    /// these (`123456789.12345679` came back `123456789.1234568`); the
    /// workspace turns on its `float_roundtrip`. A `--workspace` build had it
    /// already (`jsonschema`, through `xtask`, turns it on, and features add up),
    /// so this test guards the builds of one package: the command line, the
    /// wheel, the npm package and CI's `-p` runs.
    #[test]
    fn floats_round_trip_exactly() {
        for value in [
            123_456_789.123_456_79_f64,
            1.234_567_890_123_456_8e-300,
            2.718_281_828_459_045e-200,
            0.300_000_000_000_000_04,
            1.797_693_134_862_315_7e308,
            5e-324,
            1.234_567_890_123_456_8e22,
        ] {
            let text = Json::Float(value).to_compact();
            for read in [
                Json::parse(&text).unwrap(),
                serde_json::from_slice::<Json>(text.as_bytes()).unwrap(),
            ] {
                assert!(
                    matches!(read, Json::Float(back) if back.to_bits() == value.to_bits()),
                    "{text} read back as {read:?}"
                );
            }
        }
    }

    /// A document holds a `Json` per value: an object must not make every
    /// number and string as large as an `IndexMap`.
    #[test]
    fn a_value_is_as_large_as_a_string() {
        assert_eq!(size_of::<Json>(), size_of::<String>() + size_of::<usize>());
    }

    #[test]
    fn an_object_is_built_and_read_like_its_map() {
        let mut object = Object::from([("b".to_owned(), Json::Int(1))]);
        object.insert("a".to_owned(), Json::Int(2));
        object.extend([("c".to_owned(), Json::Int(3))]);
        let keys: Vec<&str> = (&object).into_iter().map(|(key, _)| key.as_str()).collect();
        assert_eq!(keys, ["b", "a", "c"]);
        let owned: Vec<String> = object.clone().into_iter().map(|(key, _)| key).collect();
        assert_eq!(owned, ["b", "a", "c"]);
        assert_eq!(object.into_map().len(), 3);
    }

    #[test]
    fn objects_keep_their_key_order_through_a_round_trip() {
        let text = r#"{"z":1,"a":[true,null,{"y":"x","b":2.5}],"m":18446744073709551615,"n":-3}"#;
        let json = Json::parse(text).unwrap();
        assert_eq!(json.to_compact(), text);
        assert_eq!(json.get("m"), Some(&Json::UInt(u64::MAX)));
        assert_eq!(json.get("n").and_then(Json::as_i64), Some(-3));
    }

    #[test]
    fn writes_the_bytes_serde_json_writes_for_the_same_document() {
        // With keys already sorted, serde_json's own Value is the reference:
        // the same numbers, escapes and layout, byte for byte.
        let text = r#"{"a":[1,-2,2.5,1e300,120.0,18446744073709551615],"b":"é — 😀\n\"\\\u0001","c":{},"d":[],"e":null,"f":false}"#;
        let ours = Json::parse(text).unwrap();
        let reference: serde_json::Value = serde_json::from_str(text).unwrap();
        assert_eq!(
            ours.to_compact(),
            serde_json::to_string(&reference).unwrap()
        );
        assert_eq!(
            ours.to_pretty(2),
            serde_json::to_string_pretty(&reference).unwrap()
        );
        assert_eq!(Json::from(&reference), ours);
    }

    #[test]
    fn pretty_indents_by_the_given_width_and_keeps_empty_containers_inline() {
        let json = Json::object([
            ("b", Json::Array(vec![Json::from("x"), Json::Array(vec![])])),
            ("a", Json::Object(Object::new())),
        ]);
        assert_eq!(
            json.to_pretty(4),
            "{\n    \"b\": [\n        \"x\",\n        []\n    ],\n    \"a\": {}\n}"
        );
        assert_eq!(
            json.to_pretty(2),
            "{\n  \"b\": [\n    \"x\",\n    []\n  ],\n  \"a\": {}\n}"
        );
    }

    #[test]
    fn floats_keep_their_point_and_non_finite_ones_are_null() {
        assert_eq!(Json::Float(120.0).to_compact(), "120.0");
        assert_eq!(Json::Float(1e16).to_compact(), "1e+16");
        assert_eq!(Json::Float(f64::NAN).to_compact(), "null");
        assert_eq!(Json::Float(f64::INFINITY).to_compact(), "null");
    }

    #[test]
    fn a_repeated_key_keeps_its_first_place_and_its_last_value() {
        let json = Json::parse(r#"{"a":1,"b":2,"a":3}"#).unwrap();
        assert_eq!(json.to_compact(), r#"{"a":3,"b":2}"#);
        let mut members = Object::new();
        members.insert("x".into(), Json::Int(1));
        members.insert("y".into(), Json::Int(2));
        members.insert("x".into(), Json::Int(3));
        assert_eq!(Json::Object(members).to_compact(), r#"{"x":3,"y":2}"#);
    }

    #[test]
    fn a_serialised_value_keeps_its_field_order() {
        #[derive(serde::Serialize)]
        struct Model {
            zeta: u8,
            alpha: Option<&'static str>,
            nested: Vec<f64>,
            big: u64,
        }
        let json = Json::from_serialize(&Model {
            zeta: 1,
            alpha: None,
            nested: vec![0.5],
            big: u64::MAX,
        })
        .unwrap();
        assert_eq!(
            json.to_compact(),
            r#"{"zeta":1,"alpha":null,"nested":[0.5],"big":18446744073709551615}"#
        );
    }

    #[test]
    fn numbers_take_the_narrowest_variant() {
        assert_eq!(Json::from(5_u64), Json::Int(5));
        assert_eq!(Json::from(u64::MAX), Json::UInt(u64::MAX));
        assert_eq!(Json::from(7_usize), Json::Int(7));
        assert_eq!(
            Json::from(&serde_json::Number::from_f64(2.5).unwrap()),
            Json::Float(2.5)
        );
        assert_eq!(Json::Int(-1).as_u64(), None);
        assert_eq!(Json::UInt(u64::MAX).as_u64(), Some(u64::MAX));
    }

    /// `as_i64` reads every whole number that fits, whichever variant holds
    /// it: the command line's log writes a `u64` field as `UInt` (#2624).
    #[test]
    fn as_i64_reads_a_small_unsigned_value() {
        assert_eq!(Json::UInt(5).as_i64(), Some(5));
        assert_eq!(Json::UInt(i64::MAX.unsigned_abs()).as_i64(), Some(i64::MAX));
        assert_eq!(Json::UInt(i64::MAX.unsigned_abs() + 1).as_i64(), None);
        assert_eq!(Json::UInt(u64::MAX).as_i64(), None);
    }

    #[test]
    fn accessors_read_their_variant_only() {
        let mut json = Json::object([("a", Json::str("x")), ("b", Json::from(true))]);
        assert_eq!(json.get("a").and_then(Json::as_str), Some("x"));
        assert_eq!(json.get("b").and_then(Json::as_bool), Some(true));
        assert_eq!(json.get("c"), None);
        assert_eq!(Json::Null.get("a"), None);
        assert!(Json::opt_str(None::<String>).is_null());
        assert_eq!(Json::opt_str(Some("y")), Json::str("y"));
        if let Some(value) = json.get_mut("a") {
            *value = Json::from(vec!["p".to_owned()]);
        }
        assert_eq!(json.to_compact(), r#"{"a":["p"],"b":true}"#);
        assert_eq!(json.as_array(), None);
        assert_eq!(Json::default(), Json::Null);
    }

    /// A node becomes its JSON, keys in the document's order, a non-string
    /// key as JSON writes it.
    #[test]
    fn a_node_becomes_its_json() {
        let document = crate::node::load("b: 1\na: [x, 2.5, true, ~]\n1: k\n").unwrap();
        let json = Json::from_node(document.root_node().unwrap());
        assert_eq!(
            json.to_compact(),
            r#"{"b":1,"a":["x",2.5,true,null],"1":"k"}"#
        );
    }

    /// A value is read by its type: `false` and `0` are values, not empty
    /// ones; only `true` is true; a name is text or a number.
    #[test]
    fn values_are_read_by_their_type() {
        assert!(!Json::Null.is_filled());
        assert!(!Json::Str(String::new()).is_filled());
        assert!(!Json::Array(vec![]).is_filled());
        assert!(!Json::Object(Object::new()).is_filled());
        for value in [
            Json::Bool(false),
            Json::Int(0),
            Json::Float(0.0),
            Json::UInt(u64::MAX),
            Json::Str("x".into()),
        ] {
            assert!(value.is_filled(), "{value:?}");
        }
        assert!(Json::Bool(true).is_true());
        for value in [Json::Bool(false), Json::Int(1), Json::Str("true".into())] {
            assert!(!value.is_true(), "{value:?}");
        }
        assert!(Json::Int(0).is_name());
        assert!(Json::UInt(u64::MAX).is_name());
        assert!(Json::Str("u-1".into()).is_name());
        for value in [
            Json::Null,
            Json::Bool(true),
            Json::Str(String::new()),
            Json::Array(vec![Json::Int(1)]),
        ] {
            assert!(!value.is_name(), "{value:?}");
        }
    }

    #[test]
    fn float_keys_are_written_as_json_writes_the_number() {
        assert_eq!(float_key(1.0), "1.0");
        assert_eq!(float_key(2.5), "2.5");
        assert_eq!(float_key(1e16), "1e+16");
        assert_eq!(float_key(1e-5), "0.00001");
        assert_eq!(float_key(f64::NAN), "NaN");
        assert_eq!(float_key(f64::NEG_INFINITY), "-inf");
    }

    /// An object is read and written alone, its keys in order.
    #[test]
    fn an_object_alone_round_trips_in_order() {
        let object: Object = serde_json::from_str(r#"{"z":1,"a":[true]}"#).unwrap();
        assert_eq!(
            serde_json::to_string(&object).unwrap(),
            r#"{"z":1,"a":[true]}"#
        );
        let refused = serde_json::from_str::<Object>("[1]")
            .unwrap_err()
            .to_string();
        assert!(refused.contains("a JSON object"), "{refused}");
    }

    /// A value read from TOML text keeps every scalar as written: integers to
    /// the `i64` bounds, floats (the infinities and NaN included), non-ASCII
    /// text, a date as its text, and tables and arrays nested, in the table's
    /// key order.
    #[test]
    fn a_toml_value_reads_scalar_for_scalar() {
        let TomlTable(object) = toml::from_str(
            r#"
big = 9223372036854775807
small = -9223372036854775808
float = 1.0
huge = 1e300
nan = nan
inf = -inf
yes = true
text = "日本 é 😀 \"quoted\""
when = 2024-05-06T07:08:09Z
day = 2024-05-06
list = [1, "é", [2.5], { k = "v" }]
[nested.deeper]
"dotted.key" = "x"
"#,
        )
        .unwrap();
        let keys: Vec<&str> = object.keys().map(String::as_str).collect();
        let mut sorted = keys.clone();
        sorted.sort_unstable();
        assert_eq!(keys, sorted, "a TOML table is read in its key order");
        assert_eq!(object["big"], Json::Int(i64::MAX));
        assert_eq!(object["small"], Json::Int(i64::MIN));
        assert_eq!(object["float"], Json::Float(1.0));
        assert_eq!(object["huge"], Json::Float(1e300));
        assert!(matches!(object["nan"], Json::Float(value) if value.is_nan()));
        assert_eq!(object["inf"], Json::Float(f64::NEG_INFINITY));
        assert_eq!(object["yes"], Json::Bool(true));
        assert_eq!(object["text"], Json::str("日本 é 😀 \"quoted\""));
        assert_eq!(object["when"], Json::str("2024-05-06T07:08:09Z"));
        assert_eq!(object["day"], Json::str("2024-05-06"));
        assert_eq!(object["list"].to_compact(), r#"[1,"é",[2.5],{"k":"v"}]"#);
        assert_eq!(
            object["nested"]
                .get("deeper")
                .and_then(|deeper| deeper.get("dotted.key")),
            Some(&Json::str("x"))
        );
    }

    /// A table whose deserializer hands its members out of key order is read in
    /// key order all the same, each value with its key (`toml` itself may be
    /// built to keep the document's order).
    #[test]
    fn a_table_handed_out_of_key_order_is_read_in_key_order() {
        let members = [("b", 1_i64), ("é", 2), ("a", 3), ("B", 4)].into_iter();
        let map = serde::de::value::MapDeserializer::<_, serde::de::value::Error>::new(members);
        let TomlTable(read) = TomlTable::deserialize(map).unwrap();
        assert_eq!(
            Json::Object(read).to_compact(),
            r#"{"B":4,"a":3,"b":1,"é":2}"#
        );
    }

    /// What `toml::Value` held, converted by hand: the reading this one
    /// replaced, which every document must still read as.
    fn through_toml_value(value: toml::Value) -> Json {
        match value {
            toml::Value::String(text) => Json::Str(text),
            toml::Value::Integer(number) => Json::Int(number),
            toml::Value::Float(number) => Json::Float(number),
            toml::Value::Boolean(flag) => Json::Bool(flag),
            toml::Value::Datetime(datetime) => Json::Str(datetime.to_string()),
            toml::Value::Array(items) => {
                Json::Array(items.into_iter().map(through_toml_value).collect())
            }
            toml::Value::Table(table) => Json::Object(
                table
                    .into_iter()
                    .map(|(key, value)| (key, through_toml_value(value)))
                    .collect(),
            ),
        }
    }

    /// Read straight into `Json`, a document is what it was read as through a
    /// `toml::Table`: values, and the order of every table's keys, nested
    /// ones, tables of an array, inline tables and dates in arrays included.
    #[test]
    fn a_toml_table_reads_as_it_did_through_toml_value() {
        let text = r#"
zeta = 1
alpha = [ { y = 1, x = [2024-05-06, 07:08:09, 2024-05-06T07:08:09.123456+02:00] }, 2 ]
"quoted key" = { b = { d = 1, c = 2 }, a = 3 }
beta = "x"
[[tables]]
n = 2
m = { q = 1, p = 2 }
[[tables]]
[tables.sub]
two = 2
one = 1
[later]
b = 1
a = 2
"#;
        let table: toml::Table = toml::from_str(text).unwrap();
        let TomlTable(read) = toml::from_str(text).unwrap();
        assert_eq!(
            Json::Object(read).to_compact(),
            through_toml_value(toml::Value::Table(table)).to_compact()
        );
    }
}
