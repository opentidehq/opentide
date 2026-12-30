//! The members of a request body, put in one at a time.
//!
//! Each function says what it puts and that every other member stays as it was,
//! so the proof of a platform's body reads as the list of its fields: which
//! value the author wrote is under which key ([`text_at`], [`whole_at`],
//! [`members_at`]), and that nothing else is sent.
//!
//! Proved with Verus over the members of the object. A normal build erases the
//! specs and proofs.

#[cfg(verus_keep_ghost)]
use opentide_core::json::{
    index_of, insert_member, lemma_index_of, lemma_insert, lemma_value_kept, unique_keys, whole,
};
use vstd::prelude::*;

use crate::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use crate::rule::CompileError;
use crate::typed::set;

/// `body` with `value` under `key`, in the place of the value it had.
#[verus_spec(
    ensures
        value_of(final(body)@, key@) == Some(value),
        same_but(old(body)@, final(body)@, key@),
)]
pub fn put(body: &mut Object, key: &str, value: Json) {
    let key = key.to_owned();
    body.put(key, value);
    proof! {
        lemma_unique_before(old(body)@, key, value);
        lemma_insert(old(body)@, key, value);
        assert forall|other: Seq<char>| other != key@ implies
            #[trigger] value_of(body@, other) == value_of(old(body)@, other) by {
            lemma_value_kept(old(body)@, key, value, other);
        }
    }
}

/// [`put`] of a text.
#[verus_spec(
    ensures
        text_at(final(body)@, key@) == Some(text@),
        same_but(old(body)@, final(body)@, key@),
)]
pub(crate) fn put_text(body: &mut Object, key: &str, text: &str) {
    put(body, key, Json::Str(text.to_owned()));
}

/// [`put`] of a text the block sets; one it leaves out is not sent.
#[verus_spec(
    ensures
        text matches Some(text) ==> text_at(final(body)@, key@) == Some(text@),
        text is Some ==> same_but(old(body)@, final(body)@, key@),
        text is None ==> final(body)@ == old(body)@,
)]
pub(crate) fn put_set(body: &mut Object, key: &str, text: Option<&String>) {
    if let Some(text) = text {
        put_text(body, key, text);
    }
}

/// [`put`] of a whole number.
#[verus_spec(
    ensures
        whole_at(final(body)@, key@) == Some(number as int),
        same_but(old(body)@, final(body)@, key@),
)]
pub(crate) fn put_whole(body: &mut Object, key: &str, number: i64) {
    put(body, key, Json::Int(number));
}

/// [`put`] of an object.
#[verus_spec(
    ensures
        members_at(final(body)@, key@) == Some(members@),
        same_but(old(body)@, final(body)@, key@),
)]
pub(crate) fn put_members(body: &mut Object, key: &str, members: Object) {
    put(body, key, Json::Object(members));
}

/// The text the block sets, else `other`: an empty one is not set.
#[verus_spec(r => ensures r@ == filled_or(*value, other@))]
pub(crate) fn filled<'a>(value: &'a Option<String>, other: &'a str) -> &'a str {
    match set(value.as_ref()) {
        Some(text) => text,
        None => other,
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The value of `key`, if `members` has it.
pub open spec fn value_of(members: Seq<(String, Json)>, key: Seq<char>) -> Option<Json> {
    match index_of(members, key) {
        Some(i) => Some(members[i].1),
        None => None,
    }
}

/// Every field but `key` has the value it had, or is still absent.
pub open spec fn same_but(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    key: Seq<char>,
) -> bool {
    forall|other: Seq<char>|
        other != key ==> #[trigger] value_of(after, other) == value_of(before, other)
}

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCompileError(CompileError);

/// The text a key sets, empty included.
pub open spec fn as_set(value: Option<String>) -> Option<Seq<char>> {
    match value {
        Some(text) => Some(text@),
        None => None,
    }
}

/// The text a key sets; an empty one is not set.
pub open spec fn text_set(value: Option<String>) -> Option<Seq<char>> {
    match value {
        Some(text) if text@.len() > 0 => Some(text@),
        _ => None,
    }
}

/// The text a key sets, else `other`; an empty one is not set.
pub open spec fn filled_or(value: Option<String>, other: Seq<char>) -> Seq<char> {
    match text_set(value) {
        Some(text) => text,
        None => other,
    }
}

/// The text under `key`, if that is what `members` has there.
pub open spec fn text_at(members: Seq<(String, Json)>, key: Seq<char>) -> Option<Seq<char>> {
    match value_of(members, key) {
        Some(Json::Str(text)) => Some(text@),
        _ => None,
    }
}

/// The whole number under `key`.
pub open spec fn whole_at(members: Seq<(String, Json)>, key: Seq<char>) -> Option<int> {
    match value_of(members, key) {
        Some(value) => whole(value),
        None => None,
    }
}

/// The members of the object under `key`.
pub open spec fn members_at(members: Seq<(String, Json)>, key: Seq<char>) -> Option<
    Seq<(String, Json)>,
> {
    match value_of(members, key) {
        Some(Json::Object(object)) => Some(object@),
        _ => None,
    }
}

/// Nothing but `keys` is in `members`.
pub open spec fn only(members: Seq<(String, Json)>, keys: Set<Seq<char>>) -> bool {
    forall|key: Seq<char>| #[trigger] value_of(members, key) is Some ==> keys.contains(key)
}

/// An object with no member has no value.
pub(crate) proof fn lemma_empty(members: Seq<(String, Json)>)
    requires
        members.len() == 0,
    ensures
        forall|key: Seq<char>| #[trigger] value_of(members, key) is None,
{
}

/// The keys were unique before an insert that leaves them unique.
proof fn lemma_unique_before(members: Seq<(String, Json)>, key: String, value: Json)
    requires
        unique_keys(insert_member(members, key, value)),
    ensures
        unique_keys(members),
{
    let after = insert_member(members, key, value);
    lemma_index_of(members, key@);
    assert forall|i: int, j: int| 0 <= i < j < members.len() implies #[trigger] members[i].0@
        != #[trigger] members[j].0@ by {
        assert(after[i].0@ == members[i].0@);
        assert(after[j].0@ == members[j].0@);
    }
}

} // verus!

/// A copy of each of `values`, in order.
#[verus_spec(r => ensures r@ == values@)]
pub(crate) fn copies(values: &[Json]) -> Vec<Json> {
    let mut all = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= values@.len(),
            all@ == values@.take(at as int),
        decreases values@.len() - at,
    ))]
    while at < values.len() {
        all.push(values[at].copied());
        proof! { assert(all@ =~= values@.take(at + 1)); }
        at += 1;
    }
    proof! { assert(values@.take(at as int) =~= values@); }
    all
}

/// [`put`] of an array of texts.
#[verus_spec(
    ensures
        texts_at(final(body)@, key@) == Some(views(texts@)),
        same_but(old(body)@, final(body)@, key@),
)]
pub(crate) fn put_texts(body: &mut Object, key: &str, texts: &[String]) {
    let mut all = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= texts@.len(),
            all@.len() == at,
            forall|i: int| 0 <= i < at ==> #[trigger] string_of(all@[i]) == Some(texts@[i]@),
        decreases texts@.len() - at,
    ))]
    while at < texts.len() {
        all.push(Json::Str(texts[at].as_str().to_owned()));
        at += 1;
    }
    proof_decl! { let ghost written = all; }
    put(body, key, Json::Array(all));
    proof! {
        assert(forall|i: int| 0 <= i < written@.len() ==> #[trigger] string_of(written@[i]) is Some);
        assert(Seq::new(written@.len(), |i: int| string_of(written@[i])->Some_0) =~= views(texts@));
    }
}

/// Each of `tags` added to `unique`, but `skip` and any it holds already.
#[verus_spec(
    ensures
        views(final(unique)@) == added(views(old(unique)@), views(tags@), skipped(skip)),
)]
pub(crate) fn add_once(unique: &mut Vec<String>, tags: &[String], skip: Option<&str>) {
    let mut at = 0;
    proof! { assert(views(tags@).take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= tags@.len(),
            views(unique@) == added(
                views(old(unique)@),
                views(tags@).take(at as int),
                skipped(skip),
            ),
        decreases tags@.len() - at,
    ))]
    while at < tags.len() {
        let tag = tags[at].as_str();
        proof! {
            assert(views(tags@).take(at + 1).drop_last() =~= views(tags@).take(at as int));
            assert(views(tags@).take(at + 1).last() == tag@);
        }
        let is_skipped = match skip {
            Some(skip) => tag == skip,
            None => false,
        };
        if !is_skipped && !holds(unique, tag) {
            proof_decl! { let ghost held = unique@; }
            unique.push(tag.to_owned());
            proof! { assert(views(unique@) =~= views(held).push(tag@)); }
        }
        at += 1;
    }
    proof! { assert(views(tags@).take(at as int) =~= views(tags@)); }
}

/// Whether `list` holds `text`.
#[verus_spec(r => ensures r == views(list@).contains(text@))]
pub(crate) fn holds(list: &[String], text: &str) -> bool {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= list@.len(),
            forall|i: int| 0 <= i < at ==> #[trigger] list@[i]@ != text@,
        decreases list@.len() - at,
    ))]
    while at < list.len() {
        if list[at].as_str() == text {
            proof! { assert(views(list@)[at as int] == text@); }
            return true;
        }
        at += 1;
    }
    false
}

/// What `made` makes of each of `items`, in order.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < items@.len() ==> call_requires(made, (&#[trigger] items@[i],)),
    ensures
        r@.len() == items@.len(),
        forall|i: int| 0 <= i < r@.len() ==> call_ensures(made, (&items@[i],), #[trigger] r@[i]),
)]
pub(crate) fn each<T, F: Fn(&T) -> Json>(items: &[T], made: F) -> Vec<Json> {
    let mut all = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= items@.len(),
            all@.len() == at,
            forall|i: int| 0 <= i < items@.len() ==> call_requires(made, (&#[trigger] items@[i],)),
            forall|i: int| 0 <= i < at ==> call_ensures(made, (&items@[i],), #[trigger] all@[i]),
        decreases items@.len() - at,
    ))]
    while at < items.len() {
        all.push(made(&items[at]));
        at += 1;
    }
    all
}

/// The value of `key`, if `json` is an object that has it.
#[verus_spec(r =>
    ensures
        r matches Some(value) ==> got_of(*json, key@) == Some(*value),
        r is None ==> got_of(*json, key@) is None,
)]
pub(crate) fn got<'a>(json: &'a Json, key: &str) -> Option<&'a Json> {
    proof! {
        if let Json::Object(members) = json {
            lemma_index_of(members@, key@);
        }
    }
    json.get(key)
}

verus! {

/// The characters of each text.
pub open spec fn views(texts: Seq<String>) -> Seq<Seq<char>> {
    Seq::new(texts.len(), |i: int| texts[i]@)
}

/// The text a value is, if it is one.
pub open spec fn string_of(value: Json) -> Option<Seq<char>> {
    match value {
        Json::Str(text) => Some(text@),
        _ => None,
    }
}

/// The texts of the array under `key`, if it is an array of texts.
pub open spec fn texts_at(members: Seq<(String, Json)>, key: Seq<char>) -> Option<Seq<Seq<char>>> {
    match value_of(members, key) {
        Some(Json::Array(items)) => if forall|i: int|
            0 <= i < items@.len() ==> #[trigger] string_of(items@[i]) is Some {
            Some(Seq::new(items@.len(), |i: int| string_of(items@[i])->Some_0))
        } else {
            None
        },
        _ => None,
    }
}

/// The text to skip.
pub open spec fn skipped(skip: Option<&str>) -> Option<Seq<char>> {
    match skip {
        Some(skip) => Some(skip@),
        None => None,
    }
}

/// `held` and then each of `tags` in turn, unless it is `skip` or held already.
pub open spec fn added(
    held: Seq<Seq<char>>,
    tags: Seq<Seq<char>>,
    skip: Option<Seq<char>>,
) -> Seq<Seq<char>>
    decreases tags.len(),
{
    if tags.len() == 0 {
        held
    } else {
        let before = added(held, tags.drop_last(), skip);
        if Some(tags.last()) == skip || before.contains(tags.last()) {
            before
        } else {
            before.push(tags.last())
        }
    }
}

/// Adding `first` and then `second` is adding them as one list.
pub(crate) proof fn lemma_added_twice(
    held: Seq<Seq<char>>,
    first: Seq<Seq<char>>,
    second: Seq<Seq<char>>,
    skip: Option<Seq<char>>,
)
    ensures
        added(added(held, first, skip), second, skip) == added(held, first + second, skip),
    decreases second.len(),
{
    if second.len() == 0 {
        assert(first + second =~= first);
    } else {
        lemma_added_twice(held, first, second.drop_last(), skip);
        assert((first + second).drop_last() =~= first + second.drop_last());
        assert((first + second).last() == second.last());
    }
}

/// The value of `key`, if `json` is an object that has it.
pub open spec fn got_of(json: Json, key: Seq<char>) -> Option<Json> {
    match json {
        Json::Object(members) => value_of(members@, key),
        _ => None,
    }
}

/// The elements of the array under `key`, if that is what `members` has there.
pub open spec fn array_at(members: Seq<(String, Json)>, key: Seq<char>) -> Option<Seq<Json>> {
    match value_of(members, key) {
        Some(Json::Array(items)) => Some(items@),
        _ => None,
    }
}

/// `text` is under `key`; with no text, the key is absent.
pub open spec fn text_or_absent(
    members: Seq<(String, Json)>,
    key: Seq<char>,
    text: Option<Seq<char>>,
) -> bool {
    match text {
        Some(text) => text_at(members, key) == Some(text),
        None => value_of(members, key) is None,
    }
}

/// The texts are under `key`, as an array; with none, the key is absent.
pub open spec fn texts_or_absent(
    members: Seq<(String, Json)>,
    key: Seq<char>,
    texts: Option<Seq<Seq<char>>>,
) -> bool {
    match texts {
        Some(texts) => texts_at(members, key) == Some(texts),
        None => value_of(members, key) is None,
    }
}

/// Every key outside `keys` has the value it had, or is still absent.
pub open spec fn same_outside(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    keys: Set<Seq<char>>,
) -> bool {
    forall|other: Seq<char>|
        !keys.contains(other) ==> #[trigger] value_of(after, other) == value_of(before, other)
}

/// None of `keys` is in `members`.
pub open spec fn none_of(members: Seq<(String, Json)>, keys: Set<Seq<char>>) -> bool {
    forall|key: Seq<char>| keys.contains(key) ==> #[trigger] value_of(members, key) is None
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_member_is_put_under_its_key_and_an_unset_text_is_left_out() {
        let mut inner = Object::new();
        put_whole(&mut inner, "n", 3);
        let mut body = Object::new();
        put_text(&mut body, "a", "x");
        put_set(&mut body, "b", None);
        put_set(&mut body, "c", Some(&String::new()));
        put_members(&mut body, "d", inner);
        put_text(&mut body, "a", "y");
        assert_eq!(
            Json::Object(body).to_compact(),
            r#"{"a":"y","c":"","d":{"n":3}}"#
        );
    }
}
