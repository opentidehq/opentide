//! Verus: proved in #5277
//!
//! What Datadog's answers say, for the deploy: a rule's id and tags, a page of
//! the listing, the read of one rule, the rule a create names.
//!
//! Proved with Verus: each function answers exactly what the `spec fn` of its
//! name reads in the JSON, and an answer it cannot read is refused, never read
//! as "not there": a page is readable only when it says how many rules there
//! are and every item is (`page_of`). That Datadog writes its answers this way
//! is a vendor fact: the cassettes and the tests hold it. A normal build
//! erases the specs and proofs.

use opentide_compile::marker::Marked;
use opentide_core::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_core::json::whole;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::deploy::listed::{Entry, Shown, entries_of, entry_of, names, shown};
use crate::deploy::listed::{Next, Page};
use crate::deploy::members::{get, id_text};
#[cfg(verus_keep_ghost)]
use crate::deploy::members::{item_id, json_id, member, unset};

/// The rules a page of the org's listing asks for: Datadog's largest page.
#[verus_verify]
pub const LISTING_PAGE: usize = 100;

/// Whether the member *key* of *rule* is `true`.
#[verus_spec(r => ensures r == says(*rule, key@))]
pub(super) fn is_true(rule: &Json, key: &str) -> bool {
    match get(rule, key) {
        Some(Json::Bool(value)) => *value,
        _ => false,
    }
}

/// The id of *rule*, trimmed: `None` when it names none that can be read.
#[verus_spec(r =>
    ensures
        r is Some <==> id_in(*rule) is Some,
        r matches Some(id) ==> id_in(*rule) == Some(id@),
)]
pub(super) fn rule_id(rule: &Json) -> Option<String> {
    let id = id_text(get(rule, "id")?)?;
    let id = id.as_str().trim();
    if id.is_empty() {
        None
    } else {
        Some(id.to_owned())
    }
}

/// The tags of *rule* that are text, trimmed: none when it has no `tags`.
///
/// # Errors
///
/// Its `tags` are there, and no list.
#[verus_spec(r =>
    ensures
        r is Err <==> tags_in(*rule) is None,
        r matches Ok(tags) ==> tags_in(*rule) == Some(names(tags@)),
)]
pub(super) fn rule_tags(rule: &Json) -> Result<Vec<String>, ()> {
    let mut tags: Vec<String> = Vec::new();
    let held = match get(rule, "tags") {
        None | Some(Json::Null) => {
            proof! { assert(names(tags@) =~= Seq::empty()); }
            return Ok(tags);
        }
        Some(Json::Array(held)) => held,
        Some(_) => return Err(()),
    };
    let mut i = 0;
    proof! { assert(names(tags@) =~= texts_in(held@.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= held@.len(),
            names(tags@) == texts_in(held@.take(i as int)),
        decreases held@.len() - i,
    ))]
    while i < held.len() {
        proof_decl! { let ghost before = tags@; }
        if let Json::Str(text) = &held[i] {
            tags.push(text.as_str().trim().to_owned());
            proof! { assert(names(tags@) =~= names(before).push(tags@.last()@)); }
        }
        proof! { assert(held@.take(i + 1).drop_last() =~= held@.take(i as int)); }
        i += 1;
    }
    proof! { assert(held@.take(i as int) =~= held@); }
    Ok(tags)
}

/// Whether *tags* hold the tag *tag*: a whole tag equal to it, exact case.
#[verus_spec(r => ensures r == names(tags@).contains(tag@))]
pub(super) fn holds(tags: &[String], tag: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tags@.len(),
            forall|k: int| 0 <= k < i ==> names(tags@)[k] != tag@,
        decreases tags@.len() - i,
    ))]
    while i < tags.len() {
        if tags[i].as_str() == tag {
            proof! { assert(names(tags@)[i as int] == tag@); }
            return true;
        }
        i += 1;
    }
    false
}

/// The rules the answer *body* counts: its `meta.page.total_count`.
#[verus_spec(r =>
    ensures
        r is Some <==> total_in(*body) is Some,
        r matches Some(total) ==> total_in(*body) == Some(total as nat),
)]
pub(super) fn total(body: &Json) -> Option<u64> {
    get(get(get(body, "meta")?, "page")?, "total_count")?.as_u64()
}

/// The rules of the answer *body*: its `data`, when it is a list.
#[verus_spec(r =>
    ensures
        r is Some <==> items_in(*body) is Some,
        r matches Some(items) ==> items_in(*body) == Some(items@),
)]
pub(super) fn items(body: &Json) -> Option<&Vec<Json>> {
    match get(body, "data") {
        Some(Json::Array(items)) => Some(items),
        _ => None,
    }
}

/// What one page of the listing holds: the org's custom rules with their tags,
/// and the ids of the others (a default rule, a deleted one), which the total
/// counts too. `None` when the body is no list of rules, does not say how many
/// there are, or holds a rule that cannot be read: it could be the one deploy
/// looks for.
#[verus_spec(r =>
    ensures
        r is Some <==> page_of(*body) is Some,
        r matches Some(page) ==> page_of(*body) == Some(shown(page)),
)]
pub(super) fn listed_page(body: &Json) -> Option<Page> {
    let items = items(body)?;
    let total = total(body)?;
    let mut rules: Vec<Marked> = Vec::new();
    let mut others: Vec<String> = Vec::new();
    let mut i = 0;
    proof! {
        assert(entries_of(rules@) =~= customs(items@.take(0)));
        assert(names(others@) =~= vendors(items@.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            items_in(*body) == Some(items@),
            forall|k: int| 0 <= k < i ==> readable(#[trigger] items@[k]),
            entries_of(rules@) == customs(items@.take(i as int)),
            names(others@) == vendors(items@.take(i as int)),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let item = &items[i];
        proof_decl! {
            let ghost before = rules@;
            let ghost left = others@;
        }
        proof! {
            assert(items@.take(i + 1).drop_last() =~= items@.take(i as int));
            assert(items@[i as int] == *item);
        }
        let id = rule_id(item)?;
        if is_true(item, "isDefault") || is_true(item, "isDeleted") {
            others.push(id);
            proof! { assert(names(others@) =~= names(left).push(others@.last()@)); }
        } else {
            let Ok(uuids) = rule_tags(item) else {
                return None;
            };
            rules.push(Marked { id, uuids });
            proof! { assert(entries_of(rules@) =~= entries_of(before).push(entry_of(rules@.last()))); }
        }
        i += 1;
    }
    proof! { assert(items@.take(i as int) =~= items@); }
    // A page that is not full is the last, whatever the total says.
    let next = if items.len() < LISTING_PAGE {
        Next::End
    } else {
        Next::Counted
    };
    Some(Page {
        rules,
        others,
        next,
        total: Some(total),
    })
}

// The contract: how an answer reads. Ghost only, erased from a normal build.
verus! {

/// The member `key` of `rule` is `true`.
pub(super) open(super) spec fn says(rule: Json, key: Seq<char>) -> bool {
    member(rule, key) matches Some(Json::Bool(value)) && value
}

/// The id of a rule, trimmed.
pub(super) open(super) spec fn id_in(rule: Json) -> Option<Seq<char>> {
    match item_id(rule) {
        Some(id) => if trimmed(id).len() > 0 {
            Some(trimmed(id))
        } else {
            None
        },
        None => None,
    }
}

/// The texts of `tags`, trimmed; a tag that is no text is none deploy writes.
pub(super) open(super) spec fn texts_in(tags: Seq<Json>) -> Seq<Seq<char>>
    decreases tags.len(),
{
    if tags.len() == 0 {
        Seq::empty()
    } else {
        match tags.last() {
            Json::Str(text) => texts_in(tags.drop_last()).push(trimmed(text@)),
            _ => texts_in(tags.drop_last()),
        }
    }
}

/// The tags of a rule; `None` when they are no list.
pub(super) open(super) spec fn tags_in(rule: Json) -> Option<Seq<Seq<char>>> {
    if unset(rule, "tags"@) {
        Some(Seq::empty())
    } else {
        match member(rule, "tags"@)->Some_0 {
            Json::Array(tags) => Some(texts_in(tags@)),
            _ => None,
        }
    }
}

/// A rule deploy never looks for: Datadog's own, or a deleted one.
pub(super) open(super) spec fn not_custom(rule: Json) -> bool {
    says(rule, "isDefault"@) || says(rule, "isDeleted"@)
}

/// A listed rule that can be read.
pub(super) open(super) spec fn readable(rule: Json) -> bool {
    id_in(rule) is Some && (not_custom(rule) || tags_in(rule) is Some)
}

/// The custom rules of `items`, in order, with their tags.
pub(super) open(super) spec fn customs(items: Seq<Json>) -> Seq<Entry>
    decreases items.len(),
{
    if items.len() == 0 {
        Seq::empty()
    } else {
        let rule = items.last();
        if not_custom(rule) {
            customs(items.drop_last())
        } else {
            customs(items.drop_last()).push(
                Entry { id: id_in(rule)->Some_0, uuids: tags_in(rule)->Some_0 },
            )
        }
    }
}

/// The ids of the other rules of `items`, in order.
pub(super) open(super) spec fn vendors(items: Seq<Json>) -> Seq<Seq<char>>
    decreases items.len(),
{
    if items.len() == 0 {
        Seq::empty()
    } else if not_custom(items.last()) {
        vendors(items.drop_last()).push(id_in(items.last())->Some_0)
    } else {
        vendors(items.drop_last())
    }
}

/// The rules an answer holds.
pub(super) open(super) spec fn items_in(body: Json) -> Option<Seq<Json>> {
    match member(body, "data"@) {
        Some(Json::Array(items)) => Some(items@),
        _ => None,
    }
}

/// The member `key` of `json`, when `json` is there.
pub(super) open(super) spec fn inside(json: Option<Json>, key: Seq<char>) -> Option<Json> {
    match json {
        Some(json) => member(json, key),
        None => None,
    }
}

/// How many rules an answer says the org has.
pub(super) open(super) spec fn total_in(body: Json) -> Option<nat> {
    match inside(inside(member(body, "meta"@), "page"@), "total_count"@) {
        Some(total) => match whole(total) {
            Some(n) => if 0 <= n <= u64::MAX {
                Some(n as nat)
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// The page an answer is.
pub(super) open(super) spec fn page_of(body: Json) -> Option<Shown> {
    match (items_in(body), total_in(body)) {
        (Some(items), Some(total)) => if forall|i: int|
            0 <= i < items.len() ==> readable(#[trigger] items[i]) {
            Some(
                Shown {
                    entries: customs(items),
                    others: vendors(items),
                    next: if items.len() < LISTING_PAGE {
                        Next::End
                    } else {
                        Next::Counted
                    },
                    total,
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

} // verus!
