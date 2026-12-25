//! Verus: proved in #5276
//!
//! What the console's answers say, for the deploy: a rule's id and marker, a
//! page of the listing, the read of one rule, the rule a create names.
//!
//! Proved with Verus: each function answers exactly what the `spec fn` of its
//! name reads in the JSON, and an answer it cannot read is refused, never read
//! as "not there": a page is readable only when every item is (`page_of`), a
//! rule is absent only from a list whose every item has an id, with no error
//! and no further page (`lacks`). That the console writes its answers this way
//! is a vendor fact: the cassettes and the tests hold it. A normal build
//! erases the specs and proofs.

#[cfg(verus_keep_ghost)]
use opentide_compile::marker::last_marker;
use opentide_compile::marker::{Marked, description_uuid};
use opentide_core::duration::{decimal_of, decimal_u64};
#[cfg(verus_keep_ghost)]
use opentide_core::duration::{decimal_text, lemma_decimal_text, parse_u64_spec};
use opentide_core::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_core::json::{index_of, lemma_index_of, whole};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
use vstd::prelude::*;

/// The largest id: `i64::MAX`.
#[verus_verify]
const LARGEST_ID: u64 = 0x7FFF_FFFF_FFFF_FFFF;

/// The id of a STAR rule, as the console writes it and as deployment state
/// records it: a positive whole number of at most `i64::MAX`, in canonical
/// digits (no padding, no sign, no leading zero).
#[verus_verify]
#[derive(Debug, PartialEq, Eq)]
pub(super) struct RuleId(String);

#[verus_verify]
impl RuleId {
    /// *text* as a rule's id, when it is one exactly as written: a text that
    /// only reads as one (`007`) is refused, not normalised into another
    /// rule's id.
    #[verus_spec(r =>
        ensures
            r is Some <==> rule_id_text(text@),
            r matches Some(id) ==> id@ == text@,
    )]
    #[expect(clippy::question_mark, reason = "the way out carries a proof")]
    pub(super) fn of(text: &str) -> Option<Self> {
        let Some(number) = decimal_u64(text) else {
            proof! {
                assert forall|n: nat| 0 < n <= i64::MAX implies text@ != #[trigger] decimal_text(n) by {
                    lemma_decimal_text(n);
                }
            }
            return None;
        };
        let written = decimal_of(number);
        proof! {
            assert forall|n: nat| 0 < n <= i64::MAX && text@ == #[trigger] decimal_text(n) implies n
                == number by {
                lemma_decimal_text(n);
            }
        }
        if number > 0 && number <= LARGEST_ID && written.as_str() == text {
            Some(Self(written))
        } else {
            None
        }
    }

    /// The id, as text.
    #[verus_spec(r => ensures r@ == self@, rule_id_text(r@))]
    pub(super) fn as_str(&self) -> &str {
        proof! { use_type_invariant(self); }
        self.0.as_str()
    }
}

/// The member *key* of *json*, when it is an object that has it.
#[verus_spec(r =>
    ensures
        r matches Some(value) ==> member(*json, key@) == Some(*value),
        r is None ==> member(*json, key@) is None,
)]
fn get<'j>(json: &'j Json, key: &str) -> Option<&'j Json> {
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
pub(super) fn id_text(value: &Json) -> Option<String> {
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
fn held_id(item: &Json, key: &str) -> Result<Option<String>, ()> {
    match get(item, key) {
        None | Some(Json::Null) => Ok(None),
        Some(value) => match id_text(value) {
            Some(id) => Ok(Some(id)),
            None => Err(()),
        },
    }
}

/// The id of the site or account a listed rule sits in, as text: its
/// `siteId`, else its `accountId`. `None` for a rule in a group, which carries
/// its site's and its account's ids too ([`SCOPES`](super::SCOPES)): a tenant
/// is a site or an account, so a group's rule is never one deploy wrote
/// (sentinel-one-1.0, "Pull-request staging", #4375). `Err` for an id that is
/// there but can't be read: the rule could be in any scope (#4825).
#[verus_spec(r =>
    ensures
        r is Err <==> scope_in(*item) is None,
        r matches Ok(Some(scope)) ==> scope_in(*item) == Some(Some(scope@)),
        r matches Ok(None) ==> scope_in(*item) == Some(None::<Seq<char>>),
)]
pub(super) fn item_scope(item: &Json) -> Result<Option<String>, ()> {
    // An empty id names no group.
    match held_id(item, "groupId")? {
        Some(group) if !group.is_empty() => return Ok(None),
        _ => {}
    }
    match held_id(item, "siteId")? {
        Some(site) => Ok(Some(site)),
        None => held_id(item, "accountId"),
    }
}

/// Whether the rule *item* sits in the scope *scope* itself.
#[verus_spec(r => ensures r == (scope_in(*item) == Some(Some(scope@))))]
pub(super) fn sits_in(item: &Json, scope: &str) -> bool {
    match item_scope(item) {
        Ok(Some(held)) => held.as_str() == scope,
        _ => false,
    }
}

/// The marker of the rule *item*, as held: `Ok(None)` when its description
/// ends with none.
///
/// # Errors
///
/// The description is there in another type than text.
#[verus_spec(r =>
    ensures
        r is Err <==> marker_in(*item) is None,
        r matches Ok(Some(uuid)) ==> marker_in(*item) == Some(Some(uuid@)),
        r matches Ok(None) ==> marker_in(*item) == Some(None::<Seq<char>>),
)]
pub(super) fn item_marker(item: &Json) -> Result<Option<&str>, ()> {
    match get(item, "description") {
        None | Some(Json::Null) => Ok(None),
        Some(Json::Str(text)) => Ok(description_uuid(text.as_str())),
        Some(_) => Err(()),
    }
}

/// A rule of a listing as a [`Marked`]: its id (text, never through `f64`)
/// and the marker UUID its description ends with, as held. `Err` for an item
/// that is not an object, has no readable id, or whose scope or description
/// is there in another type: it could be the rule deploy looks for. A rule
/// that sits in another scope than *scope* is never a match, so it is read as
/// carrying no marker: its id alone says the tenant still lists it.
#[verus_spec(r =>
    ensures
        r is Err <==> entry_in(*item, scope@) is None,
        r matches Ok(rule) ==> entry_in(*item, scope@) == Some(entry_of(rule)) && rule.uuids@.len()
            <= 1,
)]
#[expect(clippy::collapsible_if, reason = "Verus does not read a `let` chain")]
pub(super) fn marked_item(item: &Json, scope: &str) -> Result<Marked, ()> {
    let id = match get(item, "id") {
        Some(id) => id_text(id).ok_or(())?,
        None => return Err(()),
    };
    let mut uuids: Vec<String> = Vec::new();
    let inside = match item_scope(item)? {
        Some(held) => held.as_str() == scope,
        None => false,
    };
    if inside {
        if let Some(uuid) = item_marker(item)? {
            uuids.push(uuid.to_owned());
        }
    }
    Ok(Marked { id, uuids })
}

/// One page of the listing.
#[verus_verify]
#[derive(Debug, PartialEq)]
pub(super) struct ListedPage {
    /// Every rule on the page, one of another scope with no marker.
    pub(super) marked: Vec<Marked>,
    /// The cursor of the next page: `None` for the last.
    pub(super) next: Option<String>,
    /// `pagination.totalItems`, when the page gives it as a whole number.
    pub(super) total: Option<u64>,
}

/// Whether *body* tells of no error: no `errors`, or none in the list.
#[verus_spec(r => ensures r == clean(*body))]
fn no_errors(body: &Json) -> bool {
    match get(body, "errors") {
        None | Some(Json::Null) => true,
        Some(Json::Array(errors)) => errors.is_empty(),
        Some(_) => false,
    }
}

/// The `data` of *body*, when it is a list.
#[verus_spec(r =>
    ensures
        r is Some <==> items_of(*body) is Some,
        r matches Some(items) ==> items_of(*body) == Some(items@),
)]
fn items(body: &Json) -> Option<&Vec<Json>> {
    match get(body, "data") {
        Some(Json::Array(items)) => Some(items),
        _ => None,
    }
}

/// What one page of the listing holds: its rules, the markers only of those
/// of the scope *scope*, the cursor of the next page (`None` for the last: a
/// `null` or missing `nextCursor`) and the total the console counts. `None`
/// when the body is not `{"data": [...]}` with no `errors`, no `pagination`
/// object, a cursor that is neither non-empty text nor `null`, or an item
/// [`marked_item`] can't read.
#[verus_spec(r =>
    ensures
        r is Some <==> page_of(*body, scope@) is Some,
        r matches Some(page) ==> page_of(*body, scope@) matches Some(read) && read.entries
            == entries_of(page.marked@) && (forall|k: int|
            0 <= k < page.marked@.len() ==> (#[trigger] page.marked@[k]).uuids@.len() <= 1)
            && read.next == (match page.next {
                Some(next) => Some(next@),
                None => None,
            }) && read.total == (match page.total {
                Some(total) => total as nat,
                None => 0,
            }),
)]
pub(super) fn listed_page(body: &Json, scope: &str) -> Option<ListedPage> {
    let items = items(body)?;
    if !no_errors(body) {
        return None;
    }
    let pagination = get(body, "pagination")?;
    let Json::Object(_) = pagination else {
        return None;
    };
    let next = match get(pagination, "nextCursor") {
        None | Some(Json::Null) => None,
        Some(Json::Str(text)) if !text.as_str().is_empty() => Some(text.as_str().to_owned()),
        Some(_) => return None,
    };
    let total = match get(pagination, "totalItems") {
        Some(total) => total.as_u64(),
        None => None,
    };
    let mut marked: Vec<Marked> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            items_of(*body) == Some(items@),
            marked@.len() == i,
            forall|k: int| 0 <= k < i ==> entry_in(#[trigger] items@[k], scope@) == Some(
                entry_of(marked@[k]),
            ),
            forall|k: int| 0 <= k < i ==> (#[trigger] marked@[k]).uuids@.len() <= 1,
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        match marked_item(&items[i], scope) {
            Ok(rule) => marked.push(rule),
            Err(()) => {
                proof! { assert(entry_in(items@[i as int], scope@) is None); }
                return None;
            }
        }
        i += 1;
    }
    proof! { assert(page_of(*body, scope@)->Some_0.entries =~= entries_of(marked@)); }
    Some(ListedPage {
        marked,
        next,
        total,
    })
}

/// What a read of one rule by its id shows.
#[verus_verify]
#[derive(Debug, PartialEq)]
pub(super) enum Shown<'b> {
    /// The list does not hold it.
    Absent,
    /// The rule.
    Held(&'b Json),
    /// Neither: the list cannot be read, says an error, has a further page
    /// or holds the id twice.
    Unreadable,
}

/// The rule *id* in the list *body* that a read of it answered with.
#[verus_spec(r =>
    ensures
        r is Absent <==> lacks(*body, id@),
        r matches Shown::Held(rule) ==> holds(*body, id@, *rule),
)]
pub(super) fn shown<'b>(body: &'b Json, id: &str) -> Shown<'b> {
    let Some(items) = items(body) else {
        return Shown::Unreadable;
    };
    let mut found: Option<&Json> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            items_of(*body) == Some(items@),
            forall|k: int| 0 <= k < i ==> item_id(#[trigger] items@[k]) is Some,
            found is None ==> forall|k: int| 0 <= k < i ==> item_id(#[trigger] items@[k]) != Some(
                id@,
            ),
            found matches Some(rule) ==> exists|k: int|
                0 <= k < i && #[trigger] items@[k] == *rule && item_id(items@[k]) == Some(id@),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let item = &items[i];
        let held = match get(item, "id") {
            Some(held) => id_text(held),
            None => None,
        };
        proof! { assert(items@[i as int] == *item); }
        match held {
            None => return Shown::Unreadable,
            Some(held) if held.as_str() == id => {
                if found.is_some() {
                    return Shown::Unreadable;
                }
                found = Some(item);
            }
            Some(_) => {}
        }
        i += 1;
    }
    if !no_errors(body) {
        return Shown::Unreadable;
    }
    match found {
        Some(rule) => Shown::Held(rule),
        None if more_pages(body) => Shown::Unreadable,
        None => Shown::Absent,
    }
}

/// Whether *body* names a further page.
#[verus_spec(r => ensures r == !ends(*body))]
fn more_pages(body: &Json) -> bool {
    match get(body, "pagination") {
        Some(pagination) => !matches!(get(pagination, "nextCursor"), None | Some(Json::Null)),
        None => false,
    }
}

/// The rule the answer to a create or an update names: `data.id`, an integer
/// or the text of one.
#[verus_spec(r =>
    ensures
        r is Some <==> named(*body) is Some,
        r matches Some(id) ==> named(*body) == Some(id@),
)]
pub(super) fn named_rule(body: &Json) -> Option<RuleId> {
    let id = id_text(get(get(body, "data")?, "id")?)?;
    RuleId::of(id.as_str().trim())
}

/// Whether the answer to a delete says it matched no rule: `data.affected`
/// is 0. One that does not say may have.
#[verus_spec(r => ensures r == matched_none(*body))]
pub(super) fn affects_none(body: &Json) -> bool {
    match get(body, "data") {
        Some(data) => match get(data, "affected") {
            Some(affected) => affected.as_i64() == Some(0),
            None => false,
        },
        None => false,
    }
}

// The contract: how an answer reads. Ghost only, erased from a normal build.
verus! {

/// `text` is a rule's id, in canonical digits.
pub(super) open(super) spec fn rule_id_text(text: Seq<char>) -> bool {
    exists|n: nat| 0 < n <= i64::MAX && text == #[trigger] decimal_text(n)
}

impl View for RuleId {
    type V = Seq<char>;

    closed spec fn view(&self) -> Seq<char> {
        self.0@
    }
}

impl RuleId {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        rule_id_text(self.0@)
    }
}

/// The member `key` of `json`.
pub(super) open(super) spec fn member(json: Json, key: Seq<char>) -> Option<Json> {
    match json {
        Json::Object(members) => match index_of(members@, key) {
            Some(i) => Some(members@[i].1),
            None => None,
        },
        _ => None,
    }
}

/// The member `key` is missing, or `null`.
pub(super) open(super) spec fn unset(json: Json, key: Seq<char>) -> bool {
    member(json, key) matches Some(value) ==> value is Null
}

/// An id a value writes: text, or a whole number.
pub(super) open(super) spec fn json_id(value: Json) -> Option<Seq<char>> {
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
pub(super) open(super) spec fn item_id(item: Json) -> Option<Seq<char>> {
    match member(item, "id"@) {
        Some(id) => json_id(id),
        None => None,
    }
}

/// The id under `key`: `None` when it cannot be read, `Some(None)` when there
/// is none.
pub(super) open(super) spec fn id_at(item: Json, key: Seq<char>) -> Option<Option<Seq<char>>> {
    if unset(item, key) {
        Some(None)
    } else {
        match json_id(member(item, key)->Some_0) {
            Some(id) => Some(Some(id)),
            None => None,
        }
    }
}

/// The scope a rule sits in: its site, else its account; `Some(None)` for a
/// group's rule and one that names no scope; `None` when it cannot be read.
pub(super) open(super) spec fn scope_in(item: Json) -> Option<Option<Seq<char>>> {
    match id_at(item, "groupId"@) {
        None => None,
        Some(group) => if group is Some && group->Some_0.len() > 0 {
            Some(None)
        } else {
            match id_at(item, "siteId"@) {
                None => None,
                Some(Some(site)) => Some(Some(site)),
                Some(None) => id_at(item, "accountId"@),
            }
        },
    }
}

/// The marker a rule's description ends with; `None` when it cannot be read.
pub(super) open(super) spec fn marker_in(item: Json) -> Option<Option<Seq<char>>> {
    if unset(item, "description"@) {
        Some(None)
    } else {
        match member(item, "description"@)->Some_0 {
            Json::Str(text) => Some(last_marker(text@)),
            _ => None,
        }
    }
}

/// A listed rule: its id, and its marker when it is of the scope.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Entry {
    pub(super) id: Seq<char>,
    pub(super) uuid: Option<Seq<char>>,
}

/// What a listed rule says to a deploy in `scope`; `None` when it cannot be
/// read.
pub(super) open(super) spec fn entry_in(item: Json, scope: Seq<char>) -> Option<Entry> {
    match (item_id(item), scope_in(item)) {
        (Some(id), Some(held)) => if held == Some(scope) {
            match marker_in(item) {
                Some(uuid) => Some(Entry { id, uuid }),
                None => None,
            }
        } else {
            Some(Entry { id, uuid: None })
        },
        _ => None,
    }
}

/// `rule` as an entry.
pub(super) open(super) spec fn entry_of(rule: Marked) -> Entry {
    Entry {
        id: rule.id@,
        uuid: if rule.uuids@.len() == 0 {
            None
        } else {
            Some(rule.uuids@[0]@)
        },
    }
}

/// `rules` as entries.
pub(super) open(super) spec fn entries_of(rules: Seq<Marked>) -> Seq<Entry> {
    rules.map_values(|rule: Marked| entry_of(rule))
}

/// The list of rules of an answer.
pub(super) open(super) spec fn items_of(body: Json) -> Option<Seq<Json>> {
    match member(body, "data"@) {
        Some(Json::Array(items)) => Some(items@),
        _ => None,
    }
}

/// The answer tells of no error.
pub(super) open(super) spec fn clean(body: Json) -> bool {
    unset(body, "errors"@) || (member(body, "errors"@) matches Some(Json::Array(errors))
        && errors@.len() == 0)
}

/// The answer names no further page.
pub(super) open(super) spec fn ends(body: Json) -> bool {
    member(body, "pagination"@) matches Some(pagination) ==> unset(pagination, "nextCursor"@)
}

/// A page of the listing.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Page {
    pub(super) entries: Seq<Entry>,
    pub(super) next: Option<Seq<char>>,
    pub(super) total: nat,
}

/// The page an answer is; `None` when any part of it cannot be read.
pub(super) open(super) spec fn page_of(body: Json, scope: Seq<char>) -> Option<Page> {
    match (items_of(body), member(body, "pagination"@)) {
        (Some(items), Some(Json::Object(members))) => {
            let pagination = Json::Object(members);
            let next = member(pagination, "nextCursor"@);
            if clean(body) && (forall|i: int|
                0 <= i < items.len() ==> entry_in(#[trigger] items[i], scope) is Some) && (unset(
                pagination,
                "nextCursor"@,
            ) || (next matches Some(Json::Str(text)) && text@.len() > 0)) {
                Some(
                    Page {
                        entries: Seq::new(items.len(), |i: int| entry_in(items[i], scope)->Some_0),
                        next: match next {
                            Some(Json::Str(text)) => Some(text@),
                            _ => None,
                        },
                        total: match member(pagination, "totalItems"@) {
                            Some(total) => match whole(total) {
                                Some(n) => if 0 <= n <= u64::MAX {
                                    n as nat
                                } else {
                                    0
                                },
                                None => 0,
                            },
                            None => 0,
                        },
                    },
                )
            } else {
                None
            }
        },
        _ => None,
    }
}

/// The list shows that the console does not hold the rule `id`: every item
/// of it can be told from the rule, it says no error, and it is whole.
pub(super) open(super) spec fn lacks(body: Json, id: Seq<char>) -> bool {
    &&& items_of(body) matches Some(items) && forall|i: int|
        0 <= i < items.len() ==> item_id(#[trigger] items[i]) is Some && item_id(items[i]) != Some(
            id,
        )
    &&& clean(body)
    &&& ends(body)
}

/// The list holds `rule` under `id`.
pub(super) open(super) spec fn holds(body: Json, id: Seq<char>, rule: Json) -> bool {
    &&& items_of(body) matches Some(items) && items.contains(rule)
    &&& item_id(rule) == Some(id)
    &&& clean(body)
}

/// The rule an answer to a write names.
pub(super) open(super) spec fn named(body: Json) -> Option<Seq<char>> {
    match member(body, "data"@) {
        Some(data) => match item_id(data) {
            Some(id) => if rule_id_text(trimmed(id)) {
                Some(trimmed(id))
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// The answer to a delete says it matched no rule.
pub(super) open(super) spec fn matched_none(body: Json) -> bool {
    member(body, "data"@) matches Some(data) && member(data, "affected"@) matches Some(affected)
        && whole(affected) == Some(0int)
}

} // verus!
