//! Verus: proved in #5277
//!
//! The run's listing of an org's custom rules, with what it was read from.
//!
//! What a listing is, and what is known from it, is every connector's
//! ([`listed`](crate::deploy::listed)). Here is what Datadog's answers mean:
//! how a page is asked for and read, which answer creates a rule, which show
//! that one is gone. A `404` alone never does, since a route answers one too
//! (#3849): the org's listing, begun after it, has to lack the rule.
//!
//! That Datadog's list is the org, and shows a rule soon after it is made, are
//! vendor facts. A normal build erases the specs and proofs.

use opentide_core::duration::decimal_of;
#[cfg(verus_keep_ghost)]
use opentide_core::duration::decimal_text;
#[cfg(verus_keep_ghost)]
use opentide_core::json::Json;
use vstd::prelude::*;

use super::read::listed_page;
#[cfg(verus_keep_ghost)]
use super::read::{id_in, page_of, says};
use super::{Failure, LISTING_PAGES, RULES_PATH};
use crate::answer::Answer;
use crate::deploy::listed::{self, Address, Page, Paging};
#[cfg(verus_keep_ghost)]
use crate::deploy::listed::{Entry, Shown, all_of, begun_since, ids, lists};
use crate::wire::{Call, Line, Verb};
#[cfg(verus_keep_ghost)]
use crate::wire::{Exchange, Sent, got, happened, json_of, success};

/// Where an org's rules are: the API's address.
#[verus_verify]
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Place {
    /// The API base URL.
    pub(super) base: String,
}

#[verus_verify]
impl Place {
    /// The address of the rules.
    #[verus_spec(r => ensures r@ == rules_url(self@))]
    pub(super) fn rules(&self) -> String {
        let mut url = self.base.as_str().to_owned();
        url.push_str(RULES_PATH);
        url
    }

    /// The address of the page *number* of the rules, 0 for the first.
    #[verus_spec(r => ensures r@ == page_url(self@, number as nat))]
    fn page(&self, number: usize) -> String {
        let mut url = self.rules();
        url.push_str("?page%5Bsize%5D=100&page%5Bnumber%5D=");
        url.push_str(decimal_of(number as u64).as_str());
        url
    }
}

/// The run's listing of an org's custom rules.
pub(super) type Held = listed::Held<Place>;
/// A rule this run created.
pub(super) type Made = listed::Made<Place>;
/// A rule the org no longer holds.
pub(super) type Gone = listed::Gone<Place>;
/// Why an org's rules are not listed.
pub(super) type Unlisted = listed::Unlisted<Failure>;

#[verus_verify]
impl Address for Place {
    #[rustfmt::skip]
    verus! {

#[cfg(verus_keep_ghost)]
type At = Seq<char>;

open(super) spec fn at(&self) -> Seq<char> {
    self@
}

} // verus!
    #[verus_spec]
    fn again(&self) -> Self {
        Self {
            base: self.base.as_str().to_owned(),
        }
    }

    #[verus_spec]
    fn is(&self, other: &Self) -> bool {
        self.base.as_str() == other.base.as_str()
    }
}

#[verus_verify]
impl listed::Place for Place {
    #[rustfmt::skip]
    verus! {

open(super) spec fn whole(at: Seq<char>, pages: Seq<Exchange>) -> bool {
    all_of::<Place>(at, pages)
}

open(super) spec fn entries(at: Seq<char>, pages: Seq<Exchange>) -> Seq<Entry> {
    listed::listed::<Place>(at, pages)
}

open(super) spec fn creates(at: Seq<char>, by: Seq<Exchange>, id: Seq<char>) -> bool {
    ||| by.len() == 1 && by[0].sent.verb is Post && by[0].sent.url == rules_url(at) && names_rule(
        by[0],
        id,
    )
    // A create that was not confirmed, whose rule the org then lists.
    ||| all_of::<Place>(at, by) && lists(listed::listed::<Place>(at, by), id)
}

open(super) spec fn shows_gone(at: Seq<char>, by: Seq<Exchange>, id: Seq<char>) -> bool {
    by.len() > 0 && {
        ||| reads_deleted(at, by[0], id)
        ||| deletes(at, by[0], id)
        ||| not_found(at, by[0], id) && lacks(at, by.skip(1), by[0].ended, id)
    }
}

} // verus!
}

#[verus_verify]
impl Paging for Place {
    #[rustfmt::skip]
    verus! {

open(super) spec fn asks(at: Seq<char>, number: nat, cursor: Option<Seq<char>>) -> Sent {
    got(page_url(at, number))
}

open(super) spec fn page(at: Seq<char>, body: Seq<u8>) -> Option<Shown> {
    match json_of(body) {
        Some(body) => page_of(body),
        None => None,
    }
}

} // verus!
    #[verus_spec]
    fn call(&self, number: usize, _cursor: Option<&str>) -> Call {
        Call {
            verb: Verb::Get,
            url: self.page(number),
            body: None,
        }
    }

    #[verus_spec]
    fn read(&self, answer: &Answer) -> Option<Page> {
        match answer.json() {
            Some(body) => listed_page(&body),
            None => None,
        }
    }
}

/// Lists the org's rules at *at*, whole: every page, until as many distinct
/// rules are read as the largest total a page counts.
///
/// # Errors
///
/// Why the rules are not known to be all there.
#[verus_spec(r => ensures r matches Ok(held) ==> held.seen().at == at@)]
pub(super) async fn list(line: Line<'_, Failure>, at: &Place) -> Result<Held, Unlisted> {
    listed::list(line, at, LISTING_PAGES).await
}

// The contract: what a listing is known from. Ghost only, erased from a normal build.
verus! {

#[cfg(verus_keep_ghost)]
impl View for Place {
    type V = Seq<char>;

    open(super) spec fn view(&self) -> Seq<char> {
        self.base@
    }
}

/// Why a call failed: carried, never read.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFailure(Failure);

/// The address of the rules.
pub(super) open(super) spec fn rules_url(at: Seq<char>) -> Seq<char> {
    at + RULES_PATH@
}

/// `id`, as one segment of a path.
pub(super) uninterp spec fn segment(id: Seq<char>) -> Seq<char>;

/// The address of the rule `id`.
pub(super) open(super) spec fn rule_url(at: Seq<char>, id: Seq<char>) -> Seq<char> {
    rules_url(at) + "/"@ + segment(id)
}

/// The address of the page `number` of the rules, 0 for the first.
pub(super) open(super) spec fn page_url(at: Seq<char>, number: nat) -> Seq<char> {
    rules_url(at) + "?page%5Bsize%5D=100&page%5Bnumber%5D="@ + decimal_text(number)
}

/// The JSON `by` was answered with, when it is a success.
pub(super) open(super) spec fn said(by: Exchange) -> Option<Json> {
    match by.reply {
        Some(reply) => if happened(by) && success(reply.status) {
            json_of(reply.body)
        } else {
            None
        },
        None => None,
    }
}

/// `by` was answered with a rule, whose id is `id`.
pub(super) open(super) spec fn names_rule(by: Exchange, id: Seq<char>) -> bool {
    match said(by) {
        Some(rule) => id_in(rule) == Some(id),
        None => false,
    }
}

/// The read `by` showed the rule `id`, deleted.
pub(super) open(super) spec fn reads_deleted(at: Seq<char>, by: Exchange, id: Seq<char>) -> bool {
    &&& by.sent == got(rule_url(at, id))
    &&& said(by) matches Some(rule) && id_in(rule) == Some(id) && says(rule, "isDeleted"@)
}

/// Datadog took the delete `by` of the rule `id`.
pub(super) open(super) spec fn deletes(at: Seq<char>, by: Exchange, id: Seq<char>) -> bool {
    &&& happened(by)
    &&& by.sent == removal(at, id)
    &&& by.reply matches Some(reply) && success(reply.status)
}

/// The delete of the rule `id`, and of no other, at `at`.
pub(super) open(super) spec fn removal(at: Seq<char>, id: Seq<char>) -> Sent {
    Sent { verb: Verb::Delete, url: rule_url(at, id), body: None }
}

/// `by` was sent to the rule `id`, and answered not found.
pub(super) open(super) spec fn not_found(at: Seq<char>, by: Exchange, id: Seq<char>) -> bool {
    &&& happened(by)
    &&& by.sent.url == rule_url(at, id)
    &&& by.reply matches Some(reply) && reply.status == 404
}

/// `pages` are the org's whole listing, begun after `ended`, without the rule
/// `id` among its custom rules.
pub(super) open(super) spec fn lacks(
    at: Seq<char>,
    pages: Seq<Exchange>,
    ended: nat,
    id: Seq<char>,
) -> bool {
    &&& all_of::<Place>(at, pages)
    &&& begun_since(pages, ended)
    &&& !lists(listed::listed::<Place>(at, pages), id)
}

} // verus!
