//! Verus: proved in #5276
//!
//! The run's listing of a tenant's STAR rules, with what it was read from.
//!
//! What a listing is, and what is known from it, is every connector's
//! ([`listed`](crate::deploy::listed)). Here is what the console's answers
//! mean: how a page is asked for and read, which answer creates a rule, which
//! read shows that one is gone.
//!
//! That the console's list is the tenant, and shows a rule soon after it is
//! made, are vendor facts. A normal build erases the specs and proofs.

use vstd::prelude::*;

use super::RULES_PATH;
use super::read::{RuleId, listed_page};
#[cfg(verus_keep_ghost)]
use super::read::{lacks, named, page_of};
use crate::answer::Answer;
use crate::deploy::listed::{self, Address, Page, Paging};
#[cfg(verus_keep_ghost)]
use crate::deploy::listed::{Entry, Shown, all_of};
use crate::error::ConnectorError;
use crate::wire::{Call, Line, Verb};
#[cfg(verus_keep_ghost)]
use crate::wire::{Exchange, Sent, got, happened, json_of, success};

/// The rules a listing page holds.
#[verus_verify]
pub(super) const LIST_PAGE: &str = "100";
/// The most pages of a listing.
#[verus_verify]
pub(super) const LIST_PAGE_CAP: usize = 100;

/// Where a tenant's rules are: the console, and the scope deploy writes into
/// (its `filter`: the site, else the account).
#[verus_verify]
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Place {
    /// The console's address.
    pub(super) url: String,
    /// The listing's filter member: `siteIds` or `accountIds`.
    pub(super) filter: &'static str,
    /// The id of the site or account.
    pub(super) scope: String,
}

#[verus_verify]
impl Place {
    /// The address of the rules.
    #[verus_spec(r => ensures r@ == rules_url(self@))]
    pub(super) fn rules(&self) -> String {
        let mut url = self.url.as_str().to_owned();
        url.push_str(RULES_PATH);
        url
    }

    /// The address of the rule *id*.
    #[verus_spec(r => ensures r@ == rule_url(self@, id@))]
    pub(super) fn rule(&self, id: &RuleId) -> String {
        let mut url = self.rules();
        url.push('/');
        proof! {
            reveal_strlit("/");
            assert(url@ =~= rules_url(self@) + "/"@);
        }
        url.push_str(id.as_str());
        url
    }

    /// The address that lists the rule *id* alone. A rule's id is digits: it
    /// needs no encoding.
    #[verus_spec(r => ensures r@ == one_url(self@, id@))]
    pub(super) fn one(&self, id: &RuleId) -> String {
        let mut url = self.rules();
        url.push_str("?ids=");
        url.push_str(id.as_str());
        url
    }

    /// The address of one page of the rules: the scope, `isLegacy=false`, the
    /// page size, and the cursor of a page after the first.
    #[verus_spec(r =>
        ensures
            r@ == page_url(
                self@,
                match cursor {
                    Some(cursor) => Some(cursor@),
                    None => None,
                },
            ),
    )]
    pub(super) fn page(&self, cursor: Option<&str>) -> String {
        let mut url = self.rules();
        url.push('?');
        proof! {
            reveal_strlit("?");
            assert(url@ =~= rules_url(self@) + "?"@);
        }
        url.push_str(query(self.filter, self.scope.as_str(), cursor).as_str());
        url
    }
}

/// The form-encoded query of the page of *scope* at *cursor*.
#[verus_spec(r =>
    ensures
        r@ == form_of(
            page_pairs(
                filter@,
                scope@,
                match cursor {
                    Some(cursor) => Some(cursor@),
                    None => None,
                },
            ),
        ),
)]
fn query(filter: &str, scope: &str, cursor: Option<&str>) -> String {
    let mut pairs: Vec<(&str, &str)> = Vec::new();
    pairs.push((filter, scope));
    pairs.push(("isLegacy", "false"));
    pairs.push(("limit", LIST_PAGE));
    if let Some(cursor) = cursor {
        pairs.push(("cursor", cursor));
    }
    proof! {
        assert(pairs_of(pairs@) =~= page_pairs(
            filter@,
            scope@,
            match cursor {
                Some(cursor) => Some(cursor@),
                None => None,
            },
        ));
    }
    encoded(pairs.as_slice())
}

/// *pairs*, form-encoded.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == form_of(pairs_of(pairs@)))]
fn encoded(pairs: &[(&str, &str)]) -> String {
    url::form_urlencoded::Serializer::new(String::new())
        .extend_pairs(pairs)
        .finish()
}

/// The run's listing of a tenant's rules.
pub(super) type Held = listed::Held<Place>;
/// A rule this run created.
pub(super) type Made = listed::Made<Place>;
/// A rule the console no longer lists.
pub(super) type Gone = listed::Gone<Place>;
/// Why a tenant's rules are not listed.
pub(super) type Unlisted = listed::Unlisted<ConnectorError>;

#[verus_verify]
impl Address for Place {
    #[rustfmt::skip]
    verus! {

#[cfg(verus_keep_ghost)]
type At = At;

open(super) spec fn at(&self) -> At {
    self@
}

} // verus!
    #[verus_spec]
    fn again(&self) -> Self {
        Self {
            url: self.url.as_str().to_owned(),
            filter: self.filter,
            scope: self.scope.as_str().to_owned(),
        }
    }

    #[verus_spec]
    fn is(&self, other: &Self) -> bool {
        self.url.as_str() == other.url.as_str()
            && self.filter == other.filter
            && self.scope.as_str() == other.scope.as_str()
    }
}

#[verus_verify]
impl listed::Place for Place {
    #[rustfmt::skip]
    verus! {

open(super) spec fn whole(at: At, pages: Seq<Exchange>) -> bool {
    all_of::<Place>(at, pages)
}

open(super) spec fn entries(at: At, pages: Seq<Exchange>) -> Seq<Entry> {
    listed::listed::<Place>(at, pages)
}

open(super) spec fn creates(at: At, by: Seq<Exchange>, id: Seq<char>) -> bool {
    by.len() == 1 && creates(at, by[0], id)
}

open(super) spec fn shows_gone(at: At, from: Seq<Exchange>, id: Seq<char>) -> bool {
    from.len() == 1 && shows_gone(at, from[0], id)
}

} // verus!
}

#[verus_verify]
impl Paging for Place {
    #[rustfmt::skip]
    verus! {

open(super) spec fn asks(at: At, number: nat, cursor: Option<Seq<char>>) -> Sent {
    got(page_url(at, cursor))
}

open(super) spec fn page(at: At, body: Seq<u8>) -> Option<Shown> {
    match json_of(body) {
        Some(body) => page_of(body, at.scope),
        None => None,
    }
}

} // verus!
    #[verus_spec]
    fn call(&self, _number: usize, cursor: Option<&str>) -> Call {
        Call {
            verb: Verb::Get,
            url: self.page(cursor),
            body: None,
        }
    }

    #[verus_spec]
    fn read(&self, answer: &Answer) -> Option<Page> {
        match answer.json() {
            Some(body) => listed_page(&body, self.scope.as_str()),
            None => None,
        }
    }
}

/// Lists the rules at *at*, whole, from the first page to one that names no
/// next.
///
/// # Errors
///
/// Why the rules are not known to be all there.
#[verus_spec(r => ensures r matches Ok(held) ==> held.seen().at == at@)]
pub(super) async fn list(line: Line<'_>, at: &Place) -> Result<Held, Unlisted> {
    listed::list(line, at, LIST_PAGE_CAP).await
}

// The contract: what a listing is known from. Ghost only, erased from a normal build.
verus! {

/// Where a tenant's rules are.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct At {
    pub(super) url: Seq<char>,
    pub(super) filter: Seq<char>,
    pub(super) scope: Seq<char>,
}

#[cfg(verus_keep_ghost)]
impl View for Place {
    type V = At;

    open(super) spec fn view(&self) -> At {
        At { url: self.url@, filter: self.filter@, scope: self.scope@ }
    }
}

/// The address of the rules.
pub(super) open(super) spec fn rules_url(at: At) -> Seq<char> {
    at.url + RULES_PATH@
}

/// The address of the rule `id`.
pub(super) open(super) spec fn rule_url(at: At, id: Seq<char>) -> Seq<char> {
    rules_url(at) + "/"@ + id
}

/// The address that lists the rule `id` alone.
pub(super) open(super) spec fn one_url(at: At, id: Seq<char>) -> Seq<char> {
    rules_url(at) + "?ids="@ + id
}

/// `pairs`, form-encoded.
pub(super) uninterp spec fn form_of(pairs: Seq<(Seq<char>, Seq<char>)>) -> Seq<char>;

/// The texts of `pairs`.
spec fn pairs_of(pairs: Seq<(&str, &str)>) -> Seq<(Seq<char>, Seq<char>)> {
    pairs.map_values(|pair: (&str, &str)| (pair.0@, pair.1@))
}

/// What asks for one page of the rules of a scope: the custom rules alone,
/// from `cursor` on, else from the first.
pub(super) open(super) spec fn page_pairs(
    filter: Seq<char>,
    scope: Seq<char>,
    cursor: Option<Seq<char>>,
) -> Seq<(Seq<char>, Seq<char>)> {
    let first = seq![(filter, scope), ("isLegacy"@, "false"@), ("limit"@, LIST_PAGE@)];
    match cursor {
        Some(cursor) => first.push(("cursor"@, cursor)),
        None => first,
    }
}

/// The address of the page at `cursor`, the first without one.
pub(super) open(super) spec fn page_url(at: At, cursor: Option<Seq<char>>) -> Seq<char> {
    rules_url(at) + "?"@ + form_of(page_pairs(at.filter, at.scope, cursor))
}

/// The console at `at` answered the create `by` with the rule `id`.
pub(super) open(super) spec fn creates(at: At, by: Exchange, id: Seq<char>) -> bool {
    &&& happened(by)
    &&& by.sent.verb is Post
    &&& by.sent.url == rules_url(at)
    &&& match by.reply {
        Some(reply) => reply.status == 200 && match json_of(reply.body) {
            Some(body) => named(body) == Some(id),
            None => false,
        },
        None => false,
    }
}

/// The read `by` of the rule `id` at `at` shows that the console does not
/// hold it.
pub(super) open(super) spec fn shows_gone(at: At, by: Exchange, id: Seq<char>) -> bool {
    &&& happened(by)
    &&& by.sent == got(one_url(at, id))
    &&& match by.reply {
        Some(reply) => success(reply.status) && match json_of(reply.body) {
            Some(body) => lacks(body, id),
            None => false,
        },
        None => false,
    }
}

} // verus!
