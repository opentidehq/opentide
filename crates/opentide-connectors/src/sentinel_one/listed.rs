//! Verus: proved in #5276
//!
//! The run's listing of a tenant's STAR rules, with what it was read from.
//!
//! Deploy creates a rule only when the listing shows that the tenant holds
//! none of its own, so what the listing *is* has to be known where the create
//! is sent: maybe a hundred rules later, after creates and deletes of this run
//! corrected it. [`Held`] is that listing. Its invariant, which no code
//! outside this file can reach and none inside may break (`tests/wire.rs`
//! keeps out of it what Verus does not read), says that its rules are those of a whole reading of the tenant
//! (`whole`: every page from the first to one that names no next, each asked
//! for by the cursor of the page before it, each answered and readable, and
//! as many rules as the largest total any page gave), corrected by what this
//! run saw happen: a create the console answered with the rule's id
//! ([`Made`]), a delete whose read-back no longer lists the rule
//! ([`Confirmed`]).
//!
//! That the console's list is the tenant, and shows a rule soon after it is
//! made, are vendor facts. A normal build erases the specs and proofs.

use opentide_compile::marker::{Marked, ids_marked};
#[cfg(verus_keep_ghost)]
use opentide_compile::marker::{held, marks, texts};
use vstd::prelude::*;

use super::RULES_PATH;
#[cfg(verus_keep_ghost)]
use super::read::{Entry, Page, entries_of, entry_of, lacks, named, page_of};
use super::read::{RuleId, listed_page};
use crate::answer::Answer;
#[cfg(verus_keep_ghost)]
use crate::deploy::listing::{self, keys_of};
use crate::deploy::listing::{Exact, Keyed, Listed, ListedRule, Named, Rules, Text};
use crate::error::ConnectorError;
use crate::paging::{Census, Pages, Seen as Cursors};
use crate::wire::{Call, Line, Verb, Wire, succeeded};
#[cfg(verus_keep_ghost)]
use crate::wire::{Exchange, Sent, got, happened, json_of, reads_only, success};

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
    /// Another one of the same.
    #[verus_spec(r => ensures r@ == self@)]
    pub(super) fn again(&self) -> Self {
        Self {
            url: self.url.as_str().to_owned(),
            filter: self.filter,
            scope: self.scope.as_str().to_owned(),
        }
    }

    /// Whether *other* is this one.
    #[verus_spec(r => ensures r == (self@ == other@))]
    fn is(&self, other: &Place) -> bool {
        self.url.as_str() == other.url.as_str()
            && self.filter == other.filter
            && self.scope.as_str() == other.scope.as_str()
    }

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

/// Why a tenant's rules are not listed.
#[verus_verify]
pub(super) enum Unlisted {
    /// The console could not be reached.
    Failed(ConnectorError),
    /// A page was not answered with a success.
    Refused(Answer),
    /// A page is not a readable list of rules.
    Unreadable(Answer),
    /// The console gave a cursor it had given before.
    Repeated(u16, String),
    /// The last page leaves the rules read short of the largest total a page
    /// gave: a rule left out could carry the marker (deployment-state, the end
    /// of a listing).
    Short {
        /// The status of the last page.
        status: u16,
        /// The rules read.
        held: usize,
        /// The largest total.
        expected: usize,
    },
    /// There is more after [`LIST_PAGE_CAP`] pages.
    Capped,
}

/// The rules of a tenant's scope, as this run knows them (the module).
#[verus_verify]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(super) struct Held {
    at: Place,
    rules: Vec<Marked>,
    /// What it was read from.
    #[cfg(verus_keep_ghost_body)]
    seen: Ghost<Seen>,
}

/// A rule this run created: the console answered the create with its id.
#[verus_verify]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(super) struct Made {
    at: Place,
    rule: Marked,
    /// The create, and its answer.
    #[cfg(verus_keep_ghost_body)]
    by: Ghost<Exchange>,
}

/// A rule this run deleted: the console no longer lists it.
#[verus_verify]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(super) struct Confirmed {
    at: Place,
    id: String,
    /// The read that no longer lists it.
    #[cfg(verus_keep_ghost_body)]
    by: Ghost<Exchange>,
}

/// *rule* again.
#[verus_spec(r => ensures entry_of(r) == entry_of(*rule), r.uuids@.len() <= 1)]
fn copied(rule: &Marked) -> Marked {
    let mut uuids: Vec<String> = Vec::new();
    if !rule.uuids.is_empty() {
        uuids.push(rule.uuids[0].as_str().to_owned());
    }
    Marked {
        id: rule.id.as_str().to_owned(),
        uuids,
    }
}

/// *rules* but the one under *id*.
#[verus_spec(r =>
    ensures
        entries_of(r@) == match id {
            Some(id) => without(entries_of(rules@), id@),
            None => entries_of(rules@),
        },
        single(r@),
)]
fn others(rules: &[Marked], id: Option<&str>) -> Vec<Marked> {
    let mut kept: Vec<Marked> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rules@.len(),
            single(kept@),
            entries_of(kept@) == match id {
                Some(id) => without(entries_of(rules@.take(i as int)), id@),
                None => entries_of(rules@.take(i as int)),
            },
        decreases rules@.len() - i,
    ))]
    while i < rules.len() {
        let rule = &rules[i];
        let drop = match id {
            Some(id) => rule.id.as_str() == id,
            None => false,
        };
        proof! {
            assert(entries_of(rules@.take(i + 1)).drop_last() =~= entries_of(rules@.take(i as int)));
            assert(entries_of(rules@.take(i + 1)).last() == entry_of(*rule));
        }
        if !drop {
            proof_decl! { let ghost before = kept@; }
            kept.push(copied(rule));
            proof! {
                assert(entries_of(kept@) =~= entries_of(before).push(entry_of(*rule)));
                assert(entries_of(rules@.take(i + 1)) =~= entries_of(rules@.take(i as int)).push(
                    entry_of(*rule),
                ));
            }
        }
        i += 1;
    }
    proof! { assert(rules@.take(i as int) =~= rules@); }
    kept
}

#[verus_verify]
impl Held {
    /// Where the rules are.
    #[verus_spec(r => ensures r == (self.seen().at == at@))]
    pub(super) fn is_of(&self, at: &Place) -> bool {
        proof! { use_type_invariant(self); }
        self.at.is(at)
    }

    /// Whether it lists the rule *id*.
    #[verus_spec(r => ensures r == lists(self.seen().rules(), id@))]
    pub(super) fn lists(&self, id: &str) -> bool {
        proof! { use_type_invariant(self); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.rules@.len(),
                entries_of(self.rules@) == self.seen().rules(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.rules@[k]).id@ != id@,
            decreases self.rules@.len() - i,
        ))]
        while i < self.rules.len() {
            if self.rules[i].id.as_str() == id {
                proof! { assert(self.seen().rules()[i as int].id == id@); }
                return true;
            }
            i += 1;
        }
        proof! {
            assert forall|k: int| 0 <= k < self.seen().rules().len() implies (
            #[trigger] self.seen().rules()[k]).id != id@ by {
                assert(self.seen().rules()[k] == entry_of(self.rules@[k]));
            }
        }
        false
    }

    /// The ids of the rules whose marker is *uuid*, in the console's order.
    #[verus_spec(r =>
        ensures
            forall|id: Seq<char>| #[trigger] marks_one(self.seen().rules(), uuid@, id) <==> exists|
                k: int,
            | 0 <= k < r@.len() && #[trigger] r@[k]@ == id,
    )]
    pub(super) fn marked(&self, uuid: &str) -> Vec<String> {
        proof! { use_type_invariant(self); }
        let ids = ids_marked(self.rules.as_slice(), uuid);
        let mut owned: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= ids@.len(),
                owned@.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] owned@[k]@ == ids@[k]@,
            decreases ids@.len() - i,
        ))]
        while i < ids.len() {
            owned.push(ids[i].to_owned());
            i += 1;
        }
        proof! {
            assert forall|id: Seq<char>| #[trigger] marks_one(self.seen().rules(), uuid@, id) <==> (
            exists|k: int| 0 <= k < owned@.len() && #[trigger] owned@[k]@ == id) by {
                lemma_marks(self.rules@, uuid@, id);
                assert(texts(ids@).contains(id) <==> marks(self.rules@, uuid@, id));
                if texts(ids@).contains(id) {
                    let k = texts(ids@).index_of(id);
                    assert(owned@[k]@ == id);
                }
                if exists|k: int| 0 <= k < owned@.len() && #[trigger] owned@[k]@ == id {
                    let k = choose|k: int| 0 <= k < owned@.len() && #[trigger] owned@[k]@ == id;
                    assert(texts(ids@)[k] == id);
                }
            }
        }
        owned
    }

    /// The rules, in the console's order, those of the run last.
    #[verus_spec(r => ensures entries_of(r@) == self.seen().rules())]
    pub(super) fn as_rules(&self) -> &[Marked] {
        proof! { use_type_invariant(self); }
        self.rules.as_slice()
    }

    /// The rules, for a caller that only reads them.
    pub(super) fn into_rules(self) -> Vec<Marked> {
        self.rules
    }

    /// The rule *made* is on the tenant. One of another place changes nothing.
    #[verus_spec(
        ensures
            final(self).seen() == if made.at() == old(self).seen().at {
                old(self).seen().then(made.change())
            } else {
                old(self).seen()
            },
    )]
    pub(super) fn add(&mut self, made: &Made) {
        proof! {
            use_type_invariant(&*self);
            use_type_invariant(made);
        }
        if !self.at.is(&made.at) {
            return;
        }
        let mut rules = others(self.rules.as_slice(), Some(made.rule.id.as_str()));
        proof_decl! {
            let ghost before = rules@;
            let ghost change = Change::Made {
                by: made.by@,
                rule: entry_of(made.rule),
            };
            let ghost seen = self.seen@.then(change);
        }
        rules.push(copied(&made.rule));
        proof! {
            assert(entries_of(rules@) =~= entries_of(before).push(entry_of(made.rule)));
            assert(seen.changes.drop_last() =~= self.seen@.changes);
        }
        let at = self.at.again();
        proof_with! { seen: Ghost(seen) }
        let held = Held { at, rules };
        *self = held;
    }

    /// The rule *gone* is not on the tenant any more. One of another place
    /// changes nothing.
    #[verus_spec(
        ensures
            final(self).seen() == if gone.at() == old(self).seen().at {
                old(self).seen().then(gone.change())
            } else {
                old(self).seen()
            },
    )]
    pub(super) fn remove(&mut self, gone: &Confirmed) {
        proof! {
            use_type_invariant(&*self);
            use_type_invariant(gone);
        }
        if !self.at.is(&gone.at) {
            return;
        }
        let rules = others(self.rules.as_slice(), Some(gone.id.as_str()));
        proof_decl! {
            let ghost seen = self.seen@.then(Change::Gone { by: gone.by@, id: gone.id@ });
        }
        proof! { assert(seen.changes.drop_last() =~= self.seen@.changes); }
        let at = self.at.again();
        proof_with! { seen: Ghost(seen) }
        let held = Held { at, rules };
        *self = held;
    }

    /// The same listing.
    #[verus_spec(r => ensures r.seen() == self.seen())]
    pub(super) fn again(&self) -> Self {
        proof! { use_type_invariant(self); }
        proof_with! { seen: Ghost(self.seen@) }
        Held {
            at: self.at.again(),
            rules: others(self.rules.as_slice(), None),
        }
    }
}

#[verus_verify]
impl Made {
    /// The rule *id* of the marker *uuid*, which the console at *at* answered
    /// a create with.
    #[verus_spec(r =>
        with
            Ghost(by): Ghost<Exchange>,
        requires
            creates(at@, by, id@),
        ensures
            r.at() == at@,
            r.change() == (Change::Made {
                by,
                rule: Entry {
                    id: id@,
                    uuid: match uuid {
                        Some(uuid) => Some(uuid@),
                        None => None,
                    },
                },
            }),
    )]
    pub(super) fn new(at: &Place, id: &RuleId, uuid: Option<&str>) -> Self {
        let mut uuids: Vec<String> = Vec::new();
        if let Some(uuid) = uuid {
            uuids.push(uuid.to_owned());
        }
        proof_with! { by: Ghost(by) }
        Self {
            at: at.again(),
            rule: Marked {
                id: id.as_str().to_owned(),
                uuids,
            },
        }
    }

    /// The same rule.
    #[verus_spec(r =>
        ensures
            r.at() == self.at(),
            r.change() == self.change(),
    )]
    pub(super) fn again(&self) -> Self {
        proof! { use_type_invariant(self); }
        proof_with! { by: Ghost(self.by@) }
        Self {
            at: self.at.again(),
            rule: copied(&self.rule),
        }
    }

    /// Its id.
    #[verus_spec(r => ensures self.change() matches Change::Made { rule, .. } && r@ == rule.id)]
    pub(super) fn id(&self) -> &str {
        self.rule.id.as_str()
    }
}

#[verus_verify]
impl Confirmed {
    /// The rule *id*, which the read of it at *at* does not show.
    #[verus_spec(r =>
        with
            Ghost(by): Ghost<Exchange>,
        requires
            shows_gone(at@, by, id@),
        ensures
            r.at() == at@,
            r.change() == (Change::Gone { by, id: id@ }),
    )]
    pub(super) fn new(at: &Place, id: &RuleId) -> Self {
        proof_with! { by: Ghost(by) }
        Self {
            at: at.again(),
            id: id.as_str().to_owned(),
        }
    }

    /// Its id.
    #[verus_spec(r => ensures self.change() matches Change::Gone { id, .. } && r@ == id)]
    pub(super) fn id(&self) -> &str {
        self.id.as_str()
    }
}

/// *census* with every rule of *rules* counted.
#[verus_spec(r =>
    ensures
        r.ids() == census.ids().union(ids(entries_of(rules@)).to_set()),
        r.unnamed() == census.unnamed(),
        r.largest() == census.largest(),
)]
fn counted(census: Census, rules: &[Marked]) -> Census {
    let mut census = census;
    let mut i = 0;
    proof! {
        broadcast use Seq::to_set_ensures;
        assert(census.ids() =~= census.ids().union(ids(entries_of(rules@.take(0))).to_set()));
    }
    proof_decl! { let ghost before = census; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rules@.len(),
            census.ids() == before.ids().union(ids(entries_of(rules@.take(i as int))).to_set()),
            census.unnamed() == before.unnamed(),
            census.largest() == before.largest(),
        decreases rules@.len() - i,
    ))]
    while i < rules.len() {
        let id = rules[i].id.as_str().to_owned();
        proof! {
            let taken = ids(entries_of(rules@.take(i as int)));
            assert(ids(entries_of(rules@.take(i + 1))) =~= taken.push(id@));
            taken.lemma_push_to_set_commute(id@);
            assert(before.ids().union(taken.to_set()).insert(id@) =~= before.ids().union(
                taken.to_set().insert(id@),
            ));
        }
        let (next, _) = census.item(Some(id));
        census = next;
        i += 1;
    }
    proof! { assert(rules@.take(i as int) =~= rules@); }
    census
}

/// Lists the rules at *at*, whole, from the first page to one that names no
/// next.
///
/// A rule deleted while the listing pages makes the pages count fewer rules
/// than the largest `totalItems` read, so the lookup fails rather than reading
/// the listing as whole: safe, nothing is written.
///
/// # Errors
///
/// Why the rules are not known to be all there.
#[verus_spec(r => ensures r matches Ok(held) ==> held.seen().at == at@)]
#[expect(clippy::too_many_lines, reason = "half of them are the proof")]
pub(super) async fn list(line: Line<'_>, at: &Place) -> Result<Held, Unlisted> {
    proof_with! { Ghost(reads_only()) }
    let mut wire = Wire::open(line);
    let mut rules: Vec<Marked> = Vec::new();
    let mut census = Census::new();
    let mut cursor: Option<String> = None;
    let mut pages = Pages::new(LIST_PAGE_CAP);
    let mut cursors = Cursors::new();
    proof! {
        broadcast use Seq::to_set_ensures;
        assert(census.ids() =~= ids(entries_of(rules@)).to_set());
        reveal(follows);
        reveal(listed);
        reveal(totals_within);
        assert(entries_of(rules@) =~= listed(at@, wire.log()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            wire.license() == reads_only(),
            partly(
                at@,
                wire.log(),
                text_of(cursor),
            ),
            entries_of(rules@) == listed(at@, wire.log()),
            single(rules@),
            census.ids() == ids(entries_of(rules@)).to_set(),
            census.unnamed() == 0,
            totals_within(at@, wire.log(), census.largest() as nat),
            LIST_PAGE_CAP == 100,
            pages.limit() == LIST_PAGE_CAP,
        decreases pages.limit() - pages.taken(),
    ))]
    while pages.take() {
        let url = at.page(match &cursor {
            Some(cursor) => Some(cursor.as_str()),
            None => None,
        });
        proof_decl! {
            let ghost log = wire.log();
            let ghost least = census.largest() as nat;
        }
        let call = Call {
            verb: Verb::Get,
            url,
            body: None,
        };
        let answer = match wire.send(call).await {
            Ok(answer) => answer,
            Err(error) => return Err(Unlisted::Failed(error)),
        };
        if !succeeded(answer.status) {
            return Err(Unlisted::Refused(answer));
        }
        let page = match answer.json() {
            Some(body) => listed_page(&body, at.scope.as_str()),
            None => None,
        };
        let Some(page) = page else {
            return Err(Unlisted::Unreadable(answer));
        };
        let mut marked = page.marked;
        census = counted(census, marked.as_slice()).total(page.total.unwrap_or(0));
        proof! {
            lemma_page(at@, log, text_of(cursor), wire.log().last(), least, census.largest() as nat);
            assert(wire.log() == log.push(wire.log().last()));
            assert(entries_of(rules@ + marked@) =~= entries_of(rules@) + entries_of(marked@));
            assert(ids(entries_of(rules@ + marked@)) =~= ids(entries_of(rules@)) + ids(
                entries_of(marked@),
            ));
            lemma_joined(ids(entries_of(rules@)), ids(entries_of(marked@)));
        }
        rules.append(&mut marked);
        let Some(next) = page.next else {
            if !census.whole() {
                return Err(Unlisted::Short {
                    status: answer.status,
                    held: census.held(),
                    expected: census.expected(),
                });
            }
            proof_decl! {
                let ghost seen = Seen { at: at@, pages: wire.log(), changes: Seq::empty() };
            }
            proof! {
                lemma_totals(
                    at@,
                    wire.log(),
                    census.largest() as nat,
                    ids(listed(at@, wire.log())).to_set().len(),
                );
            }
            proof_with! { seen: Ghost(seen) }
            let held = Held {
                at: at.again(),
                rules,
            };
            return Ok(held);
        };
        let (known, fresh) = cursors.first_time(next.as_str().to_owned());
        cursors = known;
        if !fresh {
            return Err(Unlisted::Repeated(answer.status, next));
        }
        cursor = Some(next);
    }
    Err(Unlisted::Capped)
}

#[verus_verify]
impl ListedRule for Made {
    type Ids = Exact;

    #[verus_spec]
    fn is(&self, id: &str) -> bool {
        self.id() == id
    }

    #[verus_spec]
    fn again(&self) -> Self {
        Made::again(self)
    }
}

#[verus_verify]
impl Named for Confirmed {
    #[verus_spec]
    fn id(&self) -> &str {
        Confirmed::id(self)
    }
}

#[verus_verify]
impl Listed for Held {
    #[verus_spec]
    fn rules(&self) -> &[Marked] {
        let rules = self.as_rules();
        proof! { assert(keys_of(rules@) =~= names(entries_of(rules@))); }
        rules
    }

    #[verus_spec]
    fn add(&mut self, _id: &str, made: &Made) {
        proof! {
            let seen = self.seen();
            assert(seen.changes.push(made.change()).drop_last() =~= seen.changes);
            lemma_names(seen.rules(), _id@);
            assert(names(without(seen.rules(), _id@).push(made.change()->rule)) =~= names(without(seen.rules(), _id@)).push(made.key()));
        }
        Held::add(self, made);
    }

    #[verus_spec]
    fn remove(&mut self, gone: &Confirmed) {
        proof! {
            let seen = self.seen();
            assert(seen.changes.push(gone.change()).drop_last() =~= seen.changes);
            lemma_names(seen.rules(), gone.text());
        }
        Held::remove(self, gone);
    }

    #[verus_spec]
    fn again(&self) -> Self {
        Held::again(self)
    }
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

/// The page an exchange read; `None` when it read none.
pub(super) open(super) spec fn read(at: At, exchange: Exchange) -> Option<Page> {
    match exchange.reply {
        Some(reply) => if success(reply.status) {
            match json_of(reply.body) {
                Some(body) => page_of(body, at.scope),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// `pages` are the pages from the first on, each asked for by the cursor the
/// one before it gave, each answered and readable.
#[verifier::opaque]
pub(super) open(super) spec fn follows(at: At, pages: Seq<Exchange>) -> bool {
    forall|i: int|
        #![trigger pages[i]]
        0 <= i < pages.len() ==> {
            &&& happened(pages[i])
            &&& read(at, pages[i]) is Some
            &&& pages[i].sent == got(
                page_url(
                    at,
                    if i == 0 {
                        None
                    } else {
                        read(at, pages[i - 1])->Some_0.next
                    },
                ),
            )
            &&& i > 0 ==> read(at, pages[i - 1])->Some_0.next is Some
        }
}

/// The text of `cursor`.
spec fn text_of(cursor: Option<String>) -> Option<Seq<char>> {
    match cursor {
        Some(cursor) => Some(cursor@),
        None => None,
    }
}

/// `pages` are the first pages, and `cursor` asks for the one after them.
spec fn partly(at: At, pages: Seq<Exchange>, cursor: Option<Seq<char>>) -> bool {
    &&& follows(at, pages)
    &&& if pages.len() == 0 {
        cursor is None
    } else {
        cursor is Some && read(at, pages.last())->Some_0.next == cursor
    }
}

/// One page more.
proof fn lemma_page(
    at: At,
    pages: Seq<Exchange>,
    cursor: Option<Seq<char>>,
    page: Exchange,
    least: nat,
    count: nat,
)
    requires
        partly(at, pages, cursor),
        happened(page),
        page.sent == got(page_url(at, cursor)),
        read(at, page) is Some,
        totals_within(at, pages, least),
        least <= count,
        read(at, page)->Some_0.total <= count,
    ensures
        follows(at, pages.push(page)),
        listed(at, pages.push(page)) == listed(at, pages) + read(at, page)->Some_0.entries,
        totals_within(at, pages.push(page), count),
{
    reveal(follows);
    reveal(listed);
    reveal(totals_within);
    assert(pages.push(page).drop_last() =~= pages);
}

/// A total within `least` is within `count`.
proof fn lemma_totals(at: At, pages: Seq<Exchange>, least: nat, count: nat)
    requires
        totals_within(at, pages, least),
        least <= count,
    ensures
        totals_within(at, pages, count),
{
    reveal(totals_within);
}

/// The rules of `pages`, in order.
#[verifier::opaque]
pub(super) open(super) spec fn listed(at: At, pages: Seq<Exchange>) -> Seq<Entry>
    decreases pages.len(),
{
    if pages.len() == 0 {
        Seq::empty()
    } else {
        listed(at, pages.drop_last()) + read(at, pages.last())->Some_0.entries
    }
}

/// The ids of `rules`.
pub(super) open(super) spec fn ids(rules: Seq<Entry>) -> Seq<Seq<char>> {
    rules.map_values(|rule: Entry| rule.id)
}

/// No page gave a total above `count`.
#[verifier::opaque]
pub(super) open(super) spec fn totals_within(at: At, pages: Seq<Exchange>, count: nat) -> bool {
    forall|i: int| 0 <= i < pages.len() ==> read(at, #[trigger] pages[i])->Some_0.total <= count
}

/// `pages` are the whole listing: to a page that names no next, and with as
/// many rules, each counted once, as the largest total any page gave.
pub(super) open(super) spec fn whole(at: At, pages: Seq<Exchange>) -> bool {
    &&& pages.len() > 0
    &&& follows(at, pages)
    &&& read(at, pages.last())->Some_0.next is None
    &&& totals_within(at, pages, ids(listed(at, pages)).to_set().len())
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

/// What this run saw change on the tenant.
#[cfg(verus_keep_ghost)]
pub(super) ghost enum Change {
    /// It created the rule.
    Made { by: Exchange, rule: Entry },
    /// It deleted the rule `id`.
    Gone { by: Exchange, id: Seq<char> },
}

/// `rules` but the one under `id`.
pub(super) open(super) spec fn without(rules: Seq<Entry>, id: Seq<char>) -> Seq<Entry>
    decreases rules.len(),
{
    if rules.len() == 0 {
        rules
    } else if rules.last().id == id {
        without(rules.drop_last(), id)
    } else {
        without(rules.drop_last(), id).push(rules.last())
    }
}

/// `rules`, corrected by `changes`.
pub(super) open(super) spec fn corrected(rules: Seq<Entry>, changes: Seq<Change>) -> Seq<Entry>
    decreases changes.len(),
{
    if changes.len() == 0 {
        rules
    } else {
        let before = corrected(rules, changes.drop_last());
        match changes.last() {
            Change::Made { rule, .. } => without(before, rule.id).push(rule),
            Change::Gone { id, .. } => without(before, id),
        }
    }
}

/// What a listing was read from: the pages, and what the run changed since.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Seen {
    pub(super) at: At,
    pub(super) pages: Seq<Exchange>,
    pub(super) changes: Seq<Change>,
}

#[cfg(verus_keep_ghost)]
impl Seen {
    /// It all took place, and the pages are the whole listing.
    pub(super) open(super) spec fn sound(self) -> bool {
        &&& whole(self.at, self.pages)
        &&& forall|i: int|
            0 <= i < self.changes.len() ==> match #[trigger] self.changes[i] {
                Change::Made { by, rule } => creates(self.at, by, rule.id),
                Change::Gone { by, id } => shows_gone(self.at, by, id),
            }
    }

    /// The rules it shows.
    pub(super) open(super) spec fn rules(self) -> Seq<Entry> {
        corrected(listed(self.at, self.pages), self.changes)
    }

    /// `change` came after it.
    pub(super) open(super) spec fn then(self, change: Change) -> Seen {
        Seen { changes: self.changes.push(change), ..self }
    }
}

/// The names of `rules`, as the run's cache reads them.
spec fn names(rules: Seq<Entry>) -> Seq<Option<Seq<char>>> {
    rules.map_values(|rule: Entry| Some(rule.id))
}

/// A rule taken out by its id is taken out by its name.
proof fn lemma_names(rules: Seq<Entry>, id: Seq<char>)
    ensures
        names(without(rules, id)) == listing::without(names(rules), id),
    decreases rules.len(),
{
    if rules.len() > 0 {
        lemma_names(rules.drop_last(), id);
        assert(names(rules).drop_last() =~= names(rules.drop_last()));
        assert(names(without(rules, id)) =~= listing::without(names(rules), id));
    } else {
        assert(names(rules) =~= listing::without(names(rules), id));
        assert(without(rules, id) =~= rules);
    }
}

/// What a listing lacks to the cache, it lacks.
pub(super) proof fn lemma_unlisted(held: &Held, id: Seq<char>)
    requires
        !listing::listed(*held, listing::name_of::<Held>(id)),
    ensures
        !lists(held.seen().rules(), id),
{
    let rules = held.seen().rules();
    if lists(rules, id) {
        let k = choose|k: int| 0 <= k < rules.len() && (#[trigger] rules[k]).id == id;
        assert(names(rules)[k] == Some(id));
    }
}

impl Keyed for Made {
    open(super) spec fn key(&self) -> Option<Seq<char>> {
        Some(self.change()->rule.id)
    }

    open(super) spec fn marks(&self) -> Seq<Seq<char>> {
        match self.change()->rule.uuid {
            Some(uuid) => seq![uuid],
            None => Seq::empty(),
        }
    }
}

impl Text for Confirmed {
    open(super) spec fn text(&self) -> Seq<char> {
        self.change()->id
    }
}

impl Rules for Held {
    type Rule = Marked;

    type Made = Made;

    type Gone = Confirmed;

    closed spec fn keys(&self) -> Seq<Option<Seq<char>>> {
        names(self.seen().rules())
    }

    open(super) spec fn takes(&self, made: Made) -> bool {
        made.at() == self.seen().at
    }

    open(super) spec fn drops(&self, gone: Confirmed) -> bool {
        gone.at() == self.seen().at
    }
}

/// `rules` has one under `id`.
pub(super) open(super) spec fn lists(rules: Seq<Entry>, id: Seq<char>) -> bool {
    exists|k: int| 0 <= k < rules.len() && (#[trigger] rules[k]).id == id
}

/// `rules` has one under `id` whose marker is `uuid`.
pub(super) open(super) spec fn marks_one(
    rules: Seq<Entry>,
    uuid: Seq<char>,
    id: Seq<char>,
) -> bool {
    exists|k: int| 0 <= k < rules.len() && #[trigger] rules[k] == (Entry { id, uuid: Some(uuid) })
}

/// Each rule has one marker at most.
pub(super) open(super) spec fn single(rules: Seq<Marked>) -> bool {
    forall|k: int| 0 <= k < rules.len() ==> (#[trigger] rules[k]).uuids@.len() <= 1
}

impl Held {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.seen@.sound()
        &&& self.seen@.at == self.at@
        &&& entries_of(self.rules@) == self.seen@.rules()
        &&& single(self.rules@)
    }

    /// What it was read from.
    pub(super) closed spec fn seen(&self) -> Seen {
        self.seen@
    }

    /// What it was read from took place.
    pub(super) proof fn lemma_sound(tracked &self)
        ensures
            self.seen().sound(),
    {
        use_type_invariant(self);
    }
}

impl Made {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        creates(self.at@, self.by@, self.rule.id@)
    }

    /// Where the rule is.
    pub(super) closed spec fn at(&self) -> At {
        self.at@
    }

    /// What it changes in a listing.
    pub(super) closed spec fn change(&self) -> Change {
        Change::Made { by: self.by@, rule: entry_of(self.rule) }
    }
}

impl Confirmed {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        shows_gone(self.at@, self.by@, self.id@)
    }

    /// Where the rule was.
    pub(super) closed spec fn at(&self) -> At {
        self.at@
    }

    /// What it changes in a listing.
    pub(super) closed spec fn change(&self) -> Change {
        Change::Gone { by: self.by@, id: self.id@ }
    }
}

/// `marks` of the rules is `marks_one` of their entries.
proof fn lemma_marks(rules: Seq<Marked>, uuid: Seq<char>, id: Seq<char>)
    requires
        single(rules),
    ensures
        marks(rules, uuid, id) <==> marks_one(entries_of(rules), uuid, id),
{
    if marks(rules, uuid, id) {
        let k = choose|k: int|
            0 <= k < rules.len() && (#[trigger] rules[k]).id@ == id && held(rules[k].uuids@, uuid);
        assert(rules[k].uuids@.len() <= 1);
        assert(entries_of(rules)[k] == (Entry { id, uuid: Some(uuid) }));
    }
    if marks_one(entries_of(rules), uuid, id) {
        let k = choose|k: int|
            0 <= k < entries_of(rules).len() && #[trigger] entries_of(rules)[k] == (Entry {
                id,
                uuid: Some(uuid),
            });
        assert(entry_of(rules[k]) == (Entry { id, uuid: Some(uuid) }));
        assert(rules[k].uuids@[0]@ == uuid);
    }
}

/// The set of two sequences joined.
proof fn lemma_joined(a: Seq<Seq<char>>, b: Seq<Seq<char>>)
    ensures
        (a + b).to_set() == a.to_set().union(b.to_set()),
{
    broadcast use Seq::to_set_ensures;

    assert forall|x: Seq<char>| #[trigger]
        (a + b).contains(x) <==> a.contains(x) || b.contains(x) by {
        if a.contains(x) {
            assert((a + b)[a.index_of(x)] == x);
        }
        if b.contains(x) {
            assert((a + b)[a.len() + b.index_of(x)] == x);
        }
        if (a + b).contains(x) {
            let k = (a + b).index_of(x);
            if k >= a.len() {
                assert(b[k - a.len()] == x);
            } else {
                assert(a[k] == x);
            }
        }
    }
    assert((a + b).to_set() =~= a.to_set().union(b.to_set()));
}

} // verus!
