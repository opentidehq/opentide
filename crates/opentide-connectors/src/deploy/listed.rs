//! Verus: proved in #5277
//!
//! A run's listing of a tenant's rules, with what it was read from: the part
//! every connector shares.
//!
//! Deploy creates a rule only when the listing shows that the tenant holds
//! none of its own, so what the listing *is* has to be known where the create
//! is sent: maybe a hundred rules later, after creates and deletes of this run
//! corrected it. [`Held`] is that listing. Its invariant, which no code
//! outside this file can reach and none inside may break (`tests/wire.rs`
//! keeps out of it what Verus does not read), says that its rules are those of
//! a whole reading of the tenant ([`Place`]'s `whole`), corrected by what this
//! run saw happen: a create the tenant answered with the rule's id ([`Made`]),
//! a rule the tenant showed to be gone ([`Gone`]).
//!
//! What a connector says, and nothing more, is what its vendor's answers mean:
//!
//! - [`Address`]: where the rules are (the tenant's address, a scope);
//! - [`Place`]: which exchanges are a whole listing and which rules it shows,
//!   which one creates a rule, which show that one is gone;
//! - [`Paging`], for a listing read page after page: what asks for a page and
//!   how one reads. [`list`] does the rest: it follows the pages from the
//!   first to the last, counts the rules against the largest total any page
//!   gave, and answers a [`Held`] only when nothing is missing.
//!
//! That the vendor's list is the tenant, and shows a rule soon after it is
//! made, are vendor facts. A normal build erases the specs and proofs.

use opentide_compile::marker::{Marked, ids_marked};
#[cfg(verus_keep_ghost)]
use opentide_compile::marker::{held, marks, texts};
use vstd::prelude::*;

use crate::answer::Answer;
use crate::paging::{Census, Pages, Seen as Cursors};
use crate::wire::{Call, Line, Stamp, Wire, succeeded};
#[cfg(verus_keep_ghost)]
use crate::wire::{Exchange, Sent, happened, reads_only, success};

/// Where a tenant's rules are.
#[verus_verify]
pub(crate) trait Address: Sized {
    #[rustfmt::skip]
    verus! {

/// What the address says.
#[cfg(verus_keep_ghost)]
type At;

/// It, as the proofs read it.
spec fn at(&self) -> Self::At;

} // verus!
    /// Another one of the same.
    #[verus_spec(r => ensures r.at() == self.at())]
    fn again(&self) -> Self;

    /// Whether *other* is this one.
    #[verus_spec(r => ensures r == (self.at() == other.at()))]
    fn is(&self, other: &Self) -> bool;
}

/// What a vendor's answers say of the rules at an address. Ghost only.
#[verus_verify]
pub(crate) trait Place: Address {
    #[rustfmt::skip]
    verus! {

/// `pages` are the whole listing of the rules at `at`.
spec fn whole(at: Self::At, pages: Seq<Exchange>) -> bool;

/// The rules `pages` show, in order.
spec fn entries(at: Self::At, pages: Seq<Exchange>) -> Seq<Entry>;

/// `by` show that the tenant at `at` holds the rule `id`, which a create of
/// this run made: its answer names the rule, say.
spec fn creates(at: Self::At, by: Seq<Exchange>, id: Seq<char>) -> bool;

/// `by` show that the tenant at `at` does not hold the rule `id`.
spec fn shows_gone(at: Self::At, by: Seq<Exchange>, id: Seq<char>) -> bool;

} // verus!
}

/// What a page of a listing says comes after it.
#[verus_verify]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
pub(crate) enum Next<C = String> {
    /// Nothing: it is the last page.
    End,
    /// The page of this cursor.
    At(C),
    /// It does not say. The listing goes on until as many rules are read as
    /// the largest total counts.
    Counted,
}

/// One page of a listing.
#[verus_verify]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
pub(crate) struct Page {
    /// The rules deploy may look for, with their markers.
    pub(crate) rules: Vec<Marked>,
    /// The ids of the page's other rules, which its total counts too (the
    /// vendor's own rules, deleted ones).
    pub(crate) others: Vec<String>,
    /// What comes after it.
    pub(crate) next: Next,
    /// The rules the page says there are, when it does.
    pub(crate) total: Option<u64>,
}

/// A listing read page after page.
#[verus_verify]
pub(crate) trait Paging: Address {
    #[rustfmt::skip]
    verus! {

/// What asks for the page `number` (0 for the first), of `cursor` when the
/// page before it named one.
spec fn asks(at: Self::At, number: nat, cursor: Option<Seq<char>>) -> Sent;

/// The page an answer's `body` is; `None` when any part of it cannot be read.
spec fn page(at: Self::At, body: Seq<u8>) -> Option<Shown>;

} // verus!
    /// The request of the page *number* (0 for the first), of *cursor* when
    /// the page before it named one. It only reads.
    #[verus_spec(r => ensures r@ == Self::asks(self.at(), number as nat, text_of(cursor)), r@.verb is Get)]
    fn call(&self, number: usize, cursor: Option<&str>) -> Call;

    /// The page that the body of *answer* is: `None` when any part of it
    /// cannot be read, since what cannot be read could be the rule looked for.
    #[verus_spec(r =>
        ensures
            r is Some <==> Self::page(self.at(), answer.body@) is Some,
            r matches Some(page) ==> Self::page(self.at(), answer.body@) == Some(shown(page)),
    )]
    fn read(&self, answer: &Answer) -> Option<Page>;
}

/// Why a tenant's rules are not listed.
#[verus_verify]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(crate) struct Unlisted<E> {
    /// The page it failed on, 0 for the first.
    pub(crate) page: usize,
    /// What happened there.
    pub(crate) why: Why<E>,
}

#[verus_verify]
impl<E> Unlisted<E> {
    /// It failed on the page *page*, for *why*.
    #[verus_spec(r => ensures r == (Unlisted { page, why }))]
    const fn on(page: usize, why: Why<E>) -> Self {
        Self { page, why }
    }
}

/// What a listing failed on.
#[verus_verify]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(crate) enum Why<E> {
    /// The tenant could not be reached.
    Failed(E),
    /// The page was not answered with a success.
    Refused(Answer),
    /// The page is not a readable list of rules.
    Unreadable(Answer),
    /// The page names a cursor that one before it had named.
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
    /// There is more after the most pages a listing may take.
    Capped,
}

/// The rules at an address, as this run knows them (the module).
#[verus_verify]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(P))]
pub(crate) struct Held<P: Place> {
    at: P,
    rules: Vec<Marked>,
    /// When its reading began.
    begun: Stamp,
    /// What it was read from.
    #[cfg(verus_keep_ghost_body)]
    seen: Ghost<Seen<P>>,
}

/// A rule this run created: the tenant answered the create with its id.
#[verus_verify]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(P))]
pub(crate) struct Made<P: Place> {
    at: P,
    rule: Marked,
    /// The create, and its answer.
    #[cfg(verus_keep_ghost_body)]
    by: Ghost<Seq<Exchange>>,
}

/// A rule the tenant does not hold any more.
#[verus_verify]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(P))]
pub(crate) struct Gone<P: Place> {
    at: P,
    id: String,
    /// What shows it.
    #[cfg(verus_keep_ghost_body)]
    from: Ghost<Seq<Exchange>>,
}

/// *rule* again.
#[verus_spec(r => ensures entry_of(r) == entry_of(*rule))]
fn copied(rule: &Marked) -> Marked {
    let mut uuids: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rule.uuids@.len(),
            uuids@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] uuids@[k]@ == rule.uuids@[k]@,
        decreases rule.uuids@.len() - i,
    ))]
    while i < rule.uuids.len() {
        uuids.push(rule.uuids[i].as_str().to_owned());
        i += 1;
    }
    let copy = Marked {
        id: rule.id.as_str().to_owned(),
        uuids,
    };
    proof! { assert(entry_of(copy).uuids =~= entry_of(*rule).uuids); }
    copy
}

/// *rules* but the one under *id*.
#[verus_spec(r =>
    ensures
        entries_of(r@) == match id {
            Some(id) => without(entries_of(rules@), id@),
            None => entries_of(rules@),
        },
)]
fn others(rules: &[Marked], id: Option<&str>) -> Vec<Marked> {
    let mut kept: Vec<Marked> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rules@.len(),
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
impl<P: Place> Held<P> {
    /// Where the rules are.
    #[verus_spec(r => ensures r == (self.seen().at == at.at()))]
    pub(crate) fn is_of(&self, at: &P) -> bool {
        proof! { use_type_invariant(self); }
        self.at.is(at)
    }

    /// Whether its reading began at *stamp* or later.
    #[verus_spec(r => ensures r == (stamp@ <= self.seen().begun))]
    pub(crate) fn since(&self, stamp: Stamp) -> bool {
        proof! { use_type_invariant(self); }
        self.begun.since(stamp)
    }

    /// Whether it lists the rule *id*.
    #[verus_spec(r => ensures r == lists(self.seen().rules(), id@))]
    pub(crate) fn lists(&self, id: &str) -> bool {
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

    /// The ids of the rules that carry the marker *uuid*, in the tenant's
    /// order, each once.
    #[verus_spec(r =>
        ensures
            forall|id: Seq<char>| #[trigger] marks_one(self.seen().rules(), uuid@, id) <==> exists|
                k: int,
            | 0 <= k < r@.len() && #[trigger] r@[k]@ == id,
    )]
    pub(crate) fn marked(&self, uuid: &str) -> Vec<String> {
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

    /// The rules, in the tenant's order, those of the run last.
    #[verus_spec(r => ensures entries_of(r@) == self.seen().rules())]
    pub(crate) fn as_rules(&self) -> &[Marked] {
        proof! { use_type_invariant(self); }
        self.rules.as_slice()
    }

    /// The rules, for a caller that only reads them.
    #[verus_spec(r => ensures entries_of(r@) == self.seen().rules())]
    pub(crate) fn into_rules(self) -> Vec<Marked> {
        proof! { use_type_invariant(&self); }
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
    pub(crate) fn add(&mut self, made: &Made<P>) {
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
        let begun = self.begun;
        proof_with! { seen: Ghost(seen) }
        let held = Held { at, rules, begun };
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
    pub(crate) fn remove(&mut self, gone: &Gone<P>) {
        proof! {
            use_type_invariant(&*self);
            use_type_invariant(gone);
        }
        if !self.at.is(&gone.at) {
            return;
        }
        let rules = others(self.rules.as_slice(), Some(gone.id.as_str()));
        proof_decl! {
            let ghost seen = self.seen@.then(Change::Gone { from: gone.from@, id: gone.id@ });
        }
        proof! { assert(seen.changes.drop_last() =~= self.seen@.changes); }
        let at = self.at.again();
        let begun = self.begun;
        proof_with! { seen: Ghost(seen) }
        let held = Held { at, rules, begun };
        *self = held;
    }

    /// The same listing.
    #[verus_spec(r => ensures r.seen() == self.seen())]
    pub(crate) fn again(&self) -> Self {
        proof! { use_type_invariant(self); }
        proof_with! { seen: Ghost(self.seen@) }
        Held {
            at: self.at.again(),
            rules: others(self.rules.as_slice(), None),
            begun: self.begun,
        }
    }
}

#[verus_verify]
impl<P: Place> Made<P> {
    /// The rule *id* of the marker *uuid*, which the tenant at *at* answered
    /// a create with.
    #[verus_spec(r =>
        with
            Ghost(by): Ghost<Seq<Exchange>>,
        requires
            P::creates(at.at(), by, id@),
        ensures
            r.at() == at.at(),
            r.change() == (Change::Made {
                by,
                rule: Entry {
                    id: id@,
                    uuids: match uuid {
                        Some(uuid) => seq![uuid@],
                        None => Seq::empty(),
                    },
                },
            }),
    )]
    pub(crate) fn new(at: &P, id: &str, uuid: Option<&str>) -> Self {
        let mut uuids: Vec<String> = Vec::new();
        if let Some(uuid) = uuid {
            uuids.push(uuid.to_owned());
        }
        let rule = Marked {
            id: id.to_owned(),
            uuids,
        };
        proof! {
            assert(entry_of(rule).uuids =~= match uuid {
                Some(uuid) => seq![uuid@],
                None => Seq::empty(),
            });
        }
        proof_with! { by: Ghost(by) }
        Self {
            at: at.again(),
            rule,
        }
    }

    /// The same rule.
    #[verus_spec(r =>
        ensures
            r.at() == self.at(),
            r.change() == self.change(),
    )]
    pub(crate) fn again(&self) -> Self {
        proof! { use_type_invariant(self); }
        proof_with! { by: Ghost(self.by@) }
        Self {
            at: self.at.again(),
            rule: copied(&self.rule),
        }
    }

    /// Its id.
    #[verus_spec(r => ensures self.change() matches Change::Made { rule, .. } && r@ == rule.id)]
    pub(crate) fn id(&self) -> &str {
        self.rule.id.as_str()
    }
}

#[verus_verify]
impl<P: Place> Gone<P> {
    /// The rule *id*, which the tenant at *at* does not hold any more.
    #[verus_spec(r =>
        with
            Ghost(from): Ghost<Seq<Exchange>>,
        requires
            P::shows_gone(at.at(), from, id@),
        ensures
            r.at() == at.at(),
            r.change() == (Change::Gone { from, id: id@ }),
    )]
    pub(crate) fn new(at: &P, id: &str) -> Self {
        proof_with! { from: Ghost(from) }
        Self {
            at: at.again(),
            id: id.to_owned(),
        }
    }

    /// Its id.
    #[verus_spec(r => ensures self.change() matches Change::Gone { id, .. } && r@ == id)]
    pub(crate) fn id(&self) -> &str {
        self.id.as_str()
    }
}

/// *census* with the id of every rule of *rules* counted.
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

/// *census* with every id of *others* counted.
#[verus_spec(r =>
    ensures
        r.ids() == census.ids().union(names(others@).to_set()),
        r.unnamed() == census.unnamed(),
        r.largest() == census.largest(),
)]
fn counted_too(census: Census, others: &[String]) -> Census {
    let mut census = census;
    let mut i = 0;
    proof! {
        broadcast use Seq::to_set_ensures;
        assert(census.ids() =~= census.ids().union(names(others@.take(0)).to_set()));
    }
    proof_decl! { let ghost before = census; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= others@.len(),
            census.ids() == before.ids().union(names(others@.take(i as int)).to_set()),
            census.unnamed() == before.unnamed(),
            census.largest() == before.largest(),
        decreases others@.len() - i,
    ))]
    while i < others.len() {
        let id = others[i].as_str().to_owned();
        proof! {
            let taken = names(others@.take(i as int));
            assert(names(others@.take(i + 1)) =~= taken.push(id@));
            taken.lemma_push_to_set_commute(id@);
            assert(before.ids().union(taken.to_set()).insert(id@) =~= before.ids().union(
                taken.to_set().insert(id@),
            ));
        }
        let (next, _) = census.item(Some(id));
        census = next;
        i += 1;
    }
    proof! { assert(others@.take(i as int) =~= others@); }
    census
}

/// Lists the rules at *at*, whole: from the first page to the last, at most
/// *limit*.
///
/// A rule deleted while the listing pages makes the pages count fewer rules
/// than the largest total read, so the lookup fails rather than reading the
/// listing as whole: safe, nothing is written.
///
/// # Errors
///
/// Why the rules are not known to be all there.
#[verus_spec(r =>
    requires
        forall|pages: Seq<Exchange>| #[trigger]
            all_of::<P>(at.at(), pages) ==> P::whole(at.at(), pages) && P::entries(at.at(), pages)
                == listed::<P>(at.at(), pages),
    ensures
        r matches Ok(held) ==> held.seen().at == at.at(),
)]
#[expect(clippy::too_many_lines, reason = "half of them are the proof")]
pub(crate) async fn list<P: Place + Paging, E>(
    line: Line<'_, E>,
    at: &P,
    limit: usize,
) -> Result<Held<P>, Unlisted<E>> {
    proof_with! { Ghost(reads_only()) }
    let mut wire = Wire::open(line);
    let begun = wire.now();
    let mut rules: Vec<Marked> = Vec::new();
    let mut census = Census::new();
    let mut cursor: Option<String> = None;
    let mut pages = Pages::new(limit);
    let mut cursors = Cursors::new();
    let mut number: usize = 0;
    proof! {
        broadcast use Seq::to_set_ensures;
        assert(census.ids() =~= counts::<P>(at.at(), wire.log()).to_set()) by {
            reveal(counts);
        }
        reveal(follows);
        reveal(listed);
        reveal(totals_within);
        reveal(begun_since);
        assert(entries_of(rules@) =~= listed::<P>(at.at(), wire.log()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            wire.license() == reads_only(),
            begun@ <= wire.time(),
            begun_since(wire.log(), begun@),
            partly::<P>(at.at(), wire.log(), string_of(cursor)),
            entries_of(rules@) == listed::<P>(at.at(), wire.log()),
            census.ids() == counts::<P>(at.at(), wire.log()).to_set(),
            census.unnamed() == 0,
            totals_within::<P>(at.at(), wire.log(), census.largest() as nat),
            number == wire.log().len(),
            number == pages.taken(),
            pages.limit() == limit,
            forall|pages: Seq<Exchange>| #[trigger]
                all_of::<P>(at.at(), pages) ==> P::whole(at.at(), pages) && P::entries(
                    at.at(),
                    pages,
                ) == listed::<P>(at.at(), pages),
        decreases pages.limit() - pages.taken(),
    ))]
    while pages.take() {
        proof_decl! {
            let ghost log = wire.log();
            let ghost least = census.largest() as nat;
        }
        let call = at.call(
            number,
            match &cursor {
                Some(cursor) => Some(cursor.as_str()),
                None => None,
            },
        );
        let answer = match wire.send(call).await {
            Ok(answer) => answer,
            Err(error) => return Err(Unlisted::on(number, Why::Failed(error))),
        };
        if !succeeded(answer.status) {
            return Err(Unlisted::on(number, Why::Refused(answer)));
        }
        let Some(page) = at.read(&answer) else {
            return Err(Unlisted::on(number, Why::Unreadable(answer)));
        };
        proof_decl! { let ghost shown = shown(page); }
        let mut marked = page.rules;
        census = counted(census, marked.as_slice());
        census = counted_too(census, page.others.as_slice()).total(page.total.unwrap_or(0));
        proof! {
            lemma_page::<P>(
                at.at(),
                log,
                string_of(cursor),
                wire.log().last(),
                least,
                census.largest() as nat,
                begun@,
            );
            assert(wire.log() == log.push(wire.log().last()));
            assert(entries_of(rules@ + marked@) =~= entries_of(rules@) + entries_of(marked@));
            lemma_joined(ids(shown.entries), shown.others);
            lemma_joined(counts::<P>(at.at(), log), ids(shown.entries) + shown.others);
            assert(census.ids() =~= counts::<P>(at.at(), wire.log()).to_set());
        }
        rules.append(&mut marked);
        let last = match &page.next {
            Next::End => true,
            Next::At(_) => false,
            Next::Counted => census.whole(),
        };
        if last {
            if !census.whole() {
                return Err(Unlisted::on(
                    number,
                    Why::Short {
                        status: answer.status,
                        held: census.held(),
                        expected: census.expected(),
                    },
                ));
            }
            proof_decl! {
                let ghost seen = Seen::<P> {
                    at: at.at(),
                    begun: begun@,
                    pages: wire.log(),
                    changes: Seq::empty(),
                };
            }
            proof! {
                lemma_totals::<P>(
                    at.at(),
                    wire.log(),
                    census.largest() as nat,
                    counts::<P>(at.at(), wire.log()).to_set().len(),
                );
                assert(all_of::<P>(at.at(), wire.log()));
            }
            proof_with! { seen: Ghost(seen) }
            let held = Held {
                at: at.again(),
                rules,
                begun,
            };
            return Ok(held);
        }
        cursor = match page.next {
            Next::At(next) => {
                let (known, fresh) = cursors.first_time(next.as_str().to_owned());
                cursors = known;
                if !fresh {
                    return Err(Unlisted::on(number, Why::Repeated(answer.status, next)));
                }
                Some(next)
            }
            _ => None,
        };
        number += 1;
    }
    Err(Unlisted::on(number, Why::Capped))
}

// The contract: what a listing is known from. Ghost only, erased from a normal build.
verus! {

/// A listed rule: its id, and the markers it carries.
#[cfg(verus_keep_ghost)]
pub(crate) ghost struct Entry {
    pub(crate) id: Seq<char>,
    pub(crate) uuids: Seq<Seq<char>>,
}

/// A [`Page`], as the proofs read it.
#[cfg(verus_keep_ghost)]
pub(crate) ghost struct Shown {
    pub(crate) entries: Seq<Entry>,
    pub(crate) others: Seq<Seq<char>>,
    pub(crate) next: Next<Seq<char>>,
    pub(crate) total: nat,
}

/// The texts of `strings`.
pub(crate) open(crate) spec fn names(strings: Seq<String>) -> Seq<Seq<char>> {
    strings.map_values(|text: String| text@)
}

/// `rule` as an entry.
pub(crate) open(crate) spec fn entry_of(rule: Marked) -> Entry {
    Entry { id: rule.id@, uuids: names(rule.uuids@) }
}

/// `rules` as entries.
pub(crate) open(crate) spec fn entries_of(rules: Seq<Marked>) -> Seq<Entry> {
    rules.map_values(|rule: Marked| entry_of(rule))
}

/// `page`, as the proofs read it.
pub(crate) open(crate) spec fn shown(page: Page) -> Shown {
    Shown {
        entries: entries_of(page.rules@),
        others: names(page.others@),
        next: match page.next {
            Next::End => Next::End,
            Next::At(cursor) => Next::At(cursor@),
            Next::Counted => Next::Counted,
        },
        total: match page.total {
            Some(total) => total as nat,
            None => 0,
        },
    }
}

/// The text of `cursor`.
pub(crate) open(crate) spec fn text_of(cursor: Option<&str>) -> Option<Seq<char>> {
    match cursor {
        Some(cursor) => Some(cursor@),
        None => None,
    }
}

/// The text of `cursor`.
spec fn string_of(cursor: Option<String>) -> Option<Seq<char>> {
    match cursor {
        Some(cursor) => Some(cursor@),
        None => None,
    }
}

/// The page an exchange read; `None` when it read none.
pub(crate) open(crate) spec fn read<P: Paging>(at: P::At, exchange: Exchange) -> Option<Shown> {
    match exchange.reply {
        Some(reply) => if success(reply.status) {
            P::page(at, reply.body)
        } else {
            None
        },
        None => None,
    }
}

/// The cursor that a page names of the one after it.
pub(crate) open(crate) spec fn cursor_after<P: Paging>(at: P::At, page: Exchange) -> Option<
    Seq<char>,
> {
    match read::<P>(at, page)->Some_0.next {
        Next::At(cursor) => Some(cursor),
        _ => None,
    }
}

/// `pages` are the pages from the first on, each asked for by its number and
/// the cursor the one before it named, each answered and readable; and none
/// but the last says that nothing comes after it.
#[verifier::opaque]
pub(crate) open(crate) spec fn follows<P: Paging>(at: P::At, pages: Seq<Exchange>) -> bool {
    forall|i: int|
        #![trigger pages[i]]
        0 <= i < pages.len() ==> {
            &&& happened(pages[i])
            &&& read::<P>(at, pages[i]) is Some
            &&& pages[i].sent == P::asks(
                at,
                i as nat,
                if i == 0 {
                    None
                } else {
                    cursor_after::<P>(at, pages[i - 1])
                },
            )
            &&& i > 0 ==> !(read::<P>(at, pages[i - 1])->Some_0.next is End)
        }
}

/// `pages` are the first pages, and `cursor` asks for the one after them.
spec fn partly<P: Paging>(at: P::At, pages: Seq<Exchange>, cursor: Option<Seq<char>>) -> bool {
    &&& follows::<P>(at, pages)
    &&& if pages.len() == 0 {
        cursor is None
    } else {
        &&& cursor == cursor_after::<P>(at, pages.last())
        &&& !(read::<P>(at, pages.last())->Some_0.next is End)
    }
}

/// The rules of `pages`, in order.
#[verifier::opaque]
pub(crate) open(crate) spec fn listed<P: Paging>(at: P::At, pages: Seq<Exchange>) -> Seq<Entry>
    decreases pages.len(),
{
    if pages.len() == 0 {
        Seq::empty()
    } else {
        listed::<P>(at, pages.drop_last()) + read::<P>(at, pages.last())->Some_0.entries
    }
}

/// The ids of every rule of `pages`, those that deploy never looks for too.
#[verifier::opaque]
pub(crate) open(crate) spec fn counts<P: Paging>(at: P::At, pages: Seq<Exchange>) -> Seq<Seq<char>>
    decreases pages.len(),
{
    if pages.len() == 0 {
        Seq::empty()
    } else {
        let page = read::<P>(at, pages.last())->Some_0;
        counts::<P>(at, pages.drop_last()) + (ids(page.entries) + page.others)
    }
}

/// The ids of `rules`.
pub(crate) open(crate) spec fn ids(rules: Seq<Entry>) -> Seq<Seq<char>> {
    rules.map_values(|rule: Entry| rule.id)
}

/// No page gave a total above `count`.
#[verifier::opaque]
pub(crate) open(crate) spec fn totals_within<P: Paging>(
    at: P::At,
    pages: Seq<Exchange>,
    count: nat,
) -> bool {
    forall|i: int|
        0 <= i < pages.len() ==> read::<P>(at, #[trigger] pages[i])->Some_0.total <= count
}

/// `pages` are the whole listing: to a page that names none after it, and with
/// as many rules, each counted once, as the largest total any page gave.
pub(crate) open(crate) spec fn all_of<P: Paging>(at: P::At, pages: Seq<Exchange>) -> bool {
    &&& pages.len() > 0
    &&& follows::<P>(at, pages)
    &&& !(read::<P>(at, pages.last())->Some_0.next is At)
    &&& totals_within::<P>(at, pages, counts::<P>(at, pages).to_set().len())
}

/// None of `pages` was asked for before `begun`.
#[verifier::opaque]
pub(crate) open(crate) spec fn begun_since(pages: Seq<Exchange>, begun: nat) -> bool {
    forall|i: int| 0 <= i < pages.len() ==> begun <= (#[trigger] pages[i]).began
}

/// One page more.
proof fn lemma_page<P: Paging>(
    at: P::At,
    pages: Seq<Exchange>,
    cursor: Option<Seq<char>>,
    page: Exchange,
    least: nat,
    count: nat,
    begun: nat,
)
    requires
        partly::<P>(at, pages, cursor),
        happened(page),
        page.sent == P::asks(at, pages.len(), cursor),
        read::<P>(at, page) is Some,
        totals_within::<P>(at, pages, least),
        least <= count,
        read::<P>(at, page)->Some_0.total <= count,
        begun_since(pages, begun),
        begun <= page.began,
    ensures
        follows::<P>(at, pages.push(page)),
        listed::<P>(at, pages.push(page)) == listed::<P>(at, pages) + read::<P>(
            at,
            page,
        )->Some_0.entries,
        counts::<P>(at, pages.push(page)) == counts::<P>(at, pages) + (ids(
            read::<P>(at, page)->Some_0.entries,
        ) + read::<P>(at, page)->Some_0.others),
        totals_within::<P>(at, pages.push(page), count),
        begun_since(pages.push(page), begun),
{
    reveal(follows);
    reveal(listed);
    reveal(counts);
    reveal(totals_within);
    reveal(begun_since);
    assert(pages.push(page).drop_last() =~= pages);
}

/// A total within `least` is within `count`.
proof fn lemma_totals<P: Paging>(at: P::At, pages: Seq<Exchange>, least: nat, count: nat)
    requires
        totals_within::<P>(at, pages, least),
        least <= count,
    ensures
        totals_within::<P>(at, pages, count),
{
    reveal(totals_within);
}

/// What this run saw change on the tenant.
#[cfg(verus_keep_ghost)]
pub(crate) ghost enum Change {
    /// It created the rule.
    Made { by: Seq<Exchange>, rule: Entry },
    /// The tenant holds the rule `id` no more.
    Gone { from: Seq<Exchange>, id: Seq<char> },
}

/// `rules` but the one under `id`.
pub(crate) open(crate) spec fn without(rules: Seq<Entry>, id: Seq<char>) -> Seq<Entry>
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
pub(crate) open(crate) spec fn corrected(rules: Seq<Entry>, changes: Seq<Change>) -> Seq<Entry>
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

/// What a listing was read from: the pages, none asked for before `begun`, and
/// what the run changed since.
#[cfg(verus_keep_ghost)]
#[verifier::reject_recursive_types(P)]
pub(crate) ghost struct Seen<P: Place> {
    pub(crate) at: P::At,
    pub(crate) begun: nat,
    pub(crate) pages: Seq<Exchange>,
    pub(crate) changes: Seq<Change>,
}

#[cfg(verus_keep_ghost)]
impl<P: Place> Seen<P> {
    /// It all took place, and the pages are the whole listing.
    pub(crate) open(crate) spec fn sound(self) -> bool {
        &&& P::whole(self.at, self.pages)
        &&& begun_since(self.pages, self.begun)
        &&& forall|i: int|
            0 <= i < self.changes.len() ==> match #[trigger] self.changes[i] {
                Change::Made { by, rule } => P::creates(self.at, by, rule.id),
                Change::Gone { from, id } => P::shows_gone(self.at, from, id),
            }
    }

    /// The rules it shows.
    pub(crate) open(crate) spec fn rules(self) -> Seq<Entry> {
        corrected(P::entries(self.at, self.pages), self.changes)
    }

    /// `change` came after it.
    pub(crate) open(crate) spec fn then(self, change: Change) -> Seen<P> {
        Seen { changes: self.changes.push(change), ..self }
    }
}

/// `rules` has one under `id`.
pub(crate) open(crate) spec fn lists(rules: Seq<Entry>, id: Seq<char>) -> bool {
    exists|k: int| 0 <= k < rules.len() && (#[trigger] rules[k]).id == id
}

/// `rules` has one under `id` that carries the marker `uuid`.
pub(crate) open(crate) spec fn marks_one(
    rules: Seq<Entry>,
    uuid: Seq<char>,
    id: Seq<char>,
) -> bool {
    exists|k: int|
        0 <= k < rules.len() && (#[trigger] rules[k]).id == id && rules[k].uuids.contains(uuid)
}

impl<P: Place> Held<P> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.seen@.sound()
        &&& self.seen@.at == self.at.at()
        &&& self.seen@.begun == self.begun@
        &&& entries_of(self.rules@) == self.seen@.rules()
    }

    /// What it was read from.
    pub(crate) closed spec fn seen(&self) -> Seen<P> {
        self.seen@
    }

    /// What it was read from took place.
    pub(crate) proof fn lemma_sound(tracked &self)
        ensures
            self.seen().sound(),
    {
        use_type_invariant(self);
    }
}

impl<P: Place> Made<P> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        P::creates(self.at.at(), self.by@, self.rule.id@)
    }

    /// Where the rule is.
    pub(crate) closed spec fn at(&self) -> P::At {
        self.at.at()
    }

    /// What it changes in a listing.
    pub(crate) closed spec fn change(&self) -> Change {
        Change::Made { by: self.by@, rule: entry_of(self.rule) }
    }

    /// It puts a rule in the listing.
    pub(crate) proof fn lemma_made(&self)
        ensures
            self.change() is Made,
    {
    }
}

impl<P: Place> Gone<P> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        P::shows_gone(self.at.at(), self.from@, self.id@)
    }

    /// Where the rule was.
    pub(crate) closed spec fn at(&self) -> P::At {
        self.at.at()
    }

    /// What it changes in a listing.
    pub(crate) closed spec fn change(&self) -> Change {
        Change::Gone { from: self.from@, id: self.id@ }
    }

    /// It takes a rule out of the listing.
    pub(crate) proof fn lemma_gone(&self)
        ensures
            self.change() is Gone,
    {
    }
}

/// A listing that lacks the rule `id` was read without it, or the run saw it
/// go.
pub(crate) proof fn lemma_lacks(rules: Seq<Entry>, changes: Seq<Change>, id: Seq<char>)
    requires
        !lists(corrected(rules, changes), id),
    ensures
        !lists(rules, id) || exists|i: int|
            0 <= i < changes.len() && (#[trigger] changes[i] matches Change::Gone { id: gone, .. }
                && gone == id),
    decreases changes.len(),
{
    if changes.len() > 0 {
        let before = corrected(rules, changes.drop_last());
        let left = match changes.last() {
            Change::Made { rule, .. } => rule.id,
            Change::Gone { id, .. } => id,
        };
        if let Change::Made { rule, .. } = changes.last() {
            let now = without(before, rule.id).push(rule);
            assert(now[now.len() - 1].id == rule.id);
            assert forall|k: int| 0 <= k < without(before, rule.id).len() implies (
            #[trigger] without(before, rule.id)[k]).id != id by {
                assert(now[k] == without(before, rule.id)[k]);
            }
        }
        if left != id {
            lemma_without(before, left, id);
            lemma_lacks(rules, changes.drop_last(), id);
            if exists|i: int|
                0 <= i < changes.len() - 1 && (
                #[trigger] changes.drop_last()[i] matches Change::Gone { id: gone, .. } && gone
                    == id) {
                let i = choose|i: int|
                    0 <= i < changes.len() - 1 && (
                    #[trigger] changes.drop_last()[i] matches Change::Gone { id: gone, .. } && gone
                        == id);
                assert(changes[i] == changes.drop_last()[i]);
            }
        } else {
            assert(changes[changes.len() - 1] is Gone);
        }
    }
}

/// A listing that holds the rule `id` was read with it, or the run made it.
pub(crate) proof fn lemma_lists(rules: Seq<Entry>, changes: Seq<Change>, id: Seq<char>)
    requires
        lists(corrected(rules, changes), id),
    ensures
        lists(rules, id) || exists|i: int|
            0 <= i < changes.len() && (#[trigger] changes[i] matches Change::Made { rule, .. }
                && rule.id == id),
    decreases changes.len(),
{
    if changes.len() > 0 {
        let before = corrected(rules, changes.drop_last());
        let now = corrected(rules, changes);
        let k = choose|k: int| 0 <= k < now.len() && (#[trigger] now[k]).id == id;
        let (left, made) = match changes.last() {
            Change::Made { rule, .. } => (rule.id, Some(rule)),
            Change::Gone { id, .. } => (id, None),
        };
        if made is Some && k == now.len() - 1 {
            assert(changes[changes.len() - 1] is Made);
        } else {
            assert(without(before, left)[k] == now[k]);
            lemma_kept(before, left, k);
            lemma_lists(rules, changes.drop_last(), id);
            if !lists(rules, id) {
                let i = choose|i: int|
                    0 <= i < changes.len() - 1 && (
                    #[trigger] changes.drop_last()[i] matches Change::Made { rule, .. } && rule.id
                        == id);
                assert(changes[i] == changes.drop_last()[i]);
            }
        }
    }
}

/// What is left once the rule `other` is out was there before.
proof fn lemma_kept(rules: Seq<Entry>, other: Seq<char>, k: int)
    requires
        0 <= k < without(rules, other).len(),
    ensures
        lists(rules, without(rules, other)[k].id),
    decreases rules.len(),
{
    let left = without(rules.drop_last(), other);
    if rules.last().id != other && k == left.len() {
        assert(rules[rules.len() - 1].id == rules.last().id);
    } else {
        lemma_kept(rules.drop_last(), other, k);
        let j = choose|j: int|
            0 <= j < rules.len() - 1 && (#[trigger] rules.drop_last()[j]).id == left[k].id;
        assert(rules[j].id == left[k].id);
    }
}

/// Taking the rule `other` out leaves `id` where it was.
proof fn lemma_without(rules: Seq<Entry>, other: Seq<char>, id: Seq<char>)
    requires
        other != id,
    ensures
        lists(rules, id) ==> lists(without(rules, other), id),
    decreases rules.len(),
{
    if rules.len() > 0 && lists(rules, id) {
        let k = choose|k: int| 0 <= k < rules.len() && (#[trigger] rules[k]).id == id;
        lemma_without(rules.drop_last(), other, id);
        let left = without(rules.drop_last(), other);
        if k < rules.len() - 1 {
            assert(rules.drop_last()[k].id == id);
            let j = choose|j: int| 0 <= j < left.len() && (#[trigger] left[j]).id == id;
            assert(left.push(rules.last())[j].id == id);
        } else {
            assert(left.push(rules.last())[left.len() as int].id == id);
        }
    }
}

/// `marks` of the rules is `marks_one` of their entries.
proof fn lemma_marks(rules: Seq<Marked>, uuid: Seq<char>, id: Seq<char>)
    ensures
        marks(rules, uuid, id) <==> marks_one(entries_of(rules), uuid, id),
{
    if marks(rules, uuid, id) {
        let k = choose|k: int|
            0 <= k < rules.len() && (#[trigger] rules[k]).id@ == id && held(rules[k].uuids@, uuid);
        let j = choose|j: int|
            0 <= j < rules[k].uuids@.len() && #[trigger] rules[k].uuids@[j]@ == uuid;
        assert(entries_of(rules)[k].uuids[j] == uuid);
        assert(entries_of(rules)[k].id == id);
    }
    if marks_one(entries_of(rules), uuid, id) {
        let k = choose|k: int|
            0 <= k < entries_of(rules).len() && (#[trigger] entries_of(rules)[k]).id == id
                && entries_of(rules)[k].uuids.contains(uuid);
        assert(entries_of(rules)[k] == entry_of(rules[k]));
        let j = entries_of(rules)[k].uuids.index_of(uuid);
        assert(rules[k].uuids@[j]@ == uuid);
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
