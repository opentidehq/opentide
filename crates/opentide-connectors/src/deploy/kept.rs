//! Verus: proved in #5318
//!
//! How the run's cache ([`Listings`](super::listing::Listings)) keeps a proved
//! listing ([`Held`]) and corrects it. What each function does is the proved
//! function it calls. They have a file of their own because nothing that Verus
//! does not read may stand beside the evidence of a listing (`tests/wire.rs`).

use opentide_compile::marker::Marked;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::deploy::listed::{Change, Entry, Seen, entries_of, lists, without};
use crate::deploy::listed::{Gone, Held, Made, Place};
#[cfg(verus_keep_ghost)]
use crate::deploy::listing::{self, keys_of};
use crate::deploy::listing::{Exact, Keyed, Listed, ListedRule, Named, Rules, Text};

#[verus_verify]
impl<P: Place + Send + Sync + 'static> ListedRule for Made<P> {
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
impl<P: Place + Send + 'static> Named for Gone<P> {
    #[verus_spec]
    fn id(&self) -> &str {
        Gone::id(self)
    }
}

#[verus_verify]
impl<P: Place + Send + Sync + 'static> Listed for Held<P> {
    #[verus_spec]
    fn rules(&self) -> &[Marked] {
        let rules = self.as_rules();
        proof! { assert(keys_of(rules@) =~= names(entries_of(rules@))); }
        rules
    }

    #[verus_spec]
    fn add(&mut self, _id: &str, made: &Made<P>) {
        proof! {
            let seen = self.seen();
            made.lemma_made();
            lemma_then(seen, made.change());
            lemma_names(seen.rules(), _id@);
            assert(names(without(seen.rules(), _id@).push(made.change()->rule)) =~= names(
                without(seen.rules(), _id@),
            ).push(made.key()));
        }
        Held::add(self, made);
    }

    #[verus_spec]
    fn remove(&mut self, gone: &Gone<P>) {
        proof! {
            let seen = self.seen();
            gone.lemma_gone();
            lemma_then(seen, gone.change());
            lemma_names(seen.rules(), gone.text());
        }
        Held::remove(self, gone);
    }

    #[verus_spec]
    fn again(&self) -> Self {
        Held::again(self)
    }
}

// The contract. Ghost only, erased from a normal build.
verus! {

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

/// One more change of a listing.
proof fn lemma_then<P: Place>(seen: Seen<P>, change: Change)
    ensures
        seen.then(change).rules() == match change {
            Change::Made { rule, .. } => without(seen.rules(), rule.id).push(rule),
            Change::Gone { id, .. } => without(seen.rules(), id),
        },
{
    let changes = seen.changes.push(change);
    assert(changes.drop_last() =~= seen.changes);
    assert(changes.last() == change);
}

/// What a listing lacks to the cache, it lacks.
pub(crate) proof fn lemma_unlisted<P: Place + Send + Sync + 'static>(held: &Held<P>, id: Seq<char>)
    requires
        !listing::listed(*held, listing::name_of::<Held<P>>(id)),
    ensures
        !lists(held.seen().rules(), id),
{
    let rules = held.seen().rules();
    if lists(rules, id) {
        let k = choose|k: int| 0 <= k < rules.len() && (#[trigger] rules[k]).id == id;
        assert(names(rules)[k] == Some(id));
    }
}

impl<P: Place> Keyed for Made<P> {
    open(crate) spec fn key(&self) -> Option<Seq<char>> {
        Some(self.change()->rule.id)
    }

    open(crate) spec fn marks(&self) -> Seq<Seq<char>> {
        self.change()->rule.uuids
    }
}

impl<P: Place> Text for Gone<P> {
    open(crate) spec fn text(&self) -> Seq<char> {
        self.change()->id
    }
}

impl<P: Place + Send + Sync + 'static> Rules for Held<P> {
    type Rule = Marked;

    type Made = Made<P>;

    type Gone = Gone<P>;

    closed spec fn keys(&self) -> Seq<Option<Seq<char>>> {
        names(self.seen().rules())
    }

    open(crate) spec fn takes(&self, made: Made<P>) -> bool {
        made.at() == self.seen().at
    }

    open(crate) spec fn drops(&self, gone: Gone<P>) -> bool {
        gone.at() == self.seen().at
    }
}

} // verus!
