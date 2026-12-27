//! The events in the order the engine has them, and where a row stands among
//! them: at the first of the events behind it (specs/mir.md, "Traces, rows and
//! environments").

use vstd::hash_map::StringHashMap;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{came_at, lemma_came_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

use crate::behind::Behind;
use crate::source::Event;
#[cfg(verus_keep_ghost)]
use crate::table::ids_of;

/// The events of a trace in their order, and where each first stands.
#[verus_verify]
pub struct Came<'a> {
    /// The events.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(dead_code, reason = "the contracts speak of them")
    )]
    events: &'a Vec<Event>,
    /// How many there are.
    many: usize,
    /// The first place of each identity.
    at: StringHashMap<usize>,
}

verus! {

/// The identities of some events.
pub open(crate) spec fn names_in(of: Seq<Event>) -> Seq<Text> {
    of.map_values(|v: Event| v.id@)
}

/// Whether each of these identities is where it first stands, and no other.
closed spec fn are_first(at: Map<Text, usize>, of: Seq<Text>) -> bool {
    &&& forall|id: Text| #[trigger]
        at.contains_key(id) ==> at[id] < of.len() && of[at[id] as int] == id && forall|k: int|
            0 <= k < at[id] ==> #[trigger] of[k] != id
    &&& forall|k: int| 0 <= k < of.len() ==> at.contains_key(#[trigger] of[k])
}

#[expect(clippy::elidable_lifetime_names, reason = "Verus reads a type invariant's lifetime by its name")]
impl<'a> Came<'a> {
    /// Each identity is where it first stands.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        &&& self.at.well_formed()
        &&& self.many == self.events@.len()
        &&& are_first(self.at@, names_in(self.events@))
    }

    /// The identities of the events, in their order.
    pub closed spec fn ids(self) -> Seq<Text> {
        names_in(self.events@)
    }
}

/// The first place of an event that is behind a row is the row's.
proof fn lemma_is_first(came: Seq<Text>, behind: Set<Text>, at: int)
    requires
        0 <= at <= came.len(),
        at < came.len() ==> behind.contains(came[at]),
        forall|k: int| 0 <= k < at ==> !behind.contains(#[trigger] came[k]),
    ensures
        came_at(came, behind) == at,
{
    lemma_came_at(came, behind);
    let found = came_at(came, behind) as int;
    if found < at {
        assert(!behind.contains(came[found]));
    }
    if at < found {
        assert(!behind.contains(came[at]));
    }
}

/// Those of a list have the last one or are those before it.
proof fn lemma_ids_taken(of: Seq<String>, k: int)
    requires
        0 <= k < of.len(),
    ensures
        ids_of(of.take(k + 1)) == ids_of(of.take(k)).insert(of[k]@),
{
    assert(of.take(k + 1).drop_last() =~= of.take(k));
    assert(of.take(k + 1).last() == of[k]);
}

} // verus!

#[verus_verify]
impl<'a> Came<'a> {
    /// Those of a trace.
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        ensures
            r.ids() == names_in(events@),
    )]
    pub(crate) fn of(events: &'a Vec<Event>) -> Self {
        let mut at: StringHashMap<usize> = StringHashMap::new();
        let mut i: usize = 0;
        proof_decl! { let ghost all = names_in(events@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= events@.len(),
                all == names_in(events@),
                at.well_formed(),
                are_first(at@, all.take(i as int)),
            decreases events@.len() - i,
        ))]
        while i < events.len() {
            let id = &events[i].id;
            proof_decl! {
                let ghost (was, seen) = (at@, all.take(i as int));
                let ghost now = all.take(i + 1);
            }
            proof! {
                assert(now =~= seen.push(id@));
                assert(now[i as int] == id@);
                assert forall|k: int| 0 <= k < seen.len() implies #[trigger] now[k] == seen[k] by {}
            }
            if !at.contains_key(id.as_str()) {
                at.insert(id.clone(), i);
                proof! {
                    assert forall|k: int| 0 <= k < seen.len() implies #[trigger] now[k] != id@ by {
                        assert(was.contains_key(seen[k]));
                    }
                }
            }
            i += 1;
        }
        proof! { assert(all.take(i as int) =~= all); }
        Self {
            events,
            many: events.len(),
            at,
        }
    }

    /// Where the first event behind a row stands; behind them all when none is
    /// here.
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        ensures
            r == came_at(self.ids(), behind.ids()),
    )]
    pub(crate) fn place(&self, behind: &Behind) -> usize {
        proof! { use_type_invariant(self); }
        if let Some(id) = behind.only() {
            proof! { assert(Set::<Text>::empty().insert(id@).contains(id@)); }
            let r = match self.at.get(id.as_str()) {
                Some(at) => *at,
                None => self.many,
            };
            proof! { lemma_is_first(self.ids(), behind.ids(), r as int); }
            return r;
        }
        let names = behind.names();
        let mut best = self.many;
        let mut k: usize = 0;
        proof! { assert(names@.take(0).len() == 0); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= names@.len(),
                self.wf(),
                best <= self.ids().len(),
                self.ids() == names_in(self.events@),
                best < self.ids().len() ==> ids_of(names@.take(k as int)).contains(self.ids()[best as int]),
                forall|j: int| 0 <= j < best ==> !ids_of(names@.take(k as int)).contains(#[trigger] self.ids()[j]),
            decreases names@.len() - k,
        ))]
        while k < names.len() {
            proof! { lemma_ids_taken(names@, k as int); }
            if let Some(at) = self.at.get(names[k].as_str()) {
                if *at < best {
                    best = *at;
                }
            }
            k += 1;
        }
        proof! {
            assert(names@.take(k as int) =~= names@);
            lemma_is_first(self.ids(), behind.ids(), best as int);
        }
        best
    }
}
