//! Verus: proved in #5318
//!
//! All that a run knows of one tenant's rules, as a plain value: the listing it
//! keeps, the rules it created, the ids the tenant answered not found for, and
//! what it did while a load runs. Every step is proved against a ghost log of
//! what happened, so what a listing says is said of the run, not of these
//! fields (`faithful`, `settled`). A normal build erases the log, the specs and
//! the proofs.

use std::future::Future;
use std::mem::replace;
use std::sync::Arc;

use vstd::prelude::*;

use super::clock::{Begun, Loads, Moment, Since};
use super::lock::{Guarded, History};
#[cfg(verus_keep_ghost)]
use super::lock::{Locked, was};
#[cfg(verus_keep_ghost)]
use super::rules::{
    Keyed, Rules, Text, alike, keys_of, lemma_pushed, lemma_without, listed, name_of, without,
};
use super::rules::{Listed, ListedRule, Named, holds, owned_value};

/// A rule this run created.
#[verus_verify(reject_recursive_types(T))]
pub(super) struct Own<T: Listed> {
    /// Its id.
    pub(super) id: String,
    /// The rule, as a listing holds it.
    pub(super) made: T::Made,
}

/// A change of the run's to what a tenant holds.
#[verus_verify(reject_recursive_types(T))]
pub(super) enum Write<T: Listed> {
    /// It created this rule.
    Made(Arc<Own<T>>),
    /// It deleted this rule, or made it again under another id.
    Gone(T::Gone),
}

/// What a run knows of one tenant's rules.
#[verus_verify(reject_recursive_types(T))]
pub(super) struct State<T: Listed> {
    /// The listing, and which load it is.
    listing: Option<(Begun, Arc<T>)>,
    /// Whether the kept listing holds a rule the tenant answered not found
    /// for after it was begun: the next caller lists the tenant again.
    stale: bool,
    /// The ids the tenant answered not found this run, each with when.
    doubted: Vec<(String, Moment)>,
    /// The load whose listing held a rule the tenant had answered not found
    /// before it began.
    contradicted: Option<Begun>,
    /// Those of `doubted` for which the listing is to be read again: no caller
    /// did it yet ([`State::doubt`]).
    waiting: Vec<(String, Moment)>,
    /// The rules this run created and did not delete.
    made: Vec<Arc<Own<T>>>,
    /// The load now running. One whose caller was dropped still reads as
    /// running, until the next begins.
    loading: Option<Begun>,
    /// What the run wrote since that load began.
    notes: Vec<Write<T>>,
    /// All that happened, in order.
    #[cfg(verus_keep_ghost_body)]
    log: Ghost<Seq<Event<T>>>,
    /// Where in the log the load of the kept listing begins, and what the
    /// tenant answered it.
    #[cfg(verus_keep_ghost_body)]
    kept: Ghost<(int, ISet<Seq<char>>)>,
    /// Where in the log the load now running begins.
    #[cfg(verus_keep_ghost_body)]
    from: Ghost<int>,
}

/// What [`State::serve`] answers a caller that asks for a listing.
#[verus_verify(reject_recursive_types(T))]
pub(super) enum Served<T: Listed> {
    /// The kept one, and which load it is.
    Kept(Begun, Arc<T>),
    /// The tenant is to be listed: this load of it begins.
    Load(Begun),
}

/// What a listing says of a rule the tenant answered not found.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Verdict {
    /// The listing lacks it: the rule is gone.
    Gone,
    /// The rule is still listed: it is not known to be gone.
    Listed,
    /// The listing may predate the rule's deletion: list the tenant again,
    /// after this moment.
    ListAgain(Moment),
}

#[verus_verify]
impl<T: Listed> Guarded for State<T> {}

#[verus_verify]
impl<T: Listed> State<T> {
    /// Nothing known.
    #[verus_spec(r => ensures r.wf(), r.log() == Seq::<Event<T>>::empty())]
    pub(super) fn new() -> Self {
        proof_with! { log: Ghost(Seq::empty()), kept: Ghost((0, ISet::empty())), from: Ghost(0) }
        Self {
            listing: None,
            stale: false,
            doubted: Vec::new(),
            contradicted: None,
            waiting: Vec::new(),
            made: Vec::new(),
            loading: None,
            notes: Vec::new(),
        }
    }

    /// The listing for a caller that needs one begun after *moment*: the kept
    /// one exactly when nothing makes it stale and its load is counted later,
    /// else a load, which begins now.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r matches Served::Kept(begun, listing) ==> {
                &&& final(self).log() == old(self).log()
                &&& final(self).loading() == old(self).loading()
                &&& begun.count() > moment.count()
                &&& given(final(self).log(), begun, *listing)
                &&& settled(final(self).log(), begun, *listing)
            },
            r matches Served::Load(begun) ==> {
                &&& final(self).log() == old(self).log().push(Event::Began(begun))
                &&& final(self).loading() == Some(begun)
                &&& final(self).served() == old(self).served()
                &&& final(self).stale() == old(self).stale()
                &&& begins(clock.at(), clock.past(), begun)
                &&& old(self).served() matches Some(kept) ==> old(self).stale() || kept.0.count() <= moment.count()
            },
    )]
    #[expect(clippy::collapsible_if, reason = "Verus has no `if let` chains")]
    pub(super) fn serve(&mut self, moment: Moment, clock: &Since<'_>) -> Served<T> {
        if !self.stale {
            if let Some((begun, listing)) = &self.listing {
                if begun.after(moment) {
                    return Served::Kept(*begun, Arc::clone(listing));
                }
            }
        }
        let begun = begin(clock);
        // Those of an earlier load, which failed or was dropped, are on the
        // tenant by now.
        self.notes = Vec::new();
        self.loading = Some(begun);
        proof! {
            let event = Event::Began(begun);
            lemma_event(self.log@, event);
            self.from = Ghost(self.log@.len() as int);
            self.log = Ghost(self.log@.push(event));
            assert(writes(self.log@, self.from@) =~= Seq::empty());
            if self.listing is Some {
                lemma_kept(old(self).log@, event, self.kept@.0, self.served()->Some_0.0, self.kept@.1, self.served()->Some_0.1);
            }
            assert(self.made_wf());
            assert(self.doubted_wf());
            assert(self.waiting_wf());
            assert(self.notes_wf());
            assert(self.kept_wf());
        }
        Served::Load(begun)
    }

    /// *load*, the load *begun*'s, as the run keeps it: with what the run wrote
    /// while it ran, and the rules the run created that it lacks though they
    /// are not known to be gone, for a vendor's list may show a rule late.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).loading() == Some(begun),
            loaded(begun, load),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log().push(final(self).log().last()),
            final(self).log().last() matches Event::Read(read, rules, _) && read == begun && rules
                == rules_of(load),
            final(self).loading() is None,
            given(final(self).log(), begun, *r),
            final(self).served() == Some((begun, *r)),
            final(self).stale() ==> exists|name: Seq<char>, moment: Moment| #[trigger]
                deferred(final(self).log(), name, moment) && moment.count() >= begun.count()
                    && listed(*r, name),
    )]
    #[expect(
        clippy::mem_replace_with_default,
        reason = "Verus has no specification of `mem::take`"
    )]
    pub(super) fn finish(&mut self, begun: Begun, load: T) -> Arc<T> {
        proof_decl! {
            let ghost log = self.log@;
            let ghost at = self.from@;
            let ghost read = rules_of(load);
        }
        let notes = replace(&mut self.notes, Vec::new());
        self.loading = None;
        let listing = corrected(load, notes.as_slice());
        proof_decl! {
            let ghost event = Event::<T>::Read(begun, read, rules_of(listing));
            let ghost doubted = self.doubted@;
        }
        // Listed after a not-found answer: the answer says no more.
        relist(&mut self.doubted, self.made.as_slice(), begun, &listing);
        proof! {
            lemma_event(log, event);
            assert(answers::<T>(begun, read));
            self.log = Ghost(log.push(event));
            self.kept = Ghost((at, read));
            lemma_told(log, at, listing);
            assert(self.made_wf());
            lemma_relisted(log, event, doubted, self.doubted@, self.made@);
            assert(self.doubted_wf());
            assert(self.waiting_wf());
        }
        proof_decl! { let ghost before = listing; }
        let listing = owe(
            listing,
            self.made.as_slice(),
            self.doubted.as_slice(),
            begun,
        );
        proof! {
            assert(self.log@[self.log@.len() - 1] == event);
            assert(answered(self.log@, begun, read));
            assert forall|name: Seq<char>| #[trigger] listed(before, name) == match told(
                writes(log, at),
                before,
                name,
            ) {
                Some(there) => there,
                None => read.contains(name),
            } by {
                lemma_told_alike(writes(log, at), load, before, name);
                assert(read.contains(name) == listed(load, name));
            }
            lemma_finished(log, event, at, begun, read, before, listing, self.made@, self.doubted@);
        }
        self.stale = holds_since(self.waiting.as_slice(), begun, &listing);
        self.contradicted = None;
        let listing = Arc::new(listing);
        self.listing = Some((begun, Arc::clone(&listing)));
        proof! {
            if self.stale {
                let one = choose|one: (String, Moment)| #[trigger] self.waiting@.contains(one)
                    && begun.count() <= one.1.count() && listed(*listing, name_of::<T>(one.0@));
                assert(deferred(self.log@, name_of::<T>(one.0@), one.1));
            }
            assert(self.kept_wf()) by {
                if !self.stale {
                    assert forall|name: Seq<char>, moment: Moment| #[trigger]
                        waits(self.log@, name, moment) && moment.count() >= begun.count()
                        implies !listed(*listing, name) by {
                        assert(noted::<T>(self.waiting@, name, moment));
                    }
                }
            }
            assert(self.notes_wf());
        }
        listing
    }

    /// The load that ran gave no listing: what was kept stays.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log(),
            final(self).loading() is None,
            final(self).served() == old(self).served(),
            final(self).stale() == old(self).stale(),
    )]
    pub(super) fn failed(&mut self) {
        self.loading = None;
        self.notes = Vec::new();
    }

    /// The run created *own*: a later lookup of its marker finds it, once,
    /// rather than create a second. It stays in the listing when the tenant
    /// is listed again and lacks it, until the run deletes it, or the tenant
    /// answers not found for it and a listing begun after that lacks it too.
    #[verus_spec(
        requires
            old(self).wf(),
            own.wf(),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log().push(Event::Wrote(Write::Made(own))),
            final(self).loading() == old(self).loading(),
            final(self).stale() == old(self).stale(),
    )]
    pub(super) fn record(&mut self, own: Arc<Own<T>>) {
        proof_decl! {
            let ghost log = self.log@;
            let ghost write = Write::Made(own);
            let ghost event = Event::Wrote(write);
            let ghost made = self.made@;
            let ghost doubted = self.doubted@;
            let ghost kept = self.served();
        }
        self.unmake(own.id.as_str());
        drop_each(
            &mut self.doubted,
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                ensures r == (own.made.key() == Some(name_of::<T>(one.0@)))))]
            |one: &(String, Moment)| -> bool { own.made.is(one.0.as_str()) },
        );
        drop_each(
            &mut self.waiting,
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                ensures r == (own.made.key() == Some(name_of::<T>(one.0@)))))]
            |one: &(String, Moment)| -> bool { own.made.is(one.0.as_str()) },
        );
        proof_decl! { let ghost others = self.made@; }
        self.made.push(Arc::clone(&own));
        if let Some((begun, listing)) = self.listing.take() {
            let mut listing = owned_value(listing);
            proof! { lemma_listed_without(&listing, own.name()); }
            listing.add(own.id.as_str(), &own.made);
            self.listing = Some((begun, Arc::new(listing)));
        }
        if self.loading.is_some() {
            self.notes.push(Write::Made(own));
        }
        proof! {
            lemma_event(log, event);
            self.log = Ghost(log.push(event));
            lemma_made(log, own, made, others, self.made@);
            assert(self.made_wf());
            assert(self.doubted_wf());
            assert(self.waiting_wf());
            assert(self.notes_wf());
            if kept is Some {
                lemma_wrote(log, write, self.kept@.0, kept->Some_0.0, self.kept@.1, kept->Some_0.1, self.served()->Some_0.1);
            }
            assert(self.kept_wf());
        }
    }

    /// Drops the rules the run created under *id*.
    #[verus_spec(
        requires
            forall|own: Arc<Own<T>>| #[trigger] old(self).made@.contains(own) ==> own.wf(),
        ensures
            *final(self) == (State { made: final(self).made, ..*old(self) }),
            forall|own: Arc<Own<T>>| #[trigger]
                final(self).made@.contains(own) <==> old(self).made@.contains(own) && own.name()
                    != name_of::<T>(id@),
    )]
    fn unmake(&mut self, id: &str) {
        drop_each(
            &mut self.made,
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                ensures r == (own.made.key() == Some(name_of::<T>(id@)))))]
            |own: &Arc<Own<T>>| -> bool { own.made.is(id) },
        );
    }

    /// The run deleted the rule *gone*, or made it again under a new id: no
    /// listing begun before holds it any more, nor is a later one corrected by
    /// it.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log().push(Event::Wrote(Write::Gone(gone))),
            final(self).loading() == old(self).loading(),
            final(self).stale() == old(self).stale(),
    )]
    pub(super) fn forget(&mut self, gone: T::Gone) {
        proof_decl! {
            let ghost log = self.log@;
            let ghost write = Write::<T>::Gone(gone);
            let ghost event = Event::Wrote(write);
            let ghost kept = self.served();
        }
        self.unmake(gone.id());
        if let Some((begun, listing)) = self.listing.take() {
            let mut listing = owned_value(listing);
            proof! { lemma_listed_without(&listing, name_of::<T>(gone.text())); }
            listing.remove(&gone);
            self.listing = Some((begun, Arc::new(listing)));
        }
        if self.loading.is_some() {
            self.notes.push(Write::Gone(gone));
        }
        proof! {
            lemma_event(log, event);
            self.log = Ghost(log.push(event));
            assert(self.made_wf());
            assert(self.doubted_wf());
            assert(self.waiting_wf());
            assert(self.notes_wf());
            if kept is Some {
                lemma_wrote(log, write, self.kept@.0, kept->Some_0.0, self.kept@.1, kept->Some_0.1, self.served()->Some_0.1);
            }
            assert(self.kept_wf());
        }
    }

    /// The tenant answered not found for the rule *id* now. No rule leaves the
    /// listing: the answer alone does not say that it is gone. The caller reads
    /// the tenant again if it must; what that gives is its own, so a refused
    /// listing fails its rule alone, and the kept one serves the others.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log().push(Event::Missing(name_of::<T>(id@), r)),
            final(self).loading() == old(self).loading(),
            final(self).served() == old(self).served(),
            taken(clock.at(), clock.past(), r),
            final(self).stale() == old(self).stale(),
            final(self).contradicts() == old(self).contradicts(),
    )]
    pub(super) fn answered(&mut self, id: &str, clock: &Since<'_>) -> Moment {
        let now = now(clock);
        proof_decl! {
            let ghost log = self.log@;
            let ghost doubted = self.doubted@;
            let ghost event = Event::Missing(name_of::<T>(id@), now);
        }
        self.doubted.push((id.to_owned(), now));
        proof! {
            lemma_event(log, event);
            self.log = Ghost(log.push(event));
            let one = self.doubted@.last();
            assert forall|other: (String, Moment)| #[trigger] self.doubted@.contains(other) <==> doubted.contains(other) || other == one by {
                lemma_pushed(doubted, one, other);
            }
            assert(self.made_wf());
            assert(self.doubted_wf()) by {
                assert forall|name: Seq<char>, moment: Moment| #[trigger] stands(self.log@, name, moment) implies noted::<T>(self.doubted@, name, moment) by {
                    if stands(log, name, moment) {
                        assert(noted::<T>(doubted, name, moment));
                        let old_one = choose|old_one: (String, Moment)| #[trigger] doubted.contains(old_one) && name_of::<T>(old_one.0@) == name && old_one.1 == moment;
                        assert(self.doubted@.contains(old_one));
                    } else {
                        assert(self.doubted@.contains(one));
                    }
                }
            }
            assert(self.notes_wf());
            if self.listing is Some {
                lemma_kept(log, event, self.kept@.0, self.served()->Some_0.0, self.kept@.1, self.served()->Some_0.1);
            }
            assert(self.kept_wf());
        }
        now
    }

    /// The tenant answered not found for the rule *id* now, and no listing
    /// confirms it gone ([`State::answered`]), nor will its caller read one: a
    /// kept listing that holds the rule is not served again, unless it
    /// contradicts such answers.
    ///
    /// The kept listing contradicts such answers when it was begun after one,
    /// for a rule it holds: credentials that reach none of a tenant's rules
    /// must not list it again for each.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            exists|now: Moment| #[trigger] taken(clock.at(), clock.past(), now) && final(self).log()
                == old(self).log().push(Event::Missing(name_of::<T>(id@), now)).push(
                Event::Doubted(name_of::<T>(id@), now),
            ),
            final(self).loading() == old(self).loading(),
            final(self).served() == old(self).served(),
            final(self).stale() ==> old(self).stale() || (old(self).served() matches Some(kept)
                && listed(kept.1, name_of::<T>(id@)) && !old(self).contradicts()
                && forall|name: Seq<char>, moment: Moment| #[trigger] stands(old(self).log(), name, moment) && kept.0.count() > moment.count() ==> !listed(kept.1, name)),
    )]
    #[expect(clippy::collapsible_if, reason = "Verus has no `if let` chains")]
    pub(super) fn doubt(&mut self, id: &str, clock: &Since<'_>) {
        if !self.stale {
            if let Some((begun, listing)) = &self.listing {
                if holds_before(self.doubted.as_slice(), *begun, listing.as_ref()) {
                    self.contradicted = Some(*begun);
                    proof! {
                        let kept = self.served()->Some_0;
                        let one = choose|one: (String, Moment)| #[trigger] self.doubted@.contains(one) && kept.0.count() > one.1.count() && listed(kept.1, name_of::<T>(one.0@));
                        assert(faithful(self.log@, self.kept@.0, kept.0, self.kept@.1, kept.1));
                        lemma_refutes(self.log@, kept.0, name_of::<T>(one.0@), one.1, kept.1);
                    }
                }
            }
        }
        let now = self.answered(id, clock);
        let contradicts = self.contradicting();
        if let Some((_, listing)) = &self.listing {
            if !contradicts && holds(listing.as_ref(), id) {
                self.stale = true;
            }
        }
        proof_decl! {
            let ghost log = self.log@;
            let ghost waiting = self.waiting@;
            let ghost event = Event::Doubted(name_of::<T>(id@), now);
        }
        self.waiting.push((id.to_owned(), now));
        proof! {
            lemma_event(log, event);
            self.log = Ghost(log.push(event));
            let one = self.waiting@.last();
            assert forall|other: (String, Moment)| #[trigger] self.waiting@.contains(other) <==> waiting.contains(other) || other == one by {
                lemma_pushed(waiting, one, other);
            }
            assert(self.made_wf());
            assert(self.doubted_wf());
            assert(self.waiting_wf()) by {
                assert forall|name: Seq<char>, moment: Moment| #[trigger] waits(self.log@, name, moment) implies noted::<T>(self.waiting@, name, moment) by {
                    if waits(log, name, moment) {
                        assert(noted::<T>(waiting, name, moment));
                        let old_one = choose|old_one: (String, Moment)| #[trigger] waiting.contains(old_one) && name_of::<T>(old_one.0@) == name && old_one.1 == moment;
                        assert(self.waiting@.contains(old_one));
                    } else {
                        assert(self.waiting@.contains(one));
                    }
                }
            }
            assert(self.notes_wf());
            if self.listing is Some {
                lemma_kept(log, event, self.kept@.0, self.served()->Some_0.0, self.kept@.1, self.served()->Some_0.1);
            }
            assert(self.kept_wf());
        }
    }

    /// What *listing*, the load *begun*'s, says of the rule *id*, which the
    /// tenant answered not found at the moment *answered*.
    ///
    /// It is gone exactly when the listing lacks it, a listing read before
    /// the answer too: deployment-state ("Adoption") lets a cached listing
    /// that does not hold the id serve. One the listing holds is still there
    /// when the listing was begun after the answer, or after an earlier one
    /// of the run it contradicted; else the tenant is to be listed again, from
    /// the moment of the answer on.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            gave(old(self).log(), begun, *listing),
            old(self).log().contains(Event::Missing(name_of::<T>(id@), answered)),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log(),
            final(self).loading() == old(self).loading(),
            final(self).served() == old(self).served(),
            final(self).stale() == old(self).stale(),
            r is Gone <==> !listed(*listing, name_of::<T>(id@)),
            r is Listed ==> begun.count() > answered.count() || refutes(final(self).log(), begun),
            r matches Verdict::ListAgain(moment) ==> moment == answered && begun.count() <= answered.count(),
            // Not again for a listing that contradicts such answers.
            r is ListAgain && old(self).served() is Some && old(self).served()->Some_0.0 == begun
                ==> !old(self).contradicts(),
            old(self).contradicts() ==> final(self).contradicts(),
            r is Listed && final(self).served() is Some && final(self).served()->Some_0.0 == begun
                ==> final(self).contradicts(),
    )]
    #[expect(clippy::collapsible_if, reason = "Verus has no `if let` chains")]
    pub(super) fn judge(
        &mut self,
        begun: Begun,
        listing: &T,
        id: &str,
        answered: Moment,
    ) -> Verdict {
        if !holds(listing, id) {
            return Verdict::Gone;
        }
        if !begun.after(answered) {
            let contradicts = match self.contradicted {
                Some(contradicted) => contradicted.is(begun),
                None => false,
            };
            return if contradicts {
                Verdict::Listed
            } else {
                Verdict::ListAgain(answered)
            };
        }
        if let Some((kept, _)) = &self.listing {
            if kept.is(begun) {
                self.contradicted = Some(begun);
                proof! {
                    let log = self.log@;
                    let n = choose|n: int| 0 <= n <= log.len() && #[trigger] given(log.take(n), begun, *listing);
                    assert(refuted(log, n, begun, name_of::<T>(id@), answered, *listing));
                }
            }
        }
        Verdict::Listed
    }

    /// The kept listing, whatever is known of it since.
    #[verus_spec(r =>
        requires self.wf(),
        ensures
            r matches Some(listing) ==> self.served() matches Some(kept) && kept.1 == *listing && given(self.log(), kept.0, *listing),
            r is None ==> self.served() is None,
    )]
    pub(super) fn kept(&self) -> Option<Arc<T>> {
        match &self.listing {
            Some((_, listing)) => {
                proof! { assert(faithful(self.log@, self.kept@.0, self.served()->Some_0.0, self.kept@.1, **listing)); }
                Some(Arc::clone(listing))
            }
            None => None,
        }
    }

    /// Whether the kept listing contradicted a not-found answer.
    #[verus_spec(r => ensures r == self.contradicts())]
    fn contradicting(&self) -> bool {
        match (&self.listing, &self.contradicted) {
            (Some((begun, _)), Some(contradicted)) => contradicted.is(*begun),
            _ => false,
        }
    }
}

#[cfg(test)]
impl<T: Listed> State<T> {
    /// How many notes it holds for a load.
    pub(super) fn held(&self) -> usize {
        self.notes.len()
    }
}

/// *listing* with *notes* applied, in order.
#[verus_spec(r =>
    requires
        forall|j: int| 0 <= j < notes@.len() ==> (#[trigger] notes@[j] matches Write::Made(own) ==> own.wf()),
    ensures
        alike(listing, r),
        forall|name: Seq<char>| #[trigger] listed(r, name) == match told(notes@, listing, name) {
            Some(there) => there,
            None => listed(listing, name),
        },
)]
fn corrected<T: Listed>(listing: T, notes: &[Write<T>]) -> T {
    let mut r = listing;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= notes@.len(),
            forall|j: int| 0 <= j < notes@.len() ==> (#[trigger] notes@[j] matches Write::Made(own) ==> own.wf()),
            alike(listing, r),
            forall|name: Seq<char>| #[trigger] listed(r, name) == match told(notes@.take(i as int), listing, name) {
                Some(there) => there,
                None => listed(listing, name),
            },
        decreases notes@.len() - i,
    ))]
    while i < notes.len() {
        proof! {
            assert(notes@.take(i + 1).drop_last() =~= notes@.take(i as int));
            assert(notes@.take(i + 1).last() == notes@[i as int]);
        }
        proof_decl! { let ghost before = r; }
        match &notes[i] {
            Write::Made(own) => {
                proof! { lemma_listed_without(&r, own.name()); assert(own.wf()); }
                r.add(own.id.as_str(), &own.made);
            }
            Write::Gone(gone) => {
                proof! { lemma_listed_without(&r, name_of::<T>(gone.text())); }
                r.remove(gone);
            }
        }
        proof! {
            assert forall|name: Seq<char>| #[trigger] listed(r, name) == match told(notes@.take(i + 1), listing, name) {
                Some(there) => there,
                None => listed(listing, name),
            } by {
                assert(listed(before, name) == match told(notes@.take(i as int), listing, name) {
                    Some(there) => there,
                    None => listed(listing, name),
                });
            }
        }
        i += 1;
    }
    proof! { assert(notes@.take(i as int) =~= notes@); }
    r
}

/// Whether *made* has a rule called *id*.
#[verus_spec(r =>
    requires
        forall|own: Arc<Own<T>>| #[trigger] made@.contains(own) ==> own.wf(),
    ensures
        r == created_in(made@, name_of::<T>(id@)),
)]
fn created<T: Listed>(made: &[Arc<Own<T>>], id: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= made@.len(),
            forall|own: Arc<Own<T>>| #[trigger] made@.contains(own) ==> own.wf(),
            forall|k: int| 0 <= k < i ==> (#[trigger] made@[k]).name() != name_of::<T>(id@),
        decreases made@.len() - i,
    ))]
    while i < made.len() {
        proof! { assert(made@.contains(made@[i as int])); }
        if made[i].made.is(id) {
            return true;
        }
        i += 1;
    }
    false
}

/// Drops the not-found answers *listing*, the load *begun*'s, refutes, and no
/// other: a rule the run created that is listed after its answer is there, so
/// a later listing that lacks it is late again, not proof that it is gone.
#[verus_spec(
    requires
        forall|own: Arc<Own<T>>| #[trigger] made@.contains(own) ==> own.wf(),
    ensures
        forall|one: (String, Moment)| #[trigger] final(doubted)@.contains(one) <==> old(doubted)@.contains(one)
            && !(begun.count() > one.1.count() && listed(*listing, name_of::<T>(one.0@)) && created_in(made@, name_of::<T>(one.0@))),
)]
fn relist<T: Listed>(
    doubted: &mut Vec<(String, Moment)>,
    made: &[Arc<Own<T>>],
    begun: Begun,
    listing: &T,
) {
    drop_each(
        doubted,
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures r == (begun.count() > one.1.count() && listed(*listing, name_of::<T>(one.0@)) && created_in(made@, name_of::<T>(one.0@)))))]
        |one: &(String, Moment)| -> bool {
            begun.after(one.1) && created(made, one.0.as_str()) && holds(listing, one.0.as_str())
        },
    );
}

/// *listing*, the load *begun*'s, with the rules of *made* it lacks. One is
/// left out only when the tenant answered not found for it before the listing
/// was begun, as *doubted* says.
#[verus_spec(r =>
    requires
        forall|own: Arc<Own<T>>| #[trigger] made@.contains(own) ==> own.wf(),
    ensures
        alike(listing, r),
        forall|name: Seq<char>| #[trigger] listed(listing, name) ==> listed(r, name),
        forall|name: Seq<char>| #[trigger] listed(r, name) ==> listed(listing, name) || exists|own: Arc<Own<T>>| #[trigger] made@.contains(own) && own.name() == name && listing.takes(own.made),
        forall|own: Arc<Own<T>>| #[trigger] made@.contains(own) && listing.takes(own.made) ==> listed(r, own.name()) || noted_before::<T>(doubted@, own.name(), begun),
)]
fn owe<T: Listed>(
    listing: T,
    made: &[Arc<Own<T>>],
    doubted: &[(String, Moment)],
    begun: Begun,
) -> T {
    let mut r = listing;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= made@.len(),
            forall|own: Arc<Own<T>>| #[trigger] made@.contains(own) ==> own.wf(),
            alike(listing, r),
            forall|name: Seq<char>| #[trigger] listed(listing, name) ==> listed(r, name),
            forall|name: Seq<char>| #[trigger] listed(r, name) ==> listed(listing, name) || exists|own: Arc<Own<T>>| #[trigger] made@.contains(own) && own.name() == name && listing.takes(own.made),
            forall|k: int| 0 <= k < i && listing.takes((#[trigger] made@[k]).made) ==> listed(r, made@[k].name()) || noted_before::<T>(doubted@, made@[k].name(), begun),
        decreases made@.len() - i,
    ))]
    while i < made.len() {
        let own = &made[i];
        proof! { assert(made@.contains(made@[i as int])); assert(own.wf()); }
        if !holds(&r, own.id.as_str()) && !denies(doubted, own, begun) {
            proof_decl! { let ghost before = r; }
            proof! { lemma_listed_without(&r, own.name()); }
            r.add(own.id.as_str(), &own.made);
            proof! {
                assert forall|name: Seq<char>| #[trigger] listed(r, name) implies listed(before, name)
                    || name == own.name() && listing.takes(own.made) by {}
                assert forall|name: Seq<char>| #[trigger] listed(r, name) implies listed(listing, name)
                    || exists|own: Arc<Own<T>>| #[trigger] made@.contains(own) && own.name() == name && listing.takes(own.made) by {
                    if !listed(before, name) {
                        assert(made@.contains(made@[i as int]));
                    }
                }
                assert forall|name: Seq<char>| listed(before, name) implies #[trigger] listed(r, name) by {}
            }
        }
        i += 1;
    }
    r
}

/// Whether *doubted* has an answer for *own* from before the load *begun*.
#[verus_spec(r => requires own.wf(), ensures r == noted_before::<T>(doubted@, own.name(), begun))]
fn denies<T: Listed>(doubted: &[(String, Moment)], own: &Own<T>, begun: Begun) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= doubted@.len(),
            own.wf(),
            forall|k: int| 0 <= k < i && begun.count() > (#[trigger] doubted@[k]).1.count() ==> name_of::<T>(doubted@[k].0@) != own.name(),
        decreases doubted@.len() - i,
    ))]
    while i < doubted.len() {
        let one = &doubted[i];
        if begun.after(one.1) && own.made.is(one.0.as_str()) {
            proof! { assert(doubted@.contains(doubted@[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether *listing*, the load *begun*'s, holds a rule *doubted* has an answer
/// for from before it began.
#[verus_spec(r => ensures r == exists|one: (String, Moment)| #[trigger] doubted@.contains(one) && begun.count() > one.1.count() && listed(*listing, name_of::<T>(one.0@)))]
fn holds_before<T: Listed>(doubted: &[(String, Moment)], begun: Begun, listing: &T) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= doubted@.len(),
            forall|k: int| 0 <= k < i && begun.count() > (#[trigger] doubted@[k]).1.count() ==> !listed(*listing, name_of::<T>(doubted@[k].0@)),
        decreases doubted@.len() - i,
    ))]
    while i < doubted.len() {
        let one = &doubted[i];
        if begun.after(one.1) && holds(listing, one.0.as_str()) {
            proof! { assert(doubted@.contains(doubted@[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether *listing*, the load *begun*'s, holds a rule *doubted* has an answer
/// for from after it began.
#[verus_spec(r => ensures r == exists|one: (String, Moment)| #[trigger] doubted@.contains(one) && begun.count() <= one.1.count() && listed(*listing, name_of::<T>(one.0@)))]
fn holds_since<T: Listed>(doubted: &[(String, Moment)], begun: Begun, listing: &T) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= doubted@.len(),
            forall|k: int| 0 <= k < i && begun.count() <= (#[trigger] doubted@[k]).1.count() ==> !listed(*listing, name_of::<T>(doubted@[k].0@)),
        decreases doubted@.len() - i,
    ))]
    while i < doubted.len() {
        let one = &doubted[i];
        if !begun.after(one.1) && holds(listing, one.0.as_str()) {
            proof! { assert(doubted@.contains(doubted@[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// *load*'s answer, asked for as the load *begun*: the one place an answer
/// comes from.
///
/// # Errors
///
/// *load*'s.
// unproved(library): it names an answer by its load, a fact no Rust value holds; its contract is
// trusted (docs/internal/proofs.md).
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        load.requires(()),
    ensures
        r matches Ok(answer) ==> loaded(begun, answer) && ran(load, begun),
)]
pub(super) async fn ask<T, E, Loaded>(begun: Begun, load: impl FnOnce() -> Loaded) -> Result<T, E>
where
    Loaded: Future<Output = Result<T, E>>,
{
    let _ = begun;
    load().await
}

/// This moment of *clock*'s run.
#[verus_spec(r =>
    ensures
        taken(clock.at(), clock.past(), r),
)]
pub(super) fn now(clock: &Since<'_>) -> Moment {
    proof_with! { Ghost(clock.past()) }
    clock.lock().run(
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires
                old(loads).wf(),
            ensures
                final(loads).wf(),
                final(loads).log() == old(loads).log().push(Step::Moment),
                r.count() == count(final(loads).log()),
        ))]
        |loads: &mut Loads| -> Moment { loads.now() },
    )
}

/// Drops from *items* those *drop* names, and no other.
#[verus_spec(
    requires
        forall|item: &X| #[trigger] drop.requires((item,)),
    ensures
        forall|item: X| #[trigger]
            final(items)@.contains(item) ==> old(items)@.contains(item) && drop.ensures(
                (&item,),
                false,
            ),
        forall|item: X| #[trigger]
            old(items)@.contains(item) ==> final(items)@.contains(item) || drop.ensures(
                (&item,),
                true,
            ),
)]
fn drop_each<X, F: Fn(&X) -> bool>(items: &mut Vec<X>, drop: F) {
    proof_decl! {
        let ghost all = items@;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            forall|item: &X| #[trigger] drop.requires((item,)),
            forall|k: int| 0 <= k < i ==> drop.ensures((#[trigger] &items@[k],), false),
            forall|item: X| #[trigger] items@.contains(item) ==> all.contains(item),
            forall|item: X| #[trigger]
                all.contains(item) ==> items@.contains(item) || drop.ensures((&item,), true),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        if drop(&items[i]) {
            proof_decl! {
                let ghost before = items@;
            }
            items.remove(i);
            proof! { lemma_removed(before, i as int); }
        } else {
            i += 1;
        }
    }
}

/// A load of *clock*'s run begins now.
#[verus_spec(r =>
    ensures
        begins(clock.at(), clock.past(), r),
)]
fn begin(clock: &Since<'_>) -> Begun {
    proof_with! { Ghost(clock.past()) }
    clock.lock().run(
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires
                old(loads).wf(),
            ensures
                final(loads).wf(),
                final(loads).log() == old(loads).log().push(Step::Load),
                r.count() == count(final(loads).log()),
        ))]
        |loads: &mut Loads| -> Begun { loads.begin() },
    )
}
#[cfg(verus_keep_ghost)]
use super::clock::{Step, count};

// The contract. Ghost only, erased from a normal build.
verus! {

/// One thing that happened to what a run knows of a tenant.
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(T))]
#[cfg(verus_keep_ghost)]
pub(super) ghost enum Event<T: Listed> {
    /// A load of it began.
    Began(Begun),
    /// That load was answered with the rules `.1`; with what the run wrote
    /// while it ran, the rules `.2`.
    Read(Begun, ISet<Seq<char>>, ISet<Seq<char>>),
    /// The run changed the tenant.
    Wrote(Write<T>),
    /// The tenant answered not found for this rule.
    Missing(Seq<char>, Moment),
    /// That answer is for a later caller to look into.
    Doubted(Seq<char>, Moment),
}

/// `begun` is a load that began after `past`.
pub(super) open(super) spec fn begins(clock: &Locked<Loads>, past: Loads, begun: Begun) -> bool {
    exists|now: Loads| #[trigger]
        was(clock, now) && past.grew(now) && now.log().len() > past.log().len()
            && now.log().last() is Load && begun.count() == count(now.log())
}

impl<T: Listed> Own<T> {
    /// Its id is its id.
    pub(super) open(super) spec fn wf(&self) -> bool {
        self.made.key() == Some(self.name())
    }

    pub(super) open(super) spec fn name(&self) -> Seq<char> {
        name_of::<T>(self.id@)
    }
}

/// The rule `name` that the run created last, unless it deleted it since.
pub(super) open(super) spec fn owned<T: Listed>(log: Seq<Event<T>>, name: Seq<char>) -> Option<
    Arc<Own<T>>,
>
    decreases log.len(),
{
    if log.len() == 0 {
        None
    } else {
        match log.last() {
            Event::Wrote(Write::Made(own)) if own.name() == name => Some(own),
            Event::Wrote(Write::Gone(gone)) if name_of::<T>(gone.text()) == name => None,
            _ => owned(log.drop_last(), name),
        }
    }
}

/// Whether the run created the rule `name` on the tenant `listing` lists, and
/// did not delete it since.
pub(super) open(super) spec fn ours<T: Listed>(
    log: Seq<Event<T>>,
    listing: T,
    name: Seq<char>,
) -> bool {
    owned(log, name) matches Some(own) && listing.takes(own.made)
}

/// Whether the run ever created it.
pub(super) open(super) spec fn ever<T: Listed>(log: Seq<Event<T>>, name: Seq<char>) -> bool {
    exists|i: int|
        0 <= i < log.len() && (#[trigger] log[i] matches Event::Wrote(Write::Made(own))
            && own.name() == name)
}

/// Whether the tenant's not-found answer for the rule `name` at `moment` still
/// says something: the run did not create the rule since, and no listing begun
/// after the answer held it.
pub(super) open(super) spec fn stands<T: Listed>(
    log: Seq<Event<T>>,
    name: Seq<char>,
    moment: Moment,
) -> bool
    decreases log.len(),
{
    if log.len() == 0 {
        false
    } else {
        let before = stands(log.drop_last(), name, moment);
        match log.last() {
            Event::Missing(missing, now) => before || missing == name && now == moment,
            Event::Wrote(Write::Made(own)) => before && own.name() != name,
            Event::Read(begun, _, held) => before && !(held.contains(name) && begun.count()
                > moment.count()),
            _ => before,
        }
    }
}

/// Whether an answer left to a later caller at `moment` still says something of
/// the rule `name`, as [`stands`].
pub(super) open(super) spec fn waits<T: Listed>(
    log: Seq<Event<T>>,
    name: Seq<char>,
    moment: Moment,
) -> bool
    decreases log.len(),
{
    if log.len() == 0 {
        false
    } else {
        let before = waits(log.drop_last(), name, moment);
        match log.last() {
            Event::Doubted(missing, now) => before || missing == name && now == moment,
            Event::Wrote(Write::Made(own)) => before && own.name() != name,
            Event::Read(begun, _, held) => before && !(held.contains(name) && begun.count()
                > moment.count()),
            _ => before,
        }
    }
}

/// The tenant answered not found for the rule `name` at `moment`, which was left
/// to a later caller.
pub(super) open(super) spec fn deferred<T: Listed>(
    log: Seq<Event<T>>,
    name: Seq<char>,
    moment: Moment,
) -> bool {
    log.contains(Event::Doubted(name, moment))
}

/// What the run wrote after the event at `from`.
pub(super) open(super) spec fn writes<T: Listed>(log: Seq<Event<T>>, from: int) -> Seq<Write<T>>
    decreases log.len(),
{
    if log.len() == 0 || log.len() <= from + 1 {
        Seq::empty()
    } else {
        match log.last() {
            Event::Wrote(write) => writes(log.drop_last(), from).push(write),
            _ => writes(log.drop_last(), from),
        }
    }
}

/// What the last of `writes` about the rule `name` says: it is there, or not.
pub(super) open(super) spec fn told<T: Listed>(
    writes: Seq<Write<T>>,
    listing: T,
    name: Seq<char>,
) -> Option<bool>
    decreases writes.len(),
{
    if writes.len() == 0 {
        None
    } else {
        match writes.last() {
            Write::Made(own) if own.name() == name && listing.takes(own.made) => Some(true),
            Write::Gone(gone) if name_of::<T>(gone.text()) == name && listing.drops(gone) => Some(
                false,
            ),
            _ => told(writes.drop_last(), listing, name),
        }
    }
}

/// `listing` is what the load `begun`, begun at `at` in the log and answered
/// with the rules `read`, says of the tenant, corrected by what the run did.
pub(super) open(super) spec fn faithful<T: Listed>(
    log: Seq<Event<T>>,
    at: int,
    begun: Begun,
    read: ISet<Seq<char>>,
    listing: T,
) -> bool {
    &&& 0 <= at < log.len()
    &&& log[at] == Event::<T>::Began(begun)
    &&& answered(log, begun, read)
    &&& answers::<T>(begun, read)
    &&& forall|name: Seq<char>| #[trigger]
        listed(listing, name) ==> read.contains(name) || ever(log, name)
    &&& forall|name: Seq<char>|
        #![trigger listed(listing, name)]
        {
            // What the run wrote since the load began is in it.
            &&& told(writes(log, at), listing, name) matches Some(there) ==> listed(listing, name)
                == there
            // Nothing the tenant listed is lost.
            &&& read.contains(name) && told(writes(log, at), listing, name) != Some(false)
                ==> listed(
                listing,
                name,
            )
            // A rule the run created is there, unless the tenant answered not found
            // for it before this load began.
            &&& ours(log, listing, name) && !denied(log, begun, name) ==> listed(listing, name)
        }
}

/// Whether an answer that stands, from before the load `begun`, says that the
/// rule `name` is not found.
pub(super) open(super) spec fn denied<T: Listed>(
    log: Seq<Event<T>>,
    begun: Begun,
    name: Seq<char>,
) -> bool {
    exists|moment: Moment| #[trigger] stands(log, name, moment) && begun.count() > moment.count()
}

/// The tenant answered the load `begun` with the rules `read`.
pub(super) open(super) spec fn answered<T: Listed>(
    log: Seq<Event<T>>,
    begun: Begun,
    read: ISet<Seq<char>>,
) -> bool {
    exists|i: int|
        0 <= i < log.len() && (#[trigger] log[i] matches Event::Read(load, rules, _) && load
            == begun && rules == read)
}

/// `answer` is what a load that ran as `begun` said, and nothing else is: only
/// [`ask`] makes it so.
pub(super) uninterp spec fn loaded<T>(begun: Begun, answer: T) -> bool;

/// `load` is what the load `begun` was asked with.
pub(super) uninterp spec fn ran<F>(load: F, begun: Begun) -> bool;

/// Some answer of the load `begun` has the rules `read`.
pub(super) open(super) spec fn answers<T: Listed>(begun: Begun, read: ISet<Seq<char>>) -> bool {
    exists|answer: T| #[trigger] loaded(begun, answer) && rules_of(answer) == read
}

/// The load `begun` began after all that `past` says.
pub(super) open(super) spec fn since<T: Listed>(
    past: Seq<Event<T>>,
    log: Seq<Event<T>>,
    begun: Begun,
) -> bool {
    exists|i: int| past.len() <= i < log.len() && #[trigger] log[i] == Event::<T>::Began(begun)
}

/// [`faithful`], for some place and answer.
pub(super) open(super) spec fn given<T: Listed>(
    log: Seq<Event<T>>,
    begun: Begun,
    listing: T,
) -> bool {
    exists|at: int, read: ISet<Seq<char>>| #[trigger] faithful(log, at, begun, read, listing)
}

/// Every rule `listing` holds that a caller doubted after the load `begun`:
/// none, unless that listing contradicts such answers.
pub(super) open(super) spec fn settled<T: Listed>(
    log: Seq<Event<T>>,
    begun: Begun,
    listing: T,
) -> bool {
    refutes(log, begun) || forall|name: Seq<char>, moment: Moment| #[trigger]
        waits(log, name, moment) && moment.count() >= begun.count() ==> !listed(listing, name)
}

/// The listing of the load `begun` held a rule the tenant had answered not
/// found for before.
pub(super) open(super) spec fn refutes<T: Listed>(log: Seq<Event<T>>, begun: Begun) -> bool {
    exists|n: int, name: Seq<char>, moment: Moment, listing: T| #[trigger]
        refuted(log, n, begun, name, moment, listing)
}

pub(super) open(super) spec fn refuted<T: Listed>(
    log: Seq<Event<T>>,
    n: int,
    begun: Begun,
    name: Seq<char>,
    moment: Moment,
    listing: T,
) -> bool {
    &&& 0 <= n <= log.len()
    &&& log.contains(Event::Missing(name, moment))
    &&& begun.count() > moment.count()
    &&& given(log.take(n), begun, listing)
    &&& listed(listing, name)
}

impl<T: Listed> State<T> {
    pub(super) closed spec fn log(self) -> Seq<Event<T>> {
        self.log@
    }

    pub(super) closed spec fn loading(self) -> Option<Begun> {
        self.loading
    }

    pub(super) closed spec fn contradicts(self) -> bool {
        self.listing is Some && self.contradicted == Some(self.listing->Some_0.0)
    }

    pub(super) closed spec fn stale(self) -> bool {
        self.stale
    }

    pub(super) closed spec fn served(self) -> Option<(Begun, T)> {
        match self.listing {
            Some((begun, listing)) => Some((begun, *listing)),
            None => None,
        }
    }

    /// `made` is what the run created and did not delete.
    spec fn made_wf(self) -> bool {
        &&& forall|own: Arc<Own<T>>| #[trigger]
            self.made@.contains(own) ==> own.wf() && owned(self.log@, own.name()) == Some(own)
        &&& forall|name: Seq<char>|
            (#[trigger] owned(self.log@, name)) matches Some(own) ==> self.made@.contains(own)
                && own.name() == name
    }

    /// `doubted` are the answers that stand, and maybe some that say nothing
    /// any more of a rule the run did not create.
    spec fn doubted_wf(self) -> bool {
        &&& forall|one: (String, Moment)| #[trigger]
            self.doubted@.contains(one) ==> {
                let name = name_of::<T>(one.0@);
                &&& self.log@.contains(Event::Missing(name, one.1))
                &&& owned(self.log@, name) is Some ==> stands(self.log@, name, one.1)
            }
        &&& forall|name: Seq<char>, moment: Moment| #[trigger]
            stands(self.log@, name, moment) ==> noted::<T>(self.doubted@, name, moment)
    }

    /// `waiting` has the answers left to a later caller that stand.
    spec fn waiting_wf(self) -> bool {
        &&& forall|one: (String, Moment)| #[trigger]
            self.waiting@.contains(one) ==> deferred(self.log@, name_of::<T>(one.0@), one.1)
        &&& forall|name: Seq<char>, moment: Moment| #[trigger]
            waits(self.log@, name, moment) ==> noted::<T>(self.waiting@, name, moment)
    }

    spec fn notes_wf(self) -> bool {
        match self.loading {
            Some(begun) => {
                &&& 0 <= self.from@ < self.log@.len()
                &&& self.log@[self.from@] == Event::<T>::Began(begun)
                &&& self.notes@ == writes(self.log@, self.from@)
                &&& forall|j: int|
                    0 <= j < self.notes@.len() ==> (#[trigger] self.notes@[j] matches Write::Made(
                        own,
                    ) ==> own.wf())
            },
            None => self.notes@.len() == 0,
        }
    }

    spec fn kept_wf(self) -> bool {
        &&& self.listing matches Some((begun, listing)) ==> {
            &&& faithful(self.log@, self.kept@.0, begun, self.kept@.1, *listing)
            &&& self.stale || settled(self.log@, begun, *listing)
        }
        &&& self.contradicted matches Some(begun) ==> refutes(self.log@, begun)
    }
}

/// Whether `doubted` has the answer at `moment` for the rule `name`.
pub(super) open(super) spec fn noted<T: Listed>(
    doubted: Seq<(String, Moment)>,
    name: Seq<char>,
    moment: Moment,
) -> bool {
    exists|one: (String, Moment)| #[trigger]
        doubted.contains(one) && name_of::<T>(one.0@) == name && one.1 == moment
}

/// Whether `made` has a rule called `name`.
pub(super) open(super) spec fn created_in<T: Listed>(
    made: Seq<Arc<Own<T>>>,
    name: Seq<char>,
) -> bool {
    exists|own: Arc<Own<T>>| #[trigger] made.contains(own) && own.name() == name
}

/// The run was given `listing`, the load `begun`'s, at some time.
pub(super) open(super) spec fn gave<T: Listed>(
    log: Seq<Event<T>>,
    begun: Begun,
    listing: T,
) -> bool {
    exists|n: int| 0 <= n <= log.len() && #[trigger] given(log.take(n), begun, listing)
}

impl<T: Listed> History for State<T> {
    closed spec fn wf(self) -> bool {
        self.made_wf() && self.doubted_wf() && self.waiting_wf() && self.notes_wf()
            && self.kept_wf()
    }

    open(super) spec fn grew(self, later: Self) -> bool {
        self.log().is_prefix_of(later.log())
    }

    open(super) spec fn still(self, later: Self) -> bool {
        self.loading() == later.loading()
    }

    proof fn over_time(a: Self, b: Self, c: Self) {
        if a.grew(b) && b.grew(c) {
            assert forall|i: int| 0 <= i < a.log().len() implies a.log()[i] == c.log()[i] by {
                assert(a.log()[i] == b.log()[i]);
            }
        }
    }
}

/// `now` is a moment taken after `past`.
pub(super) open(super) spec fn taken(clock: &Locked<Loads>, past: Loads, moment: Moment) -> bool {
    exists|now: Loads| #[trigger]
        was(clock, now) && past.grew(now) && now.log().len() > past.log().len()
            && now.log().last() is Moment && moment.count() == count(now.log())
}

/// The rules `listing` holds.
pub(super) open(super) spec fn rules_of<T: Listed>(listing: T) -> ISet<Seq<char>> {
    ISet::new(|name: Seq<char>| listed(listing, name))
}

/// The tenant answered not found for the rule `name` at `moment`.
pub(super) open(super) spec fn missing<T: Listed>(
    log: Seq<Event<T>>,
    name: Seq<char>,
    moment: Moment,
) -> bool {
    log.contains(Event::Missing(name, moment))
}

/// Whether `doubted` has an answer for the rule `name` from before `begun`.
pub(super) open(super) spec fn noted_before<T: Listed>(
    doubted: Seq<(String, Moment)>,
    name: Seq<char>,
    begun: Begun,
) -> bool {
    exists|one: (String, Moment)| #[trigger]
        doubted.contains(one) && name_of::<T>(one.0@) == name && begun.count() > one.1.count()
}

/// What `without` leaves of a listing.
proof fn lemma_listed_without<T: Listed>(listing: &T, name: Seq<char>)
    ensures
        forall|key: Option<Seq<char>>| #[trigger]
            without(listing.keys(), name).contains(key) <==> listing.keys().contains(key) && key
                != Some(name),
        forall|other: Seq<char>, key: Option<Seq<char>>| #[trigger]
            without(listing.keys(), name).push(key).contains(Some(other)) <==> listed(
                *listing,
                other,
            ) && other != name || key == Some(other),
{
    lemma_without(listing.keys(), name);
    assert forall|other: Seq<char>, key: Option<Seq<char>>| #[trigger]
        without(listing.keys(), name).push(key).contains(Some(other)) <==> listed(*listing, other)
            && other != name || key == Some(other) by {
        lemma_pushed(without(listing.keys(), name), key, Some(other));
        assert(without(listing.keys(), name).contains(Some(other)) <==> listing.keys().contains(
            Some(other),
        ) && Some(other) != Some(name));
    }
}

/// A listing given now that holds a rule answered not found before it began.
proof fn lemma_refutes<T: Listed>(
    log: Seq<Event<T>>,
    begun: Begun,
    name: Seq<char>,
    moment: Moment,
    listing: T,
)
    requires
        log.contains(Event::Missing(name, moment)),
        begun.count() > moment.count(),
        given(log, begun, listing),
        listed(listing, name),
    ensures
        refutes(log, begun),
{
    assert(log.take(log.len() as int) =~= log);
    assert(refuted(log, log.len() as int, begun, name, moment, listing));
}

/// What the run wrote last of a rule since `at` is what it wrote last of it.
proof fn lemma_told<T: Listed>(log: Seq<Event<T>>, at: int, listing: T)
    requires
        0 <= at,
    ensures
        forall|name: Seq<char>| #[trigger]
            told(writes(log, at), listing, name) == Some(false) ==> !ours(log, listing, name),
        forall|name: Seq<char>| #[trigger]
            told(writes(log, at), listing, name) == Some(true) ==> ever(log, name),
    decreases log.len(),
{
    if log.len() > at + 1 {
        let before = log.drop_last();
        lemma_told(before, at, listing);
        lemma_event(before, log.last());
        assert(before.push(log.last()) =~= log);
        assert forall|name: Seq<char>| #[trigger]
            told(writes(log, at), listing, name) == Some(false) implies !ours(
            log,
            listing,
            name,
        ) by {
            if log.last() matches Event::Wrote(write) {
                assert(writes(log, at).drop_last() =~= writes(before, at));
                assert(told(writes(before, at), listing, name) == told(
                    writes(before, at),
                    listing,
                    name,
                ));
            }
        }
        assert forall|name: Seq<char>| #[trigger]
            told(writes(log, at), listing, name) == Some(true) implies ever(log, name) by {
            if log.last() matches Event::Wrote(write) {
                assert(writes(log, at).drop_last() =~= writes(before, at));
                assert(log[log.len() - 1] == log.last());
                assert(told(writes(before, at), listing, name) == Some(true) ==> ever(
                    before,
                    name,
                ));
            }
        }
    }
}

/// The answers left after a listing are those that stand.
proof fn lemma_relisted<T: Listed>(
    log: Seq<Event<T>>,
    event: Event<T>,
    before: Seq<(String, Moment)>,
    after: Seq<(String, Moment)>,
    made: Seq<Arc<Own<T>>>,
)
    requires
        event matches Event::Read(begun, _, held) && (forall|one: (String, Moment)| #[trigger]
            after.contains(one) <==> before.contains(one) && !(begun.count() > one.1.count()
                && held.contains(name_of::<T>(one.0@)) && created_in(made, name_of::<T>(one.0@)))),
        forall|one: (String, Moment)| #[trigger]
            before.contains(one) ==> log.contains(Event::Missing(name_of::<T>(one.0@), one.1)) && (
            owned(log, name_of::<T>(one.0@)) is Some ==> stands(log, name_of::<T>(one.0@), one.1)),
        forall|name: Seq<char>, moment: Moment| #[trigger]
            stands(log, name, moment) ==> noted::<T>(before, name, moment),
        forall|name: Seq<char>|
            (#[trigger] owned(log, name)) matches Some(own) ==> made.contains(own) && own.name()
                == name,
    ensures
        forall|one: (String, Moment)| #[trigger]
            after.contains(one) ==> log.push(event).contains(
                Event::Missing(name_of::<T>(one.0@), one.1),
            ) && (owned(log.push(event), name_of::<T>(one.0@)) is Some ==> stands(
                log.push(event),
                name_of::<T>(one.0@),
                one.1,
            )),
        forall|name: Seq<char>, moment: Moment| #[trigger]
            stands(log.push(event), name, moment) ==> noted::<T>(after, name, moment),
{
    lemma_event(log, event);
    assert forall|one: (String, Moment)| #[trigger] after.contains(one) implies log.push(
        event,
    ).contains(Event::Missing(name_of::<T>(one.0@), one.1)) && (owned(
        log.push(event),
        name_of::<T>(one.0@),
    ) is Some ==> stands(log.push(event), name_of::<T>(one.0@), one.1)) by {
        assert(before.contains(one));
        let name = name_of::<T>(one.0@);
        assert(owned(log.push(event), name) == owned(log, name));
        if owned(log, name) is Some {
            assert(created_in(made, name)) by {
                assert(made.contains(owned(log, name)->Some_0));
            }
        }
    }
    assert forall|name: Seq<char>, moment: Moment| #[trigger]
        stands(log.push(event), name, moment) implies noted::<T>(after, name, moment) by {
        assert(noted::<T>(before, name, moment));
        let one = choose|one: (String, Moment)| #[trigger]
            before.contains(one) && name_of::<T>(one.0@) == name && one.1 == moment;
        assert(after.contains(one));
    }
}

/// The listing a load ends with is faithful.
proof fn lemma_finished<T: Listed>(
    log: Seq<Event<T>>,
    event: Event<T>,
    at: int,
    begun: Begun,
    read: ISet<Seq<char>>,
    corrected: T,
    listing: T,
    made: Seq<Arc<Own<T>>>,
    doubted: Seq<(String, Moment)>,
)
    requires
        0 <= at < log.len(),
        log[at] == Event::<T>::Began(begun),
        event == Event::<T>::Read(begun, read, rules_of(corrected)),
        answers::<T>(begun, read),
        forall|name: Seq<char>| #[trigger]
            listed(corrected, name) == match told(writes(log, at), corrected, name) {
                Some(there) => there,
                None => read.contains(name),
            },
        alike(corrected, listing),
        forall|name: Seq<char>| #[trigger] listed(corrected, name) ==> listed(listing, name),
        forall|name: Seq<char>| #[trigger]
            listed(listing, name) ==> listed(corrected, name) || exists|own: Arc<Own<T>>|
             #[trigger]
                made.contains(own) && own.name() == name && corrected.takes(own.made),
        forall|own: Arc<Own<T>>| #[trigger]
            made.contains(own) && corrected.takes(own.made) ==> listed(listing, own.name())
                || noted_before::<T>(doubted, own.name(), begun),
        forall|own: Arc<Own<T>>| #[trigger]
            made.contains(own) ==> owned(log, own.name()) == Some(own),
        forall|name: Seq<char>|
            (#[trigger] owned(log, name)) matches Some(own) ==> made.contains(own) && own.name()
                == name,
        forall|one: (String, Moment)| #[trigger]
            doubted.contains(one) ==> (owned(log.push(event), name_of::<T>(one.0@)) is Some
                ==> stands(log.push(event), name_of::<T>(one.0@), one.1)),
    ensures
        faithful(log.push(event), at, begun, read, listing),
{
    let after = log.push(event);
    lemma_event(log, event);
    lemma_told(log, at, corrected);
    lemma_owned(log);
    assert(answered(after, begun, read)) by {
        assert(after[log.len() as int] == event);
    }
    assert(writes(after, at) == writes(log, at));
    assert forall|name: Seq<char>|
        told(writes(after, at), listing, name) == #[trigger] told(
            writes(log, at),
            corrected,
            name,
        ) by {
        lemma_told_alike(writes(log, at), corrected, listing, name);
    }
    assert forall|name: Seq<char>| #[trigger] listed(listing, name) implies read.contains(name)
        || ever(after, name) by {
        let _ = told(writes(log, at), corrected, name);
        if !listed(corrected, name) {
            let own = choose|own: Arc<Own<T>>| #[trigger]
                made.contains(own) && own.name() == name && corrected.takes(own.made);
            assert(owned(log, name) is Some);
            assert(ever(log, name));
        }
    }
    assert forall|name: Seq<char>|
        #![trigger listed(listing, name)]
        {
            &&& told(writes(after, at), listing, name) matches Some(there) ==> listed(listing, name)
                == there
            &&& read.contains(name) && told(writes(after, at), listing, name) != Some(false)
                ==> listed(listing, name)
            &&& ours(after, listing, name) && !denied(after, begun, name) ==> listed(listing, name)
        } by {
        let _ = told(writes(log, at), corrected, name);
        let _ = listed(corrected, name);
        assert(owned(after, name) == owned(log, name));
        if told(writes(log, at), corrected, name) == Some(false) && listed(listing, name) {
            assert(!ours(log, corrected, name));
            let own = choose|own: Arc<Own<T>>| #[trigger]
                made.contains(own) && own.name() == name && corrected.takes(own.made);
            assert(owned(log, own.name()) == Some(own));
        }
        if ours(after, listing, name) && !listed(listing, name) {
            let own = owned(log, name)->Some_0;
            assert(made.contains(own));
            assert(corrected.takes(own.made) == listing.takes(own.made));
            let one = choose|one: (String, Moment)| #[trigger]
                doubted.contains(one) && name_of::<T>(one.0@) == name && begun.count()
                    > one.1.count();
            assert(stands(after, name, one.1));
        }
    }
}

/// `told` reads a listing's place alone.
proof fn lemma_told_alike<T: Listed>(writes: Seq<Write<T>>, a: T, b: T, name: Seq<char>)
    requires
        alike(a, b),
    ensures
        told(writes, a, name) == told(writes, b, name),
    decreases writes.len(),
{
    if writes.len() > 0 {
        lemma_told_alike(writes.drop_last(), a, b, name);
    }
}

/// A rule the run holds as created was created.
proof fn lemma_owned<T: Listed>(log: Seq<Event<T>>)
    ensures
        forall|name: Seq<char>| (#[trigger] owned(log, name)) is Some ==> ever(log, name),
    decreases log.len(),
{
    if log.len() > 0 {
        let before = log.drop_last();
        lemma_owned(before);
        lemma_event(before, log.last());
        assert(before.push(log.last()) =~= log);
        assert forall|name: Seq<char>| (#[trigger] owned(log, name)) is Some implies ever(
            log,
            name,
        ) by {
            assert(log[log.len() - 1] == log.last());
            if owned(before, name) is Some {
                assert(ever(before, name));
            }
        }
    }
}

/// `own` in place of the rules of its name.
proof fn lemma_made<T: Listed>(
    log: Seq<Event<T>>,
    own: Arc<Own<T>>,
    before: Seq<Arc<Own<T>>>,
    others: Seq<Arc<Own<T>>>,
    after: Seq<Arc<Own<T>>>,
)
    requires
        after == others.push(own),
        forall|one: Arc<Own<T>>| #[trigger]
            others.contains(one) <==> before.contains(one) && one.name() != own.name(),
    ensures
        forall|one: Arc<Own<T>>| #[trigger]
            after.contains(one) <==> one == own || before.contains(one) && one.name() != own.name(),
{
    assert forall|one: Arc<Own<T>>| #[trigger]
        after.contains(one) <==> one == own || before.contains(one) && one.name() != own.name() by {
        lemma_pushed(others, own, one);
        assert(others.contains(one) <==> before.contains(one) && one.name() != own.name());
    }
}

/// The kept listing after a change of the run's.
proof fn lemma_wrote<T: Listed>(
    log: Seq<Event<T>>,
    write: Write<T>,
    at: int,
    begun: Begun,
    read: ISet<Seq<char>>,
    before: T,
    after: T,
)
    requires
        faithful(log, at, begun, read, before),
        alike(before, after),
        match write {
            Write::Made(own) => forall|name: Seq<char>| #[trigger]
                listed(after, name) == (listed(before, name) || before.takes(own.made) && name
                    == own.name()),
            Write::Gone(gone) => forall|name: Seq<char>| #[trigger]
                listed(after, name) == (listed(before, name) && !(before.drops(gone) && name
                    == name_of::<T>(gone.text()))),
        },
    ensures
        faithful(log.push(Event::Wrote(write)), at, begun, read, after),
        settled(log, begun, before) ==> settled(log.push(Event::Wrote(write)), begun, after),
{
    let event = Event::Wrote(write);
    let longer = log.push(event);
    lemma_event(log, event);
    assert(writes(longer, at) == writes(log, at).push(write));
    assert(writes(longer, at).drop_last() =~= writes(log, at));
    assert forall|name: Seq<char>|
        told(writes(longer, at), after, name) == #[trigger] told(
            writes(longer, at),
            before,
            name,
        ) by {
        lemma_told_alike(writes(longer, at), before, after, name);
    }
    assert(longer[log.len() as int] == event);
    assert forall|name: Seq<char>| #[trigger] listed(after, name) implies read.contains(name)
        || ever(longer, name) by {
        if listed(before, name) && !read.contains(name) {
            assert(ever(log, name));
        }
    }
    assert forall|name: Seq<char>|
        #![trigger listed(after, name)]
        {
            &&& told(writes(longer, at), after, name) matches Some(there) ==> listed(after, name)
                == there
            &&& read.contains(name) && told(writes(longer, at), after, name) != Some(false)
                ==> listed(after, name)
            &&& ours(longer, after, name) && !denied(longer, begun, name) ==> listed(after, name)
        } by {
        let _ = listed(before, name);
        let _ = told(writes(longer, at), before, name);
        let made = write matches Write::Made(own) && own.name() == name;
        if ours(longer, after, name) && !denied(longer, begun, name) && !made {
            assert(owned(longer, name) == owned(log, name));
            if denied(log, begun, name) {
                let moment = choose|moment: Moment| #[trigger]
                    stands(log, name, moment) && begun.count() > moment.count();
                assert(stands(longer, name, moment));
            }
        }
    }
    if settled(log, begun, before) {
        if refutes(log, begun) {
            assert(refutes(longer, begun));
        } else {
            assert forall|name: Seq<char>, moment: Moment| #[trigger]
                waits(longer, name, moment) && moment.count() >= begun.count() implies !listed(
                after,
                name,
            ) by {
                assert(waits(log, name, moment));
                let _ = listed(before, name);
            }
        }
    }
}

/// One more event: what it changes of what the log says.
proof fn lemma_event<T: Listed>(log: Seq<Event<T>>, event: Event<T>)
    ensures
        log.is_prefix_of(log.push(event)),
        log.push(event).contains(event),
        log.push(event)[log.len() as int] == event,
        forall|i: int| 0 <= i < log.len() ==> #[trigger] log.push(event)[i] == log[i],
        forall|one: Event<T>| #[trigger] log.contains(one) ==> log.push(event).contains(one),
        forall|name: Seq<char>| #[trigger]
            owned(log.push(event), name) == match event {
                Event::Wrote(Write::Made(own)) if own.name() == name => Some(own),
                Event::Wrote(Write::Gone(gone)) if name_of::<T>(gone.text()) == name => None,
                _ => owned(log, name),
            },
        forall|name: Seq<char>, moment: Moment| #[trigger]
            stands(log.push(event), name, moment) == match event {
                Event::Missing(missing, now) => stands(log, name, moment) || missing == name && now
                    == moment,
                Event::Wrote(Write::Made(own)) => stands(log, name, moment) && own.name() != name,
                Event::Read(begun, _, held) => stands(log, name, moment) && !(held.contains(name)
                    && begun.count() > moment.count()),
                _ => stands(log, name, moment),
            },
        forall|name: Seq<char>, moment: Moment| #[trigger]
            waits(log.push(event), name, moment) == match event {
                Event::Doubted(missing, now) => waits(log, name, moment) || missing == name && now
                    == moment,
                Event::Wrote(Write::Made(own)) => waits(log, name, moment) && own.name() != name,
                Event::Read(begun, _, held) => waits(log, name, moment) && !(held.contains(name)
                    && begun.count() > moment.count()),
                _ => waits(log, name, moment),
            },
        forall|at: int|
            0 <= at < log.len() ==> #[trigger] writes(log.push(event), at) == match event {
                Event::Wrote(write) => writes(log, at).push(write),
                _ => writes(log, at),
            },
        writes(log.push(event), log.len() as int) == Seq::<Write<T>>::empty(),
        forall|name: Seq<char>| #[trigger] ever(log, name) ==> ever(log.push(event), name),
        forall|begun: Begun, read: ISet<Seq<char>>| #[trigger]
            answered(log, begun, read) ==> answered(log.push(event), begun, read),
        forall|begun: Begun, listing: T| #[trigger]
            gave(log, begun, listing) ==> gave(log.push(event), begun, listing),
        forall|begun: Begun| #[trigger] refutes(log, begun) ==> refutes(log.push(event), begun),
{
    let after = log.push(event);
    assert(after.drop_last() =~= log);
    assert(after[log.len() as int] == event);
    assert forall|i: int| 0 <= i < log.len() implies #[trigger] after[i] == log[i] by {}
    assert forall|one: Event<T>| #[trigger] log.contains(one) implies after.contains(one) by {
        let i = choose|i: int| 0 <= i < log.len() && log[i] == one;
        assert(after[i] == one);
    }
    assert forall|name: Seq<char>| #[trigger] ever(log, name) implies ever(after, name) by {
        let i = choose|i: int|
            0 <= i < log.len() && (#[trigger] log[i] matches Event::Wrote(Write::Made(own))
                && own.name() == name);
        assert(after[i] == log[i]);
    }
    assert forall|begun: Begun, read: ISet<Seq<char>>| #[trigger]
        answered(log, begun, read) implies answered(after, begun, read) by {
        let i = choose|i: int|
            0 <= i < log.len() && (#[trigger] log[i] matches Event::Read(load, rules, _) && load
                == begun && rules == read);
        assert(after[i] == log[i]);
    }
    assert forall|begun: Begun, listing: T| #[trigger] gave(log, begun, listing) implies gave(
        after,
        begun,
        listing,
    ) by {
        let n = choose|n: int| 0 <= n <= log.len() && #[trigger] given(log.take(n), begun, listing);
        assert(after.take(n) =~= log.take(n));
    }
    assert forall|begun: Begun| #[trigger] refutes(log, begun) implies refutes(after, begun) by {
        let (n, name, moment, listing) = choose|n: int, name: Seq<char>, moment: Moment, listing: T|
         #[trigger]
            refuted(log, n, begun, name, moment, listing);
        assert(after.take(n) =~= log.take(n));
        assert(refuted(after, n, begun, name, moment, listing));
    }
}

/// What the kept listing says is not changed by an event that writes nothing
/// and ends no load.
proof fn lemma_kept<T: Listed>(
    log: Seq<Event<T>>,
    event: Event<T>,
    at: int,
    begun: Begun,
    read: ISet<Seq<char>>,
    listing: T,
)
    requires
        faithful(log, at, begun, read, listing),
        event is Began || event is Missing || event is Doubted,
    ensures
        faithful(log.push(event), at, begun, read, listing),
        !(event is Doubted) && settled(log, begun, listing) ==> settled(
            log.push(event),
            begun,
            listing,
        ),
{
    let after = log.push(event);
    lemma_event(log, event);
    assert(writes(after, at) == writes(log, at));
    assert forall|name: Seq<char>| denied(log, begun, name) implies #[trigger] denied(
        after,
        begun,
        name,
    ) by {
        let moment = choose|moment: Moment| #[trigger]
            stands(log, name, moment) && begun.count() > moment.count();
        assert(stands(after, name, moment));
    }
    assert forall|name: Seq<char>|
        #![trigger listed(listing, name)]
        {
            &&& listed(listing, name) ==> read.contains(name) || ever(after, name)
            &&& told(writes(after, at), listing, name) matches Some(there) ==> listed(listing, name)
                == there
            &&& read.contains(name) && told(writes(after, at), listing, name) != Some(false)
                ==> listed(listing, name)
            &&& ours(after, listing, name) && !denied(after, begun, name) ==> listed(listing, name)
        } by {
        assert(owned(after, name) == owned(log, name));
        if listed(listing, name) && !read.contains(name) {
            assert(ever(log, name));
        }
        if !denied(after, begun, name) {
            assert(!denied(log, begun, name));
        }
    }
    if event is Began && settled(log, begun, listing) {
        if refutes(log, begun) {
            assert(refutes(after, begun));
        } else {
            assert forall|name: Seq<char>, moment: Moment| #[trigger]
                waits(after, name, moment) && moment.count() >= begun.count() implies !listed(
                listing,
                name,
            ) by {
                assert(waits(log, name, moment));
            }
        }
    }
}

/// Taking the item at `i` out leaves every other.
proof fn lemma_removed<X>(items: Seq<X>, i: int)
    requires
        0 <= i < items.len(),
    ensures
        forall|item: X| #[trigger] items.remove(i).contains(item) ==> items.contains(item),
        forall|item: X| #[trigger]
            items.contains(item) ==> items.remove(i).contains(item) || item == items[i],
{
    let left = items.remove(i);
    assert forall|item: X| #[trigger] left.contains(item) implies items.contains(item) by {
        let j = choose|j: int| 0 <= j < left.len() && left[j] == item;
        assert(items[if j < i {
            j
        } else {
            j + 1
        }] == item);
    }
    assert forall|item: X| #[trigger] items.contains(item) implies left.contains(item) || item
        == items[i] by {
        let j = choose|j: int| 0 <= j < items.len() && items[j] == item;
        if j < i {
            assert(left[j] == item);
        } else if j > i {
            assert(left[j - 1] == item);
        }
    }
}

} // verus!
