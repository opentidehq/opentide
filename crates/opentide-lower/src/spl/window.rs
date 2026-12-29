//! The window that the terms of a search set: from when to when its events are read, and what
//! `_index_earliest` and `_index_latest` hold beside it.

use super::Lowering;
use super::plain::{Search, When};
use super::search::arrival;
use super::table::Table;
use super::time::characters;
use crate::form::{Constant, Op, Predicate, Reach, Term};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::{self, counting};
#[cfg(verus_keep_ghost)]
use super::times::{asked_time, reachable};
#[cfg(verus_keep_ghost)]
use super::windowed::{
    by_held, inside_held, inside_values, lemma_args_held, lemma_from_is, lemma_not_zero,
    lemma_replaced, lemma_to_is,
    lemma_texts_end, lemma_texts_head, lemma_zeros, window_asked,
};
#[cfg(verus_keep_ghost)]
use super::meaning::On;
#[cfg(verus_keep_ghost)]
use super::times::lemma_now_worth;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Held;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::texts;
use vstd::prelude::*;

use super::expression::is;

/// Whether a text is `0`, `00` and so on, which "indicates that time is not used".
#[verus_spec(r =>
    ensures
        r == terms::all_time(of@),
)]
fn all_time(of: &str) -> bool {
    let all = characters(of);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> of@[k] == '0',
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] != '0' {
            proof! { lemma_not_zero(of@, i as int); }
            return false;
        }
        i += 1;
    }
    if all.is_empty() {
        return false;
    }
    proof! { lemma_zeros(of@); }
    true
}

/// Whether a word of the window is one that is read.
#[verus_spec(r =>
    ensures
        r == terms::known_word(word@),
)]
fn is_known(word: &str) -> bool {
    word == "earliest" || word == "latest" || word == "_index_earliest" || word == "_index_latest"
}

/// Whether a text is greater than another, by code point.
#[verus_spec(r =>
    ensures
        r == (texts(a@, b@) is After),
)]
fn after(a: &str, b: &str) -> bool {
    let x = characters(a);
    let y = characters(b);
    let mut i = 0;
    proof! {
        assert(a@.skip(0) =~= a@);
        assert(b@.skip(0) =~= b@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            x@ == a@,
            y@ == b@,
            i <= x@.len(),
            i <= y@.len(),
            texts(a@, b@) == texts(a@.skip(i as int), b@.skip(i as int)),
        decreases x@.len() - i,
    ))]
    while i < x.len() && i < y.len() {
        proof! { lemma_texts_head(a@.skip(i as int), b@.skip(i as int)); }
        if x[i] != y[i] {
            return (x[i] as u32) > (y[i] as u32);
        }
        proof! {
            assert(a@.skip(i as int).skip(1) =~= a@.skip(i as int + 1));
            assert(b@.skip(i as int).skip(1) =~= b@.skip(i as int + 1));
        }
        i += 1;
    }
    proof! { lemma_texts_end(a@.skip(i as int), b@.skip(i as int)); }
    x.len() > y.len()
}

/// The term of a word that counts: in `search` the value that is greatest as a text, in
/// `tstats` the last one (measured).
#[verus_spec(r =>
    ensures
        match r {
            Some(t) => t.word@ == word@ && counting(times@, word@, last, times@.len() as int)
                == Some(t.value@) && exists|k: int| 0 <= k < times@.len() && times@[k] == *t,
            None => counting(times@, word@, last, times@.len() as int) is None,
        },
)]
fn counted<'t>(times: &'t [When], word: &str, last: bool) -> Option<&'t When> {
    let mut best: Option<&When> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= times@.len(),
            match best {
                Some(t) => t.word@ == word@ && counting(times@, word@, last, i as int)
                    == Some(t.value@) && exists|k: int| 0 <= k < i && times@[k] == *t,
                None => counting(times@, word@, last, i as int) is None,
            },
        decreases times@.len() - i,
    ))]
    while i < times.len() {
        let here = &times[i];
        if here.word.as_str() == word {
            let keeps = match best {
                Some(other) => !last && after(&other.value, &here.value),
                None => false,
            };
            if !keeps {
                best = Some(here);
            }
        }
        i += 1;
    }
    best
}

/// No bound: the start of time, or no end.
#[verus_spec(r =>
    ensures
        forall|w: World, sc: Scope| #[trigger] worth(w, r, sc, Held::Missing),
)]
fn no_time() -> Term {
    let r = Term::constant(Constant::Missing);
    proof! {
        assert forall|w: World, sc: Scope| #[trigger] worth(w, r, sc, Held::Missing) by {
            lemma_constant_worth(w, Constant::Missing, r, sc);
        }
    }
    r
}

/// The time the run starts at.
#[verus_spec(r =>
    ensures
        forall|w: World, sc: Scope| #[trigger] worth(w, r, sc, Held::Time(w.run.now)),
)]
fn run_now() -> Term {
    let r = Term::now();
    proof! {
        assert forall|w: World, sc: Scope| #[trigger] worth(w, r, sc, Held::Time(w.run.now)) by {
            lemma_now_worth(w, r, sc);
        }
    }
    r
}

/// The terms that are written but for those of the time of indexing, and whether one is a word
/// that is not read.
#[verus_spec(r =>
    ensures
        by_held(r.0@) == terms::written_setters(times@, times@.len() as int),
        r.1 == exists|k: int| 0 <= k < times@.len() && !terms::known_word((#[trigger] times@[k]).word@),
)]
fn written_by(times: &[When]) -> (Vec<&When>, bool) {
    let mut by: Vec<&When> = Vec::new();
    let mut unknown = false;
    let mut i = 0;
    proof! { assert(by_held(by@) =~= Seq::<Held>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= times@.len(),
            by_held(by@) == terms::written_setters(times@, i as int),
            unknown ==> exists|k: int|
                0 <= k < i && !terms::known_word((#[trigger] times@[k]).word@),
            !unknown ==> forall|k: int|
                0 <= k < i ==> terms::known_word((#[trigger] times@[k]).word@),
        decreases times@.len() - i,
    ))]
    while i < times.len() {
        let t = &times[i];
        proof_decl! { let ghost before = by@; }
        if arrival(t).is_none() {
            by.push(t);
        }
        if !is_known(&t.word) {
            unknown = true;
        }
        proof! {
            assert(by_held(by@) =~= (if terms::by_index(t.word@) {
                by_held(before)
            } else {
                by_held(before).push(Held::Str(t.value@))
            }));
        }
        i += 1;
    }
    (by, unknown)
}

#[verus_verify]
impl Lowering<'_> {
    /// The start that a written `earliest` sets, where nothing else does.
    #[verus_spec(r =>
        requires
            earliest is Some ==> earliest->Some_0.word@ == "earliest"@,
        ensures
            final(self).stays(*old(self)),
            earliest is None ==> r is None,
            earliest is Some && terms::all_time(earliest->Some_0.value@) ==> if tstats {
                r is None
            } else {
                r is Some && forall|w: World, sc: Scope|
                    #[trigger] worth(w, r->Some_0, sc, Held::Missing)
            },
            earliest is Some && !terms::all_time(earliest->Some_0.value@) ==> r is Some
                && forall|on: On, w: World, sc: Scope|
                #[trigger] asked_time(*old(self), on, w, sc, earliest->Some_0.value@) ==> worth(
                    w,
                    r->Some_0,
                    sc,
                    terms::end_of(on, "earliest"@, earliest->Some_0.value@),
                ),
    )]
    fn start_of(&mut self, earliest: Option<&When>, tstats: bool) -> Option<Term> {
        match earliest {
            None => None,
            Some(t) => if all_time(&t.value) {
                if tstats {
                    None
                } else {
                    Some(no_time())
                }
            } else {
                Some(self.end(t))
            },
        }
    }

    /// The end that a written `latest` sets, or where there is none, a written `earliest`.
    #[verus_spec(r =>
        requires
            latest is Some ==> latest->Some_0.word@ == "latest"@,
            earliest is Some ==> earliest->Some_0.word@ == "earliest"@,
        ensures
            final(self).stays(*old(self)),
            latest is Some && tstats && terms::all_time(latest->Some_0.value@) ==> r is Some
                && forall|w: World, sc: Scope|
                #[trigger] worth(w, r->Some_0, sc, Held::Missing),
            latest is Some && !(tstats && terms::all_time(latest->Some_0.value@)) ==> r is Some
                && forall|on: On, w: World, sc: Scope|
                #[trigger] asked_time(*old(self), on, w, sc, latest->Some_0.value@) ==> worth(
                    w,
                    r->Some_0,
                    sc,
                    terms::end_of(on, "latest"@, latest->Some_0.value@),
                ),
            latest is None && earliest is None ==> r is None,
            latest is None && earliest is Some && terms::all_time(earliest->Some_0.value@)
                ==> r is None,
            latest is None && earliest is Some && !terms::all_time(earliest->Some_0.value@)
                && tstats ==> r is Some && forall|w: World, sc: Scope|
                #[trigger] worth(w, r->Some_0, sc, Held::Missing),
            latest is None && earliest is Some && !terms::all_time(earliest->Some_0.value@)
                && !tstats ==> r is Some && forall|w: World, sc: Scope|
                #[trigger] worth(w, r->Some_0, sc, Held::Time(w.run.now)),
    )]
    fn finish_of(
        &mut self,
        latest: Option<&When>,
        earliest: Option<&When>,
        tstats: bool,
    ) -> Option<Term> {
        match latest {
            Some(t) => if tstats && all_time(&t.value) {
                Some(no_time())
            } else {
                Some(self.end(t))
            },
            None => match earliest {
                Some(t) => if all_time(&t.value) {
                    None
                } else if tstats {
                    Some(no_time())
                } else {
                    Some(run_now())
                },
                None => None,
            },
        }
    }

    /// The two ends of the window that the terms set, as terms: where they set none, `None`.
    #[verus_spec(r =>
        requires
            inside_held(inside@) == inside_values(*of),
        ensures
            final(self).stays(*old(self)),
            forall|on: On, w: World| #[trigger] window_asked(*old(self), on, w, *of) ==> {
                &&& (r.0 is Some) == (terms::window_from(on, *of, tstats) is Some)
                &&& forall|sc: Scope|
                    r.0 is Some ==> #[trigger] worth(
                        w,
                        r.0->Some_0,
                        sc,
                        terms::window_from(on, *of, tstats)->0,
                    )
                &&& (r.1 is Some) == (terms::window_to(on, *of, tstats) is Some)
                &&& forall|sc: Scope|
                    r.1 is Some ==> #[trigger] worth(
                        w,
                        r.1->Some_0,
                        sc,
                        terms::window_to(on, *of, tstats)->0,
                    )
            },
    )]
    fn window_ends(
        &mut self,
        of: &Search,
        inside: &[String],
        tstats: bool,
    ) -> (Option<Term>, Option<Term>) {
        proof_decl! { let ghost me = *self; }
        let times = of.times.as_slice();
        let (by, unknown) = written_by(times);
        proof! {
            lemma_replaced(*of);
            assert(times@ == of.times@);
        }
        let latest = counted(times, "latest", tstats);
        let earliest = counted(times, "earliest", tstats);
        let replaced = unknown || !inside.is_empty();
        let unmeasured = tstats && match (earliest, latest) {
            (Some(_), Some(t)) => all_time(&t.value),
            _ => false,
        };
        if replaced || unmeasured {
            // What the others set, and those within the condition, and what they leave of these
            // two, only Splunk can say.
            let from = Self::unsaid("earliest", &by, inside);
            let to = Self::unsaid("latest", &by, inside);
            proof! {
                assert forall|on: On, w: World| #[trigger] window_asked(me, on, w, *of) implies {
                    &&& (Some(from) is Some) == (terms::window_from(on, *of, tstats) is Some)
                    &&& forall|sc: Scope|
                        #[trigger] worth(
                            w,
                            from,
                            sc,
                            terms::window_from(on, *of, tstats)->0,
                        )
                    &&& (Some(to) is Some) == (terms::window_to(on, *of, tstats) is Some)
                    &&& forall|sc: Scope|
                        #[trigger] worth(w, to, sc, terms::window_to(on, *of, tstats)->0)
                } by {
                    lemma_args_held(by@, inside@, w.run.now);
                    assert(terms::window_replaced(*of) || terms::tstats_unmeasured(*of, tstats));
                    assert(terms::window_setters(*of) =~= by_held(by@) + inside_held(inside@));
                }
            }
            (Some(from), Some(to))
        } else {
            let from = self.start_of(earliest, tstats);
            proof_decl! { let ghost mid = *self; }
            let to = self.finish_of(latest, earliest, tstats);
            proof! {
                me.lemma_stays_after(mid, *self);
                assert forall|on: On, w: World| #[trigger] window_asked(me, on, w, *of) implies {
                    &&& (from is Some) == (terms::window_from(on, *of, tstats) is Some)
                    &&& forall|sc: Scope|
                        from is Some ==> #[trigger] worth(
                            w,
                            from->Some_0,
                            sc,
                            terms::window_from(on, *of, tstats)->0,
                        )
                    &&& (to is Some) == (terms::window_to(on, *of, tstats) is Some)
                    &&& forall|sc: Scope|
                        to is Some ==> #[trigger] worth(
                            w,
                            to->Some_0,
                            sc,
                            terms::window_to(on, *of, tstats)->0,
                        )
                } by {
                    lemma_from_is(on, *of, tstats);
                    lemma_to_is(on, *of, tstats);
                    // The times are read where the run started, whatever came between.
                    mid.lemma_stays_timely(me, on, w);
                    assert(times@ == of.times@);
                    assert(on.now == w.run.now);
                    if earliest is Some {
                        let t = earliest->Some_0;
                        let k = choose|k: int| 0 <= k < times@.len() && times@[k] == *t;
                        assert(reachable(on, times@[k].value@));
                    }
                    if latest is Some {
                        let t = latest->Some_0;
                        let k = choose|k: int| 0 <= k < times@.len() && times@[k] == *t;
                        assert(reachable(on, times@[k].value@));
                    }
                    assert forall|sc: Scope| from is Some implies worth(
                        w,
                        from->Some_0,
                        sc,
                        terms::window_from(on, *of, tstats)->0,
                    ) by {
                        let v = earliest->Some_0.value@;
                        if !terms::all_time(v) {
                            assert(asked_time(me, on, w, sc, v));
                        }
                    }
                    assert forall|sc: Scope| to is Some implies worth(
                        w,
                        to->Some_0,
                        sc,
                        terms::window_to(on, *of, tstats)->0,
                    ) by {
                        if latest is Some {
                            let v = latest->Some_0.value@;
                            if !(tstats && terms::all_time(v)) {
                                assert(asked_time(mid, on, w, sc, v));
                            }
                        }
                    }
                }
            }
            (from, to)
        }
    }
}

impl Lowering<'_> {
    /// The events in the window that `earliest=` and `latest=` set, for `search` or `tstats`, once
    /// the other terms are read.
    // unproved(pending #5244)
    pub(super) fn window(&mut self, table: Table, of: &Search, tstats: bool) -> Table {
        let inside: Vec<String> = std::mem::take(&mut self.timed)
            .into_iter()
            .map(|(text, _)| text)
            .collect();
        let indexed: Vec<&When> = of.times.iter().filter(|t| arrival(t).is_some()).collect();
        let (from, to) = self.window_ends(of, &inside, tstats);
        let table = match (from, to) {
            (None, None) => table,
            // The run's end still holds where a start alone is written.
            (Some(from), None) => {
                table.with(|plan| plan.window_of(Reach::Between(from, Term::edge(false))))
            }
            (from, Some(to)) => {
                let from = from.unwrap_or_else(|| Term::constant(Constant::Missing));
                table.with(|plan| plan.window_of(Reach::Between(from, to)))
            }
        };
        // Those of the time an event was indexed hold beside it, each of them (measured).
        let mut all = Vec::new();
        for one in indexed {
            let op = if arrival(one) == Some(true) {
                Op::Ge
            } else {
                Op::Lt
            };
            let bound = self.end(one);
            let test = Predicate::some_of(vec![
                Predicate::not(Predicate::present(bound.again())),
                is(table.read("_indextime"), op, bound),
            ]);
            all.push(test.at(one.at.span, &one.at.via));
        }
        if all.is_empty() {
            return table;
        }
        table.with(|plan| plan.filter(Predicate::all(all)))
    }
}
