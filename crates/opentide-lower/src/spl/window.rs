//! The window that the terms of a search set: from when to when its events are read, and what
//! `_index_earliest` and `_index_latest` hold beside it.

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::held::laid_out;
#[cfg(verus_keep_ghost)]
use super::meaning::On;
#[cfg(verus_keep_ghost)]
use super::meaning::is_time;
#[cfg(verus_keep_ghost)]
use super::meaning::terms::{self, counting};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, field};
use super::plain::{At, Search, When};
use super::refused::{Refusal, condition, either, stopped};
use super::search::arrival;
use super::table::Table;
use super::time::characters;
#[cfg(verus_keep_ghost)]
use super::times::lemma_now_worth;
#[cfg(verus_keep_ghost)]
use super::times::{asked_time, reachable};
#[cfg(verus_keep_ghost)]
use super::windowed::{
    by_held, inside_held, inside_values, lemma_args_held, lemma_from_is, lemma_not_zero,
    lemma_replaced, lemma_texts_end, lemma_texts_head, lemma_to_is, lemma_zeros, window_asked,
};
#[cfg(verus_keep_ghost)]
use super::windowed::{
    ends_say, has_index, index_bounds, indexed_one, is_bound, lemma_condition_tells,
    lemma_indexed_hold, lemma_indexed_tells, lemma_indexed_within, lemma_tested_from,
    lemma_window_is, noted, plain_source, source_alike, source_in, tested_by, window_is,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term};
use crate::index::beside;
#[cfg(verus_keep_ghost)]
use crate::indexed::compared;
#[cfg(verus_keep_ghost)]
use crate::made::lemma_dressed;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_source_plain};
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, says};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::gives;
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_all_tells, lemma_any_tells, lemma_not_present_tells, tells, there, true_when,
};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::last_in;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::time_or_missing;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Held;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Clock;
use vstd::prelude::*;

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
        r == (texts(first@, second@) is After),
)]
fn after(first: &str, second: &str) -> bool {
    let left = characters(first);
    let right = characters(second);
    let mut i = 0;
    proof! {
        assert(first@.skip(0) =~= first@);
        assert(second@.skip(0) =~= second@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            left@ == first@,
            right@ == second@,
            i <= left@.len(),
            i <= right@.len(),
            texts(first@, second@) == texts(first@.skip(i as int), second@.skip(i as int)),
        decreases left@.len() - i,
    ))]
    while i < left.len() && i < right.len() {
        proof! { lemma_texts_head(first@.skip(i as int), second@.skip(i as int)); }
        if left[i] != right[i] {
            return (left[i] as u32) > (right[i] as u32);
        }
        proof! {
            assert(first@.skip(i as int).skip(1) =~= first@.skip(i as int + 1));
            assert(second@.skip(i as int).skip(1) =~= second@.skip(i as int + 1));
        }
        i += 1;
    }
    proof! { lemma_texts_end(first@.skip(i as int), second@.skip(i as int)); }
    left.len() > right.len()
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
fn written_by(times: &[When]) -> (Vec<String>, bool, bool) {
    let mut by: Vec<String> = Vec::new();
    let mut unknown = false;
    let mut signed = false;
    let mut i = 0;
    while i < times.len() {
        let t = &times[i];
        if arrival(t).is_none() {
            by.push(t.word.clone());
            by.push(t.value.clone());
            if !is_known(&t.word) {
                unknown = true;
            }
        } else if !is_known(&t.word) {
            signed = true;
        }
        i += 1;
    }
    (by, unknown, signed)
}

/// Where the terms are that set a window of `_time`, from the first to the last.
fn place_of(times: &[When]) -> Option<At> {
    let mut place: Option<At> = None;
    let mut i = 0;
    while i < times.len() {
        let t = &times[i];
        if arrival(t).is_none() {
            place = match place {
                None => Some(t.at.clone()),
                Some(mut so) => {
                    if t.at.span.end > so.span.end {
                        so.span.end = t.at.span.end;
                    }
                    Some(so)
                }
            };
        }
        i += 1;
    }
    place
}

/// A term where the terms of the window are, so that a nested search is kept.
fn placed(of: Term, place: Option<&At>) -> Term {
    match place {
        Some(at) => of.at(at.span, &at.via),
        None => of,
    }
}

/// The end of the window that the run reads.
#[verus_spec(r =>
    ensures
        forall|w: World, sc: Scope| #[trigger] worth(w, r, sc, time_or_missing(w.run.end)),
)]
fn run_end() -> Term {
    let r = Term::edge(false);
    proof! {
        assert forall|w: World, sc: Scope| #[trigger] worth(w, r, sc, time_or_missing(w.run.end)) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
                w,
                x,
                sc,
                time_or_missing(w.run.end),
            ) by {
                assert(x == means::Term::End);
                reveal(gives);
                reveal(opentide_semantics::meaning::term);
            }
        }
    }
    r
}

/// Whether an `earliest` is a start: one of `0` is none.
fn starts(earliest: Option<&When>) -> bool {
    match earliest {
        Some(t) => !all_time(&t.value),
        None => false,
    }
}

/// The table read through the window that the ends set; where they set none, the run's.
#[verus_spec(r =>
    requires
        plain_source(table.plan.formal()),
    ensures
        r.columns == table.columns && r.closed == table.closed && r.clock == table.clock
            && r.arrival == table.arrival && r.order == table.order,
        forall|p: means::Plan, q: means::Plan|
            #![trigger says_plan(r.plan.formal(), p), says_plan(table.plan.formal(), q)]
            says_plan(r.plan.formal(), p) && says_plan(table.plan.formal(), q) ==> {
                &&& source_alike(p, q)
                &&& ends_say(p->Source_window, from, to)
            },
)]
fn reach_of(table: Table, from: Option<Term>, to: Option<Term>) -> Table {
    proof_decl! { let ghost (gf, gt) = (from, to); }
    match (from, to) {
        (None, None) => {
            proof! {
                let name = choose|name: formal::Json|
                    is_node(table.plan.formal(), "source"@, seq![("name"@, name)]);
                assert forall|p: means::Plan, q: means::Plan|
                    #![trigger says_plan(table.plan.formal(), p), says_plan(table.plan.formal(), q)]
                    says_plan(table.plan.formal(), p) && says_plan(table.plan.formal(), q) implies {
                    &&& source_alike(p, q)
                    &&& ends_say(p->Source_window, gf, gt)
                } by {
                    lemma_source_plain(table.plan.formal(), name, p);
                    lemma_source_plain(table.plan.formal(), name, q);
                }
            }
            table
        }
        (Some(from), None) => {
            let end = run_end();
            proof_decl! { let ghost (f, e) = (from, end); }
            let r = table.reached(from, end);
            proof! {
                assert forall|p: means::Plan, q: means::Plan|
                    #![trigger says_plan(r.plan.formal(), p), says_plan(table.plan.formal(), q)]
                    says_plan(r.plan.formal(), p) && says_plan(table.plan.formal(), q) implies {
                    &&& source_alike(p, q)
                    &&& ends_say(p->Source_window, gf, gt)
                } by {
                    assert(source_alike(p, q));
                    assert(p is Source);
                    if let means::Reach::Between(x, y) = p->Source_window {
                        assert(says_term(e.formal(), y));
                        assert(says_term(f.formal(), x));
                        assert forall|w: World, sc: Scope|
                            #[trigger] gives(w, y, sc, time_or_missing(w.run.end)) by {
                            assert(worth(w, e, sc, time_or_missing(w.run.end)));
                        }
                    }
                }
            }
            r
        }
        (None, Some(to)) => {
            let start = no_time();
            proof_decl! { let ghost (s, t) = (start, to); }
            let r = table.reached(start, to);
            proof! {
                assert forall|p: means::Plan, q: means::Plan|
                    #![trigger says_plan(r.plan.formal(), p), says_plan(table.plan.formal(), q)]
                    says_plan(r.plan.formal(), p) && says_plan(table.plan.formal(), q) implies {
                    &&& source_alike(p, q)
                    &&& ends_say(p->Source_window, gf, gt)
                } by {
                    assert(source_alike(p, q));
                    assert(p is Source);
                    if let means::Reach::Between(x, y) = p->Source_window {
                        assert(says_term(s.formal(), x));
                        assert(says_term(t.formal(), y));
                        assert forall|w: World, sc: Scope|
                            #[trigger] gives(w, x, sc, Held::Missing) by {
                            assert(worth(w, s, sc, Held::Missing));
                        }
                    }
                }
            }
            r
        }
        (Some(from), Some(to)) => {
            proof_decl! { let ghost (f, t) = (from, to); }
            let r = table.reached(from, to);
            proof! {
                assert forall|p: means::Plan, q: means::Plan|
                    #![trigger says_plan(r.plan.formal(), p), says_plan(table.plan.formal(), q)]
                    says_plan(r.plan.formal(), p) && says_plan(table.plan.formal(), q) implies {
                    &&& source_alike(p, q)
                    &&& ends_say(p->Source_window, gf, gt)
                } by {
                    assert(source_alike(p, q));
                    assert(p is Source);
                    if let means::Reach::Between(x, y) = p->Source_window {
                        assert(says_term(f.formal(), x));
                        assert(says_term(t.formal(), y));
                    }
                }
            }
            r
        }
    }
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
            Some(t) => {
                if all_time(&t.value) {
                    if tstats { None } else { Some(no_time()) }
                } else {
                    Some(self.end(t))
                }
            }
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
            Some(t) => {
                if tstats && all_time(&t.value) && !starts(earliest) {
                    Some(no_time())
                } else {
                    Some(self.end(t))
                }
            }
            None => match earliest {
                Some(t) => {
                    if all_time(&t.value) {
                        None
                    } else if tstats {
                        Some(no_time())
                    } else {
                        Some(run_now())
                    }
                }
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
    #[expect(
        clippy::too_many_lines,
        reason = "most of it is the proof of each branch"
    )]
    fn window_ends(
        &mut self,
        of: &Search,
        inside: &[String],
        tstats: bool,
    ) -> (Option<Term>, Option<Term>) {
        proof_decl! { let ghost me = *self; }
        let times = of.times.as_slice();
        let (mut by, unknown, signed) = written_by(times);
        proof! {
            lemma_replaced(*of);
            assert(times@ == of.times@);
        }
        let latest = counted(times, "latest", tstats);
        let earliest = counted(times, "earliest", tstats);
        let replaced = unknown || !inside.is_empty();
        let unmeasured = tstats && signed;
        let refusals = self.refusals(times);
        if replaced || unmeasured {
            // What the others set, and those within the condition, and what they leave of these
            // two, only Splunk can say.
            let place = place_of(times);
            let mut i = 0;
            while i < inside.len() {
                by.push(inside[i].clone());
                i += 1;
            }
            let from = placed(Self::unsaid("earliest", &by), place.as_ref());
            let to = placed(Self::unsaid("latest", &by), place.as_ref());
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
            failing(refusals, Some(from), Some(to))
        } else {
            let disorder = match earliest {
                Some(from) if starts(earliest) && !(tstats && latest.is_none()) => {
                    self.disorder(from, latest)
                }
                _ => Refusal::Never,
            };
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
            failing(either(refusals, disorder), from, to)
        }
    }
}

/// The ends of a window that stop the run where Splunk refuses the search: the start stops, and
/// where the terms set no window it is the run's.
fn failing(refused: Refusal, from: Option<Term>, to: Option<Term>) -> (Option<Term>, Option<Term>) {
    let Some(on) = condition(refused) else {
        return (from, to);
    };
    let (from, to) = match (from, to) {
        (None, None) => (Term::edge(true), run_end()),
        (Some(from), None) => (from, run_end()),
        (None, Some(to)) => (no_time(), to),
        (Some(from), Some(to)) => (from, to),
    };
    (Some(stopped(on, from)), Some(to))
}

/// The terms of the time of indexing among the terms of a search.
#[verus_spec(r =>
    ensures
        forall|k: int|
            0 <= k < r@.len() ==> terms::by_index((#[trigger] r@[k]).word@)
                && exists|pos: int| 0 <= pos < times@.len() && times@[pos] == *r@[k],
        forall|pos: int|
            0 <= pos < times@.len() && terms::by_index((#[trigger] times@[pos]).word@)
                ==> exists|k: int| 0 <= k < r@.len() && *r@[k] == times@[pos],
)]
fn collect_indexed(times: &[When]) -> Vec<&When> {
    let mut indexed: Vec<&When> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= times@.len(),
            forall|k: int|
                0 <= k < indexed@.len() ==> terms::by_index((#[trigger] indexed@[k]).word@)
                    && exists|pos: int| 0 <= pos < i && times@[pos] == *indexed@[k],
            forall|pos: int|
                0 <= pos < i && terms::by_index((#[trigger] times@[pos]).word@) ==> exists|
                    k: int,
                | 0 <= k < indexed@.len() && *indexed@[k] == times@[pos],
        decreases times@.len() - i,
    ))]
    while i < times.len() {
        proof_decl! { let ghost before = indexed@; }
        if arrival(&times[i]).is_some() {
            indexed.push(&times[i]);
        }
        proof! {
            if terms::by_index(times@[i as int].word@) {
                assert(indexed@.last() == &times@[i as int]);
                assert(*indexed@[indexed@.len() - 1] == times@[i as int]);
            } else {
                assert(indexed@ == before);
            }
            assert forall|pos: int|
                0 <= pos < i + 1 && terms::by_index((#[trigger] times@[pos]).word@) implies exists|
                k: int,
            | 0 <= k < indexed@.len() && *indexed@[k] == times@[pos] by {
                if pos < i {
                    let k = choose|k: int| 0 <= k < before.len() && *before[k] == times@[pos];
                    assert(indexed@[k] == before[k]);
                }
            }
        }
        i += 1;
    }
    proof! {
        assert(i == times@.len());
        assert forall|k: int| 0 <= k < indexed@.len() implies terms::by_index(
            (#[trigger] indexed@[k]).word@,
        ) && exists|pos: int| 0 <= pos < times@.len() && times@[pos] == *indexed@[k] by {
            let pos = choose|pos: int| 0 <= pos < i && times@[pos] == *indexed@[k];
            assert(times@[pos] == *indexed@[k]);
        }
        assert forall|pos: int|
            0 <= pos < times@.len() && terms::by_index((#[trigger] times@[pos]).word@) implies exists|
            k: int,
        | 0 <= k < indexed@.len() && *indexed@[k] == times@[pos] by {
            let k = choose|k: int| 0 <= k < indexed@.len() && *indexed@[k] == times@[pos];
            assert(*indexed@[k] == times@[pos]);
        }
    }
    indexed
}

#[verus_verify]
impl Lowering<'_> {
    /// A predicate for each term of the time of indexing, in the order of the terms.
    #[verus_spec(r =>
        requires
            table.arrival && !table.closed && !table.columns.known().contains_key("_indextime"@),
            old(self).elements() == Map::<Text, Text>::empty(),
            forall|k: int| 0 <= k < indexed@.len() ==> terms::by_index((#[trigger] indexed@[k]).word@),
        ensures
            final(self).stays(*old(self)),
            r@.len() == indexed@.len(),
            forall|k: int|
                0 <= k < r@.len() ==> tested_by(*old(self), *table, #[trigger] r@[k], *indexed@[k]),
    )]
    fn indexed_tests(&mut self, indexed: &[&When], table: &Table) -> Vec<Predicate> {
        proof_decl! { let ghost me = *self; }
        let mut tests: Vec<Predicate> = Vec::new();
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= indexed@.len(),
                tests@.len() == j,
                self.stays(me),
                self.elements() == Map::<Text, Text>::empty(),
                table.arrival && !table.closed && !table.columns.known().contains_key("_indextime"@),
                forall|k: int|
                    0 <= k < indexed@.len() ==> terms::by_index((#[trigger] indexed@[k]).word@),
                forall|k: int|
                    0 <= k < j ==> tested_by(me, *table, #[trigger] tests@[k], *indexed@[k]),
            decreases indexed@.len() - j,
        ))]
        while j < indexed.len() {
            proof_decl! { let ghost mid = *self; }
            proof! { mid.lemma_stays_fits(me); }
            let test = self.indexed_test(indexed[j], table);
            proof! {
                me.lemma_stays_after(mid, *self);
                lemma_tested_from(me, mid, *table, test, *indexed@[j as int]);
            }
            tests.push(test);
            j += 1;
        }
        tests
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// What a term of the time of indexing keeps of the events: those that arrived at or after a
    /// start, or before an end (measured), and all where there is no bound.
    #[verus_spec(r =>
        requires
            terms::by_index(one.word@),
            table.arrival && !table.closed && !table.columns.known().contains_key("_indextime"@),
            old(self).elements() == Map::<Text, Text>::empty(),
        ensures
            final(self).stays(*old(self)),
            tested_by(*old(self), *table, r, *one),
    )]
    fn indexed_test(&mut self, one: &When, table: &Table) -> Predicate {
        proof_decl! { let ghost me = *self; }
        let op = match arrival(one) {
            Some(true) => Op::Ge,
            _ => Op::Lt,
        };
        let bound = self.end(one);
        let read = table.read("_indextime");
        proof_decl! { let ghost (given, reads) = (bound, read); }
        let none = Predicate::not(Predicate::present(bound.again()));
        let found = beside(&read, op, bound);
        proof_decl! { let ghost (g_none, g_found) = (none, found); }
        let test = Predicate::some_of(vec![none, found]);
        proof_decl! { let ghost bare = test; }
        let r = test.at(one.at.span, &one.at.via);
        proof! {
            reveal_strlit("_indextime");
            reveal_strlit("_time");
            assert forall|on: On, w: World, at: Scope|
                me.fits(*table, on, w, at) && asked_time(me, on, w, at, one.value@) && is_bound(
                terms::end_of(on, one.word@, one.value@),
            ) implies #[trigger] true_when(w, r, at, indexed_one(on, *one)) by {
                let bv = terms::end_of(on, one.word@, one.value@);
                assert(worth(w, given, at, bv));
                let layout = table.layout(Map::empty());
                assert(meaning::is_arrival(layout, "_indextime"@));
                assert(meaning::place_of(layout, "_indextime"@) == "$arrived"@);
                let fv = field(on, "_indextime"@);
                assert(fv == meaning::read(on, "$arrived"@));
                assert(worth(w, reads, at, fv));
                assert(is_time(fv) || fv is Missing);
                lemma_indexed_hold(on, w, *one, fv, bv);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                    w,
                    p,
                    at,
                    indexed_one(on, *one),
                ) by {
                    lemma_dressed(r.formal(), bare.formal(), p);
                    if let means::Predicate::Any(ps) = p {
                        assert(ps.len() == 2);
                        assert(says(g_none.formal(), ps[0]));
                        assert(says(g_found.formal(), ps[1]));
                        if let means::Predicate::Not(q) = ps[0] {
                            if let means::Predicate::Present(x, empty) = *q {
                                assert(says_term(given.formal(), x));
                                assert(gives(w, x, at, bv));
                                lemma_not_present_tells(w, x, at, bv);
                            }
                        }
                        assert(true_when(w, g_found, at, compared(
                            w.env,
                            w.module.tokenizers,
                            if one.word@ == "_index_earliest"@ {
                                means::Op::Ge
                            } else {
                                means::Op::Lt
                            },
                            fv,
                            bv,
                        )));
                        lemma_any_tells(
                            w,
                            ps,
                            at,
                            seq![
                                !there(bv),
                                compared(
                                    w.env,
                                    w.module.tokenizers,
                                    if one.word@ == "_index_earliest"@ {
                                        means::Op::Ge
                                    } else {
                                        means::Op::Lt
                                    },
                                    fv,
                                    bv,
                                ),
                            ],
                        );
                    }
                }
            }
        }
        r
    }

    /// The events that arrived as each term of the time of indexing says, beside the window.
    #[verus_spec(r =>
        requires
            table.arrival && !table.closed && !table.columns.known().contains_key("_indextime"@),
            old(self).elements() == Map::<Text, Text>::empty(),
        ensures
            final(self).stays(*old(self)),
            r.columns == table.columns && r.closed == table.closed && r.clock == table.clock
                && r.arrival == table.arrival && r.order == table.order,
            (forall|k: int|
                0 <= k < of.times@.len() ==> !terms::by_index((#[trigger] of.times@[k]).word@))
                ==> r.plan.formal() == table.plan.formal(),
            has_index(*of) ==> forall|p: means::Plan| #[trigger] says_plan(r.plan.formal(), p) ==> {
                &&& p is Filter
                &&& says_plan(table.plan.formal(), *p->Filter_input)
                &&& forall|on: On, w: World, at: Scope|
                    old(self).fits(table, on, w, at) && window_asked(*old(self), on, w, *of)
                        && index_bounds(on, *of) ==> tells(
                        w,
                        p->Filter_condition,
                        at,
                        terms::indexed_within(on, of.times@),
                    )
            },
    )]
    fn indexed_by(&mut self, table: Table, of: &Search) -> Table {
        proof_decl! { let ghost me = *self; }
        let times = of.times.as_slice();
        let indexed = collect_indexed(times);
        if indexed.is_empty() {
            proof! { assert(me.stays(me)); }
            return table;
        }
        let tests = self.indexed_tests(&indexed, &table);
        proof_decl! { let ghost kept = tests@; }
        let all = Predicate::all(tests);
        proof_decl! { let ghost said = all; }
        let r = table.filtered(all);
        proof! {
            assert(times@ == of.times@);
            let pos0 = choose|pos: int| 0 <= pos < times@.len() && times@[pos] == *indexed@[0];
            assert(terms::by_index(of.times@[pos0].word@));
            assert forall|p: means::Plan| #[trigger] says_plan(r.plan.formal(), p) implies {
                &&& p is Filter
                &&& says_plan(table.plan.formal(), *p->Filter_input)
                &&& forall|on: On, w: World, at: Scope|
                    me.fits(table, on, w, at) && window_asked(me, on, w, *of) && index_bounds(on, *of)
                        ==> tells(w, p->Filter_condition, at, terms::indexed_within(on, of.times@))
            } by {
                assert(says(said.formal(), p->Filter_condition));
                lemma_condition_tells(me, table, *of, indexed@, kept, said, p->Filter_condition);
            }
        }
        r
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// The events in the window that `earliest=` and `latest=` set, for `search` or `tstats`, once
    /// the other terms are read: those of the source that are in the window, and arrived as the
    /// terms of the time of indexing say.
    #[verus_spec(r =>
        requires
            plain_source(table.plan.formal()),
            table.arrival && !table.closed && !table.columns.known().contains_key("_indextime"@),
            old(self).elements() == Map::<Text, Text>::empty(),
            noted(old(self).timed@) == inside_values(*of),
        ensures
            final(self).stays(*old(self)),
            final(self).timed@.len() == 0,
            r.columns == table.columns && r.closed == table.closed && r.clock == table.clock
                && r.arrival == table.arrival && r.order == table.order,
            forall|p: means::Plan, q: means::Plan|
                #![trigger says_plan(r.plan.formal(), p), says_plan(table.plan.formal(), q)]
                says_plan(r.plan.formal(), p) && says_plan(table.plan.formal(), q)
                    ==> source_alike(source_in(p), q),
            forall|on: On, w: World, p: means::Plan, q: means::Plan|
                #![trigger says_plan(r.plan.formal(), p), says_plan(table.plan.formal(), q), window_asked(*old(self), on, w, *of)]
                window_asked(*old(self), on, w, *of) && !last_in(w.run.edges)
                    && says_plan(r.plan.formal(), p) && says_plan(table.plan.formal(), q)
                    ==> window_is(w, on, *of, tstats, source_in(p)->Source_window),
            has_index(*of) ==> forall|p: means::Plan| #[trigger] says_plan(r.plan.formal(), p) ==> {
                &&& p is Filter
                &&& forall|on: On, w: World, at: Scope|
                    old(self).fits(table, on, w, at) && window_asked(*old(self), on, w, *of)
                        && index_bounds(on, *of) ==> tells(
                        w,
                        p->Filter_condition,
                        at,
                        terms::indexed_within(on, of.times@),
                    )
            },
    )]
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    pub(super) fn window(&mut self, table: Table, of: &Search, tstats: bool) -> Table {
        proof_decl! { let ghost me = *self; }
        let mut inside: Vec<String> = Vec::new();
        let mut i = 0;
        proof! { assert(inside_held(inside@) =~= Seq::<Held>::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.timed@.len(),
                *self == me,
                inside_held(inside@) == noted(self.timed@.take(i as int)),
            decreases self.timed@.len() - i,
        ))]
        while i < self.timed.len() {
            proof_decl! { let ghost before = inside@; }
            inside.push(self.timed[i].0.clone());
            proof! {
                assert(self.timed@.take(i as int + 1) =~= self.timed@.take(i as int).push(self.timed@[i as int]));
                assert(inside_held(inside@) =~= inside_held(before).push(Held::Str(self.timed@[i as int].0@)));
            }
            i += 1;
        }
        proof! {
            assert(self.timed@.take(self.timed@.len() as int) =~= self.timed@);
        }
        let (from, to) = self.window_ends(of, &inside, tstats);
        proof_decl! { let ghost (gf, gt) = (from, to); }
        proof_decl! { let ghost mid = *self; }
        let reached = reach_of(table, from, to);
        proof! {
            mid.lemma_stays_fits(me);
            assert(mid.elements() == Map::<Text, Text>::empty());
        }
        let r = self.indexed_by(reached, of);
        proof_decl! { let ghost last = *self; }
        self.timed.clear();
        proof! {
            self.lemma_stays_noted(last);
            me.lemma_stays_after(mid, last);
            me.lemma_stays_after(last, *self);
            assert(!has_index(*of) <==> forall|k: int|
                0 <= k < of.times@.len() ==> !terms::by_index((#[trigger] of.times@[k]).word@));
            // The source that the plan reads is that of the table.
            assert forall|p: means::Plan, q: means::Plan|
                #![trigger says_plan(r.plan.formal(), p), says_plan(table.plan.formal(), q)]
                says_plan(r.plan.formal(), p) && says_plan(table.plan.formal(), q) implies source_alike(
                source_in(p),
                q,
            ) by {
                if has_index(*of) {
                    assert(p is Filter);
                    assert(says_plan(reached.plan.formal(), *p->Filter_input));
                } else {
                    assert(r.plan.formal() == reached.plan.formal());
                }
            }
            // The ends of its window.
            assert forall|on: On, w: World, p: means::Plan, q: means::Plan|
                #![trigger says_plan(r.plan.formal(), p), says_plan(table.plan.formal(), q), window_asked(me, on, w, *of)]
                window_asked(me, on, w, *of) && !last_in(w.run.edges) && says_plan(
                    r.plan.formal(),
                    p,
                ) && says_plan(table.plan.formal(), q) implies window_is(
                w,
                on,
                *of,
                tstats,
                source_in(p)->Source_window,
            ) by {
                let s = source_in(p);
                if has_index(*of) {
                    assert(p is Filter);
                    assert(says_plan(reached.plan.formal(), *p->Filter_input));
                } else {
                    assert(r.plan.formal() == reached.plan.formal());
                }
                assert(source_alike(s, q));
                assert(says_plan(reached.plan.formal(), s));
                assert(ends_say(s->Source_window, gf, gt));
                assert((gf is Some) == (terms::window_from(on, *of, tstats) is Some));
                assert((gt is Some) == (terms::window_to(on, *of, tstats) is Some));
                lemma_window_is(w, on, *of, tstats, s->Source_window, gf, gt);
            }
            // The terms of the time of indexing.
            assert forall|p: means::Plan| #[trigger] says_plan(r.plan.formal(), p) && has_index(*of)
                implies {
                &&& p is Filter
                &&& forall|on: On, w: World, at: Scope|
                    me.fits(table, on, w, at) && window_asked(me, on, w, *of) && index_bounds(
                        on,
                        *of,
                    ) ==> tells(w, p->Filter_condition, at, terms::indexed_within(on, of.times@))
            } by {
                assert forall|on: On, w: World, at: Scope|
                    me.fits(table, on, w, at) && window_asked(me, on, w, *of) && index_bounds(
                        on,
                        *of,
                    ) implies tells(
                    w,
                    p->Filter_condition,
                    at,
                    terms::indexed_within(on, of.times@),
                ) by {
                    mid.lemma_stays_timely(me, on, w);
                    assert(mid.fits(reached, on, w, at));
                    assert(window_asked(mid, on, w, *of));
                }
            }
        }
        r
    }
}
