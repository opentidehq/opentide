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
#[cfg(verus_keep_ghost)]
use super::refusals::{
    all_true, all_worth, asked_ends, asked_times, end_value, lemma_either, read_word, refusal_says,
    some_refused,
};
use super::refused::{Refusal, condition, either, stopped};
use super::search::arrival;
#[cfg(verus_keep_ghost)]
use super::sets::{
    failing_says, finish_is, has_start, lemma_ends_made, lemma_fails_is, lemma_known_words,
    lemma_no_index_words, start_is, starts_with,
};
use super::table::Table;
use super::time::characters;
#[cfg(verus_keep_ghost)]
use super::times::{
    asked_name, end_read, held_args, lemma_dressed_worth, lemma_end_read, lemma_now_worth, texts_of,
};
#[cfg(verus_keep_ghost)]
use super::times::{asked_time, past_digits, reachable, white_refused};
#[cfg(verus_keep_ghost)]
use super::windowed::{
    answers_bound, ends_are, ends_say, fails, has_index, index_bounds, indexed_one, is_bound,
    lemma_condition_tells, lemma_dressed_when, lemma_filter_fails, lemma_indexed_hold,
    lemma_indexed_tells, lemma_indexed_within, lemma_none_when, lemma_one_side, lemma_own_names,
    lemma_tested_from, lemma_window_fails, lemma_window_is, noted, plain_source, source_alike,
    source_in, taken_from, tested_by, window_is,
};
#[cfg(verus_keep_ghost)]
use super::windowed::{
    inside_held, inside_values, lemma_args_held, lemma_not_zero, lemma_replaced, lemma_texts_end,
    lemma_texts_head, lemma_zeros, window_asked,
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
use opentide_semantics::words::{Clock, Edges};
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
pub(super) fn is_known(word: &str) -> bool {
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

/// The terms that are written but for those of the time of indexing, each its word and its value,
/// whether one is a word that is not read, and whether one of the time of indexing has a sign
/// that is not `=`.
#[verus_spec(r =>
    ensures
        inside_held(r.0@) == terms::written_setters(times@, times@.len() as int),
        r.1 == exists|k: int|
            0 <= k < times@.len() && !terms::known_word((#[trigger] times@[k]).word@)
                && !terms::by_index(times@[k].word@),
        r.2 == exists|k: int|
            0 <= k < times@.len() && terms::by_index((#[trigger] times@[k]).word@) && !(
            times@[k].word@ == "_index_earliest"@ || times@[k].word@ == "_index_latest"@),
)]
fn written_by(times: &[When]) -> (Vec<String>, bool, bool) {
    let mut by: Vec<String> = Vec::new();
    let mut unknown = false;
    let mut signed = false;
    let mut i = 0;
    proof! {
        assert(inside_held(by@) =~= Seq::<Held>::empty());
        lemma_no_index_words();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= times@.len(),
            !terms::by_index("earliest"@) && !terms::by_index("latest"@),
            inside_held(by@) == terms::written_setters(times@, i as int),
            unknown == exists|k: int|
                0 <= k < i && !terms::known_word((#[trigger] times@[k]).word@)
                    && !terms::by_index(times@[k].word@),
            signed == exists|k: int|
                0 <= k < i && terms::by_index((#[trigger] times@[k]).word@) && !(
                times@[k].word@ == "_index_earliest"@ || times@[k].word@ == "_index_latest"@),
        decreases times@.len() - i,
    ))]
    while i < times.len() {
        let t = &times[i];
        proof_decl! { let ghost (before, was, had) = (by@, unknown, signed); }
        if arrival(t).is_none() {
            by.push(t.word.clone());
            by.push(t.value.clone());
            if !is_known(&t.word) {
                unknown = true;
            }
        } else if !is_known(&t.word) {
            signed = true;
        }
        proof! {
            if !terms::by_index(t.word@) {
                assert(inside_held(by@) =~= inside_held(before).push(Held::Str(t.word@)).push(
                    Held::Str(t.value@),
                ));
            }
            assert(times@[i as int] == *t);
            if was {
                let k = choose|k: int|
                    0 <= k < i && !terms::known_word((#[trigger] times@[k]).word@)
                        && !terms::by_index(times@[k].word@);
                assert(!terms::known_word(times@[k].word@));
            }
            if had {
                let k = choose|k: int|
                    0 <= k < i && terms::by_index((#[trigger] times@[k]).word@) && !(
                    times@[k].word@ == "_index_earliest"@ || times@[k].word@ == "_index_latest"@);
                assert(terms::by_index(times@[k].word@));
            }
        }
        i += 1;
    }
    (by, unknown, signed)
}

/// Where the terms are that set a window of `_time`, from the first to the last.
#[verus_spec]
fn place_of(times: &[When]) -> Option<At> {
    let mut place: Option<At> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= times@.len(),
        decreases times@.len() - i,
    ))]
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
#[verus_spec(r =>
    ensures
        forall|w: World, sc: Scope, v: Held| #[trigger] worth(w, of, sc, v) ==> worth(w, r, sc, v),
)]
fn placed(of: Term, place: Option<&At>) -> Term {
    match place {
        Some(at) => {
            proof_decl! { let ghost bare = of; }
            let r = of.at(at.span, &at.via);
            proof! {
                assert forall|w: World, sc: Scope, v: Held| #[trigger] worth(w, bare, sc, v) implies worth(
                    w,
                    r,
                    sc,
                    v,
                ) by {
                    lemma_dressed_worth(w, r, bare, sc, v);
                }
            }
            r
        }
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

/// The start of the window that the run reads.
#[verus_spec(r =>
    ensures
        forall|w: World, sc: Scope| #[trigger] worth(w, r, sc, time_or_missing(w.run.start)),
)]
fn run_start() -> Term {
    let r = Term::edge(true);
    proof! {
        assert forall|w: World, sc: Scope| #[trigger] worth(w, r, sc, time_or_missing(w.run.start)) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
                w,
                x,
                sc,
                time_or_missing(w.run.start),
            ) by {
                assert(x == means::Term::Start);
                reveal(gives);
                reveal(opentide_semantics::meaning::term);
            }
        }
    }
    r
}

/// Whether an `earliest` is a start: one of `0` is none.
#[verus_spec(r =>
    ensures
        r == (earliest matches Some(t) && !terms::all_time(t.value@)),
)]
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
                    #![trigger seq![("name"@, name)]]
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
                    end_read(on, "earliest"@, earliest->Some_0.value@),
                ),
    )]
    fn start_of(&mut self, earliest: Option<&When>, tstats: bool) -> Option<Term> {
        proof! { lemma_own_names(); }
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
            latest is Some && tstats && terms::all_time(latest->Some_0.value@) && !(
            earliest matches Some(t) && !terms::all_time(t.value@)) ==> r is Some
                && forall|w: World, sc: Scope|
                #[trigger] worth(w, r->Some_0, sc, Held::Missing),
            latest is Some && !(tstats && terms::all_time(latest->Some_0.value@) && !(
            earliest matches Some(t) && !terms::all_time(t.value@))) ==> r is Some
                && forall|on: On, w: World, sc: Scope|
                #[trigger] asked_time(*old(self), on, w, sc, latest->Some_0.value@) ==> worth(
                    w,
                    r->Some_0,
                    sc,
                    end_read(on, "latest"@, latest->Some_0.value@),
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
        proof! { lemma_own_names(); }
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

    /// The ends where a word that is not read, a term within the condition, or a sign of `tstats`
    /// sets the window: what they and the others leave of these two, only Splunk can say.
    #[verus_spec(r =>
        requires
            inside_held(inside@) == inside_values(*of),
            inside_held(by@) == terms::written_setters(of.times@, of.times@.len() as int),
            terms::window_replaced(*of) || terms::tstats_unmeasured(*of, tstats),
            forall|on: On, w: World|
                #[trigger] asked_times(*self, on, w, of.times@) ==> refusal_says(
                    refusals,
                    w,
                    some_refused(on, of.times@, of.times@.len() as int),
                ),
        ensures
            forall|on: On, w: World|
                #[trigger] window_asked(*self, on, w, *of) && answers_bound(on, *of, tstats)
                    ==> ends_are(w, on, *of, tstats, r.0, r.1),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proof reads whose window it is")
    )]
    fn unsaid_ends(
        &self,
        of: &Search,
        inside: &[String],
        mut by: Vec<String>,
        refusals: Refusal,
        tstats: bool,
    ) -> (Option<Term>, Option<Term>) {
        let times = of.times.as_slice();
        proof_decl! { let ghost written = by@; }
        proof! {
            lemma_replaced(*of);
            assert(times@ == of.times@);
        }
        let place = place_of(times);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= inside@.len(),
                by@ == written + inside@.take(i as int),
            decreases inside@.len() - i,
        ))]
        while i < inside.len() {
            by.push(inside[i].clone());
            proof! {
                assert(inside@.take(i as int + 1) =~= inside@.take(i as int).push(inside@[i as int]));
            }
            i += 1;
        }
        let start = Self::unsaid("earliest", &by);
        let end = Self::unsaid("latest", &by);
        proof_decl! { let ghost (start_is, end_is) = (start, end); }
        let from = placed(start, place.as_ref());
        let to = placed(end, place.as_ref());
        let r = failing(refusals, Some(from), Some(to));
        proof! {
            assert(inside@.take(inside@.len() as int) =~= inside@);
            assert forall|on: On, w: World|
                #[trigger] window_asked(*self, on, w, *of) && answers_bound(on, *of, tstats)
                    implies ends_are(w, on, *of, tstats, r.0, r.1) by {
                lemma_args_held(written, inside@, w.run.now);
                assert(terms::window_replaced(*of) || terms::tstats_unmeasured(*of, tstats));
                assert(terms::window_setters(*of) =~= inside_held(written) + inside_held(inside@));
                let fv = terms::window_from(on, *of, tstats)->0;
                let tv = terms::window_to(on, *of, tstats)->0;
                let said = terms::window_setters(*of).push(Held::Time(w.run.now));
                assert(held_args(texts_of(by@), w.run.now) =~= said);
                assert forall|sc: Scope| #[trigger] worth(w, from, sc, fv) by {
                    assert(worth(w, start_is, sc, fv));
                }
                assert forall|sc: Scope| #[trigger] worth(w, to, sc, tv) by {
                    assert(worth(w, end_is, sc, tv));
                }
                assert(asked_times(*self, on, w, times@));
                let so = some_refused(on, times@, times@.len() as int);
                lemma_fails_is(on, *of, tstats);
                assert(refusal_says(refusals, w, so));
                assert(starts_with(w, Some(from), Some(to), fv));
            }
        }
        r
    }

    /// The ends that the two words of the window set.
    #[verus_spec(r =>
        requires
            !terms::window_replaced(*of),
            !terms::tstats_unmeasured(*of, tstats),
            !(refusals is Always) ==> forall|i: int|
                0 <= i < of.times@.len() && read_word(#[trigger] of.times@[i]) ==> !white_refused(
                    of.times@[i].value@,
                ) && !past_digits(of.times@[i].value@),
            forall|on: On, w: World|
                #[trigger] asked_times(*old(self), on, w, of.times@) ==> refusal_says(
                    refusals,
                    w,
                    some_refused(on, of.times@, of.times@.len() as int),
                ),
        ensures
            final(self).stays(*old(self)),
            forall|on: On, w: World|
                #[trigger] window_asked(*old(self), on, w, *of) && answers_bound(on, *of, tstats)
                    ==> ends_are(w, on, *of, tstats, r.0, r.1),
    )]
    fn said_ends(
        &mut self,
        of: &Search,
        refusals: Refusal,
        tstats: bool,
    ) -> (Option<Term>, Option<Term>) {
        proof_decl! { let ghost mid = *self; }
        let times = of.times.as_slice();
        proof! { assert(times@ == of.times@); }
        let latest = counted(times, "latest", tstats);
        let earliest = counted(times, "earliest", tstats);
        // A run that always fails needs no second reason.
        let disorder = if matches!(refusals, Refusal::Always) {
            Refusal::Never
        } else {
            match earliest {
                Some(from) if starts(earliest) && !(tstats && latest.is_none()) => {
                    proof! { lemma_known_words(); }
                    self.disorder(from, latest)
                }
                _ => Refusal::Never,
            }
        };
        proof_decl! { let ghost then = *self; }
        let from = self.start_of(earliest, tstats);
        proof_decl! { let ghost third = *self; }
        let to = self.finish_of(latest, earliest, tstats);
        let failed = either(refusals, disorder);
        proof_decl! { let ghost fails = failed; }
        let r = failing(failed, from, to);
        proof! {
            mid.lemma_stays_after(then, third);
            mid.lemma_stays_after(third, *self);
            assert forall|on: On, w: World|
                #[trigger] window_asked(mid, on, w, *of) && answers_bound(on, *of, tstats)
                    implies ends_are(w, on, *of, tstats, r.0, r.1) by {
                assert(asked_times(mid, on, w, times@));
                then.lemma_stays_timely(mid, on, w);
                third.lemma_stays_timely(mid, on, w);
                if let Some(t) = earliest {
                    let k = choose|k: int| 0 <= k < times@.len() && times@[k] == *t;
                    assert(reachable(on, times@[k].value@));
                    assert(asked_time(then, on, w, Scope::empty(arbitrary()), t.value@));
                }
                if let Some(t) = latest {
                    let k = choose|k: int| 0 <= k < times@.len() && times@[k] == *t;
                    assert(reachable(on, times@[k].value@));
                }
                assert(start_is(w, on, tstats, earliest, from)) by {
                    assert forall|sc: Scope| has_start(earliest) implies #[trigger] worth(
                        w,
                        from->Some_0,
                        sc,
                        end_read(on, "earliest"@, earliest->Some_0.value@),
                    ) by {
                        assert(asked_time(then, on, w, sc, earliest->Some_0.value@));
                    }
                }
                assert(finish_is(w, on, tstats, earliest, latest, to)) by {
                    assert forall|sc: Scope|
                        latest is Some && !(tstats && terms::all_time(latest->Some_0.value@)
                            && !has_start(earliest)) implies #[trigger] worth(
                        w,
                        to->Some_0,
                        sc,
                        end_read(on, "latest"@, latest->Some_0.value@),
                    ) by {
                        assert(asked_time(third, on, w, sc, latest->Some_0.value@));
                    }
                }
                if !(refusals is Always) && has_start(earliest) && !(tstats && latest is None) {
                    if !(end_value(on, earliest) is List) {
                        assert(asked_ends(mid, on, w, *earliest->Some_0, latest));
                    }
                }
                lemma_ends_made(
                    on,
                    w,
                    *of,
                    tstats,
                    earliest,
                    latest,
                    refusals,
                    disorder,
                    fails,
                    from,
                    to,
                    r,
                );
            }
        }
        r
    }

    /// The two ends of the window that the terms set, as terms: where they set none, `None`. Where
    /// Splunk fails the search for its window, the start stops the run.
    #[verus_spec(r =>
        requires
            inside_held(inside@) == inside_values(*of),
        ensures
            final(self).stays(*old(self)),
            forall|on: On, w: World|
                #[trigger] window_asked(*old(self), on, w, *of) && answers_bound(on, *of, tstats)
                    ==> ends_are(w, on, *of, tstats, r.0, r.1),
    )]
    fn window_ends(
        &mut self,
        of: &Search,
        inside: &[String],
        tstats: bool,
    ) -> (Option<Term>, Option<Term>) {
        proof_decl! { let ghost me = *self; }
        let times = of.times.as_slice();
        let (by, unknown, signed) = written_by(times);
        proof! {
            lemma_replaced(*of);
            assert(times@ == of.times@);
        }
        let replaced = unknown || !inside.is_empty();
        let unmeasured = tstats && signed;
        let refusals = self.refusals(times);
        proof_decl! { let ghost mid = *self; }
        proof! {
            assert forall|on: On, w: World| #[trigger] asked_times(mid, on, w, times@) implies refusal_says(
                refusals,
                w,
                some_refused(on, times@, times@.len() as int),
            ) by {
                me.lemma_stays_timely(mid, on, w);
                assert(asked_times(me, on, w, times@));
            }
        }
        let r = if replaced || unmeasured {
            self.unsaid_ends(of, inside, by, refusals, tstats)
        } else {
            self.said_ends(of, refusals, tstats)
        };
        proof! {
            me.lemma_stays_after(mid, *self);
            assert forall|on: On, w: World|
                #[trigger] window_asked(me, on, w, *of) && answers_bound(on, *of, tstats) implies ends_are(
                w,
                on,
                *of,
                tstats,
                r.0,
                r.1,
            ) by {
                mid.lemma_stays_timely(me, on, w);
                assert(window_asked(mid, on, w, *of));
            }
        }
        r
    }
}

/// The ends of a window that stop the run where Splunk refuses the search: the start stops, and
/// where the terms set no window it is the run's.
#[verus_spec(r =>
    ensures
        failing_says(refused, from, to, r),
)]
fn failing(refused: Refusal, from: Option<Term>, to: Option<Term>) -> (Option<Term>, Option<Term>) {
    let Some(on) = condition(refused) else {
        return (from, to);
    };
    let (start, end) = match (from, to) {
        (None, None) => (run_start(), run_end()),
        (Some(from), None) => (from, run_end()),
        (None, Some(to)) => (no_time(), to),
        (Some(from), Some(to)) => (from, to),
    };
    proof_decl! { let ghost given = start; }
    let start = stopped(on, start);
    proof! {
        assert forall|w: World, v: Held|
            #![trigger refusal_says(refused, w, false), starts_with(w, from, to, v)]
            refusal_says(refused, w, false) && starts_with(w, from, to, v) && is_bound(v) implies all_worth(
            w,
            start,
            v,
        ) by {
            assert(all_true(w, on, false));
            assert(all_worth(w, given, v));
        }
    }
    (Some(start), Some(end))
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
        proof! { lemma_one_side(one.word@); }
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
                me.fits(*table, on, w, at) && asked_time(me, on, w, at, one.value@) && !terms::refused(
                on,
                one.value@,
            ) && is_bound(terms::end_of(on, asked_name(one.word@), one.value@)) implies #[trigger] true_when(w, r, at, indexed_one(on, *one)) by {
                let bv = terms::end_of(on, asked_name(one.word@), one.value@);
                lemma_end_read(on, asked_name(one.word@), one.value@);
                assert(worth(w, given, at, bv));
                let layout = table.layout(Map::empty());
                assert(meaning::is_arrival(layout, "_indextime"@));
                assert(meaning::place_of(layout, "_indextime"@) == "$arrived"@);
                let fv = field(on, "_indextime"@);
                assert(fv == meaning::read(on, "$arrived"@));
                assert(worth(w, reads, at, fv));
                assert(is_time(fv) || fv is Missing);
                lemma_indexed_hold(on, w, *one, fv, bv);
                let so = compared(
                    w.env,
                    w.module.tokenizers,
                    if terms::index_start(one.word@) {
                        means::Op::Ge
                    } else {
                        means::Op::Lt
                    },
                    fv,
                    bv,
                );
                assert(true_when(w, g_found, at, so));
                lemma_none_when(w, g_none, given, at, bv);
                lemma_either(w, bare, g_none, g_found, at, !there(bv), so);
                lemma_dressed_when(w, r, bare, at, indexed_one(on, *one));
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
                    #[trigger] old(self).fits(table, on, w, at) && window_asked(*old(self), on, w, *of)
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
                    #[trigger] me.fits(table, on, w, at) && window_asked(me, on, w, *of) && index_bounds(on, *of)
                        ==> tells(w, p->Filter_condition, at, terms::indexed_within(on, of.times@))
            } by {
                assert(says(said.formal(), p->Filter_condition));
                assert(taken_from(of.times@, indexed@)) by { reveal(taken_from); }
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
                window_asked(*old(self), on, w, *of) && answers_bound(on, *of, tstats)
                    && w.run.edges == Edges::RightOpen && says_plan(r.plan.formal(), p)
                    && says_plan(table.plan.formal(), q) ==> if terms::window_fails(on, *of, tstats) {
                    fails(w, p)
                } else {
                    window_is(w, on, *of, tstats, source_in(p)->Source_window)
                },
            !has_index(*of) ==> forall|p: means::Plan, q: means::Plan|
                #![trigger says_plan(r.plan.formal(), p), says_plan(table.plan.formal(), q)]
                says_plan(r.plan.formal(), p) && says_plan(table.plan.formal(), q) ==> p is Source,
            has_index(*of) ==> forall|p: means::Plan| #[trigger] says_plan(r.plan.formal(), p) ==> {
                &&& p is Filter
                &&& forall|on: On, w: World, at: Scope|
                    #[trigger] old(self).fits(table, on, w, at) && window_asked(*old(self), on, w, *of)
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
                window_asked(me, on, w, *of) && answers_bound(on, *of, tstats) && w.run.edges
                    == Edges::RightOpen && says_plan(r.plan.formal(), p) && says_plan(
                    table.plan.formal(),
                    q,
                ) implies if terms::window_fails(on, *of, tstats) {
                fails(w, p)
            } else {
                window_is(w, on, *of, tstats, source_in(p)->Source_window)
            } by {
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
                assert(ends_are(w, on, *of, tstats, gf, gt));
                if terms::window_fails(on, *of, tstats) {
                    lemma_window_fails(w, on, *of, tstats, s, gf, gt);
                    if has_index(*of) {
                        lemma_filter_fails(w, p);
                    }
                } else {
                    lemma_window_is(w, on, *of, tstats, s->Source_window, gf, gt);
                }
            }
            // The terms of the time of indexing.
            assert forall|p: means::Plan| #[trigger] says_plan(r.plan.formal(), p) && has_index(*of)
                implies {
                &&& p is Filter
                &&& forall|on: On, w: World, at: Scope|
                    #[trigger] me.fits(table, on, w, at) && window_asked(me, on, w, *of) && index_bounds(
                        on,
                        *of,
                    ) ==> tells(w, p->Filter_condition, at, terms::indexed_within(on, of.times@))
            } by {
                assert forall|on: On, w: World, at: Scope|
                    #[trigger] me.fits(table, on, w, at) && window_asked(me, on, w, *of) && index_bounds(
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
