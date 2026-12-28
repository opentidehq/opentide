//! The events that a rule no longer reads, once an alert is raised for their
//! key: `consumes` (specs/mir.md, "The alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::lemma_each_stops;
#[cfg(verus_keep_ghost)]
use crate::held::all_held;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{self as formal, History, alert_key, event_key, found_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Event as Means, Fate, Run, Stop, Tuple, behind, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::event_row;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::some_terms;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Key;

#[cfg(verus_keep_ghost)]
use crate::alike::key_if;
use crate::alike::key_of;
#[cfg(verus_keep_ghost)]
use crate::by_order::to_place;
#[cfg(verus_keep_ghost)]
use crate::entered::lemma_ids;
#[cfg(verus_keep_ghost)]
use crate::family::agrees;
use crate::fresh::all_behind;
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::{Lacks, ends, lacking};
use crate::keyed::same_keys;
use crate::module::Term;
use crate::past::{Known, Past};
#[cfg(verus_keep_ghost)]
use crate::past::{is_now, known_is, rows_in};
#[cfg(verus_keep_ghost)]
use crate::readers::reads_for;
use crate::readers::{Reader, any_reads};
use crate::scope::Here;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
#[cfg(verus_keep_ghost)]
use crate::source::seen_of;
use crate::source::{Seen, line};
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::values_of;
#[cfg(verus_keep_ghost)]
use crate::view::{module_of, terms_of};
use crate::work::{compare_each, look_among};

verus! {

/// Whether a module reads an event.
pub open(crate) spec fn is_seen(m: means::Module) -> spec_fn(Means) -> bool {
    |v: Means| formal::is_read(m, v.source)
}

/// What the event with this number among those read gives.
pub open(crate) spec fn nth_key(f: World, per: Seq<means::Term>) -> spec_fn(int) -> Fate<Seq<Key>> {
    |k: int| event_key(f, per, f.run.events.filter(is_seen(f.module))[k])
}

/// The first `n + 1` events that pass are the first `n` and the next.
proof fn lemma_passing(all: Seq<Means>, is: spec_fn(Means) -> bool, i: int)
    requires
        0 <= i < all.len(),
    ensures
        all.take(i + 1).filter(is) == if is(all[i]) {
            all.take(i).filter(is).push(all[i])
        } else {
            all.take(i).filter(is)
        },
        is(all[i]) ==> all.take(i).filter(is).len() < all.filter(is).len() && all.filter(
            is,
        )[all.take(i).filter(is).len() as int] == all[i],
{
    let next = all.take(i + 1);
    assert(next.drop_last() =~= all.take(i));
    assert(next.last() == all[i]);
    assert(next + all.skip(i + 1) =~= all);
    Seq::filter_distributes_over_add(next, all.skip(i + 1), is);
    reveal(Seq::filter);
}

/// Where all before one go on or drop the row and it fails the run, all of them
/// stop there.
pub(crate) proof fn lemma_first_stop<T>(n: nat, f: spec_fn(int) -> Fate<T>, k: nat)
    requires
        k < n,
        each(k, f) is Ok || each(k, f)->Err_0 is Row,
        f(k as int) is Err,
        !(f(k as int)->Err_0 is Row),
    ensures
        each(n, f) is Err,
        each(n, f)->Err_0 == f(k as int)->Err_0,
{
    assert(each(k + 1, f) is Err && each(k + 1, f)->Err_0 == f(k as int)->Err_0);
    lemma_each_stops(n, f, k + 1);
}

/// Whether these are the keys of the first events, `None` for one that is not
/// read.
pub open(crate) spec fn keys_for(
    keys: Seq<Option<Vec<Value>>>,
    f: World,
    per: Seq<means::Term>,
) -> bool {
    forall|i: int|
        0 <= i < keys.len() ==> match #[trigger] keys[i] {
            Some(k) => formal::is_read(f.module, f.run.events[i].source) && event_key(
                f,
                per,
                f.run.events[i],
            ) == Ok::<Seq<Key>, Stop>(opentide_semantics::keys::as_keys(values_of(k))),
            None => !formal::is_read(f.module, f.run.events[i].source),
        }
}

} // verus!

/// What an event gives for the terms of `consumes`.
#[verus_spec(r =>
    requires
        all_held(*w, some_terms(terms_of(*per))),
    ensures
        forall|f: World| #[trigger] suits(*w, f) ==> agrees(
            *w, to_place(r), event_key(f, terms_of(*per), v.means())),
)]
fn key_for(w: &Here<'_>, per: &Vec<Term>, v: &Seen<'_>) -> Result<Vec<Value>, Ended> {
    let rows = vec![line(v)];
    let r = key_of(w, per, &rows);
    proof! {
        let table = lines_of(rows@);
        assert(table[0] == line_of(rows@[0]));
        assert forall|f: World| #[trigger] suits(*w, f) implies agrees(
            *w, to_place(r), event_key(f, terms_of(*per), v.means())) by {
            let own = seq![Tuple { row: event_row(v.means()), behind: Set::empty() }];
            assert(formal::first_row(own) == formal::first_row(table));
            assert(alert_key(f, terms_of(*per), own) == alert_key(f, terms_of(*per), table));
        }
    }
    r
}

/// What each event read gives for the terms of `consumes`.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, some_terms(terms_of(*per))),
        reads_for(*w.module, readers@),
    ensures
        forall|f: World| #[trigger] suits(*w, f) ==> ({
            let all = each(
                f.run.events.filter(is_seen(f.module)).len(), nth_key(f, terms_of(*per)));
            match r {
                Ok(r) => all is Ok && keys_for(r@, f, terms_of(*per)),
                Err(Ended::Lacks(what)) => lacking(*w.env, what),
                Err(why) => all is Err && ends(*w.env, why, all->Err_0),
            }
        }),
        r matches Ok(r) ==> r@.len() == w.events@.len(),
)]
fn event_keys(
    w: &Here<'_>,
    per: &Vec<Term>,
    readers: &Vec<Reader>,
) -> Result<Vec<Option<Vec<Value>>>, Ended> {
    let mut out: Vec<Option<Vec<Value>>> = Vec::with_capacity(w.events.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = seen_of(w.events@);
        let ghost is = is_seen(module_of(*w.module));
        let ghost terms = terms_of(*per);
    }
    proof! {
        assert(all.take(0).filter(is).len() == 0) by {
            reveal(Seq::filter);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, some_terms(terms_of(*per))),
            i <= w.events@.len(),
            out@.len() == i,
            reads_for(*w.module, readers@),
            all == seen_of(w.events@),
            all.len() == w.events@.len(),
            is == is_seen(module_of(*w.module)),
            terms == terms_of(*per),
            forall|f: World| #[trigger] suits(*w, f) ==> ({
                let before = each(all.take(i as int).filter(is).len(), nth_key(f, terms));
                if gone {
                    before is Err && before->Err_0 is Row
                } else {
                    before is Ok && keys_for(out@, f, terms)
                }
            }),
        decreases w.events@.len() - i,
    ))]
    while i < w.events.len() {
        let v = &w.events[i];
        proof! {
            assert(all[i as int] == v.means());
            lemma_passing(all, is, i as int);
        }
        proof_decl! { let ghost n = all.take(i as int).filter(is).len(); }
        if any_reads(readers, v.event().source.as_str()) {
            let k = key_for(w, per, v);
            proof! {
                assert(is(all[i as int]));
                assert forall|f: World| #[trigger] suits(*w, f) implies nth_key(f, terms)(n as int)
                    == event_key(f, terms, v.means()) by {
                    assert(f.run.events == all);
                }
                if let Err(why) = to_place(k) {
                    assert forall|f: World| #[trigger] suits(*w, f) implies (!(why is Lacks || why is Row) ==> each(
                        f.run.events.filter(is_seen(f.module)).len(), nth_key(f, terms)) is Err && ends(
                        *w.env, why, each(f.run.events.filter(is_seen(f.module)).len(), nth_key(f, terms))->Err_0)) by {
                        if !(why is Lacks || why is Row) {
                            assert(f.run.events == all);
                            lemma_first_stop(all.filter(is).len(), nth_key(f, terms), n);
                        }
                    }
                }
            }
            match k {
                Ok(k) => out.push(Some(k)),
                // Its row goes, and a later one may still fail the run.
                Err(Ended::Row) => {
                    gone = true;
                    out.push(None);
                }
                Err(why) => return Err(why),
            }
        } else {
            out.push(None);
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

verus! {

/// Whether an alert has an event that is read behind it, at this time or
/// later.
pub open(crate) spec fn reaches(f: World, of: Known, time: int) -> bool {
    exists|j: int|
        0 <= j < f.run.events.len() && {
            let last = #[trigger] f.run.events[j];
            &&& formal::is_read(f.module, last.source)
            &&& behind(rows_in(of.found)).contains(last.id)
            &&& time <= last.time
        }
}

} // verus!

/// The time of an alert's last event that is read.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(per): Ghost<Seq<means::Term>>,
    requires
        keys@.len() == w.events@.len(),
    ensures
        match r {
            Ok(r) => forall|f: World, time: int| suits(*w, f) && keys_for(keys@, f, per)
                ==> #[trigger] reaches(f, *of, time) == (r matches Some(at) && time <= at),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn last_of(w: &Here<'_>, keys: &Vec<Option<Vec<Value>>>, of: &Known) -> Result<Option<i64>, Ended> {
    proof! { use_type_invariant(&of.found); }
    let ids = match &of.found.events {
        Some(all) => all.again(),
        None => all_behind(&of.found.rows, w.budget)?,
    };
    let mut last: Option<i64> = None;
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = seen_of(w.events@);
        let ghost has = |j: int, time: int| keys@[j] is Some && behind(rows_in(of.found)).contains(
            all[j].id) && time <= all[j].time;
        let ghost mut nth: int = 0;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= w.events@.len(),
            keys@.len() == w.events@.len(),
            all == seen_of(w.events@),
            all.len() == w.events@.len(),
            ids.ids() == behind(rows_in(of.found)),
            has == (|j: int, time: int| keys@[j] is Some && behind(rows_in(of.found)).contains(
                all[j].id) && time <= all[j].time),
            forall|j: int, time: int| 0 <= j < i && #[trigger] has(j, time) ==> last is Some && time
                <= last->0,
            last matches Some(at) ==> 0 <= nth < i && has(nth, at as int),
        decreases w.events@.len() - i,
    ))]
    while i < w.events.len() {
        let seen = &w.events[i];
        let v = seen.event();
        let later = match last {
            Some(at) => v.time > at,
            None => true,
        };
        proof! {
            assert(all[i as int] == seen.means());
        }
        if later && keys[i].is_some() && ids.has_all(&seen.behind()) {
            last = Some(v.time);
            proof! {
                assert(has(i as int, v.time as int));
                nth = i as int;
            }
        }
        i += 1;
    }
    proof! {
        assert forall|f: World, time: int| suits(*w, f) && keys_for(keys@, f, per) implies #[trigger] reaches(
            f, *of, time) == (last matches Some(at) && time <= at) by {
            assert(f.run.events == all);
            if reaches(f, *of, time) {
                let j = choose|j: int|
                    0 <= j < f.run.events.len() && {
                        let last = #[trigger] f.run.events[j];
                        &&& formal::is_read(f.module, last.source)
                        &&& behind(rows_in(of.found)).contains(last.id)
                        &&& time <= last.time
                    };
                assert(keys@[j] is Some);
                assert(has(j, time));
            }
            if let Some(at) = last {
                let j = nth;
                assert(has(j, at as int));
                assert(keys@[j] is Some);
                assert(formal::is_read(f.module, f.run.events[j].source));
            }
        }
    }
    Ok(last)
}

/// The same for each alert.
#[verus_spec(r =>
    with
        Ghost(per): Ghost<Seq<means::Term>>,
    requires
        keys@.len() == w.events@.len(),
    ensures
        match r {
            Ok(r) => r@.len() == of@.len() && forall|f: World, i: int, time: int|
                suits(*w, f) && keys_for(keys@, f, per) && 0 <= i < of@.len() ==> #[trigger] reaches(
                    f, of@[i], time) == (r@[i] matches Some(at) && time <= at),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn all_last(
    w: &Here<'_>,
    keys: &Vec<Option<Vec<Value>>>,
    of: &Vec<Known>,
) -> Result<Vec<Option<i64>>, Ended> {
    let mut out: Vec<Option<i64>> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            keys@.len() == w.events@.len(),
            forall|f: World, k: int, time: int| suits(*w, f) && keys_for(keys@, f, per) && 0 <= k < i
                ==> #[trigger] reaches(f, of@[k], time) == (out@[k] matches Some(at) && time <= at),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_with! { Ghost(per) }
        let last = last_of(w, keys, &of[i]);
        out.push(last?);
        i += 1;
    }
    Ok(out)
}

verus! {

/// Whether an event is up to the last of an alert of its key.
pub open(crate) spec fn stops_at(
    f: World,
    per: Seq<means::Term>,
    h: History,
    x: Known,
    i: int,
    v: Means,
) -> bool {
    &&& reaches(f, x, v.time)
    &&& alert_key(found_in(f, h.known[i]), per, h.known[i].rows) is Ok
    &&& alert_key(found_in(f, h.known[i]), per, h.known[i].rows) == event_key(f, per, v)
}

/// An event is consumed where it is so for one of the alerts.
#[verifier::spinoff_prover]
proof fn lemma_consumed(w: Here, past: Past, f: World, h: History, rule: means::Alert, v: Means)
    requires
        is_now(w, past, f, h, rule),
        rule.consumes is Some,
    ensures
        formal::consumed(f, rule.consumes->0, h.known, v) == (formal::is_read(f.module, v.source)
            && exists|i: int|
            0 <= i < past.known@.len() && #[trigger] stops_at(
                f,
                rule.consumes->0,
                h,
                past.known@[i],
                i,
                v,
            )),
{
    let per = rule.consumes->0;
    assert forall|i: int| 0 <= i < past.known@.len() implies rows_in(past.known@[i].found)
        == #[trigger] h.known[i].rows by {
        assert(known_is(past.known@[i], h.known[i], f, rule));
    }
    if formal::consumed(f, per, h.known, v) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < h.known.len() && 0 <= j < f.run.events.len() && {
                let last = #[trigger] f.run.events[j];
                &&& formal::is_read(f.module, last.source)
                &&& behind((#[trigger] h.known[i]).rows).contains(last.id)
                &&& v.time <= last.time
                &&& alert_key(found_in(f, h.known[i]), per, h.known[i].rows) is Ok
                &&& alert_key(found_in(f, h.known[i]), per, h.known[i].rows) == event_key(f, per, v)
            };
        assert(reaches(f, past.known@[i], v.time));
        assert(stops_at(f, per, h, past.known@[i], i, v));
    }
    if exists|i: int|
        0 <= i < past.known@.len() && #[trigger] stops_at(f, per, h, past.known@[i], i, v) {
        let i = choose|i: int|
            0 <= i < past.known@.len() && #[trigger] stops_at(f, per, h, past.known@[i], i, v);
        let j = choose|j: int|
            0 <= j < f.run.events.len() && {
                let last = #[trigger] f.run.events[j];
                &&& formal::is_read(f.module, last.source)
                &&& behind(rows_in(past.known@[i].found)).contains(last.id)
                &&& v.time <= last.time
            };
        assert(h.known[i].rows == rows_in(past.known@[i].found));
        assert(formal::is_read(f.module, f.run.events[j].source));
    }
}

} // verus!

/// Whether an event is consumed.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
        Ghost(n): Ghost<int>,
        Ghost(keys): Ghost<Seq<Option<Vec<Value>>>>,
    requires
        rule.consumes is Some,
        0 <= n < w.events@.len(),
        keys.len() == w.events@.len(),
        keys[n] == *key,
        time == w.events@[n].means().time,
        last@.len() == past.known@.len(),
        forall|f: World, i: int, time: int| suits(*w, f) && keys_for(keys, f, rule.consumes->0) && 0 <= i
            < past.known@.len() ==> #[trigger] reaches(f, past.known@[i], time) == (last@[i] matches Some(at)
            && time <= at),
    ensures
        forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) && keys_for(
            keys, f, rule.consumes->0) ==> r == formal::consumed(
            f, rule.consumes->0, h.known, seen_of(w.events@)[n]),
)]
fn is_consumed(
    #[expect(unused_variables, reason = "the contract speaks of it")] w: &Here<'_>,
    past: &Past,
    last: &Vec<Option<i64>>,
    key: &Option<Vec<Value>>,
    time: i64,
) -> bool {
    proof_decl! {
        let ghost per = rule.consumes->0;
        let ghost v = seen_of(w.events@)[n];
    }
    proof! {
        assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) && keys_for(keys, f, per) implies
            formal::consumed(f, per, h.known, v) == (*key is Some && exists|i: int| 0 <= i
                < past.known@.len() && #[trigger] stops_at(f, per, h, past.known@[i], i, v)) by {
            lemma_consumed(*w, *past, f, h, rule, v);
            assert(f.run.events == seen_of(w.events@));
            assert(keys[n] == *key);
        }
    }
    let Some(key) = key else {
        return false;
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= past.known@.len(),
            per == rule.consumes->0,
            rule.consumes is Some,
            v == seen_of(w.events@)[n],
            v.time == time,
            0 <= n < w.events@.len(),
            keys.len() == w.events@.len(),
            keys[n] == Some(*key),
            last@.len() == past.known@.len(),
            forall|f: World, i: int, time: int| suits(*w, f) && keys_for(keys, f, per) && 0 <= i
                < past.known@.len() ==> #[trigger] reaches(f, past.known@[i], time) == (last@[i] matches Some(at)
                && time <= at),
            forall|f: World, h: History, k: int| #[trigger] is_now(*w, *past, f, h, rule) && keys_for(
                keys, f, per) && 0 <= k < i ==> !#[trigger] stops_at(f, per, h, past.known@[k], k, v),
        decreases past.known@.len() - i,
    ))]
    while i < past.known.len() {
        let is = match (&last[i], &past.known[i].found.keys.consumes) {
            (Some(at), Some(known)) => time <= *at && same_keys(known, key),
            _ => false,
        };
        proof! {
            assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) && keys_for(
                keys, f, per) implies is == stops_at(f, per, h, past.known@[i as int], i as int, v) by {
                assert(known_is(past.known@[i as int], h.known[i as int], f, rule));
                assert(f.run.events == seen_of(w.events@));
                assert(keys[n] is Some);
                assert(reaches(f, past.known@[i as int], time as int) == (last@[i as int] matches Some(at)
                    && time <= at));
                assert(crate::alike::known(key_if(past.known@[i as int].found.keys.consumes),
                    alert_key(found_in(f, h.known[i as int]), per, h.known[i as int].rows)));
            }
        }
        if is {
            return true;
        }
        i += 1;
    }
    false
}

/// The events of a run that are not consumed: "later runs do not read that
/// key's rows up to the alert's last event".
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
    requires
        all_held(*w, some_terms(terms_of(*per))),
        rule.consumes == Some(terms_of(*per)),
        reads_for(*w.module, readers@),
    ensures
        forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) ==> ({
            let keys = formal::event_keys(f, rule, h.known);
            match r {
                Ok(r) => keys is Ok && seen_of(r@) == formal::unconsumed(f, rule, h.known).run.events,
                Err(Ended::Lacks(what)) => lacking(*w.env, what),
                Err(why) => keys is Err && ends(*w.env, why, keys->Err_0),
            }
        }),
)]
pub(crate) fn unconsumed<'a>(
    w: &Here<'a>,
    per: &Vec<Term>,
    readers: &Vec<Reader>,
    past: &Past,
) -> Result<Vec<Seen<'a>>, Ended> {
    let mut out: Vec<Seen<'a>> = Vec::with_capacity(w.events.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = seen_of(w.events@);
        let ghost terms = terms_of(*per);
    }
    let some = !past.known.is_empty();
    let keys = if some {
        event_keys(w, per, readers)
    } else {
        Ok(Vec::new())
    };
    proof! {
        assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies (h.known.len()
            > 0) == some && formal::event_keys(f, rule, h.known) == if some {
            each(f.run.events.filter(is_seen(f.module)).len(), nth_key(f, terms))
        } else {
            Ok(Seq::empty())
        } by {
            let read = f.run.events.filter(is_seen(f.module));
            assert((|v: Means| formal::is_read(f.module, v.source)) =~= is_seen(f.module));
            if some {
                opentide_semantics::lineage::each_same(read.len(), |i: int| event_key(f, terms, read[i]),
                    nth_key(f, terms));
            }
        }
    }
    let keys = keys?;
    compare_each(w.budget, &keys, past.known.len())?;
    let last = if some {
        look_among(w.budget, &past.known, w.events.len())?;
        proof_with! { Ghost(terms) }
        let last = all_last(w, &keys, &past.known);
        last?
    } else {
        Vec::new()
    };
    proof! {
        assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies seen_of(out@)
            == all.take(0).filter(|v: Means| !formal::consumed(f, terms, h.known, v)) by {
            reveal(Seq::filter);
            assert(seen_of(out@) =~= Seq::empty());
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= w.events@.len(),
            all == seen_of(w.events@),
            all.len() == w.events@.len(),
            terms == terms_of(*per),
            rule.consumes == Some(terms),
            some == (past.known@.len() > 0),
            some ==> keys@.len() == w.events@.len() && last@.len() == past.known@.len(),
            some ==> forall|f: World| #[trigger] suits(*w, f) ==> keys_for(keys@, f, terms),
            some ==> forall|f: World, i: int, time: int| suits(*w, f) && keys_for(keys@, f, terms) && 0 <= i
                < past.known@.len() ==> #[trigger] reaches(f, past.known@[i], time) == (last@[i] matches Some(at)
                && time <= at),
            forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) ==> seen_of(out@)
                == all.take(i as int).filter(|v: Means| !formal::consumed(f, terms, h.known, v)),
        decreases w.events@.len() - i,
    ))]
    while i < w.events.len() {
        let v = &w.events[i];
        let gone = some && {
            proof_with! { Ghost(rule), Ghost(i as int), Ghost(keys@) }
            let gone = is_consumed(w, past, &last, &keys[i], v.event().time);
            gone
        };
        proof_decl! { let ghost was = seen_of(out@); }
        if !gone {
            out.push(v.again());
        }
        proof! {
            assert(all[i as int] == v.means());
            assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies seen_of(out@)
                == all.take(i + 1).filter(|v: Means| !formal::consumed(f, terms, h.known, v)) by {
                let stays = |v: Means| !formal::consumed(f, terms, h.known, v);
                lemma_passing(all, stays, i as int);
                assert(suits(*w, f));
                assert(stays(all[i as int]) == !gone);
                assert(seen_of(out@) =~= if gone { was } else { was.push(all[i as int]) });
            }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    Ok(out)
}
