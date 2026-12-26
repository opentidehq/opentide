//! The alerts that matches join: "until `open_for` passes without one, or
//! `at_most` since it opened" (specs/mir.md, "The alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{
    self as formal, History, Opened as Means, alert_key, takes, waiting,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Table, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Key;

#[cfg(verus_keep_ghost)]
use crate::alike::key_if;
#[cfg(verus_keep_ghost)]
use crate::fresh::{_VERUS_VERIFIED_one_of, span_as};
use crate::fresh::{first_numbers, one_of};
use crate::given::{Ended, Lacks};
use crate::keyed::{all_again, same_keys};
use crate::module::Dedup;
use crate::past::{Found, Opened, Past};
#[cfg(verus_keep_ghost)]
use crate::past::{
    all_below, all_opened, all_rows_in, are_known, chosen_of, is_known, is_now, lemma_one_chosen,
    opened_of, rows_in,
};
#[cfg(verus_keep_ghost)]
use crate::plans::tables_of;
use crate::scope::Here;
#[cfg(verus_keep_ghost)]
use crate::scope::{lemma_some_world, suits};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::values_of;
#[cfg(verus_keep_ghost)]
use crate::view::dedup_of;

verus! {

/// Whether matches join this long, in an environment.
pub open(crate) spec fn joins_for(
    e: Env,
    d: means::Dedup,
    open_for: i64,
    at_most: Option<i64>,
) -> bool {
    match d {
        means::Dedup::Joins(long, most, _) => taken(e, long) == open_for as int && taken_if(e, most)
            == span_as(at_most),
        _ => false,
    }
}

/// An open alert that a match joins.
spec fn renewed(key: Seq<Key>, now: int) -> spec_fn(Means) -> Means {
    |o: Means|
        if o.key == key {
            Means { last: now, ..o }
        } else {
            o
        }
}

/// Those that still take matches.
spec fn taking(e: Env, d: means::Dedup, now: int) -> spec_fn(Means) -> bool {
    |o: Means| takes(e, d, o, now)
}

/// One open alert more.
proof fn lemma_one_open(
    all: Seq<Means>,
    i: int,
    of: spec_fn(Means) -> bool,
    to: spec_fn(Means) -> Means,
)
    requires
        0 <= i < all.len(),
    ensures
        all.take(i + 1).filter(of) == if of(all[i]) {
            all.take(i).filter(of).push(all[i])
        } else {
            all.take(i).filter(of)
        },
        all.take(i + 1).filter(of).map_values(to) == if of(all[i]) {
            all.take(i).filter(of).map_values(to).push(to(all[i]))
        } else {
            all.take(i).filter(of).map_values(to)
        },
{
    reveal(Seq::filter);
    let more = all.take(i + 1);
    assert(more.drop_last() =~= all.take(i));
    assert(more.last() == all[i]);
    assert(more.filter(of).map_values(to) =~= if of(all[i]) {
        all.take(i).filter(of).map_values(to).push(to(all[i]))
    } else {
        all.take(i).filter(of).map_values(to)
    });
}

} // verus!

/// An open alert again.
#[verus_spec(r =>
    ensures
        opened_of(r) == opened_of(*of),
)]
fn still_open(of: &Opened) -> Opened {
    Opened {
        key: all_again(&of.key),
        since: of.since,
        last: of.last,
    }
}

/// The open alerts that still take matches after one match, and whether it
/// joined one.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(d): Ghost<means::Dedup>,
    ensures
        forall|e: Env| #[trigger] joins_for(e, d, open_for, at_most) ==> formal::joined_to(
            e, d, all_opened(open@), as_keys(values_of(*key)), now as int) == (all_opened(r.0@), r.1),
)]
fn joined(
    open: &Vec<Opened>,
    key: &Vec<Value>,
    now: i64,
    open_for: i64,
    at_most: Option<i64>,
) -> (Vec<Opened>, bool) {
    let mut out: Vec<Opened> = Vec::with_capacity(open.len());
    let mut joins = false;
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = all_opened(open@);
        let ghost own = as_keys(values_of(*key));
        let ghost to = renewed(own, now as int);
    }
    proof! {
        reveal(Seq::filter);
        assert(all.take(0) =~= Seq::empty());
        assert forall|of: spec_fn(Means) -> bool| #[trigger] all.take(0).filter(of) =~= Seq::empty() by {}
        assert(all_opened(out@) =~= Seq::empty());
        assert(Seq::<Means>::empty().map_values(to) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= open@.len(),
            all == all_opened(open@),
            all.len() == open@.len(),
            own == as_keys(values_of(*key)),
            to == renewed(own, now as int),
            forall|e: Env| #[trigger] joins_for(e, d, open_for, at_most) ==> {
                let some = all.take(i as int).filter(taking(e, d, now as int));
                &&& all_opened(out@) == some.map_values(to)
                &&& !joins ==> all_opened(out@) == some
            },
            forall|e: Env| #[trigger] joins_for(e, d, open_for, at_most) ==> joins == exists|k: int|
                0 <= k < i && (#[trigger] all[k]).key == own && takes(e, d, all[k], now as int),
        decreases open@.len() - i,
    ))]
    while i < open.len() {
        let one = &open[i];
        let takes_it = i128::from(now) <= i128::from(one.last) + i128::from(open_for)
            && match at_most {
                Some(most) => i128::from(now) <= i128::from(one.since) + i128::from(most),
                None => true,
            };
        proof_decl! { let ghost was = all_opened(out@); }
        proof! {
            assert(all[i as int] == opened_of(*one));
            assert forall|e: Env| #[trigger] joins_for(e, d, open_for, at_most) implies takes_it == takes(
                e, d, all[i as int], now as int) by {}
            assert forall|e: Env| #[trigger] joins_for(e, d, open_for, at_most) implies {
                let of = taking(e, d, now as int);
                let (some, more) = (all.take(i as int).filter(of), all.take(i + 1).filter(of));
                &&& more == if takes_it { some.push(all[i as int]) } else { some }
                &&& more.map_values(to) == if takes_it {
                    some.map_values(to).push(to(all[i as int]))
                } else {
                    some.map_values(to)
                }
            } by {
                lemma_one_open(all, i as int, taking(e, d, now as int), to);
            }
        }
        if takes_it {
            let mut next = still_open(one);
            if same_keys(&one.key, key) {
                next.last = now;
                joins = true;
            }
            out.push(next);
            proof! { assert(all_opened(out@) =~= was.push(to(all[i as int]))); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    proof! {
        assert forall|e: Env| #[trigger] joins_for(e, d, open_for, at_most) implies formal::joined_to(
            e, d, all, own, now as int) == (all_opened(out@), joins) by {
            let fits = |o: Means| o.key == own && takes(e, d, o, now as int);
            assert((|o: Means| takes(e, d, o, now as int)) =~= taking(e, d, now as int));
            assert((|o: Means| if o.key == own { Means { last: now as int, ..o } } else { o }) =~= to);
            if joins {
                let k = choose|k: int|
                    0 <= k < i && (#[trigger] all[k]).key == own && takes(e, d, all[k], now as int);
                assert(fits(all[k]));
            }
        }
    }
    (out, joins)
}

/// The matches that join no open alert and are beside no other, by their
/// numbers, and what is open still. The first `waited` of all are the alerts that waited.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(d): Ghost<means::Dedup>,
        Ghost(rule): Ghost<means::Alert>,
    requires
        rule.dedup == Some(d),
        d == dedup_of(*dedup),
        d is Joins,
        are_known(*w, all@, rule),
        waited <= all@.len(),
        all_rows_in(all@).take(waited as int) == tables_of(past.waiting@),
        forall|f: World| #[trigger] suits(*w, f) ==> joins_for(f.env, d, open_for, at_most),
    ensures
        match r {
            Ok((open, kept)) => {
                &&& all_below(kept@, all@.len() as int)
                &&& forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) ==> formal::opening(
                    f, d, h.open, waiting(h), all_rows_in(all@).skip(waited as int)) == Ok::<_, opentide_semantics::env::Stop>(
                    (all_opened(open@), chosen_of(all_rows_in(all@), kept@)))
            },
            Err(_) => false,
        },
)]
pub(crate) fn opening(
    w: &Here<'_>,
    dedup: &Dedup,
    past: &Past,
    all: &Vec<Found>,
    waited: usize,
    open_for: i64,
    at_most: Option<i64>,
) -> Result<(Vec<Opened>, Vec<usize>), Ended> {
    let mut open: Vec<Opened> = Vec::with_capacity(past.open.len());
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= past.open@.len(),
            open@.len() == k,
            forall|j: int| 0 <= j < k ==> opened_of(#[trigger] open@[j]) == opened_of(past.open@[j]),
        decreases past.open@.len() - k,
    ))]
    while k < past.open.len() {
        open.push(still_open(&past.open[k]));
        k += 1;
    }
    let waiters = first_numbers(waited);
    let mut kept: Vec<usize> = Vec::new();
    let mut i: usize = waited;
    proof_decl! {
        let ghost tables = all_rows_in(all@);
        let ghost now = tables.skip(waited as int);
    }
    proof! {
        assert(all_opened(open@) =~= all_opened(past.open@));
        assert(chosen_of(tables, kept@) =~= now.take(0));
        assert(chosen_of(tables, waiters@) =~= tables.take(waited as int));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            waited <= i <= all@.len(),
            rule.dedup == Some(d),
            d == dedup_of(*dedup),
            d is Joins,
            all_below(waiters@, all@.len() as int),
            chosen_of(tables, waiters@) == tables_of(past.waiting@),
            are_known(*w, all@, rule),
            tables == all_rows_in(all@),
            tables.len() == all@.len(),
            now == tables.skip(waited as int),
            forall|f: World| #[trigger] suits(*w, f) ==> joins_for(f.env, d, open_for, at_most),
            all_below(kept@, all@.len() as int),
            forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) ==> formal::opening(
                f, d, h.open, waiting(h), now.take(i - waited)) == Ok::<_, opentide_semantics::env::Stop>(
                (all_opened(open@), chosen_of(tables, kept@))),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let Some(key) = &all[i].keys.dedup else {
            proof! {
                let f = lemma_some_world(*w);
                assert(suits(*w, f));
                assert(is_known(all@[i as int], f, rule));
            }
            return Err(Ended::Lacks(Lacks::Module));
        };
        proof_decl! { let ghost (before, some) = (all_opened(open@), chosen_of(tables, kept@)); }
        proof_with! { Ghost(d) }
        let (next, joins) = joined(&open, key, w.times.now, open_for, at_most);
        proof_with! { Ghost(*w), Ghost(rule) }
        let earlier = one_of(dedup, all, &kept, i);
        proof_with! { Ghost(*w), Ghost(rule) }
        let waits = one_of(dedup, all, &waiters, i);
        let again = joins || earlier || waits;
        proof! {
            let own = rows_in(all@[i as int]);
            let more = now.take(i + 1 - waited);
            assert(more.drop_last() =~= now.take(i - waited));
            assert(more.last() == own);
            lemma_one_chosen(tables, kept@, i);
            assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies
                formal::opening(f, d, h.open, waiting(h), more) == Ok::<_, opentide_semantics::env::Stop>(
                    (all_opened(next@), if again { some } else { some.push(own) })) by {
                assert(suits(*w, f));
                assert(is_known(all@[i as int], f, rule));
                assert(joins_for(f.env, d, open_for, at_most));
                let of = d->Joins_2;
                assert(alert_key(f, of, own) == Ok::<_, opentide_semantics::env::Stop>(as_keys(values_of(*key))));
                assert(formal::joined_to(f.env, d, before, as_keys(values_of(*key)), f.run.now)
                    == (all_opened(next@), joins));
                assert(waiting(h) == chosen_of(tables, waiters@));
                assert(formal::beside(f, d, waiting(h), some, own) == (earlier || waits));
            }
        }
        open = next;
        if !again {
            kept.push(i);
        }
        i += 1;
    }
    proof! { assert(now.take(i - waited) =~= now); }
    Ok((open, kept))
}
