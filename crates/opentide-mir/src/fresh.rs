//! The alerts that `dedup` leaves: those that are not "the same events, or
//! values, as an earlier one" (specs/mir.md, "The alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{self as formal, History, found_in, same_alert, waiting};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, behind, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

#[cfg(verus_keep_ghost)]
use crate::alike::key_if;
use crate::behind::{Behind, Union};
use crate::budget::Budget;
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::Lacks;
use crate::keyed::same_keys;
use crate::module::Dedup;
use crate::past::{Found, Past};
#[cfg(verus_keep_ghost)]
use crate::past::{
    all_below, all_rows_in, are_known, chosen_of, is_known, is_now, known_is, lemma_one_chosen,
    rows_in,
};
use crate::scope::Here;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of};
#[cfg(verus_keep_ghost)]
use crate::view::dedup_of;

/// The identities of the events behind some rows.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => r.ids() == behind(lines_of(rows@)),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
pub(crate) fn all_behind(rows: &Vec<Line>, budget: &Budget) -> Result<Behind, Ended> {
    let mut out = Union::none();
    let mut i: usize = 0;
    proof_decl! { let ghost all = lines_of(rows@); }
    proof! { assert(all.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            all == lines_of(rows@),
            out.ids() == behind(all.take(i as int)),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == line_of(rows@[i as int]));
        }
        out = out.and(&rows[i].behind);
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out.all(budget)
}

/// Whether an alert is the same for `dedup` as an earlier one.
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
    requires
        rule.dedup == Some(dedup_of(*dedup)),
    ensures
        forall|u: World, f: World| #[trigger] is_known(*a, u, rule) && #[trigger] is_known(*b, f, rule)
            ==> r == same_alert(u, f, dedup_of(*dedup), rows_in(*a), rows_in(*b)),
)]
fn same(dedup: &Dedup, a: &Found, b: &Found) -> bool {
    if let Dedup::SameEvents(_) = dedup {
        proof! {
            use_type_invariant(a);
            use_type_invariant(b);
        }
        return match (&a.events, &b.events) {
            (Some(one), Some(other)) => one.is_same(other),
            _ => false,
        };
    }
    match (&a.keys.dedup, &b.keys.dedup) {
        (Some(one), Some(other)) => same_keys(one, other),
        _ => false,
    }
}

/// Whether an alert is the same as one of some.
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
        Ghost(rule): Ghost<means::Alert>,
    requires
        rule.dedup == Some(dedup_of(*dedup)),
        are_known(w, all@, rule),
        all_below(of@, all@.len() as int),
        n < all@.len(),
    ensures
        forall|f: World| #[trigger] suits(w, f) ==> r == exists|i: int|
            0 <= i < of@.len() && same_alert(
                f,
                f,
                dedup_of(*dedup),
                #[trigger] chosen_of(all_rows_in(all@), of@)[i],
                rows_in(all@[n as int]),
            ),
)]
pub(crate) fn one_of(dedup: &Dedup, all: &Vec<Found>, of: &Vec<usize>, n: usize) -> bool {
    let mut i: usize = 0;
    proof_decl! {
        let ghost those = chosen_of(all_rows_in(all@), of@);
        let ghost own = rows_in(all@[n as int]);
        let ghost d = dedup_of(*dedup);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            rule.dedup == Some(dedup_of(*dedup)),
            are_known(w, all@, rule),
            all_below(of@, all@.len() as int),
            n < all@.len(),
            those == chosen_of(all_rows_in(all@), of@),
            those.len() == of@.len(),
            own == rows_in(all@[n as int]),
            d == dedup_of(*dedup),
            forall|f: World, k: int| #[trigger] suits(w, f) && 0 <= k < i ==> !same_alert(
                f, f, d, #[trigger] those[k], own),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let one = &all[of[i]];
        proof_with! { Ghost(rule) }
        let is = same(dedup, one, &all[n]);
        proof! {
            assert(those[i as int] == rows_in(*one));
            assert forall|f: World| #[trigger] suits(w, f) implies is == same_alert(
                f, f, d, those[i as int], own) by {
                assert(is_known(all@[of@[i as int] as int], f, rule));
                assert(is_known(all@[n as int], f, rule));
            }
        }
        if is {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether the raised alert with this number still stands against the same
/// one, so long after it.
pub open(crate) spec fn stands(
    f: World,
    d: means::Dedup,
    h: History,
    limit: Option<int>,
    i: int,
    own: Table,
) -> bool {
    same_alert(found_in(f, h.known[i]), f, d, h.known[i].rows, own) && (limit matches Some(limit)
        ==> f.run.now < h.known[i].at + limit)
}

/// For how long, to the definition.
pub open(crate) spec fn limit_in(f: World, d: means::Dedup) -> Option<int> {
    match d {
        means::Dedup::SameEvents(limit) | means::Dedup::SameValues(_, limit) => taken_if(
            f.env,
            limit,
        ),
        means::Dedup::Joins(..) => None,
    }
}

/// That of a limit.
pub open(crate) spec fn span_as(limit: Option<i64>) -> Option<int> {
    match limit {
        Some(limit) => Some(limit as int),
        None => None,
    }
}

} // verus!

/// Whether an alert is the same as one raised.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
        Ghost(rule): Ghost<means::Alert>,
    requires
        rule.dedup == Some(dedup_of(*dedup)),
        forall|f: World| #[trigger] suits(w, f) ==> is_known(*own, f, rule),
        now == w.times.now,
    ensures
        forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) ==> r == exists|i: int|
            0 <= i < h.known.len() && #[trigger] stands(
                f, dedup_of(*dedup), h, span_as(limit), i, rows_in(*own)),
)]
fn one_raised(dedup: &Dedup, past: &Past, limit: Option<i64>, now: i64, own: &Found) -> bool {
    let mut i: usize = 0;
    proof_decl! { let ghost d = dedup_of(*dedup); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= past.known@.len(),
            rule.dedup == Some(dedup_of(*dedup)),
            d == dedup_of(*dedup),
            forall|f: World| #[trigger] suits(w, f) ==> is_known(*own, f, rule),
            now == w.times.now,
            forall|f: World, h: History, k: int| #[trigger] is_now(w, *past, f, h, rule) && 0 <= k < i
                ==> !#[trigger] stands(f, d, h, span_as(limit), k, rows_in(*own)),
        decreases past.known@.len() - i,
    ))]
    while i < past.known.len() {
        let one = &past.known[i];
        let lasts = match limit {
            Some(limit) => i128::from(now) < i128::from(one.at) + i128::from(limit),
            None => true,
        };
        let is = lasts && {
            proof_with! { Ghost(rule) }
            let is = same(dedup, &one.found, own);
            is
        };
        proof! {
            assert forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) implies is
                == stands(f, d, h, span_as(limit), i as int, rows_in(*own)) by {
                assert(known_is(past.known@[i as int], h.known[i as int], f, rule));
                assert(is_known(*own, f, rule));
            }
        }
        if is {
            return true;
        }
        i += 1;
    }
    false
}

/// The first so many numbers.
#[verus_spec(r =>
    ensures
        r@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] r@[i] == i,
)]
pub(crate) fn first_numbers(n: usize) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == k,
        decreases n - i,
    ))]
    while i < n {
        out.push(i);
        i += 1;
    }
    out
}

/// The alerts that are none again, by their numbers. The first `waited` of all
/// are those that waited.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
    requires
        rule.dedup == Some(dedup_of(*dedup)),
        !(*dedup is Joins),
        are_known(*w, all@, rule),
        waited <= all@.len(),
        forall|f: World| #[trigger] suits(*w, f) ==> limit_in(f, dedup_of(*dedup)) == span_as(limit),
        all_rows_in(all@).take(waited as int) == crate::plans::tables_of(past.waiting@),
    ensures
        all_below(r@, all@.len() as int),
        forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) ==> chosen_of(
            all_rows_in(all@),
            r@,
        ) == formal::fresh(
            f,
            dedup_of(*dedup),
            h.known,
            waiting(h),
            all_rows_in(all@).skip(waited as int),
        ),
)]
pub(crate) fn fresh(
    w: &Here<'_>,
    dedup: &Dedup,
    past: &Past,
    all: &Vec<Found>,
    waited: usize,
    limit: Option<i64>,
) -> Vec<usize> {
    let before = first_numbers(waited);
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = waited;
    proof_decl! {
        let ghost tables = all_rows_in(all@);
        let ghost now = tables.skip(waited as int);
        let ghost d = dedup_of(*dedup);
    }
    proof! {
        assert(chosen_of(tables, before@) =~= tables.take(waited as int));
        assert(chosen_of(tables, out@) =~= now.take(0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            waited <= i <= all@.len(),
            rule.dedup == Some(dedup_of(*dedup)),
            !(d is Joins),
            are_known(*w, all@, rule),
            tables == all_rows_in(all@),
            tables.len() == all@.len(),
            now == tables.skip(waited as int),
            d == dedup_of(*dedup),
            all_below(before@, all@.len() as int),
            chosen_of(tables, before@) == crate::plans::tables_of(past.waiting@),
            forall|f: World| #[trigger] suits(*w, f) ==> limit_in(f, d) == span_as(limit),
            all_below(out@, all@.len() as int),
            forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) ==> chosen_of(tables, out@)
                == formal::fresh(f, d, h.known, waiting(h), now.take(i - waited)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_with! { Ghost(*w), Ghost(rule) }
        let earlier = one_of(dedup, all, &out, i);
        proof_with! { Ghost(*w), Ghost(rule) }
        let waits = one_of(dedup, all, &before, i);
        proof_with! { Ghost(*w), Ghost(rule) }
        let raised = one_raised(dedup, past, limit, w.times.now, &all[i]);
        let again = earlier || waits || raised;
        proof! {
            let own = rows_in(all@[i as int]);
            let more = now.take(i + 1 - waited);
            assert(more.drop_last() =~= now.take(i - waited));
            assert(more.last() == own);
            assert(more =~= now.take(i - waited).push(own));
            lemma_one_chosen(tables, out@, i);
            assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies
                formal::fresh(f, d, h.known, waiting(h), more) == if again {
                    chosen_of(tables, out@)
                } else {
                    chosen_of(tables, out@).push(own)
                } by {
                assert(suits(*w, f));
                assert(limit_in(f, d) == span_as(limit));
                assert(waiting(h) == chosen_of(tables, before@));
                assert(more == now.take(i - waited).push(own));
                lemma_again(f, d, h, now.take(i - waited), own);
                let left = formal::fresh(f, d, h.known, waiting(h), now.take(i - waited));
                assert(left == chosen_of(tables, out@));
                assert(earlier == exists|k: int|
                    0 <= k < out@.len() && same_alert(f, f, d, #[trigger] chosen_of(tables, out@)[k], own));
                assert(waits == exists|k: int|
                    0 <= k < before@.len() && same_alert(f, f, d, #[trigger] chosen_of(tables, before@)[k], own));
                assert(raised == exists|k: int|
                    0 <= k < h.known.len() && #[trigger] stands(f, d, h, span_as(limit), k, own));
            }
        }
        if !again {
            out.push(i);
        }
        i += 1;
    }
    proof! { assert(now.take(i - waited) =~= now); }
    out
}

verus! {

/// One alert more.
#[verifier::spinoff_prover]
proof fn lemma_again(f: World, d: means::Dedup, h: History, some: Seq<Table>, own: Table)
    requires
        !(d is Joins),
    ensures
        ({
            let before = formal::fresh(f, d, h.known, waiting(h), some);
            let again = {
                ||| exists|i: int|
                    0 <= i < before.len() && same_alert(f, f, d, #[trigger] before[i], own)
                ||| exists|i: int|
                    0 <= i < waiting(h).len() && same_alert(f, f, d, #[trigger] waiting(h)[i], own)
                ||| exists|i: int|
                    0 <= i < h.known.len() && #[trigger] stands(f, d, h, limit_in(f, d), i, own)
            };
            formal::fresh(f, d, h.known, waiting(h), some.push(own)) == if again {
                before
            } else {
                before.push(own)
            }
        }),
{
    let all = some.push(own);
    assert(all.drop_last() =~= some);
    assert(all.last() == own);
    let limit = limit_in(f, d);
    if exists|i: int|
        0 <= i < h.known.len() && same_alert(
            found_in(f, #[trigger] h.known[i]),
            f,
            d,
            h.known[i].rows,
            own,
        ) && (limit matches Some(limit) ==> f.run.now < h.known[i].at + limit) {
        let i = choose|i: int|
            0 <= i < h.known.len() && same_alert(
                found_in(f, #[trigger] h.known[i]),
                f,
                d,
                h.known[i].rows,
                own,
            ) && (limit matches Some(limit) ==> f.run.now < h.known[i].at + limit);
        assert(stands(f, d, h, limit, i, own));
    }
    if exists|i: int| 0 <= i < h.known.len() && #[trigger] stands(f, d, h, limit, i, own) {
        let i = choose|i: int| 0 <= i < h.known.len() && #[trigger] stands(f, d, h, limit, i, own);
        assert(same_alert(found_in(f, h.known[i]), f, d, h.known[i].rows, own));
    }
}

} // verus!
