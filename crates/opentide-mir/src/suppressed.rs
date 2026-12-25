//! The alerts `suppression` lets through (specs/mir.md, "The alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{self as formal, History, alike, found_in, suppressed_by};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::RowKey;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, keyed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

#[cfg(verus_keep_ghost)]
use crate::alike::keys_if;
#[cfg(verus_keep_ghost)]
use crate::keyed::row_keys_of;
use crate::past::{Found, Past};
#[cfg(verus_keep_ghost)]
use crate::past::{
    all_below, all_rows_in, are_known, chosen_of, is_known, is_now, lemma_one_chosen, raised_is,
    rows_in,
};
use crate::scope::Here;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::sides::shared;

verus! {

/// Whether a rule holds back the alerts these keys are of.
pub open(crate) spec fn holds_back(rule: means::Alert, by: means::Keyed) -> bool {
    rule.suppression matches Some((_, of, whole)) && of == by && !whole
}

} // verus!

/// Whether two alerts share a suppression key.
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
        Ghost(by): Ghost<means::Keyed>,
    requires
        holds_back(rule, by),
    ensures
        forall|u: World, f: World| #[trigger] is_known(*a, u, rule) && #[trigger] is_known(*b, f, rule)
            ==> r == alike(u, f, by, rows_in(*a), rows_in(*b)),
)]
fn both(a: &Found, b: &Found) -> bool {
    match (&a.keys.suppression, &b.keys.suppression) {
        (Some(one), Some(other)) => shared(one, other),
        _ => false,
    }
}

/// Whether an alert shares a key with one of some.
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
        Ghost(rule): Ghost<means::Alert>,
        Ghost(by): Ghost<means::Keyed>,
    requires
        holds_back(rule, by),
        are_known(w, all@, rule),
        all_below(of@, all@.len() as int),
        n < all@.len(),
    ensures
        forall|f: World| #[trigger] suits(w, f) ==> r == exists|i: int|
            0 <= i < of@.len() && alike(
                f, f, by, #[trigger] chosen_of(all_rows_in(all@), of@)[i], rows_in(all@[n as int])),
)]
fn one_of(all: &Vec<Found>, of: &Vec<usize>, n: usize) -> bool {
    let mut i: usize = 0;
    proof_decl! {
        let ghost those = chosen_of(all_rows_in(all@), of@);
        let ghost own = rows_in(all@[n as int]);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            holds_back(rule, by),
            are_known(w, all@, rule),
            all_below(of@, all@.len() as int),
            n < all@.len(),
            those == chosen_of(all_rows_in(all@), of@),
            those.len() == of@.len(),
            own == rows_in(all@[n as int]),
            forall|f: World, k: int| #[trigger] suits(w, f) && 0 <= k < i ==> !alike(
                f, f, by, #[trigger] those[k], own),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let one = &all[of[i]];
        proof_with! { Ghost(rule), Ghost(by) }
        let is = both(one, &all[n]);
        proof! {
            assert(those[i as int] == rows_in(*one));
            assert forall|f: World| #[trigger] suits(w, f) implies is == alike(
                f, f, by, those[i as int], own) by {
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

/// Whether the raised alert with this number still holds back one, for so
/// long.
pub open(crate) spec fn holds_it(
    f: World,
    by: means::Keyed,
    length: int,
    h: History,
    i: int,
    own: Table,
) -> bool {
    f.run.now < h.raised[i].at + length && alike(
        found_in(f, h.raised[i]),
        f,
        by,
        h.raised[i].rows,
        own,
    )
}

/// One alert more.
#[verifier::spinoff_prover]
proof fn lemma_held(
    f: World,
    by: means::Keyed,
    length: int,
    h: History,
    some: Seq<Table>,
    own: Table,
)
    ensures
        ({
            let before = formal::unsuppressed(f, by, length, h.raised, some);
            let held = {
                ||| exists|i: int|
                    0 <= i < h.raised.len() && #[trigger] holds_it(f, by, length, h, i, own)
                ||| by.terms.len() > 0 && exists|i: int|
                    0 <= i < before.len() && alike(f, f, by, #[trigger] before[i], own)
            };
            formal::unsuppressed(f, by, length, h.raised, some.push(own)) == if held
                || suppressed_by(f, keyed(f, by), own) == Ok::<Seq<RowKey>, Stop>(Seq::empty()) {
                before
            } else {
                before.push(own)
            }
        }),
{
    let all = some.push(own);
    assert(all.drop_last() =~= some);
    assert(all.last() == own);
    if exists|i: int|
        0 <= i < h.raised.len() && f.run.now < (#[trigger] h.raised[i]).at + length && alike(
            found_in(f, h.raised[i]),
            f,
            by,
            h.raised[i].rows,
            own,
        ) {
        let i = choose|i: int|
            0 <= i < h.raised.len() && f.run.now < (#[trigger] h.raised[i]).at + length && alike(
                found_in(f, h.raised[i]),
                f,
                by,
                h.raised[i].rows,
                own,
            );
        assert(holds_it(f, by, length, h, i, own));
    }
    if exists|i: int| 0 <= i < h.raised.len() && #[trigger] holds_it(f, by, length, h, i, own) {
        let i = choose|i: int|
            0 <= i < h.raised.len() && #[trigger] holds_it(f, by, length, h, i, own);
        assert(f.run.now < h.raised[i].at + length);
    }
}

} // verus!

/// Whether an alert raised holds back this one.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
        Ghost(rule): Ghost<means::Alert>,
        Ghost(by): Ghost<means::Keyed>,
    requires
        holds_back(rule, by),
        forall|f: World| #[trigger] suits(w, f) ==> is_known(*own, f, rule),
        now == w.times.now,
    ensures
        forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) ==> r == exists|i: int|
            0 <= i < h.raised.len() && #[trigger] holds_it(f, by, length as int, h, i, rows_in(*own)),
)]
fn one_raised(past: &Past, length: i64, now: i64, own: &Found) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= past.raised@.len(),
            holds_back(rule, by),
            forall|f: World| #[trigger] suits(w, f) ==> is_known(*own, f, rule),
            now == w.times.now,
            forall|f: World, h: History, k: int| #[trigger] is_now(w, *past, f, h, rule) && 0 <= k < i
                ==> !#[trigger] holds_it(f, by, length as int, h, k, rows_in(*own)),
        decreases past.raised@.len() - i,
    ))]
    while i < past.raised.len() {
        let one = &past.raised[i];
        let lasts = i128::from(now) < i128::from(one.at) + i128::from(length);
        let is = lasts && {
            proof_with! { Ghost(rule), Ghost(by) }
            let is = both(&one.found, own);
            is
        };
        proof! {
            assert forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) implies is
                == holds_it(f, by, length as int, h, i as int, rows_in(*own)) by {
                assert(raised_is(past.raised@[i as int], h.raised[i as int], f, rule));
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

/// Whether a suppression knows an alert by no key at all.
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
        Ghost(by): Ghost<means::Keyed>,
    requires
        holds_back(rule, by),
    ensures
        forall|f: World| #[trigger] is_known(*of, f, rule) ==> r == (suppressed_by(
            f, keyed(f, by), rows_in(*of)) == Ok::<Seq<RowKey>, Stop>(Seq::empty())),
)]
fn has_none(of: &Found) -> bool {
    match &of.keys.suppression {
        Some(keys) => {
            proof! {
                assert(row_keys_of(keys@).len() == keys@.len());
                if keys@.len() == 0 {
                    assert(row_keys_of(keys@) =~= Seq::empty());
                }
                assert(keys_if(of.keys.suppression) == Some(row_keys_of(keys@)));
            }
            keys.is_empty()
        }
        None => false,
    }
}

/// The alerts that are let through, by their numbers.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
        Ghost(by): Ghost<means::Keyed>,
    requires
        holds_back(rule, by),
        grouped == (by.terms.len() > 0),
        are_known(*w, all@, rule),
        all_below(of@, all@.len() as int),
    ensures
        all_below(r@, all@.len() as int),
        forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) ==> chosen_of(
            all_rows_in(all@), r@) == formal::unsuppressed(
            f, by, length as int, h.raised, chosen_of(all_rows_in(all@), of@)),
)]
pub(crate) fn unsuppressed(
    w: &Here<'_>,
    grouped: bool,
    length: i64,
    past: &Past,
    all: &Vec<Found>,
    of: &Vec<usize>,
) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost tables = all_rows_in(all@);
        let ghost now = chosen_of(tables, of@);
    }
    proof! { assert(chosen_of(tables, out@) =~= now.take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            holds_back(rule, by),
            grouped == (by.terms.len() > 0),
            are_known(*w, all@, rule),
            all_below(of@, all@.len() as int),
            tables == all_rows_in(all@),
            tables.len() == all@.len(),
            now == chosen_of(tables, of@),
            now.len() == of@.len(),
            all_below(out@, all@.len() as int),
            forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) ==> chosen_of(tables, out@)
                == formal::unsuppressed(f, by, length as int, h.raised, now.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let n = of[i];
        proof! {
            assert forall|f: World| #[trigger] suits(*w, f) implies is_known(all@[n as int], f, rule) by {}
        }
        proof_with! { Ghost(*w), Ghost(rule), Ghost(by) }
        let raised = one_raised(past, length, w.times.now, &all[n]);
        let earlier = grouped && {
            proof_with! { Ghost(*w), Ghost(rule), Ghost(by) }
            let earlier = one_of(all, &out, n);
            earlier
        };
        proof_with! { Ghost(rule), Ghost(by) }
        let none = has_none(&all[n]);
        let held = raised || earlier || none;
        proof! {
            let own = rows_in(all@[n as int]);
            assert(now[i as int] == own);
            assert(now.take(i + 1) =~= now.take(i as int).push(own));
            lemma_one_chosen(tables, out@, n);
            assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies
                formal::unsuppressed(f, by, length as int, h.raised, now.take(i + 1)) == if held {
                    chosen_of(tables, out@)
                } else {
                    chosen_of(tables, out@).push(own)
                } by {
                assert(suits(*w, f));
                assert(is_known(all@[n as int], f, rule));
                lemma_held(f, by, length as int, h, now.take(i as int), own);
            }
        }
        if !held {
            out.push(n);
        }
        i += 1;
    }
    proof! { assert(now.take(i as int) =~= now); }
    out
}
