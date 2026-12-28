//! What a row, or a value of one, is ordered by, in every world and scope
//! that these are (specs/mir.md, "Keys, order and frames").

#[cfg(verus_keep_ghost)]
use crate::held::{
    all_held, are_parts, keys_opens, lemma_each_key, lemma_key_opens, lemma_order,
    lemma_order_opens, order_opened,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{key_terms, open_in, order_opens, order_terms as ordering_parts};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, candidate, each, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, as_keys, place_of, read_all};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, by, ordering};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::nth_term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Value as Means};

#[cfg(verus_keep_ghost)]
use crate::family::{agrees, all_give, gives, is_here, lemma_next, lemma_none, lemma_stops};
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, lacking};
use crate::module::{Choice, OrderKey};
use crate::option::word;
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::scope::{lemma_some_world, scope_is, suits};
use crate::size::hold_place;
use crate::standing::Way;
#[cfg(verus_keep_ghost)]
use crate::standing::runs;
use crate::terms::term;
#[cfg(verus_keep_ghost)]
use crate::terms::{of_terms, to_value, to_values};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{chosen, module_of, open_ordering_of, order_of, ordering_of, term_of};

verus! {

/// A place, to the definition.
pub open(crate) spec fn to_place(r: Result<Vec<Value>, Ended>) -> Result<Seq<Key>, Ended> {
    match r {
        Ok(of) => Ok(as_keys(values_of(of))),
        Err(why) => Err(why),
    }
}

/// The terms of an order.
pub open(crate) spec fn order_terms(order: Seq<means::OrderKey>) -> Seq<means::Term> {
    order.map_values(|k: means::OrderKey| k.by)
}

/// Whether every world orders these ways.
pub open(crate) spec fn all_run(
    w: Here,
    order: means::Choice<Seq<means::OrderKey>>,
    ways: Seq<Way>,
) -> bool {
    forall|f: World| #[trigger] suits(w, f) ==> runs(ordering(f, order), ways)
}

/// What the first term of an order gives, if it has any.
pub open(crate) spec fn lead(order: Seq<By>, s: Sees) -> Fate<Means> {
    if order.len() > 0 {
        (order[0].term)(s)
    } else {
        Ok(Means::Missing)
    }
}

/// Every world orders by the keys written, or by those of the candidate that
/// is taken.
#[verifier::spinoff_prover]
proof fn lemma_written(w: Here, order: Choice<Vec<OrderKey>>, keys: Vec<OrderKey>)
    requires
        match order {
            Choice::Set(of) => keys == of,
            Choice::Open(open) => open.candidates matches Some(of) && exists|nth: int|
                0 <= nth < of@.len() && keys == #[trigger] of@[nth] && forall|f: World| #[trigger]
                    suits(w, f) ==> candidate(f.env, open_ordering_of(open)) == nth,
        },
    ensures
        forall|f: World| #[trigger]
            suits(w, f) ==> ordering(f, ordering_of(order)) == by(f, order_of(keys)),
{
    reveal(ordering);
}

/// The place of what a scope reads.
#[verifier::spinoff_prover]
proof fn lemma_place_of(f: World, order: Seq<means::OrderKey>, s: Sees)
    ensures
        place_of(by(f, order), s) == match each(order.len(), nth_term(f, order_terms(order), s)) {
            Ok(values) => Ok(as_keys(values)),
            Err(stop) => Err(stop),
        },
{
    reveal(by);
    broadcast use each_same;

    let read = by(f, order).map_values(|b: By| b.term);
    assert(read_all(read, s) == each(order.len(), nth_term(f, order_terms(order), s))) by {
        assert forall|i: int| 0 <= i < order.len() implies #[trigger] (read[i])(s.part(i as nat))
            == nth_term(f, order_terms(order), s)(i) by {}
    }
}

} // verus!

/// The values of an order's terms.
#[verus_spec(r =>
    requires
        all_held(*w, key_terms(order_of(*order))),
    ensures
        all_give(*w, at, of_terms(order_terms(order_of(*order))), order@.len(), to_values(r)),
        r matches Ok(r) ==> r@.len() == order@.len(),
    decreases w.left, *order, 0nat,
)]
fn order_values(w: &Here<'_>, order: &Vec<OrderKey>, at: Scope<'_>) -> Result<Vec<Value>, Ended> {
    let mut out: Vec<Value> = Vec::with_capacity(order.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_terms(order_terms(order_of(*order))); }
    proof! {
        lemma_none(*w, at, each_one);
        assert(values_of(out) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, key_terms(order_of(*order))),
            i <= order@.len(),
            !gone ==> out@.len() == i,
            each_one == of_terms(order_terms(order_of(*order))),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }),
        decreases order@.len() - i,
    ))]
    while i < order.len() {
        proof! { broadcast use lemma_each_key; }
        let made = term(w, &order[i].by, at);
        proof! {
            assert(order_terms(order_of(*order))[i as int] == term_of(order@[i as int].by));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_value(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(scope_is(at, s.part(i as nat)));
            }
            assert(gives(*w, at, each_one, i as int, to_value(made)));
        }
        match made {
            Ok(v) => {
                proof! { lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Ok(value_of(v))); }
                proof_decl! { let ghost before = values_of(out); }
                out.push(v);
                proof! { assert(values_of(out) =~= before.push(value_of(v))); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, i as nat, order@.len(), if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, why);
                }
                return Err(why);
            }
        }
        i += 1;
    }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

verus! {

/// The values of an order's terms are a place in it.
#[verifier::spinoff_prover]
proof fn lemma_place_by(w: Here, at: Scope, order: Vec<OrderKey>, r: Result<Vec<Value>, Ended>)
    requires
        all_give(w, at, of_terms(order_terms(order_of(order))), order@.len(), to_values(r)),
    ensures
        forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                to_place(r),
                #[trigger] place_of(by(f, order_of(order)), s),
            ),
{
    let terms = order_terms(order_of(order));
    let given = to_values(r);
    let place = to_place(r);
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        place,
        #[trigger] place_of(by(f, order_of(order)), s),
    ) by {
        let found = each(order@.len(), of_terms(terms)(f, s));
        assert(agrees(w, given, found));
        lemma_place_of(f, order_of(order), s);
        assert(of_terms(terms)(f, s) == nth_term(f, terms, s));
        assert(order_of(order).len() == order@.len());
    }
}

} // verus!

/// The place of what is read here, by an order's keys.
#[verus_spec(r =>
    requires
        all_held(*w, key_terms(order_of(*order))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_place(r),
            #[trigger] place_of(by(f, order_of(*order)), s),
        ),
        r matches Ok(r) ==> r@.len() == order@.len(),
    decreases w.left, *order, 1nat,
)]
fn place_by(w: &Here<'_>, order: &Vec<OrderKey>, at: Scope<'_>) -> Result<Vec<Value>, Ended> {
    let r = order_values(w, order, at);
    proof! { lemma_place_by(*w, at, *order, r); }
    let place = r?;
    hold_place(w.budget, &place)?;
    Ok(place)
}

verus! {

/// An order that runs so has as many keys.
proof fn lemma_as_many(w: Here, order: Choice<Vec<OrderKey>>, keys: Vec<OrderKey>, ways: Seq<Way>)
    requires
        all_run(w, ordering_of(order), ways),
        forall|f: World| #[trigger]
            suits(w, f) ==> ordering(f, ordering_of(order)) == by(f, order_of(keys)),
    ensures
        ways.len() == keys@.len(),
{
    reveal(by);
    let f = lemma_some_world(w);
    assert(runs(ordering(f, ordering_of(order)), ways));
}

} // verus!

/// The place of what is read here, by an order: as many values as it has
/// `ways`.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, ordering_parts(ordering_of(*order))),
        are_open(*w.env, order_opens(ordering_of(*order))),
        all_run(*w, ordering_of(*order), ways@),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_place(r),
            #[trigger] place_of(ordering(f, ordering_of(*order)), s),
        ),
        r matches Ok(r) ==> r@.len() == ways@.len(),
    decreases w.left, *order, 0nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proof reads the ways")
)]
pub(crate) fn place(
    w: &Here<'_>,
    order: &Choice<Vec<OrderKey>>,
    ways: &Vec<Way>,
    at: Scope<'_>,
) -> Result<Vec<Value>, Ended> {
    proof! {
        lemma_order(module_of(*w.module), *order);
        lemma_order_opens(*w.env, *order);
        reveal(ordering);
    }
    match order {
        Choice::Set(keys) => {
            proof! { lemma_as_many(*w, *order, *keys, ways@); }
            place_by(w, keys, at)
        }
        Choice::Open(open) => match &open.candidates {
            Some(of) => {
                let nth = w.env.nth(&open.id, of.len())?;
                proof! { lemma_as_many(*w, *order, of@[nth as int], ways@); }
                place_by(w, &of[nth], at)
            }
            None => Err(Ended::Lacks(Lacks::Order(open.id.clone()))),
        },
    }
}

/// What the first term of an order's keys gives.
#[verus_spec(r =>
    requires
        all_held(*w, key_terms(order_of(*order))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_value(r),
            #[trigger] lead(by(f, order_of(*order)), s),
        ),
    decreases w.left, *order, 0nat,
)]
fn first_by(w: &Here<'_>, order: &Vec<OrderKey>, at: Scope<'_>) -> Result<Value, Ended> {
    proof! {
        reveal(by);
        assert(order_of(*order).len() == order@.len());
    }
    if order.is_empty() {
        return Ok(Value::Missing);
    }
    proof! { lemma_each_key(module_of(*w.module), *order, 0); }
    let r = term(w, &order[0].by, at);
    proof! { assert(order_of(*order)[0].by == term_of(order@[0].by)); }
    r
}

/// What the first term of an order gives.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, ordering_parts(ordering_of(*order))),
        are_open(*w.env, order_opens(ordering_of(*order))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_value(r),
            #[trigger] lead(ordering(f, ordering_of(*order)), s),
        ),
    decreases w.left, *order, 0nat,
)]
pub(crate) fn first_value(
    w: &Here<'_>,
    order: &Choice<Vec<OrderKey>>,
    at: Scope<'_>,
) -> Result<Value, Ended> {
    proof! {
        lemma_order(module_of(*w.module), *order);
        lemma_order_opens(*w.env, *order);
        reveal(ordering);
    }
    match order {
        Choice::Set(order) => first_by(w, order, at),
        Choice::Open(open) => match &open.candidates {
            Some(of) => {
                let nth = w.env.nth(&open.id, of.len())?;
                first_by(w, &of[nth], at)
            }
            None => Err(Ended::Lacks(Lacks::Order(open.id.clone()))),
        },
    }
}

/// The ways an order's keys run.
#[verus_spec(r =>
    requires
        are_open(*w.env, keys_opens(*order)),
    ensures
        match r {
            Ok(r) => r@.len() == order@.len() && forall|f: World| #[trigger] suits(*w, f) ==> runs(
                by(f, order_of(*order)),
                r@,
            ),
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
pub(crate) fn ways_by(w: &Here<'_>, order: &Vec<OrderKey>) -> Result<Vec<Way>, Ended> {
    let mut out: Vec<Way> = Vec::with_capacity(order.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            are_open(*w.env, keys_opens(*order)),
            i <= order@.len(),
            out@.len() == i,
            forall|f: World, k: int| #[trigger] suits(*w, f) && 0 <= k < i ==> taken(
                f.env,
                (#[trigger] order_of(*order)[k]).dir,
            ) == out@[k].0 && taken(f.env, order_of(*order)[k].missing) == out@[k].1,
        decreases order@.len() - i,
    ))]
    while i < order.len() {
        proof! { lemma_key_opens(*w.env, *order, i as int); }
        let (dir, missing) = (word(w.env, &order[i].dir)?, word(w.env, &order[i].missing)?);
        out.push((dir, missing));
        i += 1;
    }
    proof! {
        reveal(by);
        assert forall|f: World| #[trigger] suits(*w, f) implies runs(by(f, order_of(*order)), out@) by {
            assert forall|k: int| 0 <= k < out@.len() implies (#[trigger] by(f, order_of(*order))[k]).dir
                == out@[k].0 && by(f, order_of(*order))[k].missing == out@[k].1 by {
                let key = order_of(*order)[k];
            }
        }
    }
    Ok(out)
}

/// The keys an order is written with, or those of the candidate that is taken.
#[verus_spec(r =>
    requires
        are_open(*w.env, order_opens(ordering_of(*order))),
    ensures
        match r {
            Ok(r) => forall|f: World| #[trigger] suits(*w, f) ==> ordering(f, ordering_of(*order))
                == by(f, order_of(*r)),
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
        r matches Ok(r) ==> (order_opened(module_of(*w.module), *order) ==> are_parts(
            module_of(*w.module),
            key_terms(order_of(*r)),
        )),
        r matches Ok(r) ==> are_open(*w.env, keys_opens(*r)),
)]
pub(crate) fn written<'a>(
    w: &Here<'_>,
    order: &'a Choice<Vec<OrderKey>>,
) -> Result<&'a Vec<OrderKey>, Ended> {
    proof! { lemma_order_opens(*w.env, *order); }
    match order {
        Choice::Set(of) => {
            proof! { lemma_written(*w, *order, *of); }
            Ok(of)
        }
        Choice::Open(open) => match &open.candidates {
            Some(of) => {
                let nth = w.env.nth(&open.id, of.len())?;
                proof! { lemma_written(*w, *order, of@[nth as int]); }
                Ok(&of[nth])
            }
            None => Err(Ended::Lacks(Lacks::Order(open.id.clone()))),
        },
    }
}

/// The ways an order runs.
#[verus_spec(r =>
    requires
        are_open(*w.env, order_opens(ordering_of(*order))),
    ensures
        match r {
            Ok(r) => all_run(*w, ordering_of(*order), r@),
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
pub(crate) fn ways(w: &Here<'_>, order: &Choice<Vec<OrderKey>>) -> Result<Vec<Way>, Ended> {
    ways_by(w, written(w, order)?)
}
