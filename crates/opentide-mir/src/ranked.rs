//! The order in which a `cap` takes alerts (specs/mir.md, "The alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_each_key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{all_stay, order_stays, stays, undropped};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Table, each, each_row, picked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, Placed, as_keys, as_ordered, in_picked_order, ordered, place_of, places, read_all,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, by};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::key_terms;
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::nth_term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;

#[cfg(verus_keep_ghost)]
use crate::alike::of_staying;
#[cfg(verus_keep_ghost)]
use crate::by_order::{order_terms, to_place};
use crate::chosen::as_picked;
#[cfg(verus_keep_ghost)]
use crate::family::{
    Family, agrees, all_give, gives, is_here, lemma_next, lemma_none, lemma_stops,
};
#[cfg(verus_keep_ghost)]
use crate::given::given_by;
use crate::given::{Ended, Row};
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
use crate::module::OrderKey;
#[cfg(verus_keep_ghost)]
use crate::ordered::{_VERUS_VERIFIED_sorted_rows, all_stand, all_stood, placed_order, to_stood};
use crate::ordered::{Stood, sorted_rows};
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_more_rows, lemma_no_rows, rows_give};
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::scope::{scope_is, suits};
use crate::standing::Way;
#[cfg(verus_keep_ghost)]
use crate::standing::runs;
use crate::terms::term;
#[cfg(verus_keep_ghost)]
use crate::terms::{to_value, to_values};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{module_of, order_of, term_of};

verus! {

/// The place of what a scope reads, where no term is dropped.
#[verifier::spinoff_prover]
proof fn lemma_place_stays(f: World, order: Seq<means::OrderKey>, s: Sees)
    ensures
        place_of(order_stays(by(f, order)), s) == match each(
            order.len(),
            of_staying(order_terms(order))(f, s),
        ) {
            Ok(values) => Ok(as_keys(values)),
            Err(stop) => Err(stop),
        },
{
    reveal(by);
    let read = order_stays(by(f, order)).map_values(|b: By| b.term);
    let one = |i: int| (read[i])(s.part(i as nat));
    let terms = order_terms(order);
    assert forall|i: int| 0 <= i < order.len() implies #[trigger] one(i) == of_staying(terms)(f, s)(
        i,
    ) by {
        assert(read[i] == stays(by(f, order)[i].term));
        assert(terms[i] == order[i].by);
    }
    each_same(order.len(), one, of_staying(terms)(f, s));
}

} // verus!

/// The place of an alert whose first row is read here.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, key_terms(order_of(*order))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_place(r),
            #[trigger] place_of(order_stays(by(f, order_of(*order))), s),
        ),
        r matches Ok(r) ==> r@.len() == order@.len(),
)]
fn place_staying(w: &Here<'_>, order: &Vec<OrderKey>, at: Scope<'_>) -> Result<Vec<Value>, Ended> {
    let mut out: Vec<Value> = Vec::with_capacity(order.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost terms = order_terms(order_of(*order));
        let ghost each_one = of_staying(terms);
    }
    proof! {
        lemma_none(*w, at, each_one);
        assert(values_of(out) =~= Seq::empty());
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] place_of(
            order_stays(by(f, order_of(*order))), s) == match each(order@.len(), each_one(f, s)) {
            Ok(values) => Ok(as_keys(values)),
            Err(stop) => Err(stop),
        } by {
            lemma_place_stays(f, order_of(*order), s);
            assert(order_of(*order).len() == order@.len());
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, key_terms(order_of(*order))),
            i <= order@.len(),
            out@.len() == i,
            terms == order_terms(order_of(*order)),
            each_one == of_staying(terms),
            forall|f: World, s: Sees| is_here(*w, at, f, s) ==> #[trigger] place_of(
                order_stays(by(f, order_of(*order))), s) == match each(order@.len(), each_one(f, s)) {
                Ok(values) => Ok(as_keys(values)),
                Err(stop) => Err(stop),
            },
            all_give(*w, at, each_one, i as nat, Ok(values_of(out))),
        decreases order@.len() - i,
    ))]
    while i < order.len() {
        proof! { lemma_each_key(module_of(*w.module), *order, i as int); }
        let found = term(w, &order[i].by, at);
        proof_decl! { let ghost given = to_value(found); }
        let made = match found {
            Err(Ended::Row) => Ok(Value::Missing),
            found => found,
        };
        proof! {
            assert(terms[i as int] == term_of(order@[i as int].by));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_value(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(scope_is(at, s.part(i as nat)));
                assert(agrees(*w, given, nth_term(f, terms, s)(i as int)));
            }
            assert(gives(*w, at, each_one, i as int, to_value(made)));
        }
        match made {
            Ok(v) => {
                proof! { lemma_next(*w, at, each_one, i as nat, Ok(values_of(out)), Ok(value_of(v))); }
                proof_decl! { let ghost before = values_of(out); }
                out.push(v);
                proof! { assert(values_of(out) =~= before.push(value_of(v))); }
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, i as nat, order@.len(), Ok(values_of(out)), why);
                }
                return Err(why);
            }
        }
        i += 1;
    }
    Ok(out)
}

verus! {

/// The place of the alert with this number among some.
pub open(crate) spec fn of_ranked(
    order: Seq<means::OrderKey>,
    heads: Table,
    rows: Seq<int>,
) -> Family<Seq<Placed>> {
    |f: World, s: Sees|
        |k: int|
            match place_of(order_stays(by(f, order)), s.on(rows[k] as nat, heads[rows[k]].row)) {
                Ok(place) => Ok(seq![Placed { row: rows[k], place }]),
                Err(stop) => Err(stop),
            }
}

/// The alerts in order, from those in the order the engine picks.
#[verifier::spinoff_prover]
proof fn lemma_ranked(f: World, order: Seq<means::OrderKey>, heads: Table, rows: Seq<int>, s: Sees)
    ensures
        ordered(f.env, order_stays(by(f, order)), heads, rows, s) == match each_row(
            in_picked_order(f.env, heads, rows, s).len(),
            of_ranked(order, heads, in_picked_order(f.env, heads, rows, s))(f, s),
        ) {
            Ok(found) => Ok(sorted(found, placed_order(order_stays(by(f, order))))),
            Err(stop) => Err(stop),
        },
{
    broadcast use each_row_same;

    let by = order_stays(by(f, order));
    assert((|a: Placed, b: Placed| places(by, a.place, b.place, by.len())) == placed_order(by));
}

/// Whether these are the first rows of some alerts.
pub open(crate) spec fn are_heads(heads: Seq<&Row>, of: Table) -> bool {
    heads.len() == of.len() && forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i]).row == record_of(*heads[i])
}

/// Whether every world orders by these keys, these ways.
pub open(crate) spec fn all_run_by(w: Here, order: Seq<means::OrderKey>, ways: Seq<Way>) -> bool {
    forall|f: World| #[trigger] suits(w, f) ==> runs(by(f, order), ways)
}

} // verus!

/// Some alerts with their places, as they stand.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(table): Ghost<Table>,
    requires
        all_held(*w, key_terms(order_of(*order))),
        are_heads(heads@, table),
        are_rows(rows@, heads@.len() as int),
    ensures
        rows_give(
            *w,
            at,
            of_ranked(order_of(*order), table, ints_of(rows@)),
            rows@.len(),
            to_stood(r),
        ),
        r matches Ok(r) ==> all_stand(r@, heads@.len() as int, order@.len()),
)]
fn ranked_as_picked(
    w: &Here<'_>,
    order: &Vec<OrderKey>,
    heads: &Vec<&Row>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Stood>, Ended> {
    let mut out: Vec<Stood> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost each_one = of_ranked(order_of(*order), table, ints_of(rows@));
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(all_stood(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, key_terms(order_of(*order))),
            i <= rows@.len(),
            are_heads(heads@, table),
            are_rows(rows@, heads@.len() as int),
            each_one == of_ranked(order_of(*order), table, ints_of(rows@)),
            rows_give(*w, at, each_one, i as nat, Ok(all_stood(out@))),
            all_stand(out@, heads@.len() as int, order@.len()),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let n = rows[i];
        let on = Scope {
            row: heads[n],
            ..at
        };
        let found = place_staying(w, order, on);
        proof_decl! {
            let ghost given = to_place(found);
            let ghost was = all_stood(out@);
            let ghost made = match given {
                Ok(place) => Ok(seq![Placed { row: n as int, place }]),
                Err(why) => Err(why),
            };
        }
        proof! {
            assert(ints_of(rows@)[i as int] == n);
            assert(table[n as int].row == record_of(*heads@[n as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                made,
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let own = s.on(n as nat, table[n as int].row);
                assert(is_here(*w, on, f, own));
                assert(agrees(*w, given, place_of(order_stays(by(f, order_of(*order))), own)));
            }
            assert(gives(*w, at, each_one, i as int, made));
            lemma_more_rows(*w, at, each_one, i as nat, rows@.len(), was, made);
        }
        match found {
            Ok(place) => {
                out.push(Stood { row: n, place });
                proof! { assert(all_stood(out@) =~= was + made->Ok_0); }
            }
            Err(Ended::Row) => {}
            Err(why) => return Err(why),
        }
        i += 1;
    }
    Ok(out)
}

/// Some alerts in order, those tied in the order the engine picks.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(table): Ghost<Table>,
    requires
        all_held(*w, key_terms(order_of(*order))),
        are_heads(heads@, table),
        are_rows(rows@, heads@.len() as int),
        all_run_by(*w, order_of(*order), ways@),
        ways@.len() == order@.len(),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_stood(r),
            #[trigger] ordered(
                f.env,
                order_stays(by(f, order_of(*order))),
                table,
                ints_of(rows@),
                s,
            ),
        ),
        r matches Ok(r) ==> all_stand(r@, heads@.len() as int, ways@.len()),
)]
pub(crate) fn ranked(
    w: &Here<'_>,
    order: &Vec<OrderKey>,
    ways: &Vec<Way>,
    heads: &Vec<&Row>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Stood>, Ended> {
    let picks = as_picked(w.env, rows, heads.len())?;
    proof_with! { Ghost(table) }
    let found = ranked_as_picked(w, order, heads, &picks, at);
    proof_decl! {
        let ghost keys = order_of(*order);
        let ghost given = to_stood(found);
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies ordered(
            f.env,
            order_stays(by(f, keys)),
            table,
            ints_of(rows@),
            s,
        ) == match each_row(picks@.len(), of_ranked(keys, table, ints_of(picks@))(f, s)) {
            Ok(found) => Ok(sorted(found, placed_order(order_stays(by(f, keys))))),
            Err(stop) => Err(stop),
        } && runs(order_stays(by(f, keys)), ways@) by {
            lemma_ranked(f, keys, table, ints_of(rows@), s);
            assert(extends(f.env, given_by(*w.env)));
            assert(suits(*w, f));
            assert(as_ordered(picked(f.env, s.site, heads@.len()), ints_of(rows@)) == ints_of(picks@));
            assert(ints_of(picks@).len() == picks@.len());
            assert forall|i: int| 0 <= i < ways@.len() implies (#[trigger] order_stays(
                by(f, keys))[i]).dir == ways@[i].0 && order_stays(by(f, keys))[i].missing
                == ways@[i].1 by {
                assert(by(f, keys)[i].dir == ways@[i].0);
            }
        }
    }
    let r = match found {
        Ok(found) => {
            proof_with! { Ghost(heads@.len() as int) }
            let r = sorted_rows(ways, &found);
            Ok(r)
        }
        Err(why) => Err(why),
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_stood(r),
            #[trigger] ordered(f.env, order_stays(by(f, keys)), table, ints_of(rows@), s),
        ) by {
            assert(agrees(*w, given, each_row(picks@.len(), of_ranked(keys, table, ints_of(picks@))(f, s))));
        }
    }
    r
}
