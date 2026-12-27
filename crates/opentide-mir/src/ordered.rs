//! Some rows of a table in order, each with its place (specs/mir.md, "Keys,
//! order and frames"), in every world and scope that these are.

#[cfg(verus_keep_ghost)]
use crate::held::all_held;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{order_opens, order_terms};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope as Sees, Table, each_row, picked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, Placed, as_keys, as_ordered, in_picked_order, ordered, place_of, places,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, ordering};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Order;

use crate::by_order::place;
#[cfg(verus_keep_ghost)]
use crate::by_order::{all_run, to_place};
use crate::chosen::as_picked;
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, given_by};
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
use crate::keyed::all_again;
use crate::module::{Choice, OrderKey};
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_more_rows, lemma_no_rows, rows_give};
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::sorting::{below, first};
use crate::standing::{Way, in_order};
#[cfg(verus_keep_ghost)]
use crate::standing::{by_place, lemma_sorted, lemma_stands, places_of, runs};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::ordering_of;

/// A row, and what it is ordered by.
#[verus_verify]
pub(crate) struct Stood {
    /// Its number.
    pub(crate) row: usize,
    /// Its place.
    pub(crate) place: Vec<Value>,
}

verus! {

/// One, to the definition.
pub open(crate) spec fn stood_of(of: Stood) -> Placed {
    Placed { row: of.row as int, place: as_keys(values_of(of.place)) }
}

/// Some, to the definition.
pub open(crate) spec fn all_stood(of: Seq<Stood>) -> Seq<Placed> {
    of.map_values(|v: Stood| stood_of(v))
}

/// Some, or why there are none.
pub open(crate) spec fn to_stood(r: Result<Vec<Stood>, Ended>) -> Result<Seq<Placed>, Ended> {
    match r {
        Ok(of) => Ok(all_stood(of@)),
        Err(why) => Err(why),
    }
}

/// Whether these are rows of a table with `n`, each with a place of `many`
/// values.
pub open(crate) spec fn all_stand(of: Seq<Stood>, n: int, many: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).row < n && of[i].place@.len() == many
}

/// The place of the row with this number among some.
pub open(crate) spec fn of_stood(
    order: means::Choice<Seq<means::OrderKey>>,
    table: Table,
    rows: Seq<int>,
) -> Family<Seq<Placed>> {
    |f: World, s: Sees|
        |k: int|
            match place_of(ordering(f, order), s.on(rows[k] as nat, table[rows[k]].row)) {
                Ok(place) => Ok(seq![Placed { row: rows[k], place }]),
                Err(stop) => Err(stop),
            }
}

/// How two rows stand.
pub open(crate) spec fn placed_order(order: Seq<By>) -> spec_fn(Placed, Placed) -> Order {
    |a: Placed, b: Placed| places(order, a.place, b.place, order.len())
}

/// The rows in order, from those in the order the engine picks.
#[verifier::spinoff_prover]
proof fn lemma_ordered(
    f: World,
    order: means::Choice<Seq<means::OrderKey>>,
    table: Table,
    rows: Seq<int>,
    s: Sees,
)
    ensures
        ordered(f.env, ordering(f, order), table, rows, s) == match each_row(
            in_picked_order(f.env, table, rows, s).len(),
            of_stood(order, table, in_picked_order(f.env, table, rows, s))(f, s),
        ) {
            Ok(found) => Ok(sorted(found, placed_order(ordering(f, order)))),
            Err(stop) => Err(stop),
        },
{
    broadcast use each_row_same;

    let by = ordering(f, order);
    assert((|a: Placed, b: Placed| places(by, a.place, b.place, by.len())) == placed_order(by));
}

} // verus!

/// Some rows with their places, as they stand.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, order_terms(ordering_of(*order))),
        are_open(*w.env, order_opens(ordering_of(*order))),
        all_run(*w, ordering_of(*order), ways@),
        are_rows(rows@, table@.len() as int),
    ensures
        rows_give(
            *w,
            at,
            of_stood(ordering_of(*order), lines_of(table@), ints_of(rows@)),
            rows@.len(),
            to_stood(r),
        ),
        r matches Ok(r) ==> all_stand(r@, table@.len() as int, ways@.len()),
    decreases w.left, *order, 1nat,
)]
fn stood(
    w: &Here<'_>,
    order: &Choice<Vec<OrderKey>>,
    ways: &Vec<Way>,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Stood>, Ended> {
    let mut out: Vec<Stood> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost each_one = of_stood(ordering_of(*order), lines_of(table@), ints_of(rows@));
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(all_stood(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, order_terms(ordering_of(*order))),
            are_open(*w.env, order_opens(ordering_of(*order))),
            i <= rows@.len(),
            all_run(*w, ordering_of(*order), ways@),
            are_rows(rows@, table@.len() as int),
            each_one == of_stood(ordering_of(*order), lines_of(table@), ints_of(rows@)),
            rows_give(*w, at, each_one, i as nat, Ok(all_stood(out@))),
            all_stand(out@, table@.len() as int, ways@.len()),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let n = rows[i];
        let on = Scope {
            row: &table[n].row,
            ..at
        };
        let found = place(w, order, ways, on);
        proof_decl! {
            let ghost given = to_place(found);
            let ghost was = all_stood(out@);
            let ghost made = match given {
                Ok(place) => Ok(seq![Placed { row: n as int, place }]),
                Err(why) => Err(why),
            };
        }
        proof! {
            assert(lines_of(table@)[n as int] == line_of(table@[n as int]));
            assert(ints_of(rows@)[i as int] == n);
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                made,
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let own = s.on(n as nat, record_of(*table@[n as int].row));
                assert(is_here(*w, on, f, own));
                assert(agrees(*w, given, place_of(ordering(f, ordering_of(*order)), own)));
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

/// The same, in order.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(n): Ghost<int>,
    requires
        all_stand(of@, n, ways@.len()),
    ensures
        forall|order: Seq<By>| #[trigger] runs(order, ways@) ==> all_stood(r@) == sorted(
            all_stood(of@),
            placed_order(order),
        ),
        all_stand(r@, n, ways@.len()),
)]
pub(crate) fn sorted_rows(ways: &Vec<Way>, of: &Vec<Stood>) -> Vec<Stood> {
    let mut all: Vec<Vec<Value>> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            all_stand(of@, n, ways@.len()),
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@.len() == ways@.len() && values_of(
                all@[k],
            ) == values_of(of@[k].place),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push(all_again(&of[i].place));
        i += 1;
    }
    let found = in_order(ways, &all);
    let mut out: Vec<Stood> = Vec::with_capacity(found.len());
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= found@.len(),
            out@.len() == k,
            below(ints_of(found@), of@.len() as int),
            all_stand(of@, n, ways@.len()),
            all_stand(out@, n, ways@.len()),
            forall|j: int| 0 <= j < k ==> stood_of(#[trigger] out@[j]) == stood_of(
                of@[found@[j] as int],
            ),
        decreases found@.len() - k,
    ))]
    while k < found.len() {
        proof! { assert(ints_of(found@)[k as int] == found@[k as int]); }
        let one = &of[found[k]];
        out.push(Stood {
            row: one.row,
            place: all_again(&one.place),
        });
        proof! { assert(values_of(out@[k as int].place).len() == out@[k as int].place@.len()); }
        k += 1;
    }
    proof! {
        let items = all_stood(of@);
        let by = by_place(ways@, places_of(all@));
        assert forall|order: Seq<By>| #[trigger] runs(order, ways@) implies all_stood(out@)
            == sorted(items, placed_order(order)) by {
            assert forall|i: int, j: int| 0 <= i < items.len() && 0 <= j < items.len() implies
                placed_order(order)(items[i], items[j]) == #[trigger] by(i, j) by {
                assert(places_of(all@)[i] == items[i].place);
                assert(places_of(all@)[j] == items[j].place);
                lemma_stands(order, ways@, items[i].place, items[j].place, order.len());
            }
            lemma_sorted(items, placed_order(order), by, items.len());
            assert(items.take(items.len() as int) =~= items);
            assert(all_stood(out@) =~= sorted(items, placed_order(order)));
        }
    }
    out
}

/// Some rows of a table in order, those tied in the order the engine picks.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, order_terms(ordering_of(*order))),
        are_open(*w.env, order_opens(ordering_of(*order))),
        all_run(*w, ordering_of(*order), ways@),
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_stood(r),
            #[trigger] ordered(
                f.env,
                ordering(f, ordering_of(*order)),
                lines_of(table@),
                ints_of(rows@),
                s,
            ),
        ),
        r matches Ok(r) ==> all_stand(r@, table@.len() as int, ways@.len()),
    decreases w.left, *order, 2nat,
)]
pub(crate) fn rows_ordered(
    w: &Here<'_>,
    order: &Choice<Vec<OrderKey>>,
    ways: &Vec<Way>,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Stood>, Ended> {
    let picks = as_picked(w.env, rows, table.len())?;
    let found = stood(w, order, ways, table, &picks, at);
    proof_decl! {
        let ghost lines = lines_of(table@);
        let ghost by = ordering_of(*order);
        let ghost given = to_stood(found);
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies ordered(
            f.env,
            ordering(f, by),
            lines,
            ints_of(rows@),
            s,
        ) == match each_row(picks@.len(), of_stood(by, lines, ints_of(picks@))(f, s)) {
            Ok(found) => Ok(sorted(found, placed_order(ordering(f, by)))),
            Err(stop) => Err(stop),
        } && runs(ordering(f, by), ways@) by {
            lemma_ordered(f, by, lines, ints_of(rows@), s);
            assert(extends(f.env, given_by(*w.env)));
            assert(suits(*w, f));
            assert(as_ordered(picked(f.env, s.site, table@.len()), ints_of(rows@)) == ints_of(picks@));
            assert(ints_of(picks@).len() == picks@.len());
        }
    }
    let r = match found {
        Ok(found) => {
            proof_with! { Ghost(table@.len() as int) }
            let r = sorted_rows(ways, &found);
            Ok(r)
        }
        Err(why) => Err(why),
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_stood(r),
            #[trigger] ordered(f.env, ordering(f, by), lines, ints_of(rows@), s),
        ) by {
            assert(agrees(*w, given, each_row(picks@.len(), of_stood(by, lines, ints_of(picks@))(f, s))));
        }
    }
    r
}

/// A row again.
#[verus_spec(r =>
    ensures
        stood_of(r) == stood_of(*of),
        r.row == of.row,
        r.place@.len() == of.place@.len(),
)]
pub(crate) fn stood_again(of: &Stood) -> Stood {
    let r = Stood {
        row: of.row,
        place: all_again(&of.place),
    };
    proof! {
        assert(values_of(r.place).len() == r.place@.len());
        assert(values_of(of.place).len() == of.place@.len());
    }
    r
}
