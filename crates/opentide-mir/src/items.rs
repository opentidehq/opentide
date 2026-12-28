//! The values an aggregate reads, row by row, and its value (specs/mir.md,
//! "Aggregates"), in every world and scope that these are.

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_aggregate, own_opens};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::aggregate_own;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{Item, items_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Stop, Table, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{as_keys, place_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, agg, ordering, term as formal_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value as Means, listed, one as formal_one};

use crate::by_order::place;
#[cfg(verus_keep_ghost)]
use crate::by_order::{all_run, to_place};
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, lemma_open_both};
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
use crate::keyed::{again, alone, one};
use crate::members::{elements, ones};
use crate::module::Aggregate;
#[cfg(verus_keep_ghost)]
use crate::module::{Choice, OrderKey};
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_more_rows, lemma_no_rows, rows_give};
use crate::scope::{Bound, Here, Scope};
use crate::size::{hold_one, hold_read};
use crate::standing::Way;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::terms::term;
#[cfg(verus_keep_ghost)]
use crate::terms::to_value;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{aggregate_of, module_of, ordering_of, term_of};

/// A value an aggregate reads.
#[verus_verify]
pub(crate) struct Taken {
    /// The value.
    pub(crate) value: Value,
    /// The row it was read from.
    pub(crate) row: usize,
    /// What it is ordered by.
    pub(crate) place: Vec<Value>,
}

verus! {

/// One of them, to the definition.
pub open(crate) spec fn item_of(of: Taken) -> Item {
    Item { value: value_of(of.value), row: of.row as int, place: as_keys(values_of(of.place)) }
}

/// Some, to the definition.
pub open(crate) spec fn all_items(of: Seq<Taken>) -> Seq<Item> {
    of.map_values(|v: Taken| item_of(v))
}

/// Some, or why there are none.
pub open(crate) spec fn to_items(r: Result<Vec<Taken>, Ended>) -> Result<Seq<Item>, Ended> {
    match r {
        Ok(of) => Ok(all_items(of@)),
        Err(why) => Err(why),
    }
}

/// One alone, or why there is none.
pub open(crate) spec fn to_one(r: Result<Taken, Ended>) -> Result<Seq<Item>, Ended> {
    match r {
        Ok(one) => Ok(seq![item_of(one)]),
        Err(why) => Err(why),
    }
}

/// The values a value counts as.
pub open(crate) spec fn counted(v: Means, each: bool) -> Seq<Means> {
    if each {
        listed(formal_one(v)).map_values(|v: Means| formal_one(v))
    } else {
        seq![formal_one(v)]
    }
}

/// An order that may not be there.
pub open(crate) spec fn order_if(of: Option<Choice<Vec<OrderKey>>>) -> Option<
    means::Choice<Seq<means::OrderKey>>,
> {
    match of {
        Some(of) => Some(ordering_of(of)),
        None => None,
    }
}

/// The value with this number of a row, with its place.
pub open(crate) spec fn of_values(
    order: Option<means::Choice<Seq<means::OrderKey>>>,
    values: Seq<Means>,
    row: int,
) -> Family<Seq<Item>> {
    |f: World, s: Sees|
        |j: int|
            match order {
                None => Ok(seq![Item { value: values[j], row, place: Seq::empty() }]),
                Some(order) => match place_of(
                    ordering(f, order),
                    s.element(j as nat, "value"@, values[j]),
                ) {
                    Err(stop) => Err(stop),
                    Ok(place) => Ok(seq![Item { value: values[j], row, place }]),
                },
            }
}

/// The values of a row.
pub open(crate) spec fn of_row(
    of: means::Term,
    each: bool,
    order: Option<means::Choice<Seq<means::OrderKey>>>,
    row: int,
) -> spec_fn(World, Sees) -> Fate<Seq<Item>> {
    |f: World, s: Sees|
        match formal_term(f, of, s.part(0)) {
            Err(stop) => Err(stop),
            Ok(v) => each_row(
                counted(v, each).len(),
                of_values(order, counted(v, each), row)(f, s),
            ),
        }
}

/// How many values a place has.
pub open(crate) spec fn place_length(a: Aggregate, many: nat) -> nat {
    if a.order is Some {
        many
    } else {
        0
    }
}

/// Whether every value has a whole place.
pub open(crate) spec fn all_long(of: Seq<Taken>, a: Aggregate, many: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).place@.len() == place_length(a, many)
}

/// Whether the ways are those of the order, where there is one.
pub open(crate) spec fn ways_are(
    w: Here,
    order: Option<Choice<Vec<OrderKey>>>,
    ways: Seq<Way>,
) -> bool {
    order matches Some(order) ==> all_run(w, ordering_of(order), ways)
}

} // verus!

/// The place of a value among those an aggregate reads.
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        are_open(*w.env, own_opens(aggregate_of(*a))),
        ways_are(*w, a.order, ways@),
    ensures
        forall|f: World, s: Sees, j: int|
            #![trigger is_here(*w, at, f, s), s.element(j as nat, "value"@, value_of(*v))]
            is_here(*w, at, f, s) ==> agrees(
            *w,
            to_place(r),
            match order_if(a.order) {
                None => Ok(Seq::empty()),
                Some(order) => place_of(
                    ordering(f, order),
                    s.element(j as nat, "value"@, value_of(*v)),
                ),
            },
        ),
        r matches Ok(r) ==> r@.len() == place_length(*a, ways@.len()),
    decreases w.left, *a, 0nat,
)]
fn place_here(
    w: &Here<'_>,
    a: &Aggregate,
    ways: &Vec<Way>,
    v: &Value,
    at: Scope<'_>,
) -> Result<Vec<Value>, Ended> {
    proof! {
        lemma_aggregate(module_of(*w.module), *a);
        broadcast use lemma_open_both;
    }
    let Some(order) = &a.order else {
        let none: Vec<Value> = Vec::new();
        proof! { assert(as_keys(values_of(none)) =~= Seq::empty()); }
        return Ok(none);
    };
    let elements = Bound::One(at.elements, "value", v);
    let on = Scope {
        elements: &elements,
        ..at
    };
    let r = place(w, order, ways, on);
    proof! {
        assert forall|f: World, s: Sees, j: int|
            #![trigger is_here(*w, at, f, s), s.element(j as nat, "value"@, value_of(*v))]
            is_here(*w, at, f, s) implies is_here(
            *w,
            on,
            f,
            s.element(j as nat, "value"@, value_of(*v)),
        ) by {
            let own = s.element(j as nat, "value"@, value_of(*v));
            assert(own.elements =~= s.elements.insert("value"@, value_of(*v)));
        }
    }
    r
}

/// Some values of a row, each with its place.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        are_open(*w.env, own_opens(aggregate_of(*a))),
        ways_are(*w, a.order, ways@),
    ensures
        rows_give(
            *w,
            at,
            of_values(order_if(a.order), values_of(*values), row as int),
            values@.len(),
            to_items(r),
        ),
        r matches Ok(r) ==> all_long(r@, *a, ways@.len()),
    decreases w.left, *a, 1nat,
)]
fn placed_items(
    w: &Here<'_>,
    a: &Aggregate,
    ways: &Vec<Way>,
    values: &Vec<Value>,
    row: usize,
    at: Scope<'_>,
) -> Result<Vec<Taken>, Ended> {
    let mut out: Vec<Taken> = Vec::with_capacity(values.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost each_one = of_values(order_if(a.order), values_of(*values), row as int);
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(all_items(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, aggregate_own(aggregate_of(*a))),
            are_open(*w.env, own_opens(aggregate_of(*a))),
            i <= values@.len(),
            ways_are(*w, a.order, ways@),
            each_one == of_values(order_if(a.order), values_of(*values), row as int),
            rows_give(*w, at, each_one, i as nat, Ok(all_items(out@))),
            all_long(out@, *a, ways@.len()),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        let found = place_here(w, a, ways, &values[i], at);
        proof_decl! {
            let ghost given = to_place(found);
            let ghost was = all_items(out@);
            let ghost x = value_of(values@[i as int]);
            let ghost made = match given {
                Ok(place) => Ok(seq![Item { value: x, row: row as int, place }]),
                Err(why) => Err(why),
            };
        }
        proof! {
            assert(values_of(*values)[i as int] == x);
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                made,
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let own = s.element(i as nat, "value"@, x);
                assert(own == s.element(i as int as nat, "value"@, x));
            }
            assert(gives(*w, at, each_one, i as int, made));
            lemma_more_rows(*w, at, each_one, i as nat, values@.len(), was, made);
        }
        match found {
            Ok(place) => {
                out.push(Taken {
                    value: again(&values[i]),
                    row,
                    place,
                });
                proof! { assert(all_items(out@) =~= was + made->Ok_0); }
            }
            Err(Ended::Row) => {}
            Err(why) => return Err(why),
        }
        i += 1;
    }
    Ok(out)
}

/// A value, and a list of one as that value, without a copy.
#[verus_spec(r =>
    ensures
        value_of(r) == formal_one(value_of(of)),
)]
fn one_of(of: Value) -> Value {
    if matches!(&of, Value::List(all) if all.len() == 1) {
        again(one(&of))
    } else {
        of
    }
}

verus! {

/// A row whose term stops gives nothing but that.
#[verifier::spinoff_prover]
proof fn lemma_read_alone(w: Here, at: Scope, of: means::Term, row: int, r: Result<Means, Ended>)
    requires
        forall|f: World, s: Sees| #[trigger]
            is_here(w, at, f, s) ==> agrees(w, r, formal_term(f, of, s)),
    ensures
        r matches Ok(read) ==> forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                Ok::<Means, Ended>(read),
                #[trigger] formal_term(f, of, s.part(0)),
            ),
        r matches Err(why) ==> forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                Err::<Seq<Item>, Ended>(why),
                #[trigger] of_row(of, false, None, row)(f, s),
            ),
{
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        r,
        #[trigger] formal_term(f, of, s.part(0)),
    ) by {
        assert(is_here(w, at, f, s.part(0)));
    }
    if let Err(why) = r {
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
            w,
            Err::<Seq<Item>, Ended>(why),
            #[trigger] of_row(of, false, None, row)(f, s),
        ) by {
            assert(agrees(w, r, formal_term(f, of, s.part(0))));
        }
    }
}

/// A value that stands alone and has no order is all a row gives.
#[verifier::spinoff_prover]
proof fn lemma_one_value(w: Here, at: Scope, of: means::Term, row: int, read: Means)
    requires
        forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                Ok::<Means, Ended>(read),
                #[trigger] formal_term(f, of, s.part(0)),
            ),
    ensures
        forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                Ok::<Seq<Item>, Ended>(
                    seq![Item { value: formal_one(read), row, place: Seq::empty() }],
                ),
                #[trigger] of_row(of, false, None, row)(f, s),
            ),
{
    let one = Item { value: formal_one(read), row, place: Seq::empty() };
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        Ok::<Seq<Item>, Ended>(seq![one]),
        #[trigger] of_row(of, false, None, row)(f, s),
    ) by {
        assert(agrees(w, Ok::<Means, Ended>(read), formal_term(f, of, s.part(0))));
        let values = counted(read, false);
        let theirs = of_values(None, values, row)(f, s);
        assert(theirs(0) == Ok::<Seq<Item>, Stop>(seq![one]));
        assert(Seq::<Item>::empty() + seq![one] =~= seq![one]);
        reveal_with_fuel(each_row, 2);
        assert(each_row(1, theirs) == Ok::<Seq<Item>, Stop>(seq![one]));
    }
}

} // verus!

/// The one value of a row where the aggregate reads no elements and has no
/// order: what [`row_items`] gives then, without the lists of one that it
/// makes on the way.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        a.of is Some,
        !a.each,
        a.order is None,
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_one(r),
            #[trigger] of_row(term_of(a.of->Some_0), false, None, row as int)(f, s),
        ),
        r matches Ok(one) ==> one.place@.len() == 0,
    decreases w.left, *a, 1nat,
)]
fn one_item(
    w: &Here<'_>,
    a: &Aggregate,
    many: usize,
    row: usize,
    at: Scope<'_>,
) -> Result<Taken, Ended> {
    // Unfolded, the module would cost this its limit.
    verus_exec_expr! { { hide(module_of); } };
    let Some(of) = &a.of else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_aggregate(module_of(*w.module), *a); }
    let found = term(w, of, at);
    proof! { lemma_read_alone(*w, at, term_of(*of), row as int, to_value(found)); }
    let v = found?;
    proof_decl! { let ghost read = value_of(v); }
    let value = one_of(v);
    hold_one(w.budget, &value, many)?;
    let place: Vec<Value> = Vec::new();
    let one = Taken { value, row, place };
    proof! {
        assert(as_keys(values_of(one.place)) =~= Seq::empty());
        assert(item_of(one) == (Item { value: formal_one(read), row: row as int, place: Seq::empty() }));
        lemma_one_value(*w, at, term_of(*of), row as int, read);
    }
    Ok(one)
}

/// The values a row gives.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        are_open(*w.env, own_opens(aggregate_of(*a))),
        ways_are(*w, a.order, ways@),
        a.of is Some,
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_items(r),
            #[trigger] of_row(term_of(a.of->Some_0), a.each, order_if(a.order), row as int)(f, s),
        ),
        r matches Ok(r) ==> all_long(r@, *a, ways@.len()),
    decreases w.left, *a, 2nat,
)]
fn row_items(
    w: &Here<'_>,
    a: &Aggregate,
    ways: &Vec<Way>,
    row: usize,
    at: Scope<'_>,
) -> Result<Vec<Taken>, Ended> {
    let Some(of) = &a.of else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_aggregate(module_of(*w.module), *a); }
    let found = term(w, of, at);
    proof_decl! { let ghost given = to_value(found); }
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            #[trigger] formal_term(f, term_of(*of), s.part(0)),
        ) by {
            assert(is_here(*w, at, f, s.part(0)));
        }
    }
    let v = found?;
    let values = if a.each {
        ones(&elements(one(&v)))
    } else {
        alone(again(one(&v)))
    };
    proof! { assert(values_of(values) == counted(value_of(v), a.each)); }
    hold_read(w.budget, &values, ways.len())?;
    let r = placed_items(w, a, ways, &values, row, at);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_items(r),
            #[trigger] of_row(term_of(*of), a.each, order_if(a.order), row as int)(f, s),
        ) by {
            assert(agrees(*w, given, formal_term(f, term_of(*of), s.part(0))));
            assert(agrees(
                *w,
                to_items(r),
                each_row(
                    values@.len(),
                    of_values(order_if(a.order), values_of(values), row as int)(f, s),
                ),
            ));
        }
    }
    r
}

verus! {

/// What the row with this number among some gives.
pub open(crate) spec fn of_items(
    of: means::Term,
    each: bool,
    order: Option<means::Choice<Seq<means::OrderKey>>>,
    table: Table,
    rows: Seq<int>,
) -> Family<Seq<Item>> {
    |f: World, s: Sees|
        |k: int| of_row(of, each, order, rows[k])(f, s.on(rows[k] as nat, table[rows[k]].row))
}

/// The values an aggregate reads.
#[verifier::spinoff_prover]
proof fn lemma_items(f: World, a: means::Aggregate, table: Table, rows: Seq<int>, s: Sees)
    requires
        a.of is Some,
    ensures
        items_of(agg(f, a), table, rows, s) == each_row(
            rows.len(),
            of_items(a.of->Some_0, a.each, a.order, table, rows)(f, s),
        ),
{
    reveal(agg);
    broadcast use each_row_same;

    let ours = of_items(a.of->Some_0, a.each, a.order, table, rows)(f, s);
    let own = agg(f, a);
    let direct = |k: int|
        {
            let here = s.on(rows[k] as nat, table[rows[k]].row);
            match own.of {
                None => Ok(Seq::empty()),
                Some(of) => match of(here.part(0)) {
                    Err(stop) => Err(stop),
                    Ok(v) => {
                        let values = if own.agg.each {
                            listed(formal_one(v)).map_values(|v: Means| formal_one(v))
                        } else {
                            seq![formal_one(v)]
                        };
                        each_row(
                            values.len(),
                            |j: int|
                                match own.order {
                                    None => Ok(
                                        seq![
                                            Item {
                                                value: values[j],
                                                row: rows[k],
                                                place: Seq::empty(),
                                            },
                                        ],
                                    ),
                                    Some(order) => match place_of(
                                        order,
                                        here.element(j as nat, "value"@, values[j]),
                                    ) {
                                        Err(stop) => Err(stop),
                                        Ok(place) => Ok(
                                            seq![Item { value: values[j], row: rows[k], place }],
                                        ),
                                    },
                                },
                        )
                    },
                },
            }
        };
    assert(items_of(own, table, rows, s) == each_row(rows.len(), direct));
    assert forall|k: int| 0 <= k < rows.len() implies #[trigger] direct(k) == ours(k) by {
        let here = s.on(rows[k] as nat, table[rows[k]].row);
        if let Ok(v) = formal_term(f, a.of->Some_0, here.part(0)) {
            let values = counted(v, a.each);
            let theirs = of_values(a.order, values, rows[k])(f, here);
            assert(each_row(values.len(), theirs) == ours(k));
        }
    }
}

/// What the rows give one by one is what the aggregate reads.
proof fn lemma_all_items(
    w: Here,
    at: Scope,
    a: Aggregate,
    table: Table,
    rows: Seq<int>,
    r: Result<Seq<Item>, Ended>,
)
    requires
        a.of is Some,
        rows_give(
            w,
            at,
            of_items(term_of(a.of->Some_0), a.each, order_if(a.order), table, rows),
            rows.len(),
            r,
        ),
    ensures
        forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                r,
                #[trigger] items_of(agg(f, aggregate_of(a)), table, rows, s),
            ),
{
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        r,
        #[trigger] items_of(agg(f, aggregate_of(a)), table, rows, s),
    ) by {
        lemma_items(f, aggregate_of(a), table, rows, s);
        let each_one = of_items(term_of(a.of->Some_0), a.each, order_if(a.order), table, rows);
        assert(agrees(w, r, each_row(rows.len(), each_one(f, s))));
    }
}

} // verus!

/// The values an aggregate reads of some rows where each gives one, in no
/// order: what [`items`] gives then, which it mostly is.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        a.of is Some,
        !a.each,
        a.order is None,
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_items(r),
            #[trigger] items_of(
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                s,
            ),
        ),
        r matches Ok(r) ==> all_long(r@, *a, many as nat),
    decreases w.left, *a, 2nat,
)]
fn plain_items(
    w: &Here<'_>,
    a: &Aggregate,
    many: usize,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Taken>, Ended> {
    let mut out: Vec<Taken> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost each_one = of_items(
            term_of(a.of->Some_0),
            false,
            None,
            lines_of(table@),
            ints_of(rows@),
        );
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(all_items(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, aggregate_own(aggregate_of(*a))),
            i <= rows@.len(),
            a.of is Some,
            !a.each,
            a.order is None,
            are_rows(rows@, table@.len() as int),
            each_one == of_items(
                term_of(a.of->Some_0),
                false,
                None,
                lines_of(table@),
                ints_of(rows@),
            ),
            rows_give(*w, at, each_one, i as nat, Ok(all_items(out@))),
            all_long(out@, *a, many as nat),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let n = rows[i];
        let on = Scope {
            row: &table[n].row,
            ..at
        };
        let made = one_item(w, a, many, n, on);
        proof_decl! {
            let ghost given = to_one(made);
            let ghost was = all_items(out@);
        }
        proof! {
            assert(lines_of(table@)[n as int] == line_of(table@[n as int]));
            assert(ints_of(rows@)[i as int] == n);
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                given,
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let own = s.on(n as nat, record_of(*table@[n as int].row));
                assert(is_here(*w, on, f, own));
            }
            assert(gives(*w, at, each_one, i as int, given));
            lemma_more_rows(*w, at, each_one, i as nat, rows@.len(), was, given);
        }
        match made {
            Ok(one) => {
                proof! { assert(all_items(out@.push(one)) =~= was + seq![item_of(one)]); }
                out.push(one);
            }
            Err(Ended::Row) => {}
            Err(why) => {
                proof! { lemma_all_items(*w, at, *a, lines_of(table@), ints_of(rows@), Err(why)); }
                return Err(why);
            }
        }
        i += 1;
    }
    proof! {
        lemma_all_items(
            *w, at, *a, lines_of(table@), ints_of(rows@), Ok(all_items(out@)));
    }
    Ok(out)
}

/// The values an aggregate reads of some rows, as these stand.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        are_open(*w.env, own_opens(aggregate_of(*a))),
        ways_are(*w, a.order, ways@),
        a.of is Some,
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_items(r),
            #[trigger] items_of(
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                s,
            ),
        ),
        r matches Ok(r) ==> all_long(r@, *a, ways@.len()),
    decreases w.left, *a, 3nat,
)]
pub(crate) fn items(
    w: &Here<'_>,
    a: &Aggregate,
    ways: &Vec<Way>,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Taken>, Ended> {
    if !a.each && a.order.is_none() {
        return plain_items(w, a, ways.len(), table, rows, at);
    }
    let mut out: Vec<Taken> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost each_one = of_items(
            term_of(a.of->Some_0),
            a.each,
            order_if(a.order),
            lines_of(table@),
            ints_of(rows@),
        );
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(all_items(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, aggregate_own(aggregate_of(*a))),
            are_open(*w.env, own_opens(aggregate_of(*a))),
            i <= rows@.len(),
            a.of is Some,
            ways_are(*w, a.order, ways@),
            are_rows(rows@, table@.len() as int),
            each_one == of_items(
                term_of(a.of->Some_0),
                a.each,
                order_if(a.order),
                lines_of(table@),
                ints_of(rows@),
            ),
            rows_give(*w, at, each_one, i as nat, Ok(all_items(out@))),
            all_long(out@, *a, ways@.len()),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let n = rows[i];
        let on = Scope {
            row: &table[n].row,
            ..at
        };
        let made = row_items(w, a, ways, n, on);
        proof_decl! {
            let ghost given = to_items(made);
            let ghost was = all_items(out@);
        }
        proof! {
            assert(lines_of(table@)[n as int] == line_of(table@[n as int]));
            assert(ints_of(rows@)[i as int] == n);
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                given,
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let own = s.on(n as nat, record_of(*table@[n as int].row));
                assert(is_here(*w, on, f, own));
            }
            assert(gives(*w, at, each_one, i as int, given));
            lemma_more_rows(*w, at, each_one, i as nat, rows@.len(), was, given);
        }
        match made {
            Ok(mut more) => {
                proof! { assert(all_items(out@ + more@) =~= was + all_items(more@)); }
                out.append(&mut more);
            }
            Err(Ended::Row) => {}
            Err(why) => {
                proof! { lemma_all_items(*w, at, *a, lines_of(table@), ints_of(rows@), Err(why)); }
                return Err(why);
            }
        }
        i += 1;
    }
    proof! {
        lemma_all_items(
            *w, at, *a, lines_of(table@), ints_of(rows@), Ok(all_items(out@)));
    }
    Ok(out)
}
