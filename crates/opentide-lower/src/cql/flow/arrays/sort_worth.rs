//! What the subquery of `array:sort()` of texts is worth: the elements of the list that it
//! is passed, in an order that the page allows.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::sort_elements::{
    each_once, lemma_sorted_term, lemma_text_arranged, lemma_text_key_is_lower, listed_said,
    text_key,
};
#[cfg(verus_keep_ghost)]
use super::sort_shape::sorted_plan;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::sort_terms::folded as lower_folded;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::Asked;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::rows::arranged;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::text_of;
#[cfg(verus_keep_ghost)]
use crate::cql::steps::calls::sort_built::{by_texts, keyed_at, sorts_texts, texted};
#[cfg(verus_keep_ghost)]
use crate::form::{Order, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{lemma_order, lemma_order_key};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::expanded::elements;
#[cfg(verus_keep_ghost)]
use crate::told::folded::{every, row_said};
#[cfg(verus_keep_ghost)]
use crate::told::groups::ended::are_sorted;
#[cfg(verus_keep_ghost)]
use crate::told::groups::ended::{about, orders_by};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_plain_gives, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Place;
#[cfg(verus_keep_ghost)]
use crate::words::{Dir, Maps};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::Item;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, as_map, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, sets, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, holds, one, over, own, value_at};
use vstd::prelude::*;

verus! {

/// A column that a row has, and that is a text, is what its term gives.
pub(in crate::cql) proof fn lemma_each_gives(w: World, x: means::Term, here: Scope, name: Text)
    requires
        x == means::Term::Field(name, None),
        holds(here.row, name),
        !(value_at(here.row, name) is List),
    ensures
        gives(w, x, here, value_at(here.row, name)),
{
    assert(column(Value::Map(here.row), name) == value_at(here.row, name)) by {
        reveal(opentide_semantics::value::column);
    }
    reveal_with_fuel(one, 2);
    lemma_plain_gives(w, x, here, value_at(here.row, name));
}

/// Values of which none is `missing` are all present.
proof fn lemma_all_present(values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> !(#[trigger] values[i] is Missing),
    ensures
        present(values) == values,
    decreases values.len(),
{
    reveal_with_fuel(Seq::filter, 2);
    if values.len() > 0 {
        let rest = values.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !(#[trigger] rest[i] is Missing) by {
            assert(rest[i] == values[i]);
        }
        lemma_all_present(rest);
        assert(rest.push(values.last()) =~= values);
    }
}

/// The subquery of `array:sort()` of texts gives the texts that it is passed, in an order
/// that the page allows. Which of two that are one without regard to case is first is the
/// engine's choice at the place that reads.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sorted_texts_worth(
    q: Asked,
    w: World,
    order: Dir,
    by: Order,
    values: formal::Json,
    r: formal::Json,
    x: means::Term,
    items: Seq<Value>,
    held: Value,
    here: Scope,
)
    requires
        q.env == w.env,
        sorts_texts(
            choose|plan: formal::Json| #[trigger] sorts_texts(plan, by.formal(), values, r),
            by.formal(),
            values,
            r,
        ),
        by_texts(by, order),
        says_term(r, x),
        forall|y: means::Term, there: Scope|
            says_term(values, y) && #[trigger] alike(there, here) ==> #[trigger] term(w, y, there)
                == Ok::<Value, Stop>(held),
        // A list gives its elements, a value that is none gives itself and `missing` none.
        forall|maps: Maps| #[trigger] elements(held, maps) == items,
        forall|i: int| 0 <= i < items.len() ==> texted(#[trigger] items[i]),
    ensures
        exists|turn: Seq<int>|
            {
                let sorted = Seq::new(items.len(), |i: int| items[turn[i]]);
                &&& #[trigger] is_order(turn, items.len())
                &&& arranged(q, sorted, false, order is Desc)
                &&& term(w, x, here) == Ok::<Value, Stop>(one(Value::List(sorted)))
            },
{
    let plan = choose|plan: formal::Json| #[trigger] sorts_texts(plan, by.formal(), values, r);
    reveal_strlit("$each");
    reveal_strlit("$sorted");
    reveal_strlit("list");
    let each = "$each"@;
    let list = "list"@;
    assert(x is Scalar);
    let p = *x->Scalar_0;
    assert(says_plan(plan, p));
    assert(sorted_plan(p, each, list, by.formal()));
    let passed = x->Scalar_2;
    assert(passed.len() == 1 && passed[0].0 == list && says_term(values, passed[0].1));
    let inner = here.part(0).part(0);
    assert(alike(inner, here));
    let all = held;
    assert(term(w, passed[0].1, inner) == Ok::<Value, Stop>(all));
    let given = seq![(list, all)];
    assert(keys::set(Seq::empty(), sets(w, passed), here.part(0)) == Ok::<Record, Stop>(given)) by {
        reveal_with_fuel(sets, 2);
        let m = sets(w, passed);
        let reads = m.map_values(|s: (Text, opentide_semantics::keys::Reads)| s.1);
        reveal_with_fuel(opentide_semantics::env::each, 2);
        assert(reads.len() == 1);
        assert(reads[0](here.part(0).part(0)) == Ok::<Value, Stop>(all));
        assert(keys::read_all(reads, here.part(0)) matches Ok(v) && v =~= seq![all]);
        let read = keys::read_all(reads, here.part(0))->Ok_0;
        assert(Seq::new(m.len(), |i: int| (m[i].0, read[i])) =~= given);
        reveal_with_fuel(over, 2);
        reveal_with_fuel(opentide_semantics::value::with, 2);
        assert(over(Seq::empty(), given) =~= given) by {
            assert(given.drop_last() =~= Seq::empty());
        }
    }
    assert(as_map(given).contains_key(list) && as_map(given)[list] == all) by {
        reveal_with_fuel(as_map, 2);
    }
    let by_said = p->Group_aggs[0].order->Some_0;
    lemma_order(by, by_said);
    let said = by_said->Set_0;
    lemma_order_key(by.0@[0], said[0]);
    order.lemma_reads();
    Place::Last.lemma_reads();
    reveal_with_fuel(opentide_semantics::meaning::by, 2);
    let meant = opentide_semantics::meaning::by(w, said);
    assert(meant.len() == 1 && meant[0].dir == order && meant[0].missing == Place::Last);
    let value = |row: Record| value_at(row, each);
    let keyed = |row: Record| seq![text_key(q, one(value_at(row, each)))];
    let good = |row: Record| texted(value_at(row, each));
    assert forall|there: Scope| good(there.row) implies #[trigger] gives(
        w,
        means::Term::Field(each, None),
        there,
        value(there.row),
    ) by {
        lemma_each_gives(w, means::Term::Field(each, None), there, each);
    }
    assert forall|at: Scope| #[trigger] orders_by(w, said, at, keyed, good) by {
        assert forall|h: Scope, j: int|
            about(h, at) && good(h.row) && 0 <= j < said.len() implies #[trigger] gives(
            w,
            said[j].by,
            h,
            keyed(h.row)[j],
        ) by {
            let v = value_at(h.row, each);
            assert(keyed_at(w, by.0@[0].0, h));
            assert(holds(h.row, each));
            assert(worth(
                w,
                by.0@[0].0,
                h,
                lower_folded(w.env, "cql:sort_case"@, Value::Str(text_of(v))),
            ));
            assert(says_term(by.0@[0].0.formal(), said[0].by));
            lemma_text_key_is_lower(q, Value::Str(text_of(v)));
            reveal_with_fuel(one, 2);
        }
    }
    assert(own(each));
    assert forall|row: Record, i: int|
        0 <= i < items.len() && value_at(row, each) == one(
            #[trigger] items[i],
        ) implies #[trigger] good(row) by {
        reveal_with_fuel(one, 2);
    }
    lemma_sorted_term(w, x, here, given, each, list, items, held, value, keyed, good);
    let (rows, out) = choose|rows: Table, out: Seq<Item>|
        {
            &&& rows.len() == items.len()
            &&& forall|i: int|
                0 <= i < items.len() ==> value_at((#[trigger] rows[i]).row, each) == one(items[i])
            &&& #[trigger] are_sorted(meant, rows, every(rows.len()), value, keyed, out)
            &&& each_once(out, items.len())
            &&& term(w, x, here) == Ok::<Value, Stop>(
                one(
                    column(
                        Value::Map(
                            row_said(
                                p->Group_aggs,
                                seq![
                                    listed_said(
                                        opentide_semantics::meaning::agg(w, p->Group_aggs[0]).agg,
                                        out.map_values(|i: Item| i.value),
                                    ),
                                ],
                            ),
                        ),
                        x->Scalar_1,
                    ),
                ),
            )
        };
    assert forall|i: int| 0 <= i < items.len() implies one(#[trigger] items[i]) == items[i] by {
        reveal_with_fuel(one, 2);
    }
    lemma_text_arranged(q, meant, order is Desc, items, rows, each, value, keyed, out);
    let turn = out.map_values(|i: Item| i.row);
    let sorted = Seq::new(items.len(), |i: int| items[turn[i]]);
    assert forall|i: int| 0 <= i < sorted.len() implies !(#[trigger] sorted[i] is Missing) by {
        assert(texted(items[turn[i]]));
    }
    lemma_all_present(sorted);
    reveal_with_fuel(opentide_semantics::meaning::agg, 2);
    let aggregate = opentide_semantics::meaning::agg(w, p->Group_aggs[0]).agg;
    assert(aggregate == p->Group_aggs[0]);
    let listed = listed_said(aggregate, sorted);
    assert(listed == Value::List(sorted)) by {
        if sorted.len() == 0 {
            assert(sorted =~= Seq::empty());
        }
    }
    let row = row_said(p->Group_aggs, seq![listed]);
    let column_name = "$sorted"@;
    assert(row =~= seq![(column_name, listed)]) by {
        let named = Seq::new(
            p->Group_aggs.len(),
            |k: int| (p->Group_aggs[k].name, seq![listed][k]),
        );
        assert(named =~= seq![(column_name, listed)]);
        assert(named.drop_last() =~= Seq::empty());
        reveal_with_fuel(over, 2);
        reveal_with_fuel(opentide_semantics::value::with, 2);
    }
    assert(column(Value::Map(row), column_name) == listed) by {
        reveal_with_fuel(opentide_semantics::value::place, 2);
        reveal(opentide_semantics::value::column);
    }
    assert(is_order(turn, items.len()));
}

} // verus!
