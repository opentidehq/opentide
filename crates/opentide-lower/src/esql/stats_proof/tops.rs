//! `TOP` of a `STATS`: the list of the module that stands in the order of its own values is
//! the one that the query asks for.
//!
//! Verus: proved in #5242
//!
//! The module lists the values that the rows hold, those of a list one by one, by the order
//! term `value`, and cuts the list at the number that the query writes. The meaning takes the
//! first of the values in some order in which none stands before a smaller one, or a greater
//! one where the query says `desc` ([`is_top`]).
//!
//! What waits: a number that is not written as a whole number from 1 to 4,294,967,295, an
//! order that is no text, a fourth argument, which the rows are ordered by, and a value whose
//! type only the mapping says.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Call, Expr, Says, Stats};
use opentide_semantics::env::{Env, Table, is_order, taken, taken_if};
use opentide_semantics::function::present;
use opentide_semantics::module as means;
use opentide_semantics::text::fold;
use opentide_semantics::value::{Order, Value, key, keys, listed, one, turned};
use opentide_semantics::words::{Case, Dir};
use vstd::prelude::*;

use super::super::columns_proof::flat as is_flat;
use super::super::meaning::Columns;
use super::super::stages::{
    Told, as_sorted, compared_values, constant, is_top, on, read_values, reordered, shaped,
    top_descending,
};
use super::super::stats_values::{flat, is_plain, lemma_present_taken, whole_value};
use super::{
    arg_ok, call_in, counts_rows, is_precision, lemma_flat_one, lemma_read_each, stats_row_ok,
    value_of,
};
use crate::told::groups::each::beside::lemma_order_between;
use crate::told::groups::each::{
    in_turn, is_arranged, is_exactly, is_falling, is_told, read_of, stand,
};

verus! {

/// Whether an aggregate is a `TOP` of a number of values that the query writes, in an order
/// that it writes or in the one it has without.
pub(in crate::esql) open spec fn tops(c: Call) -> bool {
    &&& c.name@ == "top"@
    &&& c.args@.len() == 2 || c.args@.len() == 3 && is_direction(c.args@[2])
    &&& is_number(c.args@[1])
}

/// Whether an expression is the number of values that a `TOP` takes.
pub(in crate::esql) open spec fn is_number(of: Expr) -> bool {
    &&& is_precision(of)
    &&& 1 <= super::super::fits::whole_literal(of)->Some_0 <= u32::MAX
}

/// Whether an expression is `asc` or `desc`, in any case, as the query writes it.
pub(in crate::esql) open spec fn is_direction(of: Expr) -> bool {
    of.says matches Says::Text(Some(s)) && (fold(Case::Ascii, s@) == "asc"@ || fold(Case::Ascii, s@)
        == "desc"@)
}

/// How many values it takes.
pub(in crate::esql) open spec fn top_count(c: Call) -> int {
    super::super::fits::whole_literal(c.args@[1])->Some_0
}

/// Whether it takes the greatest.
pub(in crate::esql) open spec fn top_falls(c: Call) -> bool {
    c.args@.len() == 3 && (c.args@[2].says matches Says::Text(Some(s)) && fold(Case::Ascii, s@)
        == "desc"@)
}

/// Whether an aggregate of the module is the one that a `TOP` stands for.
pub(in crate::esql) open spec fn is_top_of(c: Call, a: means::Aggregate) -> bool {
    &&& a.agg is List && a.each && a.estimate is None
    &&& a.max == Some(means::Choice::Set(top_count(c) as nat))
    &&& is_arranged(a) && is_falling(a) == top_falls(c)
    &&& a.order->Some_0->Set_0[0].by == means::Term::Element("value"@)
}

/// What a `TOP` writes beside what it reads.
pub(in crate::esql) proof fn lemma_top_written(t: Told, c: Call)
    requires
        tops(c),
    ensures
        constant(t, c.args@[1]) == Value::Int(top_count(c)),
        c.args@.len() == 3 ==> top_descending(constant(t, c.args@[2])) == top_falls(c),
        c.args@.len() == 2 ==> !top_falls(c),
        !top_descending(Value::Missing),
{
    reveal_with_fuel(one, 2);
}

/// What stands in an order still does where some of it is left out.
proof fn lemma_filter_turn(of: Seq<Value>, falling: bool, keep: spec_fn(Value) -> bool)
    requires
        in_turn(of, falling),
    ensures
        in_turn(of.filter(keep), falling),
        forall|k: int|
            0 <= k < of.filter(keep).len() ==> of.contains(#[trigger] of.filter(keep)[k]) && keep(
                of.filter(keep)[k],
            ),
    decreases of.len(),
{
    reveal(Seq::filter);
    let all = of.filter(keep);
    if of.len() > 0 {
        let less = of.drop_last();
        let last = of.last();
        assert forall|i: int, j: int| 0 <= i < j < less.len() implies !(stand(falling)(
            #[trigger] less[i],
            #[trigger] less[j],
        ) is After) by {
            assert(of[i] == less[i] && of[j] == less[j]);
        }
        lemma_filter_turn(less, falling, keep);
        let kept = less.filter(keep);
        assert forall|k: int| 0 <= k < all.len() implies of.contains(#[trigger] all[k]) && keep(
            all[k],
        ) by {
            if k < kept.len() {
                assert(all[k] == kept[k]);
                let m = less.index_of(kept[k]);
                assert(of[m] == all[k]);
            } else {
                assert(all[k] == of[of.len() - 1]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < all.len() implies !(stand(falling)(
            #[trigger] all[i],
            #[trigger] all[j],
        ) is After) by {
            assert(all[i] == kept[i]);
            if j < kept.len() {
                assert(all[j] == kept[j]);
            } else {
                let m = less.index_of(kept[i]);
                assert(of[m] == all[i] && of[of.len() - 1] == all[j]);
            }
        }
    }
}

/// What a `TOP` reads of the rows are values, no lists, that the order reads as they are.
#[verifier::spinoff_prover]
proof fn lemma_top_goods(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    i: int,
    read: Seq<int>,
    each: Seq<Value>,
)
    requires
        0 <= i < of.gives@.len(),
        tops(call_in(of.gives@[i].value)),
        !counts_rows(call_in(of.gives@[i].value)),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len(),
        each.len() == read.len(),
        forall|k: int|
            0 <= k < read.len() ==> one(#[trigger] each[k]) == one(
                on(t, cols, rows[read[k]].row, call_in(of.gives@[i].value).args@[0]),
            ) && flat(on(t, cols, rows[read[k]].row, call_in(of.gives@[i].value).args@[0])),
    ensures
        forall|k: int|
            0 <= k < read_values(each).len() ==> is_good(#[trigger] read_values(each)[k]),
{
    hide(on);
    hide(flat);
    let c = call_in(of.gives@[i].value);
    let good = |x: Value| is_good(x);
    assert forall|k: int, x: Value|
        0 <= k < each.len() && #[trigger] listed(one(#[trigger] each[k])).contains(x) implies good(
        x,
    ) by {
        let row = rows[read[k]].row;
        lemma_flat_one(on(t, cols, row, c.args@[0]), x);
        assert(stats_row_ok(t, cols, of, rows, row));
        assert(arg_ok(t, cols, of, rows, c, row));
    }
    lemma_read_each(each, good);
    assert forall|k: int| 0 <= k < read_values(each).len() implies is_good(
        #[trigger] read_values(each)[k],
    ) by {
        assert(good(read_values(each)[k]));
    }
}

/// Whether a value is no list, and the order reads it as it is.
spec fn is_good(x: Value) -> bool {
    is_plain(x) && as_sorted(x) == x
}

/// The first of some values that stand in their order are what a `TOP` of them is.
#[verifier::spinoff_prover]
proof fn lemma_top_taken(values: Seq<Value>, there: Seq<Value>, n: int, falling: bool, v: Value)
    requires
        1 <= n,
        values.to_multiset() == there.to_multiset(),
        in_turn(there, falling),
        forall|k: int| 0 <= k < values.len() ==> is_good(#[trigger] values[k]),
        forall|k: int| 0 <= k < there.len() ==> !(#[trigger] there[k] is Missing),
        v == ({
            let found = if n < there.len() {
                there.take(n)
            } else {
                there
            };
            if found.len() == 0 {
                Value::Missing
            } else {
                Value::List(found)
            }
        }),
    ensures
        is_top(values, n, falling, one(v)),
        n == 1 ==> !(one(v) is List),
        is_flat(v),
        whole_value(v),
{
    let places = lemma_order_between(there, values);
    assert(there == places.map_values(|i: int| values[i]));
    assert(reordered(values, there));
    assert forall|k: int| 0 <= k < there.len() implies is_good(#[trigger] there[k]) by {
        assert(there[k] == values[places[k]]);
    }
    assert forall|i: int, j: int| 0 <= i < j < there.len() implies !(compared_values(
        #[trigger] there[i],
        #[trigger] there[j],
    ) == if falling {
        Order::Before
    } else {
        Order::After
    }) by {
        assert(!(stand(falling)(there[i], there[j]) is After));
    }
    let found = if 0 <= n < there.len() {
        there.take(n)
    } else {
        there
    };
    assert forall|k: int| 0 <= k < found.len() implies is_good(#[trigger] found[k]) && !(
    found[k] is Missing) by {
        assert(found[k] == there[k]);
    }
    reveal_with_fuel(one, 3);
    if found.len() == 1 {
        assert(!(found[0] is List));
    }
    assert(one(v) == shaped(found));
}

/// What a `TOP` gives is the first of the values that it reads, in their order.
#[verifier::spinoff_prover]
pub(in crate::esql) proof fn lemma_agg_tops(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    a: means::Aggregate,
    i: int,
    read: Seq<int>,
    each: Seq<Value>,
    v: Value,
)
    requires
        0 <= i < of.gives@.len(),
        tops(call_in(of.gives@[i].value)),
        !counts_rows(call_in(of.gives@[i].value)),
        value_of(t, cols, call_in(of.gives@[i].value)) is Some,
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len(),
        each.len() == read.len(),
        forall|k: int|
            0 <= k < read.len() ==> one(#[trigger] each[k]) == one(
                on(t, cols, rows[read[k]].row, call_in(of.gives@[i].value).args@[0]),
            ) && flat(on(t, cols, rows[read[k]].row, call_in(of.gives@[i].value).args@[0])),
        present(read_of(true, rows, read, value_of(t, cols, call_in(of.gives@[i].value))->0))
            == read_values(each),
        is_top_of(call_in(of.gives@[i].value), a),
        a.empty == Some(Value::Missing),
        is_told(e, a, rows, read, value_of(t, cols, call_in(of.gives@[i].value)), v),
    ensures
        is_top(
            read_values(each),
            top_count(call_in(of.gives@[i].value)),
            top_falls(call_in(of.gives@[i].value)),
            one(v),
        ),
        top_count(call_in(of.gives@[i].value)) == 1 ==> !(one(v) is List),
        is_flat(v),
        whole_value(v),
{
    hide(stats_row_ok);
    hide(on);
    hide(is_top);
    hide(whole_value);
    hide(is_flat);
    hide(flat);
    let c = call_in(of.gives@[i].value);
    let n = top_count(c);
    let falling = top_falls(c);
    let value = value_of(t, cols, c)->0;
    let values = read_values(each);
    let all = read_of(true, rows, read, value);
    assert(is_exactly(e, a, rows, read, Some(value), v));
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, read_of(a.each, rows, read, value).len()) && {
            let every = order.map_values(|i: int| read_of(a.each, rows, read, value)[i]);
            &&& is_arranged(a) ==> in_turn(every, is_falling(a))
            &&& v == opentide_semantics::aggregate::aggregated(e, a, every, present(every))
        };
    let every = order.map_values(|i: int| all[i]);
    let there = present(every);
    assert(every =~= order.map_values(|i: int| read_of(a.each, rows, read, value)[i]));
    lemma_present_taken(all, order);
    lemma_filter_turn(every, falling, |x: Value| !(x is Missing));
    lemma_top_goods(t, cols, of, rows, i, read, each);
    assert(taken_if(e, a.max) == Some(n as nat)) by {
        assert(taken(e, means::Choice::Set(n as nat)) == n as nat);
    }
    assert(1 <= n);
    lemma_top_taken(values, there, n, falling, v);
}

} // verus!
